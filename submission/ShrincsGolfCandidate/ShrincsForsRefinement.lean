import ShrincsGolfCandidate.ShrincsForsRecoveredRoots
import ShrincsGolfCandidate.ShrincsForsCompression
import ShrincsGolfCandidate.ShrincsForsSecurity

/-! The compiled ten-tree FORS verifier returns the canonical FORS public key. -/
namespace ShrincsGolfCandidate.ShrincsForsRefinement
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64
open ShrincsForsAuthRecovery (publicPrimitives)
open ShrincsBoundedAddress (address)
open ShrincsForsDecodedIndices (globalBits)
open ShrincsForsAuthStep (currentNode)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 500000

def signatureVector (s : MachineState) :
    SLHDSA.ForsSigCore ShrincsSha2.params ShrincsSha2.primitives.core :=
  Vector.ofFn (ShrincsSignatureMemory.forsTree s)

def digestParts (a : BitVec 256) : SLHDSA.DigestParts ShrincsSha2.params :=
  SLHDSA.splitDigest ShrincsSha2.params (ShrincsBytes.unpack (a.extractLsb' 0 184))

theorem node_address (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 19) :
    SLHDSA.forsNodeAdrs (address 0 tree 3 leaf 0 0) 0 index.toNat =
      ShrincsBoundedAddress.address19 0 tree 3 leaf 0 index := by
  simp [SLHDSA.forsNodeAdrs, SLHDSA.Adrs.setTypeAndClear, SLHDSA.Adrs.setKeyPairAddress,
    SLHDSA.Adrs.getKeyPairAddress, SLHDSA.Adrs.setTreeHeight, SLHDSA.Adrs.setTreeIndex,
    address, ShrincsBoundedAddress.address19, SLHDSA.AddrType.toCode]

theorem compression_address (tree : BitVec 36) (leaf : BitVec 9) :
    SLHDSA.forsPkAdrs (address 0 tree 3 leaf 0 0) = address 0 tree 4 leaf 0 0 := by
  simp [SLHDSA.forsPkAdrs, SLHDSA.Adrs.setTypeAndClear, SLHDSA.Adrs.setKeyPairAddress,
    SLHDSA.Adrs.getKeyPairAddress, address, SLHDSA.AddrType.toCode]

def rootAt (hash : Hash) (source : MachineState)
    (tree : BitVec 36) (leaf : BitVec 9) (i : Fin 8) (idx : Nat) : ShrincsSha2.Node :=
  PerfectMerkleTree.climb
    (SLHDSA.forsNodeHash (publicPrimitives hash) ShrincsMachine.publicSeed
      (address 0 tree 3 leaf 0 0)) idx
    ((publicPrimitives hash).F ShrincsMachine.publicSeed
      (SLHDSA.forsNodeAdrs (address 0 tree 3 leaf 0 0) 0 idx)
      (ShrincsSignatureMemory.forsTree source i).sk)
    (ShrincsSignatureMemory.forsTree source i).auth.toList

theorem expected_root (hash : Hash) (source : MachineState) (a : BitVec 256)
    (tree : BitVec 36) (leaf : BitVec 9) (i : Fin 8) :
    ShrincsForsRecoveredRoots.expected hash source a tree leaf i =
      (ShrincsForsSecurity.recoveredRoots (publicPrimitives hash) ShrincsMachine.publicSeed
        (address 0 tree 3 leaf 0 0) (digestParts a).md.toList (signatureVector source))[i.val] := by
  have he : ShrincsForsRecoveredRoots.expected hash source a tree leaf i =
      rootAt hash source tree leaf i (globalBits a i).toNat := by
    unfold ShrincsForsRecoveredRoots.expected rootAt
    rw [node_address]
  have hr : (ShrincsForsSecurity.recoveredRoots (publicPrimitives hash) ShrincsMachine.publicSeed
      (address 0 tree 3 leaf 0 0) (digestParts a).md.toList (signatureVector source))[i.val] =
      rootAt hash source tree leaf i (i.val * 2^ShrincsSha2.params.a +
        SLHDSA.forsIdx ShrincsSha2.params (digestParts a).md.toList i.val) := by
    simp only [ShrincsForsSecurity.recoveredRoots, ShrincsForsSecurity.index,
      Vector.getElem_ofFn, signatureVector]
    rfl
  have hi := congrArg (rootAt hash source tree leaf i) (ShrincsForsDecodedIndices.global_spec a i)
  exact (he.trans hi).trans hr.symm

theorem address_key (tree : BitVec 36) (leaf : BitVec 9) :
    ShrincsSha2.primitives.core.adrsToKey (address 0 tree 4 leaf 0 0) =
      ShrincsRawOracle.addressBytes (address 0 tree 4 leaf 0 0) := by
  have ht := tree.isLt
  have hk := leaf.isLt
  apply SLHDSA.Concrete.sha2AdrsKey_eq_compressed
  · simp [address, SLHDSA.Adrs.isCanonical, SLHDSA.Adrs.Fits, SLHDSA.AddrType.ofCode]
    omega
  all_goals
    simp only [address, SLHDSA.Adrs.Fits]
    norm_num
    omega

private theorem id_map_apply {α β : Type} (f : α → β) (x : Id α) : f <$> x = f x := rfl

theorem public_compress (hash : Hash) (tree : BitVec 36)
    (leaf : BitVec 9) (nodes : List ShrincsSha2.Node) :
    (publicPrimitives hash).Tl ShrincsMachine.publicSeed (address 0 tree 4 leaf 0 0) nodes =
      ShrincsBytes.unpack ((hash (ShrincsRawOracle.request (.publicHash
        (.thash ShrincsMachine.publicSeed
          (ShrincsRawOracle.addressBytes (address 0 tree 4 leaf 0 0)) nodes)))).extractLsb' 0 128) := by
  change (ShrincsWotsSecurity.rawPrimitives hash).Tl ShrincsMachine.publicSeed
    (address 0 tree 4 leaf 0 0) nodes = _
  simp only [SLHDSA.Primitives.Tl, ShrincsWotsSecurity.rawPrimitives,
    ShrincsFullOracle.FixedAnswer.primitives, ShrincsRawOracle.answers,
    ShrincsRawOracle.handler, simulateQ_map, simulateQ_HasQuery_query, id_map_apply,
    ShrincsRawOracle.output]
  rw [address_key]

private theorem ofFn_get {α : Type} {n : Nat} (v : Vector α n) :
    List.ofFn (fun i : Fin n => v[i.val]) = v.toList := by
  have h : Vector.ofFn (fun i : Fin n => v[i.val]) = v := Vector.ofFn_getElem
  exact Vector.toList_ofFn.symm.trans (congrArg Vector.toList h)

theorem result_node (hash : Hash) (s source : MachineState) (a : BitVec 256)
    (tree : BitVec 36) (leaf : BitVec 9) (hs : ShrincsForsLoopInvariant.Invariant 0 s)
    (ht : s.getReg .x8 = tree.setWidth 64) (hl : s.getReg .x9 = leaf.setWidth 64)
    (hi : ∀ j, ShrincsForsLeafCall.globalIndex s j = (globalBits a j).setWidth 64)
    (hm : ∀ addr : Word, addr.toNat < 6000 → s.getMem addr = source.getMem addr) :
    ShrincsBytes.unpack (currentNode (ShrincsForsExecution.result hash s)) =
      SLHDSA.forsPkFromSig (publicPrimitives hash) (signatureVector source)
        (digestParts a).md.toList ShrincsMachine.publicSeed (address 0 tree 3 leaf 0 0) := by
  let t := (ShrincsForsLoopExecution.run hash 8 0 s).state
  have initial : ShrincsForsRecoveredRoots.Values hash source a tree leaf 0 s :=
    ⟨hs, ht, hl, hi, hm, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  have hv := ShrincsForsRecoveredRoots.loop_values hash source a tree leaf 8 0 s (by decide) initial
  have hn : (List.ofFn fun i : Fin 8 => ShrincsBytes.unpack (ShrincsForsCompression.node t i)) =
      (ShrincsForsSecurity.recoveredRoots (publicPrimitives hash) ShrincsMachine.publicSeed
        (address 0 tree 3 leaf 0 0) (digestParts a).md.toList (signatureVector source)).toList := by
    apply Eq.trans _ (ofFn_get _)
    apply congrArg List.ofFn
    funext i
    exact (hv.nodes i i.isLt).trans (expected_root hash source a tree leaf i)
  have hq : ShrincsForsExecution.rootsQuery hash s =
      ShrincsRawOracle.request (.publicHash (.thash ShrincsMachine.publicSeed
        (ShrincsRawOracle.addressBytes (address 0 tree 4 leaf 0 0))
        (ShrincsForsSecurity.recoveredRoots (publicPrimitives hash) ShrincsMachine.publicSeed
          (address 0 tree 3 leaf 0 0) (digestParts a).md.toList (signatureVector source)).toList)) := by
    rw [ShrincsForsExecution.rootsQuery, ShrincsForsRootsHash.frame_query]
    have h := ShrincsForsCompression.query t tree leaf hv.treeReg hv.leafReg
    rw [hn] at h
    exact h
  have hr : currentNode (ShrincsForsExecution.result hash s) =
      (hash (ShrincsForsExecution.rootsQuery hash s)).extractLsb' 0 128 :=
    ShrincsForsRootsReturn.returned_node _ _
  rw [hr, hq, ← public_compress, SLHDSA.forsPkFromSig_eq_tl, compression_address]
  rfl

end ShrincsGolfCandidate.ShrincsForsRefinement
#print axioms ShrincsGolfCandidate.ShrincsForsRefinement.result_node
