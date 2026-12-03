import ShrincsGolfCandidate.ShrincsSignForsLeafContext
import ShrincsGolfCandidate.ShrincsSignChainResult
/-! Functional correctness of every compiled signing FORS leaf. -/
namespace ShrincsGolfCandidate.ShrincsSignForsLeafRefinement
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsLeaf (firstAnswer secondAnswer result)
open ShrincsSignChainResult (seed)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

private theorem id_map_apply {α β : Type} (f : α → β) (x : Id α) : f <$> x = f x := rfl

private theorem address_key (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 19) :
    ShrincsSha2.primitives.core.adrsToKey (ShrincsBoundedAddress.address19 0 tree 3 leaf 0 index) =
      ShrincsRawOracle.addressBytes (ShrincsBoundedAddress.address19 0 tree 3 leaf 0 index) := by
  apply SLHDSA.Concrete.sha2AdrsKey_eq_compressed
  · have ht := tree.isLt
    have hl := leaf.isLt
    have hi := index.isLt
    simp [ShrincsBoundedAddress.address19, SLHDSA.Adrs.isCanonical, SLHDSA.Adrs.Fits, SLHDSA.AddrType.ofCode]
    omega
  · rfl
  · have ht := tree.isLt
    simp only [ShrincsBoundedAddress.address19, SLHDSA.Adrs.Fits]
    norm_num
    omega

private theorem raw_secret (hash : Hash) (sk : ShrincsSha2.Node)
    (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 19) :
    (ShrincsWotsSecurity.rawPrimitives hash).PRF ShrincsMachine.publicSeed sk
      (ShrincsBoundedAddress.address19 0 tree 6 leaf 0 index) =
      ShrincsBytes.unpack ((hash (ShrincsRawOracle.request (.prf ShrincsMachine.publicSeed sk
        (ShrincsBoundedAddress.address19 0 tree 6 leaf 0 index)))).extractLsb' 0 128) := by
  simp only [ShrincsWotsSecurity.rawPrimitives, ShrincsFullOracle.FixedAnswer.primitives,
    ShrincsRawOracle.answers, ShrincsRawOracle.handler, simulateQ_map,
    simulateQ_HasQuery_query, id_map_apply, ShrincsRawOracle.output]

private theorem raw_leaf (hash : Hash) (value : ShrincsSha2.Node)
    (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 19) :
    (ShrincsWotsSecurity.rawPrimitives hash).F ShrincsMachine.publicSeed
      (ShrincsBoundedAddress.address19 0 tree 3 leaf 0 index) value =
      ShrincsBytes.unpack ((hash (ShrincsRawOracle.request (.publicHash
        (.thash ShrincsMachine.publicSeed
          (ShrincsRawOracle.addressBytes (ShrincsBoundedAddress.address19 0 tree 3 leaf 0 index))
          [value])))).extractLsb' 0 128) := by
  simp only [SLHDSA.Primitives.F, ShrincsWotsSecurity.rawPrimitives,
    ShrincsFullOracle.FixedAnswer.primitives, ShrincsRawOracle.answers,
    ShrincsRawOracle.handler, simulateQ_map, simulateQ_HasQuery_query, id_map_apply,
    ShrincsRawOracle.output]
  rw [address_key]

theorem first_request (hash : Hash) (depth : Fin 16) (s : MachineState)
    (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 19)
    (htree : s.getReg .x10 = tree.setWidth 64) (hleaf : s.getReg .x11 = leaf.setWidth 64)
    (hi : s.getReg .x13 = index.setWidth 64) :
    firstAnswer hash depth s = hash (ShrincsRawOracle.request (.prf ShrincsMachine.publicSeed (seed s)
      (ShrincsBoundedAddress.address19 0 tree 6 leaf 0 index))) := by
  unfold firstAnswer
  rw [ShrincsSignForsSecretContext.query depth s tree leaf index htree hleaf hi]
  exact evalWithAnswerFn_query _ _

theorem first_value (hash : Hash) (depth : Fin 16) (s : MachineState)
    (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 19)
    (htree : s.getReg .x10 = tree.setWidth 64) (hleaf : s.getReg .x11 = leaf.setWidth 64)
    (hi : s.getReg .x13 = index.setWidth 64) :
    ShrincsBytes.unpack ((firstAnswer hash depth s).extractLsb' 0 128) =
      (ShrincsWotsSecurity.rawPrimitives hash).PRF ShrincsMachine.publicSeed (seed s)
        (ShrincsBoundedAddress.address19 0 tree 6 leaf 0 index) :=
  (congrArg (fun a : BitVec 256 => ShrincsBytes.unpack (n := 16) (a.extractLsb' 0 128))
    (first_request hash depth s tree leaf index htree hleaf hi)).trans
    (raw_secret hash (seed s) tree leaf index).symm

theorem second_request (hash : Hash) (depth : Fin 16) (s : MachineState)
    (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 19)
    (htree : s.getReg .x10 = tree.setWidth 64) (hleaf : s.getReg .x11 = leaf.setWidth 64)
    (hi : s.getReg .x13 = index.setWidth 64) :
    secondAnswer hash depth s = hash (ShrincsRawOracle.request (.publicHash
      (.thash ShrincsMachine.publicSeed
        (ShrincsRawOracle.addressBytes (ShrincsBoundedAddress.address19 0 tree 3 leaf 0 index))
        [(ShrincsWotsSecurity.rawPrimitives hash).PRF ShrincsMachine.publicSeed (seed s)
          (ShrincsBoundedAddress.address19 0 tree 6 leaf 0 index)]))) := by
  unfold secondAnswer
  rw [ShrincsSignForsLeafContext.after_first_query hash depth s tree leaf index htree hleaf hi,
    first_value hash depth s tree leaf index htree hleaf hi]
  exact evalWithAnswerFn_query _ _

private theorem node_address (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 19) :
    SLHDSA.forsNodeAdrs (ShrincsBoundedAddress.address 0 tree 3 leaf 0 0) 0 index.toNat =
      ShrincsBoundedAddress.address19 0 tree 3 leaf 0 index := by
  simp [SLHDSA.forsNodeAdrs, SLHDSA.Adrs.setTypeAndClear, SLHDSA.Adrs.setKeyPairAddress,
    SLHDSA.Adrs.getKeyPairAddress, SLHDSA.Adrs.setTreeHeight, SLHDSA.Adrs.setTreeIndex,
    ShrincsBoundedAddress.address, ShrincsBoundedAddress.address19, SLHDSA.AddrType.toCode]

private theorem secret_address (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 19) :
    SLHDSA.forsSkAdrs (ShrincsBoundedAddress.address 0 tree 3 leaf 0 0) index.toNat =
      ShrincsBoundedAddress.address19 0 tree 6 leaf 0 index := by
  simp [SLHDSA.forsSkAdrs, SLHDSA.Adrs.setTypeAndClear, SLHDSA.Adrs.setKeyPairAddress,
    SLHDSA.Adrs.getKeyPairAddress, SLHDSA.Adrs.setTreeIndex,
    ShrincsBoundedAddress.address, ShrincsBoundedAddress.address19, SLHDSA.AddrType.toCode]

theorem result_node (hash : Hash) (depth : Fin 16) (s : MachineState)
    (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 19)
    (htree : s.getReg .x10 = tree.setWidth 64) (hleaf : s.getReg .x11 = leaf.setWidth 64)
    (hi : s.getReg .x13 = index.setWidth 64) :
    ShrincsBytes.unpack ((result hash depth s).getReg .x11 ++ (result hash depth s).getReg .x10) =
      SLHDSA.forsLeaf (ShrincsWotsSecurity.rawPrimitives hash) (seed s) ShrincsMachine.publicSeed
        (ShrincsBoundedAddress.address 0 tree 3 leaf 0 0) index.toNat := by
  have h := congrArg (fun v : Bytes 16 => ShrincsBytes.unpack v)
    (ShrincsSignForsReturnValues.leaf_node hash depth s)
  have ha := congrArg (fun a : BitVec 256 => ShrincsBytes.unpack (n := 16) (a.extractLsb' 0 128))
    (second_request hash depth s tree leaf index htree hleaf hi)
  rw [SLHDSA.forsLeaf_eq_f, SLHDSA.forsSkGenCore, node_address, secret_address, raw_leaf]
  exact h.trans ha

end ShrincsGolfCandidate.ShrincsSignForsLeafRefinement
#print axioms ShrincsGolfCandidate.ShrincsSignForsLeafRefinement.result_node
