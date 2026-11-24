import ShrincsGolfCandidate.ShrincsSignForsSiblingReference
import ShrincsGolfCandidate.ShrincsSignForsStoreMemory
import ShrincsGolfCandidate.ShrincsSignForsSignatureValues
import ShrincsGolfCandidate.ShrincsSignatureMemory
/-! Values in all thirteen authentication slots of a compiled FORS signature. -/
namespace ShrincsGolfCandidate.ShrincsSignForsSiblingPathValues
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsSiblingArguments (siblingIndex)
open ShrincsSignForsSiblingReference (auth_get globalIndex global_bound)
open ShrincsSignForsSignatureValues (nodeAt)
open ShrincsSignChainResult (seed)
open ShrincsSignForsTreeRefinement (reference)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

def slot (j : Fin 10) (level : Nat) : Nat := 256+224*j.val+16*level

structure Context (tree : BitVec 36) (leaf : BitVec 9) (selected : Nat) (s : MachineState) : Prop where
  treeReg : s.getReg .x8 = tree.setWidth 64
  leafReg : s.getReg .x9 = leaf.setWidth 64
  selectedReg : s.getReg .x27 = BitVec.ofNat 64 selected

structure Arguments (tree : BitVec 36) (leaf : BitVec 9) (selected level : Nat) (s : MachineState) : Prop where
  treeReg : s.getReg .x10 = tree.setWidth 64
  leafReg : s.getReg .x11 = leaf.setWidth 64
  siblingReg : s.getReg .x13 = BitVec.ofNat 64 (siblingIndex selected level)

theorem iteration_context (hash : Hash) (j : Fin 10) (level : Fin 13) (s : MachineState)
    (tree : BitVec 36) (leaf : BitVec 9) (selected : Nat) (hs : Context tree leaf selected s) :
    Context tree leaf selected (ShrincsSignForsSiblingIteration.result hash j level s) :=
  ⟨(ShrincsSignForsLoopPreserved.iteration hash j level s 0).trans hs.treeReg,
   (ShrincsSignForsLoopPreserved.iteration hash j level s 1).trans hs.leafReg,
   (ShrincsSignForsLoopPreserved.iteration hash j level s 8).trans hs.selectedReg⟩

theorem iteration_seed (hash : Hash) (j : Fin 10) (level : Fin 13) (s : MachineState) :
    seed (ShrincsSignForsSiblingIteration.result hash j level s) = seed s := by
  unfold seed
  rw [ShrincsSignForsStoreMemory.auth_iteration hash j level s 136#64 (by decide) (Or.inl (by dsimp; omega)),
    ShrincsSignForsStoreMemory.auth_iteration hash j level s 128#64 (by decide) (Or.inl (by dsimp; omega))]

theorem prior_slot (hash : Hash) (j : Fin 10) (level : Fin 13) (s : MachineState)
    (k : Nat) (hk : k < level.val) :
    nodeAt (ShrincsSignForsSiblingIteration.result hash j level s) (slot j k) = nodeAt s (slot j k) := by
  have hj := j.isLt
  have hl := level.isLt
  have mem (b : Nat) (hb : b < 256+224*j.val+16*level.val) :
      (ShrincsSignForsSiblingIteration.result hash j level s).getMem (BitVec.ofNat 64 b) =
        s.getMem (BitVec.ofNat 64 b) := by
    have hn : (BitVec.ofNat 64 b).toNat = b := Nat.mod_eq_of_lt (by omega)
    exact ShrincsSignForsStoreMemory.auth_iteration hash j level s (BitVec.ofNat 64 b)
      (by rw [hn]; omega) (Or.inl (hn.trans_lt hb))
  exact congrArg ShrincsBytes.unpack (congrArg₂ BitVec.append
    (mem (slot j k+8) (by unfold slot; omega)) (mem (slot j k) (by unfold slot; omega)))

def Prefix (hash : Hash) (j : Fin 10) (sk : ShrincsSha2.Node) (tree : BitVec 36) (leaf : BitVec 9)
    (selected level : Nat) (s : MachineState) : Prop :=
  ∀ k, k < level → nodeAt s (slot j k) = reference hash sk tree leaf k (siblingIndex selected k)

theorem prefix_iteration (hash : Hash) (j : Fin 10) (sk : ShrincsSha2.Node) (tree : BitVec 36)
    (leaf : BitVec 9) (selected : Nat) (hsel : selected < 2^17) (level : Fin 13) (s : MachineState)
    (hsk : seed s = sk) (ha : Arguments tree leaf selected level.val s)
    (hp : Prefix hash j sk tree leaf selected level.val s) :
    Prefix hash j sk tree leaf selected (level.val+1) (ShrincsSignForsSiblingIteration.result hash j level s) := by
  intro k hk
  by_cases h : k < level.val
  · exact (prior_slot hash j level s k h).trans (hp k h)
  · have he : k = level.val := by omega
    subst k
    have hv := ShrincsSignForsSignatureValues.auth_node hash j level s tree leaf ha.treeReg ha.leafReg
      _ (ShrincsSignForsSiblingArguments.sibling_bound selected level.val hsel level.isLt) ha.siblingReg
    rwa [hsk] at hv

theorem prefix_loop (hash : Hash) (j : Fin 10) (sk : ShrincsSha2.Node) (tree : BitVec 36)
    (leaf : BitVec 9) (selected : Nat) (hsel : selected < 2^17) (n i : Nat) (hn : i+n ≤ 13)
    (s : MachineState) (hsk : seed s = sk) (hc : Context tree leaf selected s)
    (ha : i < 13 → Arguments tree leaf selected i s) (hp : Prefix hash j sk tree leaf selected i s) :
    Prefix hash j sk tree leaf selected (i+n) (ShrincsSignForsSiblingLoop.run hash j n i s) := by
  induction n generalizing i s with
  | zero => simpa only [Nat.add_zero,ShrincsSignForsSiblingLoop.run] using hp
  | succ n ih =>
    have hi : i < 13 := by omega
    let level : Fin 13 := ⟨i,hi⟩
    let t := ShrincsSignForsSiblingIteration.result hash j level s
    have next : i+1 < 13 → Arguments tree leaf selected (i+1) t := by
      intro hn'
      have h := ShrincsSignForsSiblingArguments.next_call hash j ⟨i,by omega⟩ s selected hsel hc.selectedReg
      exact ⟨h.1.trans hc.treeReg,h.2.1.trans hc.leafReg,h.2.2⟩
    have done := ih (i+1) (by omega) t ((iteration_seed hash j level s).trans hsk)
      (iteration_context hash j level s tree leaf selected hc) next
      (prefix_iteration hash j sk tree leaf selected hsel level s hsk (ha hi) hp)
    rw [ShrincsSignForsSiblingLoop.run, dif_pos hi]
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using done

theorem path_nodes (hash : Hash) (j : Fin 10) (tree : BitVec 36) (leaf : BitVec 9)
    (selected : Nat) (hsel : selected < 2^17) (s : MachineState)
    (hc : Context tree leaf selected s) (ha : Arguments tree leaf selected 0 s) (k : Fin 13) :
    nodeAt (ShrincsSignForsSiblingLoop.run hash j 13 0 s) (slot j k.val) =
      reference hash (seed s) tree leaf k.val (siblingIndex selected k.val) :=
  prefix_loop hash j (seed s) tree leaf selected hsel 13 0 (by decide) s rfl hc (fun _ => ha)
    (fun _ h => (Nat.not_lt_zero _ h).elim) k.val k.isLt

theorem path_auth (hash : Hash) (j : Fin 10) (tree : BitVec 36) (leaf : BitVec 9)
    (selected : Nat) (hsel : selected < 2^17) (s : MachineState)
    (hc : Context tree leaf selected s) (ha : Arguments tree leaf selected 0 s) (k : Fin 13) :
    let adrs := ShrincsSignForsTreeIndices.baseAddress tree leaf
    nodeAt (ShrincsSignForsSiblingLoop.run hash j 13 0 s) (slot j k.val) =
      (PerfectMerkleTree.intrinsicAuthPath
        (SLHDSA.forsLeaf (ShrincsWotsSecurity.rawPrimitives hash) (seed s) ShrincsMachine.publicSeed adrs)
        (SLHDSA.forsNodeHash (ShrincsWotsSecurity.rawPrimitives hash) ShrincsMachine.publicSeed adrs)
        selected 13)[k.val] :=
  (path_nodes hash j tree leaf selected hsel s hc ha k).trans (auth_get _ _ selected 13 k.val k.isLt).symm

theorem fors_sign_auth (hash : Hash) (j : Fin 10) (tree : BitVec 36) (leaf : BitVec 9)
    (md : List SLHDSA.Byte) (s : MachineState)
    (hc : Context tree leaf (globalIndex md j) s) (ha : Arguments tree leaf (globalIndex md j) 0 s)
    (k : Fin 13) :
    nodeAt (ShrincsSignForsSiblingLoop.run hash j 13 0 s) (slot j k.val) =
      ((SLHDSA.forsSign (ShrincsWotsSecurity.rawPrimitives hash) md (seed s) ShrincsMachine.publicSeed
        (ShrincsSignForsTreeIndices.baseAddress tree leaf))[j.val]'j.isLt).auth[k.val]'k.isLt := by
  rw [SLHDSA.forsSign_eq_ofFn, Vector.getElem_ofFn]
  exact path_auth hash j tree leaf (globalIndex md j) (global_bound md j) s hc ha k

theorem signature_auth (hash : Hash) (j : Fin 10) (tree : BitVec 36) (leaf : BitVec 9)
    (md : List SLHDSA.Byte) (s : MachineState)
    (hc : Context tree leaf (globalIndex md j) s) (ha : Arguments tree leaf (globalIndex md j) 0 s) :
    (ShrincsSignatureMemory.forsTree (ShrincsSignForsSiblingLoop.run hash j 13 0 s) j).auth =
      ((SLHDSA.forsSign (ShrincsWotsSecurity.rawPrimitives hash) md (seed s) ShrincsMachine.publicSeed
        (ShrincsSignForsTreeIndices.baseAddress tree leaf))[j.val]'j.isLt).auth := by
  apply Vector.ext
  intro k hk
  simp only [ShrincsSignatureMemory.forsTree, Vector.getElem_ofFn]
  exact fors_sign_auth hash j tree leaf md s hc ha ⟨k,hk⟩

end ShrincsGolfCandidate.ShrincsSignForsSiblingPathValues
#print axioms ShrincsGolfCandidate.ShrincsSignForsSiblingPathValues.path_auth
#print axioms ShrincsGolfCandidate.ShrincsSignForsSiblingPathValues.signature_auth
