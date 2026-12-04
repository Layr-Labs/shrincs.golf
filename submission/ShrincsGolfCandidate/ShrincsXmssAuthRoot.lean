import ShrincsGolfCandidate.ShrincsAuthBoundedContext
import ShrincsGolfCandidate.ShrincsXmssAuthExecution
import ShrincsGolfCandidate.ShrincsHypertreeInputMemory
import ShrincsGolfCandidate.ShrincsForsAuthRoot

/-! The compiled nine-level XMSS loop hashes the loaded authentication path
with the bounded address of the current hypertree layer. -/
namespace ShrincsGolfCandidate.ShrincsXmssAuthRoot
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsForsAuthStep (currentNode siblingNode)
open ShrincsForsAuthRoot (inputNode)
open ShrincsXmssAuthInvariant (Invariant)
open ShrincsAuthBoundedContext (Parameters)
open ShrincsForsAuthIteration ShrincsForsAuthCost
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def nodeRequest (layer : BitVec 3) (tree : BitVec 36) (level : Nat)
    (index : BitVec 17) (node sibling : Bytes 16) : ShrincsRawOracle.TypedRequest :=
  .publicHash (.thash ShrincsMachine.publicSeed
    (ShrincsRawOracle.addressBytes (ShrincsBoundedAddress.address layer tree 2 0
      (BitVec.ofNat 6 (level+1)) (index >>> 1)))
    (if index.setWidth 64 &&& 1 = 0 then
      [ShrincsBytes.unpack node, ShrincsBytes.unpack sibling]
     else [ShrincsBytes.unpack sibling, ShrincsBytes.unpack node]))

def climb (layer : BitVec 3) (tree : BitVec 36) (siblings : Nat → Bytes 16) :
    Nat → Nat → BitVec 17 → Bytes 16 → OracleComp HashSpec (Bytes 16)
  | 0, _, _, node => pure node
  | n+1, level, index, node => do
      let answer ← OracleSpec.query (spec := HashSpec)
        (ShrincsRawOracle.request (nodeRequest layer tree level index node (siblings level)))
      climb layer tree siblings n (level+1) (index >>> 1) (answer.extractLsb' 0 128)

theorem sibling_eq (s input : MachineState) (base level : Nat)
    (h : Invariant base level s) (hl : level < 9) (hb : base+144 ≤ 6000)
    (hm : ∀ a : Word, a.toNat < 6000 → s.getMem a = input.getMem a) :
    siblingNode s = inputNode input base level := by
  unfold siblingNode inputNode
  rw [ShrincsForsAuthBounds.sibling_address s base ⟨level, by omega⟩ h.path h.position]
  have ha : BitVec.ofNat 64 (base+16*level) + 8 =
      BitVec.ofNat 64 (base+16*level+8) := by
    change BitVec.ofNat 64 (base+16*level) + BitVec.ofNat 64 8 = _
    rw [← BitVec.ofNat_add]
  rw [ha, hm _ (by simp only [BitVec.toNat_ofNat]; omega),
    hm _ (by simp only [BitVec.toNat_ofNat]; omega)]

theorem query_for_level (s input : MachineState) (base level : Nat)
    (layer : BitVec 3) (tree : BitVec 36) (index : BitVec 17)
    (h : Invariant base level s) (hl : level < 9) (hb : base+144 ≤ 6000)
    (hp : Parameters s layer tree 2 0) (hi : s.getReg .x14 = index.setWidth 64)
    (hm : ∀ a : Word, a.toNat < 6000 → s.getMem a = input.getMem a) :
    ShrincsForsAuthHashFrame.pairQuery (ShrincsForsAuthSelect.selected s) =
      ShrincsRawOracle.request (nodeRequest layer tree level index (currentNode s)
        (inputNode input base level)) := by
  have hh : s.getReg .x23 = (BitVec.ofNat 6 (level+1)).setWidth 64 := by
    rw [h.height]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth_of_le (by decide : 6 ≤ 64), BitVec.toNat_ofNat]
    omega
  rw [ShrincsAuthBoundedContext.query_eq s layer tree 2 0 _ index hp hh hi]
  simp only [ShrincsAuthBoundedContext.typedRequest, ShrincsForsAuthStep.children,
    nodeRequest, hi, sibling_eq s input base level h hl hb hm]

theorem walk_root (hash : Hash) (n : Nat) (s input : MachineState) (base level : Nat)
    (layer : BitVec 3) (tree : BitVec 36) (index : BitVec 17)
    (hlen : level+n ≤ 9) (h : Invariant base level s) (hb : base+144 ≤ 6000)
    (hp : Parameters s layer tree 2 0) (hi : s.getReg .x14 = index.setWidth 64)
    (hm : ∀ a : Word, a.toNat < 6000 → s.getMem a = input.getMem a) :
    currentNode (evalWithAnswerFn hash (walk n s)).state =
      evalWithAnswerFn hash (climb layer tree (inputNode input base) n level index (currentNode s)) := by
  induction n generalizing s level index with
  | zero => rfl
  | succ n ih =>
    have hq := query_for_level s input base level layer tree index h (by omega) hb hp hi hm
    simp (config := { zeta := false, zetaDelta := false }) only
      [walk, climb, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    rw [hq]
    let answer := evalWithAnswerFn hash (OracleSpec.query (spec := HashSpec)
      (ShrincsRawOracle.request (nodeRequest layer tree level index (currentNode s)
        (inputNode input base level))))
    have hn := ShrincsXmssAuthInvariant.next_invariant base level s answer (by omega) h
    have hm' : ∀ a : Word, a.toNat < 6000 →
        (afterIteration s answer).getMem a = input.getMem a := by
      intro a ha
      rw [ShrincsForsAuthInputMemory.iteration_input s answer a ha, hm a ha]
    have hr := ih (afterIteration s answer) (level+1) (index >>> 1) (by omega) hn
      (ShrincsAuthBoundedContext.parameters_next s answer layer tree 2 0 hp)
      (by rw [iteration_index, hi, ShrincsForsAuthStep.parent_word]) hm'
    have hv : currentNode (afterIteration s answer) = answer.extractLsb' 0 128 :=
      iteration_node s answer
    rw [hv] at hr
    exact hr

def prepared (s : MachineState) : MachineState :=
  ShrincsXmssAuthSetup.setup.res.toState (ShrincsXmssAuthExecution.called s)

theorem prepared_parameters (s : MachineState) (layer : BitVec 3) (tree : BitVec 36)
    (hl : s.getReg .x18 = layer.setWidth 64) (ht : s.getReg .x8 = tree.setWidth 64) :
    Parameters (prepared s) layer tree 2 0 := by
  have h := ShrincsXmssAuthSetup.saved_arguments (ShrincsXmssAuthExecution.called s)
  exact ⟨h.2.1.trans hl, h.2.2.1.trans ht, h.2.2.2.1.trans rfl, h.2.2.2.2.trans rfl⟩

theorem prepared_node (s : MachineState) : currentNode (prepared s) = currentNode s := rfl

theorem prepared_input (s : MachineState) (a : Word) (ha : a.toNat < 6000) :
    (prepared s).getMem a = s.getMem a :=
  (ShrincsHypertreeInputMemory.auth_setup_input _ a ha).trans
    (ShrincsHypertreeInputMemory.auth_call_input s a ha)

/-- Every loaded sibling is used in order, and the returned node is the
corresponding sequence of nine domain-separated hashes. -/
theorem returned_root (hash : Hash) (s : MachineState) (base : Nat)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9)
    (hb : base+704 ≤ 6000) (hs : s.getReg .x27 = BitVec.ofNat 64 base)
    (hl : s.getReg .x18 = layer.setWidth 64) (ht : s.getReg .x8 = tree.setWidth 64)
    (hk : s.getReg .x9 = leaf.setWidth 64) :
    currentNode (ShrincsXmssAuthExecution.returned hash s) =
      evalWithAnswerFn hash (climb layer tree (inputNode s (base+560)) 9 0
        (leaf.setWidth 17) (currentNode s)) := by
  have hi : (prepared s).getReg .x14 = (leaf.setWidth 17).setWidth 64 := by
    change s.getReg .x9 = _
    rw [hk]
    simp only [BitVec.setWidth_setWidth (by decide : ¬(17 < 9 ∧ 17 < 64))]
  have h := walk_root hash 9 (prepared s) s (base+560) 0 layer tree (leaf.setWidth 17)
    (by decide)
    (ShrincsXmssAuthInvariant.setup_invariant (base+560) _
      (ShrincsXmssAuthExecution.auth_pointer s base hs)) (by omega)
    (prepared_parameters s layer tree hl ht) hi (prepared_input s)
  rw [prepared_node] at h
  have he := ShrincsForsAuthExit.preserved_node (ShrincsXmssAuthExecution.trace hash s).state
  exact (congrArg₂ BitVec.append he.2 he.1).trans h

end ShrincsGolfCandidate.ShrincsXmssAuthRoot
#print axioms ShrincsGolfCandidate.ShrincsXmssAuthRoot.returned_root
