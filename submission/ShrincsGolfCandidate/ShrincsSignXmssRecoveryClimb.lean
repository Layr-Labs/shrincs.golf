import ShrincsGolfCandidate.ShrincsXmssAuthRefinement
import ShrincsGolfCandidate.ShrincsSignAuthInputMemory
import ShrincsGolfCandidate.ShrincsSignAuthBoundedContext
import ShrincsGolfCandidate.ShrincsSignXmssRecovery
/-! Signing XMSS authentication computes the typed nine-level Merkle climb. -/
namespace ShrincsGolfCandidate.ShrincsSignXmssRecoveryClimb
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsForsAuthStep (currentNode)
open ShrincsForsAuthRoot (inputNode)
open ShrincsSignXmssAuthInvariant (Invariant)
open ShrincsSignAuthBoundedContext (Parameters siblingNode)
open ShrincsXmssAuthRoot (nodeRequest climb)
open ShrincsSignAuthIteration ShrincsSignAuthCost
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem sibling_eq (s input : MachineState) (base level : Nat)
    (h : Invariant base level s) (hl : level < 9) (hb : base+144 ≤ 6000)
    (hm : ∀ a : Word, a.toNat < 6000 → s.getMem a = input.getMem a) :
    siblingNode s = inputNode input base level := by
  unfold siblingNode inputNode
  rw [ShrincsSignAuthBounds.sibling_address s base ⟨level, by omega⟩ h.path h.position]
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
    ShrincsSignAuthHashFrame.pairQuery (ShrincsSignAuthSelect.selected s) =
      ShrincsRawOracle.request (nodeRequest layer tree level index (currentNode s)
        (inputNode input base level)) := by
  have hh : s.getReg .x23 = (BitVec.ofNat 6 (level+1)).setWidth 64 := by
    rw [h.height]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth_of_le (by decide : 6 ≤ 64), BitVec.toNat_ofNat]
    omega
  rw [ShrincsSignAuthBoundedContext.query_eq s layer tree 2 0 _ index hp hh hi]
  simp only [ShrincsSignAuthBoundedContext.typedRequest, ShrincsSignAuthBoundedContext.children,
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
    have hn := ShrincsSignXmssAuthInvariant.next_invariant base level s answer (by omega) h
    have hm' : ∀ a : Word, a.toNat < 6000 →
        (afterIteration s answer).getMem a = input.getMem a := by
      intro a ha
      rw [ShrincsSignAuthInputMemory.iteration_input s answer a ha, hm a ha]
    have hr := ih (afterIteration s answer) (level+1) (index >>> 1) (by omega) hn
      (ShrincsSignAuthBoundedContext.parameters_next s answer layer tree 2 0 hp)
      (by rw [iteration_index, hi, ShrincsForsAuthStep.parent_word]) hm'
    have hv : currentNode (afterIteration s answer) = answer.extractLsb' 0 128 :=
      iteration_node s answer
    rw [hv] at hr
    exact hr

end ShrincsGolfCandidate.ShrincsSignXmssRecoveryClimb
#print axioms ShrincsGolfCandidate.ShrincsSignXmssRecoveryClimb.walk_root
