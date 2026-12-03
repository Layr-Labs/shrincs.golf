import ShrincsGolfCandidate.ShrincsForsAuthRefinement
import ShrincsGolfCandidate.ShrincsSignAuthInputMemory
import ShrincsGolfCandidate.ShrincsSignAuthBoundedContext

/-! The compiled authentication loop computes the ordered sequence of typed node hashes. -/
namespace ShrincsGolfCandidate.ShrincsSignForsRecoveryClimb
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsForsAuthStep (currentNode)
open ShrincsForsAuthRoot (inputNode nodeRequest climb)
open ShrincsSignAuthBoundedContext
open ShrincsSignAuthInvariant
open ShrincsSignAuthIteration ShrincsSignAuthCost
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 100000

theorem sibling_eq (s input : MachineState) (base level : Nat)
    (h : Invariant base level s) (hl : level < 16) (hb : base + 256 ≤ 6000)
    (hm : ∀ a : Word, a.toNat < 6000 → s.getMem a = input.getMem a) :
    siblingNode s = inputNode input base level := by
  unfold siblingNode inputNode
  rw [ShrincsSignAuthBounds.sibling_address s base ⟨level, hl⟩ h.path h.position]
  have ha : BitVec.ofNat 64 (base + 16*level) + 8 =
      BitVec.ofNat 64 (base + 16*level + 8) := by
    change BitVec.ofNat 64 (base + 16*level) + BitVec.ofNat 64 8 = _
    rw [← BitVec.ofNat_add]
  rw [ha, hm _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
    hm _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]

theorem query_for_level (s input : MachineState) (base level : Nat)
    (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 19)
    (h : Invariant base level s) (hl : level < 16) (hb : base+256 ≤ 6000)
    (hp : Parameters s 0 tree 3 leaf) (hi : s.getReg .x14 = index.setWidth 64)
    (hm : ∀ a : Word, a.toNat < 6000 → s.getMem a = input.getMem a) :
    ShrincsSignAuthHashFrame.pairQuery (ShrincsSignAuthSelect.selected s) =
      ShrincsRawOracle.request (nodeRequest tree leaf level index (currentNode s)
        (inputNode input base level)) := by
  have hh : s.getReg .x23 = (BitVec.ofNat 6 (level+1)).setWidth 64 := by
    rw [h.height]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth_of_le (by decide : 6 ≤ 64), BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [query_eq19 s 0 tree 3 leaf _ index hp hh hi]
  simp only [typedRequest19, children, nodeRequest, ShrincsBoundedAddress.address19, ShrincsForsNodeAddress.nodeAddress, hi, sibling_eq s input base level h hl hb hm]
  rfl

theorem walk_root (hash : Hash) (n : Nat) (s input : MachineState) (base level : Nat)
    (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 19)
    (hlen : level+n ≤ 16) (h : Invariant base level s) (hb : base+256 ≤ 6000)
    (hp : Parameters s 0 tree 3 leaf) (hi : s.getReg .x14 = index.setWidth 64)
    (hm : ∀ a : Word, a.toNat < 6000 → s.getMem a = input.getMem a) :
    currentNode (evalWithAnswerFn hash (walk n s)).state =
      evalWithAnswerFn hash (climb tree leaf (inputNode input base) n level index (currentNode s)) := by
  induction n generalizing s level index with
  | zero => rfl
  | succ n ih =>
    have hq := query_for_level s input base level tree leaf index h (by omega) hb hp hi hm
    simp (config := { zeta := false, zetaDelta := false }) only [walk, climb, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    rw [hq]
    let answer := evalWithAnswerFn hash (OracleSpec.query (spec := HashSpec)
      (ShrincsRawOracle.request (nodeRequest tree leaf level index (currentNode s)
        (inputNode input base level))))
    have hn := next_invariant base level s answer (by omega) h
    have hm' : ∀ a : Word, a.toNat < 6000 →
        (afterIteration s answer).getMem a = input.getMem a := by
      intro a ha
      rw [ShrincsSignAuthInputMemory.iteration_input s answer a ha, hm a ha]
    have hr := ih (afterIteration s answer) (level+1) (index >>> 1) (by omega) hn
      (parameters_next s answer 0 tree 3 leaf hp) (by rw [iteration_index, hi, ShrincsForsAuthStep.parent_word19]) hm'
    have hv : currentNode (afterIteration s answer) = answer.extractLsb' 0 128 :=
      iteration_node s answer
    rw [hv] at hr
    exact hr

theorem thirteen_root (hash : Hash) (s : MachineState) (base : Nat)
    (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 19)
    (h : Invariant base 0 s) (hb : base+256 ≤ 6000)
    (hp : Parameters s 0 tree 3 leaf) (hi : s.getReg .x14 = index.setWidth 64) :
    currentNode (evalWithAnswerFn hash (walk 16 s)).state =
      evalWithAnswerFn hash (climb tree leaf (inputNode s base) 16 0 index (currentNode s)) :=
  walk_root hash 16 s s base 0 tree leaf index (by decide) h hb hp hi (fun _ _ => rfl)

end ShrincsGolfCandidate.ShrincsSignForsRecoveryClimb
#print axioms ShrincsGolfCandidate.ShrincsSignForsRecoveryClimb.query_for_level

#print axioms ShrincsGolfCandidate.ShrincsSignForsRecoveryClimb.thirteen_root
