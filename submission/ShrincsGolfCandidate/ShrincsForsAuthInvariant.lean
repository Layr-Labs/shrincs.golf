import ShrincsGolfCandidate.ShrincsForsAuthBounds

/-! An invariant for all thirteen compiled FORS authentication levels. -/
namespace ShrincsGolfCandidate.ShrincsForsAuthInvariant
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsForsAuthIteration ShrincsForsAuthBounds ShrincsForsAuthMemory
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384

structure Invariant (base level : Nat) (s : MachineState) : Prop where
  pc : s.pc = if level = 13 then 6848 else 6352
  stack : s.getReg .x2 = 16776000
  path : s.getMem 16776008#64 = BitVec.ofNat 64 base
  position : s.getReg .x24 = BitVec.ofNat 64 (2^32 + 16*level)
  remaining : s.getReg .x22 = BitVec.ofNat 64 (13-level)
  height : s.getReg .x23 = BitVec.ofNat 64 (level+1)

theorem next_invariant (base level : Nat) (s : MachineState) (a : BitVec 256)
    (hl : level < 13) (h : Invariant base level s) :
    Invariant base (level+1) (afterIteration s a) := by
  constructor
  · rw [iteration_pc s a (13-level) (by omega) (by omega) h.remaining]
    have heq : 13-level = 1 ↔ level+1 = 13 := by omega
    simp only [heq]
  · exact iteration_sp s a
  · rw [same_base, h.path]
  · exact next_position s a level h.position
  · rw [(iteration_counters s a).1, h.remaining]
    change BitVec.ofNat 64 (13-level) - BitVec.ofNat 64 1 = _
    rw [BitVec.ofNat_sub_ofNat_of_le (13-level) 1 (by decide) (by omega)]
    congr 1
  · rw [(iteration_counters s a).2.1, h.height]
    change BitVec.ofNat 64 (level+1) + BitVec.ofNat 64 1 = _
    rw [← BitVec.ofNat_add]

theorem safe_at_level (base level : Nat) (s : MachineState)
    (hl : level < 13) (h : Invariant base level s)
    (hsize : base + 208 ≤ 6000) (halign : base % 8 = 0) :
    (siblingAddress s).toNat ≤ 5984 ∧ (siblingAddress s).toNat % 8 = 0 :=
  sibling_safe s base ⟨level, hl⟩ hsize halign h.path h.position

/-- At level thirteen the loop has consumed every sibling and taken its exit. -/
theorem finished (base : Nat) (s : MachineState) (h : Invariant base 13 s) :
    s.pc = 6848 ∧ s.getReg .x22 = 0 ∧ s.getReg .x23 = 14 := by
  exact ⟨by simpa using h.pc, h.remaining, h.height⟩

/-- The compiled thirteen-level prologue establishes the invariant. -/
theorem setup_invariant (base : Nat) (s : MachineState)
    (hp : s.getReg .x12 = BitVec.ofNat 64 base) :
    Invariant base 0 (ShrincsForsAuthSetup.setup.res.toState s) := by
  constructor
  · rfl
  · rfl
  · exact (ShrincsForsAuthSetup.saved_arguments s).1.trans hp
  · rfl
  · rfl
  · rfl

/-- The actual first FORS call points to the first authentication node at byte 256. -/
theorem first_path_invariant (s : MachineState) (a : BitVec 256) :
    Invariant 256 0
      (ShrincsForsAuthSetup.setup.res.toState
        (ShrincsForsAuthEntry.callAuth.res.toState (ShrincsVerifyHashReturn.returned s a))) :=
  setup_invariant 256 _ rfl

def followAnswers : List (BitVec 256) → MachineState → MachineState
  | [], s => s
  | a :: answers, s => followAnswers answers (afterIteration s a)

theorem follow_invariant (answers : List (BitVec 256)) (base level : Nat) (s : MachineState)
    (hlen : level + answers.length ≤ 13) (h : Invariant base level s) :
    Invariant base (level + answers.length) (followAnswers answers s) := by
  induction answers generalizing level s with
  | nil => simpa [followAnswers] using h
  | cons a answers ih =>
      have hl : level < 13 := by
        simp only [List.length_cons] at hlen
        omega
      have hs := next_invariant base level s a hl h
      have hb : (level+1) + answers.length ≤ 13 := by
        simp only [List.length_cons] at hlen
        omega
      simpa only [followAnswers, List.length_cons, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using ih (level+1) (afterIteration s a) hb hs

/-- Every sequence of thirteen hash answers takes the loop to its exit with
zero levels remaining; this statement makes no assumptions about the answers. -/
theorem thirteen_exit (answers : Vector (BitVec 256) 13) (base : Nat) (s : MachineState)
    (h : Invariant base 0 s) :
    (followAnswers answers.toList s).pc = 6848 ∧
    (followAnswers answers.toList s).getReg .x22 = 0 ∧
    (followAnswers answers.toList s).getReg .x23 = 14 := by
  apply finished base
  simpa using follow_invariant answers.toList base 0 s (by simp) h

end ShrincsGolfCandidate.ShrincsForsAuthInvariant
#print axioms ShrincsGolfCandidate.ShrincsForsAuthInvariant.next_invariant
#print axioms ShrincsGolfCandidate.ShrincsForsAuthInvariant.safe_at_level

#print axioms ShrincsGolfCandidate.ShrincsForsAuthInvariant.thirteen_exit

#print axioms ShrincsGolfCandidate.ShrincsForsAuthInvariant.first_path_invariant
