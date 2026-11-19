import ShrincsGolfCandidate.ShrincsSignXmssAuthSetup

/-! An invariant for all nine compiled XMSS authentication levels. -/
namespace ShrincsGolfCandidate.ShrincsSignXmssAuthInvariant
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignAuthIteration ShrincsSignAuthBounds ShrincsSignAuthMemory
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384

structure Invariant (base level : Nat) (s : MachineState) : Prop where
  pc : s.pc = if level = 9 then 10148 else 9652
  stack : s.getReg .x2 = 16775840
  path : s.getMem 16775848#64 = BitVec.ofNat 64 base
  position : s.getReg .x24 = BitVec.ofNat 64 (2^32 + 16*level)
  remaining : s.getReg .x22 = BitVec.ofNat 64 (9-level)
  height : s.getReg .x23 = BitVec.ofNat 64 (level+1)

theorem next_invariant (base level : Nat) (s : MachineState) (a : BitVec 256)
    (hl : level < 9) (h : Invariant base level s) :
    Invariant base (level+1) (afterIteration s a) := by
  constructor
  · rw [iteration_pc s a (9-level) (by omega) (by omega) h.remaining]
    have heq : 9-level = 1 ↔ level+1 = 9 := by omega
    simp only [heq]
  · exact iteration_sp s a
  · rw [same_base, h.path]
  · exact next_position s a level h.position
  · rw [(iteration_counters s a).1, h.remaining]
    change BitVec.ofNat 64 (9-level) - BitVec.ofNat 64 1 = _
    rw [BitVec.ofNat_sub_ofNat_of_le (9-level) 1 (by decide) (by omega)]
    congr 1
  · rw [(iteration_counters s a).2.1, h.height]
    change BitVec.ofNat 64 (level+1) + BitVec.ofNat 64 1 = _
    rw [← BitVec.ofNat_add]

theorem safe_at_level (base level : Nat) (s : MachineState)
    (hl : level < 9) (h : Invariant base level s)
    (hsize : base + 144 ≤ 6000) (halign : base % 8 = 0) :
    (siblingAddress s).toNat ≤ 5984 ∧ (siblingAddress s).toNat % 8 = 0 :=
by
  rw [sibling_address s base ⟨level, by omega⟩ h.path h.position, BitVec.toNat_ofNat]
  have hn : base + 16*level < 2^64 := by omega
  rw [Nat.mod_eq_of_lt hn]
  constructor <;> omega

/-- At level nine the loop has consumed every sibling and taken its exit. -/
theorem finished (base : Nat) (s : MachineState) (h : Invariant base 9 s) :
    s.pc = 10148 ∧ s.getReg .x22 = 0 ∧ s.getReg .x23 = 10 := by
  exact ⟨by simpa using h.pc, h.remaining, h.height⟩

/-- The compiled nine-level prologue establishes the invariant. -/
theorem setup_invariant (base : Nat) (s : MachineState)
    (hp : s.getReg .x12 = BitVec.ofNat 64 base) :
    Invariant base 0 (ShrincsSignXmssAuthSetup.setup.res.toState s) := by
  constructor
  · rfl
  · rfl
  · exact (ShrincsSignXmssAuthSetup.saved_arguments s).1.trans hp
  · rfl
  · rfl
  · rfl

end ShrincsGolfCandidate.ShrincsSignXmssAuthInvariant
#print axioms ShrincsGolfCandidate.ShrincsSignXmssAuthInvariant.next_invariant
