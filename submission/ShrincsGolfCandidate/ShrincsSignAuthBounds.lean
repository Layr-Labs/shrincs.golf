import ShrincsGolfCandidate.ShrincsSignAuthSaved

/-! Bounds that make every FORS authentication-path iteration safe to repeat. -/
namespace ShrincsGolfCandidate.ShrincsSignAuthBounds
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignAuthIteration ShrincsSignAuthMemory ShrincsSignAuthSaved
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

/-- The compiler encodes the byte offset in the low 32 bits of s8. -/
theorem sibling_address (s : MachineState) (base : Nat) (level : Fin 13)
    (hb : s.getMem 16775848#64 = BitVec.ofNat 64 base)
    (hp : s.getReg .x24 = BitVec.ofNat 64 (2^32 + 16*level.val)) :
    siblingAddress s = BitVec.ofNat 64 (base + 16*level.val) := by
  unfold siblingAddress
  rw [hb, hp]
  fin_cases level <;> simp [BitVec.ofNat_add]

theorem sibling_safe (s : MachineState) (base : Nat) (level : Fin 13)
    (hsize : base + 208 ≤ 6000) (halign : base % 8 = 0)
    (hb : s.getMem 16775848#64 = BitVec.ofNat 64 base)
    (hp : s.getReg .x24 = BitVec.ofNat 64 (2^32 + 16*level.val)) :
    (siblingAddress s).toNat ≤ 5984 ∧ (siblingAddress s).toNat % 8 = 0 := by
  rw [sibling_address s base level hb hp, BitVec.toNat_ofNat]
  have hl := level.isLt
  have hn : base + 16*level.val < 2^64 := by omega
  rw [Nat.mod_eq_of_lt hn]
  constructor
  · omega
  · omega

theorem next_position (s : MachineState) (a : BitVec 256) (level : Nat)
    (hp : s.getReg .x24 = BitVec.ofNat 64 (2^32 + 16*level)) :
    (afterIteration s a).getReg .x24 = BitVec.ofNat 64 (2^32 + 16*(level+1)) := by
  rw [(iteration_counters s a).2.2, hp]
  change BitVec.ofNat 64 (2^32 + 16*level) + BitVec.ofNat 64 16 = _
  rw [← BitVec.ofNat_add]
  congr 1

theorem same_base (s : MachineState) (a : BitVec 256) :
    (afterIteration s a).getMem 16775848#64 = s.getMem 16775848#64 :=
  iteration_saved s a ⟨0, by decide⟩

theorem iteration_sp (s : MachineState) (a : BitVec 256) :
    (afterIteration s a).getReg .x2 = 16775840 := rfl

theorem iteration_pc (s : MachineState) (a : BitVec 256) (n : Nat)
    (hn : 0 < n) (hmax : n ≤ 13) (hc : s.getReg .x22 = BitVec.ofNat 64 n) :
    (afterIteration s a).pc = if n = 1 then 10148 else 9652 := by
  apply ShrincsSignAuthControl.next_pc_count _ n hn hmax
  rw [(returned_counters s a).1, hc]

end ShrincsGolfCandidate.ShrincsSignAuthBounds
#print axioms ShrincsGolfCandidate.ShrincsSignAuthBounds.sibling_safe
#print axioms ShrincsGolfCandidate.ShrincsSignAuthBounds.next_position
#print axioms ShrincsGolfCandidate.ShrincsSignAuthBounds.iteration_pc
