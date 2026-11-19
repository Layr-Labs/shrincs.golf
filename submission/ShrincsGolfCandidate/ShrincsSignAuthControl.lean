import ShrincsGolfCandidate.ShrincsSignAuthHashReturn

/-! Counter updates and the exit decision after each authentication hash. -/
namespace ShrincsGolfCandidate.ShrincsSignAuthControl
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384

def controlCode : List (BitVec 32) := ShrincsMachine.signImage.code.drop 1384 |>.take 5
shrincs_block advance := symRun {} controlCode 9632 5

private theorem control_code : CodeAt ShrincsMachine.signImage 9632 controlCode := by
  unfold CodeAt controlCode
  decide

theorem advance_steps (s : MachineState) (hp : s.pc = 9632) :
    Steps ShrincsMachine.signImage s 5 5 (advance.res.toState s) := by
  apply symRun_sound advance control_code s hp
  simp [Result.obligs, advance.res, Oblig.all]

theorem counters (s : MachineState) :
    let t := advance.res.toState s
    t.getReg .x14 = s.getReg .x8 ∧
    t.getReg .x24 = s.getReg .x24 + 16 ∧
    t.getReg .x22 = s.getReg .x22 - 1 ∧
    t.getReg .x23 = s.getReg .x23 + 1 ∧
    t.getReg .x10 = s.getReg .x10 ∧ t.getReg .x11 = s.getReg .x11 := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl⟩
  change s.getReg .x22 + (-1#64) = s.getReg .x22 - 1
  simp [BitVec.sub_eq_add_neg]

theorem next_pc (s : MachineState) :
    (advance.res.toState s).pc = if s.getReg .x22 - 1 = 0 then 10148 else 9652 := by
  simp [advance.res, Result.toState, SymState.toState, E.eval, BinOp.eval, CmpOp.eval,
    BitVec.sub_eq_add_neg]

theorem execute_advance (s : MachineState) (hp : s.pc = 9632) (fuel : Nat) :
    execute ShrincsMachine.signImage (fuel + 5) s =
      (fun r : Execution => r.charge 5 0) <$>
        execute ShrincsMachine.signImage fuel (advance.res.toState s) :=
  (advance_steps s hp).execute fuel

/-- With a positive FORS remaining count, subtraction cannot wrap. -/
theorem remaining_nat (s : MachineState) (n : Nat) (hn : 0 < n) (hmax : n ≤ 13)
    (hcount : s.getReg .x22 = BitVec.ofNat 64 n) :
    ((advance.res.toState s).getReg .x22).toNat = n - 1 := by
  rw [(counters s).2.2.1, hcount]
  change (BitVec.ofNat 64 n - BitVec.ofNat 64 1).toNat = _
  rw [BitVec.ofNat_sub_ofNat_of_le n 1 (by decide) (by omega), BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

/-- The loop exits exactly after the last of its remaining levels. -/
theorem next_pc_count (s : MachineState) (n : Nat) (hn : 0 < n) (hmax : n ≤ 13)
    (hcount : s.getReg .x22 = BitVec.ofNat 64 n) :
    (advance.res.toState s).pc = if n = 1 then 10148 else 9652 := by
  rw [next_pc, hcount]
  have heq : (BitVec.ofNat 64 n - 1 = 0) ↔ n = 1 := by
    change (BitVec.ofNat 64 n - BitVec.ofNat 64 1 = 0) ↔ _
    rw [BitVec.ofNat_sub_ofNat_of_le n 1 (by decide) (by omega)]
    simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat]
    change ((n - 1) % 2^64 = 0) ↔ n = 1
    omega
  simp only [heq]

end ShrincsGolfCandidate.ShrincsSignAuthControl

#print axioms ShrincsGolfCandidate.ShrincsSignAuthControl.advance_steps
#print axioms ShrincsGolfCandidate.ShrincsSignAuthControl.counters
#print axioms ShrincsGolfCandidate.ShrincsSignAuthControl.next_pc

#print axioms ShrincsGolfCandidate.ShrincsSignAuthControl.next_pc_count
