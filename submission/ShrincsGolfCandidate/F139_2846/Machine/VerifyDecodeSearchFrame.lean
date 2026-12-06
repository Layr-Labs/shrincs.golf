import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeSearchFinal

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeSearchFrame

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base

set_option maxRecDepth 8000

private abbrev word := BitVec.ofNat 64

structure At (s : MachineState) (k : Fin 4) (limit rank : Nat) : Prop where
  pc : s.pc = 0x1718#64
  order : s.getReg .x5 = word (k.val + 1)
  factors : s.getReg .x10 = word k.val
  one : s.getReg .x12 = 1#64
  two : s.getReg .x13 = 2#64
  three : s.getReg .x14 = 3#64
  residual : s.getReg .x11 = word rank
  upper : s.getReg .x15 = word limit
  steps : s.getReg .x16 = 0xfdefd8#64
  base : s.getReg .x17 = 0x3000#64

shrincs_block setupBlock := symRun {} verify_block_16f0 0x16f0#64 11
shrincs_block searchBlock := symRun {} verify_block_1718 0x1718#64 6
shrincs_block nextBlock := symRun {} verify_block_1838 0x1838#64 6

theorem setup (s : MachineState) (rank : Nat) (hpc : s.pc = 0x16f0#64)
    (h11 : s.getReg .x11 = word rank) :
    ∃ t, Steps verifyImage s 10 10 t ∧ At t 3 269 rank ∧ t.mem = s.mem ∧
      RegsPreserved [.x5, .x10, .x12, .x13, .x14, .x15, .x16, .x17] s t := by
  let t := setupBlock.res.toState s
  exact ⟨t, symRun_sound setupBlock codeAt_verify_block_16f0 s hpc (by simp [setupBlock.res, Result.obligs, Oblig.all]),
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, h11, rfl, rfl, rfl⟩, rfl,
    SymState.regsPreserved (st := setupBlock.res.st) rfl s _⟩

theorem search (s : MachineState) (k : Fin 4) (limit rank : Nat)
    (hs : At s k limit rank) (hr : rank < 2 ^ 32) :
    ∃ t, Steps verifyImage s 5 5 t ∧ VerifyDecodeSearchLoop.At t k k.val limit rank ∧
      t.getReg .x6 = word k.val ∧ t.mem = s.mem ∧
      RegsPreserved [.x6, .x7, .x28, .x29, .x30] s t := by
  let t := searchBlock.res.toState s
  have ht6 : t.getReg .x6 = word k.val := by
    change s.getReg .x5 + (-1#64) = _
    rw [hs.order]
    fin_cases k <;> rfl
  have ht28 : t.getReg .x28 = word rank := by
    change (s.getReg .x11 <<< (32 : Nat)) >>> (32 : Nat) = _
    rw [hs.residual]
    apply BitVec.eq_of_toNat_eq
    simp only [word, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  exact ⟨t, symRun_sound searchBlock codeAt_verify_block_1718 s hs.pc
    (by simp [searchBlock.res, Result.obligs, Oblig.all]),
    ⟨rfl, hs.order, hs.factors, hs.one, hs.two, hs.three, ht28, hs.upper, ht6⟩,
    ht6, rfl, SymState.regsPreserved (st := searchBlock.res.st) rfl s _⟩

theorem next (s : MachineState) (k : Fin 4) (lo rank count : Nat)
    (hc : count ≤ rank) (hr : rank < 2 ^ 64) (hpc : s.pc = 0x1838#64)
    (h6 : s.getReg .x6 = word k.val) (h7 : s.getReg .x7 = word lo)
    (h10 : s.getReg .x10 = word k.val) (h11 : s.getReg .x11 = word rank)
    (h28 : s.getReg .x28 = word count) :
    ∃ t, Steps verifyImage s 5 5 t ∧ t.pc = (if k.val = 0 then 0x184c#64 else 0x1718#64) ∧
      t.getReg .x11 = word (rank - count) ∧ t.getReg .x15 = word lo ∧
      t.getReg .x5 = word k.val ∧ (0 < k.val → t.getReg .x10 = word (k.val - 1)) ∧
      t.mem = s.mem ∧ RegsPreserved [.x5, .x10, .x11, .x15] s t := by
  let t := nextBlock.res.toState s
  refine ⟨t, symRun_sound nextBlock codeAt_verify_block_1838 s hpc (by simp [nextBlock.res, Result.obligs, Oblig.all]),
    ?_, ?_, h7, h6, ?_, rfl, SymState.regsPreserved (st := nextBlock.res.st) rfl s _⟩
  · change (if s.getReg .x6 != 0#64 then 0x1718#64 else 0x184c#64) = _
    rw [h6]
    fin_cases k <;> rfl
  · change s.getReg .x11 - s.getReg .x28 = _
    rw [h11, h28, bv_ofNat_sub hc hr]
  · intro hk
    change s.getReg .x10 + (-1#64) = _
    rw [h10]
    fin_cases k
    · change 0 < 0 at hk
      omega
    · rfl
    · rfl
    · rfl

end ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeSearchFrame
