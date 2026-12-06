import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeRankGate

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeSearchHead

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base

set_option maxRecDepth 8000

private abbrev word := BitVec.ofNat 64

private def headCode := (verifyCode.drop 459).take 4
private theorem headCodeAt : CodeAt verifyImage 0x172c#64 headCode :=
  verify_codeAt_slice 459 4 (by rw [verifyCode_length]; decide)

shrincs_block headBlock := symRun {} headCode 0x172c#64 5
shrincs_block midBlock := symRun {} verify_block_173c 0x173c#64 4

private theorem w_extend (n : Nat) (hn : n < 2 ^ 31) :
    (BitVec.ofNat 32 n).signExtend 64 = word n := by
  have hn' : (BitVec.ofNat 32 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm : (BitVec.ofNat 32 n).msb = false := by
    rw [BitVec.msb_eq_decide, hn']
    exact decide_eq_false (by omega)
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hm]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

private theorem add_word (n m : Nat) (h : n + m < 2 ^ 31) :
    BinOp.eval (.w .add) (word n) (word m) = word (n + m) := by
  have hn : (word n).truncate 32 = BitVec.ofNat 32 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [word, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hm : (word m).truncate 32 = BitVec.ofNat 32 m := by
    apply BitVec.eq_of_toNat_eq
    simp only [word, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  change ((word n).truncate 32 + (word m).truncate 32).signExtend 64 = _
  have ha : BitVec.ofNat 32 n + BitVec.ofNat 32 m = BitVec.ofNat 32 (n + m) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [hn, hm, ha, w_extend _ h]

theorem half_word (n : Nat) (h : n ≤ 538) :
    BinOp.eval (.w .srl) (word n) 1#64 = word (n / 2) := by
  change (((word n).truncate 32) >>> (1 : Nat)).signExtend 64 = _
  have hn : (word n).truncate 32 >>> (1 : Nat) = BitVec.ofNat 32 (n / 2) := by
    apply BitVec.eq_of_toNat_eq
    simp only [word, BitVec.toNat_ushiftRight, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  rw [hn, w_extend _ (by omega)]

/-- Test the adjacent bounds of the simplex binary search. -/
theorem head (s : MachineState) (lo hi : Nat) (hlo : lo < hi) (hhi : hi ≤ 269)
    (hpc : s.pc = 0x172c#64) (h29 : s.getReg .x29 = word hi) (h30 : s.getReg .x30 = word lo) :
    ∃ t, Steps verifyImage s 4 4 t ∧
      t.pc = (if lo + 1 < hi then 0x173c#64 else 0x17a8#64) ∧
      t.getReg .x7 = word lo ∧ t.getReg .x30 = word (lo + 1) ∧
      t.mem = s.mem ∧ RegsPreserved [.x7, .x30, .x31] s t := by
  let t := headBlock.res.toState s
  have ht30 : t.getReg .x30 = word (lo + 1) := by
    change BinOp.eval (.w .add) (s.getReg .x30) 1#64 = _
    rw [h30]
    exact add_word lo 1 (by omega)
  have ht31 : t.getReg .x31 = word hi := by
    change BinOp.eval (.w .add) (s.getReg .x29) 0#64 = _
    rw [h29]
    simpa only [Nat.add_zero] using add_word hi 0 (by omega)
  refine ⟨t, symRun_sound headBlock headCodeAt s hpc
    (by simp [headBlock.res, Result.obligs, Oblig.all]), ?_, h30, ht30, rfl,
    SymState.regsPreserved (st := headBlock.res.st) rfl s _⟩
  change (if !(t.getReg .x30).ult (t.getReg .x31) then 0x17a8#64 else 0x173c#64) = _
  rw [ht30, ht31]
  have hc : (word (lo + 1)).ult (word hi) = true ↔ lo + 1 < hi := by
    rw [BitVec.ult_iff_toNat_lt, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
  by_cases h : lo + 1 < hi
  · rw [if_pos h, hc.mpr h]
    rfl
  · rw [if_neg h, Bool.eq_false_iff.mpr (mt hc.mp h)]
    rfl

/-- Compute a midpoint on the nonterminal search path. -/
theorem midpoint (s : MachineState) (k lo hi : Nat) (hlo : k ≤ lo + 1)
    (hgap : lo + 1 < hi) (hhi : hi ≤ 269)
    (hpc : s.pc = 0x173c#64) (h5 : s.getReg .x5 = word k)
    (h7 : s.getReg .x7 = word lo) (h29 : s.getReg .x29 = word hi) :
    ∃ t, Steps verifyImage s 3 3 t ∧ t.pc = 0x1748#64 ∧
      t.getReg .x20 = word (lo + hi) ∧ t.getReg .x30 = word ((lo + hi) / 2) ∧
      t.mem = s.mem ∧ RegsPreserved [.x20, .x30] s t := by
  let t := midBlock.res.toState s
  have ht20 : t.getReg .x20 = word (lo + hi) := by
    change s.getReg .x29 + s.getReg .x7 = _
    rw [h29, h7, bv_ofNat_add, Nat.add_comm]
  have ht30 : t.getReg .x30 = word ((lo + hi) / 2) := by
    change BinOp.eval (.w .srl) (t.getReg .x20) 1#64 = _
    rw [ht20]
    exact half_word _ (by omega)
  refine ⟨t, symRun_sound midBlock codeAt_verify_block_173c s hpc
    (by simp [midBlock.res, Result.obligs, Oblig.all]), ?_, ht20, ht30, rfl,
    SymState.regsPreserved (st := midBlock.res.st) rfl s _⟩
  change (if (t.getReg .x30).ult (s.getReg .x5) then 0x1730#64 else 0x1748#64) = _
  rw [ht30, h5, if_neg]
  simp only [BitVec.ult_iff_toNat_lt, word, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : (lo + hi) / 2 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  omega

end ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeSearchHead
