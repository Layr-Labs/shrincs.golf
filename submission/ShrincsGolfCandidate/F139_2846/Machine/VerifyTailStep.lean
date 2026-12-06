import ShrincsGolfCandidate.F139_2846.Machine.TailLimbs

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyTailStep

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub

set_option maxRecDepth 8000

private def divideCode := (verify_block_28ac.drop 1).take 4
private def nextCode := (verify_block_28ac.drop 6).take 3

shrincs_block divideBlock := symRun {} divideCode 0x28b0#64 5
shrincs_block nextBlock := symRun {} nextCode 0x28c4#64 4

private theorem divideAt : CodeAt verifyImage 0x28b0#64 divideCode :=
  verify_codeAt_slice 1580 4 (by rw [verifyCode_length]; decide)

private theorem nextAt : CodeAt verifyImage 0x28c4#64 nextCode :=
  verify_codeAt_slice 1585 3 (by rw [verifyCode_length]; decide)

private theorem divWord (a : Word) (radix : Nat) (hr : 0 < radix) (hR : radix < 2 ^ 64) :
    rv64_divu a (BitVec.ofNat 64 radix) = BitVec.ofNat 64 (a.toNat / radix) := by
  apply BitVec.eq_of_toNat_eq
  have hn := bv_ofNat_toNat_of_lt hR
  rw [rv64_divu_toNat _ _ (by rw [hn]; omega), hn,
    bv_ofNat_toNat_of_lt (by exact lt_of_le_of_lt (Nat.div_le_self ..) a.isLt)]

private theorem mulWord (a b : Nat) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  exact (Nat.mul_mod a b _).symm

private theorem subWord (n radix : Nat) (hn : n < 2 ^ 64)
    (hr : 0 < radix) (hb : radix < 2 ^ 31) :
    (wordResult .sub ((BitVec.ofNat 64 n).truncate 32)
      ((BitVec.ofNat 64 (n / radix * radix)).truncate 32)).signExtend 64 =
      BitVec.ofNat 64 (n % radix) := by
  let a := BitVec.ofNat 64 n
  let b := BitVec.ofNat 64 (n / radix * radix)
  have he (x y : Word) :
      wordResult .sub (x.truncate 32) (y.truncate 32) = (x - y).truncate 32 := by
    change x.truncate 32 - y.truncate 32 = _
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    have hx := x.isLt
    have hy := y.isLt
    omega
  change (wordResult .sub (a.truncate 32) (b.truncate 32)).signExtend 64 = _
  rw [he]
  have hdiv := Nat.div_add_mod n radix
  rw [Nat.mul_comm radix] at hdiv
  have hsub : n - n / radix * radix = n % radix := by omega
  rw [show a - b = BitVec.ofNat 64 (n % radix) from (bv_ofNat_sub (by omega) hn).trans (congrArg _ hsub)]
  have hrem := Nat.mod_lt n hr
  have hlt : n % radix < 2 ^ 31 := by omega
  have hmsb : ((BitVec.ofNat 64 (n % radix)).truncate 32).msb = false := by
    rw [BitVec.msb_eq_decide]
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n % radix < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : n % radix < 2 ^ 32)]
    exact decide_eq_false (by omega)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_signExtend, hmsb, Bool.false_eq_true, if_false, Nat.add_zero,
    BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n % radix < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : n % radix < 2 ^ 64)]

/-- Divide a carry and one loaded limb, making the quotient and its product
    with the divisor available to the following store and remainder steps. -/
theorem divide (s : MachineState) (radix carry : Nat) (digit : BitVec 32)
    (hr : 0 < radix) (hb : radix < 2 ^ 31) (hcarry : carry < radix)
    (hpc : s.pc = 0x28b0#64) (hC : s.getReg .x13 = BitVec.ofNat 64 carry)
    (hR : s.getReg .x12 = BitVec.ofNat 64 radix) (hD : s.getReg .x16 = digit.zeroExtend 64) :
    let wide := carry * 2 ^ 32 + digit.toNat
    ∃ t, Steps verifyImage s 4 10 t ∧ t.pc = 0x28c0#64 ∧
      t.getReg .x13 = BitVec.ofNat 64 wide ∧
      t.getReg .x16 = BitVec.ofNat 64 (wide / radix) ∧ wide / radix < 2 ^ 32 ∧
      t.getReg .x17 = BitVec.ofNat 64 (wide / radix * radix) ∧
      RegsPreserved [.x13, .x16, .x17] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  let wide := carry * 2 ^ 32 + digit.toNat
  let t := divideBlock.res.toState s
  have ho : divideBlock.res.obligs s := by simp [Result.obligs, divideBlock.res, Oblig.all]
  have hn : wide < 2 ^ 64 := by have := digit.isLt; dsimp [wide]; omega
  have hb32 : radix ≤ 2 ^ 32 := by omega
  have hv := TailLimbs.wide_word radix carry digit hr hb32 hcarry
  have hW : t.getReg .x13 = BitVec.ofNat 64 wide := by
    apply BitVec.eq_of_toNat_eq
    rw [bv_ofNat_toNat_of_lt hn]
    simp only [t, Result.toState_getReg, divideBlock.res, RegFile.get, E.eval, BinOp.eval, hC, hD]
    exact hv.1
  have hQ : t.getReg .x16 = BitVec.ofNat 64 (wide / radix) := by
    change rv64_divu (t.getReg .x13) (s.getReg .x12) = _
    rw [hW, hR, divWord _ _ hr (by omega), bv_ofNat_toNat_of_lt hn]
  have hQlt : wide / radix < 2 ^ 32 := by
    have hh := hv.2
    have hwlt : wide / radix < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self ..) hn
    rw [divWord _ _ hr (by omega), hv.1] at hh
    change (BitVec.ofNat 64 (wide / radix)).toNat < 2 ^ 32 at hh
    rwa [bv_ofNat_toNat_of_lt hwlt] at hh
  refine ⟨t, symRun_sound divideBlock divideAt s hpc ho, rfl, hW, hQ, hQlt, ?_, ?_, ?_⟩
  · change t.getReg .x16 * s.getReg .x12 = _
    rw [hQ, hR, mulWord]
  · exact SymState.regsPreserved (st := divideBlock.res.st) rfl s _
  · exact SymState.memEq_of_nil (st := divideBlock.res.st) rfl s _

/-- After storing a quotient limb, compute the carry for the next limb. -/
theorem next (s : MachineState) (wide radix : Nat)
    (hr : 0 < radix) (hb : radix < 2 ^ 31) (hn : wide < 2 ^ 64)
    (hpc : s.pc = 0x28c4#64) (hw : s.getReg .x13 = BitVec.ofNat 64 wide)
    (hP : s.getReg .x17 = BitVec.ofNat 64 (wide / radix * radix)) :
    ∃ t, Steps verifyImage s 3 3 t ∧ t.pc = 0x28a4#64 ∧
      t.getReg .x13 = BitVec.ofNat 64 (wide % radix) ∧ t.getReg .x14 = s.getReg .x14 - 1#64 ∧
      RegsPreserved [.x13, .x14] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  let t := nextBlock.res.toState s
  have ho : nextBlock.res.obligs s := by simp [Result.obligs, nextBlock.res, Oblig.all]
  refine ⟨t, symRun_sound nextBlock nextAt s hpc ho, rfl, ?_, ?_, ?_, ?_⟩
  · change (wordResult .sub ((s.getReg .x13).truncate 32) ((s.getReg .x17).truncate 32)).signExtend 64 = _
    rw [hw, hP]
    exact subWord wide radix hn hr hb
  · change s.getReg .x14 + (-1#64) = _
    exact (BitVec.sub_eq_add_neg ..).symm
  · exact SymState.regsPreserved (st := nextBlock.res.st) rfl s _
  · exact SymState.memEq_of_nil (st := nextBlock.res.st) rfl s _

end ShrincsGolfCandidate.F139_2846.Machine.VerifyTailStep
