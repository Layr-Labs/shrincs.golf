import ShrincsGolfCandidate.Match.Machine.KgVmExec

section -- VmBoot
/-!
# RV64IM Bytecode VM v2.5 Boot Unpacker Verification (`VmBoot.lean`)

Proves that `emuKeygenImage`'s 160-word keygen image startup (`PV 0 .. PV 91`) starting from `emuKgInit sk`
reaches `PC_VM_FETCH` (`PV 92`) in at most `1,900,000` steps (and equal cycles), producing a
machine state satisfying `HostMatches kgUops64 h_boot (natKgInit sk)`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.KgVm

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2795.Machine.Base

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

private theorem vmKgData_len : vmKgData.length = 2304 := emuKeygen_dataLen

/-! ### Initial states -/

def emuKgInit (sk : SecretKey) : MachineState :=
  ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase emuKeygenImage)) emuKeygenImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 (dataBase emuKeygenImage))

def natKgInit (sk : SecretKey) : MachineState :=
  ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase kgGuestImage)) kgGuestImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 (dataBase kgGuestImage))

/-! ### Symbolic block witnesses for `CODE_vm_boot` (`PV 0 .. PV 91`) -/

shrincs_block b_boot_init    := symRun {} ((vmKgCode.drop 0).take 3)    (PV 0)   15
shrincs_block b_bl_tag       := symRun {} ((vmKgCode.drop 3).take 2)    (PV 3)   10
shrincs_block b_bl_lz_chk    := symRun {} ((vmKgCode.drop 7).take 1)    (PV 7)   10
shrincs_block b_lit_sb       := symRun {} ((vmKgCode.drop 8).take 1)    (PV 8)   10
shrincs_block b_lit_rd_chk   := symRun {} ((vmKgCode.drop 9).take 2)    (PV 9)   10
shrincs_block b_lit_rd_call  := symRun {} ((vmKgCode.drop 11).take 1)   (PV 11)  10
shrincs_block b_lit_rd_st    := symRun {} ((vmKgCode.drop 12).take 3)   (PV 12)  10
shrincs_block b_lit_skip     := symRun {} ((vmKgCode.drop 13).take 2)   (PV 13)  10
shrincs_block b_lit_rs1_b1   := symRun {} ((vmKgCode.drop 15).take 1)   (PV 15)  10
shrincs_block b_lit_rs1_call := symRun {} ((vmKgCode.drop 16).take 1)   (PV 16)  10
shrincs_block b_lit_rs1_st   := symRun {} ((vmKgCode.drop 17).take 1)   (PV 17)  10
shrincs_block b_lit_rs2_chk  := symRun {} ((vmKgCode.drop 18).take 2)   (PV 18)  10
shrincs_block b_lit_rs2_call := symRun {} ((vmKgCode.drop 20).take 1)   (PV 20)  10
shrincs_block b_lit_rs2_st   := symRun {} ((vmKgCode.drop 21).take 1)   (PV 21)  10
shrincs_block b_lit_imm_chk0 := symRun {} ((vmKgCode.drop 22).take 2)   (PV 22)  10
shrincs_block b_lit_imm_call := symRun {} ((vmKgCode.drop 24).take 2)   (PV 24)  10
shrincs_block b_lit_imm_chk  := symRun {} ((vmKgCode.drop 26).take 1)   (PV 26)  10
shrincs_block b_lit_imm_rb   := symRun {} ((vmKgCode.drop 27).take 2)   (PV 27)  10
shrincs_block b_lit_imm_sext := symRun {} ((vmKgCode.drop 29).take 2)   (PV 29)  10
shrincs_block b_lit_scale    := symRun {} ((vmKgCode.drop 31).take 3)   (PV 31)  15
shrincs_block b_lit_imm_st   := symRun {} ((vmKgCode.drop 34).take 1)   (PV 34)  10
shrincs_block b_lit_next     := symRun {} ((vmKgCode.drop 35).take 2)   (PV 35)  10
shrincs_block b_lz_db_chk    := symRun {} ((vmKgCode.drop 37).take 2)   (PV 37)  10
shrincs_block b_lz_dist_call := symRun {} ((vmKgCode.drop 39).take 1)   (PV 39)  10
shrincs_block b_lz_s6        := symRun {} ((vmKgCode.drop 40).take 1)   (PV 40)  10
shrincs_block b_lz_ptr_bias0 := symRun {} ((vmKgCode.drop 41).take 4)   (PV 41)  20
shrincs_block b_lz_ptr_bias1 := symRun {} ((vmKgCode.drop 45).take 3)   (PV 45)  15
shrincs_block b_lz_cp_head   := symRun {} ((vmKgCode.drop 48).take 6)   (PV 48)  15
shrincs_block b_lz_cp_tail   := symRun {} ((vmKgCode.drop 54).take 3)   (PV 54)  10
shrincs_block b_loop_chk     := symRun {} ((vmKgCode.drop 57).take 1)   (PV 57)  10
shrincs_block b_boot_done    := symRun {} ((vmKgCode.drop 58).take 2)   (PV 58)  15
shrincs_block b_zero_blob    := symRun {} ((vmKgCode.drop 60).take 3)   (PV 60)  10
shrincs_block b_boot_fin     := symRun {} ((vmKgCode.drop 63).take 1)   (PV 63)  10
shrincs_block b_rbit_chk     := symRun {} ((vmKgCode.drop 125).take 1)  (PV 125) 10
shrincs_block b_rbit_refill  := symRun {} ((vmKgCode.drop 127).take 2)  (PV 127) 10
shrincs_block b_rbit_ok      := symRun {} ((vmKgCode.drop 129).take 6)  (PV 129) 12
shrincs_block b_rb_init      := symRun {} ((vmKgCode.drop 135).take 1)  (PV 135) 10
shrincs_block b_rb_call      := symRun {} ((vmKgCode.drop 136).take 1)  (PV 136) 10
shrincs_block b_rb_step      := symRun {} ((vmKgCode.drop 137).take 2)  (PV 137) 10
shrincs_block b_rb_ret       := symRun {} ((vmKgCode.drop 139).take 1)  (PV 139) 10
shrincs_block b_huff_reg     := symRun {} ((vmKgCode.drop 140).take 1)  (PV 140) 10
shrincs_block b_hd_init      := symRun {} ((vmKgCode.drop 141).take 2)  (PV 141) 10
shrincs_block b_hd_call      := symRun {} ((vmKgCode.drop 143).take 1)  (PV 143) 10
shrincs_block b_hd_cmp       := symRun {} ((vmKgCode.drop 145).take 4)  (PV 145) 10
shrincs_block b_hd_hit       := symRun {} ((vmKgCode.drop 149).take 1)  (PV 149) 10
shrincs_block b_hd_prev      := symRun {} ((vmKgCode.drop 151).take 2)  (PV 151) 10
shrincs_block b_hd_ret       := symRun {} ((vmKgCode.drop 154).take 1)  (PV 154) 10

/-! ### Helper lemmas for `LBU`, `LB`, byte flags, bias, shift, and packing -/

theorem Steps_of_lbu {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LBU rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true) :
    Steps image s 1 1
      ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LBU rd rs1 off)) =
      some ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
    rw [classify_sound (m := .load .bu rd rs1 (signExtend12 off)) rfl s]
    simp [Micro.exec, hv, LoadKind.read, LoadKind.width]
  exact Steps.step hf hs (Steps.refl _)

theorem Steps.of_lb {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LB rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true) :
    Steps image s 1 1
      ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).signExtend 64)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LB rd rs1 off)) =
      some ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).signExtend 64)).setPC (s.pc + 4#64)) := by
    rw [classify_sound (m := .load .b rd rs1 (signExtend12 off)) rfl s]
    simp [Micro.exec, hv, LoadKind.read, LoadKind.width]
  exact Steps.step hf hs (Steps.refl _)


private theorem signExtend_byte_bge_zero (b : Byte) :
    (!BitVec.slt (b.signExtend 64) 0#64) = decide ((b.toNat &&& 128) = 0) := by
  revert b; decide

private theorem signExtend_byte_bge_zero_lt128 (b : Byte) :
    (!BitVec.slt (b.signExtend 64) 0#64) = decide (b.toNat < 128) := by
  revert b; decide

private theorem signExtend_byte_lt_zero (b : Byte) :
    BitVec.slt (b.signExtend 64) 0#64 = decide ((b.toNat &&& 128) ≠ 0) := by
  revert b; decide

private theorem signExtend_byte_neg_eq (b : Byte) (h : 128 ≤ b.toNat) :
    0#64 - b.signExtend 64 = BitVec.ofNat 64 (256 - b.toNat) := by
  revert b h; decide

private theorem signExtend_byte_mod64 (b : Byte) (h : 128 ≤ b.toNat) (h2 : 256 - b.toNat < 21) :
    ((b.signExtend 64).toNat % 64) = (64 - (256 - b.toNat)) % 64 := by
  revert b h h2; decide

private theorem signExtend_byte_and_15 (b : Byte) :
    (b.signExtend 64 &&& 15#64) = BitVec.ofNat 64 (b.toNat &&& 15) := by
  revert b; decide

private theorem signExtend_byte_and_16 (b : Byte) :
    (b.signExtend 64 &&& 16#64) = BitVec.ofNat 64 (b.toNat &&& 16) := by
  revert b; decide

private theorem signExtend_byte_and_64 (b : Byte) :
    (b.signExtend 64 &&& 64#64) = BitVec.ofNat 64 (b.toNat &&& 64) := by
  revert b; decide

private theorem signExtend_byte_eq_ofNat (b : Byte) (h : (b.toNat &&& 128) = 0) :
    b.signExtend 64 = BitVec.ofNat 64 b.toNat := by
  revert b h; decide

private theorem signExtend_byte_truncate8 (b : Byte) :
    (b.signExtend 64).truncate 8 = (BitVec.ofNat 64 b.toNat).truncate 8 := by
  revert b; decide

private theorem op_and_neg16 (b : Byte) :
    (BitVec.ofNat 64 b.toNat &&& 0xfffffffffffffff0#64) = BitVec.ofNat 64 (b.toNat &&& 0xf0) := by
  revert b; decide

private theorem imm_scale_shift_eq (b : Byte) :
    ((0x2030c000#64 >>> ((BitVec.ofNat 64 (b.toNat &&& 28)).toNat % 64)).toNat % 64) =
      immShiftAmt b.toNat := by
  revert b; decide

private theorem byte_and_14 (b : Byte) :
    (BitVec.ofNat 64 b.toNat &&& 28#64) = BitVec.ofNat 64 (b.toNat &&& 28) := by
  revert b; decide

private theorem byte_flag_14_eq0 (b : Byte) :
    ((BitVec.ofNat 64 b.toNat &&& 28#64) == 0#64) = decide (b.toNat &&& 28 = 0) := by
  revert b; decide

private theorem sub_zero_neg_mod64 (w : Nat) (hw : 0 < w) (hw2 : w < 21) :
    ((0#64 - BitVec.ofNat 64 w).toNat % 64) = (64 - w) % 64 := by
  interval_cases w <;> decide

theorem blob_addr_valid (k : Nat) (hk : k < vmKgData.length) :
    accessValid (BitVec.ofNat 64 (VM_DATA_BASE + k)) 1 = true := by
  rw [vmKgData_len] at hk
  apply accessValid_of_nat _ 1
  · simp only [BitVec.toNat_ofNat, VM_DATA_BASE, MEMORY_BYTES]; omega
  · simp only [BitVec.toNat_ofNat]; omega

private theorem replaceByte_zero_noop (w : Word) (bo : Nat) (hbo : bo < 8)
    (hz : extractByte w bo = 0#8) :
    replaceByte w bo ((BitVec.ofNat 64 0).truncate 8) = w := by
  have h255 : ∀ k < 64, Nat.testBit 255 k = decide (k < 8) := by decide +kernel
  unfold replaceByte
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, hi, decide_true,
    Bool.true_and, Nat.zero_testBit, Bool.and_false, Bool.or_false]
  by_cases h : bo * 8 ≤ i ∧ i < bo * 8 + 8
  · have hlt : i - bo * 8 < 8 := by omega
    have hbit := congrArg (fun x : BitVec 8 => x.getLsbD (i - bo * 8)) hz
    simp only [extractByte, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, hlt, decide_true, Bool.true_and,
      Nat.zero_testBit] at hbit
    have hidx : bo * 8 + (i - bo * 8) = i := by omega
    rw [hidx] at hbit
    simp [hbit]
  · by_cases hge : bo * 8 ≤ i
    · have hnot : ¬ (i < bo * 8) := by omega
      have hge8 : ¬ (i - bo * 8 < 8) := by omega
      have hlt64 : i - bo * 8 < 64 := by omega
      simp [hnot, hlt64, h255 (i - bo * 8) hlt64, hge8]
    · have hlt : i < bo * 8 := by omega
      simp [hlt]

private theorem replaceWord32_1_zero_noop (w : Word) (hz : extractWord32 w 1 = 0#32) :
    replaceWord32 w 1 ((0#64 : Word).truncate 32) = w := by
  unfold replaceWord32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, hi, decide_true,
    Bool.true_and, Nat.zero_testBit, Bool.and_false, Bool.or_false, Nat.one_mul]
  by_cases hge : 32 ≤ i
  · have hlt : i - 32 < 32 := by omega
    have hbit := congrArg (fun x : BitVec 32 => x.getLsbD (i - 32)) hz
    simp only [extractWord32, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, hlt, decide_true, Bool.true_and,
      Nat.zero_testBit, Nat.mul_one] at hbit
    have hidx : 32 + (i - 32) = i := by omega
    rw [hidx] at hbit
    simp [hbit]
  · have hlt : i < 32 := by omega
    simp [hlt]

private theorem extractByte_replaceByte_ne (w : Word) (bo1 bo2 : Nat) (b : BitVec 8)
    (hne : bo1 ≠ bo2) (h1 : bo1 < 8) (h2 : bo2 < 8) :
    extractByte (replaceByte w bo1 b) bo2 = extractByte w bo2 := by
  have h255 : ∀ k < 64, Nat.testBit 255 k = decide (k < 8) := by decide +kernel
  unfold extractByte replaceByte
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  have hlt64 : bo2 * 8 + i < 64 := by omega
  simp only [hlt64, decide_true, Bool.true_and]
  by_cases hge : bo1 * 8 ≤ bo2 * 8 + i
  · have hnot : ¬ (bo2 * 8 + i < bo1 * 8) := by omega
    have hge8 : ¬ (bo2 * 8 + i - bo1 * 8 < 8) := by omega
    have hlt64' : bo2 * 8 + i - bo1 * 8 < 64 := by omega
    have hb0 : b.getLsbD (bo2 * 8 + i - bo1 * 8) = false := by
      simp [BitVec.getLsbD, Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ bo2 * 8 + i - bo1 * 8)))]
    simp [hnot, hlt64', h255 (bo2 * 8 + i - bo1 * 8) hlt64', hge8, hb0]
  · have hlt : bo2 * 8 + i < bo1 * 8 := by omega
    simp [hlt]

private theorem extractWord32_1_replaceByte_lo (w : Word) (bo : Nat) (b : BitVec 8) (hbo : bo < 4) :
    extractWord32 (replaceByte w bo b) 1 = extractWord32 w 1 := by
  have h255 : ∀ k < 64, Nat.testBit 255 k = decide (k < 8) := by decide +kernel
  unfold extractWord32 replaceByte
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.one_mul, Nat.mul_one]
  have hlt64 : 32 + i < 64 := by omega
  have hnot : ¬ (32 + i < bo * 8) := by omega
  have hge8 : ¬ (32 + i - bo * 8 < 8) := by omega
  have hlt64' : 32 + i - bo * 8 < 64 := by omega
  have hb0 : b.getLsbD (32 + i - bo * 8) = false := by
    simp [BitVec.getLsbD, Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ 32 + i - bo * 8)))]
  simp [hlt64, hnot, hlt64', h255 (32 + i - bo * 8) hlt64', hge8, hb0]

theorem replace_bytes_word_eq_packUop (w : Word) (op rd8 rs1_8 rs2_8 : Nat)
    (h0 : op < 256) (h1 : rd8 < 256) (h2 : rs1_8 < 256) (h3 : rs2_8 < 256) (imm : Word) :
    replaceWord32
      (replaceByte
        (replaceByte
          (replaceByte
            (replaceByte w 0 ((BitVec.ofNat 64 op).truncate 8))
            1 ((BitVec.ofNat 64 rd8).truncate 8))
          2 ((BitVec.ofNat 64 rs1_8).truncate 8))
        3 ((BitVec.ofNat 64 rs2_8).truncate 8))
      1 (imm.truncate 32) =
    packUop op rd8 rs1_8 rs2_8 imm := by
  have htr : ∀ n < 256, ((BitVec.ofNat 64 n).truncate 8).zeroExtend 64 = BitVec.ofNat 64 n := by
    intro n hn; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  unfold replaceWord32 replaceByte packUop
  simp only [htr op h0, htr rd8 h1, htr rs1_8 h2, htr rs2_8 h3,
    Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3]
  have b_hi : ∀ n < 256, ∀ i, 8 ≤ i → Nat.testBit n i = false := fun n hn i hi =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide : 0 < 2) hi))
  have h255 : ∀ k < 64, Nat.testBit 255 k = decide (k < 8) := by decide +kernel
  have h32m : ∀ k < 64, Nat.testBit 4294967295 k = decide (k < 32) := by decide +kernel
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, hi, decide_true,
    Bool.true_and, Nat.zero_mul, Nat.one_mul, Nat.sub_zero,
    show 2 * 8 = 16 from rfl, show 3 * 8 = 24 from rfl]
  rw [h255 i hi, h255 (i - 8) (by omega), h255 (i - 16) (by omega),
      h255 (i - 24) (by omega), h32m (i - 32) (by omega)]
  by_cases h8 : i < 8
  · simp [h8, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega, show ¬(32 ≤ i) by omega,
      show i - 8 < 64 by omega, show i - 16 < 64 by omega, show i - 24 < 64 by omega, show i - 32 < 64 by omega,
      show i < 16 by omega, show i < 24 by omega, show i < 32 by omega]
  · by_cases h16 : i < 16
    · simp [h8, h16, show i - 8 < 8 by omega, show i - 8 < 64 by omega, show i < 24 by omega, show i < 32 by omega,
        b_hi op h0 i (by omega)]
    · by_cases h24 : i < 24
      · simp [h8, h16, h24, show i - 16 < 8 by omega, show i - 16 < 64 by omega, show i < 32 by omega,
          b_hi op h0 i (by omega), b_hi rd8 h1 (i - 8) (by omega)]
      · by_cases h32 : i < 32
        · simp [h8, h16, h24, h32, show i - 24 < 8 by omega, show i - 24 < 64 by omega,
            b_hi op h0 i (by omega), b_hi rd8 h1 (i - 8) (by omega), b_hi rs1_8 h2 (i - 16) (by omega)]
        · simp [h8, h16, h24, h32, show i - 32 < 32 by omega, show i - 32 < 64 by omega,
            b_hi op h0 i (by omega), b_hi rd8 h1 (i - 8) (by omega), b_hi rs1_8 h2 (i - 16) (by omega),
            b_hi rs2_8 h3 (i - 24) (by omega)]

private theorem bv_succ_add_neg1 (k : Nat) :
    BitVec.ofNat 64 (k + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 k := by
  rw [show (0xffffffffffffffff#64 : Word) = -1#64 from by decide,
      BitVec.ofNat_add, BitVec.add_assoc,
      show BitVec.ofNat 64 1 + (-1#64) = 0#64 from by decide, BitVec.add_zero]

private theorem bv_ofNat_bne_zero {k : Nat} (hk0 : k ≠ 0) (hklt : k < 2 ^ 64) :
    (BitVec.ofNat 64 k != 0#64) = true := by
  rw [bne_iff_ne]
  intro heq
  have h := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hklt] at h
  exact hk0 h

private theorem byte_and_1 :
    ∀ n < 256, (BitVec.ofNat 64 n &&& 1#64) = BitVec.ofNat 64 (n % 2) := by
  intro n hn
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), show (1 : Nat) % 2 ^ 64 = 1 from rfl,
      Nat.and_one_is_mod, Nat.mod_eq_of_lt (by omega : n % 2 < 2 ^ 64)]

private theorem byte_flag_eq0 :
    ∀ n < 256, ∀ mask ∈ [1, 2, 4, 8, 16, 32, 64, 96, 128],
      ((BitVec.ofNat 64 n &&& BitVec.ofNat 64 mask) == 0#64) = decide ((n &&& mask) = 0) := by
  intro n hn mask hm
  have hmlt : mask < 256 := by simp at hm; omega
  have hto : (BitVec.ofNat 64 n &&& BitVec.ofNat 64 mask).toNat = n &&& mask := by
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : mask < 2 ^ 64)]
  by_cases h : (n &&& mask) = 0
  · rw [decide_eq_true h, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq; rw [hto, h]; rfl
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro heq; exact h (hto.symm.trans (congrArg BitVec.toNat heq))

private theorem byte_flag_ne0 :
    ∀ n < 256, ∀ mask ∈ [1, 2, 4, 8, 16, 32, 64, 96, 128],
      ((BitVec.ofNat 64 n &&& BitVec.ofNat 64 mask) != 0#64) = decide ((n &&& mask) ≠ 0) := by
  intro n hn mask hm
  rw [bne, byte_flag_eq0 n hn mask hm]
  cases h : decide ((n &&& mask) = 0) <;> simp_all

private theorem byte_and_96_val (n : Nat) (hn : n < 256) :
    (BitVec.ofNat 64 n &&& 96#64) = BitVec.ofNat 64 (n &&& 96) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), show (96 : Nat) % 2 ^ 64 = 96 from rfl]
  have hle : n &&& 96 < 2 ^ 64 := by have := Nat.and_le_right (n := n) (m := 96); omega
  rw [Nat.mod_eq_of_lt hle]

private theorem mode_and_96_cases (n : Nat) (hn : n < 256) :
    (n &&& 96) = 0 ∨ (n &&& 96) = 32 ∨ (n &&& 96) = 64 ∨ (n &&& 96) = 96 := by
  interval_cases n <;> decide


private theorem append_bit_nat {acc bit : Nat} (hbit : bit < 2) (hacc : acc * 2 + bit < 2 ^ 64) :
    ((BitVec.ofNat 64 acc <<< 1) ||| BitVec.ofNat 64 bit) = BitVec.ofNat 64 (acc * 2 + bit) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have hacc_mod : acc % 2 ^ 64 * 2 % 2 ^ 64 = acc * 2 := by omega
  rw [hacc_mod, Nat.mod_eq_of_lt (by omega : bit < 2 ^ 64)]
  have hbit_eq : bit = 0 ∨ bit = 1 := by omega
  rcases hbit_eq with rfl | rfl
  · simp only [Nat.or_zero, Nat.add_zero]; omega
  · have : (acc * 2) ||| 1 = acc * 2 + 1 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_or]
      cases i with
      | zero => simp [Nat.testBit_zero]
      | succ j =>
        have h1s : Nat.testBit 1 (j + 1) = false := by
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have : 2 ^ (j + 1) ≥ 2 := by
            have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.succ_le_succ (Nat.zero_le j))
            simpa using this
          rw [Nat.div_eq_of_lt (by omega)]
        rw [h1s, Bool.or_false, Nat.testBit_succ, Nat.testBit_succ]
        rw [show (acc * 2 + 1) / 2 = acc by omega, show (acc * 2) / 2 = acc by omega]
    omega

theorem uops_slot_ne_outside (idx : Nat) (hi : idx < N_UOPS) {a : Word}
    (ha : a.toNat < VM_LO ∨ 0xfd2e68 ≤ a.toNat) :
    a ≠ VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
  intro h; subst h
  simp only [VM_UOPS, VM_LO, N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at ha hi; omega

theorem uops_slot_ne_blob (idx : Nat) (hi : idx < N_UOPS) (k : Nat) (hk : k < vmKgData.length) :
    alignToDword (BitVec.ofNat 64 (VM_DATA_BASE + k)) ≠ VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
  intro h
  have hlen : vmKgData.length = 2304 := vmKgData_len
  have h1 := alignToDword_toNat (BitVec.ofNat 64 (VM_DATA_BASE + k))
  have h2 := congrArg BitVec.toNat h
  simp only [VM_DATA_BASE, VM_UOPS, N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at h1 h2 hi
  omega

theorem uops_slot_ne_earlier (idx i : Nat) (hi : i < idx) (hlt : idx < N_UOPS) :
    VM_UOPS + BitVec.ofNat 64 (8 * i) ≠ VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
  intro h
  have hto := congrArg BitVec.toNat h
  simp only [VM_UOPS, N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto hlt
  omega

theorem uops_slot_ne_later (idx i : Nat) (hi : idx < i) (hlt : i < N_UOPS) :
    VM_UOPS + BitVec.ofNat 64 (8 * i) ≠ VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
  intro h
  have hto := congrArg BitVec.toNat h
  simp only [VM_UOPS, N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto hlt
  omega

/-! ### Boot unpacker invariants -/

def BlobAt (h : MachineState) : Prop :=
  ∀ k (hk : k < vmKgData.length), h.getByte (BitVec.ofNat 64 (VM_DATA_BASE + k)) = vmKgData[k]'hk

theorem BlobAt.of_mem_eq {h h' : MachineState} (hb : BlobAt h)
    (hm : ∀ a, h'.getMem a = h.getMem a) : BlobAt h' := by
  intro k hk; unfold MachineState.getByte; rw [hm]; exact hb k hk

theorem BlobAt.of_set_uop {h h' : MachineState} {idx : Nat} (hb : BlobAt h) (hi : idx < N_UOPS)
    (hm : ∀ a, a ≠ VM_UOPS + BitVec.ofNat 64 (8 * idx) → h'.getMem a = h.getMem a) : BlobAt h' := by
  intro k hk
  unfold MachineState.getByte
  rw [hm _ (uops_slot_ne_blob idx hi k hk)]
  exact hb k hk

structure BitStAt (h : MachineState) (st : BitSt) : Prop where
  posLe : st.pos ≤ vmKgData.length
  bsEq  : st.bytes = vmKgData.drop st.pos
  bufLt : st.buf < 256
  remLe : st.rem ≤ 8
  s2    : h.getReg .x18 = BitVec.ofNat 64 (VM_DATA_BASE + st.pos)
  s3    : h.getReg .x19 = BitVec.ofNat 64 st.buf
  s4    : h.getReg .x20 = BitVec.ofNat 64 st.rem

def RbitPreserved (h h' : MachineState) : Prop :=
  ∀ r : Reg, r ≠ .x5 → r ≠ .x11 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → h'.getReg r = h.getReg r

def BootRegsPreserved (h h' : MachineState) : Prop :=
  h'.getReg .x2 = h.getReg .x2 ∧
  h'.getReg .x8 = h.getReg .x8 ∧
  h'.getReg .x9 = h.getReg .x9 ∧
  h'.getReg .x21 = h.getReg .x21 ∧
  h'.getReg .x24 = h.getReg .x24 ∧
  h'.getReg .x25 = h.getReg .x25 ∧
  h'.getReg .x22 = h.getReg .x22

theorem BootRegsPreserved.trans {a b c : MachineState}
    (h1 : BootRegsPreserved a b) (h2 : BootRegsPreserved b c) : BootRegsPreserved a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
   h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
   h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, h2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2⟩

structure BootInv (h h0 : MachineState) (acc : List Word) (st : BitSt) (lastD : Nat) : Prop where
  lenLe    : acc.length ≤ N_UOPS
  sp       : h.getReg .x2  = BitVec.ofNat 64 VM_DATA_BASE
  s0       : h.getReg .x8  = VM_UOPS + BitVec.ofNat 64 (8 * acc.length)
  s1       : h.getReg .x9  = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS)
  s6       : h.getReg .x22 = BitVec.ofNat 64 (8 * (lastD - 1))
  lastDPos : 1 ≤ lastD
  lastDLt  : lastD ≤ 2 ^ 15
  bs       : BitStAt h st
  blob     : BlobAt h
  uops     : ∀ i (hi : i < acc.length),
    h.getMem (VM_UOPS + BitVec.ofNat 64 (8 * i)) = acc.reverse[i]'(by rw [List.length_reverse]; exact hi)
  zeroTail : ∀ i, acc.length ≤ i → i < N_UOPS →
    h.getMem (VM_UOPS + BitVec.ofNat 64 (8 * i)) = 0#64
  outM     : ∀ a : Word, (a.toNat < VM_LO ∨ 0xfd2e68 ≤ a.toNat) → h.getMem a = h0.getMem a

/-! ### 1. `read_bit` (`PV 126 .. PV 135`): shifts next bit into `x11`, returns via `x28` -/

theorem step_read_bit {h : MachineState} {st st' : BitSt} {bit : Nat} {retpc : Word}
    (hblob : BlobAt h) (hbs : BitStAt h st)
    (hcall : readBit st = some (bit, st'))
    (hpc : h.pc = PC_READ_BIT)
    (ht3 : h.getReg .x28 = retpc)
    (hret : (retpc &&& 0xfffffffffffffffe#64) = retpc) :
    ∃ h' k, k ≤ 10 ∧ Steps emuKeygenImage h k k h' ∧
      h'.pc = retpc ∧
      h'.getReg .x5 = BitVec.ofNat 64 bit ∧
      h'.getReg .x11 = ((h.getReg .x11 <<< 1) ||| BitVec.ofNat 64 bit) ∧
      bit < 2 ∧
      BitStAt h' st' ∧ RbitPreserved h h' ∧ (∀ a, h'.getMem a = h.getMem a) := by
  have st_chk := vmBlk b_rbit_chk (by decide) h hpc trivial
  set h1 := b_rbit_chk.res.toState h
  unfold readBit at hcall
  by_cases hrem0 : st.rem = 0
  · simp only [hrem0, ↓reduceIte] at hcall
    cases hbytes : st.bytes with
    | nil => rw [hbytes] at hcall; cases hcall
    | cons b bs =>
      rw [hbytes] at hcall
      simp only [Option.some.injEq, Prod.mk.injEq] at hcall
      obtain ⟨rfl, rfl⟩ := hcall
      have hpos_lt : st.pos < vmKgData.length := by
        have hlen := congrArg List.length (hbs.bsEq.symm.trans hbytes)
        simp only [List.length_drop, List.length_cons] at hlen; omega
      have hb_eq : b = vmKgData[st.pos]'hpos_lt := by
        have h0 := congrArg (fun l => l[0]?) (hbs.bsEq.symm.trans hbytes)
        simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hpos_lt,
          List.getElem?_cons_zero, Option.some.injEq] at h0
        exact h0.symm
      have hbs_eq : bs = vmKgData.drop (st.pos + 1) := by
        have htl := congrArg List.tail (hbs.bsEq.symm.trans hbytes)
        simp only [List.tail_cons] at htl
        have hdrop : ∀ (l : List Byte) (n : Nat), (l.drop n).tail = l.drop (n + 1) := by
          intro l n; induction n generalizing l with
          | zero => cases l <;> rfl
          | succ n ih => cases l with | nil => rfl | cons _ t => exact ih t
        rw [hdrop] at htl; exact htl.symm
      have h1_pc : h1.pc = PV 126 := by
        simp only [h1, Result.toState_pc, b_rbit_chk.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [hbs.s4, hrem0]; decide
      have hf_lbu : fetch emuKeygenImage h1 = some (.base (.LBU .x19 .x18 0#12)) := by
        rw [vm_fetch_word 126 0x00094983#32 (by decide) h1 h1_pc]; rfl
      have h1_s2 : h1.getReg .x18 = BitVec.ofNat 64 (VM_DATA_BASE + st.pos) := hbs.s2
      have hv_lbu : accessValid (h1.getReg .x18 + signExtend12 0#12) 1 = true := by
        rw [h1_s2, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
        exact blob_addr_valid st.pos hpos_lt
      have st_lbu := Steps_of_lbu hf_lbu hv_lbu
      set h2 := (h1.setReg .x19 ((h1.getByte (h1.getReg .x18 + signExtend12 0#12)).zeroExtend 64)).setPC (h1.pc + 4#64)
      have h2_pc : h2.pc = PV 127 := by
        change h1.pc + 4#64 = PV 127; rw [h1_pc]; decide
      have h2_s3 : h2.getReg .x19 = BitVec.ofNat 64 b.toNat := by
        have hg : h2.getReg .x19 = (h1.getByte (h1.getReg .x18 + signExtend12 0#12)).zeroExtend 64 := by
          simp [h2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq]
        rw [hg, h1_s2, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
        have hgetb : h1.getByte (BitVec.ofNat 64 (VM_DATA_BASE + st.pos)) = b := by
          rw [hb_eq]; exact (hblob.of_mem_eq (h' := h1) (fun _ => rfl)) st.pos hpos_lt
        rw [hgetb]; apply BitVec.eq_of_toNat_eq
        simp [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
      have st_ref := vmBlk b_rbit_refill (by decide) h2 h2_pc trivial
      set h3 := b_rbit_refill.res.toState h2
      have h3_pc : h3.pc = PC_RBIT_OK := rfl
      have st_ok := vmBlk b_rbit_ok (by decide) h3 h3_pc trivial
      set h4 := b_rbit_ok.res.toState h3
      have hb_lt : b.toNat < 256 := b.isLt
      have h3_s2 : h3.getReg .x18 = BitVec.ofNat 64 (VM_DATA_BASE + (st.pos + 1)) := by
        change h2.getReg .x18 + 1#64 = _
        have h2_s2 : h2.getReg .x18 = BitVec.ofNat 64 (VM_DATA_BASE + st.pos) := by
          simpa [h2, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h1_s2
        rw [h2_s2]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE]
        rw [vmKgData_len] at hpos_lt; omega
      have h3_s3 : h3.getReg .x19 = BitVec.ofNat 64 b.toNat := h2_s3
      have h3_s4 : h3.getReg .x20 = 8#64 := rfl
      have h3_t3 : h3.getReg .x28 = retpc := by
        change h2.getReg .x28 = retpc
        have h1_t3 : h1.getReg .x28 = retpc := ht3
        simpa [h2, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h1_t3
      have h3_a1 : h3.getReg .x11 = h.getReg .x11 := by
        change h2.getReg .x11 = h.getReg .x11
        have h1_a1 : h1.getReg .x11 = h.getReg .x11 := rfl
        simpa [h2, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h1_a1
      have hand1 : (BitVec.ofNat 64 b.toNat &&& 1#64) = BitVec.ofNat 64 (b.toNat % 2) :=
        byte_and_1 b.toNat hb_lt
      have hshr1 : (BitVec.ofNat 64 b.toNat >>> ((1#64 : Word).toNat % 64)) = BitVec.ofNat 64 (b.toNat / 2) := by
        have : ((1#64 : Word).toNat % 64) = 1 := by decide
        rw [this]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]; omega
      refine ⟨h4, 10, by decide,
        Steps.of_eq (((st_chk.trans st_lbu).trans st_ref).trans st_ok)
          (by dsimp only [b_rbit_chk.res, b_rbit_refill.res, b_rbit_ok.res])
          (by dsimp only [b_rbit_chk.res, b_rbit_refill.res, b_rbit_ok.res]),
        ?_, ?_, ?_, by omega,
        { posLe := by dsimp only; omega, bsEq := hbs_eq, bufLt := by dsimp only; omega, remLe := by dsimp only; decide,
          s2 := h3_s2,
          s3 := by change (h3.getReg .x19 >>> ((1#64 : Word).toNat % 64)) = _; rw [h3_s3, hshr1],
          s4 := by change h3.getReg .x20 + 0xffffffffffffffff#64 = 7#64; rw [h3_s4]; decide },
        fun r h5 h11 h18 h19 h20 => by
          cases r <;> first
            | exact absurd rfl h5 | exact absurd rfl h11 | exact absurd rfl h18
            | exact absurd rfl h19 | exact absurd rfl h20 | rfl,
        fun _ => rfl⟩
      · change (h3.getReg .x28 &&& 0xfffffffffffffffe#64) = retpc
        rw [h3_t3]; exact hret
      · change (h3.getReg .x19 &&& 1#64) = BitVec.ofNat 64 (b.toNat % 2)
        rw [h3_s3, hand1]
      · change ((h3.getReg .x11 <<< ((1#64 : Word).toNat % 64)) ||| (h3.getReg .x19 &&& 1#64)) = _
        rw [h3_a1, h3_s3, hand1]; rfl
  · simp only [hrem0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hcall
    obtain ⟨rfl, rfl⟩ := hcall
    have hrem_nz : (BitVec.ofNat 64 st.rem != 0#64) = true :=
      bv_ofNat_bne_zero hrem0 (by have := hbs.remLe; omega)
    have h1_pc : h1.pc = PC_RBIT_OK := by
      simp only [h1, Result.toState_pc, b_rbit_chk.res, E.eval, BinOp.eval, CmpOp.eval]
      simp only [hbs.s4, hrem_nz]; decide
    have st_ok := vmBlk b_rbit_ok (by decide) h1 h1_pc trivial
    set h4 := b_rbit_ok.res.toState h1
    have hand1 : (BitVec.ofNat 64 st.buf &&& 1#64) = BitVec.ofNat 64 (st.buf % 2) :=
      byte_and_1 st.buf hbs.bufLt
    have hshr1 : (BitVec.ofNat 64 st.buf >>> ((1#64 : Word).toNat % 64)) = BitVec.ofNat 64 (st.buf / 2) := by
      have := hbs.bufLt; have : ((1#64 : Word).toNat % 64) = 1 := by decide
      rw [this]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]; omega
    have hsub1 : BitVec.ofNat 64 st.rem + 0xffffffffffffffff#64 = BitVec.ofNat 64 (st.rem - 1) := by
      have := hbs.remLe; interval_cases st.rem <;> first | exact absurd rfl hrem0 | decide
    refine ⟨h4, 7, by decide,
      Steps.of_eq (st_chk.trans st_ok)
        (by dsimp only [b_rbit_chk.res, b_rbit_ok.res])
        (by dsimp only [b_rbit_chk.res, b_rbit_ok.res]),
      ?_, ?_, ?_, by omega,
      { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := by dsimp only; have := hbs.bufLt; omega,
        remLe := by dsimp only; have := hbs.remLe; omega,
        s2 := hbs.s2,
        s3 := by change (h.getReg .x19 >>> ((1#64 : Word).toNat % 64)) = _; rw [hbs.s3, hshr1],
        s4 := by change h.getReg .x20 + 0xffffffffffffffff#64 = _; rw [hbs.s4, hsub1] },
      fun r h5 h11 h18 h19 h20 => by
        cases r <;> first
          | exact absurd rfl h5 | exact absurd rfl h11 | exact absurd rfl h18
          | exact absurd rfl h19 | exact absurd rfl h20 | rfl,
      fun _ => rfl⟩
    · change (h.getReg .x28 &&& 0xfffffffffffffffe#64) = retpc
      rw [ht3]; exact hret
    · change (h.getReg .x19 &&& 1#64) = BitVec.ofNat 64 (st.buf % 2)
      rw [hbs.s3, hand1]
    · change ((h.getReg .x11 <<< ((1#64 : Word).toNat % 64)) ||| (h.getReg .x19 &&& 1#64)) = _
      rw [hbs.s3, hand1]; rfl

/-! ### 2. `read_bits` (`PV 136 .. PV 141`): count in `x10` (`k ≥ 1`), result in `x10` -/

theorem readBitsAux_lt : ∀ k acc st val st',
    readBitsAux k acc st = some (val, st') → val < (acc + 1) * 2 ^ k := by
  intro k
  induction k with
  | zero => intro acc st val st' h; simp [readBitsAux] at h; omega
  | succ k ih =>
    intro acc st val st' h
    unfold readBitsAux at h
    cases hr : readBit st with
    | none => rw [hr] at h; cases h
    | some p =>
      rcases p with ⟨bit, st1⟩
      rw [hr] at h; simp only [Bind.bind, Option.bind_some] at h
      have hbit : bit < 2 := by
        unfold readBit at hr
        by_cases h0 : st.rem = 0
        · simp only [h0, ↓reduceIte] at hr
          cases hb : st.bytes with
          | nil => rw [hb] at hr; cases hr
          | cons b bs => rw [hb] at hr; simp only [Option.some.injEq, Prod.mk.injEq] at hr; omega
        · simp only [h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hr; omega
      have hlt := ih (acc * 2 + bit) st1 val st' h
      have hpow : (acc * 2 + bit + 1) * 2 ^ k ≤ (acc + 1) * 2 ^ (k + 1) := by
        rw [Nat.pow_succ]; nlinarith
      omega

theorem step_read_bits_aux :
    ∀ k (_hk : 0 < k) (_hklt : k < 64) (acc : Nat) (_hacc : acc < 2 ^ (64 - k))
      {h : MachineState} {st st' : BitSt} {val : Nat},
      BlobAt h → BitStAt h st →
      readBitsAux k acc st = some (val, st') →
      h.pc = PC_RB_LP →
      h.getReg .x17 = BitVec.ofNat 64 k →
      h.getReg .x11 = BitVec.ofNat 64 acc →
      ∃ h' steps, steps ≤ 13 * k ∧ Steps emuKeygenImage h steps steps h' ∧
        h'.pc = PV 139 ∧
        h'.getReg .x11 = BitVec.ofNat 64 val ∧
        h'.getReg .x1 = h.getReg .x1 ∧
        val < (acc + 1) * 2 ^ k ∧
        BitStAt h' st' ∧ BootRegsPreserved h h' ∧ h'.getReg .x10 = h.getReg .x10 ∧ h'.getReg .x13 = h.getReg .x13 ∧ (∀ a, h'.getMem a = h.getMem a) := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ hklt acc hacc h st st' val hblob hbs hcall hpc ha0 ha1
    unfold readBitsAux at hcall
    cases hrb : readBit st with
    | none => rw [hrb] at hcall; cases hcall
    | some p =>
      rcases p with ⟨bit, st1⟩
      rw [hrb] at hcall; simp only [Bind.bind, Option.bind_some] at hcall
      have st_call := vmBlk b_rb_call (by decide) h hpc trivial
      set h1 := b_rb_call.res.toState h
      have h1_bs : BitStAt h1 st :=
        { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := hbs.bufLt, remLe := hbs.remLe,
          s2 := hbs.s2, s3 := hbs.s3, s4 := hbs.s4 }
      obtain ⟨h2, krb, hkrb, st_rb, h2_pc, _, h2_a1_raw, hbit, h2_bs, h2_pres, h2_mem⟩ :=
        step_read_bit (retpc := PV 137) (hblob.of_mem_eq (h' := h1) (fun _ => rfl)) h1_bs hrb rfl rfl (by decide)
      have hacc_lt : acc * 2 + bit < 2 ^ 64 := by
        have hpow : 2 ^ (64 - (k + 1)) * 2 ≤ 2 ^ 64 := by
          have : 64 - (k + 1) + 1 ≤ 64 := by omega
          calc 2 ^ (64 - (k + 1)) * 2 = 2 ^ (64 - (k + 1) + 1) := (Nat.pow_succ _ _).symm
            _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) this
        omega
      have h2_a1 : h2.getReg .x11 = BitVec.ofNat 64 (acc * 2 + bit) := by
        rw [h2_a1_raw]
        change ((h.getReg .x11 <<< 1) ||| BitVec.ofNat 64 bit) = _
        rw [ha1]
        exact append_bit_nat hbit hacc_lt
      have h2_a0 : h2.getReg .x17 = BitVec.ofNat 64 (k + 1) :=
        (h2_pres .x17 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha0
      have st_step := vmBlk b_rb_step (by decide) h2 h2_pc trivial
      set h3 := b_rb_step.res.toState h2
      have h3_a0 : h3.getReg .x17 = BitVec.ofNat 64 k := by
        change h2.getReg .x17 + 0xffffffffffffffff#64 = _
        rw [h2_a0, bv_succ_add_neg1]
      have h3_a1 : h3.getReg .x11 = BitVec.ofNat 64 (acc * 2 + bit) := h2_a1
      have h3_ra : h3.getReg .x1 = h.getReg .x1 :=
        h2_pres .x1 (by decide) (by decide) (by decide) (by decide) (by decide)
      have h3_x10 : h3.getReg .x10 = h.getReg .x10 :=
        h2_pres .x10 (by decide) (by decide) (by decide) (by decide) (by decide)
      have h3_a3 : h3.getReg .x13 = h.getReg .x13 :=
        h2_pres .x13 (by decide) (by decide) (by decide) (by decide) (by decide)
      have h3_boot : BootRegsPreserved h h3 :=
        ⟨h2_pres .x2 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x8 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x9 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x21 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x24 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x25 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x22 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
      have h3_bs : BitStAt h3 st1 :=
        { posLe := h2_bs.posLe, bsEq := h2_bs.bsEq, bufLt := h2_bs.bufLt, remLe := h2_bs.remLe,
          s2 := h2_bs.s2, s3 := h2_bs.s3, s4 := h2_bs.s4 }
      have h3_mem : ∀ a, h3.getMem a = h.getMem a := h2_mem
      have h3_blob : BlobAt h3 := hblob.of_mem_eq h3_mem
      by_cases hk0 : k = 0
      · subst hk0
        simp only [readBitsAux, Option.some.injEq, Prod.mk.injEq] at hcall
        obtain ⟨rfl, rfl⟩ := hcall
        have h3_pc : h3.pc = PV 139 := by
          simp only [h3, Result.toState_pc, b_rb_step.res, E.eval, BinOp.eval, CmpOp.eval]
          simp only [show h2.getReg .x17 + 0xffffffffffffffff#64 = 0#64 from h3_a0]; decide
        exact ⟨h3, 1 + krb + 2, by omega,
          Steps.of_eq ((st_call.trans st_rb).trans st_step)
            (by dsimp only [b_rb_call.res, b_rb_step.res])
            (by dsimp only [b_rb_call.res, b_rb_step.res]),
          h3_pc, h3_a1, h3_ra, by omega, h3_bs, h3_boot, h3_x10, h3_a3, h3_mem⟩
      · have hnz : (BitVec.ofNat 64 k != 0#64) = true := bv_ofNat_bne_zero hk0 (by omega)
        have h3_pc : h3.pc = PC_RB_LP := by
          simp only [h3, Result.toState_pc, b_rb_step.res, E.eval, BinOp.eval, CmpOp.eval]
          simp only [show h2.getReg .x17 + 0xffffffffffffffff#64 = BitVec.ofNat 64 k from h3_a0, hnz]; decide
        have hacc' : acc * 2 + bit < 2 ^ (64 - k) := by
          have hpow : 2 ^ (64 - k) = 2 ^ (64 - (k + 1)) * 2 := by
            rw [show 64 - k = (64 - (k + 1)) + 1 by omega, Nat.pow_succ]
          omega
        obtain ⟨h4, ktail, hktail, st_tail, h4_pc, h4_a1, h4_ra, hval_lt, h4_bs, h4_boot, h4_x10, h4_a3, h4_mem⟩ :=
          ih (by omega) (by omega) (acc * 2 + bit) hacc' h3_blob h3_bs hcall h3_pc h3_a0 h3_a1
        have hval_lt' : val < (acc + 1) * 2 ^ (k + 1) := by
          have hpow : (acc * 2 + bit + 1) * 2 ^ k ≤ (acc + 1) * 2 ^ (k + 1) := by
            rw [Nat.pow_succ]; nlinarith
          omega
        exact ⟨h4, 1 + krb + 2 + ktail, by omega,
          Steps.of_eq (((st_call.trans st_rb).trans st_step).trans st_tail)
            (by dsimp only [b_rb_call.res, b_rb_step.res])
            (by dsimp only [b_rb_call.res, b_rb_step.res]),
          h4_pc, h4_a1, h4_ra.trans h3_ra, hval_lt', h4_bs,
          h3_boot.trans h4_boot, h4_x10.trans h3_x10, h4_a3.trans h3_a3, fun a => (h4_mem a).trans (h3_mem a)⟩

theorem step_read_bits {h : MachineState} {k val : Nat} {st st' : BitSt} {retpc : Word}
    (hk0 : 0 < k) (hklt : k < 64)
    (hblob : BlobAt h) (hbs : BitStAt h st)
    (hcall : readBits k st = some (val, st'))
    (hpc : h.pc = PC_READ_BITS)
    (ha7 : h.getReg .x17 = BitVec.ofNat 64 k)
    (hra : h.getReg .x1 = retpc)
    (hret : (retpc &&& 0xfffffffffffffffe#64) = retpc) :
    ∃ h' steps, steps ≤ 13 * k + 3 ∧ Steps emuKeygenImage h steps steps h' ∧
      h'.pc = retpc ∧
      h'.getReg .x11 = BitVec.ofNat 64 val ∧
      val < 2 ^ k ∧
      BitStAt h' st' ∧ BootRegsPreserved h h' ∧ h'.getReg .x10 = h.getReg .x10 ∧ h'.getReg .x13 = h.getReg .x13 ∧ (∀ a, h'.getMem a = h.getMem a) := by
  have st_init := vmBlk b_rb_init (by decide) h hpc trivial
  set h1 := b_rb_init.res.toState h
  have h1_bs : BitStAt h1 st :=
    { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := hbs.bufLt, remLe := hbs.remLe,
      s2 := hbs.s2, s3 := hbs.s3, s4 := hbs.s4 }
  have h0_lt : 0 < 2 ^ (64 - k) := Nat.two_pow_pos _
  obtain ⟨h2, kloop, hkloop, st_lp, h2_pc, h2_a1, h2_ra, hval_lt, h2_bs, h2_boot, h2_x10, h2_a3, h2_mem⟩ :=
    step_read_bits_aux k hk0 hklt 0 h0_lt (hblob.of_mem_eq (h' := h1) (fun _ => rfl)) h1_bs hcall rfl ha7 rfl
  have st_ret := vmBlk b_rb_ret (by decide) h2 h2_pc trivial
  set h3 := b_rb_ret.res.toState h2
  refine ⟨h3, 1 + kloop + 1, by omega,
    Steps.of_eq ((st_init.trans st_lp).trans st_ret)
      (by dsimp only [b_rb_init.res, b_rb_ret.res])
      (by dsimp only [b_rb_init.res, b_rb_ret.res]),
    ?_, ?_, by simpa using hval_lt,
    { posLe := h2_bs.posLe, bsEq := h2_bs.bsEq, bufLt := h2_bs.bufLt, remLe := h2_bs.remLe,
      s2 := h2_bs.s2, s3 := h2_bs.s3, s4 := h2_bs.s4 },
    h2_boot, h2_x10, h2_a3, h2_mem⟩
  · change (h2.getReg .x1 &&& 0xfffffffffffffffe#64) = retpc
    have h1_ra : h1.getReg .x1 = retpc := hra
    rw [h2_ra, h1_ra]; exact hret
  · change h2.getReg .x11 = _; exact h2_a1

/-! ### 3. `huff_dec` (`PV 138 .. PV 149`) & `huff_reg` (`PV 137`) -/

private def sumBytes : List Byte → Nat
  | [] => 0
  | b :: bs => b.toNat + sumBytes bs

private theorem b_hd_prev_pres : regFilePreserved [.x14] b_hd_prev.res.st.regs = true := by decide
private theorem b_hd_ret_pres  : regFilePreserved [] b_hd_ret.res.st.regs = true := by decide

private theorem step_hd_prev_ret (tblOff idx : Nat) (hidx_lt : tblOff + idx < vmKgData.length)
    {h6 : MachineState} {retpc : Word} {acc : List Word}
    (h6_pc : h6.pc = PV 151)
    (h6_a3 : h6.getReg .x13 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + idx))
    (h6_sp : h6.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE)
    (h6_ra : h6.getReg .x1 = retpc)
    (hret : (retpc &&& 0xfffffffffffffffe#64) = retpc)
    (hprev : tblOff = 0 → idx = 0 →
      ∃ prev rest', acc = prev :: rest' ∧
        h6.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) ∧
        acc.length ≤ N_UOPS ∧
        h6.getMem (VM_UOPS + BitVec.ofNat 64 (8 * rest'.length)) = prev) :
    ∃ h' k, k ≤ 4 ∧ Steps emuKeygenImage h6 k k h' ∧
      h'.pc = retpc ∧
      h'.getReg .x10 = h6.getReg .x10 ∧
      h'.getReg .x13 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + idx) ∧
      (if tblOff = 0 ∧ idx = 0 then
        match acc.head? with
        | some prev => h'.getReg .x14 = (prev.extractLsb' 8 8).zeroExtend 64
        | none => False
       else h'.getReg .x14 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + idx) <<< (3 : Nat)) ∧
      (∀ r, r ≠ .x14 → h'.getReg r = h6.getReg r) ∧
      (∀ a, h'.getMem a = h6.getMem a) := by
  have st_prev := vmBlk b_hd_prev (by decide) h6 h6_pc trivial
  set h7 := b_hd_prev.res.toState h6
  have h7_reg : ∀ r, r ≠ .x14 → h7.getReg r = h6.getReg r := fun r hr =>
    SymState.regsPreserved b_hd_prev_pres h6 _ r (by simpa using hr)
  have h7_mem : ∀ a, h7.getMem a = h6.getMem a := fun _ => rfl
  have h7_ra : h7.getReg .x1 = retpc := (h7_reg .x1 (by decide)).trans h6_ra
  have h7_a3 : h7.getReg .x13 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + idx) :=
    (h7_reg .x13 (by decide)).trans h6_a3
  have h7_14 : h7.getReg .x14 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + idx) <<< (3 : Nat) := by
    change h6.getReg .x13 <<< (3 : Nat) = _; rw [h6_a3]
  by_cases h00 : tblOff = 0 ∧ idx = 0
  · obtain ⟨ht0, hs0⟩ := h00
    obtain ⟨prev, rest', hacc_eq, hs0_eq, hacc_le, hprev_mem⟩ := hprev ht0 hs0
    have h7_pc : h7.pc = PV 153 := by
      simp only [h7, Result.toState_pc, b_hd_prev.res, E.eval, CmpOp.eval, h6_a3, h6_sp, ht0, hs0,
        Nat.add_zero, bne_self_eq_false]
      decide
    clear_value h7
    have hf_lbu_p : fetch emuKeygenImage h7 = some (.base (.LBU .x14 .x8 0xff9#12)) := by
      rw [vm_fetch_word 153 0xff944703#32 (by decide) h7 h7_pc]; rfl
    have haddr_p : h7.getReg .x8 + signExtend12 0xff9#12 =
        VM_UOPS + BitVec.ofNat 64 (8 * rest'.length) + 1#64 := by
      have h7_s0 : h7.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * (prev :: rest').length) := by
        rw [h7_reg .x8 (by decide), hs0_eq, hacc_eq]
      have h8m7 : BitVec.ofNat 64 8 + signExtend12 0xff9#12 = 1#64 := by decide
      rw [h7_s0, List.length_cons, Nat.mul_add, Nat.mul_one, ← bv_ofNat_add,
          BitVec.add_assoc, BitVec.add_assoc, h8m7, ← BitVec.add_assoc]
    have hv_lbu_p : accessValid (h7.getReg .x8 + signExtend12 0xff9#12) 1 = true := by
      rw [haddr_p]
      have hlt_r : rest'.length < N_UOPS := by rw [hacc_eq, List.length_cons] at hacc_le; omega
      exact (uop_ptr_valid rest'.length hlt_r).2.1
    have st_lbu_p := Steps_of_lbu hf_lbu_p hv_lbu_p
    set h8 := (h7.setReg .x14 ((h7.getByte (h7.getReg .x8 + signExtend12 0xff9#12)).zeroExtend 64)).setPC (h7.pc + 4#64)
    have h8_pc : h8.pc = PC_HD_RET := by change h7.pc + 4#64 = PC_HD_RET; rw [h7_pc]; decide
    have h8_reg : ∀ r, r ≠ .x14 → h8.getReg r = h7.getReg r := fun r hr => by
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
    have h8_14 : h8.getReg .x14 = (prev.extractLsb' 8 8).zeroExtend 64 := by
      have hg : h8.getReg .x14 = (h7.getByte (h7.getReg .x8 + signExtend12 0xff9#12)).zeroExtend 64 := by
        simp [h8, MachineState.getReg_setPC, MachineState.getReg_setReg_eq]
      rw [hg, haddr_p]
      have hlt_r : rest'.length < N_UOPS := by rw [hacc_eq, List.length_cons] at hacc_le; omega
      have hal1 : alignToDword (VM_UOPS + BitVec.ofNat 64 (8 * rest'.length) + 1#64) =
          VM_UOPS + BitVec.ofNat 64 (8 * rest'.length) := by
        apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat]
        simp only [VM_UOPS, N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hlt_r ⊢; omega
      have hbo1 : byteOffset (VM_UOPS + BitVec.ofNat 64 (8 * rest'.length) + 1#64) = 1 := by
        rw [byteOffset_eq]; simp only [VM_UOPS, N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hlt_r ⊢; omega
      have hmem7 : h7.getMem (VM_UOPS + BitVec.ofNat 64 (8 * rest'.length)) = prev := (h7_mem _).trans hprev_mem
      simp only [MachineState.getByte, hal1, hbo1, hmem7]
      apply BitVec.eq_of_toNat_eq
      simp only [extractByte, BitVec.extractLsb'_toNat, BitVec.truncate_eq_setWidth,
        BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
    have h8_mem : ∀ a, h8.getMem a = h7.getMem a := fun _ => rfl
    clear_value h8
    have st_ret := vmBlk b_hd_ret (by decide) h8 h8_pc trivial
    set h9 := b_hd_ret.res.toState h8
    have h9_reg : ∀ r, h9.getReg r = h8.getReg r := fun r =>
      SymState.regsPreserved b_hd_ret_pres h8 _ r (by simp)
    refine ⟨h9, 2 + 1 + 1, by omega,
      Steps.of_eq ((st_prev.trans st_lbu_p).trans st_ret)
        (by dsimp only [b_hd_prev.res, b_hd_ret.res])
        (by dsimp only [b_hd_prev.res, b_hd_ret.res]),
      ?_, ?_, ?_, ?_, ?_, fun a => (h8_mem a).trans (h7_mem a)⟩
    · change (h8.getReg .x1 &&& 0xfffffffffffffffe#64) = retpc
      rw [h8_reg .x1 (by decide), h7_ra]; exact hret
    · rw [h9_reg .x10, h8_reg .x10 (by decide), h7_reg .x10 (by decide)]
    · rw [h9_reg .x13, h8_reg .x13 (by decide), h7_a3]
    · simp only [↓reduceIte, ht0, hs0, and_self, hacc_eq, List.head?_cons]
      rw [h9_reg .x14, h8_14]
    · intro r hr; rw [h9_reg r, h8_reg r hr, h7_reg r hr]
  · have hne_bv : (BitVec.ofNat 64 (VM_DATA_BASE + tblOff + idx) !=
        BitVec.ofNat 64 VM_DATA_BASE) = true := by
      rw [bne_iff_ne]; intro heq
      have hto := congrArg BitVec.toNat heq
      rw [vmKgData_len] at hidx_lt
      simp only [BitVec.toNat_ofNat, VM_DATA_BASE] at hto
      apply h00; omega
    have h7_pc : h7.pc = PC_HD_RET := by
      simp only [h7, Result.toState_pc, b_hd_prev.res, E.eval, CmpOp.eval, h6_a3, h6_sp, hne_bv]
      decide
    clear_value h7
    have st_ret := vmBlk b_hd_ret (by decide) h7 h7_pc trivial
    set h8 := b_hd_ret.res.toState h7
    have h8_reg : ∀ r, h8.getReg r = h7.getReg r := fun r =>
      SymState.regsPreserved b_hd_ret_pres h7 _ r (by simp)
    refine ⟨h8, 2 + 1, by omega,
      Steps.of_eq (st_prev.trans st_ret)
        (by dsimp only [b_hd_prev.res, b_hd_ret.res])
        (by dsimp only [b_hd_prev.res, b_hd_ret.res]),
      ?_, ?_, ?_, ?_, ?_, h7_mem⟩
    · change (h7.getReg .x1 &&& 0xfffffffffffffffe#64) = retpc
      rw [h7_ra]; exact hret
    · rw [h8_reg .x10, h7_reg .x10 (by decide)]
    · rw [h8_reg .x13, h7_a3]
    · simp only [if_neg h00]
      rw [h8_reg .x14, h7_14]
    · intro r hr; rw [h8_reg r, h7_reg r hr]

set_option maxRecDepth 24000 in
private theorem step_huff_dec_aux (ordOnly : Bool) (maxLvl tblOff tblLen : Nat)
    (htbl_end : tblOff + tblLen ≤ vmKgData.length)
    (htbl_hdr : maxLvl ≤ tblLen)
    (hmax_le : maxLvl ≤ MAX_HLEN)
    (hord_valid : ordOnly = true → tblOff + 7 + 256 ≤ vmKgData.length)
    (hnon0_imm : ordOnly = false → tblOff ≠ 0) :
    ∀ (cnts : List Byte) (step code idx : Nat)
      {h : MachineState} {st st' : BitSt} {sym : Nat} {retpc : Word} {acc : List Word},
      step + cnts.length = maxLvl →
      cnts = ((vmKgData.drop tblOff).take maxLvl).drop step →
      idx + sumBytes cnts ≤ 256 →
      code < 2 ^ step →
      BlobAt h → BitStAt h st →
      huffDecAux ordOnly (((vmKgData.drop tblOff).take tblLen).drop 7) cnts code idx st = some (sym, st') →
      h.pc = PC_HD_LP →
      h.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE →
      h.getReg .x10 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + step) →
      h.getReg .x11 = BitVec.ofNat 64 code →
      h.getReg .x13 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + idx) →
      h.getReg .x1 = retpc →
      (retpc &&& 0xfffffffffffffffe#64) = retpc →
      (tblOff = 0 → sym = 0 → ∃ prev rest, acc = prev :: rest ∧
        h.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) ∧
        acc.length ≤ N_UOPS ∧
        h.getMem (VM_UOPS + BitVec.ofNat 64 (8 * rest.length)) = prev) →
      ∃ h' steps, steps ≤ 17 * cnts.length + 8 ∧ Steps emuKeygenImage h steps steps h' ∧
        h'.pc = retpc ∧
        (if ordOnly then
            h'.getReg .x13 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + sym) ∧
            (if tblOff = 0 ∧ sym = 0 then
              match acc.head? with
              | none => True
              | some prev => (h'.getReg .x14).truncate 8 = prev.extractLsb' 8 8
             else h'.getReg .x14 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + sym) <<< 3)
         else h'.getReg .x10 = (BitVec.ofNat 8 sym).signExtend 64) ∧
        sym < 256 ∧
        BitStAt h' st' ∧ BootRegsPreserved h h' ∧ (∀ a, h'.getMem a = h.getMem a) := by
  intro cnts
  induction cnts with
  | nil =>
    intro step code idx h st st' sym retpc acc _ _ _ _ _ _ hcall
    simp [huffDecAux] at hcall
  | cons cb rest ih =>
    intro step code idx h st st' sym retpc acc hlen hcnts hsum hcode hblob hbs hcall hpc hsp ha0 ha1 ha3 hra hret hprev
    unfold huffDecAux at hcall
    cases hrb : readBit st with
    | none => rw [hrb] at hcall; cases hcall
    | some p =>
      rcases p with ⟨bit, st1⟩
      rw [hrb] at hcall; simp only [Bind.bind, Option.bind_some] at hcall
      have st_call := vmBlk b_hd_call (by decide) h hpc trivial
      set h1 := b_hd_call.res.toState h
      have h1_bs : BitStAt h1 st :=
        { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := hbs.bufLt, remLe := hbs.remLe,
          s2 := hbs.s2, s3 := hbs.s3, s4 := hbs.s4 }
      obtain ⟨h2, krb, hkrb, st_rb, h2_pc, _, h2_a1_raw, hbit, h2_bs, h2_pres, h2_mem⟩ :=
        step_read_bit (retpc := PV 144) (hblob.of_mem_eq (h' := h1) (fun _ => rfl)) h1_bs hrb rfl rfl (by decide)
      have hstep_lt : step < MAX_HLEN := by simp only [List.length_cons] at hlen; omega
      have hcode_lt : code * 2 + bit < 2 ^ (step + 1) := by rw [Nat.pow_succ]; omega
      have hcode_64 : code * 2 + bit < 2 ^ 64 := by
        have : 2 ^ (step + 1) ≤ 2 ^ MAX_HLEN := Nat.pow_le_pow_right (by decide) (by omega)
        unfold MAX_HLEN at this; omega
      have h2_a1 : h2.getReg .x11 = BitVec.ofNat 64 (code * 2 + bit) := by
        rw [h2_a1_raw]
        change ((h.getReg .x11 <<< 1) ||| BitVec.ofNat 64 bit) = _
        rw [ha1]
        exact append_bit_nat hbit hcode_64
      have h2_sp : h2.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE :=
        (h2_pres .x2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsp
      have h2_s0 : h2.getReg .x8 = h.getReg .x8 :=
        h2_pres .x8 (by decide) (by decide) (by decide) (by decide) (by decide)
      have h2_a0 : h2.getReg .x10 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + step) :=
        (h2_pres .x10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha0
      have h2_a3 : h2.getReg .x13 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + idx) :=
        (h2_pres .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha3
      have h2_ra : h2.getReg .x1 = retpc :=
        (h2_pres .x1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hra
      have hpos_lt : tblOff + step < vmKgData.length := by simp only [List.length_cons] at hlen; omega
      have hcb_eq : cb = vmKgData[tblOff + step]'hpos_lt := by
        have h0 := congrArg (fun l => l[0]?) hcnts
        simp only [List.getElem?_cons_zero, List.getElem?_drop, Nat.add_zero, List.getElem?_take,
          if_pos (show step < maxLvl by simp only [List.length_cons] at hlen; omega), List.getElem?_eq_getElem hpos_lt, Option.some.injEq] at h0
        exact h0
      have hf_lbu : fetch emuKeygenImage h2 = some (.base (.LBU .x6 .x10 0#12)) := by
        rw [vm_fetch_word 144 0x00054303#32 (by decide) h2 h2_pc]; rfl
      have hv_lbu : accessValid (h2.getReg .x10 + signExtend12 0#12) 1 = true := by
        rw [h2_a0, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
        have heq : VM_DATA_BASE + tblOff + step = VM_DATA_BASE + (tblOff + step) := by omega
        rw [heq]; exact blob_addr_valid _ hpos_lt
      have st_lbu := Steps_of_lbu hf_lbu hv_lbu
      set h3 := (h2.setReg .x6 ((h2.getByte (h2.getReg .x10 + signExtend12 0#12)).zeroExtend 64)).setPC (h2.pc + 4#64)
      have h3_pc : h3.pc = PV 145 := by change h2.pc + 4#64 = PV 145; rw [h2_pc]; decide
      have h3_t1 : h3.getReg .x6 = BitVec.ofNat 64 cb.toNat := by
        have hg : h3.getReg .x6 = (h2.getByte (h2.getReg .x10 + signExtend12 0#12)).zeroExtend 64 := by
          simp [h3, MachineState.getReg_setPC, MachineState.getReg_setReg_eq]
        rw [hg, h2_a0, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
        have heq : VM_DATA_BASE + tblOff + step = VM_DATA_BASE + (tblOff + step) := by omega
        rw [heq]
        have hgetb : h2.getByte (BitVec.ofNat 64 (VM_DATA_BASE + (tblOff + step))) = cb := by
          rw [hcb_eq]; exact (hblob.of_mem_eq h2_mem) _ hpos_lt
        rw [hgetb]; apply BitVec.eq_of_toNat_eq
        simp [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
      have h3_sp : h3.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE := by
        simpa [h3, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h2_sp
      have h3_s0 : h3.getReg .x8 = h.getReg .x8 := by
        simpa [h3, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h2_s0
      have h3_a0 : h3.getReg .x10 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + step) := by
        simpa [h3, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h2_a0
      have h3_a1 : h3.getReg .x11 = BitVec.ofNat 64 (code * 2 + bit) := by
        simpa [h3, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h2_a1
      have h3_a3 : h3.getReg .x13 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + idx) := by
        simpa [h3, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h2_a3
      have h3_ra : h3.getReg .x1 = retpc := by
        simpa [h3, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h2_ra
      have h3_boot : BootRegsPreserved h h3 :=
        ⟨h2_pres .x2 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x8 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x9 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x21 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x24 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x25 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x22 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
      have st_cmp := vmBlk b_hd_cmp (by decide) h3 h3_pc trivial
      set h4 := b_hd_cmp.res.toState h3
      have hcb_lt : cb.toNat < 256 := cb.isLt
      have hult_eq :
          BitVec.ult (BitVec.ofNat 64 (code * 2 + bit) - BitVec.ofNat 64 cb.toNat)
            (BitVec.ofNat 64 (VM_DATA_BASE + tblOff + idx) + BitVec.ofNat 64 cb.toNat) =
          decide (¬ code * 2 + bit < cb.toNat) := by
        have h9 : 2 ^ (step + 1) ≤ 1024 := Nat.pow_le_pow_right (by decide : 0 < 2) (show step+1 ≤ 10 by unfold MAX_HLEN at hstep_lt; omega)
        rw [vmKgData_len] at htbl_end
        simp only [sumBytes] at hsum
        simp only [BitVec.ult, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE]
        rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
        omega
      by_cases hhit : code * 2 + bit < cb.toNat
      · -- HIT branch
        simp only [hhit, ↓reduceIte] at hcall
        have hord_lt : idx + (code * 2 + bit) < 256 := by
          simp only [sumBytes] at hsum; omega
        have h4_pc : h4.pc = PC_HD_HIT := by
          simp only [h4, Result.toState_pc, b_hd_cmp.res, E.eval, BinOp.eval, CmpOp.eval]
          simp only [h3_a1, h3_t1, h3_a3, hult_eq, decide_eq_false (not_not.mpr hhit)]; decide
        have st_hit := vmBlk b_hd_hit (by decide) h4 h4_pc trivial
        set h5 := b_hd_hit.res.toState h4
        have h5_a3 : h5.getReg .x13 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + (idx + (code * 2 + bit))) := by
          change (h3.getReg .x13 + h3.getReg .x6) + (h3.getReg .x11 - h3.getReg .x6) = _
          have cancel : ∀ a b c : Word, a + c + (b - c) = a + b := by
            intro a b c; rw [add_assoc, add_comm c, sub_add_cancel]
          rw [cancel, h3_a3, h3_a1]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE]
          rw [vmKgData_len] at htbl_end; omega
        have h5_pc : h5.pc = PV 150 := rfl
        have hf_lb : fetch emuKeygenImage h5 = some (.base (.LB .x10 .x13 7#12)) := by
          rw [vm_fetch_word 150 0x00768503#32 (by decide) h5 h5_pc]; rfl
        cases ordOnly with
        | true =>
          simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hcall
          obtain ⟨rfl, rfl⟩ := hcall
          have hsym_pos_lt : tblOff + 7 + (idx + (code * 2 + bit)) < vmKgData.length := by
            have := hord_valid rfl; omega
          have haddr_sym : h5.getReg .x13 + signExtend12 7#12 =
              BitVec.ofNat 64 (VM_DATA_BASE + (tblOff + 7 + (idx + (code * 2 + bit)))) := by
            rw [h5_a3, show signExtend12 7#12 = 7#64 from by decide]
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE, MAX_HLEN]
            rw [vmKgData_len] at hsym_pos_lt; omega
          have hv_lb : accessValid (h5.getReg .x13 + signExtend12 7#12) 1 = true := by
            rw [haddr_sym]; exact blob_addr_valid _ hsym_pos_lt
          have st_lb := Steps.of_lb hf_lb hv_lb
          set h6 := (h5.setReg .x10 ((h5.getByte (h5.getReg .x13 + signExtend12 7#12)).signExtend 64)).setPC (h5.pc + 4#64)
          have h6_pc : h6.pc = PV 151 := by change h5.pc + 4#64 = PV 151; rw [h5_pc]; decide
          have h5_sp : h5.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE := h3_sp
          have h5_s0 : h5.getReg .x8 = h.getReg .x8 := h3_s0
          have h5_ra : h5.getReg .x1 = retpc := h3_ra
          have h6_a3 : h6.getReg .x13 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + (idx + (code * 2 + bit))) := by
            simpa [h6, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h5_a3
          have h6_sp : h6.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE := by
            simpa [h6, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h5_sp
          have h6_s0 : h6.getReg .x8 = h.getReg .x8 := by
            simpa [h6, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h5_s0
          have h6_ra : h6.getReg .x1 = retpc := by
            simpa [h6, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h5_ra
          obtain ⟨h9, kp, hkp, st_pr, h9_pc, _, h9_a3, h9_14, h9_reg, h9_mem⟩ :=
            step_hd_prev_ret tblOff (idx + (code * 2 + bit)) (by omega) h6_pc h6_a3 h6_sp h6_ra hret
              (fun ht0 hs0 => by
                obtain ⟨prev, rest', hacc_eq, hs0_eq, hacc_le, hprev_mem⟩ := hprev ht0 hs0
                refine ⟨prev, rest', hacc_eq, h6_s0.trans hs0_eq, hacc_le, ?_⟩
                change h5.getMem _ = _
                rw [show h5.getMem _ = h2.getMem _ from rfl, h2_mem, show h1.getMem _ = h.getMem _ from rfl, hprev_mem])
          refine ⟨h9, 1 + krb + 1 + 4 + 1 + 1 + kp, by simp only [List.length_cons]; omega,
            Steps.of_eq ((((((st_call.trans st_rb).trans st_lbu).trans st_cmp).trans st_hit).trans st_lb).trans st_pr)
              (by dsimp only [b_hd_call.res, b_hd_cmp.res, b_hd_hit.res])
              (by dsimp only [b_hd_call.res, b_hd_cmp.res, b_hd_hit.res]),
            h9_pc, ?_, hord_lt,
            { posLe := h2_bs.posLe, bsEq := h2_bs.bsEq, bufLt := h2_bs.bufLt, remLe := h2_bs.remLe,
              s2 := (h9_reg .x18 (by decide)).trans h2_bs.s2,
              s3 := (h9_reg .x19 (by decide)).trans h2_bs.s3,
              s4 := (h9_reg .x20 (by decide)).trans h2_bs.s4 },
            ⟨(h9_reg .x2 (by decide)).trans h3_boot.1,
             (h9_reg .x8 (by decide)).trans h3_boot.2.1,
             (h9_reg .x9 (by decide)).trans h3_boot.2.2.1,
             (h9_reg .x21 (by decide)).trans h3_boot.2.2.2.1,
             (h9_reg .x24 (by decide)).trans h3_boot.2.2.2.2.1,
             (h9_reg .x25 (by decide)).trans h3_boot.2.2.2.2.2.1,
             (h9_reg .x22 (by decide)).trans h3_boot.2.2.2.2.2.2⟩,
            fun a => (h9_mem a).trans (h2_mem a)⟩
          simp only [↓reduceIte]
          refine ⟨h9_a3, ?_⟩
          by_cases h00 : tblOff = 0 ∧ idx + (code * 2 + bit) = 0
          · simp only [if_pos h00] at h9_14 ⊢
            cases hacc : acc with
            | nil => rw [hacc] at h9_14; exact h9_14.elim
            | cons prev rest' =>
              rw [hacc] at h9_14
              change h9.getReg .x14 = BitVec.zeroExtend 64 (BitVec.extractLsb' 8 8 prev) at h9_14
              change BitVec.truncate 8 (h9.getReg .x14) = BitVec.extractLsb' 8 8 prev
              rw [h9_14]
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
              omega
          · simp only [if_neg h00] at h9_14 ⊢
            exact h9_14
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hcall
          cases hgetsym : (((vmKgData.drop tblOff).take tblLen).drop 7)[idx + (code * 2 + bit)]? with
          | none => rw [hgetsym] at hcall; cases hcall
          | some sb =>
            rw [hgetsym] at hcall
            simp only [Bind.bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hcall
            obtain ⟨rfl, rfl⟩ := hcall
            have hsym_idx_lt : idx + (code * 2 + bit) < tblLen - 7 := by
              have := (List.getElem?_eq_some_iff.mp hgetsym).1
              simp only [List.length_drop, List.length_take] at this; omega
            have hsym_pos_lt : tblOff + 7 + (idx + (code * 2 + bit)) < vmKgData.length := by omega
            have hsb_eq : sb = vmKgData[tblOff + 7 + (idx + (code * 2 + bit))]'hsym_pos_lt := by
              rw [List.getElem?_drop, List.getElem?_take, if_pos (by omega), List.getElem?_drop,
                  List.getElem?_eq_getElem (by omega)] at hgetsym
              have := Option.some.inj hgetsym
              have heq_idx : tblOff + (7 + (idx + (code * 2 + bit))) =
                  tblOff + 7 + (idx + (code * 2 + bit)) := by omega
              simpa [heq_idx] using this.symm
            have haddr_sym : h5.getReg .x13 + signExtend12 7#12 =
                BitVec.ofNat 64 (VM_DATA_BASE + (tblOff + 7 + (idx + (code * 2 + bit)))) := by
              rw [h5_a3, show signExtend12 7#12 = 7#64 from by decide]
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE, MAX_HLEN]
              rw [vmKgData_len] at hsym_pos_lt; omega
            have hv_lb : accessValid (h5.getReg .x13 + signExtend12 7#12) 1 = true := by
              rw [haddr_sym]; exact blob_addr_valid _ hsym_pos_lt
            have st_lb := Steps.of_lb hf_lb hv_lb
            set h6 := (h5.setReg .x10 ((h5.getByte (h5.getReg .x13 + signExtend12 7#12)).signExtend 64)).setPC (h5.pc + 4#64)
            have h6_pc : h6.pc = PV 151 := by change h5.pc + 4#64 = PV 151; rw [h5_pc]; decide
            have h6_a0 : h6.getReg .x10 = (BitVec.ofNat 8 sb.toNat).signExtend 64 := by
              have hg : h6.getReg .x10 = (h5.getByte (h5.getReg .x13 + signExtend12 7#12)).signExtend 64 := by
                simp [h6, MachineState.getReg_setPC, MachineState.getReg_setReg_eq]
              rw [hg, haddr_sym]
              have hgetb : h5.getByte (BitVec.ofNat 64 (VM_DATA_BASE + (tblOff + 7 + (idx + (code * 2 + bit))))) = sb := by
                rw [hsb_eq]; exact (hblob.of_mem_eq h2_mem) _ hsym_pos_lt
              rw [hgetb]; simp [BitVec.ofNat_toNat]
            have h5_sp : h5.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE := h3_sp
            have h5_ra : h5.getReg .x1 = retpc := h3_ra
            have h6_a3 : h6.getReg .x13 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + (idx + (code * 2 + bit))) := by
              simpa [h6, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h5_a3
            have h6_sp : h6.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE := by
              simpa [h6, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h5_sp
            have h6_ra : h6.getReg .x1 = retpc := by
              simpa [h6, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h5_ra
            obtain ⟨h8, kp, hkp, st_pr, h8_pc, h8_a0, _, _, h8_reg, h8_mem⟩ :=
              step_hd_prev_ret (acc := acc) tblOff (idx + (code * 2 + bit)) (by omega) h6_pc h6_a3 h6_sp h6_ra hret
                (fun ht0 _ => absurd ht0 (hnon0_imm rfl))
            refine ⟨h8, 1 + krb + 1 + 4 + 1 + 1 + kp, by simp only [List.length_cons]; omega,
              Steps.of_eq ((((((st_call.trans st_rb).trans st_lbu).trans st_cmp).trans st_hit).trans st_lb).trans st_pr)
                (by dsimp only [b_hd_call.res, b_hd_cmp.res, b_hd_hit.res])
                (by dsimp only [b_hd_call.res, b_hd_cmp.res, b_hd_hit.res]),
              h8_pc, ?_, sb.isLt,
              { posLe := h2_bs.posLe, bsEq := h2_bs.bsEq, bufLt := h2_bs.bufLt, remLe := h2_bs.remLe,
                s2 := (h8_reg .x18 (by decide)).trans h2_bs.s2,
                s3 := (h8_reg .x19 (by decide)).trans h2_bs.s3,
                s4 := (h8_reg .x20 (by decide)).trans h2_bs.s4 },
              ⟨(h8_reg .x2 (by decide)).trans h3_boot.1,
               (h8_reg .x8 (by decide)).trans h3_boot.2.1,
               (h8_reg .x9 (by decide)).trans h3_boot.2.2.1,
               (h8_reg .x21 (by decide)).trans h3_boot.2.2.2.1,
               (h8_reg .x24 (by decide)).trans h3_boot.2.2.2.2.1,
               (h8_reg .x25 (by decide)).trans h3_boot.2.2.2.2.2.1,
               (h8_reg .x22 (by decide)).trans h3_boot.2.2.2.2.2.2⟩,
              fun a => (h8_mem a).trans (h2_mem a)⟩
            simp only [Bool.false_eq_true, ↓reduceIte]; exact h8_a0.trans h6_a0
      · -- MISS branch
        simp only [hhit, ↓reduceIte] at hcall
        have h4_pc : h4.pc = PV 143 := by
          simp only [h4, Result.toState_pc, b_hd_cmp.res, E.eval, BinOp.eval, CmpOp.eval]
          simp only [h3_a1, h3_t1, h3_a3, hult_eq, decide_eq_true hhit]; decide
        let h5 := h4
        have h5_a1 : h5.getReg .x11 = BitVec.ofNat 64 (code * 2 + bit - cb.toNat) := by
          change h3.getReg .x11 - h3.getReg .x6 = _
          rw [h3_a1, h3_t1]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt hcode_64, Nat.mod_eq_of_lt (by omega : cb.toNat < 2 ^ 64)]
          have hge : cb.toNat ≤ code * 2 + bit := by omega
          have hsub_lt : code * 2 + bit - cb.toNat < 2 ^ 64 := by omega
          rw [Nat.mod_eq_of_lt hsub_lt]; omega
        have h5_a3 : h5.getReg .x13 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + (idx + cb.toNat)) := by
          change h3.getReg .x13 + h3.getReg .x6 = _
          rw [h3_a3, h3_t1]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE]
          simp only [sumBytes] at hsum; rw [vmKgData_len] at htbl_end; omega
        have h5_a0 : h5.getReg .x10 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + (step + 1)) := by
          change h3.getReg .x10 + 1#64 = _
          rw [h3_a0]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE]
          rw [vmKgData_len] at hpos_lt; omega
        have hrest_eq : rest = ((vmKgData.drop tblOff).take maxLvl).drop (step + 1) := by
          have hdrop_succ : ∀ (l : List Byte) (n : Nat), l.drop (n + 1) = (l.drop n).tail := by
            intro l n; induction n generalizing l with
            | zero => cases l <;> rfl
            | succ n ih => cases l with | nil => rfl | cons _ t => exact ih t
          rw [hdrop_succ, ← hcnts]; rfl
        have h5_bs : BitStAt h5 st1 :=
          { posLe := h2_bs.posLe, bsEq := h2_bs.bsEq, bufLt := h2_bs.bufLt, remLe := h2_bs.remLe,
            s2 := h2_bs.s2, s3 := h2_bs.s3, s4 := h2_bs.s4 }
        obtain ⟨h6, ktail, hktail, st_tail, h6_pc, h6_res, hsym_lt, h6_bs, h6_boot, h6_mem⟩ :=
          ih (step + 1) (code * 2 + bit - cb.toNat) (idx + cb.toNat) (acc := acc)
            (by simp only [List.length_cons] at hlen; omega) hrest_eq
            (by simp only [sumBytes] at hsum; omega) (by omega)
            (hblob.of_mem_eq (h' := h5) h2_mem) h5_bs hcall h4_pc h3_sp h5_a0 h5_a1 h5_a3 h3_ra hret
            (fun ht0 hs0 => by
              obtain ⟨prev, rest', hacc_eq, hs0_eq, hacc_le, hpm⟩ := hprev ht0 hs0
              exact ⟨prev, rest', hacc_eq, h3_s0.trans hs0_eq, hacc_le, (h2_mem _).trans hpm⟩)
        exact ⟨h6, 1 + krb + 1 + 4 + ktail, by simp only [List.length_cons]; omega,
          Steps.of_eq ((((st_call.trans st_rb).trans st_lbu).trans st_cmp).trans st_tail)
            (by dsimp only [b_hd_call.res, b_hd_cmp.res])
            (by dsimp only [b_hd_call.res, b_hd_cmp.res]),
          h6_pc, h6_res, hsym_lt, h6_bs,
          h3_boot.trans h6_boot, fun a => (h6_mem a).trans (h2_mem a)⟩

theorem step_huff_dec (ordOnly : Bool) (maxLvl tblOff tblLen : Nat)
    (htbl_end : tblOff + tblLen ≤ vmKgData.length)
    (htbl_hdr : maxLvl ≤ tblLen)
    (hmax_le : maxLvl ≤ MAX_HLEN)
    (hsum : sumBytes ((vmKgData.drop tblOff).take maxLvl) ≤ 256)
    (hord_valid : ordOnly = true → tblOff + 7 + 256 ≤ vmKgData.length)
    (hnon0_imm : ordOnly = false → tblOff ≠ 0)
    {h : MachineState} {st st' : BitSt} {sym : Nat} {retpc : Word} {acc : List Word}
    (hblob : BlobAt h) (hbs : BitStAt h st)
    (hcall : huffDecMode ordOnly maxLvl ((vmKgData.drop tblOff).take tblLen) st = some (sym, st'))
    (hpc : h.pc = PC_HUFF_DEC)
    (hsp : h.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE)
    (ha0 : h.getReg .x10 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff))
    (hra : h.getReg .x1 = retpc)
    (hret : (retpc &&& 0xfffffffffffffffe#64) = retpc)
    (hprev : tblOff = 0 → sym = 0 → ∃ prev rest, acc = prev :: rest ∧
      h.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) ∧
      acc.length ≤ N_UOPS ∧
      h.getMem (VM_UOPS + BitVec.ofNat 64 (8 * rest.length)) = prev) :
    ∃ h' steps, steps ≤ 185 ∧ Steps emuKeygenImage h steps steps h' ∧
      h'.pc = retpc ∧
      (if ordOnly then
          h'.getReg .x13 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + sym) ∧
          (if tblOff = 0 ∧ sym = 0 then
            match acc.head? with
            | none => True
            | some prev => (h'.getReg .x14).truncate 8 = prev.extractLsb' 8 8
           else h'.getReg .x14 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + sym) <<< 3)
       else h'.getReg .x10 = (BitVec.ofNat 8 sym).signExtend 64) ∧
      sym < 256 ∧
      BitStAt h' st' ∧ BootRegsPreserved h h' ∧ (∀ a, h'.getMem a = h.getMem a) := by
  have st_init := vmBlk b_hd_init (by decide) h hpc trivial
  set h1 := b_hd_init.res.toState h
  have htake_eq : ((vmKgData.drop tblOff).take tblLen).take maxLvl =
      (vmKgData.drop tblOff).take maxLvl := by
    rw [List.take_take, Nat.min_eq_left htbl_hdr]
  have hcnts_len : ((vmKgData.drop tblOff).take maxLvl).length = maxLvl := by
    simp only [List.length_take, List.length_drop]; omega
  unfold huffDecMode at hcall
  rw [htake_eq] at hcall
  have h1_bs : BitStAt h1 st :=
    { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := hbs.bufLt, remLe := hbs.remLe,
      s2 := hbs.s2, s3 := hbs.s3, s4 := hbs.s4 }
  have h1_a0 : h1.getReg .x10 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + 0) := by
    change h.getReg .x10 = _; rw [ha0]; simp
  have h1_a3 : h1.getReg .x13 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + 0) := by
    have : h1.getReg .x13 = h.getReg .x10 := rfl
    rw [this, ha0]; simp
  obtain ⟨h2, ktail, hktail, st_tail, h2_pc, h2_res, hsym_lt, h2_bs, h2_boot, h2_mem⟩ :=
    step_huff_dec_aux ordOnly maxLvl tblOff tblLen htbl_end htbl_hdr hmax_le hord_valid hnon0_imm
      ((vmKgData.drop tblOff).take maxLvl) 0 0 0 (acc := acc)
      (by omega) rfl (by omega) (by decide)
      (hblob.of_mem_eq (h' := h1) (fun _ => rfl)) h1_bs hcall rfl hsp h1_a0 rfl h1_a3 hra hret hprev
  exact ⟨h2, 2 + ktail, by rw [hcnts_len] at hktail; unfold MAX_HLEN at hmax_le; omega,
    Steps.of_eq (st_init.trans st_tail) (by dsimp only [b_hd_init.res]) (by dsimp only [b_hd_init.res]),
    h2_pc, h2_res, hsym_lt, h2_bs, h2_boot, h2_mem⟩

private theorem sumBytes_tTag : sumBytes ((vmKgData.drop OFF_T_TAG).take MAX_HLEN) ≤ 256 := by decide +kernel
private theorem sumBytes_tReg : sumBytes ((vmKgData.drop OFF_T_REG).take 7) ≤ 256 := by decide +kernel
private theorem sumBytes_tImm : sumBytes ((vmKgData.drop OFF_T_IMM).take 7) ≤ 256 := by decide +kernel

theorem step_huff_reg {h : MachineState} {st st' : BitSt} {sym : Nat} {retpc : Word} {acc : List Word}
    (hblob : BlobAt h) (hbs : BitStAt h st)
    (hcall : vmRegDecode vmTReg acc st = some (sym, st'))
    (hpc : h.pc = PC_HUFF_REG)
    (hsp : h.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE)
    (hs0 : h.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * acc.length))
    (hacc_le : acc.length ≤ N_UOPS)
    (hprev_ok : ∀ prev rest, acc = prev :: rest → h.getMem (VM_UOPS + BitVec.ofNat 64 (8 * rest.length)) = prev)
    (hra : h.getReg .x1 = retpc)
    (hret : (retpc &&& 0xfffffffffffffffe#64) = retpc) :
    ∃ h' steps, steps ≤ 186 ∧ Steps emuKeygenImage h steps steps h' ∧
      h'.pc = retpc ∧
      (h'.getReg .x14).truncate 8 = (BitVec.ofNat 64 sym).truncate 8 ∧
      sym < 256 ∧
      BitStAt h' st' ∧ BootRegsPreserved h h' ∧ (∀ a, h'.getMem a = h.getMem a) := by
  unfold vmRegDecode at hcall
  cases hd : huffDecMode true 7 vmTReg st with
  | none => simp [hd] at hcall
  | some z =>
    obtain ⟨idx, bs⟩ := z
    simp [hd] at hcall
    have st_r := vmBlk b_huff_reg (by decide) h hpc trivial
    set h1 := b_huff_reg.res.toState h
    have h1_a0 : h1.getReg .x10 = BitVec.ofNat 64 (VM_DATA_BASE + OFF_T_REG) := by
      change h.getReg .x2 = _; rw [hsp]; decide
    have h1_bs : BitStAt h1 st :=
      { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := hbs.bufLt, remLe := hbs.remLe,
        s2 := hbs.s2, s3 := hbs.s3, s4 := hbs.s4 }
    by_cases hidx0 : idx = 0
    · subst hidx0
      simp only [↓reduceIte] at hcall
      cases hacc : acc with
      | nil => rw [hacc] at hcall; cases hcall
      | cons prev rest =>
        rw [hacc] at hcall; simp only [Option.some.injEq, Prod.mk.injEq] at hcall
        obtain ⟨rfl, rfl⟩ := hcall
        obtain ⟨h2, kdec, hkdec, st_dec, h2_pc, h2_a0, _, h2_bs, h2_boot, h2_mem⟩ :=
          step_huff_dec true 7 OFF_T_REG 7 (by rw [vmKgData_len]; decide) (by decide) (by decide)
            sumBytes_tReg (by intro _; rw [vmKgData_len]; decide) (by intro h; cases h)
            (acc := prev :: rest) (hblob.of_mem_eq (h' := h1) (fun _ => rfl)) h1_bs hd rfl hsp h1_a0 hra hret
            (fun _ _ => ⟨prev, rest, rfl, hacc ▸ hs0, hacc ▸ hacc_le, hprev_ok prev rest hacc⟩)
        refine ⟨h2, 1 + kdec, by omega,
          Steps.of_eq (st_r.trans st_dec) (by dsimp only [b_huff_reg.res]) (by dsimp only [b_huff_reg.res]),
          h2_pc, ?_, (prev.extractLsb' 8 8).isLt, h2_bs, h2_boot, h2_mem⟩
        simp only [↓reduceIte, OFF_T_REG, and_self, List.head?_cons] at h2_a0
        rw [h2_a0.2]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          BitVec.extractLsb'_toNat]
        omega
    · simp only [if_neg hidx0, Pure.pure, Option.some.injEq, Prod.mk.injEq] at hcall
      obtain ⟨rfl, rfl⟩ := hcall
      obtain ⟨h2, kdec, hkdec, st_dec, h2_pc, h2_a0, _, h2_bs, h2_boot, h2_mem⟩ :=
        step_huff_dec true 7 OFF_T_REG 7 (by rw [vmKgData_len]; decide) (by decide) (by decide)
          sumBytes_tReg (by intro _; rw [vmKgData_len]; decide) (by intro h; cases h)
          (acc := acc) (hblob.of_mem_eq (h' := h1) (fun _ => rfl)) h1_bs hd rfl hsp h1_a0 hra hret
          (fun _ h0 => absurd h0 hidx0)
      refine ⟨h2, 1 + kdec, by omega,
        Steps.of_eq (st_r.trans st_dec) (by dsimp only [b_huff_reg.res]) (by dsimp only [b_huff_reg.res]),
        h2_pc, ?_, ((regOffset idx).truncate 8).isLt, h2_bs, h2_boot, h2_mem⟩
      simp only [↓reduceIte, OFF_T_REG, true_and, if_neg hidx0] at h2_a0
      rw [h2_a0.2]
      apply BitVec.eq_of_toNat_eq
      simp only [regOffset, OFF_T_REG, BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth,
        BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega

/-! ### 4. Biased LZ77 copy loop (`PV 47 .. PV 54` → `PV 3`) -/

private theorem uops_dword_valid (idx : Nat) (hi : idx < N_UOPS) :
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx)) 8 = true := by
  apply accessValid_of_nat _ 8
  · simp only [VM_UOPS, N_UOPS, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat] at hi ⊢; omega
  · simp only [VM_UOPS, N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hi ⊢; omega

private theorem bv_sub_128_slt_byte (b : Byte) (hb : b.toNat < 128) :
    (!BitVec.slt (BitVec.ofNat 64 b.toNat + 0xffffffffffffff80#64) 0#64) = false := by
  revert b hb; decide

private theorem bv_sub_128_slt {n : Nat} (hn : n < 128) :
    (!BitVec.slt (BitVec.ofNat 64 n + 0xffffffffffffff80#64) 0#64) = false := by
  have h := bv_sub_128_slt_byte (BitVec.ofNat 8 n) (by simp only [BitVec.toNat_ofNat]; omega)
  simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 256)] using h

private theorem bv_sub_128_bge_byte (b : Byte) (hb : 128 ≤ b.toNat) :
    (!BitVec.slt (BitVec.ofNat 64 b.toNat + 0xffffffffffffff80#64) 0#64) = true := by
  revert b hb; decide

private theorem bv_sub_128_bge {n : Nat} (h1 : 128 ≤ n) (h2 : n < 256) :
    (!BitVec.slt (BitVec.ofNat 64 n + 0xffffffffffffff80#64) 0#64) = true := by
  have h := bv_sub_128_bge_byte (BitVec.ofNat 8 n) (by simp only [BitVec.toNat_ofNat]; omega)
  simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2] using h

private theorem bv_sub_128_eq_byte (b : Byte) (hb : 128 ≤ b.toNat) :
    BitVec.ofNat 64 b.toNat + 0xffffffffffffff80#64 = BitVec.ofNat 64 (b.toNat - 128) := by
  revert b hb; decide

private theorem bv_sub_128_eq {n : Nat} (h1 : 128 ≤ n) (h2 : n < 256) :
    BitVec.ofNat 64 n + 0xffffffffffffff80#64 = BitVec.ofNat 64 (n - 128) := by
  have h := bv_sub_128_eq_byte (BitVec.ofNat 8 n) (by simp only [BitVec.toNat_ofNat]; omega)
  simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2] using h

private theorem step_lz_cp {h0 : MachineState} (bias : Word) (dist : Nat) (hd_pos : 0 < dist) :
    ∀ (len : Nat) (_hlen : 0 < len) (_hlen128 : len < 128) {acc acc' : List Word} {st : BitSt} {h : MachineState},
      dist ≤ acc.length →
      acc.length + len ≤ N_UOPS →
      lzCopyAux bias dist len acc = some acc' →
      BootInv h h0 acc st dist →
      h.pc = PC_LZ_CP →
      (h.getReg .x8 - h.getReg .x22) + 0xfffffffffffffff8#64 = VM_UOPS + BitVec.ofNat 64 (8 * (acc.length - dist)) →
      h.getReg .x7  = bias →
      h.getReg .x25 = BitVec.ofNat 64 len →
      ∃ h', Steps emuKeygenImage h (9 * len) (9 * len) h' ∧
        h'.pc = PC_LOOP_CHK ∧
        h'.getReg .x21 = h.getReg .x21 ∧
        BootInv h' h0 acc' st dist ∧
        acc'.length = acc.length + len := by
  intro len
  induction len with
  | zero => intro hlen; omega
  | succ len ih =>
    intro _ hlen128 acc acc' st h hd_le hcap hlz hinv hpc ht0 ht2 hs9
    unfold lzCopyAux at hlz
    have hdm1 : dist - 1 < acc.length := by omega
    rw [List.getElem?_eq_getElem hdm1] at hlz
    simp only [Bind.bind, Option.bind_some] at hlz
    set w := acc[dist - 1]'hdm1
    have hsrc_lt : acc.length - dist < acc.length := by omega
    have hsrc_val : h.getMem (VM_UOPS + BitVec.ofNat 64 (8 * (acc.length - dist))) = w := by
      rw [hinv.uops (acc.length - dist) hsrc_lt, List.getElem_reverse]
      congr 1; omega
    have haddr := ht0
    rw [hinv.s0] at haddr
    have hobl : b_lz_cp_head.res.obligs h := by
      simp only [Result.obligs, b_lz_cp_head.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        BinOp.eval, haddr, hinv.s0, BitVec.add_zero]
      exact ⟨uops_dword_valid acc.length (by omega), uops_dword_valid (acc.length - dist) (by omega)⟩
    have st1a := vmBlk b_lz_cp_head (by decide) h hpc hobl
    set h1a := b_lz_cp_head.res.toState h
    have h1a_pc : h1a.pc = PV 54 := by
      simp only [h1a, Result.toState_pc, b_lz_cp_head.res, E.eval, BinOp.eval, CmpOp.eval]
      simp only [hs9, bv_sub_128_slt hlen128]; decide
    have h1a_mem : ∀ a, h1a.getMem a =
        if a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then w + bias else h.getMem a := by
      intro a
      simp only [h1a, Result.toState_getMem, b_lz_cp_head.res, memEval, Addr.eval, E.eval, BinOp.eval,
        haddr, ht2, hinv.s0, BitVec.add_zero, hsrc_val]
    have h1a_sp : h1a.getReg .x2 = h.getReg .x2 := rfl
    have h1a_s0 : h1a.getReg .x8 = h.getReg .x8 := rfl
    have h1a_s1 : h1a.getReg .x9 = h.getReg .x9 := rfl
    have h1a_s2 : h1a.getReg .x18 = h.getReg .x18 := rfl
    have h1a_s3 : h1a.getReg .x19 = h.getReg .x19 := rfl
    have h1a_s4 : h1a.getReg .x20 = h.getReg .x20 := rfl
    have h1a_s5 : h1a.getReg .x21 = h.getReg .x21 := rfl
    have h1a_s6 : h1a.getReg .x22 = h.getReg .x22 := rfl
    have h1a_s9 : h1a.getReg .x25 = h.getReg .x25 := rfl
    have h1a_t2 : h1a.getReg .x7 = h.getReg .x7 := rfl
    clear_value h1a
    have st1b := vmBlk b_lz_cp_tail (by decide) h1a h1a_pc trivial
    set h1 := b_lz_cp_tail.res.toState h1a
    have st1 : Steps emuKeygenImage h 9 9 h1 := Steps.of_eq (st1a.trans st1b)
      (by dsimp only [b_lz_cp_head.res, b_lz_cp_tail.res])
      (by dsimp only [b_lz_cp_head.res, b_lz_cp_tail.res])
    have h1_mem : ∀ a, h1.getMem a =
        if a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then w + bias else h.getMem a := by
      intro a
      rw [show h1.getMem a = h1a.getMem a from by rw [Result.toState_getMem]; rfl]
      exact h1a_mem a
    have h1_sp : h1.getReg .x2 = h1a.getReg .x2 := by rw [Result.toState_getReg]; rfl
    have h1_t2r : h1.getReg .x7 = h1a.getReg .x7 := by rw [Result.toState_getReg]; rfl
    have h1_s0r : h1.getReg .x8 = h1a.getReg .x8 + 8#64 := by rw [Result.toState_getReg]; rfl
    have h1_s1 : h1.getReg .x9 = h1a.getReg .x9 := by rw [Result.toState_getReg]; rfl
    have h1_s2 : h1.getReg .x18 = h1a.getReg .x18 := by rw [Result.toState_getReg]; rfl
    have h1_s3 : h1.getReg .x19 = h1a.getReg .x19 := by rw [Result.toState_getReg]; rfl
    have h1_s4 : h1.getReg .x20 = h1a.getReg .x20 := by rw [Result.toState_getReg]; rfl
    have h1_s5r : h1.getReg .x21 = h1a.getReg .x21 := by rw [Result.toState_getReg]; rfl
    have h1_s6 : h1.getReg .x22 = h1a.getReg .x22 := by rw [Result.toState_getReg]; rfl
    have h1_s9r : h1.getReg .x25 = h1a.getReg .x25 + 0xffffffffffffffff#64 := by rw [Result.toState_getReg]; rfl
    have h1_s0 : h1.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * ((w + bias) :: acc).length) := by
      rw [h1_s0r, h1a_s0, hinv.s0, BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
      rfl
    have h1_t0 : (h1.getReg .x8 - h1.getReg .x22) + 0xfffffffffffffff8#64 = VM_UOPS + BitVec.ofNat 64 (8 * (((w + bias) :: acc).length - dist)) := by
      rw [h1_s0r, h1_s6, h1a_s0, h1a_s6, show ∀ a b : Word, (a + 8#64) - b + 0xfffffffffffffff8#64 =
          a - b + 0xfffffffffffffff8#64 + 8#64 by
            intro a b; simp only [BitVec.sub_eq_add_neg]
            rw [BitVec.add_comm a 8#64, BitVec.add_assoc 8#64 a (-b),
                BitVec.add_assoc 8#64 (a + -b) 0xfffffffffffffff8#64, BitVec.add_comm 8#64],
          ht0, BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
      simp only [List.length_cons]
      congr 2; omega
    have h1_s9 : h1.getReg .x25 = BitVec.ofNat 64 len := by
      rw [h1_s9r, h1a_s9, hs9, bv_succ_add_neg1]
    have h1_pc_raw : h1.pc = if (h1a.getReg .x25 + 0xffffffffffffffff#64 != 0#64) then PC_LZ_CP else PC_LOOP_CHK := by
      rw [Result.toState_pc]; rfl
    clear_value h1
    have h1_inv : BootInv h1 h0 ((w + bias) :: acc) st dist :=
      { lenLe := by simp; omega
        sp := h1_sp.trans (h1a_sp.trans hinv.sp), s0 := h1_s0,
        s1 := h1_s1.trans (h1a_s1.trans hinv.s1), s6 := h1_s6.trans (h1a_s6.trans hinv.s6),
        lastDPos := hinv.lastDPos, lastDLt := hinv.lastDLt
        bs := { posLe := hinv.bs.posLe, bsEq := hinv.bs.bsEq, bufLt := hinv.bs.bufLt,
                remLe := hinv.bs.remLe, s2 := h1_s2.trans (h1a_s2.trans hinv.bs.s2),
                s3 := h1_s3.trans (h1a_s3.trans hinv.bs.s3), s4 := h1_s4.trans (h1a_s4.trans hinv.bs.s4) }
        blob := hinv.blob.of_set_uop (idx := acc.length) (by omega) (fun a hne => by rw [h1_mem, if_neg hne])
        uops := fun i hi => by
          simp only [List.length_cons] at hi
          simp only [List.reverse_cons]
          by_cases hilt : i < acc.length
          · rw [List.getElem_append_left (by rw [List.length_reverse]; exact hilt),
                h1_mem, if_neg (uops_slot_ne_earlier acc.length i hilt (by omega))]
            exact hinv.uops i hilt
          · have hieq : i = acc.length := by omega
            subst hieq
            rw [List.getElem_append_right (by rw [List.length_reverse])]
            simp [h1_mem]
        zeroTail := fun i hge hilt => by
          simp only [List.length_cons] at hge
          rw [h1_mem, if_neg (uops_slot_ne_later acc.length i (by omega) hilt)]
          exact hinv.zeroTail i (by omega) hilt
        outM := fun a ha => by
          rw [h1_mem, if_neg (uops_slot_ne_outside acc.length (by omega) ha)]
          exact hinv.outM a ha }
    by_cases hlen0 : len = 0
    · subst hlen0
      simp only [lzCopyAux, Option.some.injEq] at hlz
      subst hlz
      have h1_pc : h1.pc = PC_LOOP_CHK := by
        rw [h1_pc_raw, ← h1_s9r, h1_s9]; decide
      exact ⟨h1, st1, h1_pc, h1_s5r.trans h1a_s5, h1_inv, by simp⟩
    · have hnz : (BitVec.ofNat 64 len != 0#64) = true :=
        bv_ofNat_bne_zero hlen0 (lt_trans (Nat.lt_of_succ_lt hlen128)
          (Nat.lt_of_lt_of_le (show 128 < 2 ^ 8 by decide) (Nat.pow_le_pow_right (by decide) (by decide))))
      have h1_pc : h1.pc = PC_LZ_CP := by
        rw [h1_pc_raw, ← h1_s9r, h1_s9, hnz]; decide
      have h1_t2 : h1.getReg .x7 = bias := h1_t2r.trans (h1a_t2.trans ht2)
      have h1_s5 : h1.getReg .x21 = h.getReg .x21 := h1_s5r.trans h1a_s5
      obtain ⟨h2, st2, h2_pc, h2_s5, h2_inv, h2_len⟩ :=
        ih (by omega) (by omega) (by simp; omega) (by simp; omega) hlz h1_inv h1_pc h1_t0 h1_t2 h1_s9
      exact ⟨h2, Steps.of_eq (st1.trans st2) (by ring) (by ring),
        h2_pc, h2_s5.trans h1_s5, h2_inv, by simp only [List.length_cons] at h2_len; omega⟩

/-! ### 5. Literal branch (`PV 27 .. PV 125` → `PV 3`) -/

private theorem boot_slot_valid (idx : Nat) (hi : idx < N_UOPS) :
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx)) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 1#64) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 2#64) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 3#64) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 4#64) 4 = true ∧
    (VM_UOPS + BitVec.ofNat 64 (8 * idx)).toNat % 8 = 0 :=
  uop_ptr_valid idx hi

/-- Immediate post-fixup (`PV 29 .. PV 123` → `PV 124`). -/
private theorem step_boot_imm {hl6 : MachineState} {flB : Byte} {idx : Nat} {st4 st5 : BitSt} {imm0 : Word}
    (hl6_pc : hl6.pc = PV 24) (hl6_blob : BlobAt hl6) (hl6_bs : BitStAt hl6 st4)
    (hl6_s8 : hl6.getReg .x24 = BitVec.ofNat 64 (flB.toNat &&& 28))
    (hl6_sp : hl6.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE)
    (hl6_s0 : hl6.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * idx))
    (hl6_s1 : hl6.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS))
    (himm_call : vmImmediate vmTImm st4 = some (imm0, st5)) :
    ∃ h66 k66, k66 ≤ 490 ∧ Steps emuKeygenImage hl6 k66 k66 h66 ∧
      h66.pc = PV 34 ∧ h66.getReg .x10 = imm0 <<< immShiftAmt flB.toNat ∧
      h66.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE ∧
      h66.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * idx) ∧
      h66.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS) ∧
      h66.getReg .x22 = hl6.getReg .x22 ∧
      BitStAt h66 st5 ∧ (∀ a, h66.getMem a = hl6.getMem a) := by
  unfold vmImmediate at himm_call
  cases him : huffDec vmTImm st4 with
  | none => rw [him] at himm_call; cases himm_call
  | some pim =>
    rcases pim with ⟨sym, st'⟩
    rw [him] at himm_call
    simp only [Bind.bind, Option.bind_some] at himm_call
    have st_imc := vmBlk b_lit_imm_call (by decide) hl6 hl6_pc trivial
    set him1 := b_lit_imm_call.res.toState hl6
    have him1_a0 : him1.getReg .x10 = BitVec.ofNat 64 (VM_DATA_BASE + OFF_T_IMM) := by
      change hl6.getReg .x2 + BitVec.ofNat 64 OFF_T_IMM = _
      rw [hl6_sp]; decide
    have him1_bs : BitStAt him1 st4 :=
      { posLe := hl6_bs.posLe, bsEq := hl6_bs.bsEq, bufLt := hl6_bs.bufLt, remLe := hl6_bs.remLe,
        s2 := hl6_bs.s2, s3 := hl6_bs.s3, s4 := hl6_bs.s4 }
    obtain ⟨him2, kimd, hkimd, st_imd, him2_pc, him2_a0, hsym_lt, him2_bs, him2_boot, him2_mem⟩ :=
      step_huff_dec false 7 OFF_T_IMM (OFF_TAG_INFO - OFF_T_IMM) (by rw [vmKgData_len]; decide) (by decide) (by decide)
        sumBytes_tImm (by intro h; cases h) (by intro _; decide) (retpc := PV 26) (acc := [])
        (hl6_blob.of_mem_eq (h' := him1) (fun _ => rfl)) him1_bs him rfl hl6_sp him1_a0 rfl (by decide) (by intro h; simp [OFF_T_IMM] at h)
    simp only [Bool.false_eq_true, ↓reduceIte] at him2_a0
    have st_chk := vmBlk b_lit_imm_chk (by decide) him2 him2_pc trivial
    set him3 := b_lit_imm_chk.res.toState him2
    have hreach_scale :
        ∃ hsc ksc, ksc ≤ 480 ∧ Steps emuKeygenImage hl6 ksc ksc hsc ∧
          hsc.pc = PC_L_SCALE ∧ hsc.getReg .x10 = imm0 ∧
          hsc.getReg .x24 = BitVec.ofNat 64 (flB.toNat &&& 28) ∧
          hsc.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE ∧
          hsc.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * idx) ∧
          hsc.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS) ∧
          hsc.getReg .x22 = hl6.getReg .x22 ∧
          BitStAt hsc st5 ∧ (∀ a, hsc.getMem a = hl6.getMem a) := by
      set symB : Byte := BitVec.ofNat 8 sym
      have hsymB_toNat : symB.toNat = sym := by
        simp [symB, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsym_lt]
      by_cases hwide : 128 ≤ sym
      · simp only [hwide, ↓reduceIte] at himm_call
        by_cases hbad : 256 - sym = 0 ∨ 21 ≤ 256 - sym
        · rw [if_pos hbad] at himm_call; cases himm_call
        · rw [if_neg hbad] at himm_call
          have hw_pos : 0 < 256 - sym := by omega
          have hw_lt : 256 - sym < 21 := by omega
          cases hrb : readBits (256 - sym) st' with
          | none => rw [hrb] at himm_call; cases himm_call
          | some prb =>
            rcases prb with ⟨raw, st''⟩
            rw [hrb] at himm_call
            simp only [Bind.bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at himm_call
            obtain ⟨rfl, rfl⟩ := himm_call
            have him3_pc : him3.pc = PV 27 := by
              simp only [him3, Result.toState_pc, b_lit_imm_chk.res, E.eval, BinOp.eval, CmpOp.eval]
              have hnlt : ¬ sym < 128 := by omega
              simp only [him2_a0, signExtend_byte_bge_zero_lt128 symB, hsymB_toNat, decide_eq_false hnlt]; decide
            have st_irbc := vmBlk b_lit_imm_rb (by decide) him3 him3_pc trivial
            set him4 := b_lit_imm_rb.res.toState him3
            have him4_a7 : him4.getReg .x17 = BitVec.ofNat 64 (256 - sym) := by
              change 0#64 - him2.getReg .x10 = _
              rw [him2_a0]
              have := signExtend_byte_neg_eq symB (by omega)
              simpa [hsymB_toNat] using this
            have him4_a0 : him4.getReg .x10 = symB.signExtend 64 := him2_a0
            have him4_bs : BitStAt him4 st' :=
              { posLe := him2_bs.posLe, bsEq := him2_bs.bsEq, bufLt := him2_bs.bufLt, remLe := him2_bs.remLe,
                s2 := him2_bs.s2, s3 := him2_bs.s3, s4 := him2_bs.s4 }
            obtain ⟨him5, krb, hkrb, st_irb, him5_pc, him5_a1, _, him5_bs, him5_boot, him5_x10, _, him5_mem⟩ :=
              step_read_bits (retpc := PV 29) hw_pos (by omega) (hl6_blob.of_mem_eq (h' := him4) him2_mem) him4_bs hrb rfl him4_a7 rfl (by decide)
            have st_sext := vmBlk b_lit_imm_sext (by decide) him5 him5_pc trivial
            set him6 := b_lit_imm_sext.res.toState him5
            have him6_a0 : him6.getReg .x10 = sextNat raw (256 - sym) := by
              change ((him5.getReg .x11 <<< ((him5.getReg .x10).toNat % 64)).sshiftRight ((him5.getReg .x10).toNat % 64)) = _
              rw [him5_a1, him5_x10.trans him4_a0]
              have hmod := signExtend_byte_mod64 symB (by omega) (by omega)
              rw [hsymB_toNat] at hmod; rw [hmod]; rfl
            exact ⟨him6, 2 + kimd + 1 + 2 + krb + 2, by omega,
              Steps.of_eq (((((st_imc.trans st_imd).trans st_chk).trans st_irbc).trans st_irb).trans st_sext)
                (by dsimp only [b_lit_imm_call.res, b_lit_imm_chk.res, b_lit_imm_rb.res, b_lit_imm_sext.res])
                (by dsimp only [b_lit_imm_call.res, b_lit_imm_chk.res, b_lit_imm_rb.res, b_lit_imm_sext.res]),
              rfl, him6_a0,
              him5_boot.2.2.2.2.1.trans (him2_boot.2.2.2.2.1.trans hl6_s8),
              him5_boot.1.trans (him2_boot.1.trans hl6_sp),
              him5_boot.2.1.trans (him2_boot.2.1.trans hl6_s0),
              him5_boot.2.2.1.trans (him2_boot.2.2.1.trans hl6_s1),
              him5_boot.2.2.2.2.2.2.trans him2_boot.2.2.2.2.2.2,
              { posLe := him5_bs.posLe, bsEq := him5_bs.bsEq, bufLt := him5_bs.bufLt, remLe := him5_bs.remLe,
                s2 := him5_bs.s2, s3 := him5_bs.s3, s4 := him5_bs.s4 },
              fun a => (him5_mem a).trans (him2_mem a)⟩
      · simp only [hwide, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at himm_call
        obtain ⟨rfl, rfl⟩ := himm_call
        have him3_pc : him3.pc = PC_L_SCALE := by
          simp only [him3, Result.toState_pc, b_lit_imm_chk.res, E.eval, BinOp.eval, CmpOp.eval]
          have hlt128 : sym < 128 := by omega
          simp only [him2_a0, signExtend_byte_bge_zero_lt128 symB, hsymB_toNat, decide_eq_true hlt128]; decide
        exact ⟨him3, 2 + kimd + 1, by omega,
          Steps.of_eq ((st_imc.trans st_imd).trans st_chk)
            (by dsimp only [b_lit_imm_call.res, b_lit_imm_chk.res])
            (by dsimp only [b_lit_imm_call.res, b_lit_imm_chk.res]),
          him3_pc, him2_a0,
          him2_boot.2.2.2.2.1.trans hl6_s8,
          him2_boot.1.trans hl6_sp,
          him2_boot.2.1.trans hl6_s0,
          him2_boot.2.2.1.trans hl6_s1,
          him2_boot.2.2.2.2.2.2,
          { posLe := him2_bs.posLe, bsEq := him2_bs.bsEq, bufLt := him2_bs.bufLt, remLe := him2_bs.remLe,
            s2 := him2_bs.s2, s3 := him2_bs.s3, s4 := him2_bs.s4 },
          him2_mem⟩
    obtain ⟨hsc, ksc, hksc, st_sc, hsc_pc, hsc_a0, hsc_s8, hsc_sp, hsc_s0, hsc_s1, hsc_s6, hsc_bs, hsc_mem⟩ := hreach_scale
    have st_scale := vmBlk b_lit_scale (by decide) hsc hsc_pc trivial
    set h66 := b_lit_scale.res.toState hsc
    have h66_a0 : h66.getReg .x10 = imm0 <<< immShiftAmt flB.toNat := by
      change hsc.getReg .x10 <<<
        ((0x2030c000#64 >>> ((hsc.getReg .x24).toNat % 64)).toNat % 64) = _
      rw [hsc_a0, hsc_s8, imm_scale_shift_eq flB]
    exact ⟨h66, ksc + 3, by omega,
      Steps.of_eq (st_sc.trans st_scale) (by dsimp only [b_lit_scale.res]) (by dsimp only [b_lit_scale.res]),
      rfl, h66_a0, hsc_sp, hsc_s0, hsc_s1, hsc_s6,
      { posLe := hsc_bs.posLe, bsEq := hsc_bs.bsEq, bufLt := hsc_bs.bufLt, remLe := hsc_bs.remLe,
        s2 := hsc_bs.s2, s3 := hsc_bs.s3, s4 := hsc_bs.s4 },
      hsc_mem⟩

private theorem literal_flags : ∀ i : Fin N_TAGS,
    let f := (vmTagInfo.getD (2*i.val+1) 0#8).toNat
    f &&& 128 = 0 → f &&& 32 = 0 → f &&& 2 = 0 := by decide +kernel

private theorem patch_flags : ∀ i : Fin N_TAGS,
    let op := (vmTagInfo.getD (2*i.val) 0#8).toNat
    let f := (vmTagInfo.getD (2*i.val+1) 0#8).toNat
    f &&& 128 ≠ 0 → f &&& 64 = 0 → 128 ≤ op → (op - 128) &&& 32 = 0 → (op - 128) &&& 2 = 0 := by decide +kernel

private theorem shcopy (b : Byte) :
    BitVec.slt (BitVec.ofNat 64 b.toNat <<< ((62#64 : Word).toNat % 64)) 0#64 = decide (b.toNat &&& 2 ≠ 0) := by
  revert b; decide

private theorem shzero (b : Byte) (hb : ¬(b.toNat &&& 2) ≠ 0) :
    ((BitVec.ofNat 64 b.toNat <<< ((62#64 : Word).toNat % 64)) == 0#64) = decide (b.toNat &&& 1 = 0) := by
  revert hb b; decide

private theorem option_ite_bind {α β : Type} (c : Bool) (a b : Option α) (f : α → Option β) :
    (if c = true then a else b).bind f = if c = true then a.bind f else b.bind f := by
  cases c <;> rfl

private theorem vmPatchFields_eq_some {tReg tImm : List Byte} {fl : Nat} {acc : List Word}
    {u0 uop : Word} {st1 st5 : BitSt}
    (h : vmPatchFields tReg tImm fl acc u0 st1 = some (uop, st5)) :
    ∃ rd8 u1 st2 u2 st3 u3 st4,
      (if fl &&& 32 != 0 then (vmRegDecode tReg acc st1).bind fun (r, st') =>
          some (r, replaceByte u0 1 ((BitVec.ofNat 64 r).truncate 8), st')
       else some (0, u0, st1)) = some (rd8, u1, st2) ∧
      (if fl &&& 32 != 0 && fl &&& 2 != 0 then
          some (replaceByte u1 2 ((BitVec.ofNat 64 rd8).truncate 8), st2)
       else if fl &&& 1 != 0 then (vmRegDecode tReg acc st2).bind fun (r, st') =>
          some (replaceByte u1 2 ((BitVec.ofNat 64 r).truncate 8), st')
       else some (u1, st2)) = some (u2, st3) ∧
      (if fl &&& 64 != 0 then (vmRegDecode tReg acc st3).bind fun (r, st') =>
          some (replaceByte u2 3 ((BitVec.ofNat 64 r).truncate 8), st')
       else some (u2, st3)) = some (u3, st4) ∧
      (if fl &&& 28 == 0 then some (u3, st4)
       else (vmImmediate tImm st4).bind fun (w0, st') =>
          some (replaceWord32 u3 1 ((w0 <<< immShiftAmt fl).truncate 32), st')) = some (uop, st5) := by
  have h1 : ((if fl &&& 32 != 0 then (vmRegDecode tReg acc st1).bind fun (r, st') =>
        some (r, replaceByte u0 1 ((BitVec.ofNat 64 r).truncate 8), st')
      else some (0, u0, st1)).bind fun (rd8, u1, st2) =>
      (if fl &&& 32 != 0 && fl &&& 2 != 0 then
        some (replaceByte u1 2 ((BitVec.ofNat 64 rd8).truncate 8), st2)
      else if fl &&& 1 != 0 then (vmRegDecode tReg acc st2).bind fun (r, st') =>
        some (replaceByte u1 2 ((BitVec.ofNat 64 r).truncate 8), st')
      else some (u1, st2)).bind fun (u2, st3) =>
      (if fl &&& 64 != 0 then (vmRegDecode tReg acc st3).bind fun (r, st') =>
        some (replaceByte u2 3 ((BitVec.ofNat 64 r).truncate 8), st')
      else some (u2, st3)).bind fun (u3, st4) =>
      if fl &&& 28 == 0 then some (u3, st4)
      else (vmImmediate tImm st4).bind fun (w0, st') =>
        some (replaceWord32 u3 1 ((w0 <<< immShiftAmt fl).truncate 32), st')) = some (uop, st5) := by
    unfold vmPatchFields at h
    simpa only [Bind.bind, option_ite_bind, Option.bind_assoc] using h
  obtain ⟨⟨rd8, u1, st2⟩, h1a, h2a⟩ := Option.bind_eq_some_iff.mp h1
  obtain ⟨⟨u2, st3⟩, h2b, h3a⟩ := Option.bind_eq_some_iff.mp h2a
  obtain ⟨⟨u3, st4⟩, h3b, h4b⟩ := Option.bind_eq_some_iff.mp h3a
  exact ⟨rd8, u1, st2, u2, st3, u3, st4, h1a, h2b, h3b, h4b⟩

/-- Shared field-patching routine (`PC_LIT_RD = PV 9 .. PV 36 → PC_LOOP_CHK`),
used by BOTH `boot_lit` (after `sb s9, 0(s0)`) AND 2w biased `lz_patch` (after `sd (w+bias), 0(s0)`). -/
private theorem step_patch_fields {h0 hBase hStart : MachineState} {acc : List Word}
    {st1 st5 : BitSt} {lastD : Nat} {flB : Byte} {w0 uop : Word}
    (hacc_lt : acc.length < N_UOPS)
    (hBase_inv : BootInv hBase h0 acc st1 lastD)
    (hStart_pc : hStart.pc = PC_LIT_RD)
    (hStart_sp : hStart.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE)
    (hStart_s0 : hStart.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * acc.length))
    (hStart_s1 : hStart.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS))
    (hStart_s6 : hStart.getReg .x22 = BitVec.ofNat 64 (8 * (lastD - 1)))
    (hStart_s8 : hStart.getReg .x24 = BitVec.ofNat 64 flB.toNat)
    (hStart_bs : BitStAt hStart st1)
    (hStart_mem : ∀ a, hStart.getMem a =
      if a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then w0 else hBase.getMem a)
    (hflags : flB.toNat &&& 32 = 0 → flB.toNat &&& 2 = 0)
    (hpatch : vmPatchFields vmTReg vmTImm flB.toNat acc w0 st1 = some (uop, st5)) :
    ∃ hl8 k, k ≤ 1150 ∧ Steps emuKeygenImage hStart k k hl8 ∧
      hl8.pc = PC_LOOP_CHK ∧ hl8.getReg .x21 = PC_DECODE_LINK ∧ BootInv hl8 h0 (uop :: acc) st5 lastD := by
  have hslot := boot_slot_valid acc.length hacc_lt
  obtain ⟨rd8, u1, st2, u2, st3, u3, st4, hrd_call, hrs1_call, hrs2_call, himm_call⟩ :=
    vmPatchFields_eq_some hpatch
  have st_rdchk := vmBlk b_lit_rd_chk (by decide) hStart hStart_pc trivial
  set hl0 := b_lit_rd_chk.res.toState hStart
  have hl0_mem : ∀ a, hl0.getMem a =
      if a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then w0 else hBase.getMem a := hStart_mem
  have hprev_base : ∀ prev rest', acc = prev :: rest' → hBase.getMem (VM_UOPS + BitVec.ofNat 64 (8 * rest'.length)) = prev := by
    intro prev rest' hacc_eq; subst hacc_eq
    have hu := hBase_inv.uops rest'.length (by simp); rw [hu]; simp [List.reverse_cons]
  have hprev_uop : ∀ (hm : MachineState) (v : Word),
      (∀ a, hm.getMem a = if a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then v else hBase.getMem a) →
      ∀ prev rest', acc = prev :: rest' → hm.getMem (VM_UOPS + BitVec.ofNat 64 (8 * rest'.length)) = prev := by
    intro hm v hmeq prev rest' hacc_eq
    have hlt : rest'.length < acc.length := by rw [hacc_eq]; simp
    rw [hmeq, if_neg (uops_slot_ne_earlier acc.length rest'.length hlt hacc_lt)]
    exact hprev_base prev rest' hacc_eq
  have hl0_blob : BlobAt hl0 :=
    hBase_inv.blob.of_set_uop hacc_lt (fun a hne => by rw [hl0_mem, if_neg hne])
  -- Stage 1+2: rd8 and rs1_8 → `PC_L_RS2` (`PV 18`)
  have hreach_rs2_entry :
      ∃ hl3 k12, k12 ≤ 390 ∧ Steps emuKeygenImage hl0 k12 k12 hl3 ∧
      hl3.pc = PC_L_RS2 ∧
      hl3.getReg .x24 = BitVec.ofNat 64 flB.toNat ∧
      hl3.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE ∧
      hl3.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) ∧
      hl3.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS) ∧
      hl3.getReg .x22 = BitVec.ofNat 64 (8 * (lastD - 1)) ∧
      BitStAt hl3 st3 ∧
      (∀ a, hl3.getMem a = if a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then u2 else hBase.getMem a) := by
    by_cases hf1 : (flB.toNat &&& 32) ≠ 0
    · have hf1b : (flB.toNat &&& 32 != 0) = true := bne_iff_ne.mpr hf1
      simp only [hf1b, ↓reduceIte, Bool.true_and] at hrd_call hrs1_call
      cases hreg : vmRegDecode vmTReg acc st1 with
      | none => rw [hreg] at hrd_call; cases hrd_call
      | some pr =>
        rcases pr with ⟨r, st'⟩
        rw [hreg] at hrd_call
        simp only [Bind.bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hrd_call
        obtain ⟨hr_eq, rfl, hst_eq⟩ := hrd_call
        subst hr_eq; subst hst_eq
        have hl0_pc : hl0.pc = PV 11 := by
          simp only [hl0, Result.toState_pc, b_lit_rd_chk.res, E.eval, BinOp.eval, CmpOp.eval]
          simp only [hStart_s8, byte_flag_eq0 flB.toNat flB.isLt 32 (by decide), decide_eq_false hf1]; decide
        have st_rdc := vmBlk b_lit_rd_call (by decide) hl0 hl0_pc trivial
        set hr1 := b_lit_rd_call.res.toState hl0
        have hr1_bs : BitStAt hr1 st1 :=
          { posLe := hStart_bs.posLe, bsEq := hStart_bs.bsEq, bufLt := hStart_bs.bufLt, remLe := hStart_bs.remLe,
            s2 := hStart_bs.s2, s3 := hStart_bs.s3, s4 := hStart_bs.s4 }
        obtain ⟨hr2, krd, hkrd, st_rd, hr2_pc, hr2_a0, _, hr2_bs, hr2_boot, hr2_mem⟩ :=
          step_huff_reg (retpc := PV 12) (hl0_blob.of_mem_eq (h' := hr1) (fun _ => rfl)) hr1_bs hreg rfl hStart_sp hStart_s0 (by omega)
            (hprev_uop hl0 w0 hl0_mem) rfl (by decide)
        have hobl_rdst : b_lit_rd_st.res.obligs hr2 := by
          simp only [Result.obligs, b_lit_rd_st.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
            hr2_boot.2.1.trans hStart_s0]
          exact ⟨hslot.2.2.2.2.2, hslot.2.1⟩
        have st_rdst := vmBlk b_lit_rd_st (by decide) hr2 hr2_pc hobl_rdst
        set hr3 := b_lit_rd_st.res.toState hr2
        set w1 := replaceByte w0 1 ((BitVec.ofNat 64 r).truncate 8)
        have hr2_a0_t8 : (hr2.getReg .x14).truncate 8 = (BitVec.ofNat 64 r).truncate 8 := hr2_a0
        have hr3_mem : ∀ a, hr3.getMem a =
            if a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then w1 else hBase.getMem a := by
          intro a
          simp only [hr3, Result.toState_getMem, b_lit_rd_st.res, memEval, Addr.eval, E.eval,
            BinOp.eval, StoreKind.merge, hr2_boot.2.1.trans hStart_s0, hr2_a0_t8, BitVec.add_zero]
          by_cases he : a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length)
          · subst he; simp only [↓reduceIte, hr2_mem, show hr1.getMem _ = hl0.getMem _ from rfl, hl0_mem]; rfl
          · rw [if_neg he, if_neg he, hr2_mem, show hr1.getMem a = hl0.getMem a from rfl, hl0_mem, if_neg he]
        have hr3_s8 : hr3.getReg .x24 = BitVec.ofNat 64 flB.toNat := hr2_boot.2.2.2.2.1.trans hStart_s8
        have hr3_sp : hr3.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE := hr2_boot.1.trans hStart_sp
        have hr3_s0 : hr3.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := hr2_boot.2.1.trans hStart_s0
        have hr3_s1 : hr3.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS) := hr2_boot.2.2.1.trans hStart_s1
        have hr3_s6 : hr3.getReg .x22 = BitVec.ofNat 64 (8 * (lastD - 1)) := hr2_boot.2.2.2.2.2.2.trans hStart_s6
        have hr3_a0_t8 : (hr3.getReg .x14).truncate 8 = (BitVec.ofNat 64 r).truncate 8 := hr2_a0_t8
        have hr3_bs : BitStAt hr3 st' :=
          { posLe := hr2_bs.posLe, bsEq := hr2_bs.bsEq, bufLt := hr2_bs.bufLt, remLe := hr2_bs.remLe,
            s2 := hr2_bs.s2, s3 := hr2_bs.s3, s4 := hr2_bs.s4 }
        have hr3_blob : BlobAt hr3 :=
          hBase_inv.blob.of_set_uop hacc_lt (fun a hne => by rw [hr3_mem, if_neg hne])
        have hdo_rs1_st : ∀ {hs : MachineState} {sts : BitSt} {val : Nat},
            hs.pc = PC_L_RS1_ST →
            (hs.getReg .x14).truncate 8 = (BitVec.ofNat 64 val).truncate 8 →
            hs.getReg .x24 = BitVec.ofNat 64 flB.toNat →
            hs.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE →
            hs.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) →
            hs.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS) →
            hs.getReg .x22 = BitVec.ofNat 64 (8 * (lastD - 1)) →
            BitStAt hs sts →
            (∀ a, hs.getMem a = if a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then w1 else hBase.getMem a) →
            ∃ hl3, Steps emuKeygenImage hs 1 1 hl3 ∧ hl3.pc = PC_L_RS2 ∧
              hl3.getReg .x24 = BitVec.ofNat 64 flB.toNat ∧
              hl3.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE ∧
              hl3.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) ∧
              hl3.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS) ∧
              hl3.getReg .x22 = BitVec.ofNat 64 (8 * (lastD - 1)) ∧
              BitStAt hl3 sts ∧
              (∀ a, hl3.getMem a =
                if a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length)
                then replaceByte w1 2 ((BitVec.ofNat 64 val).truncate 8) else hBase.getMem a) := by
          intro hs sts val hspc hsa0 hss8 hssp hss0 hss1 hss6 hsbs hsmem
          have hobl : b_lit_rs1_st.res.obligs hs := by
            simp only [Result.obligs, b_lit_rs1_st.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hss0]
            exact ⟨hslot.2.2.2.2.2, hslot.2.2.1⟩
          have st_s := vmBlk b_lit_rs1_st (by decide) hs hspc hobl
          set hl3 := b_lit_rs1_st.res.toState hs
          refine ⟨hl3, Steps.of_eq st_s (by dsimp only [b_lit_rs1_st.res]) (by dsimp only [b_lit_rs1_st.res]),
            rfl, hss8, hssp, hss0, hss1, hss6,
            { posLe := hsbs.posLe, bsEq := hsbs.bsEq, bufLt := hsbs.bufLt, remLe := hsbs.remLe,
              s2 := hsbs.s2, s3 := hsbs.s3, s4 := hsbs.s4 }, fun a => ?_⟩
          simp only [hl3, Result.toState_getMem, b_lit_rs1_st.res, memEval, Addr.eval, E.eval,
            BinOp.eval, StoreKind.merge, hss0, hsa0, BitVec.add_zero]
          by_cases he : a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length)
          · subst he; simp only [↓reduceIte, hsmem]
          · rw [if_neg he, if_neg he, hsmem, if_neg he]
        by_cases hf4 : (flB.toNat &&& 2) ≠ 0
        · have hf4b : (flB.toNat &&& 2 != 0) = true := bne_iff_ne.mpr hf4
          simp only [hf4b, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrs1_call
          obtain ⟨rfl, rfl⟩ := hrs1_call
          have hr3_pc : hr3.pc = PC_L_RS1_ST := by
            simp only [hr3, Result.toState_pc, b_lit_rd_st.res, E.eval, BinOp.eval, CmpOp.eval]
            simp only [hr2_boot.2.2.2.2.1.trans hStart_s8, shcopy flB, decide_eq_true hf4]; decide
          obtain ⟨hl3, st_rs1st, hl3_pc, hl3_s8, hl3_sp, hl3_s0, hl3_s1, hl3_s6, hl3_bs, hl3_mem⟩ :=
            hdo_rs1_st hr3_pc hr3_a0_t8 hr3_s8 hr3_sp hr3_s0 hr3_s1 hr3_s6 hr3_bs hr3_mem
          exact ⟨hl3, 1 + krd + 3 + 1, by omega,
            Steps.of_eq (((st_rdc.trans st_rd).trans st_rdst).trans st_rs1st)
              (by dsimp only [b_lit_rd_call.res, b_lit_rd_st.res])
              (by dsimp only [b_lit_rd_call.res, b_lit_rd_st.res]),
            hl3_pc, hl3_s8, hl3_sp, hl3_s0, hl3_s1, hl3_s6, hl3_bs, hl3_mem⟩
        · have hf4b : (flB.toNat &&& 2 != 0) = false := by rw [show (flB.toNat &&& 2) = 0 by omega]; rfl
          simp only [hf4b, Bool.false_eq_true, ↓reduceIte] at hrs1_call
          have hr3_pc : hr3.pc = PC_L_RS1_CHK := by
            simp only [hr3, Result.toState_pc, b_lit_rd_st.res, E.eval, BinOp.eval, CmpOp.eval]
            simp only [hr2_boot.2.2.2.2.1.trans hStart_s8, shcopy flB, decide_eq_false hf4]; decide
          have st_b1 := vmBlk b_lit_rs1_b1 (by decide) hr3 hr3_pc trivial
          have htest : hr3.getReg .x5 = BitVec.ofNat 64 flB.toNat <<< ((62#64 : Word).toNat % 64) := by
            change (hr2.getReg .x24 <<< ((62#64 : Word).toNat % 64)) = _
            rw [hr2_boot.2.2.2.2.1.trans hStart_s8]
          set hr4 := b_lit_rs1_b1.res.toState hr3
          by_cases hf2 : (flB.toNat &&& 1) ≠ 0
          · have hf2b : (flB.toNat &&& 1 != 0) = true := bne_iff_ne.mpr hf2
            simp only [hf2b, ↓reduceIte] at hrs1_call
            cases hr1_dec : vmRegDecode vmTReg acc st' with
            | none => rw [hr1_dec] at hrs1_call; cases hrs1_call
            | some pr1 =>
              rcases pr1 with ⟨rs1_8, st3'⟩
              rw [hr1_dec] at hrs1_call
              simp only [Bind.bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hrs1_call
              obtain ⟨rfl, rfl⟩ := hrs1_call
              have hr4_pc : hr4.pc = PV 16 := by
                simp only [hr4, Result.toState_pc, b_lit_rs1_b1.res, E.eval, BinOp.eval, CmpOp.eval]
                simp only [htest, shzero flB hf4, decide_eq_false hf2]; decide
              have st_r1c := vmBlk b_lit_rs1_call (by decide) hr4 hr4_pc trivial
              set hr5 := b_lit_rs1_call.res.toState hr4
              have hr5_bs : BitStAt hr5 st' :=
                { posLe := hr3_bs.posLe, bsEq := hr3_bs.bsEq, bufLt := hr3_bs.bufLt, remLe := hr3_bs.remLe,
                  s2 := hr3_bs.s2, s3 := hr3_bs.s3, s4 := hr3_bs.s4 }
              obtain ⟨hr6, kr1, hkr1, st_r1, hr6_pc, hr6_a0, _, hr6_bs, hr6_boot, hr6_mem⟩ :=
                step_huff_reg (retpc := PV 17) (hr3_blob.of_mem_eq (h' := hr5) (fun _ => rfl)) hr5_bs hr1_dec rfl hr3_sp hr3_s0 (by omega)
                  (hprev_uop hr3 w1 hr3_mem) rfl (by decide)
              have hr6_a0_t8 : (hr6.getReg .x14).truncate 8 = (BitVec.ofNat 64 rs1_8).truncate 8 := hr6_a0
              obtain ⟨hl3, st_rs1st, hl3_pc, hl3_s8, hl3_sp, hl3_s0, hl3_s1, hl3_s6, hl3_bs, hl3_mem⟩ :=
                hdo_rs1_st hr6_pc hr6_a0_t8 (hr6_boot.2.2.2.2.1.trans hr3_s8) (hr6_boot.1.trans hr3_sp)
                  (hr6_boot.2.1.trans hr3_s0) (hr6_boot.2.2.1.trans hr3_s1) (hr6_boot.2.2.2.2.2.2.trans hr3_s6)
                  hr6_bs (fun a => (hr6_mem a).trans (hr3_mem a))
              exact ⟨hl3, 1 + krd + 3 + 1 + 1 + kr1 + 1, by omega,
                Steps.of_eq ((((((st_rdc.trans st_rd).trans st_rdst).trans st_b1).trans st_r1c).trans st_r1).trans st_rs1st)
                  (by dsimp only [b_lit_rd_call.res, b_lit_rd_st.res, b_lit_rs1_b1.res, b_lit_rs1_call.res])
                  (by dsimp only [b_lit_rd_call.res, b_lit_rd_st.res, b_lit_rs1_b1.res, b_lit_rs1_call.res]),
                hl3_pc, hl3_s8, hl3_sp, hl3_s0, hl3_s1, hl3_s6, hl3_bs, hl3_mem⟩
          · have hf2b : (flB.toNat &&& 1 != 0) = false := by rw [show (flB.toNat &&& 1) = 0 by omega]; rfl
            simp only [hf2b, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrs1_call
            obtain ⟨rfl, rfl⟩ := hrs1_call
            have hr4_pc : hr4.pc = PC_L_RS2 := by
              simp only [hr4, Result.toState_pc, b_lit_rs1_b1.res, E.eval, BinOp.eval, CmpOp.eval]
              have hf2_0 : (flB.toNat &&& 1) = 0 := by omega
              simp only [htest, shzero flB hf4, decide_eq_true hf2_0]; decide
            exact ⟨hr4, 1 + krd + 3 + 1, by omega,
              Steps.of_eq (((st_rdc.trans st_rd).trans st_rdst).trans st_b1)
                (by dsimp only [b_lit_rd_call.res, b_lit_rd_st.res, b_lit_rs1_b1.res])
                (by dsimp only [b_lit_rd_call.res, b_lit_rd_st.res, b_lit_rs1_b1.res]),
              hr4_pc, hr3_s8, hr3_sp, hr3_s0, hr3_s1, hr3_s6,
              { posLe := hr3_bs.posLe, bsEq := hr3_bs.bsEq, bufLt := hr3_bs.bufLt, remLe := hr3_bs.remLe,
                s2 := hr3_bs.s2, s3 := hr3_bs.s3, s4 := hr3_bs.s4 },
              fun a => by rw [show hr4.getMem a = hr3.getMem a from rfl, hr3_mem]⟩
    · have hf1_0 : (flB.toNat &&& 32) = 0 := by omega
      have hf1b : (flB.toNat &&& 32 != 0) = false := by simp [hf1_0]
      simp only [hf1b, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Option.some.injEq, Prod.mk.injEq] at hrd_call hrs1_call
      obtain ⟨rfl, rfl, rfl⟩ := hrd_call
      have hl0_pc : hl0.pc = PV 13 := by
        simp only [hl0, Result.toState_pc, b_lit_rd_chk.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [hStart_s8, byte_flag_eq0 flB.toNat flB.isLt 32 (by decide), decide_eq_true hf1_0]; decide
      have hf4 : ¬(flB.toNat &&& 2) ≠ 0 := not_not.mpr (hflags hf1_0)
      have st_skip := vmBlk b_lit_skip (by decide) hl0 hl0_pc trivial
      set hskip := b_lit_skip.res.toState hl0
      have hskip_pc : hskip.pc = PC_L_RS1_CHK := by
        simp only [hskip, Result.toState_pc, b_lit_skip.res, E.eval, BinOp.eval, CmpOp.eval]
        have h0_s8 : hl0.getReg .x24 = BitVec.ofNat 64 flB.toNat := hStart_s8
        simp only [h0_s8, shcopy flB, decide_eq_false hf4]; decide
      have htest : hskip.getReg .x5 = BitVec.ofNat 64 flB.toNat <<< ((62#64 : Word).toNat % 64) := by
        change hStart.getReg .x24 <<< ((62#64 : Word).toNat % 64) = _
        rw [hStart_s8]
      have st_b1 := st_skip.trans (vmBlk b_lit_rs1_b1 (by decide) hskip hskip_pc trivial)
      set hr4 := b_lit_rs1_b1.res.toState hskip
      by_cases hf2 : (flB.toNat &&& 1) ≠ 0
      · have hf2b : (flB.toNat &&& 1 != 0) = true := bne_iff_ne.mpr hf2
        simp only [hf2b, ↓reduceIte] at hrs1_call
        cases hr1_dec : vmRegDecode vmTReg acc st1 with
        | none => rw [hr1_dec] at hrs1_call; cases hrs1_call
        | some pr1 =>
          rcases pr1 with ⟨rs1_8, st3'⟩
          rw [hr1_dec] at hrs1_call
          simp only [Bind.bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hrs1_call
          obtain ⟨rfl, rfl⟩ := hrs1_call
          have hr4_pc : hr4.pc = PV 16 := by
            simp only [hr4, Result.toState_pc, b_lit_rs1_b1.res, E.eval, BinOp.eval, CmpOp.eval]
            simp only [htest, shzero flB hf4, decide_eq_false hf2]; decide
          have st_r1c := vmBlk b_lit_rs1_call (by decide) hr4 hr4_pc trivial
          set hr5 := b_lit_rs1_call.res.toState hr4
          have hr5_bs : BitStAt hr5 st1 :=
            { posLe := hStart_bs.posLe, bsEq := hStart_bs.bsEq, bufLt := hStart_bs.bufLt, remLe := hStart_bs.remLe,
              s2 := hStart_bs.s2, s3 := hStart_bs.s3, s4 := hStart_bs.s4 }
          obtain ⟨hr6, kr1, hkr1, st_r1, hr6_pc, hr6_a0, _, hr6_bs, hr6_boot, hr6_mem⟩ :=
            step_huff_reg (retpc := PV 17) (hl0_blob.of_mem_eq (h' := hr5) (fun _ => rfl)) hr5_bs hr1_dec rfl hStart_sp hStart_s0 (by omega)
              (hprev_uop hl0 w0 hl0_mem) rfl (by decide)
          have hr6_a0_t8 : (hr6.getReg .x14).truncate 8 = (BitVec.ofNat 64 rs1_8).truncate 8 := hr6_a0
          have hobl : b_lit_rs1_st.res.obligs hr6 := by
            simp only [Result.obligs, b_lit_rs1_st.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
              hr6_boot.2.1.trans hStart_s0]
            exact ⟨hslot.2.2.2.2.2, hslot.2.2.1⟩
          have st_rs1st := vmBlk b_lit_rs1_st (by decide) hr6 hr6_pc hobl
          set hl3 := b_lit_rs1_st.res.toState hr6
          refine ⟨hl3, 3 + 1 + kr1 + 1, by omega,
            Steps.of_eq (((st_b1.trans st_r1c).trans st_r1).trans st_rs1st)
              (by dsimp only [b_lit_skip.res, b_lit_rs1_b1.res, b_lit_rs1_call.res, b_lit_rs1_st.res])
              (by dsimp only [b_lit_skip.res, b_lit_rs1_b1.res, b_lit_rs1_call.res, b_lit_rs1_st.res]),
            rfl,
            hr6_boot.2.2.2.2.1.trans hStart_s8, hr6_boot.1.trans hStart_sp,
            hr6_boot.2.1.trans hStart_s0, hr6_boot.2.2.1.trans hStart_s1,
            hr6_boot.2.2.2.2.2.2.trans hStart_s6,
            { posLe := hr6_bs.posLe, bsEq := hr6_bs.bsEq, bufLt := hr6_bs.bufLt, remLe := hr6_bs.remLe,
              s2 := hr6_bs.s2, s3 := hr6_bs.s3, s4 := hr6_bs.s4 }, fun a => ?_⟩
          simp only [hl3, Result.toState_getMem, b_lit_rs1_st.res, memEval, Addr.eval, E.eval,
            BinOp.eval, StoreKind.merge, hr6_boot.2.1.trans hStart_s0, hr6_a0_t8, BitVec.add_zero]
          by_cases he : a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length)
          · subst he; simp only [↓reduceIte, hr6_mem, show hr5.getMem _ = hl0.getMem _ from rfl, hl0_mem]
          · rw [if_neg he, if_neg he, hr6_mem, show hr5.getMem a = hl0.getMem a from rfl, hl0_mem, if_neg he]
      · have hf2b : (flB.toNat &&& 1 != 0) = false := by rw [show (flB.toNat &&& 1) = 0 by omega]; rfl
        simp only [hf2b, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrs1_call
        obtain ⟨rfl, rfl⟩ := hrs1_call
        have hr4_pc : hr4.pc = PC_L_RS2 := by
          simp only [hr4, Result.toState_pc, b_lit_rs1_b1.res, E.eval, BinOp.eval, CmpOp.eval]
          have hf2_0 : (flB.toNat &&& 1) = 0 := by omega
          simp only [htest, shzero flB hf4, decide_eq_true hf2_0]; decide
        exact ⟨hr4, 3, by decide,
          Steps.of_eq st_b1 (by dsimp only [b_lit_skip.res, b_lit_rs1_b1.res]) (by dsimp only [b_lit_skip.res, b_lit_rs1_b1.res]),
          hr4_pc, hStart_s8, hStart_sp, hStart_s0, hStart_s1, hStart_s6,
          { posLe := hStart_bs.posLe, bsEq := hStart_bs.bsEq, bufLt := hStart_bs.bufLt, remLe := hStart_bs.remLe,
            s2 := hStart_bs.s2, s3 := hStart_bs.s3, s4 := hStart_bs.s4 },
          fun a => by rw [show hr4.getMem a = hl0.getMem a from rfl, hl0_mem]⟩
  obtain ⟨hl3, k12, hk12, st_l12, hl3_pc, hl3_s8, hl3_sp, hl3_s0, hl3_s1, hl3_s6, hl3_bs, hl3_mem⟩ := hreach_rs2_entry
  -- Stage 3: rs2_8 → `PC_L_IMM` (`PV 22`)
  have st_rs2chk := vmBlk b_lit_rs2_chk (by decide) hl3 hl3_pc trivial
  set hl4 := b_lit_rs2_chk.res.toState hl3
  have hl4_blob : BlobAt hl4 := hBase_inv.blob.of_set_uop hacc_lt (fun a hne => by rw [show hl4.getMem a = hl3.getMem a from rfl, hl3_mem, if_neg hne])
  have hreach_imm_entry :
      ∃ hl5 k3, k3 ≤ 195 ∧ Steps emuKeygenImage hl4 k3 k3 hl5 ∧
      hl5.pc = PC_L_IMM ∧
      hl5.getReg .x24 = BitVec.ofNat 64 flB.toNat ∧
      hl5.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE ∧
      hl5.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) ∧
      hl5.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS) ∧
      hl5.getReg .x22 = BitVec.ofNat 64 (8 * (lastD - 1)) ∧
      BitStAt hl5 st4 ∧
      (∀ a, hl5.getMem a = if a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then u3 else hBase.getMem a) := by
    by_cases hf8 : (flB.toNat &&& 64) ≠ 0
    · have hf8b : (flB.toNat &&& 64 != 0) = true := bne_iff_ne.mpr hf8
      simp only [hf8b, ↓reduceIte] at hrs2_call
      cases hr2_dec : vmRegDecode vmTReg acc st3 with
      | none => rw [hr2_dec] at hrs2_call; cases hrs2_call
      | some pr2 =>
        rcases pr2 with ⟨rs2_8, st4'⟩
        rw [hr2_dec] at hrs2_call
        simp only [Bind.bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hrs2_call
        obtain ⟨rfl, rfl⟩ := hrs2_call
        have hl4_pc : hl4.pc = PV 20 := by
          simp only [hl4, Result.toState_pc, b_lit_rs2_chk.res, E.eval, BinOp.eval, CmpOp.eval]
          simp only [hl3_s8, byte_flag_eq0 flB.toNat flB.isLt 64 (by decide), decide_eq_false hf8]; decide
        have st_r2c := vmBlk b_lit_rs2_call (by decide) hl4 hl4_pc trivial
        set hr1 := b_lit_rs2_call.res.toState hl4
        have hr1_bs : BitStAt hr1 st3 :=
          { posLe := hl3_bs.posLe, bsEq := hl3_bs.bsEq, bufLt := hl3_bs.bufLt, remLe := hl3_bs.remLe,
            s2 := hl3_bs.s2, s3 := hl3_bs.s3, s4 := hl3_bs.s4 }
        obtain ⟨hr2, kr2, hkr2, st_r2, hr2_pc, hr2_a0, _, hr2_bs, hr2_boot, hr2_mem⟩ :=
          step_huff_reg (retpc := PV 21) (hl4_blob.of_mem_eq (h' := hr1) (fun _ => rfl)) hr1_bs hr2_dec rfl hl3_sp hl3_s0 (by omega)
            (hprev_uop hl4 u2 (fun a => (show hl4.getMem a = hl3.getMem a from rfl).trans (hl3_mem a))) rfl (by decide)
        have hr2_a0_t8 : (hr2.getReg .x14).truncate 8 = (BitVec.ofNat 64 rs2_8).truncate 8 := hr2_a0
        have hobl : b_lit_rs2_st.res.obligs hr2 := by
          simp only [Result.obligs, b_lit_rs2_st.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
            hr2_boot.2.1.trans hl3_s0]
          exact ⟨hslot.2.2.2.2.2, hslot.2.2.2.1⟩
        have st_r2st := vmBlk b_lit_rs2_st (by decide) hr2 hr2_pc hobl
        set hl5 := b_lit_rs2_st.res.toState hr2
        refine ⟨hl5, 1 + kr2 + 1, by omega,
          Steps.of_eq ((st_r2c.trans st_r2).trans st_r2st)
            (by dsimp only [b_lit_rs2_call.res, b_lit_rs2_st.res])
            (by dsimp only [b_lit_rs2_call.res, b_lit_rs2_st.res]),
          rfl,
          hr2_boot.2.2.2.2.1.trans hl3_s8, hr2_boot.1.trans hl3_sp,
          hr2_boot.2.1.trans hl3_s0, hr2_boot.2.2.1.trans hl3_s1,
          hr2_boot.2.2.2.2.2.2.trans hl3_s6,
          { posLe := hr2_bs.posLe, bsEq := hr2_bs.bsEq, bufLt := hr2_bs.bufLt, remLe := hr2_bs.remLe,
            s2 := hr2_bs.s2, s3 := hr2_bs.s3, s4 := hr2_bs.s4 }, fun a => ?_⟩
        simp only [hl5, Result.toState_getMem, b_lit_rs2_st.res, memEval, Addr.eval, E.eval,
          BinOp.eval, StoreKind.merge, hr2_boot.2.1.trans hl3_s0, hr2_a0_t8, BitVec.add_zero]
        by_cases he : a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length)
        · subst he; simp only [↓reduceIte, hr2_mem, show hr1.getMem _ = hl4.getMem _ from rfl, show hl4.getMem _ = hl3.getMem _ from rfl, hl3_mem]
        · rw [if_neg he, if_neg he, hr2_mem, show hr1.getMem a = hl4.getMem a from rfl, show hl4.getMem a = hl3.getMem a from rfl, hl3_mem, if_neg he]
    · have hf8b : (flB.toNat &&& 64 != 0) = false := by rw [show (flB.toNat &&& 64) = 0 by omega]; rfl
      simp only [hf8b, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrs2_call
      obtain ⟨rfl, rfl⟩ := hrs2_call
      have hl4_pc : hl4.pc = PC_L_IMM := by
        simp only [hl4, Result.toState_pc, b_lit_rs2_chk.res, E.eval, BinOp.eval, CmpOp.eval]
        have hf8_0 : (flB.toNat &&& 64) = 0 := by omega
        simp only [hl3_s8, byte_flag_eq0 flB.toNat flB.isLt 64 (by decide), decide_eq_true hf8_0]; decide
      exact ⟨hl4, 0, by decide, Steps.refl hl4, hl4_pc,
        hl3_s8, hl3_sp, hl3_s0, hl3_s1, hl3_s6,
        { posLe := hl3_bs.posLe, bsEq := hl3_bs.bsEq, bufLt := hl3_bs.bufLt, remLe := hl3_bs.remLe,
          s2 := hl3_bs.s2, s3 := hl3_bs.s3, s4 := hl3_bs.s4 },
        fun a => by rw [show hl4.getMem a = hl3.getMem a from rfl, hl3_mem]⟩
  obtain ⟨hl5, k3, hk3, st_l3, hl5_pc, hl5_s8, hl5_sp, hl5_s0, hl5_s1, hl5_s6, hl5_bs, hl5_mem⟩ := hreach_imm_entry
  -- Stage 4: immediate → `PC_L_NEXT` (`PV 35`)
  have st_immchk0 := vmBlk b_lit_imm_chk0 (by decide) hl5 hl5_pc trivial
  set hl6 := b_lit_imm_chk0.res.toState hl5
  have hl6_blob : BlobAt hl6 := hBase_inv.blob.of_set_uop hacc_lt (fun a hne => by rw [show hl6.getMem a = hl5.getMem a from rfl, hl5_mem, if_neg hne])
  have hreach_next :
      ∃ hl7 k4, k4 ≤ 495 ∧ Steps emuKeygenImage hl6 k4 k4 hl7 ∧
      hl7.pc = PC_L_NEXT ∧
      hl7.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE ∧
      hl7.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) ∧
      hl7.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS) ∧
      hl7.getReg .x22 = BitVec.ofNat 64 (8 * (lastD - 1)) ∧
      BitStAt hl7 st5 ∧
      (∀ a, hl7.getMem a = if a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then uop else hBase.getMem a) := by
    by_cases hf16 : (flB.toNat &&& 28) = 0
    · have hf16b : (flB.toNat &&& 28 == 0) = true := beq_iff_eq.mpr hf16
      simp only [hf16b, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at himm_call
      obtain ⟨rfl, rfl⟩ := himm_call
      have hl6_pc : hl6.pc = PC_L_NEXT := by
        simp only [hl6, Result.toState_pc, b_lit_imm_chk0.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [hl5_s8, byte_flag_14_eq0 flB, decide_eq_true hf16]; decide
      exact ⟨hl6, 0, by decide, Steps.refl hl6, hl6_pc, hl5_sp, hl5_s0, hl5_s1, hl5_s6,
        { posLe := hl5_bs.posLe, bsEq := hl5_bs.bsEq, bufLt := hl5_bs.bufLt, remLe := hl5_bs.remLe,
          s2 := hl5_bs.s2, s3 := hl5_bs.s3, s4 := hl5_bs.s4 },
        fun a => by rw [show hl6.getMem a = hl5.getMem a from rfl, hl5_mem]⟩
    · have hf16b : (flB.toNat &&& 28 == 0) = false := beq_false_of_ne hf16
      simp only [hf16b, Bool.false_eq_true, ↓reduceIte] at himm_call
      cases himv : vmImmediate vmTImm st4 with
      | none => rw [himv] at himm_call; cases himm_call
      | some pimv =>
        rcases pimv with ⟨imm0, st7⟩
        rw [himv] at himm_call
        simp only [Bind.bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at himm_call
        obtain ⟨rfl, rfl⟩ := himm_call
        have hl6_pc : hl6.pc = PV 24 := by
          simp only [hl6, Result.toState_pc, b_lit_imm_chk0.res, E.eval, BinOp.eval, CmpOp.eval]
          simp only [hl5_s8, byte_flag_14_eq0 flB, decide_eq_false hf16]; decide
        have hl6_bs : BitStAt hl6 st4 :=
          { posLe := hl5_bs.posLe, bsEq := hl5_bs.bsEq, bufLt := hl5_bs.bufLt, remLe := hl5_bs.remLe,
            s2 := hl5_bs.s2, s3 := hl5_bs.s3, s4 := hl5_bs.s4 }
        have hl6_s8 : hl6.getReg .x24 = BitVec.ofNat 64 (flB.toNat &&& 28) := by
          change (hl5.getReg .x24 &&& 28#64) = _
          rw [hl5_s8]; exact byte_and_14 flB
        obtain ⟨hi1, ki1, hki1, st_i1, hi1_pc, hi1_a0, hi1_sp, hi1_s0, hi1_s1, hi1_s6, hi1_bs, hi1_mem⟩ :=
          step_boot_imm hl6_pc hl6_blob hl6_bs hl6_s8 hl5_sp hl5_s0 hl5_s1 himv
        have hobl_st : b_lit_imm_st.res.obligs hi1 := by
          simp only [Result.obligs, b_lit_imm_st.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
            hi1_s0, BitVec.add_zero]
          exact ⟨hslot.2.2.2.2.2, hslot.2.2.2.2.1⟩
        have st_ist := vmBlk b_lit_imm_st (by decide) hi1 hi1_pc hobl_st
        set hi2 := b_lit_imm_st.res.toState hi1
        refine ⟨hi2, ki1 + 1, by omega,
          Steps.of_eq (st_i1.trans st_ist)
            (by dsimp only [b_lit_imm_st.res]) (by dsimp only [b_lit_imm_st.res]),
          rfl, hi1_sp, hi1_s0, hi1_s1, hi1_s6.trans hl5_s6,
          { posLe := hi1_bs.posLe, bsEq := hi1_bs.bsEq, bufLt := hi1_bs.bufLt, remLe := hi1_bs.remLe,
            s2 := hi1_bs.s2, s3 := hi1_bs.s3, s4 := hi1_bs.s4 }, fun a => ?_⟩
        simp only [hi2, Result.toState_getMem, b_lit_imm_st.res, memEval, Addr.eval, E.eval,
          BinOp.eval, StoreKind.merge, hi1_s0, hi1_a0, BitVec.add_zero]
        by_cases he : a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length)
        · subst he; simp only [↓reduceIte, hi1_mem, show hl6.getMem _ = hl5.getMem _ from rfl, hl5_mem]
        · rw [if_neg he, if_neg he, hi1_mem, show hl6.getMem a = hl5.getMem a from rfl, hl5_mem, if_neg he]
  obtain ⟨hl7, k4, hk4, st_l4, hl7_pc, hl7_sp, hl7_s0, hl7_s1, hl7_s6, hl7_bs, hl7_mem⟩ := hreach_next
  -- Stage 5: `addi s0, s0, 8; jal s5, loop_chk`
  have st_end := vmBlk b_lit_next (by decide) hl7 hl7_pc trivial
  set hl8 := b_lit_next.res.toState hl7
  have hl8_mem : ∀ a, hl8.getMem a = hl7.getMem a := fun _ => rfl
  have hl8_s0 : hl8.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * (uop :: acc).length) := by
    change hl7.getReg .x8 + 8#64 = _
    rw [hl7_s0]; simp only [List.length_cons]
    apply BitVec.eq_of_toNat_eq
    simp only [VM_UOPS, N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hacc_lt ⊢; omega
  have st_all := (((((st_rdchk.trans st_l12).trans st_rs2chk).trans st_l3).trans st_immchk0).trans st_l4).trans st_end
  refine ⟨hl8, 2 + k12 + 2 + k3 + 2 + k4 + 2, by omega,
    Steps.of_eq st_all
      (by dsimp only [b_lit_rd_chk.res, b_lit_rs2_chk.res, b_lit_imm_chk0.res, b_lit_next.res])
      (by dsimp only [b_lit_rd_chk.res, b_lit_rs2_chk.res, b_lit_imm_chk0.res, b_lit_next.res]),
    rfl, rfl, ?_⟩
  exact {
    lenLe := by simp; omega
    sp := hl7_sp, s0 := hl8_s0, s1 := hl7_s1, s6 := hl7_s6,
    lastDPos := hBase_inv.lastDPos, lastDLt := hBase_inv.lastDLt
    bs := { posLe := hl7_bs.posLe, bsEq := hl7_bs.bsEq, bufLt := hl7_bs.bufLt, remLe := hl7_bs.remLe,
            s2 := hl7_bs.s2, s3 := hl7_bs.s3, s4 := hl7_bs.s4 }
    blob := hBase_inv.blob.of_set_uop hacc_lt (fun a hne => by rw [hl8_mem, hl7_mem, if_neg hne])
    uops := fun i hi => by
      simp only [List.length_cons] at hi
      simp only [List.reverse_cons]
      by_cases hilt : i < acc.length
      · rw [List.getElem_append_left (by rw [List.length_reverse]; exact hilt),
            hl8_mem, hl7_mem, if_neg (uops_slot_ne_earlier acc.length i hilt hacc_lt)]
        exact hBase_inv.uops i hilt
      · have hieq : i = acc.length := by omega
        subst hieq
        rw [List.getElem_append_right (by rw [List.length_reverse])]; simp [hl8_mem, hl7_mem]
    zeroTail := fun i hge hilt => by
      simp only [List.length_cons] at hge
      rw [hl8_mem, hl7_mem, if_neg (uops_slot_ne_later acc.length i (by omega) hilt)]
      exact hBase_inv.zeroTail i (by omega) hilt
    outM := fun a ha => by
      rw [hl8_mem, hl7_mem, if_neg (uops_slot_ne_outside acc.length hacc_lt ha)]
      exact hBase_inv.outM a ha }

/-! ### 6. Main boot loop (`PV 3 .. PV 57`) & `zero_blob` (`PV 60 .. PV 62`) -/

private theorem lzCopyAux_dist_le : ∀ bias dist len acc acc',
    0 < len → lzCopyAux bias dist len acc = some acc' → dist ≤ acc.length ∧ acc'.length = acc.length + len
  | _, _, 0, _, _, hlen, _ => by omega
  | bias, dist, len + 1, acc, acc', _, h => by
    unfold lzCopyAux at h
    cases hg : acc[dist - 1]? with
    | none => rw [hg] at h; cases h
    | some w =>
      rw [hg] at h; simp only [Bind.bind, Option.bind_some] at h
      have hlt : dist - 1 < acc.length := (List.getElem?_eq_some_iff.mp hg).1
      cases len with
      | zero =>
        simp only [lzCopyAux, Option.some.injEq] at h; subst h; simp; omega
      | succ k =>
        have ih := lzCopyAux_dist_le bias dist (k + 1) ((w + bias) :: acc) acc' (by omega) h
        simp only [List.length_cons] at ih; omega

private theorem ptr_sub_of_s6 {acc : List Word} {dist : Nat}
    (hacc_lt : acc.length < N_UOPS) (hd_pos : 1 ≤ dist) (hd_le : dist ≤ acc.length) :
    ((VM_UOPS + BitVec.ofNat 64 (8 * acc.length)) - BitVec.ofNat 64 (8 * (dist - 1))) + 0xfffffffffffffff8#64 =
      VM_UOPS + BitVec.ofNat 64 (8 * (acc.length - dist)) := by
  have h8 : BitVec.ofNat 64 (8 * (dist - 1)) + 8#64 = BitVec.ofNat 64 (8 * dist) := by
    apply BitVec.eq_of_toNat_eq
    unfold N_UOPS at hacc_lt
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [show ∀ a b : Word, a - b + 0xfffffffffffffff8#64 = a - (b + 8#64) by
        intro a b; rw [show (0xfffffffffffffff8#64 : Word) = -8#64 from by decide,
          ← BitVec.sub_eq_add_neg, BitVec.sub_sub], h8]
  apply BitVec.eq_of_toNat_eq
  unfold N_UOPS at hacc_lt
  unfold VM_UOPS
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : 8 * acc.length < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 8 * dist < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 8 * (acc.length - dist) < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 0xfd0000 + 8 * acc.length < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 0xfd0000 + 8 * (acc.length - dist) < 2 ^ 64)]
  omega

set_option maxRecDepth 24000 in
private theorem step_boot_loop {h0 : MachineState} :
    ∀ (rem fuel : Nat) {st : BitSt} {lastD : Nat} {acc out : List Word} {h : MachineState},
      0 < rem →
      acc.length + rem = N_UOPS →
      vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo fuel rem st lastD acc = some out →
      BootInv h h0 acc st lastD →
      h.pc = PC_BOOT_LOOP →
      (acc ≠ [] → h.getReg .x21 = PC_DECODE_LINK) →
      ∃ h' k stf lastDf, k ≤ 1600 * rem + 1 ∧ Steps emuKeygenImage h k k h' ∧
        h'.pc = PC_BOOT_DONE ∧ h'.getReg .x21 = PC_DECODE_LINK ∧ BootInv h' h0 out.reverse stf lastDf ∧ out.length = N_UOPS ∧ stf.pos = KG_BLOB_PAD := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro fuel st lastD acc out h hrem_pos hsum hdec hinv hpc hlink
    cases rem with
    | zero => omega
    | succ rem =>
      cases fuel with
      | zero => simp [vmDecodeAux] at hdec
      | succ fuel =>
        unfold vmDecodeAux at hdec
        have hacc_lt : acc.length < N_UOPS := by omega
        -- Helper: after landing at `PC_LOOP_CHK` (`PV 57`), either exit to `PC_BOOT_DONE` or loop back to `PC_BOOT_LOOP`!
        have finish_at_chk : ∀ (rem' : Nat) (st' : BitSt) (lastD' : Nat) (acc' : List Word) (hchk : MachineState),
            rem' < rem + 1 →
            acc'.length + rem' = N_UOPS →
            vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo fuel rem' st' lastD' acc' = some out →
            BootInv hchk h0 acc' st' lastD' →
            hchk.pc = PC_LOOP_CHK →
            hchk.getReg .x21 = PC_DECODE_LINK →
            ∃ h' k stf lastDf, k ≤ 1600 * rem' + 2 ∧ Steps emuKeygenImage hchk k k h' ∧
              h'.pc = PC_BOOT_DONE ∧ h'.getReg .x21 = PC_DECODE_LINK ∧ BootInv h' h0 out.reverse stf lastDf ∧ out.length = N_UOPS ∧ stf.pos = KG_BLOB_PAD := by
          intro rem' st' lastD' acc' hchk hrem'_lt hsum' hdec' hinv' hchk_pc hchk_s5
          have st_chk := vmBlk b_loop_chk (by decide) hchk hchk_pc trivial
          set hc1 := b_loop_chk.res.toState hchk
          cases rem' with
          | zero =>
            simp only [vmDecodeAux] at hdec'
            split at hdec'
            case isFalse => contradiction
            rename_i hcheck
            injection hdec' with hout
            subst out
            have hlen : acc'.length = N_UOPS := by omega
            have hc1_pc : hc1.pc = PC_BOOT_DONE := by
              simp only [hc1, Result.toState_pc, b_loop_chk.res, E.eval, BinOp.eval, CmpOp.eval]
              simp only [hinv'.s0, hinv'.s1, hlen]; decide
            exact ⟨hc1, 1, st', lastD', by decide,
              Steps.of_eq st_chk (by dsimp only [b_loop_chk.res]) (by dsimp only [b_loop_chk.res]),
              hc1_pc, hchk_s5,
              { lenLe := by simpa using hinv'.lenLe, sp := hinv'.sp,
                s0 := by change hchk.getReg .x8 = _; simpa using hinv'.s0, s1 := hinv'.s1,
                s6 := hinv'.s6, lastDPos := hinv'.lastDPos, lastDLt := hinv'.lastDLt,
                bs := { posLe := hinv'.bs.posLe, bsEq := hinv'.bs.bsEq, bufLt := hinv'.bs.bufLt, remLe := hinv'.bs.remLe,
                        s2 := hinv'.bs.s2, s3 := hinv'.bs.s3, s4 := hinv'.bs.s4 },
                blob := hinv'.blob.of_mem_eq (h' := hc1) (fun _ => rfl),
                uops := fun i hi => by
                  have hi' : i < acc'.length := by simpa using hi
                  change hchk.getMem _ = _; simpa [List.reverse_reverse] using hinv'.uops i hi',
                zeroTail := fun i hge hilt => by
                  change hchk.getMem _ = _; exact hinv'.zeroTail i (by simpa using hge) hilt,
                outM := fun a ha => hinv'.outM a ha },
              by simp [hlen, hcheck]⟩
          | succ rem'' =>
            have hult : BitVec.ult (VM_UOPS + BitVec.ofNat 64 (8 * acc'.length))
                (VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS)) = true := by
              simp only [BitVec.ult, VM_UOPS, N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_true_eq] at hsum' ⊢
              omega
            have hc1_pc : hc1.pc = PC_BOOT_LOOP := by
              simp only [hc1, Result.toState_pc, b_loop_chk.res, E.eval, BinOp.eval, CmpOp.eval]
              simp only [hinv'.s0, hinv'.s1, hult]; decide
            have hc1_inv : BootInv hc1 h0 acc' st' lastD' :=
              { lenLe := hinv'.lenLe, sp := hinv'.sp, s0 := hinv'.s0, s1 := hinv'.s1,
                s6 := hinv'.s6, lastDPos := hinv'.lastDPos, lastDLt := hinv'.lastDLt,
                bs := { posLe := hinv'.bs.posLe, bsEq := hinv'.bs.bsEq, bufLt := hinv'.bs.bufLt, remLe := hinv'.bs.remLe,
                        s2 := hinv'.bs.s2, s3 := hinv'.bs.s3, s4 := hinv'.bs.s4 },
                blob := hinv'.blob.of_mem_eq (h' := hc1) (fun _ => rfl),
                uops := hinv'.uops, zeroTail := hinv'.zeroTail, outM := hinv'.outM }
            obtain ⟨hf', ktail, stf, lastDf, hktail, st_tail, hf'_pc, hf'_link, hf'_inv, hout_len⟩ :=
              ih (rem'' + 1) hrem'_lt fuel (by omega) hsum' hdec' hc1_inv hc1_pc (fun _ => hchk_s5)
            exact ⟨hf', 1 + ktail, stf, lastDf, by omega,
              (Steps.of_eq st_chk (by dsimp only [b_loop_chk.res]) (by dsimp only [b_loop_chk.res])).trans st_tail,
              hf'_pc, hf'_link, hf'_inv, hout_len⟩
        cases htag : huffDecMode true MAX_HLEN vmTTag st with
        | none => rw [htag] at hdec; cases hdec
        | some pt =>
          rcases pt with ⟨tid, st1⟩
          rw [htag] at hdec; simp only [Bind.bind, Option.bind_some] at hdec
          cases hopB : vmTagInfo[2 * tid]? with
          | none => rw [hopB] at hdec; cases hdec
          | some opB =>
            rw [hopB] at hdec; simp only [Bind.bind, Option.bind_some] at hdec
            cases hflB : vmTagInfo[2 * tid + 1]? with
            | none => rw [hflB] at hdec; cases hdec
            | some flB =>
              rw [hflB] at hdec; simp only [Bind.bind, Option.bind_some] at hdec
              have st_tag1 := vmBlk b_bl_tag (by decide) h hpc trivial
              set h2 := b_bl_tag.res.toState h
              have h2_a0 : h2.getReg .x10 = BitVec.ofNat 64 (VM_DATA_BASE + OFF_T_TAG) := by
                change h.getReg .x2 + 7#64 = _
                rw [hinv.sp]; decide
              have h2_bs : BitStAt h2 st :=
                { posLe := hinv.bs.posLe, bsEq := hinv.bs.bsEq, bufLt := hinv.bs.bufLt, remLe := hinv.bs.remLe,
                  s2 := hinv.bs.s2, s3 := hinv.bs.s3, s4 := hinv.bs.s4 }
              obtain ⟨h3, ktag, hktag, st_tag2, h3_pc, h3_tid, htid_lt, h3_bs, h3_boot, h3_mem⟩ :=
                step_huff_dec true MAX_HLEN OFF_T_TAG MAX_HLEN (by rw [vmKgData_len]; decide) (by decide) (by decide)
                  sumBytes_tTag (by intro _; rw [vmKgData_len]; decide) (by intro h; cases h)
                  (retpc := PV 5) (acc := []) (hinv.blob.of_mem_eq (h' := h2) (fun _ => rfl)) h2_bs htag rfl hinv.sp h2_a0 rfl (by decide) (by intro h; simp [OFF_T_TAG] at h)
              let h4 := h3
              have tidlt : tid < N_TAGS := by
                have := (List.getElem?_eq_some_iff.mp hflB).1
                rw [tagColumnLength] at this
                unfold N_TAGS; omega
              have hti_len : 2 * tid + 1 < OFF_BS + 1 - OFF_TAG_INFO := by
                unfold OFF_TAG_INFO OFF_BS N_TAGS at *; omega
              obtain ⟨colOp, colFl⟩ := tagColumns ⟨tid, tidlt⟩
              change vmTagInfo[2 * tid]? = vmKgData[OFF_TAG_INFO + tid]? at colOp
              change vmTagInfo[2 * tid + 1]? = vmKgData[OFF_TAG_INFO + N_TAGS + tid]? at colFl
              have hop_pos : OFF_TAG_INFO + tid < vmKgData.length := by
                rw [vmKgData_len]; unfold OFF_TAG_INFO N_TAGS at *; omega
              have hfl_pos : OFF_TAG_INFO + N_TAGS + tid < vmKgData.length := by
                rw [vmKgData_len]; unfold OFF_TAG_INFO N_TAGS at *; omega
              have hopB_eq : opB = vmKgData[OFF_TAG_INFO + tid]'hop_pos :=
                ((List.getElem?_eq_some_iff.mp (colOp.symm.trans hopB)).2).symm
              have hflB_eq : flB = vmKgData[OFF_TAG_INFO + N_TAGS + tid]'hfl_pos :=
                ((List.getElem?_eq_some_iff.mp (colFl.symm.trans hflB)).2).symm
              have h4_t0 : h4.getReg .x13 = BitVec.ofNat 64 (VM_DATA_BASE + OFF_T_TAG + tid) := h3_tid.1
              have hf_lbu_op : fetch emuKeygenImage h4 = some (.base (.LBU .x25 .x13 30#12)) := by
                rw [vm_fetch_word 5 0x01e6cc83#32 (by decide) h4 h3_pc]; rfl
              have h4_op_addr : h4.getReg .x13 + signExtend12 30#12 = BitVec.ofNat 64 (VM_DATA_BASE + (OFF_TAG_INFO + tid)) := by
                rw [h4_t0, show signExtend12 30#12 = 30#64 from by decide]
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE, OFF_T_TAG, OFF_TAG_INFO]
                unfold OFF_TAG_INFO OFF_BS at hti_len; omega
              have hv_lbu_op : accessValid (h4.getReg .x13 + signExtend12 30#12) 1 = true := by
                rw [h4_op_addr]; exact blob_addr_valid _ hop_pos
              have st_op := Steps_of_lbu hf_lbu_op hv_lbu_op
              set h5 := (h4.setReg .x25 ((h4.getByte (h4.getReg .x13 + signExtend12 30#12)).zeroExtend 64)).setPC (h4.pc + 4#64)
              have h5_pc : h5.pc = PV 6 := by change h4.pc + 4#64 = PV 6; rw [show h4.pc = PV 5 from h3_pc]; decide
              have h5_t0 : h5.getReg .x13 = BitVec.ofNat 64 (VM_DATA_BASE + OFF_T_TAG + tid) := by
                simpa [h5, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h4_t0
              have h5_s9 : h5.getReg .x25 = BitVec.ofNat 64 opB.toNat := by
                have hg : h5.getReg .x25 = (h4.getByte (h4.getReg .x13 + signExtend12 30#12)).zeroExtend 64 := by
                  simp [h5, MachineState.getReg_setPC, MachineState.getReg_setReg_eq]
                rw [hg, h4_op_addr]
                have hgetb : h4.getByte (BitVec.ofNat 64 (VM_DATA_BASE + (OFF_TAG_INFO + tid))) = opB := by
                  rw [hopB_eq]; exact (hinv.blob.of_mem_eq (h' := h4) h3_mem) _ hop_pos
                rw [hgetb]; apply BitVec.eq_of_toNat_eq
                simp [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
              have hf_lb_fl : fetch emuKeygenImage h5 = some (.base (.LB .x24 .x13 107#12)) := by
                rw [vm_fetch_word 6 0x06b68c03#32 (by decide) h5 h5_pc]; rfl
              have h5_fl_addr : h5.getReg .x13 + signExtend12 107#12 = BitVec.ofNat 64 (VM_DATA_BASE + (OFF_TAG_INFO + N_TAGS + tid)) := by
                rw [h5_t0, show signExtend12 107#12 = 107#64 from by decide]
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE, OFF_T_TAG, OFF_TAG_INFO, N_TAGS]
                unfold OFF_TAG_INFO OFF_BS at hti_len; omega
              have hv_lb_fl : accessValid (h5.getReg .x13 + signExtend12 107#12) 1 = true := by
                rw [h5_fl_addr]; exact blob_addr_valid _ hfl_pos
              have st_fl := Steps.of_lb hf_lb_fl hv_lb_fl
              set h6 := (h5.setReg .x24 ((h5.getByte (h5.getReg .x13 + signExtend12 107#12)).signExtend 64)).setPC (h5.pc + 4#64)
              have h6_pc : h6.pc = PV 7 := by change h5.pc + 4#64 = PV 7; rw [h5_pc]; decide
              have h6_s8 : h6.getReg .x24 = flB.signExtend 64 := by
                have hg : h6.getReg .x24 = (h5.getByte (h5.getReg .x13 + signExtend12 107#12)).signExtend 64 := by
                  simp [h6, MachineState.getReg_setPC, MachineState.getReg_setReg_eq]
                rw [hg, h5_fl_addr]
                have hgetb : h5.getByte (BitVec.ofNat 64 (VM_DATA_BASE + (OFF_TAG_INFO + N_TAGS + tid))) = flB := by
                  rw [hflB_eq]; exact (hinv.blob.of_mem_eq (h' := h5) h3_mem) _ hfl_pos
                rw [hgetb]
              have h6_s9 : h6.getReg .x25 = BitVec.ofNat 64 opB.toNat := by
                simpa [h6, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h5_s9
              have h6_s5 : h6.getReg .x21 = h.getReg .x21 := by
                have h5_s5 : h5.getReg .x21 = h3.getReg .x21 := by
                  simp [h5, h4, MachineState.setPC, MachineState.setReg, MachineState.getReg]
                have h6_5 : h6.getReg .x21 = h5.getReg .x21 := by
                  simp [h6, MachineState.setPC, MachineState.setReg, MachineState.getReg]
                exact h6_5.trans (h5_s5.trans h3_boot.2.2.2.1)
              have st_lzc := vmBlk b_bl_lz_chk (by decide) h6 h6_pc trivial
              set h7 := b_bl_lz_chk.res.toState h6
              have h7_s5 : h7.getReg .x21 = h.getReg .x21 := h6_s5
              have h7_inv : BootInv h7 h0 acc st1 lastD :=
                { lenLe := hinv.lenLe,
                  sp := h3_boot.1.trans hinv.sp,
                  s0 := h3_boot.2.1.trans hinv.s0, s1 := h3_boot.2.2.1.trans hinv.s1,
                  s6 := h3_boot.2.2.2.2.2.2.trans hinv.s6,
                  lastDPos := hinv.lastDPos, lastDLt := hinv.lastDLt,
                  bs := { posLe := h3_bs.posLe, bsEq := h3_bs.bsEq, bufLt := h3_bs.bufLt, remLe := h3_bs.remLe,
                          s2 := h3_bs.s2, s3 := h3_bs.s3, s4 := h3_bs.s4 },
                  blob := hinv.blob.of_mem_eq (h' := h7) h3_mem,
                  uops := fun i hi => (h3_mem _).trans (hinv.uops i hi),
                  zeroTail := fun i hge hilt => (h3_mem _).trans (hinv.zeroTail i hge hilt),
                  outM := fun a ha => (h3_mem a).trans (hinv.outM a ha) }
              have st_pre : Steps emuKeygenImage h (2 + ktag + 1 + 1 + 1) (2 + ktag + 1 + 1 + 1) h7 :=
                Steps.of_eq ((((st_tag1.trans st_tag2).trans st_op).trans st_fl).trans st_lzc)
                  (by dsimp only [b_bl_tag.res, b_bl_lz_chk.res])
                  (by dsimp only [b_bl_tag.res, b_bl_lz_chk.res])
              by_cases hlz : (flB.toNat &&& 128) ≠ 0
              · have hlzb : ((flB.toNat &&& 128) != 0) = true := bne_iff_ne.mpr hlz
                simp only [hlzb, ↓reduceIte] at hdec
                have h7_pc : h7.pc = PC_BOOT_LZ := by
                  simp only [h7, Result.toState_pc, b_bl_lz_chk.res, E.eval, BinOp.eval, CmpOp.eval]
                  simp only [h6_s8, signExtend_byte_lt_zero flB, decide_eq_true hlz]; decide
                -- Step LZ1: decode distance (`db == 0` -> MRU[0] `s6`, else `readBits db` -> `s6`) → reach `PC_LZ_HAVE_D` (`PV 41`)
                have hdec' : ((if (flB.toNat &&& 15 == 0) = true then some (lastD, st1)
                    else (readBits (flB.toNat &&& 15) st1).bind fun (d0, st') => some (d0 + 1, st')).bind
                    fun (dist, st2) =>
                    if (flB.toNat &&& 64 == 0 && decide (128 ≤ opB.toNat)) = true then
                      (acc[dist - 1]?).bind fun w =>
                        (vmPatchFields vmTReg vmTImm (opB.toNat - 128) acc (w + lzBias opB.toNat flB.toNat) st2).bind
                          fun (u, st3) => vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo fuel rem st3 dist (u :: acc)
                    else
                      if (lzLen opB.toNat flB.toNat == 0) = true ∨ lzLen opB.toNat flB.toNat > rem + 1 then none
                      else
                        (lzCopyAux (lzBias opB.toNat flB.toNat) dist (lzLen opB.toNat flB.toNat) acc).bind fun acc' =>
                          vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo fuel (rem + 1 - lzLen opB.toNat flB.toNat) st2 dist acc') =
                    some out := by
                  simpa only [Bind.bind, option_ite_bind, Option.bind_assoc, Option.bind_some] using hdec
                obtain ⟨⟨dist, st2⟩, hdist_eq, hdec⟩ := Option.bind_eq_some_iff.mp hdec'
                have hreach_have_d : ∃ hd kd, kd ≤ 210 ∧
                    Steps emuKeygenImage h7 kd kd hd ∧
                    hd.pc = PC_LZ_HAVE_D ∧
                    hd.getReg .x21 = h.getReg .x21 ∧
                    hd.getReg .x24 = flB.signExtend 64 ∧
                    hd.getReg .x25 = BitVec.ofNat 64 opB.toNat ∧
                    BootInv hd h0 acc st2 dist := by
                  have st_db := vmBlk b_lz_db_chk (by decide) h7 h7_pc trivial
                  set hdb := b_lz_db_chk.res.toState h7
                  have hdb_a7 : hdb.getReg .x17 = BitVec.ofNat 64 (flB.toNat &&& 15) := by
                    change h7.getReg .x24 &&& 15#64 = _
                    rw [show h7.getReg .x24 = flB.signExtend 64 from h6_s8, signExtend_byte_and_15]
                  by_cases hdb0 : (flB.toNat &&& 15) = 0
                  · have hdb0b : ((flB.toNat &&& 15) == 0) = true := beq_iff_eq.mpr hdb0
                    simp only [hdb0b, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hdist_eq
                    obtain ⟨rfl, rfl⟩ := hdist_eq
                    have h7_and0 : h7.getReg .x24 &&& 15#64 = 0#64 := by
                      rw [show h7.getReg .x24 = flB.signExtend 64 from h6_s8, signExtend_byte_and_15, hdb0]
                    have hdb_pc : hdb.pc = PC_LZ_HAVE_D := by
                      simp only [hdb, Result.toState_pc, b_lz_db_chk.res, E.eval, BinOp.eval, CmpOp.eval, h7_and0]
                      decide
                    have hdb_inv : BootInv hdb h0 acc st1 lastD :=
                      { lenLe := h7_inv.lenLe, sp := h7_inv.sp, s0 := h7_inv.s0, s1 := h7_inv.s1,
                        s6 := h7_inv.s6, lastDPos := h7_inv.lastDPos, lastDLt := h7_inv.lastDLt,
                        bs := { posLe := h7_inv.bs.posLe, bsEq := h7_inv.bs.bsEq, bufLt := h7_inv.bs.bufLt, remLe := h7_inv.bs.remLe,
                                s2 := h7_inv.bs.s2, s3 := h7_inv.bs.s3, s4 := h7_inv.bs.s4 },
                        blob := h7_inv.blob.of_mem_eq (h' := hdb) (fun _ => rfl),
                        uops := h7_inv.uops, zeroTail := h7_inv.zeroTail, outM := h7_inv.outM }
                    exact ⟨hdb, 2, by decide,
                      Steps.of_eq st_db (by dsimp only [b_lz_db_chk.res]) (by dsimp only [b_lz_db_chk.res]),
                      hdb_pc, h7_s5, h6_s8, h6_s9, hdb_inv⟩
                  · have hdb0b : ((flB.toNat &&& 15) == 0) = false := beq_false_of_ne hdb0
                    have hdb_pos : 0 < (flB.toNat &&& 15) := by omega
                    have hdb_lt : (flB.toNat &&& 15) < 16 := by have := Nat.and_le_right (n := flB.toNat) (m := 15); omega
                    simp only [hdb0b, Bool.false_eq_true, ↓reduceIte] at hdist_eq
                    cases hrb : readBits (flB.toNat &&& 15) st1 with
                    | none => rw [hrb] at hdist_eq; cases hdist_eq
                    | some prb =>
                      rcases prb with ⟨d0, st2'⟩
                      rw [hrb] at hdist_eq
                      simp only [Bind.bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hdist_eq
                      obtain ⟨rfl, rfl⟩ := hdist_eq
                      have h7_and : h7.getReg .x24 &&& 15#64 = BitVec.ofNat 64 (flB.toNat &&& 15) := by
                        rw [show h7.getReg .x24 = flB.signExtend 64 from h6_s8, signExtend_byte_and_15]
                      have hdb_nz : (BitVec.ofNat 64 (flB.toNat &&& 15) == 0#64) = false := by
                        rw [beq_eq_false_iff_ne]; intro heq
                        have hto := congrArg BitVec.toNat heq
                        simp only [BitVec.toNat_ofNat] at hto; omega
                      have hdb_pc : hdb.pc = PV 39 := by
                        simp only [hdb, Result.toState_pc, b_lz_db_chk.res, E.eval, BinOp.eval, CmpOp.eval, h7_and, hdb_nz]
                        decide
                      have st_dc := vmBlk b_lz_dist_call (by decide) hdb hdb_pc trivial
                      set hdc := b_lz_dist_call.res.toState hdb
                      have hdc_bs : BitStAt hdc st1 :=
                        { posLe := h7_inv.bs.posLe, bsEq := h7_inv.bs.bsEq, bufLt := h7_inv.bs.bufLt, remLe := h7_inv.bs.remLe,
                          s2 := h7_inv.bs.s2, s3 := h7_inv.bs.s3, s4 := h7_inv.bs.s4 }
                      obtain ⟨hrbS, krb, hkrb, st_rb, hrb_pc, hrb_a1, hd0_lt, hrb_bs, hrb_boot, _, _, hrb_mem⟩ :=
                        step_read_bits (retpc := PV 40) hdb_pos (by omega) (h7_inv.blob.of_mem_eq (h' := hdc) (fun _ => rfl)) hdc_bs hrb rfl hdb_a7 rfl (by decide)
                      have st_s6 := vmBlk b_lz_s6 (by decide) hrbS hrb_pc trivial
                      set hs6 := b_lz_s6.res.toState hrbS
                      have hd0_15 : d0 < 2 ^ 15 := lt_of_lt_of_le hd0_lt (Nat.pow_le_pow_right (by decide) (by omega))
                      have hs6_val : hs6.getReg .x22 = BitVec.ofNat 64 (8 * ((d0 + 1) - 1)) := by
                        change (hrbS.getReg .x11 <<< ((3#64 : Word).toNat % 64)) = _
                        rw [hrb_a1]; apply BitVec.eq_of_toNat_eq
                        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
                        rw [Nat.mod_eq_of_lt (by omega : d0 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : d0 * 2 ^ 3 < 2 ^ 64),
                            Nat.mod_eq_of_lt (by omega : 8 * (d0 + 1 - 1) < 2 ^ 64)]
                        omega
                      have hs6_inv : BootInv hs6 h0 acc st2' (d0 + 1) :=
                        { lenLe := h7_inv.lenLe, sp := hrb_boot.1.trans h7_inv.sp,
                          s0 := hrb_boot.2.1.trans h7_inv.s0, s1 := hrb_boot.2.2.1.trans h7_inv.s1,
                          s6 := hs6_val, lastDPos := by omega, lastDLt := by omega,
                          bs := { posLe := hrb_bs.posLe, bsEq := hrb_bs.bsEq, bufLt := hrb_bs.bufLt, remLe := hrb_bs.remLe,
                                  s2 := hrb_bs.s2, s3 := hrb_bs.s3, s4 := hrb_bs.s4 },
                          blob := h7_inv.blob.of_mem_eq (h' := hs6) hrb_mem,
                          uops := fun i hi => (hrb_mem _).trans (h7_inv.uops i hi),
                          zeroTail := fun i hge hilt => (hrb_mem _).trans (h7_inv.zeroTail i hge hilt),
                          outM := fun a ha => (hrb_mem a).trans (h7_inv.outM a ha) }
                      exact ⟨hs6, 2 + 1 + krb + 1, by omega,
                        Steps.of_eq (((st_db.trans st_dc).trans st_rb).trans st_s6)
                          (by dsimp only [b_lz_db_chk.res, b_lz_dist_call.res, b_lz_s6.res])
                          (by dsimp only [b_lz_db_chk.res, b_lz_dist_call.res, b_lz_s6.res]),
                        rfl, hrb_boot.2.2.2.1.trans h7_s5, hrb_boot.2.2.2.2.1.trans h6_s8, hrb_boot.2.2.2.2.2.1.trans h6_s9, hs6_inv⟩
                obtain ⟨hd, kd, hkd, st_d, hd_pc, hd_s5, hd_s8, hd_s9, hd_inv⟩ := hreach_have_d
                -- Step LZ2: compute `lzBias` & `lzLen` → reach `PC_LZ_CP` (`PV 48`)
                have hptr_step : ∃ hp kp, kp ≤ 7 ∧ Steps emuKeygenImage hd kp kp hp ∧
                    hp.pc = PC_LZ_CP ∧
                    hp.getReg .x21 = h.getReg .x21 ∧
                    hp.getReg .x7 = lzBias opB.toNat flB.toNat ∧
                    hp.getReg .x25 = BitVec.ofNat 64 (if flB.toNat &&& 64 != 0 then opB.toNat >>> 6 else opB.toNat) ∧
                    BootInv hp h0 acc st2 dist := by
                  have st_p0 := vmBlk b_lz_ptr_bias0 (by decide) hd hd_pc trivial
                  set hp0 := b_lz_ptr_bias0.res.toState hd
                  have h64_and : hd.getReg .x24 &&& 64#64 = BitVec.ofNat 64 (flB.toNat &&& 64) := by
                    rw [hd_s8, signExtend_byte_and_64]
                  by_cases h64 : (flB.toNat &&& 64) = 0
                  · have h64z : hd.getReg .x24 &&& 64#64 = 0#64 := by rw [h64_and, h64]
                    have hp0_pc : hp0.pc = PC_LZ_CP := by
                      simp only [hp0, Result.toState_pc, b_lz_ptr_bias0.res, E.eval, BinOp.eval, CmpOp.eval, h64z]; decide
                    have hp0_t2 : hp0.getReg .x7 = lzBias opB.toNat flB.toNat := by
                      change ((hd.getReg .x24 &&& 48#64) <<< ((31#64 : Word).toNat % 64)) = _
                      unfold lzBias; dsimp only
                      rw [show BitVec.ofNat 8 flB.toNat = flB by simp, ← hd_s8, h64z]
                      have hz : (0#64 : Word) <<< ((BitVec.ofNat 64 opB.toNat).toNat % 64) = 0#64 := by simp
                      rw [hz, BitVec.or_zero]
                    have hp0_s9 : hp0.getReg .x25 = BitVec.ofNat 64 (if flB.toNat &&& 64 != 0 then opB.toNat >>> 6 else opB.toNat) := by
                      change hd.getReg .x25 = _; rw [hd_s9]; simp [h64]
                    have hp0_inv : BootInv hp0 h0 acc st2 dist :=
                      { lenLe := hd_inv.lenLe, sp := hd_inv.sp, s0 := hd_inv.s0, s1 := hd_inv.s1,
                        s6 := hd_inv.s6, lastDPos := hd_inv.lastDPos, lastDLt := hd_inv.lastDLt,
                        bs := { posLe := hd_inv.bs.posLe, bsEq := hd_inv.bs.bsEq, bufLt := hd_inv.bs.bufLt, remLe := hd_inv.bs.remLe,
                                s2 := hd_inv.bs.s2, s3 := hd_inv.bs.s3, s4 := hd_inv.bs.s4 },
                        blob := hd_inv.blob.of_mem_eq (h' := hp0) (fun _ => rfl),
                        uops := hd_inv.uops, zeroTail := hd_inv.zeroTail, outM := hd_inv.outM }
                    exact ⟨hp0, 4, by decide, st_p0, hp0_pc, hd_s5, hp0_t2, hp0_s9, hp0_inv⟩
                  · have h64nz : (hd.getReg .x24 &&& 64#64 == 0#64) = false := by
                      rw [h64_and, beq_eq_false_iff_ne]
                      intro heq; have ht := congrArg BitVec.toNat heq
                      have hle : flB.toNat &&& 64 < 2 ^ 64 := by have := Nat.and_le_right (n := flB.toNat) (m := 64); omega
                      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hle] at ht; exact h64 ht
                    have hp0_pc : hp0.pc = PV 45 := by
                      simp only [hp0, Result.toState_pc, b_lz_ptr_bias0.res, E.eval, BinOp.eval, CmpOp.eval, h64nz]; decide
                    have st_p1 := vmBlk b_lz_ptr_bias1 (by decide) hp0 hp0_pc trivial
                    set hp1 := b_lz_ptr_bias1.res.toState hp0
                    have hp1_t2 : hp1.getReg .x7 = lzBias opB.toNat flB.toNat := by
                      change ((hd.getReg .x24 &&& 48#64) <<< ((31#64 : Word).toNat % 64)) |||
                        ((hd.getReg .x24 &&& 64#64) <<< ((hd.getReg .x25).toNat % 64)) = _
                      rw [hd_s8, hd_s9]; unfold lzBias; rw [show BitVec.ofNat 8 flB.toNat = flB by simp]
                    have hp1_s9 : hp1.getReg .x25 = BitVec.ofNat 64 (if flB.toNat &&& 64 != 0 then opB.toNat >>> 6 else opB.toNat) := by
                      change hd.getReg .x25 >>> ((6#64 : Word).toNat % 64) = _
                      rw [hd_s9, if_pos (bne_iff_ne.mpr h64)]
                      apply BitVec.eq_of_toNat_eq
                      have hop : opB.toNat < 256 := opB.isLt
                      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
                      rw [Nat.mod_eq_of_lt (by omega : opB.toNat < 2 ^ 64),
                          show (6 : Nat) % 2 ^ 64 % 64 = 6 from rfl,
                          Nat.mod_eq_of_lt (by omega : opB.toNat >>> 6 < 2 ^ 64)]
                    have hp1_inv : BootInv hp1 h0 acc st2 dist :=
                      { lenLe := hd_inv.lenLe, sp := hd_inv.sp, s0 := hd_inv.s0, s1 := hd_inv.s1,
                        s6 := hd_inv.s6, lastDPos := hd_inv.lastDPos, lastDLt := hd_inv.lastDLt,
                        bs := { posLe := hd_inv.bs.posLe, bsEq := hd_inv.bs.bsEq, bufLt := hd_inv.bs.bufLt, remLe := hd_inv.bs.remLe,
                                s2 := hd_inv.bs.s2, s3 := hd_inv.bs.s3, s4 := hd_inv.bs.s4 },
                        blob := hd_inv.blob.of_mem_eq (h' := hp1) (fun _ => rfl),
                        uops := hd_inv.uops, zeroTail := hd_inv.zeroTail, outM := hd_inv.outM }
                    exact ⟨hp1, 7, by decide, st_p0.trans st_p1, rfl, hd_s5, hp1_t2, hp1_s9, hp1_inv⟩
                obtain ⟨hp, kp, hkp, st_ptr, hp_pc, hp_s5, hp_t2, hp_s9, hp_inv⟩ := hptr_step
                -- Step LZ3: either 2w biased `lz_patch` (`fl & 64 == 0 && 128 ≤ op`) or normal `step_lz_cp`!
                by_cases hpat : (flB.toNat &&& 64) = 0 ∧ 128 ≤ opB.toNat
                · obtain ⟨h64_0, hop128⟩ := hpat
                  have hpatb : ((flB.toNat &&& 64 == 0) && decide (128 ≤ opB.toNat)) = true := by
                    simp [h64_0, hop128]
                  simp only [hpatb, ↓reduceIte] at hdec
                  cases hgetw : acc[dist - 1]? with
                  | none => rw [hgetw] at hdec; cases hdec
                  | some w =>
                    rw [hgetw] at hdec; simp only [Bind.bind, Option.bind_some] at hdec
                    have hdm1 : dist - 1 < acc.length := (List.getElem?_eq_some_iff.mp hgetw).1
                    have hw_eq : acc[dist - 1]'hdm1 = w := (List.getElem?_eq_some_iff.mp hgetw).2
                    have hd_le : dist ≤ acc.length := by have := hp_inv.lastDPos; omega
                    cases hpf : vmPatchFields vmTReg vmTImm (opB.toNat - 128) acc (w + lzBias opB.toNat flB.toNat) st2 with
                    | none => rw [hpf] at hdec; cases hdec
                    | some ppf =>
                      rcases ppf with ⟨u, st3⟩
                      rw [hpf] at hdec; simp only [Bind.bind, Option.bind_some] at hdec
                      have ht0 : (hp.getReg .x8 - hp.getReg .x22) + 0xfffffffffffffff8#64 =
                          VM_UOPS + BitVec.ofNat 64 (8 * (acc.length - dist)) := by
                        rw [hp_inv.s0, hp_inv.s6]; exact ptr_sub_of_s6 hacc_lt hp_inv.lastDPos hd_le
                      have haddr := ht0
                      rw [hp_inv.s0] at haddr
                      have hsrc_lt : acc.length - dist < acc.length := by have := hp_inv.lastDPos; omega
                      have hsrc_val : hp.getMem (VM_UOPS + BitVec.ofNat 64 (8 * (acc.length - dist))) = w := by
                        rw [hp_inv.uops (acc.length - dist) hsrc_lt, List.getElem_reverse, ← hw_eq]
                        congr 1; omega
                      have hobl_head : b_lz_cp_head.res.obligs hp := by
                        simp only [Result.obligs, b_lz_cp_head.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
                          BinOp.eval, haddr, hp_inv.s0, BitVec.add_zero]
                        exact ⟨uops_dword_valid acc.length hacc_lt, uops_dword_valid (acc.length - dist) (lt_trans hsrc_lt hacc_lt)⟩
                      have st_head := vmBlk b_lz_cp_head (by decide) hp hp_pc hobl_head
                      set hhd := b_lz_cp_head.res.toState hp
                      have hp_s9_op : hp.getReg .x25 = BitVec.ofNat 64 opB.toNat := by
                        simpa [h64_0] using hp_s9
                      have hhd_pc : hhd.pc = PC_LIT_RD := by
                        simp only [hhd, Result.toState_pc, b_lz_cp_head.res, E.eval, BinOp.eval, CmpOp.eval]
                        simp only [hp_s9_op, bv_sub_128_bge hop128 opB.isLt]; decide
                      set pflB : Byte := BitVec.ofNat 8 (opB.toNat - 128)
                      have hpfl_toNat : pflB.toNat = opB.toNat - 128 := by
                        simp only [pflB, BitVec.toNat_ofNat]; have := opB.isLt; omega
                      have hhd_s8 : hhd.getReg .x24 = BitVec.ofNat 64 pflB.toNat := by
                        change hp.getReg .x25 + 0xffffffffffffff80#64 = _
                        rw [hp_s9_op, bv_sub_128_eq hop128 opB.isLt, hpfl_toNat]
                      have hhd_mem : ∀ a, hhd.getMem a =
                          if a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then w + lzBias opB.toNat flB.toNat else hp.getMem a := by
                        intro a
                        simp only [hhd, Result.toState_getMem, b_lz_cp_head.res, memEval, Addr.eval, E.eval, BinOp.eval,
                          haddr, hp_t2, hp_inv.s0, BitVec.add_zero, hsrc_val]
                      have hhd_sp : hhd.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE := hp_inv.sp
                      have hhd_s0 : hhd.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := hp_inv.s0
                      have hhd_s1 : hhd.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS) := hp_inv.s1
                      have hhd_s6 : hhd.getReg .x22 = BitVec.ofNat 64 (8 * (dist - 1)) := hp_inv.s6
                      have hhd_bs : BitStAt hhd st2 :=
                        { posLe := hp_inv.bs.posLe, bsEq := hp_inv.bs.bsEq, bufLt := hp_inv.bs.bufLt, remLe := hp_inv.bs.remLe,
                          s2 := hp_inv.bs.s2, s3 := hp_inv.bs.s3, s4 := hp_inv.bs.s4 }
                      clear_value hhd
                      have hpfl_flags : pflB.toNat &&& 32 = 0 → pflB.toNat &&& 2 = 0 := by
                        rw [hpfl_toNat]
                        have hgetOp : vmTagInfo.getD (2*tid) 0#8 = opB := by simp [List.getD, hopB]
                        have hgetFl : vmTagInfo.getD (2*tid+1) 0#8 = flB := by simp [List.getD, hflB]
                        have ha := patch_flags ⟨tid, tidlt⟩
                        simp only [hgetOp, hgetFl] at ha
                        exact ha hlz h64_0 hop128
                      have hpf' : vmPatchFields vmTReg vmTImm pflB.toNat acc (w + lzBias opB.toNat flB.toNat) st2 = some (u, st3) := by
                        rw [hpfl_toNat]; exact hpf
                      obtain ⟨hl8, kpf, hkpf, st_pf, hl8_pc, hl8_link, hl8_inv⟩ :=
                        step_patch_fields hacc_lt hp_inv hhd_pc hhd_sp hhd_s0 hhd_s1 hhd_s6 hhd_s8 hhd_bs
                          hhd_mem hpfl_flags hpf'
                      obtain ⟨hf', ktail, stf, lastDf, hktail, st_tail, hf'_pc, hf'_link, hf'_inv, hout_len⟩ :=
                        finish_at_chk rem st3 dist (u :: acc) hl8 (by omega) (by simp; omega) hdec hl8_inv hl8_pc hl8_link
                      have st_lzp : Steps emuKeygenImage h7 (kd + kp + 6 + kpf) (kd + kp + 6 + kpf) hl8 :=
                        Steps.of_eq (((st_d.trans st_ptr).trans st_head).trans st_pf)
                          (by dsimp only [b_lz_cp_head.res]) (by dsimp only [b_lz_cp_head.res])
                      exact ⟨hf', (2 + ktag + 1 + 1 + 1) + (kd + kp + 6 + kpf) + ktail, stf, lastDf,
                        by omega, (st_pre.trans st_lzp).trans st_tail, hf'_pc, hf'_link, hf'_inv, hout_len⟩
                · have hpatb : ((flB.toNat &&& 64 == 0) && decide (128 ≤ opB.toNat)) = false := by
                    by_cases h64 : (flB.toNat &&& 64) = 0
                    · have hlt : ¬ (128 ≤ opB.toNat) := fun h => hpat ⟨h64, h⟩
                      simp [h64, hlt]
                    · simp [h64]
                  simp only [hpatb, Bool.false_eq_true, ↓reduceIte] at hdec
                  by_cases hbad : (lzLen opB.toNat flB.toNat) == 0 ∨ (lzLen opB.toNat flB.toNat) > rem + 1
                  · rw [if_pos hbad] at hdec; cases hdec
                  · rw [if_neg hbad] at hdec
                    have hln_pos : 0 < (lzLen opB.toNat flB.toNat) := by
                      have : (lzLen opB.toNat flB.toNat) ≠ 0 := fun h0 => hbad (Or.inl (beq_iff_eq.mpr h0)); omega
                    have hln_le : (lzLen opB.toNat flB.toNat) ≤ rem + 1 := by
                      have : ¬ ((lzLen opB.toNat flB.toNat) > rem + 1) := fun hgt => hbad (Or.inr hgt); omega
                    have hln_128 : lzLen opB.toNat flB.toNat < 128 := by
                      unfold lzLen
                      by_cases h64 : (flB.toNat &&& 64) = 0
                      · have : opB.toNat < 128 := by omega
                        simp [h64, this]
                      · have h64b : (flB.toNat &&& 64 != 0) = true := bne_iff_ne.mpr h64
                        rw [if_pos h64b]; have := opB.isLt; omega
                    cases hlzc : lzCopyAux (lzBias opB.toNat flB.toNat) dist (lzLen opB.toNat flB.toNat) acc with
                    | none => rw [hlzc] at hdec; cases hdec
                    | some acc' =>
                      rw [hlzc] at hdec; simp only [Bind.bind, Option.bind_some] at hdec
                      have ⟨hd_le, hacc'_len⟩ := lzCopyAux_dist_le (lzBias opB.toNat flB.toNat) dist (lzLen opB.toNat flB.toNat) acc acc' hln_pos hlzc
                      have hacc_ne : acc ≠ [] := by intro he; rw [he] at hd_le; simp at hd_le; have := hp_inv.lastDPos; omega
                      have hp_s5_eq : hp.getReg .x21 = PC_DECODE_LINK := hp_s5.trans (hlink hacc_ne)
                      have ht0 : (hp.getReg .x8 - hp.getReg .x22) + 0xfffffffffffffff8#64 =
                          VM_UOPS + BitVec.ofNat 64 (8 * (acc.length - dist)) := by
                        rw [hp_inv.s0, hp_inv.s6]; exact ptr_sub_of_s6 hacc_lt hp_inv.lastDPos hd_le
                      obtain ⟨hcp, st_cp, hcp_pc, hcp_s5, hcp_inv, _⟩ :=
                        step_lz_cp (lzBias opB.toNat flB.toNat) dist (by have := hp_inv.lastDPos; omega)
                          (lzLen opB.toNat flB.toNat) hln_pos hln_128
                          hd_le (by omega) hlzc hp_inv hp_pc ht0 hp_t2 hp_s9
                      obtain ⟨hf', ktail, stf, lastDf, hktail, st_tail, hf'_pc, hf'_link, hf'_inv, hout_len⟩ :=
                        finish_at_chk (rem + 1 - (lzLen opB.toNat flB.toNat)) st2 dist acc' hcp (by omega) (by omega) hdec hcp_inv hcp_pc (hcp_s5.trans hp_s5_eq)
                      exact ⟨hf', (2 + ktag + 1 + 1 + 1) + (kd + kp + 9 * (lzLen opB.toNat flB.toNat)) + ktail, stf, lastDf,
                        by omega, (st_pre.trans ((st_d.trans st_ptr).trans st_cp)).trans st_tail, hf'_pc, hf'_link, hf'_inv, hout_len⟩
              · have hlz_0 : (flB.toNat &&& 128) = 0 := by omega
                have hlzb : ((flB.toNat &&& 128) != 0) = false := by simp [hlz_0]
                simp only [hlzb, Bool.false_eq_true, ↓reduceIte] at hdec
                set u0 := replaceByte 0#64 0 ((BitVec.ofNat 64 opB.toNat).truncate 8)
                cases hpf : vmPatchFields vmTReg vmTImm flB.toNat acc u0 st1 with
                | none => rw [hpf] at hdec; cases hdec
                | some ppf =>
                  rcases ppf with ⟨u, st2⟩
                  rw [hpf] at hdec; simp only [Bind.bind, Option.bind_some] at hdec
                  have h7_pc : h7.pc = PC_BOOT_LIT := by
                    simp only [h7, Result.toState_pc, b_bl_lz_chk.res, E.eval, BinOp.eval, CmpOp.eval]
                    simp only [h6_s8, signExtend_byte_lt_zero flB, decide_eq_false hlz]; decide
                  have h7_s8 : h7.getReg .x24 = BitVec.ofNat 64 flB.toNat :=
                    (show h7.getReg .x24 = flB.signExtend 64 from h6_s8).trans (signExtend_byte_eq_ofNat flB hlz_0)
                  have hslot := boot_slot_valid acc.length hacc_lt
                  have hzero0 : h7.getMem (VM_UOPS + BitVec.ofNat 64 (8 * acc.length)) = 0#64 :=
                    h7_inv.zeroTail acc.length le_rfl hacc_lt
                  have hobl_sb : b_lit_sb.res.obligs h7 := by
                    simp only [Result.obligs, b_lit_sb.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
                      h7_inv.s0, BitVec.add_zero]
                    exact ⟨hslot.2.2.2.2.2, hslot.1⟩
                  have st_sb := vmBlk b_lit_sb (by decide) h7 h7_pc hobl_sb
                  set hsb := b_lit_sb.res.toState h7
                  have hsb_mem : ∀ a, hsb.getMem a =
                      if a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then u0 else h7.getMem a := by
                    intro a
                    simp only [hsb, Result.toState_getMem, b_lit_sb.res, memEval, Addr.eval, E.eval,
                      BinOp.eval, StoreKind.merge, h7_inv.s0, show h7.getReg .x25 = BitVec.ofNat 64 opB.toNat from h6_s9, BitVec.add_zero]
                    by_cases he : a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length)
                    · subst he; simp only [↓reduceIte, hzero0]; rfl
                    · rw [if_neg he, if_neg he]
                  have hsb_pc : hsb.pc = PC_LIT_RD := rfl
                  have hsb_sp : hsb.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE := h7_inv.sp
                  have hsb_s0 : hsb.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := h7_inv.s0
                  have hsb_s1 : hsb.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS) := h7_inv.s1
                  have hsb_s6 : hsb.getReg .x22 = BitVec.ofNat 64 (8 * (lastD - 1)) := h7_inv.s6
                  have hsb_s8 : hsb.getReg .x24 = BitVec.ofNat 64 flB.toNat := h7_s8
                  have hsb_bs : BitStAt hsb st1 :=
                    { posLe := h7_inv.bs.posLe, bsEq := h7_inv.bs.bsEq, bufLt := h7_inv.bs.bufLt, remLe := h7_inv.bs.remLe,
                      s2 := h7_inv.bs.s2, s3 := h7_inv.bs.s3, s4 := h7_inv.bs.s4 }
                  clear_value hsb
                  have hflags : flB.toNat &&& 32 = 0 → flB.toNat &&& 2 = 0 := by
                    have hget : vmTagInfo.getD (2*tid+1) 0#8 = flB := by simp [List.getD, hflB]
                    have ha := literal_flags ⟨tid, tidlt⟩
                    simp only [hget, hlz_0, true_implies] at ha; exact ha
                  obtain ⟨hl8, klit, hklit, st_lit, hl8_pc, hl8_link, hl8_inv⟩ :=
                    step_patch_fields hacc_lt h7_inv hsb_pc hsb_sp hsb_s0 hsb_s1 hsb_s6 hsb_s8 hsb_bs
                      hsb_mem hflags hpf
                  obtain ⟨hf', ktail, stf, lastDf, hktail, st_tail, hf'_pc, hf'_link, hf'_inv, hout_len⟩ :=
                    finish_at_chk rem st2 lastD (u :: acc) hl8 (by omega) (by simp; omega) hdec hl8_inv hl8_pc hl8_link
                  have st_sblit : Steps emuKeygenImage h7 (1 + klit) (1 + klit) hl8 :=
                    Steps.of_eq (st_sb.trans st_lit) (by dsimp only [b_lit_sb.res]) (by dsimp only [b_lit_sb.res])
                  exact ⟨hf', (2 + ktag + 1 + 1 + 1) + (1 + klit) + ktail, stf, lastDf, by omega,
                    (st_pre.trans st_sblit).trans st_tail,
                    hf'_pc, hf'_link, hf'_inv, hout_len⟩
theorem step_zero_blob :
    ∀ n k (_hn : 0 < n) (_hk : k + n = KG_BLOB_DWORDS) {h : MachineState},
      h.pc = PC_ZERO_BLOB →
      h.getReg .x2 = BitVec.ofNat 64 (VM_DATA_BASE + 8 * k) →
      h.getReg .x18 = 0xfffff0#64 →
      ∃ h', Steps emuKeygenImage h (3 * n) (3 * n) h' ∧
        h'.pc = PV 63 ∧
        (∀ r : Reg, r ≠ .x2 → h'.getReg r = h.getReg r) ∧
        (∀ a : Word, h'.getMem a =
          if ∃ j < n, a = BitVec.ofNat 64 (VM_DATA_BASE + 8 * (k + j)) then 0#64 else h.getMem a) := by
  intro n
  induction n with
  | zero => intro _ hn; omega
  | succ n ih =>
    intro k _ hk h hpc hsp ht0
    have hv : accessValid (BitVec.ofNat 64 (VM_DATA_BASE + 8 * k)) 8 = true := by
      apply accessValid_of_nat _ 8
      · simp only [BitVec.toNat_ofNat, VM_DATA_BASE, KG_BLOB_DWORDS, MEMORY_BYTES] at hk ⊢; omega
      · simp only [BitVec.toNat_ofNat, VM_DATA_BASE, KG_BLOB_DWORDS] at hk ⊢; omega
    have hobl : b_zero_blob.res.obligs h := by
      simp only [Result.obligs, b_zero_blob.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        hsp, BitVec.add_zero]
      exact hv
    have st1 := vmBlk b_zero_blob (by decide) h hpc hobl
    set h1 := b_zero_blob.res.toState h
    have h1_sp : h1.getReg .x2 = BitVec.ofNat 64 (VM_DATA_BASE + 8 * (k + 1)) := by
      change h.getReg .x2 + 8#64 = _
      rw [hsp]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE, KG_BLOB_DWORDS] at hk ⊢; omega
    have h1_mem : ∀ a, h1.getMem a =
        if a = BitVec.ofNat 64 (VM_DATA_BASE + 8 * k) then 0#64 else h.getMem a := by
      intro a
      simp only [h1, Result.toState_getMem, b_zero_blob.res, memEval, Addr.eval, E.eval,
        hsp, BitVec.add_zero]
    have h1_reg : ∀ r : Reg, r ≠ .x2 → h1.getReg r = h.getReg r := fun r hr => by
      cases r <;> first | exact absurd rfl hr | rfl
    by_cases hn0 : n = 0
    · rw [hn0] at hk ⊢
      have hk_last : k = 285 := by unfold KG_BLOB_DWORDS at hk; omega
      have h1_pc : h1.pc = PV 63 := by
        simp only [h1, Result.toState_pc, b_zero_blob.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [show h.getReg .x2 + 8#64 = BitVec.ofNat 64 (VM_DATA_BASE + 8 * (k + 1)) from h1_sp,
            hk_last, ht0]; decide
      refine ⟨h1, Steps.of_eq st1 (by dsimp only [b_zero_blob.res]) (by dsimp only [b_zero_blob.res]),
        h1_pc, h1_reg, fun a => ?_⟩
      rw [h1_mem]
      by_cases heq : a = BitVec.ofNat 64 (VM_DATA_BASE + 8 * k)
      · rw [if_pos heq, if_pos ⟨0, by omega, by simpa using heq⟩]
      · rw [if_neg heq, if_neg (by rintro ⟨j, hj, rfl⟩; exact heq (by congr 2; omega))]
    · have hult : BitVec.ult (BitVec.ofNat 64 (VM_DATA_BASE + 8 * (k + 1))) 0xfffff0#64 = true := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, VM_DATA_BASE, KG_BLOB_DWORDS, decide_eq_true_eq] at hk ⊢; omega
      have h1_pc : h1.pc = PC_ZERO_BLOB := by
        simp only [h1, Result.toState_pc, b_zero_blob.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [show h.getReg .x2 + 8#64 = BitVec.ofNat 64 (VM_DATA_BASE + 8 * (k + 1)) from h1_sp,
            ht0, hult]; decide
      obtain ⟨h2, st2, h2_pc, h2_reg, h2_mem⟩ :=
        ih (k + 1) (by omega) (by omega) h1_pc h1_sp ((h1_reg .x18 (by decide)).trans ht0)
      refine ⟨h2, Steps.of_eq (st1.trans st2) (by dsimp only [b_zero_blob.res]; omega) (by dsimp only [b_zero_blob.res]; omega),
        h2_pc, fun r hr => (h2_reg r hr).trans (h1_reg r hr), fun a => ?_⟩
      rw [h2_mem a, h1_mem a]
      by_cases hex : ∃ j < n, a = BitVec.ofNat 64 (VM_DATA_BASE + 8 * (k + 1 + j))
      · obtain ⟨j, hj, rfl⟩ := hex
        rw [if_pos ⟨j, hj, rfl⟩, if_pos ⟨j + 1, by omega, by congr 2; omega⟩]
      · rw [if_neg hex]
        by_cases heq : a = BitVec.ofNat 64 (VM_DATA_BASE + 8 * k)
        · rw [if_pos heq, if_pos ⟨0, by omega, by simpa using heq⟩]
        · rw [if_neg heq, if_neg]
          rintro ⟨j, hj, rfl⟩
          cases j with
          | zero => exact heq (by simp)
          | succ j' => exact hex ⟨j', by omega, by congr 2; omega⟩

/-! ### 7. End-to-end boot theorem `boot_unpack` -/

private theorem writeBytesAsWords_nil (s : MachineState) (base : Word) :
    s.writeBytesAsWords base [] = s := by
  unfold MachineState.writeBytesAsWords; rfl

private theorem writeBytesAsWords_append_mul8 :
    ∀ (n : Nat) (s : MachineState) (base : Word) (xs ys : List Byte),
      xs.length = 8 * n →
      s.writeBytesAsWords base (xs ++ ys) =
        (s.writeBytesAsWords base xs).writeBytesAsWords (base + BitVec.ofNat 64 (8 * n)) ys := by
  intro n
  induction n with
  | zero =>
    intro s base xs ys hx
    have : xs = [] := List.eq_nil_of_length_eq_zero hx
    subst this; simp [writeBytesAsWords_nil]
  | succ n ih =>
    intro s base xs ys hx
    have hne : xs ≠ [] := by intro h; subst h; simp at hx
    rcases List.exists_cons_of_ne_nil hne with ⟨b, bs, rfl⟩
    have htake : ((b :: bs) ++ ys).take 8 = (b :: bs).take 8 := by
      rw [List.take_append_of_le_length (by omega)]
    have hdrop : ((b :: bs) ++ ys).drop 8 = (b :: bs).drop 8 ++ ys := by
      rw [List.drop_append_of_le_length (by omega)]
    rw [List.cons_append, MachineState.writeBytesAsWords, MachineState.writeBytesAsWords]
    rw [← List.cons_append, htake, hdrop]
    have hlen : ((b :: bs).drop 8).length = 8 * n := by
      simp only [List.length_drop, List.length_cons] at hx ⊢; omega
    rw [ih _ (base + 8) _ _ hlen]
    congr 1
    have h8 : (8 : Word) + BitVec.ofNat 64 (8 * n) = BitVec.ofNat 64 (8 * (n + 1)) := by
      rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]; congr 1; omega
    rw [BitVec.add_assoc, h8]

private theorem writeBytesAsWords_mem_only :
    ∀ (n : Nat) (s : MachineState) (base : Word) (xs : List Byte) (a : Word),
      xs.length = 8 * n →
      (∀ j < n, a ≠ base + BitVec.ofNat 64 (8 * j)) →
      (s.writeBytesAsWords base xs).getMem a = s.getMem a := by
  intro n
  induction n with
  | zero =>
    intro s base xs a hx _
    have : xs = [] := List.eq_nil_of_length_eq_zero hx
    subst this; rw [writeBytesAsWords_nil]
  | succ n ih =>
    intro s base xs a hx hne
    have hne0 : xs ≠ [] := by intro h; subst h; simp at hx
    rcases List.exists_cons_of_ne_nil hne0 with ⟨b, bs, rfl⟩
    rw [MachineState.writeBytesAsWords]
    rw [ih _ (base + 8) _ a (by simp only [List.length_drop, List.length_cons] at hx ⊢; omega) (fun j hj => by
      have := hne (j + 1) (by omega)
      have heq : base + 8 + BitVec.ofNat 64 (8 * j) = base + BitVec.ofNat 64 (8 * (j + 1)) := by
        have h8 : (8 : Word) + BitVec.ofNat 64 (8 * j) = BitVec.ofNat 64 (8 * (j + 1)) := by
          rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]; congr 1; omega
        rw [BitVec.add_assoc, h8]
      rw [heq]; exact this)]
    exact setMem_getMem_ne s _ (by simpa using hne 0 (by omega))

private theorem writeBytesAsWords_kgData_mem_only (s : MachineState) (a : Word)
    (hne : ∀ j < 2, a ≠ 0xfffff0#64 + BitVec.ofNat 64 (8 * j)) :
    (s.writeBytesAsWords 0xfffff0#64 kgData).getMem a = s.getMem a := by
  exact writeBytesAsWords_mem_only 2 s 0xfffff0#64 kgData a (by decide +kernel) hne

private theorem writeBytesAsWords_congr_mem (s1 s2 : MachineState) (base : Word) (bs : List Byte) (a : Word)
    (heq : s1.getMem a = s2.getMem a) :
    (s1.writeBytesAsWords base bs).getMem a = (s2.writeBytesAsWords base bs).getMem a := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s1 s2 base with
  | h bs ih =>
    cases bs with
    | nil => rw [writeBytesAsWords_nil, writeBytesAsWords_nil]; exact heq
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords, MachineState.writeBytesAsWords]
      apply ih ((b :: bs').drop 8) (by show ((b :: bs').drop 8).length < (b :: bs').length; simp)
      by_cases hhit : a = base
      · subst hhit; simp [MachineState.setMem, MachineState.getMem]
      · rw [setMem_getMem_ne s1 _ hhit, setMem_getMem_ne s2 _ hhit, heq]

private theorem getMem_emuKgInit_vs_natKgInit (sk : SecretKey) (a : Word)
    (hnotblob : ∀ j < KG_BLOB_DWORDS, a ≠ BitVec.ofNat 64 (VM_DATA_BASE + 8 * j)) :
    (emuKgInit sk).getMem a = (natKgInit sk).getMem a := by
  unfold emuKgInit natKgInit
  change ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase emuKeygenImage)) emuKeygenImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).getMem a =
    ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase kgGuestImage)) kgGuestImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).getMem a
  apply writeBytesAsWords_congr_mem
  rw [emuKeygen_dataBase, dataBase_kgGuest]
  change (initialMachine.writeBytesAsWords (BitVec.ofNat 64 VM_DATA_BASE) vmKgData).getMem a =
    (initialMachine.writeBytesAsWords 0xfffff0#64 kgData).getMem a
  have hsplit : vmKgData = vmKgData.take KG_BLOB_PAD ++ vmKgData.drop KG_BLOB_PAD := (List.take_append_drop KG_BLOB_PAD vmKgData).symm
  rw [hsplit, writeBytesAsWords_append_mul8 KG_BLOB_DWORDS initialMachine (BitVec.ofNat 64 VM_DATA_BASE)
      (vmKgData.take KG_BLOB_PAD) (vmKgData.drop KG_BLOB_PAD) (by simp [vmKgData_len, KG_BLOB_PAD, KG_BLOB_DWORDS])]
  have hbase_eq : BitVec.ofNat 64 VM_DATA_BASE + BitVec.ofNat 64 (8 * KG_BLOB_DWORDS) = 0xfffff0#64 := by decide
  rw [hbase_eq, vmKgData_tail]
  apply writeBytesAsWords_congr_mem
  apply writeBytesAsWords_mem_only KG_BLOB_DWORDS initialMachine (BitVec.ofNat 64 VM_DATA_BASE) (vmKgData.take KG_BLOB_PAD) a
    (by simp [vmKgData_len, KG_BLOB_PAD, KG_BLOB_DWORDS])
  intro j hj
  have heq : BitVec.ofNat 64 VM_DATA_BASE + BitVec.ofNat 64 (8 * j) = BitVec.ofNat 64 (VM_DATA_BASE + 8 * j) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE, KG_BLOB_DWORDS] at hj ⊢; omega
  rw [heq]; exact hnotblob j hj

private theorem getMem_natKgInit_blob_zero (sk : SecretKey) (j : Nat) (hj : j < KG_BLOB_DWORDS) :
    (natKgInit sk).getMem (BitVec.ofNat 64 (VM_DATA_BASE + 8 * j)) = 0#64 := by
  unfold natKgInit
  change ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase kgGuestImage)) kgGuestImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).getMem (BitVec.ofNat 64 (VM_DATA_BASE + 8 * j)) = 0#64
  rw [dataBase_kgGuest]
  rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 0) (bytes sk) _ (by simp [bytes]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE, KG_BLOB_DWORDS] at hj hto; omega)]
  change (initialMachine.writeBytesAsWords 0xfffff0#64 kgData).getMem (BitVec.ofNat 64 (VM_DATA_BASE + 8 * j)) = 0#64
  rw [writeBytesAsWords_kgData_mem_only initialMachine _ (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE, KG_BLOB_DWORDS] at hj hto; omega)]
  rfl

private theorem getMem_emuKgInit_vm_zero (sk : SecretKey) (a : Word)
    (ha : VM_LO ≤ a.toNat ∧ a.toNat < VM_HI) :
    (emuKgInit sk).getMem a = 0#64 := by
  unfold emuKgInit
  change ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase emuKeygenImage)) emuKeygenImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).getMem a = 0#64
  rw [emuKeygen_dataBase]
  rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 0) (bytes sk) _ (by simp [bytes]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_LO, VM_HI] at ha hto; omega)]
  change (initialMachine.writeBytesAsWords (BitVec.ofNat 64 VM_DATA_BASE) vmKgData).getMem a = 0#64
  have hsplit : vmKgData = vmKgData.take KG_BLOB_PAD ++ vmKgData.drop KG_BLOB_PAD := (List.take_append_drop KG_BLOB_PAD vmKgData).symm
  rw [hsplit, writeBytesAsWords_append_mul8 KG_BLOB_DWORDS initialMachine (BitVec.ofNat 64 VM_DATA_BASE)
      (vmKgData.take KG_BLOB_PAD) (vmKgData.drop KG_BLOB_PAD) (by simp [vmKgData_len, KG_BLOB_PAD, KG_BLOB_DWORDS])]
  have hbase_eq : BitVec.ofNat 64 VM_DATA_BASE + BitVec.ofNat 64 (8 * KG_BLOB_DWORDS) = 0xfffff0#64 := by decide
  rw [hbase_eq, vmKgData_tail]
  rw [writeBytesAsWords_kgData_mem_only _ a (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_LO, VM_HI] at ha hto; omega)]
  rw [writeBytesAsWords_mem_only KG_BLOB_DWORDS initialMachine (BitVec.ofNat 64 VM_DATA_BASE) (vmKgData.take KG_BLOB_PAD) a
      (by simp [vmKgData_len, KG_BLOB_PAD, KG_BLOB_DWORDS]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE, VM_LO, VM_HI, KG_BLOB_DWORDS] at hi ha hto; omega)]
  rfl

private theorem blobAt_emuKgInit (sk : SecretKey) : BlobAt (emuKgInit sk) := by
  intro k hk
  unfold emuKgInit
  change ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase emuKeygenImage)) emuKeygenImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).getByte (BitVec.ofNat 64 (VM_DATA_BASE + k)) = vmKgData[k]'hk
  rw [emuKeygen_dataBase]
  simp only [MachineState.getByte]
  rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 0) (bytes sk) _ (by simp [bytes]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    rw [alignToDword_toNat] at hto
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE] at hto
    rw [vmKgData_len] at hk; omega)]
  have hb := getByte_writeBytesAsWords_eq initialMachine (BitVec.ofNat 64 VM_DATA_BASE) vmKgData
    (by decide) (by rw [vmKgData_len]; decide) k hk
  have heq : BitVec.ofNat 64 VM_DATA_BASE + BitVec.ofNat 64 k = BitVec.ofNat 64 (VM_DATA_BASE + k) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE]
    rw [vmKgData_len] at hk; omega
  rw [heq] at hb
  exact hb

/-- Full boot unpack theorem: `emuKeygenImage` starting from `emuKgInit sk` reaches `PC_VM_FETCH`
in at most `1,900,000` steps (with `cycles = steps`) satisfying `HostMatches kgUops64 h' (natKgInit sk)`. -/
theorem boot_unpack (sk : SecretKey) :
    ∃ h' k, k ≤ 2500000 ∧ Steps emuKeygenImage (emuKgInit sk) k k h' ∧
      HostMatches kgUops64 h' (natKgInit sk) := by
  set h0 := emuKgInit sk
  have h0_pc : h0.pc = PV 0 := by
    simp only [h0, emuKgInit, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl
  have h0_sp : h0.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE := by
    simp only [h0, emuKgInit, emuKeygen_dataBase]
    exact MachineState.getReg_setReg_eq (by decide)
  have h0_reg0 : ∀ r : Reg, r ≠ .x2 → h0.getReg r = 0#64 := by
    intro r hr
    have hwb : ∀ (s : MachineState) (b : Word) (bs : List Byte), (s.writeBytesAsWords b bs).getReg r = s.getReg r := by
      intro s b bs
      induction bs using WellFounded.induction (measure List.length).wf generalizing s b with
      | h bs ih =>
        cases bs with
        | nil => rw [writeBytesAsWords_nil]
        | cons b' bs' =>
          rw [MachineState.writeBytesAsWords]
          rw [ih _ (by show ((b' :: bs').drop 8).length < (b' :: bs').length; simp)]
          rfl
    simp only [h0, emuKgInit, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr), hwb]
    cases r <;> rfl
  -- Step 1: `b_boot_init` (`PV 0 .. PV 2`)
  -- The first count of the immediate table supplies the high zero byte of the end address.
  have hobl0 : b_boot_init.res.obligs h0 := by
    simp only [Result.obligs, b_boot_init.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h0_sp]
    decide
  have htab : h0.getMem (BitVec.ofNat 64 VM_DATA_BASE + 16#64) = 0x0302020200fd2e68#64 := by
    change ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase emuKeygenImage)) emuKeygenImage.data).writeBytesAsWords
      (BitVec.ofNat 64 0) (bytes sk)).getMem (BitVec.ofNat 64 VM_DATA_BASE + 16#64) = _
    rw [emuKeygen_dataBase]
    rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 0) (bytes sk) _ (by simp [bytes]) (fun i hi => by
      intro heq; have hto := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE] at hto; omega)]
    decide +kernel
  have st_init := vmBlk b_boot_init (by decide) h0 h0_pc hobl0
  set h1 := b_boot_init.res.toState h0
  have h1_s2 : h1.getReg .x18 = BitVec.ofNat 64 (VM_DATA_BASE + OFF_BS) := by
    change h0.getReg .x2 + BitVec.ofNat 64 OFF_BS = _
    rw [h0_sp]; decide
  have h1_inv : BootInv h1 h0 [] ⟨OFF_BS, vmKgData.drop OFF_BS, 0, 0⟩ 1 :=
    { lenLe := by simp, sp := h0_sp,
      s0 := by change (0xfd0000#64 : Word) = VM_UOPS + BitVec.ofNat 64 (8 * [].length); decide,
      s1 := by
        simp only [h1, Result.toState_getReg, b_boot_init.res, RegFile.get, E.eval, UnOp.eval, Addr.eval, BinOp.eval, h0_sp, htab]
        decide,
      s6 := h0_reg0 .x22 (by decide), lastDPos := by decide, lastDLt := by decide,
      bs := { posLe := by rw [vmKgData_len]; decide, bsEq := rfl, bufLt := by decide, remLe := by decide,
              s2 := h1_s2, s3 := h0_reg0 .x19 (by decide), s4 := h0_reg0 .x20 (by decide) },
      blob := (blobAt_emuKgInit sk).of_mem_eq (h' := h1) (fun _ => rfl),
      uops := fun i hi => by simp at hi,
      zeroTail := fun i _ hilt => getMem_emuKgInit_vm_zero sk _ (by
        simp only [VM_UOPS, VM_LO, VM_HI, N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hilt ⊢; omega),
      outM := fun _ _ => rfl }
  -- Step 2: `step_boot_loop`
  obtain ⟨h2, klp, stf, lastDf, hklp, st_lp, h2_pc, h2_link, h2_inv, _, hpos⟩ :=
    step_boot_loop N_UOPS N_UOPS (by decide) (by simp) vmDecodeKg_eq h1_inv rfl (fun h => absurd rfl h)
  -- Step 3: `b_boot_done`
  have h2_regs : h2.getReg .x9 = 0xfd2e68#64 := h2_inv.s1
  have hobl_done : b_boot_done.res.obligs h2 := by
    simp only [Result.obligs, b_boot_done.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h2_regs]; decide
  have st_done := vmBlk b_boot_done (by decide) h2 h2_pc hobl_done
  set h3 := b_boot_done.res.toState h2
  have h3_t0 : h3.getReg .x18 = 0xfffff0#64 := by
    simp only [h3, Result.toState_getReg, b_boot_done.res, RegFile.get, E.eval, BinOp.eval, h2_inv.bs.s2, hpos]
    decide
  have h3_sp : h3.getReg .x2 = BitVec.ofNat 64 (VM_DATA_BASE + 8 * 0) := by
    change h2.getReg .x2 = _; simpa using h2_inv.sp
  have h3_mem : ∀ a, h3.getMem a = if a = 0xfd2ed8#64 then 0xfffff0#64 else h2.getMem a := by
    intro a
    simp only [h3, Result.toState_getMem, b_boot_done.res, memEval, Addr.eval, E.eval, BinOp.eval,
      h2_regs, h2_inv.bs.s2, hpos]
    rfl
  -- Step 4: `step_zero_blob` (`PV 55 .. PV 57`)
  obtain ⟨h4, st_zb, h4_pc, h4_reg, h4_mem⟩ :=
    step_zero_blob KG_BLOB_DWORDS 0 (by decide) (by decide) rfl h3_sp h3_t0
  -- Step 5: `b_boot_fin` (`PV 58 .. PV 59`)
  have st_fin := vmBlk b_boot_fin (by decide) h4 h4_pc trivial
  set h5 := b_boot_fin.res.toState h4
  have h5_mem : ∀ a, h5.getMem a = h4.getMem a := fun _ => rfl
  -- Verify `HostMatches kgUops64 h5 (natKgInit sk)`
  have hnat_pc : (natKgInit sk).pc = 0x1000#64 := by
    simp only [natKgInit, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl
  have hnat_reg : ∀ r : Reg, (natKgInit sk).getReg r = if r = .x2 then 0xfffff0#64 else 0#64 := by
    intro r
    have hwb : ∀ (s : MachineState) (b : Word) (bs : List Byte), (s.writeBytesAsWords b bs).getReg r = s.getReg r := by
      intro s b bs
      induction bs using WellFounded.induction (measure List.length).wf generalizing s b with
      | h bs ih =>
        cases bs with
        | nil => rw [writeBytesAsWords_nil]
        | cons b' bs' =>
          rw [MachineState.writeBytesAsWords]
          rw [ih _ (by show ((b' :: bs').drop 8).length < (b' :: bs').length; simp)]
          rfl
    unfold natKgInit
    by_cases hr2 : r = .x2
    · subst hr2; rw [if_pos rfl, dataBase_kgGuest]; exact MachineState.getReg_setReg_eq (by decide)
    · rw [if_neg hr2, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr2), hwb, hwb]; cases r <;> rfl
  refine ⟨h5, 3 + klp + 2 + 3 * KG_BLOB_DWORDS + 1, by simp only [N_UOPS, KG_BLOB_DWORDS] at hklp ⊢; omega,
    Steps.of_eq ((((st_init.trans st_lp).trans st_done).trans st_zb).trans st_fin)
      (by dsimp only [b_boot_init.res, b_boot_done.res, b_boot_fin.res])
      (by dsimp only [b_boot_init.res, b_boot_done.res, b_boot_fin.res]),
    { pcH := rfl,
      s0H := (h4_reg .x8 (by decide)).trans rfl,
      s1H := (h4_reg .x9 (by decide)).trans h2_regs,
      s2H := hnat_pc.symm,
      s4H := (h4_reg .x21 (by decide)).trans h2_link,
      uopsH := fun idx hi => by
        rw [h5_mem, h4_mem]
        have hnotz : ¬ ∃ j < KG_BLOB_DWORDS, VM_UOPS + BitVec.ofNat 64 (8 * idx) = BitVec.ofNat 64 (VM_DATA_BASE + 8 * (0 + j)) := by
          rintro ⟨j, hj, heq⟩; have hto := congrArg BitVec.toNat heq
          have hlen : kgUops64.length = N_UOPS := kgUops_len
          simp only [VM_UOPS, VM_DATA_BASE, N_UOPS, KG_BLOB_DWORDS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto hlen hj ⊢; omega
        rw [if_neg hnotz, h3_mem]
        have hlt : idx < 1485 := by have : kgUops64.length = N_UOPS := kgUops_len; unfold N_UOPS at this; omega
        have hne_sp : VM_UOPS + BitVec.ofNat 64 (8 * idx) ≠ 0xfd2ed8#64 := by
          intro heq; have hto := congrArg BitVec.toNat heq; simp only [VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega
        rw [if_neg hne_sp]
        have hu := h2_inv.uops idx (by simp [hi])
        simpa [List.reverse_reverse] using hu,
      regsH := fun r => by
        rw [h5_mem, h4_mem, hnat_reg r]
        have hr : vmSlot r < 32 := by cases r <;> decide
        have hnotz : ¬ ∃ j < KG_BLOB_DWORDS, VM_REGS + BitVec.ofNat 64 (8 * vmSlot r) = BitVec.ofNat 64 (VM_DATA_BASE + 8 * (0 + j)) := by
          rintro ⟨j, hj, heq⟩; have hto := congrArg BitVec.toNat heq
          simp only [VM_REGS, VM_DATA_BASE, KG_BLOB_DWORDS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto hj; omega
        rw [if_neg hnotz, h3_mem]
        by_cases hr2 : r = .x2
        · subst hr2
          rw [if_pos (by decide : VM_REGS + BitVec.ofNat 64 (8 * vmSlot Reg.x2) = 0xfd2ed8#64), if_pos rfl]
        · have hne2 : VM_REGS + BitVec.ofNat 64 (8 * vmSlot r) ≠ 0xfd2ed8#64 := by
            intro heq; have hto := congrArg BitVec.toNat heq
            simp only [VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto
            have h2 : vmSlot r = 14 := by omega
            cases r <;> first | exact hr2 rfl | (simp [vmSlot] at h2)
          rw [if_neg hne2, if_neg hr2]
          rw [h2_inv.outM _ (Or.inr (by simp only [VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
          exact getMem_emuKgInit_vm_zero sk _ (by simp only [VM_REGS, VM_LO, VM_HI, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
      memH := fun a ha => by
        rw [h5_mem, h4_mem]
        by_cases hz : ∃ j < KG_BLOB_DWORDS, a = BitVec.ofNat 64 (VM_DATA_BASE + 8 * (0 + j))
        · rw [if_pos hz]
          obtain ⟨j, hj, rfl⟩ := hz
          simpa [Nat.zero_add] using (getMem_natKgInit_blob_zero sk j hj).symm
        · rw [if_neg hz, h3_mem]
          have hne_sp : a ≠ 0xfd2ed8#64 := by
            unfold SafeWord VM_LO VM_HI at ha; rintro rfl; simp at ha
          rw [if_neg hne_sp]
          have hout : a.toNat < VM_LO ∨ 0xfd2e68 ≤ a.toNat := by
            unfold SafeWord VM_LO VM_HI at ha; unfold VM_LO; omega
          rw [h2_inv.outM a hout]
          exact getMem_emuKgInit_vs_natKgInit sk a (fun j hj heq => hz ⟨j, hj, by simpa using heq⟩) }⟩

end ShrincsGolfCandidate.S2769.Machine.KgVm
end -- VmBoot
