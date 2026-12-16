-- PiHiker, modified 2026-12-15. Adjusted the zeroing span and data bounds.
-- Based on @abhay, Layr-Labs/shrincs.golf PR 925,
-- 649d9f9df4ce746c269b46f653a196a5ae3f8326 (Apache-2.0).
import ShrincsGolfCandidate.Match.Machine.SgVmExec

/-!
# Hybrid Bytecode VM v2.4 Boot Unpacker Proof (`SgVmBoot.lean`)

Proves `sg_boot_unpack`: executing `emuSignImage` from `emuSgInit sk msg` unpacks all `2,567`
entries of `sgUopsOpt` (`LZ77` + `SKIP` + `m67 prev_rs1` + canonical Huffman), zeroes
`[SG_VM_DATA_BASE, 0xfffd60)`, initializes `x8/x9/x18/x20` and guest `x2 = 0xfffd60`, and enters
`SG_PC_VM_FETCH` satisfying `SgHostMatches h (natSgInit sk msg)`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.SgVm

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine

set_option maxRecDepth 64000
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### Initial states -/

abbrev SG_PC_BOOT_LOOP : Word := SG_PV 3
abbrev SG_PC_LZ_CP : Word := SG_PV 21
abbrev SG_PC_SKIP_DO : Word := SG_PV 38
abbrev SG_PC_READ_BIT : Word := SG_PV 40
abbrev SG_PC_READ_BITS : Word := SG_PV 50
abbrev SG_PC_HUFF_REG : Word := SG_PV 56
abbrev SG_PC_HUFF_DEC : Word := SG_PV 57
abbrev SG_PC_BOOT_LIT : Word := SG_PV 74
abbrev SG_PC_BOOT_DONE : Word := SG_PV 113
abbrev SG_PC_ZERO_BLOB : Word := SG_PV 115

abbrev SG_BLOB_DWORDS : Nat := 794
abbrev SG_BLOB_ZERO_DWORDS : Nat := 794
abbrev SG_BLOB_RAW_END : Word := 0xfffd69#64

theorem vmSgData_len : vmSgData.length = 7008 := by decide +kernel
theorem sgData656_len : sgData656.length = 656 := by decide +kernel
theorem vmSgData_tail : vmSgData.drop SG_BLOB_PAD_LEN = sgData656 := by decide +kernel

theorem emuSign_dataBase : dataBase emuSignImage = SG_VM_DATA_BASE := by
  simp only [dataBase, emuSignImage, vmSgData_len, SG_VM_DATA_BASE, MEMORY_BYTES]; decide

def emuSgInit (sk : SecretKey) (msg : Message) : MachineState :=
  let s0 := initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase emuSignImage)) emuSignImage.data
  let s1 := s0.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)
  let s2 := s1.writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)
  s2.setReg .x2 (BitVec.ofNat 64 (dataBase emuSignImage))

def bootGuestInit (sk : SecretKey) (msg : Message) : MachineState :=
  let s0 := initialMachine.writeBytesAsWords SG_DB sgData656
  let s1 := s0.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)
  let s2 := s1.writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)
  s2.setReg .x2 SG_BLOB_RAW_END

/-! ### Symbolic block witnesses for `vmSgCode` boot unpacker (`SG_PV 0 .. SG_PV 114`) -/

shrincs_block b_sg_boot_init      := symRun {} ((vmSgCode.drop 0).take 3)    (SG_PV 0)   15
shrincs_block b_sg_bl_chk         := symRun {} ((vmSgCode.drop 112).take 1)   (SG_PV 112)  10
shrincs_block b_sg_bl_tag         := symRun {} ((vmSgCode.drop 3).take 2)    (SG_PV 3)   10
shrincs_block b_sg_bl_lz_chk      := symRun {} ((vmSgCode.drop 7).take 1)    (SG_PV 7)   10
shrincs_block b_sg_lz_mru_chk     := symRun {} ((vmSgCode.drop 8).take 2)    (SG_PV 8)   10
shrincs_block b_sg_lz_dist_call   := symRun {} ((vmSgCode.drop 10).take 2)   (SG_PV 10)  10
shrincs_block b_sg_lz_set_s6      := symRun {} ((vmSgCode.drop 12).take 1)   (SG_PV 12)  10
shrincs_block b_sg_lz_sh          := symRun {} ((vmSgCode.drop 13).take 2)   (SG_PV 13)  10
shrincs_block b_sg_skip_chk       := symRun {} ((vmSgCode.drop 27).take 2)   (SG_PV 27)  10
shrincs_block b_sg_mask_prep      := symRun {} ((vmSgCode.drop 29).take 9)   (SG_PV 29)  25
shrincs_block b_sg_skip           := symRun {} ((vmSgCode.drop 38).take 2)   (SG_PV 38)  10
shrincs_block b_sg_lz_bias        := symRun {} ((vmSgCode.drop 15).take 6)   (SG_PV 15)  20
shrincs_block b_sg_lz_cp          := symRun {} ((vmSgCode.drop 21).take 6)   (SG_PV 21)  15
shrincs_block b_sg_lit_op         := symRun {} ((vmSgCode.drop 74).take 3)   (SG_PV 74)  10
shrincs_block b_sg_lit_rd_chk     := symRun {} ((vmSgCode.drop 75).take 2)   (SG_PV 75)  10
shrincs_block b_sg_lit_rd_call    := symRun {} ((vmSgCode.drop 77).take 1)   (SG_PV 77)  10
shrincs_block b_sg_lit_rd_st      := symRun {} ((vmSgCode.drop 78).take 1)   (SG_PV 78)  10
shrincs_block b_sg_lit_m4_a       := symRun {} ((vmSgCode.drop 79).take 3)   (SG_PV 79)  10
shrincs_block b_sg_lit_m4_b       := symRun {} ((vmSgCode.drop 82).take 1)   (SG_PV 82)  10
shrincs_block b_sg_lit_m4_c       := symRun {} ((vmSgCode.drop 83).take 2)   (SG_PV 83)  10
shrincs_block b_sg_lit_rs1_chk    := symRun {} ((vmSgCode.drop 85).take 1)   (SG_PV 85)  10
shrincs_block b_sg_lit_rs1_pchk   := symRun {} ((vmSgCode.drop 86).take 2)   (SG_PV 86)  10
shrincs_block b_sg_lit_rs1_call   := symRun {} ((vmSgCode.drop 88).take 1)   (SG_PV 88)  10
shrincs_block b_sg_lit_rs1_st     := symRun {} ((vmSgCode.drop 89).take 1)   (SG_PV 89)  10
shrincs_block b_sg_lit_rs2_chk    := symRun {} ((vmSgCode.drop 90).take 2)   (SG_PV 90)  10
shrincs_block b_sg_lit_rs2_call   := symRun {} ((vmSgCode.drop 92).take 1)   (SG_PV 92)  10
shrincs_block b_sg_lit_rs2_st     := symRun {} ((vmSgCode.drop 93).take 1)   (SG_PV 93)  10
shrincs_block b_sg_lit_imm_chk0   := symRun {} ((vmSgCode.drop 94).take 2)   (SG_PV 94)  10
shrincs_block b_sg_lit_imm_call   := symRun {} ((vmSgCode.drop 96).take 2)   (SG_PV 96)  10
shrincs_block b_sg_lit_imm_chk    := symRun {} ((vmSgCode.drop 98).take 2)   (SG_PV 98)  10
shrincs_block b_sg_lit_imm_s5     := symRun {} ((vmSgCode.drop 100).take 4)  (SG_PV 100) 15
shrincs_block b_sg_lit_imm_neg    := symRun {} ((vmSgCode.drop 104).take 1)  (SG_PV 104) 10
shrincs_block b_sg_lit_imm_rb     := symRun {} ((vmSgCode.drop 105).take 1)  (SG_PV 105) 10
shrincs_block b_sg_lit_scale      := symRun {} ((vmSgCode.drop 106).take 3)  (SG_PV 106) 15
shrincs_block b_sg_lit_imm_st     := symRun {} ((vmSgCode.drop 109).take 1)  (SG_PV 109) 10
shrincs_block b_sg_lit_next       := symRun {} ((vmSgCode.drop 110).take 2)  (SG_PV 110) 10
shrincs_block b_sg_rbit_chk       := symRun {} ((vmSgCode.drop 40).take 1)   (SG_PV 40)  10
shrincs_block b_sg_rbit_refill    := symRun {} ((vmSgCode.drop 42).take 2)   (SG_PV 42)  10
shrincs_block b_sg_rbit_ok        := symRun {} ((vmSgCode.drop 44).take 6)   (SG_PV 44)  15
shrincs_block b_sg_rb_init        := symRun {} ((vmSgCode.drop 50).take 2)   (SG_PV 50)  10
shrincs_block b_sg_rb_app_chk     := symRun {} ((vmSgCode.drop 51).take 1)   (SG_PV 51)  10
shrincs_block b_sg_rb_call        := symRun {} ((vmSgCode.drop 52).take 1)   (SG_PV 52)  10
shrincs_block b_sg_rb_step        := symRun {} ((vmSgCode.drop 53).take 2)   (SG_PV 53)  10
shrincs_block b_sg_rb_ret         := symRun {} ((vmSgCode.drop 55).take 1)   (SG_PV 55)  10
shrincs_block b_sg_huff_reg       := symRun {} ((vmSgCode.drop 56).take 1)   (SG_PV 56)  10
shrincs_block b_sg_huff_init      := symRun {} ((vmSgCode.drop 57).take 2)   (SG_PV 57)  10
shrincs_block b_sg_huff_call      := symRun {} ((vmSgCode.drop 59).take 1)   (SG_PV 59)  10
shrincs_block b_sg_huff_cmp       := symRun {} ((vmSgCode.drop 61).take 4)   (SG_PV 61)  10
shrincs_block b_sg_huff_hit       := symRun {} ((vmSgCode.drop 65).take 1)   (SG_PV 65)  10
shrincs_block b_sg_huff_ret1      := symRun {} ((vmSgCode.drop 67).take 4)   (SG_PV 67)  10
shrincs_block b_sg_huff_ret2      := symRun {} ((vmSgCode.drop 72).take 2)   (SG_PV 72)  10
shrincs_block b_sg_huff_ret_j     := symRun {} ((vmSgCode.drop 73).take 1)   (SG_PV 73)  10
shrincs_block b_sg_boot_done      := symRun {} ((vmSgCode.drop 113).take 2)   (SG_PV 113)  15
shrincs_block b_sg_zero_blob      := symRun {} ((vmSgCode.drop 115).take 3)   (SG_PV 115)  10
shrincs_block b_sg_boot_fin       := symRun {} ((vmSgCode.drop 118).take 2)  (SG_PV 118) 10

/-! ### Helper lemmas for `LBU`, `LB`, byte flags, and packing -/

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

private theorem setMem_getMem_ne (s : MachineState) {a b : Word} (v : Word) (hne : b ≠ a) :
    (s.setMem a v).getMem b = s.getMem b := by
  simp [MachineState.setMem, MachineState.getMem, hne]

private theorem imm_wide_branch_all (sym : Nat) (hsym : sym < 256) :
    (!BitVec.slt ((BitVec.ofNat 8 sym).signExtend 64) 0xffffffffffffffc0#64) =
      decide (¬(128 ≤ sym ∧ sym < 192)) := by
  have : sym < 256 := hsym
  interval_cases sym <;> decide

private theorem imm_s5_pos_chk (sym : Nat) (h1 : 128 ≤ sym) (h2 : sym < 192) :
    (!BitVec.slt ((BitVec.ofNat 8 sym).signExtend 64 + 96#64) 0#64) = decide (160 ≤ sym) := by
  interval_cases sym <;> decide

private theorem imm_s5_and31 (sym : Nat) (hsym : sym < 256) :
    ((BitVec.ofNat 8 sym).signExtend 64 &&& 31#64) = BitVec.ofNat 64 (sym &&& 31) := by
  interval_cases sym <;> decide

private theorem huff_ret_slt_zero (m : Nat) (hm : m < 32) :
    BitVec.slt 0#64 ((BitVec.ofNat 64 m <<< 3) + 0xfffffffffffffff8#64) = decide (2 ≤ m) := by
  interval_cases m <;> decide

private theorem signExtend_byte_and_16_eq0 (b : Byte) :
    ((b.signExtend 64 &&& 16#64) == 0#64) = decide ((b.toNat &&& 16) = 0) := by
  revert b; decide

private theorem sg_mask_s8_eq (opB flB : Byte) :
    (((opB.signExtend 64 &&& 240#64) >>> ((3#64 : Word).toNat % 64)) |||
     ((flB.signExtend 64 &&& 64#64) >>> ((1#64 : Word).toNat % 64))) =
      BitVec.ofNat 64 (((opB.toNat &&& 240) >>> 3) ||| ((flB.toNat &&& 64) >>> 1)) := by
  have h1 : ((opB.signExtend 64 &&& 240#64) >>> ((3#64 : Word).toNat % 64)) =
      BitVec.ofNat 64 ((opB.toNat &&& 240) >>> 3) := by revert opB; decide
  have h2 : ((flB.signExtend 64 &&& 64#64) >>> ((1#64 : Word).toNat % 64)) =
      BitVec.ofNat 64 ((flB.toNat &&& 64) >>> 1) := by revert flB; decide
  rw [h1, h2]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_ofNat]
  have ha : (opB.toNat &&& 240) >>> 3 < 2 ^ 64 := by
    have := Nat.and_le_right (n := opB.toNat) (m := 240); omega
  have hb : (flB.toNat &&& 64) >>> 1 < 2 ^ 64 := by
    have := Nat.and_le_right (n := flB.toNat) (m := 64); omega
  have hab : (((opB.toNat &&& 240) >>> 3) ||| ((flB.toNat &&& 64) >>> 1)) < 2 ^ 64 := by
    have h1' : (opB.toNat &&& 240) >>> 3 < 2 ^ 6 := by
      have := Nat.and_le_right (n := opB.toNat) (m := 240); omega
    have h2' : (flB.toNat &&& 64) >>> 1 < 2 ^ 6 := by
      have := Nat.and_le_right (n := flB.toNat) (m := 64); omega
    have := Nat.or_lt_two_pow h1' h2'; omega
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hab]

private theorem sg_mask_s8_lt64 (opB flB : Byte) :
    (((opB.toNat &&& 240) >>> 3) ||| ((flB.toNat &&& 64) >>> 1)) < 64 := by
  have h1 : (opB.toNat &&& 240) >>> 3 < 2 ^ 6 := by
    have := Nat.and_le_right (n := opB.toNat) (m := 240); omega
  have h2 : (flB.toNat &&& 64) >>> 1 < 2 ^ 6 := by
    have := Nat.and_le_right (n := flB.toNat) (m := 64); omega
  exact Nat.or_lt_two_pow h1 h2

private theorem huff_ret_ge2_trunc8 (m : Nat) (hm1 : 2 ≤ m) (hm2 : m < 32) :
    ((BitVec.ofNat 64 m <<< 3) + 0xfffffffffffffff8#64).truncate 8 = BitVec.ofNat 8 ((m - 1) * 8) := by
  interval_cases m <;> decide

private theorem sg_mask_s8_even (opB flB : Byte) :
    ((((opB.toNat &&& 240) >>> 3) ||| ((flB.toNat &&& 64) >>> 1)) &&& 1) = 0 := by
  have h1 : ((opB.toNat &&& 240) >>> 3) &&& 1 = 0 := by
    have hb : opB.toNat < 256 := opB.isLt; generalize opB.toNat = n at hb; interval_cases n <;> decide
  have h2 : ((flB.toNat &&& 64) >>> 1) &&& 1 = 0 := by
    have hb : flB.toNat < 256 := flB.isLt; generalize flB.toNat = n at hb; interval_cases n <;> decide
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit]
  cases i with
  | zero =>
    have hb1 : ((opB.toNat &&& 240) >>> 3).testBit 0 = false := by
      have := congrArg (fun x => Nat.testBit x 0) h1; simpa [Nat.testBit_and] using this
    have hb2 : ((flB.toNat &&& 64) >>> 1).testBit 0 = false := by
      have := congrArg (fun x => Nat.testBit x 0) h2; simpa [Nat.testBit_and] using this
    simp [hb1, hb2]
  | succ k => simp [Nat.testBit_succ]

private theorem sg_mask_s8_ne64 (s : Nat) (hs : s < 64) : (s &&& 96) ≠ 64 := by
  interval_cases s <;> decide

private theorem sg_mask_s8_m4_zero (s : Nat) (hs : s < 64) :
    (!BitVec.slt 0#64 (BitVec.ofNat 64 s &&& 96#64)) = decide ((s &&& 32) = 0) := by
  interval_cases s <;> decide

private theorem sg_mask_s8_m4_huff (s : Nat) (hs : s < 64) :
    BitVec.ult (BitVec.ofNat 64 s &&& 96#64) 64#64 = true := by
  interval_cases s <;> decide

private theorem sg_mask_s8_and14 (s : Nat) (hs : s < 64) :
    (BitVec.ofNat 64 s &&& 14#64) = BitVec.ofNat 64 (s &&& 14) := by
  interval_cases s <;> decide

private theorem signExtend_byte_and_16 (b : Byte) :
    b.signExtend 64 &&& 16#64 = BitVec.ofNat 64 ((b.toNat >>> 4 &&& 1) * 16) := by
  revert b; decide

private theorem signExtend_byte_and_64 (b : Byte) :
    b.signExtend 64 &&& 64#64 = BitVec.ofNat 64 ((b.toNat >>> 6 &&& 1) * 64) := by
  revert b; decide

private theorem signExtend_byte_truncate8 (b : Byte) :
    (b.signExtend 64).truncate 8 = b := by
  revert b; decide

private theorem op_and_neg16 (b : Byte) :
    BitVec.ofNat 64 b.toNat &&& 0xfffffffffffffff0#64 = BitVec.ofNat 64 ((b.toNat >>> 4) * 16) := by
  revert b; decide

private theorem op_and_15 (b : Byte) :
    BitVec.ofNat 64 b.toNat &&& 15#64 = BitVec.ofNat 64 (b.toNat &&& 15) := by
  revert b; decide

private theorem sg_imm_scale_shift_eq (b : Byte) :
    ((776#64 >>> ((BitVec.ofNat 64 (b.toNat &&& 14)).toNat % 64)).toNat % 64) =
      ((776 >>> (b.toNat &&& 14)) % 64) := by
  revert b; decide

private theorem sg_byte_and_14 (b : Byte) :
    (BitVec.ofNat 64 b.toNat &&& 14#64) = BitVec.ofNat 64 (b.toNat &&& 14) := by
  revert b; decide

private theorem sub_zero_neg_mod64 (w : Nat) (hw : 0 < w) (hw2 : w ≤ 32) :
    (0#64 - BitVec.ofNat 64 w).toNat % 64 = (64 - w) % 64 := by
  interval_cases w <;> decide

private theorem sg_append_bit_nat {acc bit : Nat} (hbit : bit < 2) (hacc : acc * 2 + bit < 2 ^ 64) :
    (BitVec.ofNat 64 acc <<< ((1#64 : Word).toNat % 64)) ||| BitVec.ofNat 64 bit =
      BitVec.ofNat 64 (acc * 2 + bit) := by
  have h1 : ((1#64 : Word).toNat % 64) = 1 := by decide
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : acc < 2 ^ 64), Nat.mod_eq_of_lt (by omega : bit < 2 ^ 64),
      Nat.mod_eq_of_lt hacc, Nat.shiftLeft_eq, Nat.pow_one]
  rw [Nat.mod_eq_of_lt (by omega : acc * 2 < 2 ^ 64)]
  rcases (show bit = 0 ∨ bit = 1 by omega) with rfl | rfl
  · simp
  · rw [show acc * 2 + 1 = 2 * acc + 1 by omega, show acc * 2 = 2 * acc by omega]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or]
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ k =>
      have h0 : (1 : Nat).testBit (k + 1) = false := by
        rw [Nat.testBit_succ]; simp
      rw [h0, Bool.or_false, Nat.testBit_succ, Nat.testBit_succ]
      congr 1; omega

private theorem sg_lz_bias_eq (opB flB : Byte) :
    (((opB.signExtend 64 &&& 0xfffffffffffffff0#64) <<< ((31#64 : Word).toNat % 64)) |||
      ((flB.signExtend 64 &&& 64#64) <<< ((flB.signExtend 64 ||| 5#64).toNat % 64))) =
      (((opB.signExtend 64 &&& 0xfffffffffffffff0#64) <<< 31) |||
       (BitVec.ofNat 64 (flB.toNat &&& 64) <<< ((flB.toNat ||| 5) % 64))) := by
  have h1 : ((31#64 : Word).toNat % 64) = 31 := by decide
  have h2 : ((flB.signExtend 64 &&& 64#64) <<< ((flB.signExtend 64 ||| 5#64).toNat % 64)) =
      (BitVec.ofNat 64 (flB.toNat &&& 64) <<< ((flB.toNat ||| 5) % 64)) := by revert flB; decide
  rw [h1, h2]

private theorem signExtend_byte_and_32_ne_zero (b : Byte) :
    ((b.signExtend 64 &&& 32#64) != 0#64) = decide ((b.toNat &&& 32) ≠ 0) := by
  revert b; decide

private theorem signExtend_byte_bge_zero (b : Byte) :
    (!BitVec.slt (b.signExtend 64) 0#64) = decide ((b.toNat &&& 128) = 0) := by
  have hb : b.toNat < 256 := b.isLt
  have hbeq : b = BitVec.ofNat 8 b.toNat := by apply BitVec.eq_of_toNat_eq; simp
  rw [hbeq]
  generalize b.toNat = n at hb
  interval_cases n <;> decide

private theorem signExtend_byte_and_15 (b : Byte) :
    (b.signExtend 64 &&& 15#64) = BitVec.ofNat 64 (b.toNat &&& 15) := by
  have hb : b.toNat < 256 := b.isLt
  have hbeq : b = BitVec.ofNat 8 b.toNat := by apply BitVec.eq_of_toNat_eq; simp
  rw [hbeq]
  generalize b.toNat = n at hb
  interval_cases n <;> decide

private theorem signExtend_byte_eq_ofNat (b : Byte) (h : (b.toNat &&& 128) = 0) :
    b.signExtend 64 = BitVec.ofNat 64 b.toNat := by
  have hb : b.toNat < 256 := b.isLt
  have hbeq : b = BitVec.ofNat 8 b.toNat := by apply BitVec.eq_of_toNat_eq; simp
  rw [hbeq]
  generalize b.toNat = n at hb h
  interval_cases n <;> first | decide | (simp at h)

theorem blob_addr_valid (k : Nat) (hk : k < vmSgData.length) :
    accessValid (BitVec.ofNat 64 (SG_VM_DATA_BASE + k)) 1 = true := by
  have hlen : vmSgData.length = 7008 := vmSgData_len
  apply accessValid_of_nat _ 1 _ (by omega)
  simp only [SG_VM_DATA_BASE, MEMORY_BYTES, BitVec.toNat_ofNat]; omega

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

theorem replace_bytes_word_eq_sgPackUop (w : Word) (op rd8 rs1_8 rs2_8 : Nat)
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
    sgPackUop op rd8 rs1_8 rs2_8 imm := by
  have htr : ∀ n < 256, ((BitVec.ofNat 64 n).truncate 8).zeroExtend 64 = BitVec.ofNat 64 n := by
    intro n hn; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  unfold replaceWord32 replaceByte sgPackUop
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
    ∀ n < 256, ∀ mask ∈ [1, 2, 4, 8, 14, 16, 32, 64, 96, 128],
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
    ∀ n < 256, ∀ mask ∈ [1, 2, 4, 8, 14, 16, 32, 64, 96, 128],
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

theorem uops_slot_ne_outside (idx : Nat) (hi : idx < SG_N_UOPS) {a : Word}
    (ha : a.toNat < VM_LO ∨ 0xfd87a8 ≤ a.toNat) :
    a ≠ SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
  intro h; subst h
  simp only [SG_VM_UOPS, VM_LO, SG_N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at ha hi; omega

theorem uops_slot_ne_blob (idx : Nat) (hi : idx < SG_N_UOPS) (k : Nat) (hk : k < vmSgData.length) :
    alignToDword (BitVec.ofNat 64 (SG_VM_DATA_BASE + k)) ≠ SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
  intro h
  have hlen : vmSgData.length = 7008 := vmSgData_len
  have h1 := alignToDword_toNat (BitVec.ofNat 64 (SG_VM_DATA_BASE + k))
  have h2 := congrArg BitVec.toNat h
  simp only [SG_VM_DATA_BASE, SG_VM_UOPS, SG_N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at h1 h2 hi
  omega

theorem uops_slot_ne_earlier (idx i : Nat) (hi : i < idx) (hlt : idx < SG_N_UOPS) :
    SG_VM_UOPS + BitVec.ofNat 64 (8 * i) ≠ SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
  intro h
  have hto := congrArg BitVec.toNat h
  simp only [SG_VM_UOPS, SG_N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto hlt
  omega

theorem uops_slot_ne_later (idx i : Nat) (hi : idx < i) (hlt : i < SG_N_UOPS) :
    SG_VM_UOPS + BitVec.ofNat 64 (8 * i) ≠ SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
  intro h
  have hto := congrArg BitVec.toNat h
  simp only [SG_VM_UOPS, SG_N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto hlt
  omega

/-! ### Boot unpacker invariants -/

def SgBlobAt (h : MachineState) : Prop :=
  ∀ k (hk : k < vmSgData.length), h.getByte (BitVec.ofNat 64 (SG_VM_DATA_BASE + k)) = vmSgData[k]'hk

theorem SgBlobAt.of_mem_eq {h h' : MachineState} (hb : SgBlobAt h)
    (hm : ∀ a, h'.getMem a = h.getMem a) : SgBlobAt h' := fun k hk => by
  simp only [MachineState.getByte, hm]; exact hb k hk

theorem SgBlobAt.of_set_uop {h h' : MachineState} {idx : Nat} (hb : SgBlobAt h) (hi : idx < SG_N_UOPS)
    (hm : ∀ a, a ≠ SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) → h'.getMem a = h.getMem a) : SgBlobAt h' :=
  fun k hk => by
    simp only [MachineState.getByte]
    rw [hm _ (uops_slot_ne_blob idx hi k hk)]
    exact hb k hk

structure SgBitStAt (h : MachineState) (st : SgBitSt) (lz : Nat := 0) : Prop where
  a2    : h.getReg .x12 = BitVec.ofNat 64 lz
  posLe : st.pos ≤ vmSgData.length
  bsEq  : st.rem = vmSgData.drop st.pos
  bufLt : st.buf < 256
  remLe : st.cnt ≤ 8
  s2    : h.getReg .x18 = BitVec.ofNat 64 (SG_VM_DATA_BASE + st.pos)
  s3    : h.getReg .x19 = BitVec.ofNat 64 st.buf
  s4    : h.getReg .x20 = BitVec.ofNat 64 st.cnt

def SgRbitPreserved (h h' : MachineState) : Prop :=
  ∀ r : Reg, r ≠ .x5 → r ≠ .x11 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → h'.getReg r = h.getReg r

def SgBootRegsPreserved (h h' : MachineState) : Prop :=
  h'.getReg .x2 = h.getReg .x2 ∧
  h'.getReg .x8 = h.getReg .x8 ∧
  h'.getReg .x9 = h.getReg .x9 ∧
  (h'.getReg .x16 = h.getReg .x16 ∧ h'.getReg .x22 = h.getReg .x22) ∧
  h'.getReg .x24 = h.getReg .x24 ∧
  h'.getReg .x25 = h.getReg .x25

theorem SgBootRegsPreserved.trans {a b c : MachineState}
    (h1 : SgBootRegsPreserved a b) (h2 : SgBootRegsPreserved b c) : SgBootRegsPreserved a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
   ⟨h2.2.2.2.1.1.trans h1.2.2.2.1.1, h2.2.2.2.1.2.trans h1.2.2.2.1.2⟩,
   h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.trans h1.2.2.2.2.2⟩

def optWordVal : Option Word → Word
  | some w => w
  | none => 0#64

structure SgBootInv (h h0 : MachineState) (acc : List (Option Word)) (st : SgBitSt) (lastD : Nat := 0) (lz : Nat := 0) : Prop where
  lenLe : acc.length ≤ SG_N_UOPS
  sp    : h.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE
  s0    : h.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length)
  s1    : h.getReg .x9 = 0xfd87a8#64
  s6    : h.getReg .x22 = BitVec.ofNat 64 (8 * lastD)
  lastDLt : lastD < 2 ^ 15
  bs    : SgBitStAt h st lz
  blob  : SgBlobAt h
  uops  : ∀ i < acc.length, h.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * i)) = optWordVal (acc.reverse.getD i none)
  zeroTail : ∀ i, acc.length ≤ i → i < SG_N_UOPS → h.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * i)) = 0#64
  pre0  : h.getMem 0xfcfff8#64 = 0#64
  outM  : ∀ a : Word, (a.toNat < VM_LO ∨ 0xfd87a8 ≤ a.toNat) → h.getMem a = h0.getMem a

/-! ### 1. `read_bit` (`SG_PV 32 .. SG_PV 45`): shifts next bit into `x11`, returns via `x28` -/

theorem step_read_bit {h : MachineState} {st st' : SgBitSt} {bit : Nat} {retpc : Word}
    (hblob : SgBlobAt h) (hbs : SgBitStAt h st)
    (hcall : sgReadBit st = some (bit, st'))
    (hpc : h.pc = SG_PC_READ_BIT)
    (ht3 : h.getReg .x28 = retpc)
    (hret : (retpc &&& 0xfffffffffffffffe#64) = retpc) :
    ∃ h' k, k ≤ 10 ∧ Steps emuSignImage h k k h' ∧
      h'.pc = retpc ∧
      h'.getReg .x5 = BitVec.ofNat 64 bit ∧
      h'.getReg .x11 = ((h.getReg .x11 <<< 1) ||| BitVec.ofNat 64 bit) ∧
      bit < 2 ∧
      SgBitStAt h' st' ∧ SgRbitPreserved h h' ∧ (∀ a, h'.getMem a = h.getMem a) := by
  have st_chk := sgVmBlk b_sg_rbit_chk (by decide) h hpc trivial
  set h1 := b_sg_rbit_chk.res.toState h
  unfold sgReadBit at hcall
  by_cases hrem0 : st.cnt = 0
  · simp only [hrem0, ↓reduceIte] at hcall
    cases hbytes : st.rem with
    | nil => rw [hbytes] at hcall; cases hcall
    | cons b bs =>
      rw [hbytes] at hcall
      simp only [Option.some.injEq, Prod.mk.injEq] at hcall
      obtain ⟨rfl, rfl⟩ := hcall
      have hpos_lt : st.pos < vmSgData.length := by
        have hlen := congrArg List.length (hbs.bsEq.symm.trans hbytes)
        simp only [List.length_drop, List.length_cons] at hlen; omega
      have hb_eq : b = vmSgData[st.pos]'hpos_lt := by
        have h0 := congrArg (fun l => l[0]?) (hbs.bsEq.symm.trans hbytes)
        simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hpos_lt,
          List.getElem?_cons_zero, Option.some.injEq] at h0
        exact h0.symm
      have hbs_eq : bs = vmSgData.drop (st.pos + 1) := by
        have htl := congrArg List.tail (hbs.bsEq.symm.trans hbytes)
        simp only [List.tail_cons] at htl
        have hdrop : ∀ (l : List Byte) (n : Nat), (l.drop n).tail = l.drop (n + 1) := by
          intro l n; induction n generalizing l with
          | zero => cases l <;> rfl
          | succ n ih => cases l with | nil => rfl | cons _ t => exact ih t
        rw [hdrop] at htl; exact htl.symm
      have h1_pc : h1.pc = SG_PV 41 := by
        simp only [h1, Result.toState_pc, b_sg_rbit_chk.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [hbs.s4, hrem0]; decide
      have hf_lbu : fetch emuSignImage h1 = some (.base (.LBU .x19 .x18 0#12)) := by
        rw [sgVm_fetch_word 41 0x00094983#32 (by decide) h1 h1_pc]; rfl
      have h1_s2 : h1.getReg .x18 = BitVec.ofNat 64 (SG_VM_DATA_BASE + st.pos) := hbs.s2
      have hv_lbu : accessValid (h1.getReg .x18 + signExtend12 0#12) 1 = true := by
        rw [h1_s2, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
        exact blob_addr_valid st.pos hpos_lt
      have st_lbu := sg_Steps_of_lbu hf_lbu hv_lbu
      set h2 := (h1.setReg .x19 ((h1.getByte (h1.getReg .x18 + signExtend12 0#12)).zeroExtend 64)).setPC (h1.pc + 4#64)
      have h2_pc : h2.pc = SG_PV 42 := by
        change h1.pc + 4#64 = SG_PV 42; rw [h1_pc]; decide
      have h2_s3 : h2.getReg .x19 = BitVec.ofNat 64 b.toNat := by
        have hg : h2.getReg .x19 = (h1.getByte (h1.getReg .x18 + signExtend12 0#12)).zeroExtend 64 := by
          simp [h2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq]
        rw [hg, h1_s2, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
        have hgetb : h1.getByte (BitVec.ofNat 64 (SG_VM_DATA_BASE + st.pos)) = b := by
          rw [hb_eq]; exact (hblob.of_mem_eq (h' := h1) (fun _ => rfl)) st.pos hpos_lt
        rw [hgetb]; apply BitVec.eq_of_toNat_eq
        simp [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
      have st_ref := sgVmBlk b_sg_rbit_refill (by decide) h2 h2_pc trivial
      set h3 := b_sg_rbit_refill.res.toState h2
      have h3_pc : h3.pc = SG_PV 44 := rfl
      have st_ok := sgVmBlk b_sg_rbit_ok (by decide) h3 h3_pc trivial
      set h4 := b_sg_rbit_ok.res.toState h3
      have hb_lt : b.toNat < 256 := b.isLt
      have h3_s2 : h3.getReg .x18 = BitVec.ofNat 64 (SG_VM_DATA_BASE + (st.pos + 1)) := by
        change h2.getReg .x18 + 1#64 = _
        have h2_s2 : h2.getReg .x18 = BitVec.ofNat 64 (SG_VM_DATA_BASE + st.pos) := by
          simpa [h2, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h1_s2
        rw [h2_s2]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE]
        rw [vmSgData_len] at hpos_lt; omega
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
          (by dsimp only [b_sg_rbit_chk.res, b_sg_rbit_refill.res, b_sg_rbit_ok.res])
          (by dsimp only [b_sg_rbit_chk.res, b_sg_rbit_refill.res, b_sg_rbit_ok.res]),
        ?_, ?_, ?_, by omega,
        { posLe := by dsimp only; omega, bsEq := hbs_eq, bufLt := by dsimp only; omega, remLe := by dsimp only; decide,
          s2 := h3_s2,
          s3 := by change (h3.getReg .x19 >>> ((1#64 : Word).toNat % 64)) = _; rw [h3_s3, hshr1],
          a2 := hbs.a2, s4 := by change h3.getReg .x20 + 0xffffffffffffffff#64 = 7#64; rw [h3_s4]; decide },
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
    have hrem_nz : (BitVec.ofNat 64 st.cnt != 0#64) = true :=
      bv_ofNat_bne_zero hrem0 (by have := hbs.remLe; omega)
    have h1_pc : h1.pc = SG_PV 44 := by
      simp only [h1, Result.toState_pc, b_sg_rbit_chk.res, E.eval, BinOp.eval, CmpOp.eval]
      simp only [hbs.s4, hrem_nz]; decide
    have st_ok := sgVmBlk b_sg_rbit_ok (by decide) h1 h1_pc trivial
    set h4 := b_sg_rbit_ok.res.toState h1
    have hand1 : (BitVec.ofNat 64 st.buf &&& 1#64) = BitVec.ofNat 64 (st.buf % 2) :=
      byte_and_1 st.buf hbs.bufLt
    have hshr1 : (BitVec.ofNat 64 st.buf >>> ((1#64 : Word).toNat % 64)) = BitVec.ofNat 64 (st.buf / 2) := by
      have := hbs.bufLt; have : ((1#64 : Word).toNat % 64) = 1 := by decide
      rw [this]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]; omega
    have hsub1 : BitVec.ofNat 64 st.cnt + 0xffffffffffffffff#64 = BitVec.ofNat 64 (st.cnt - 1) := by
      have := hbs.remLe; interval_cases st.cnt <;> first | exact absurd rfl hrem0 | decide
    refine ⟨h4, 7, by decide,
      Steps.of_eq (st_chk.trans st_ok)
        (by dsimp only [b_sg_rbit_chk.res, b_sg_rbit_ok.res])
        (by dsimp only [b_sg_rbit_chk.res, b_sg_rbit_ok.res]),
      ?_, ?_, ?_, by omega,
      { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := by dsimp only; have := hbs.bufLt; omega,
        remLe := by dsimp only; have := hbs.remLe; omega,
        s2 := hbs.s2,
        s3 := by change (h.getReg .x19 >>> ((1#64 : Word).toNat % 64)) = _; rw [hbs.s3, hshr1],
        a2 := hbs.a2, s4 := by change h.getReg .x20 + 0xffffffffffffffff#64 = _; rw [hbs.s4, hsub1] },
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

/-! ### 2. `read_bits` (`SG_PV 43 .. SG_PV 50`): count in `x10` (`k ≥ 1`), result in `x10` -/

theorem sgReadBitsAux_lt : ∀ k acc st val st',
    sgReadBitsAux k acc st = some (val, st') → val < (acc + 1) * 2 ^ k := by
  intro k
  induction k with
  | zero => intro acc st val st' h; simp [sgReadBitsAux] at h; omega
  | succ k ih =>
    intro acc st val st' h
    unfold sgReadBitsAux at h
    cases hr : sgReadBit st with
    | none => rw [hr] at h; cases h
    | some p =>
      rcases p with ⟨bit, st1⟩
      rw [hr] at h; simp only [Bind.bind, Option.bind_some] at h
      have hbit : bit < 2 := by
        unfold sgReadBit at hr
        by_cases h0 : st.cnt = 0
        · simp only [h0, ↓reduceIte] at hr
          cases hb : st.rem with
          | nil => rw [hb] at hr; cases hr
          | cons b bs => rw [hb] at hr; simp only [Option.some.injEq, Prod.mk.injEq] at hr; omega
        · simp only [h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hr; omega
      have hlt := ih (acc * 2 + bit) st1 val st' h
      have hpow : (acc * 2 + bit + 1) * 2 ^ k ≤ (acc + 1) * 2 ^ (k + 1) := by
        rw [Nat.pow_succ]; nlinarith
      omega

theorem step_read_bits_aux :
    ∀ k (_hk : 0 < k) (_hklt : k < 64) (acc : Nat) (_hacc : acc < 2 ^ (64 - k))
      {h : MachineState} {st st' : SgBitSt} {val : Nat},
      SgBlobAt h → SgBitStAt h st →
      sgReadBitsAux k acc st = some (val, st') →
      h.pc = SG_PV 52 →
      h.getReg .x17 = BitVec.ofNat 64 k →
      h.getReg .x11 = BitVec.ofNat 64 acc →
      ∃ h' steps, steps ≤ 13 * k ∧ Steps emuSignImage h steps steps h' ∧
        h'.pc = SG_PV 55 ∧
        h'.getReg .x11 = BitVec.ofNat 64 val ∧
        h'.getReg .x10 = h.getReg .x10 ∧
        h'.getReg .x1 = h.getReg .x1 ∧
        val < (acc + 1) * 2 ^ k ∧
        SgBitStAt h' st' ∧ SgBootRegsPreserved h h' ∧ (∀ a, h'.getMem a = h.getMem a) := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ hklt acc hacc h st st' val hblob hbs hcall hpc ha7 ha1
    unfold sgReadBitsAux at hcall
    cases hrb : sgReadBit st with
    | none => rw [hrb] at hcall; cases hcall
    | some p =>
      rcases p with ⟨bit, st1⟩
      rw [hrb] at hcall; simp only [Bind.bind, Option.bind_some] at hcall
      have st_call := sgVmBlk b_sg_rb_call (by decide) h hpc trivial
      set h1 := b_sg_rb_call.res.toState h
      have h1_bs : SgBitStAt h1 st :=
        { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := hbs.bufLt, remLe := hbs.remLe,
          s2 := hbs.s2, s3 := hbs.s3, s4 := hbs.s4, a2 := hbs.a2 }
      obtain ⟨h2, krb, hkrb, st_rb, h2_pc, _, h2_a1_raw, hbit, h2_bs, h2_pres, h2_mem⟩ :=
        step_read_bit (retpc := SG_PV 53) (hblob.of_mem_eq (h' := h1) (fun _ => rfl)) h1_bs hrb rfl rfl (by decide)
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
        exact sg_append_bit_nat hbit hacc_lt
      have h2_a7 : h2.getReg .x17 = BitVec.ofNat 64 (k + 1) :=
        (h2_pres .x17 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha7
      have h2_a0 : h2.getReg .x10 = h.getReg .x10 :=
        h2_pres .x10 (by decide) (by decide) (by decide) (by decide) (by decide)
      have st_step := sgVmBlk b_sg_rb_step (by decide) h2 h2_pc trivial
      set h3 := b_sg_rb_step.res.toState h2
      have h3_a7 : h3.getReg .x17 = BitVec.ofNat 64 k := by
        change h2.getReg .x17 + 0xffffffffffffffff#64 = _
        rw [h2_a7, bv_succ_add_neg1]
      have h3_a1 : h3.getReg .x11 = BitVec.ofNat 64 (acc * 2 + bit) := h2_a1
      have h3_a0 : h3.getReg .x10 = h.getReg .x10 := h2_a0
      have h3_ra : h3.getReg .x1 = h.getReg .x1 :=
        h2_pres .x1 (by decide) (by decide) (by decide) (by decide) (by decide)
      have h3_boot : SgBootRegsPreserved h h3 :=
        ⟨h2_pres .x2 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x8 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x9 (by decide) (by decide) (by decide) (by decide) (by decide),
         ⟨h2_pres .x16 (by decide) (by decide) (by decide) (by decide) (by decide),
          h2_pres .x22 (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
         h2_pres .x24 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x25 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
      have h3_bs : SgBitStAt h3 st1 :=
        { posLe := h2_bs.posLe, bsEq := h2_bs.bsEq, bufLt := h2_bs.bufLt, remLe := h2_bs.remLe,
          s2 := h2_bs.s2, s3 := h2_bs.s3, s4 := h2_bs.s4, a2 := h2_bs.a2 }
      have h3_mem : ∀ a, h3.getMem a = h.getMem a := h2_mem
      have h3_blob : SgBlobAt h3 := hblob.of_mem_eq h3_mem
      by_cases hk0 : k = 0
      · subst hk0
        simp only [sgReadBitsAux, Option.some.injEq, Prod.mk.injEq] at hcall
        obtain ⟨rfl, rfl⟩ := hcall
        have h3_pc : h3.pc = SG_PV 55 := by
          simp only [h3, Result.toState_pc, b_sg_rb_step.res, E.eval, BinOp.eval, CmpOp.eval]
          simp only [show h2.getReg .x17 + 0xffffffffffffffff#64 = 0#64 from h3_a7]; decide
        exact ⟨h3, 1 + krb + 2, by omega,
          Steps.of_eq ((st_call.trans st_rb).trans st_step)
            (by dsimp only [b_sg_rb_call.res, b_sg_rb_step.res])
            (by dsimp only [b_sg_rb_call.res, b_sg_rb_step.res]),
          h3_pc, h3_a1, h3_a0, h3_ra, by omega, h3_bs, h3_boot, h3_mem⟩
      · have hnz : (BitVec.ofNat 64 k != 0#64) = true := bv_ofNat_bne_zero hk0 (by omega)
        have h3_pc : h3.pc = SG_PV 52 := by
          simp only [h3, Result.toState_pc, b_sg_rb_step.res, E.eval, BinOp.eval, CmpOp.eval]
          simp only [show h2.getReg .x17 + 0xffffffffffffffff#64 = BitVec.ofNat 64 k from h3_a7, hnz]; decide
        have hacc' : acc * 2 + bit < 2 ^ (64 - k) := by
          have hpow : 2 ^ (64 - k) = 2 ^ (64 - (k + 1)) * 2 := by
            rw [show 64 - k = (64 - (k + 1)) + 1 by omega, Nat.pow_succ]
          omega
        obtain ⟨h4, ktail, hktail, st_tail, h4_pc, h4_a1, h4_a0, h4_ra, hval_lt, h4_bs, h4_boot, h4_mem⟩ :=
          ih (by omega) (by omega) (acc * 2 + bit) hacc' h3_blob h3_bs hcall h3_pc h3_a7 h3_a1
        have hval_lt' : val < (acc + 1) * 2 ^ (k + 1) := by
          have hpow : (acc * 2 + bit + 1) * 2 ^ k ≤ (acc + 1) * 2 ^ (k + 1) := by
            rw [Nat.pow_succ]; nlinarith
          omega
        exact ⟨h4, 1 + krb + 2 + ktail, by omega,
          Steps.of_eq (((st_call.trans st_rb).trans st_step).trans st_tail)
            (by dsimp only [b_sg_rb_call.res, b_sg_rb_step.res])
            (by dsimp only [b_sg_rb_call.res, b_sg_rb_step.res]),
          h4_pc, h4_a1, h4_a0.trans h3_a0, h4_ra.trans h3_ra, hval_lt', h4_bs,
          h3_boot.trans h4_boot, fun a => (h4_mem a).trans (h3_mem a)⟩

theorem step_read_bits {h : MachineState} {k val : Nat} {st st' : SgBitSt} {retpc : Word}
    (hklt : k < 64)
    (hblob : SgBlobAt h) (hbs : SgBitStAt h st)
    (hcall : sgReadBits k st = some (val, st'))
    (hpc : h.pc = SG_PC_READ_BITS)
    (ha7 : h.getReg .x17 = BitVec.ofNat 64 k)
    (hra : h.getReg .x1 = retpc)
    (hret : (retpc &&& 0xfffffffffffffffe#64) = retpc) :
    ∃ h' steps, steps ≤ 13 * k + 3 ∧ Steps emuSignImage h steps steps h' ∧
      h'.pc = retpc ∧
      h'.getReg .x11 = BitVec.ofNat 64 val ∧
      h'.getReg .x10 = h.getReg .x10 ∧
      val < 2 ^ k ∧
      SgBitStAt h' st' ∧ SgBootRegsPreserved h h' ∧ (∀ a, h'.getMem a = h.getMem a) := by
  have st_init := sgVmBlk b_sg_rb_init (by decide) h hpc trivial
  set h1 := b_sg_rb_init.res.toState h
  have h1_bs : SgBitStAt h1 st :=
    { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := hbs.bufLt, remLe := hbs.remLe,
      s2 := hbs.s2, s3 := hbs.s3, s4 := hbs.s4, a2 := hbs.a2 }
  by_cases hk0 : 0 < k
  · have h1_pc : h1.pc = SG_PV 52 := by
      have hn : (BitVec.ofNat 64 k == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro heq
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at this; omega
      simp only [h1, Result.toState_pc, b_sg_rb_init.res, E.eval, CmpOp.eval, ha7, hn]
      decide
    have h0_lt : 0 < 2 ^ (64 - k) := Nat.two_pow_pos _
    obtain ⟨h2, kloop, hkloop, st_lp, h2_pc, h2_a1, h2_a0, h2_ra, hval_lt, h2_bs, h2_boot, h2_mem⟩ :=
      step_read_bits_aux k hk0 hklt 0 h0_lt (hblob.of_mem_eq (h' := h1) (fun _ => rfl)) h1_bs hcall h1_pc ha7 rfl
    have st_ret := sgVmBlk b_sg_rb_ret (by decide) h2 h2_pc trivial
    set h3 := b_sg_rb_ret.res.toState h2
    refine ⟨h3, 2 + kloop + 1, by omega,
      Steps.of_eq ((st_init.trans st_lp).trans st_ret)
        (by dsimp only [b_sg_rb_init.res, b_sg_rb_ret.res])
        (by dsimp only [b_sg_rb_init.res, b_sg_rb_ret.res]),
      ?_, ?_, h2_a0, by simpa using hval_lt,
      { posLe := h2_bs.posLe, bsEq := h2_bs.bsEq, bufLt := h2_bs.bufLt, remLe := h2_bs.remLe,
        s2 := h2_bs.s2, s3 := h2_bs.s3, s4 := h2_bs.s4, a2 := h2_bs.a2 },
      h2_boot, h2_mem⟩
    · change (h2.getReg .x1 &&& 0xfffffffffffffffe#64) = retpc
      have h1_ra : h1.getReg .x1 = retpc := hra
      rw [h2_ra, h1_ra]; exact hret
    · exact h2_a1
  · have hk : k = 0 := by omega
    subst k
    change some (0, st) = some (val, st') at hcall
    cases hcall
    have h1_pc : h1.pc = SG_PV 55 := by
      simp only [h1, Result.toState_pc, b_sg_rb_init.res, E.eval, CmpOp.eval, ha7]
      decide
    have st_ret := sgVmBlk b_sg_rb_ret (by decide) h1 h1_pc trivial
    set h2 := b_sg_rb_ret.res.toState h1
    refine ⟨h2, 3, by decide, st_init.trans st_ret, ?_, rfl, rfl, by decide, ?_, ?_, fun _ => rfl⟩
    · change (h.getReg .x1 &&& 0xfffffffffffffffe#64) = retpc
      rw [hra]; exact hret
    · exact { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := hbs.bufLt, remLe := hbs.remLe,
              s2 := hbs.s2, s3 := hbs.s3, s4 := hbs.s4, a2 := hbs.a2 }
    · exact ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩

theorem step_read_bits_word_aux :
    ∀ k (_hk : 0 < k) (_hklt : k < 64) (acc : Word)
      {h : MachineState} {st st' : SgBitSt} {val : Word},
      SgBlobAt h → SgBitStAt h st →
      sgReadBitsWord k acc st = some (val, st') →
      h.pc = SG_PV 52 →
      h.getReg .x17 = BitVec.ofNat 64 k →
      h.getReg .x11 = acc →
      ∃ h' steps, steps ≤ 13 * k ∧ Steps emuSignImage h steps steps h' ∧
        h'.pc = SG_PV 55 ∧
        h'.getReg .x11 = val ∧
        h'.getReg .x1 = h.getReg .x1 ∧
        SgBitStAt h' st' ∧ SgBootRegsPreserved h h' ∧ (∀ a, h'.getMem a = h.getMem a) := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ hklt acc h st st' val hblob hbs hcall hpc ha7 ha1
    unfold sgReadBitsWord at hcall
    cases hrb : sgReadBit st with
    | none => rw [hrb] at hcall; cases hcall
    | some p =>
      rcases p with ⟨bit, st1⟩
      rw [hrb] at hcall; simp only [Bind.bind, Option.bind_some] at hcall
      have st_call := sgVmBlk b_sg_rb_call (by decide) h hpc trivial
      set h1 := b_sg_rb_call.res.toState h
      have h1_bs : SgBitStAt h1 st :=
        { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := hbs.bufLt, remLe := hbs.remLe,
          s2 := hbs.s2, s3 := hbs.s3, s4 := hbs.s4, a2 := hbs.a2 }
      obtain ⟨h2, krb, hkrb, st_rb, h2_pc, _, h2_a1_raw, hbit, h2_bs, h2_pres, h2_mem⟩ :=
        step_read_bit (retpc := SG_PV 53) (hblob.of_mem_eq (h' := h1) (fun _ => rfl)) h1_bs hrb rfl rfl (by decide)
      have h2_a1 : h2.getReg .x11 = ((acc <<< 1) ||| BitVec.ofNat 64 bit) := by
        rw [h2_a1_raw]; change ((h.getReg .x11 <<< 1) ||| BitVec.ofNat 64 bit) = _; rw [ha1]
      have h2_a7 : h2.getReg .x17 = BitVec.ofNat 64 (k + 1) :=
        (h2_pres .x17 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha7
      have st_step := sgVmBlk b_sg_rb_step (by decide) h2 h2_pc trivial
      set h3 := b_sg_rb_step.res.toState h2
      have h3_a7 : h3.getReg .x17 = BitVec.ofNat 64 k := by
        change h2.getReg .x17 + 0xffffffffffffffff#64 = _
        rw [h2_a7, bv_succ_add_neg1]
      have h3_a1 : h3.getReg .x11 = ((acc <<< 1) ||| BitVec.ofNat 64 bit) := h2_a1
      have h3_ra : h3.getReg .x1 = h.getReg .x1 :=
        h2_pres .x1 (by decide) (by decide) (by decide) (by decide) (by decide)
      have h3_boot : SgBootRegsPreserved h h3 :=
        ⟨h2_pres .x2 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x8 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x9 (by decide) (by decide) (by decide) (by decide) (by decide),
         ⟨h2_pres .x16 (by decide) (by decide) (by decide) (by decide) (by decide),
          h2_pres .x22 (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
         h2_pres .x24 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x25 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
      have h3_bs : SgBitStAt h3 st1 :=
        { posLe := h2_bs.posLe, bsEq := h2_bs.bsEq, bufLt := h2_bs.bufLt, remLe := h2_bs.remLe,
          s2 := h2_bs.s2, s3 := h2_bs.s3, s4 := h2_bs.s4, a2 := h2_bs.a2 }
      have h3_mem : ∀ a, h3.getMem a = h.getMem a := h2_mem
      have h3_blob : SgBlobAt h3 := hblob.of_mem_eq h3_mem
      by_cases hk0 : k = 0
      · subst hk0
        simp only [sgReadBitsWord, Option.some.injEq, Prod.mk.injEq] at hcall
        obtain ⟨rfl, rfl⟩ := hcall
        have h3_pc : h3.pc = SG_PV 55 := by
          simp only [h3, Result.toState_pc, b_sg_rb_step.res, E.eval, BinOp.eval, CmpOp.eval]
          simp only [show h2.getReg .x17 + 0xffffffffffffffff#64 = 0#64 from h3_a7]; decide
        exact ⟨h3, 1 + krb + 2, by omega,
          Steps.of_eq ((st_call.trans st_rb).trans st_step)
            (by dsimp only [b_sg_rb_call.res, b_sg_rb_step.res])
            (by dsimp only [b_sg_rb_call.res, b_sg_rb_step.res]),
          h3_pc, h3_a1, h3_ra, h3_bs, h3_boot, h3_mem⟩
      · have hnz : (BitVec.ofNat 64 k != 0#64) = true := bv_ofNat_bne_zero hk0 (by omega)
        have h3_pc : h3.pc = SG_PV 52 := by
          simp only [h3, Result.toState_pc, b_sg_rb_step.res, E.eval, BinOp.eval, CmpOp.eval]
          simp only [show h2.getReg .x17 + 0xffffffffffffffff#64 = BitVec.ofNat 64 k from h3_a7, hnz]; decide
        obtain ⟨h4, ktail, hktail, st_tail, h4_pc, h4_a1, h4_ra, h4_bs, h4_boot, h4_mem⟩ :=
          ih (by omega) (by omega) ((acc <<< 1) ||| BitVec.ofNat 64 bit) h3_blob h3_bs hcall h3_pc h3_a7 h3_a1
        exact ⟨h4, 1 + krb + 2 + ktail, by omega,
          Steps.of_eq (((st_call.trans st_rb).trans st_step).trans st_tail)
            (by dsimp only [b_sg_rb_call.res, b_sg_rb_step.res])
            (by dsimp only [b_sg_rb_call.res, b_sg_rb_step.res]),
          h4_pc, h4_a1, h4_ra.trans h3_ra, h4_bs,
          h3_boot.trans h4_boot, fun a => (h4_mem a).trans (h3_mem a)⟩

theorem step_read_bits_app {h : MachineState} {k : Nat} {acc val : Word} {st st' : SgBitSt} {retpc : Word}
    (hklt : k < 64)
    (hblob : SgBlobAt h) (hbs : SgBitStAt h st)
    (hcall : sgReadBitsWord k acc st = some (val, st'))
    (hpc : h.pc = SG_PV 51)
    (ha7 : h.getReg .x17 = BitVec.ofNat 64 k)
    (ha1 : h.getReg .x11 = acc)
    (hra : h.getReg .x1 = retpc)
    (hret : (retpc &&& 0xfffffffffffffffe#64) = retpc) :
    ∃ h' steps, steps ≤ 13 * k + 2 ∧ Steps emuSignImage h steps steps h' ∧
      h'.pc = retpc ∧
      h'.getReg .x11 = val ∧
      SgBitStAt h' st' ∧ SgBootRegsPreserved h h' ∧ (∀ a, h'.getMem a = h.getMem a) := by
  have st_chk := sgVmBlk b_sg_rb_app_chk (by decide) h hpc trivial
  set h1 := b_sg_rb_app_chk.res.toState h
  have h1_bs : SgBitStAt h1 st :=
    { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := hbs.bufLt, remLe := hbs.remLe,
      s2 := hbs.s2, s3 := hbs.s3, s4 := hbs.s4, a2 := hbs.a2 }
  by_cases hk0 : 0 < k
  · have h1_pc : h1.pc = SG_PV 52 := by
      have hn : (BitVec.ofNat 64 k == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro heq
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at this; omega
      simp only [h1, Result.toState_pc, b_sg_rb_app_chk.res, E.eval, CmpOp.eval, ha7, hn]
      decide
    obtain ⟨h2, kloop, hkloop, st_lp, h2_pc, h2_a1, h2_ra, h2_bs, h2_boot, h2_mem⟩ :=
      step_read_bits_word_aux k hk0 hklt acc (hblob.of_mem_eq (h' := h1) (fun _ => rfl)) h1_bs hcall h1_pc ha7 ha1
    have st_ret := sgVmBlk b_sg_rb_ret (by decide) h2 h2_pc trivial
    set h3 := b_sg_rb_ret.res.toState h2
    refine ⟨h3, 1 + kloop + 1, by omega,
      Steps.of_eq ((st_chk.trans st_lp).trans st_ret)
        (by dsimp only [b_sg_rb_app_chk.res, b_sg_rb_ret.res])
        (by dsimp only [b_sg_rb_app_chk.res, b_sg_rb_ret.res]),
      ?_, h2_a1,
      { posLe := h2_bs.posLe, bsEq := h2_bs.bsEq, bufLt := h2_bs.bufLt, remLe := h2_bs.remLe,
        s2 := h2_bs.s2, s3 := h2_bs.s3, s4 := h2_bs.s4, a2 := h2_bs.a2 },
      h2_boot, h2_mem⟩
    change (h2.getReg .x1 &&& 0xfffffffffffffffe#64) = retpc
    have h1_ra : h1.getReg .x1 = retpc := hra
    rw [h2_ra, h1_ra]; exact hret
  · have hk : k = 0 := by omega
    subst k
    simp only [sgReadBitsWord, Option.some.injEq, Prod.mk.injEq] at hcall
    obtain ⟨rfl, rfl⟩ := hcall
    have h1_pc : h1.pc = SG_PV 55 := by
      simp only [h1, Result.toState_pc, b_sg_rb_app_chk.res, E.eval, CmpOp.eval, ha7]; decide
    have st_ret := sgVmBlk b_sg_rb_ret (by decide) h1 h1_pc trivial
    set h2 := b_sg_rb_ret.res.toState h1
    refine ⟨h2, 2, by decide, st_chk.trans st_ret, ?_, ha1, ?_, ?_, fun _ => rfl⟩
    · change (h.getReg .x1 &&& 0xfffffffffffffffe#64) = retpc; rw [hra]; exact hret
    · exact { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := hbs.bufLt, remLe := hbs.remLe,
              s2 := hbs.s2, s3 := hbs.s3, s4 := hbs.s4, a2 := hbs.a2 }
    · exact ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩

/-! ### 3. `huff_dec` (`SG_PV 52 .. SG_PV 104`) & `huff_reg` (`SG_PV 51`) -/

private def sumBytes : List Byte → Nat
  | [] => 0
  | b :: bs => b.toNat + sumBytes bs

private def sgHuffDecMode (ordOnly : Bool) (tbl : List Byte) (st : SgBitSt) : Option (Nat × SgBitSt) :=
  sgHuffDecAux ordOnly (tbl.drop SG_MAX_HLEN) (tbl.take SG_MAX_HLEN) 0 0 st

private theorem shl3_trunc8_eq_zero_iff_and31 (w : Word) :
    ((w <<< 3).truncate 8 == 0#8) = ((w &&& 31#64) == 0#64) := by
  have h5 : ∀ n < 32, (((BitVec.ofNat 64 n <<< 3).truncate 8) == 0#8) = (n == 0) := by decide
  have h1 : (w <<< 3).truncate 8 = (((w &&& 31#64) <<< 3).truncate 8) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_and, hi, decide_true, Bool.true_and]
    by_cases h3 : i < 3
    · simp [h3]
    · have hlt5 : i - 3 < 5 := by omega
      have h31 : (31#64 : Word).getLsbD (i - 3) = true := by
        have : ∀ k < 5, (31#64 : Word).getLsbD k = true := by decide
        exact this (i - 3) hlt5
      simp [h3, h31]
  rw [h1]
  have hlt : (w &&& 31#64).toNat < 32 := by
    have : (w &&& 31#64).toNat ≤ 31 := by
      rw [BitVec.toNat_and]; exact Nat.le_trans Nat.and_le_right (by decide)
    omega
  have heq : w &&& 31#64 = BitVec.ofNat 64 (w &&& 31#64).toNat := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [heq, h5 _ hlt]
  cases h : (w &&& 31#64).toNat with
  | zero => decide
  | succ k =>
    have hne : BitVec.ofNat 64 (k + 1) ≠ 0#64 := by
      intro he; have := congrArg BitVec.toNat he; simp at this; omega
    simp [hne]

private theorem huff_ret_lt2_trunc8 (b : Byte) (m : Nat) (hm : ¬ 2 ≤ m) :
    (b.zeroExtend 64 + (BitVec.ofNat 64 m <<< 3)).truncate 8 =
      if m = 0 then b else if m = 1 then b + 8#8 else BitVec.ofNat 8 ((m - 1) * 8) := by
  have hm01 : m = 0 ∨ m = 1 := by omega
  rcases hm01 with rfl | rfl
  · rw [if_pos rfl]
    have hz0 : (BitVec.ofNat 64 0 <<< 3 : Word) = 0#64 := by decide
    rw [hz0, BitVec.add_zero]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.truncate_eq_setWidth]
  · rw [if_neg (by decide), if_pos rfl]
    have hz8 : (BitVec.ofNat 64 1 <<< 3 : Word) = 8#64 := by decide
    rw [hz8]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

private theorem step_huff_ret {h : MachineState} {retpc a3v : Word}
    (hpc : h.pc = SG_PV 67)
    (ha3 : h.getReg .x13 = a3v)
    (hra : h.getReg .x1 = retpc)
    (hret : (retpc &&& 0xfffffffffffffffe#64) = retpc)
    (hs0v : accessValid (h.getReg .x8 + 0xfffffffffffffff9#64) 1 = true) :
    ∃ h' k, k ≤ 7 ∧ Steps emuSignImage h k k h' ∧
      h'.pc = retpc ∧
      h'.getReg .x11 = h.getReg .x11 ∧
      h'.getReg .x13 = a3v ∧
      (h'.getReg .x14).truncate 8 =
        (let m := (a3v &&& 31#64).toNat
         if m = 0 then h.getByte (h.getReg .x8 + 0xfffffffffffffff9#64)
         else if m = 1 then h.getByte (h.getReg .x8 + 0xfffffffffffffff9#64) + 8#8
         else BitVec.ofNat 8 ((m - 1) * 8)) ∧
      h'.getReg .x18 = h.getReg .x18 ∧ h'.getReg .x19 = h.getReg .x19 ∧
      h'.getReg .x20 = h.getReg .x20 ∧ h'.getReg .x12 = h.getReg .x12 ∧
      SgBootRegsPreserved h h' ∧ (∀ a, h'.getMem a = h.getMem a) := by
  have st1 := sgVmBlk b_sg_huff_ret1 (by decide) h hpc trivial
  set h1 := b_sg_huff_ret1.res.toState h
  set m := (a3v &&& 31#64).toNat
  have hm_lt : m < 32 := by
    have : (a3v &&& 31#64).toNat ≤ 31 := by
      rw [BitVec.toNat_and]; exact Nat.le_trans Nat.and_le_right (by decide)
    omega
  have hand_eq : a3v &&& 31#64 = BitVec.ofNat 64 m := by
    apply BitVec.eq_of_toNat_eq; simp [m]
  have hsh3 : ((3#64 : Word).toNat % 64) = 3 := by decide
  have h1_t0 : h1.getReg .x5 = BitVec.ofNat 64 m <<< 3 := by
    simp only [h1, Result.toState_getReg, b_sg_huff_ret1.res, RegFile.get, E.eval, BinOp.eval, ha3, hand_eq, hsh3]
  have h1_a4 : h1.getReg .x14 = (BitVec.ofNat 64 m <<< 3) + 0xfffffffffffffff8#64 := by
    simp only [h1, Result.toState_getReg, b_sg_huff_ret1.res, RegFile.get, E.eval, BinOp.eval, ha3, hand_eq, hsh3]
  by_cases hge2 : 2 ≤ m
  · have h1_pc : h1.pc = SG_PV 73 := by
      simp only [h1, Result.toState_pc, b_sg_huff_ret1.res, E.eval, BinOp.eval, CmpOp.eval,
        ha3, hand_eq, hsh3, huff_ret_slt_zero m hm_lt, decide_eq_true hge2]; decide
    have st3 := sgVmBlk b_sg_huff_ret_j (by decide) h1 h1_pc trivial
    set h3 := b_sg_huff_ret_j.res.toState h1
    refine ⟨h3, 4 + 1, by decide,
      Steps.of_eq (st1.trans st3)
        (by dsimp only [b_sg_huff_ret1.res, b_sg_huff_ret_j.res])
        (by dsimp only [b_sg_huff_ret1.res, b_sg_huff_ret_j.res]),
      ?_, rfl, ha3, ?_, rfl, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩, fun _ => rfl⟩
    · change (h.getReg .x1 &&& 0xfffffffffffffffe#64) = retpc; rw [hra]; exact hret
    · dsimp only
      rw [if_neg (by omega), if_neg (by omega)]
      simp only [h3, Result.toState_getReg, b_sg_huff_ret_j.res, RegFile.get, E.eval]
      rw [h1_a4]
      exact huff_ret_ge2_trunc8 m hge2 hm_lt
  · have h1_pc : h1.pc = SG_PV 71 := by
      simp only [h1, Result.toState_pc, b_sg_huff_ret1.res, E.eval, BinOp.eval, CmpOp.eval,
        ha3, hand_eq, hsh3, huff_ret_slt_zero m hm_lt, decide_eq_false hge2]; decide
    have hf_lbu : fetch emuSignImage h1 = some (.base (.LBU .x14 .x8 0xff9#12)) := by
      rw [sgVm_fetch_word 71 0xff944703#32 (by decide) h1 h1_pc]; rfl
    have hsext : signExtend12 (0xff9#12 : BitVec 12) = 0xfffffffffffffff9#64 := by decide
    have h1_s0 : h1.getReg .x8 = h.getReg .x8 := by
      simp only [h1, Result.toState_getReg, b_sg_huff_ret1.res, RegFile.get, E.eval]
    have hv_lbu : accessValid (h1.getReg .x8 + signExtend12 0xff9#12) 1 = true := by
      rw [h1_s0, hsext]; exact hs0v
    have st2 := sg_Steps_of_lbu hf_lbu hv_lbu
    set h2 := (h1.setReg .x14 ((h1.getByte (h1.getReg .x8 + signExtend12 0xff9#12)).zeroExtend 64)).setPC (h1.pc + 4#64)
    have h2_pc : h2.pc = SG_PV 72 := by change h1.pc + 4#64 = SG_PV 72; rw [h1_pc]; decide
    have st3 := sgVmBlk b_sg_huff_ret2 (by decide) h2 h2_pc trivial
    set h3 := b_sg_huff_ret2.res.toState h2
    have h1_byte : ∀ a, h1.getByte a = h.getByte a := fun a => by
      simp only [MachineState.getByte, h1, Result.toState_getMem, b_sg_huff_ret1.res, memEval]
    have h3_a4 : h3.getReg .x14 = (h.getByte (h.getReg .x8 + 0xfffffffffffffff9#64)).zeroExtend 64 + (BitVec.ofNat 64 m <<< 3) := by
      simp only [h3, Result.toState_getReg, b_sg_huff_ret2.res, RegFile.get, E.eval, BinOp.eval, h2, MachineState.getReg_setPC, hsext]
      rw [MachineState.getReg_setReg_eq (by decide), MachineState.getReg_setReg_ne _ _ _ _ (by decide), h1_t0, h1_s0, h1_byte]
    refine ⟨h3, 4 + 1 + 2, by decide,
      Steps.of_eq ((st1.trans st2).trans st3)
        (by dsimp only [b_sg_huff_ret1.res, b_sg_huff_ret2.res])
        (by dsimp only [b_sg_huff_ret1.res, b_sg_huff_ret2.res]),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · simp only [h3, Result.toState_pc, b_sg_huff_ret2.res, E.eval, BinOp.eval, h2, MachineState.getReg_setPC]
      rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
      change (h.getReg .x1 &&& 0xfffffffffffffffe#64) = retpc; rw [hra]; exact hret
    · simp only [h3, Result.toState_getReg, b_sg_huff_ret2.res, RegFile.get, E.eval, h2, MachineState.getReg_setPC]
      rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; rfl
    · simp only [h3, Result.toState_getReg, b_sg_huff_ret2.res, RegFile.get, E.eval, h2, MachineState.getReg_setPC]
      rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact ha3
    · dsimp only
      rw [h3_a4]
      exact huff_ret_lt2_trunc8 (h.getByte (h.getReg .x8 + 0xfffffffffffffff9#64)) m hge2
    · simp only [h3, Result.toState_getReg, b_sg_huff_ret2.res, RegFile.get, E.eval, h2, MachineState.getReg_setPC]
      rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; rfl
    · simp only [h3, Result.toState_getReg, b_sg_huff_ret2.res, RegFile.get, E.eval, h2, MachineState.getReg_setPC]
      rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; rfl
    · simp only [h3, Result.toState_getReg, b_sg_huff_ret2.res, RegFile.get, E.eval, h2, MachineState.getReg_setPC]
      rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; rfl
    · simp only [h3, Result.toState_getReg, b_sg_huff_ret2.res, RegFile.get, E.eval, h2, MachineState.getReg_setPC]
      rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; rfl
    · simp only [h3, Result.toState_getReg, b_sg_huff_ret2.res, RegFile.get, E.eval, h2, MachineState.getReg_setPC]
      rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; rfl
    · simp only [h3, Result.toState_getReg, b_sg_huff_ret2.res, RegFile.get, E.eval, h2, MachineState.getReg_setPC]
      rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; rfl
    · simp only [h3, Result.toState_getReg, b_sg_huff_ret2.res, RegFile.get, E.eval, h2, MachineState.getReg_setPC]
      rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; rfl
    · simp only [h3, Result.toState_getReg, b_sg_huff_ret2.res, RegFile.get, E.eval, h2, MachineState.getReg_setPC]
      rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; rfl
    · simp only [h3, Result.toState_getReg, b_sg_huff_ret2.res, RegFile.get, E.eval, h2, MachineState.getReg_setPC]
      rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; rfl
    · simp only [h3, Result.toState_getReg, b_sg_huff_ret2.res, RegFile.get, E.eval, h2, MachineState.getReg_setPC]
      rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; rfl
    · simp only [h3, Result.toState_getReg, b_sg_huff_ret2.res, RegFile.get, E.eval, h2, MachineState.getReg_setPC]
      rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; rfl
    · intro a; simp only [h3, Result.toState_getMem, b_sg_huff_ret2.res, memEval]; rfl

theorem step_huff_dec_aux (ordOnly : Bool) (tblOff tblLen cntsLen : Nat)
    (htbl_end : tblOff + tblLen ≤ vmSgData.length)
    (htbl_hdr : cntsLen ≤ tblLen)
    (hcnts_le11 : cntsLen ≤ 11)
    (himm_hdr : ordOnly = false → cntsLen = SG_IMM_HLEN)
    (hord_valid : ordOnly = true → tblOff + SG_IMM_HLEN + 256 ≤ vmSgData.length) :
    ∀ (cnts : List Byte) (step code idx : Nat)
      {h : MachineState} {st st' : SgBitSt} {sym : Nat} {retpc : Word},
      step + cnts.length = cntsLen →
      cnts = ((vmSgData.drop tblOff).take cntsLen).drop step →
      idx + sumBytes cnts ≤ 256 →
      code < 2 ^ step →
      SgBlobAt h → SgBitStAt h st →
      sgHuffDecAux ordOnly (((vmSgData.drop tblOff).take tblLen).drop cntsLen) cnts code idx st = some (sym, st') →
      h.pc = SG_PV 59 →
      h.getReg .x10 = BitVec.ofNat 64 (SG_VM_DATA_BASE + tblOff + step) →
      h.getReg .x11 = BitVec.ofNat 64 code →
      h.getReg .x13 = BitVec.ofNat 64 (SG_VM_DATA_BASE + tblOff + idx) →
      h.getReg .x1 = retpc →
      (retpc &&& 0xfffffffffffffffe#64) = retpc →
      accessValid (h.getReg .x8 + 0xfffffffffffffff9#64) 1 = true →
      ∃ h' steps, steps ≤ 16 * cnts.length + 9 ∧ Steps emuSignImage h steps steps h' ∧
        h'.pc = retpc ∧
        (if ordOnly then
          h'.getReg .x13 = BitVec.ofNat 64 (SG_VM_DATA_BASE + tblOff + sym) ∧
          (h'.getReg .x14).truncate 8 =
            (let m := (BitVec.ofNat 64 (SG_VM_DATA_BASE + tblOff + sym) &&& 31#64).toNat
             if m = 0 then h.getByte (h.getReg .x8 + 0xfffffffffffffff9#64)
             else if m = 1 then h.getByte (h.getReg .x8 + 0xfffffffffffffff9#64) + 8#8
             else BitVec.ofNat 8 ((m - 1) * 8))
         else h'.getReg .x11 = (BitVec.ofNat 8 sym).signExtend 64) ∧
        sym < 256 ∧
        SgBitStAt h' st' ∧ SgBootRegsPreserved h h' ∧ (∀ a, h'.getMem a = h.getMem a) := by
  intro cnts
  induction cnts with
  | nil =>
    intro step code idx h st st' sym retpc _ _ _ _ _ _ hcall
    simp [sgHuffDecAux] at hcall
  | cons cb rest ih =>
    intro step code idx h st st' sym retpc hlen hcnts hsum hcode hblob hbs hcall hpc ha0 ha1 ha3 hra hret hs0v
    unfold sgHuffDecAux at hcall
    cases hrb : sgReadBit st with
    | none => rw [hrb] at hcall; cases hcall
    | some p =>
      rcases p with ⟨bit, st1⟩
      rw [hrb] at hcall; simp only [Bind.bind, Option.bind_some] at hcall
      have st_call := sgVmBlk b_sg_huff_call (by decide) h hpc trivial
      set h1 := b_sg_huff_call.res.toState h
      have h1_bs : SgBitStAt h1 st :=
        { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := hbs.bufLt, remLe := hbs.remLe,
          s2 := hbs.s2, s3 := hbs.s3, s4 := hbs.s4, a2 := hbs.a2 }
      obtain ⟨h2, krb, hkrb, st_rb, h2_pc, _, h2_a1_raw, hbit, h2_bs, h2_pres, h2_mem⟩ :=
        step_read_bit (retpc := SG_PV 60) (hblob.of_mem_eq (h' := h1) (fun _ => rfl)) h1_bs hrb rfl rfl (by decide)
      have hstep_lt : step < cntsLen := by simp only [List.length_cons] at hlen; omega
      have hcode_lt : code * 2 + bit < 2 ^ (step + 1) := by rw [Nat.pow_succ]; omega
      have hcode_64 : code * 2 + bit < 2 ^ 64 := by
        have : 2 ^ (step + 1) ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have h2_a1 : h2.getReg .x11 = BitVec.ofNat 64 (code * 2 + bit) := by
        rw [h2_a1_raw]
        change ((h.getReg .x11 <<< 1) ||| BitVec.ofNat 64 bit) = _
        rw [ha1]
        exact sg_append_bit_nat hbit hcode_64
      have h2_a0 : h2.getReg .x10 = BitVec.ofNat 64 (SG_VM_DATA_BASE + tblOff + step) :=
        (h2_pres .x10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha0
      have h2_a3 : h2.getReg .x13 = BitVec.ofNat 64 (SG_VM_DATA_BASE + tblOff + idx) :=
        (h2_pres .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha3
      have h2_ra : h2.getReg .x1 = retpc :=
        (h2_pres .x1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hra
      have hpos_lt : tblOff + step < vmSgData.length := by omega
      have hcb_eq : cb = vmSgData[tblOff + step]'hpos_lt := by
        have h0 := congrArg (fun l => l[0]?) hcnts
        simp only [List.getElem?_cons_zero, List.getElem?_drop, Nat.add_zero, List.getElem?_take,
          if_pos hstep_lt, List.getElem?_eq_getElem hpos_lt, Option.some.injEq] at h0
        exact h0
      have hf_lbu : fetch emuSignImage h2 = some (.base (.LBU .x6 .x10 0#12)) := by
        rw [sgVm_fetch_word 60 0x00054303#32 (by decide) h2 h2_pc]; rfl
      have hv_lbu : accessValid (h2.getReg .x10 + signExtend12 0#12) 1 = true := by
        rw [h2_a0, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
        have heq : SG_VM_DATA_BASE + tblOff + step = SG_VM_DATA_BASE + (tblOff + step) := by omega
        rw [heq]; exact blob_addr_valid _ hpos_lt
      have st_lbu := sg_Steps_of_lbu hf_lbu hv_lbu
      set h3 := (h2.setReg .x6 ((h2.getByte (h2.getReg .x10 + signExtend12 0#12)).zeroExtend 64)).setPC (h2.pc + 4#64)
      have h3_pc : h3.pc = SG_PV 61 := by change h2.pc + 4#64 = SG_PV 61; rw [h2_pc]; decide
      have h3_t1 : h3.getReg .x6 = BitVec.ofNat 64 cb.toNat := by
        have hg : h3.getReg .x6 = (h2.getByte (h2.getReg .x10 + signExtend12 0#12)).zeroExtend 64 := by
          simp [h3, MachineState.getReg_setPC, MachineState.getReg_setReg_eq]
        rw [hg, h2_a0, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
        have heq : SG_VM_DATA_BASE + tblOff + step = SG_VM_DATA_BASE + (tblOff + step) := by omega
        rw [heq]
        have hgetb : h2.getByte (BitVec.ofNat 64 (SG_VM_DATA_BASE + (tblOff + step))) = cb := by
          rw [hcb_eq]; exact (hblob.of_mem_eq h2_mem) _ hpos_lt
        rw [hgetb]; apply BitVec.eq_of_toNat_eq
        simp [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
      have h3_a0 : h3.getReg .x10 = BitVec.ofNat 64 (SG_VM_DATA_BASE + tblOff + step) := by
        simpa [h3, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h2_a0
      have h3_a1 : h3.getReg .x11 = BitVec.ofNat 64 (code * 2 + bit) := by
        simpa [h3, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h2_a1
      have h3_a3 : h3.getReg .x13 = BitVec.ofNat 64 (SG_VM_DATA_BASE + tblOff + idx) := by
        simpa [h3, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h2_a3
      have h3_ra : h3.getReg .x1 = retpc := by
        simpa [h3, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h2_ra
      have h3_boot : SgBootRegsPreserved h h3 :=
        ⟨h2_pres .x2 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x8 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x9 (by decide) (by decide) (by decide) (by decide) (by decide),
         ⟨h2_pres .x16 (by decide) (by decide) (by decide) (by decide) (by decide),
          h2_pres .x22 (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
         h2_pres .x24 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x25 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
      have st_cmp := sgVmBlk b_sg_huff_cmp (by decide) h3 h3_pc trivial
      set h4 := b_sg_huff_cmp.res.toState h3
      have hcb_lt : cb.toNat < 256 := cb.isLt
      have hult_eq : BitVec.ult (BitVec.ofNat 64 (code * 2 + bit) - BitVec.ofNat 64 cb.toNat)
          (BitVec.ofNat 64 (SG_VM_DATA_BASE + tblOff + idx) + BitVec.ofNat 64 cb.toNat) =
          decide (¬ code * 2 + bit < cb.toNat) := by
        have hidx : idx ≤ 256 := by omega
        have hsmall : code * 2 + bit < 2048 := lt_of_lt_of_le hcode_lt
          (Nat.pow_le_pow_right (by decide : 0 < 2) (show step + 1 ≤ 11 by omega))
        rw [vmSgData_len] at htbl_end
        simp only [BitVec.ult, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]; omega
      by_cases hhit : code * 2 + bit < cb.toNat
      · simp only [hhit, ↓reduceIte] at hcall
        have hord_lt : idx + (code * 2 + bit) < 256 := by
          simp only [sumBytes] at hsum; omega
        have h4_pc : h4.pc = SG_PV 65 := by
          simp only [h4, Result.toState_pc, b_sg_huff_cmp.res, E.eval, BinOp.eval, CmpOp.eval]
          simp only [h3_a1, h3_a3, h3_t1, hult_eq, hhit]; decide
        have st_hit := sgVmBlk b_sg_huff_hit (by decide) h4 h4_pc trivial
        set h5 := b_sg_huff_hit.res.toState h4
        have h5_a3 : h5.getReg .x13 = BitVec.ofNat 64 (SG_VM_DATA_BASE + tblOff + (idx + (code * 2 + bit))) := by
          change (h3.getReg .x13 + h3.getReg .x6) + (h3.getReg .x11 - h3.getReg .x6) = _
          rw [BitVec.add_assoc, BitVec.add_comm (h3.getReg .x6) (h3.getReg .x11 - h3.getReg .x6), BitVec.sub_add_cancel]
          rw [h3_a3, h3_a1]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE]
          rw [vmSgData_len] at htbl_end; omega
        have h5_pc : h5.pc = SG_PV 66 := rfl
        have hf_lb : fetch emuSignImage h5 = some (.base (.LB .x11 .x13 9#12)) := by
          rw [sgVm_fetch_word 66 0x00968583#32 (by decide) h5 h5_pc]; rfl
        cases ordOnly with
        | true =>
          simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hcall
          obtain ⟨rfl, rfl⟩ := hcall
          have hsym_pos_lt : tblOff + SG_IMM_HLEN + (idx + (code * 2 + bit)) < vmSgData.length := by
            have := hord_valid rfl; omega
          have haddr_sym : h5.getReg .x13 + signExtend12 9#12 =
              BitVec.ofNat 64 (SG_VM_DATA_BASE + (tblOff + SG_IMM_HLEN + (idx + (code * 2 + bit)))) := by
            rw [h5_a3, show signExtend12 9#12 = 9#64 from by decide]
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE, SG_IMM_HLEN]
            rw [vmSgData_len] at hsym_pos_lt; omega
          have hv_lb : accessValid (h5.getReg .x13 + signExtend12 9#12) 1 = true := by
            rw [haddr_sym]; exact blob_addr_valid _ hsym_pos_lt
          have st_lb := Steps.of_lb hf_lb hv_lb
          set h6 := (h5.setReg .x11 ((h5.getByte (h5.getReg .x13 + signExtend12 9#12)).signExtend 64)).setPC (h5.pc + 4#64)
          have h6_pc : h6.pc = SG_PV 67 := by change h5.pc + 4#64 = SG_PV 67; rw [h5_pc]; decide
          have h6_a3 : h6.getReg .x13 = BitVec.ofNat 64 (SG_VM_DATA_BASE + tblOff + (idx + (code * 2 + bit))) := by
            simpa [h6, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h5_a3
          have h6_ra : h6.getReg .x1 = retpc := by
            have h5_ra : h5.getReg .x1 = retpc := h3_ra
            simpa [h6, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h5_ra
          have h6_s0 : h6.getReg .x8 = h.getReg .x8 := by
            change h3.getReg .x8 = h.getReg .x8; exact h3_boot.2.1
          have h6_mem : ∀ a, h6.getMem a = h.getMem a := h2_mem
          obtain ⟨h7, kret, hkret, st_ret, h7_pc, _, h7_a3, h7_a4, h7_s2, h7_s3, h7_s4, h7_a2, h7_boot, h7_mem⟩ :=
            step_huff_ret h6_pc h6_a3 h6_ra hret (h6_s0 ▸ hs0v)
          have h6_gb : h6.getByte (h6.getReg .x8 + 0xfffffffffffffff9#64) = h.getByte (h.getReg .x8 + 0xfffffffffffffff9#64) := by
            rw [h6_s0]; unfold MachineState.getByte; rw [h6_mem]
          rw [h6_gb] at h7_a4
          refine ⟨h7, 1 + krb + 1 + 4 + 1 + 1 + kret, by simp only [List.length_cons]; omega,
            Steps.of_eq ((((((st_call.trans st_rb).trans st_lbu).trans st_cmp).trans st_hit).trans st_lb).trans st_ret)
              (by dsimp only [b_sg_huff_call.res, b_sg_huff_cmp.res, b_sg_huff_hit.res])
              (by dsimp only [b_sg_huff_call.res, b_sg_huff_cmp.res, b_sg_huff_hit.res]),
            h7_pc, by simp only [↓reduceIte]; exact ⟨h7_a3, h7_a4⟩, hord_lt,
            { posLe := h2_bs.posLe, bsEq := h2_bs.bsEq, bufLt := h2_bs.bufLt, remLe := h2_bs.remLe,
              s2 := h7_s2.trans h2_bs.s2, s3 := h7_s3.trans h2_bs.s3,
              s4 := h7_s4.trans h2_bs.s4, a2 := h7_a2.trans h2_bs.a2 },
            h3_boot.trans h7_boot, fun a => (h7_mem a).trans (h6_mem a)⟩
        | false =>
          have hcl7 : cntsLen = SG_IMM_HLEN := himm_hdr rfl
          subst hcl7
          simp only [Bool.false_eq_true, ↓reduceIte] at hcall
          cases hgetsym : (((vmSgData.drop tblOff).take tblLen).drop SG_IMM_HLEN)[idx + (code * 2 + bit)]? with
          | none => rw [hgetsym] at hcall; cases hcall
          | some sb =>
            rw [hgetsym] at hcall
            simp only [Bind.bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hcall
            obtain ⟨rfl, rfl⟩ := hcall
            have hsym_idx_lt : idx + (code * 2 + bit) < tblLen - SG_IMM_HLEN := by
              have := (List.getElem?_eq_some_iff.mp hgetsym).1
              simp only [List.length_drop, List.length_take] at this; omega
            have hsym_pos_lt : tblOff + SG_IMM_HLEN + (idx + (code * 2 + bit)) < vmSgData.length := by omega
            have hsb_eq : sb = vmSgData[tblOff + SG_IMM_HLEN + (idx + (code * 2 + bit))]'hsym_pos_lt := by
              rw [List.getElem?_drop, List.getElem?_take, if_pos (by omega), List.getElem?_drop,
                  List.getElem?_eq_getElem (by omega)] at hgetsym
              have := Option.some.inj hgetsym
              have heq_idx : tblOff + (SG_IMM_HLEN + (idx + (code * 2 + bit))) =
                  tblOff + SG_IMM_HLEN + (idx + (code * 2 + bit)) := by omega
              simpa [heq_idx] using this.symm
            have haddr_sym : h5.getReg .x13 + signExtend12 9#12 =
                BitVec.ofNat 64 (SG_VM_DATA_BASE + (tblOff + SG_IMM_HLEN + (idx + (code * 2 + bit)))) := by
              rw [h5_a3, show signExtend12 9#12 = 9#64 from by decide]
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE, SG_IMM_HLEN]
              rw [vmSgData_len] at hsym_pos_lt; omega
            have hv_lb : accessValid (h5.getReg .x13 + signExtend12 9#12) 1 = true := by
              rw [haddr_sym]; exact blob_addr_valid _ hsym_pos_lt
            have st_lb := Steps.of_lb hf_lb hv_lb
            set h6 := (h5.setReg .x11 ((h5.getByte (h5.getReg .x13 + signExtend12 9#12)).signExtend 64)).setPC (h5.pc + 4#64)
            have h6_pc : h6.pc = SG_PV 67 := by change h5.pc + 4#64 = SG_PV 67; rw [h5_pc]; decide
            have h6_a1 : h6.getReg .x11 = (BitVec.ofNat 8 sb.toNat).signExtend 64 := by
              have hg : h6.getReg .x11 = (h5.getByte (h5.getReg .x13 + signExtend12 9#12)).signExtend 64 := by
                simp [h6, MachineState.getReg_setPC, MachineState.getReg_setReg_eq]
              rw [hg, haddr_sym]
              have hgetb : h5.getByte (BitVec.ofNat 64 (SG_VM_DATA_BASE + (tblOff + SG_IMM_HLEN + (idx + (code * 2 + bit))))) = sb := by
                rw [hsb_eq]; exact (hblob.of_mem_eq h2_mem) _ hsym_pos_lt
              rw [hgetb]; simp [BitVec.ofNat_toNat]
            have h6_a3 : h6.getReg .x13 = BitVec.ofNat 64 (SG_VM_DATA_BASE + tblOff + (idx + (code * 2 + bit))) := by
              simpa [h6, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h5_a3
            have h6_ra : h6.getReg .x1 = retpc := by
              have h5_ra : h5.getReg .x1 = retpc := h3_ra
              simpa [h6, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h5_ra
            have h6_s0 : h6.getReg .x8 = h.getReg .x8 := by
              change h3.getReg .x8 = h.getReg .x8; exact h3_boot.2.1
            have h6_mem : ∀ a, h6.getMem a = h.getMem a := h2_mem
            obtain ⟨h7, kret, hkret, st_ret, h7_pc, h7_a1, _, _, h7_s2, h7_s3, h7_s4, h7_a2, h7_boot, h7_mem⟩ :=
              step_huff_ret h6_pc h6_a3 h6_ra hret (h6_s0 ▸ hs0v)
            refine ⟨h7, 1 + krb + 1 + 4 + 1 + 1 + kret, by simp only [List.length_cons]; omega,
              Steps.of_eq ((((((st_call.trans st_rb).trans st_lbu).trans st_cmp).trans st_hit).trans st_lb).trans st_ret)
                (by dsimp only [b_sg_huff_call.res, b_sg_huff_cmp.res, b_sg_huff_hit.res])
                (by dsimp only [b_sg_huff_call.res, b_sg_huff_cmp.res, b_sg_huff_hit.res]),
              h7_pc, by simp only [Bool.false_eq_true, ↓reduceIte]; exact h7_a1.trans h6_a1, sb.isLt,
              { posLe := h2_bs.posLe, bsEq := h2_bs.bsEq, bufLt := h2_bs.bufLt, remLe := h2_bs.remLe,
                s2 := h7_s2.trans h2_bs.s2, s3 := h7_s3.trans h2_bs.s3,
                s4 := h7_s4.trans h2_bs.s4, a2 := h7_a2.trans h2_bs.a2 },
              h3_boot.trans h7_boot, fun a => (h7_mem a).trans (h6_mem a)⟩
      · simp only [hhit, ↓reduceIte] at hcall
        have h4_pc : h4.pc = SG_PV 59 := by
          simp only [h4, Result.toState_pc, b_sg_huff_cmp.res, E.eval, BinOp.eval, CmpOp.eval]
          simp only [h3_a1, h3_a3, h3_t1, hult_eq, hhit]; decide
        let h5 := h4
        have h5_a1 : h5.getReg .x11 = BitVec.ofNat 64 (code * 2 + bit - cb.toNat) := by
          change h3.getReg .x11 - h3.getReg .x6 = _
          rw [h3_a1, h3_t1]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt hcode_64, Nat.mod_eq_of_lt (by omega : cb.toNat < 2 ^ 64)]
          have hge : cb.toNat ≤ code * 2 + bit := by omega
          have hsub_lt : code * 2 + bit - cb.toNat < 2 ^ 64 := by omega
          rw [Nat.mod_eq_of_lt hsub_lt]; omega
        have h5_a3 : h5.getReg .x13 = BitVec.ofNat 64 (SG_VM_DATA_BASE + tblOff + (idx + cb.toNat)) := by
          change h3.getReg .x13 + h3.getReg .x6 = _
          rw [h3_a3, h3_t1]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE]
          simp only [sumBytes] at hsum; rw [vmSgData_len] at htbl_end; omega
        have h5_a0 : h5.getReg .x10 = BitVec.ofNat 64 (SG_VM_DATA_BASE + tblOff + (step + 1)) := by
          change h3.getReg .x10 + 1#64 = _
          rw [h3_a0]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE]
          rw [vmSgData_len] at hpos_lt; omega
        have hrest_eq : rest = ((vmSgData.drop tblOff).take cntsLen).drop (step + 1) := by
          have hdrop_succ : ∀ (l : List Byte) (n : Nat), l.drop (n + 1) = (l.drop n).tail := by
            intro l n; induction n generalizing l with
            | zero => cases l <;> rfl
            | succ n ih => cases l with | nil => rfl | cons _ t => exact ih t
          rw [hdrop_succ, ← hcnts]; rfl
        have h5_bs : SgBitStAt h5 st1 :=
          { posLe := h2_bs.posLe, bsEq := h2_bs.bsEq, bufLt := h2_bs.bufLt, remLe := h2_bs.remLe,
            s2 := h2_bs.s2, s3 := h2_bs.s3, s4 := h2_bs.s4, a2 := h2_bs.a2 }
        have h5_s0 : h5.getReg .x8 = h.getReg .x8 := h3_boot.2.1
        obtain ⟨h6, ktail, hktail, st_tail, h6_pc, h6_res, hsym_lt, h6_bs, h6_boot, h6_mem⟩ :=
          ih (step + 1) (code * 2 + bit - cb.toNat) (idx + cb.toNat)
            (by simp only [List.length_cons] at hlen; omega) hrest_eq
            (by simp only [sumBytes] at hsum; omega) (by omega)
            (hblob.of_mem_eq (h' := h5) h2_mem) h5_bs hcall h4_pc h5_a0 h5_a1 h5_a3 h3_ra hret (h5_s0 ▸ hs0v)
        have h5_gb : h5.getByte (h5.getReg .x8 + 0xfffffffffffffff9#64) = h.getByte (h.getReg .x8 + 0xfffffffffffffff9#64) := by
          rw [h5_s0]; unfold MachineState.getByte
          have hm5 : h5.getMem (alignToDword (h.getReg .x8 + 0xfffffffffffffff9#64)) = h.getMem (alignToDword (h.getReg .x8 + 0xfffffffffffffff9#64)) :=
            h2_mem _
          rw [hm5]
        rw [h5_gb] at h6_res
        exact ⟨h6, 1 + krb + 1 + 4 + ktail, by simp only [List.length_cons]; omega,
          Steps.of_eq ((((st_call.trans st_rb).trans st_lbu).trans st_cmp).trans st_tail)
            (by dsimp only [b_sg_huff_call.res, b_sg_huff_cmp.res])
            (by dsimp only [b_sg_huff_call.res, b_sg_huff_cmp.res]),
          h6_pc, h6_res, hsym_lt, h6_bs,
          h3_boot.trans h6_boot, fun a => (h6_mem a).trans (h2_mem a)⟩

theorem step_huff_dec (ordOnly : Bool) (tblOff tblLen cntsLen : Nat)
    (htbl_end : tblOff + tblLen ≤ vmSgData.length)
    (htbl_hdr : cntsLen ≤ tblLen)
    (hcnts_le11 : cntsLen ≤ 11)
    (himm_hdr : ordOnly = false → cntsLen = SG_IMM_HLEN)
    (hsum : sumBytes ((vmSgData.drop tblOff).take cntsLen) ≤ 256)
    (hord_valid : ordOnly = true → tblOff + SG_IMM_HLEN + 256 ≤ vmSgData.length)
    {h : MachineState} {st st' : SgBitSt} {sym : Nat} {retpc : Word}
    (hblob : SgBlobAt h) (hbs : SgBitStAt h st)
    (hcall : sgHuffDecAux ordOnly (((vmSgData.drop tblOff).take tblLen).drop cntsLen)
      ((vmSgData.drop tblOff).take cntsLen) 0 0 st = some (sym, st'))
    (hpc : h.pc = SG_PC_HUFF_DEC)
    (ha0 : h.getReg .x10 = BitVec.ofNat 64 (SG_VM_DATA_BASE + tblOff))
    (hra : h.getReg .x1 = retpc)
    (hret : (retpc &&& 0xfffffffffffffffe#64) = retpc)
    (hs0v : accessValid (h.getReg .x8 + 0xfffffffffffffff9#64) 1 = true) :
    ∃ h' steps, steps ≤ 187 ∧ Steps emuSignImage h steps steps h' ∧
      h'.pc = retpc ∧
      (if ordOnly then
        h'.getReg .x13 = BitVec.ofNat 64 (SG_VM_DATA_BASE + tblOff + sym) ∧
        (h'.getReg .x14).truncate 8 =
          (let m := (BitVec.ofNat 64 (SG_VM_DATA_BASE + tblOff + sym) &&& 31#64).toNat
           if m = 0 then h.getByte (h.getReg .x8 + 0xfffffffffffffff9#64)
           else if m = 1 then h.getByte (h.getReg .x8 + 0xfffffffffffffff9#64) + 8#8
           else BitVec.ofNat 8 ((m - 1) * 8))
       else h'.getReg .x11 = (BitVec.ofNat 8 sym).signExtend 64) ∧
      sym < 256 ∧
      SgBitStAt h' st' ∧ SgBootRegsPreserved h h' ∧ (∀ a, h'.getMem a = h.getMem a) := by
  have st_init := sgVmBlk b_sg_huff_init (by decide) h hpc trivial
  set h1 := b_sg_huff_init.res.toState h
  have hcnts_len : ((vmSgData.drop tblOff).take cntsLen).length = cntsLen := by
    simp only [List.length_take, List.length_drop]; omega
  have h1_bs : SgBitStAt h1 st :=
    { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := hbs.bufLt, remLe := hbs.remLe,
      s2 := hbs.s2, s3 := hbs.s3, s4 := hbs.s4, a2 := hbs.a2 }
  have h1_a0 : h1.getReg .x10 = BitVec.ofNat 64 (SG_VM_DATA_BASE + tblOff + 0) := by
    change h.getReg .x10 = _; rw [ha0]; simp
  have h1_a3 : h1.getReg .x13 = BitVec.ofNat 64 (SG_VM_DATA_BASE + tblOff + 0) := by
    have : h1.getReg .x13 = h.getReg .x10 := rfl
    rw [this, ha0]; simp
  obtain ⟨h2, ktail, hktail, st_tail, h2_pc, h2_res, hsym_lt, h2_bs, h2_boot, h2_mem⟩ :=
    step_huff_dec_aux ordOnly tblOff tblLen cntsLen htbl_end htbl_hdr hcnts_le11 himm_hdr hord_valid
      ((vmSgData.drop tblOff).take cntsLen) 0 0 0
      (by omega) rfl (by omega) (by decide)
      (hblob.of_mem_eq (h' := h1) (fun _ => rfl)) h1_bs hcall rfl h1_a0 rfl h1_a3 hra hret hs0v
  exact ⟨h2, 2 + ktail, by rw [hcnts_len] at hktail; omega,
    Steps.of_eq (st_init.trans st_tail) (by dsimp only [b_sg_huff_init.res]) (by dsimp only [b_sg_huff_init.res]),
    h2_pc, h2_res, hsym_lt, h2_bs, h2_boot, h2_mem⟩

private theorem sumBytes_tTag : sumBytes ((vmSgData.drop SG_OFF_T_TAG).take SG_MAX_HLEN) ≤ 256 := by decide +kernel
private theorem sumBytes_tReg : sumBytes ((vmSgData.drop SG_OFF_T_REG).take SG_REG_HLEN) ≤ 256 := by decide +kernel
private theorem sumBytes_tImm : sumBytes ((vmSgData.drop SG_OFF_T_IMM).take SG_IMM_HLEN) ≤ 256 := by decide +kernel

private theorem ord_shl3_truncate8 (n : Nat) :
    ((BitVec.ofNat 64 n <<< 3) : Word).truncate 8 = BitVec.ofNat 8 (8 * (n % 32)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem step_huff_reg {h : MachineState} {st st' : SgBitSt} {prevRd sym : Nat} {retpc : Word}
    (hblob : SgBlobAt h) (hbs : SgBitStAt h st)
    (hcall : sgRegDecode sgTRegCnts prevRd st = some (sym, st'))
    (hpc : h.pc = SG_PC_HUFF_REG)
    (hsp : h.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE)
    (hra : h.getReg .x1 = retpc)
    (hret : (retpc &&& 0xfffffffffffffffe#64) = retpc)
    (hs0v : accessValid (h.getReg .x8 + 0xfffffffffffffff9#64) 1 = true)
    (hprev : h.getByte (h.getReg .x8 + 0xfffffffffffffff9#64) = BitVec.ofNat 8 prevRd)
    (hprev_lt : prevRd < 256) :
    ∃ h' steps, steps ≤ 188 ∧ Steps emuSignImage h steps steps h' ∧
      h'.pc = retpc ∧
      (h'.getReg .x14).truncate 8 = BitVec.ofNat 8 sym ∧
      sym < 256 ∧
      SgBitStAt h' st' ∧ SgBootRegsPreserved h h' ∧ (∀ a, h'.getMem a = h.getMem a) := by
  unfold sgRegDecode at hcall
  cases hord : sgHuffDecOrd sgTRegCnts st with
  | none => rw [hord] at hcall; cases hcall
  | some p =>
    rcases p with ⟨ord, st1⟩
    rw [hord] at hcall
    simp only [Bind.bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hcall
    obtain ⟨rfl, rfl⟩ := hcall
    have st_r := sgVmBlk b_sg_huff_reg (by decide) h hpc trivial
    set h1 := b_sg_huff_reg.res.toState h
    have h1_a0 : h1.getReg .x10 = BitVec.ofNat 64 (SG_VM_DATA_BASE + SG_OFF_T_REG) := by
      change h.getReg .x2 + BitVec.ofNat 64 SG_OFF_T_REG = _
      rw [hsp]; decide
    have h1_bs : SgBitStAt h1 st :=
      { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := hbs.bufLt, remLe := hbs.remLe,
        s2 := hbs.s2, s3 := hbs.s3, s4 := hbs.s4, a2 := hbs.a2 }
    have hord' : sgHuffDecAux true (((vmSgData.drop SG_OFF_T_REG).take SG_REG_HLEN).drop SG_REG_HLEN)
        ((vmSgData.drop SG_OFF_T_REG).take SG_REG_HLEN) 0 0 st = some (ord, st1) := hord
    obtain ⟨h2, kdec, hkdec, st_dec, h2_pc, h2_res, hord_lt, h2_bs, h2_boot, h2_mem⟩ :=
      step_huff_dec true SG_OFF_T_REG SG_REG_HLEN SG_REG_HLEN (by rw [vmSgData_len]; decide) (by decide)
        (by decide) (by intro h; cases h) sumBytes_tReg (fun _ => by rw [vmSgData_len]; decide)
        (hblob.of_mem_eq (h' := h1) (fun _ => rfl)) h1_bs hord' rfl h1_a0 hra hret hs0v
    simp only [↓reduceIte] at h2_res
    have hgb : h1.getByte (h1.getReg .x8 + 0xfffffffffffffff9#64) = BitVec.ofNat 8 prevRd := hprev
    rw [hgb] at h2_res
    have hmeq : (BitVec.ofNat 64 (SG_VM_DATA_BASE + SG_OFF_T_REG + ord) &&& 31#64).toNat = sgRegIdx ord := by
      unfold sgRegIdx
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have hlt64 : SG_VM_DATA_BASE + SG_OFF_T_REG + ord < 2 ^ 64 := by
        unfold SG_VM_DATA_BASE SG_OFF_T_REG; omega
      rw [Nat.mod_eq_of_lt hlt64, show (31 : Nat) % 2 ^ 64 = 2 ^ 5 - 1 from by decide, Nat.and_two_pow_sub_one_eq_mod]
    have hmlt : sgRegIdx ord < 32 := Nat.mod_lt _ (by decide)
    refine ⟨h2, 1 + kdec, by omega,
      Steps.of_eq (st_r.trans st_dec) (by dsimp only [b_sg_huff_reg.res]) (by dsimp only [b_sg_huff_reg.res]),
      h2_pc, ?_, ?_, h2_bs, h2_boot, h2_mem⟩
    · rw [h2_res.2, hmeq]
      by_cases hm0 : sgRegIdx ord = 0
      · rw [if_pos hm0, if_pos hm0]
      · rw [if_neg hm0, if_neg hm0]
        by_cases hm1 : sgRegIdx ord = 1
        · rw [if_pos hm1, if_pos hm1]
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
        · rw [if_neg hm1, if_neg hm1]
    · split
      · exact hprev_lt
      · split
        · exact Nat.mod_lt _ (by decide)
        · omega


private theorem sgHuffDecAux_mem_syms : ∀ (syms cnts : List Byte) (code idx : Nat) (st st' : SgBitSt) (sym : Nat),
    sgHuffDecAux false syms cnts code idx st = some (sym, st') →
    ∃ b ∈ syms, b.toNat = sym := by
  intro syms cnts
  induction cnts with
  | nil => intro _ _ _ _ _ h; simp [sgHuffDecAux] at h
  | cons c cs ih =>
    intro code idx st st' sym h
    unfold sgHuffDecAux at h
    cases hrb : sgReadBit st with
    | none => rw [hrb] at h; cases h
    | some p =>
      rcases p with ⟨b, st1⟩
      rw [hrb] at h; simp only [Bind.bind, Option.bind_some] at h
      split at h
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases hg : syms[idx + (code * 2 + b)]? with
        | none => rw [hg] at h; cases h
        | some s =>
          rw [hg] at h; simp only [Bind.bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
          exact ⟨s, List.mem_of_getElem? hg, h.1⟩
      · exact ih _ _ _ _ _ h

/-! ### 4. Biased LZ77 copy loop (`SG_PV 23 .. SG_PV 62` → `SG_PV 100`) -/

private theorem uops_slot_toNat (idx : Nat) (hi : idx < SG_N_UOPS) :
    (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx)).toNat = 0xfd0000 + 8 * idx := by
  simp only [SG_VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat, SG_N_UOPS] at hi ⊢; omega

private theorem uops_dword_valid (idx : Nat) (hi : idx < SG_N_UOPS) :
    accessValid (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx)) 8 = true := by
  apply accessValid_of_nat _ 8
  · rw [uops_slot_toNat idx hi, MEMORY_BYTES]; simp only [SG_N_UOPS] at hi; omega
  · rw [uops_slot_toNat idx hi]; omega

private theorem uops_slot_ne_pre0 (idx : Nat) (hi : idx < SG_N_UOPS) :
    SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) ≠ 0xfcfff8#64 := by
  intro heq; have h := congrArg BitVec.toNat heq
  rw [uops_slot_toNat idx hi] at h; simp only [BitVec.toNat_ofNat] at h; omega

private theorem sgLzCopy_dist_le : ∀ bias len dist acc acc',
    sgLzCopy bias len dist acc = some acc' → acc'.length = acc.length + len := by
  intro bias len
  induction len with
  | zero => intro dist acc acc' h; simp [sgLzCopy] at h; subst h; simp
  | succ m ih =>
    intro dist acc acc' h
    unfold sgLzCopy at h
    cases hg : acc[dist - 1]? with
    | none => rw [hg] at h; cases h
    | some ow =>
      rw [hg] at h; simp only [Bind.bind, Option.bind_some] at h
      cases ow with
      | none => cases h
      | some w =>
        have := ih dist (some (w + bias) :: acc) acc' h
        simp only [List.length_cons] at this; omega

private theorem opt_bind_some {α β : Type} (a : α) (f : α → Option β) : (some a >>= f) = f a := rfl

private theorem step_lz_cp_one {h0 h : MachineState} {bias wsrc : Word} {d0 m : Nat}
    {acc : List (Option Word)} {st : SgBitSt}
    (hda : d0 + 1 ≤ acc.length) (hlen : acc.length + (m + 1) ≤ SG_N_UOPS)
    (hmle : m + 1 ≤ 15)
    (hsrc_eq : acc[d0]'(by omega) = some wsrc)
    (hinv : SgBootInv h h0 acc st d0 (m + 1))
    (hpc : h.pc = SG_PV 21)
    (ht2 : h.getReg .x7 = bias)
    (hs9 : h.getReg .x12 = BitVec.ofNat 64 (m + 1)) :
    ∃ h1, Steps emuSignImage h 8 8 h1 ∧
      h1.pc = (if m = 0 then SG_PV 112 else SG_PV 21) ∧
      h1.getReg .x7 = bias ∧
      h1.getReg .x12 = BitVec.ofNat 64 m ∧
      SgBootInv h1 h0 (some (wsrc + bias) :: acc) st d0 m := by
  have hsrc_idx_lt : acc.length - (d0 + 1) < acc.length := by omega
  have hsrc_rev : acc.reverse[acc.length - (d0 + 1)]?.getD none = some wsrc := by
    rw [List.getElem?_eq_getElem (by rw [List.length_reverse]; exact hsrc_idx_lt)]
    rw [List.getElem_reverse]
    have heq_idx : acc.length - 1 - (acc.length - (d0 + 1)) = d0 := by omega
    simp only [heq_idx, Option.getD_some, hsrc_eq]
  have hsrc_mem : h.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * (acc.length - (d0 + 1)))) = wsrc := by
    have hm := hinv.uops (acc.length - (d0 + 1)) hsrc_idx_lt
    rw [List.getD_eq_getElem?_getD, hsrc_rev] at hm; exact hm
  have hsrc_addr : (h.getReg .x8 - h.getReg .x22) + 0xfffffffffffffff8#64 = SG_VM_UOPS + BitVec.ofNat 64 (8 * (acc.length - (d0 + 1))) := by
    rw [hinv.s0, hinv.s6]
    have hsum : 8 * acc.length = 8 * (acc.length - (d0 + 1)) + 8 + 8 * d0 := by omega
    have hsplit : BitVec.ofNat 64 (8 * acc.length) =
        BitVec.ofNat 64 (8 * (acc.length - (d0 + 1))) + 8#64 + BitVec.ofNat 64 (8 * d0) := by
      rw [hsum, BitVec.ofNat_add, BitVec.ofNat_add]
    rw [hsplit, ← BitVec.add_assoc, add_sub_cancel_right, BitVec.add_assoc, BitVec.add_assoc,
        show (8#64 : Word) + 0xfffffffffffffff8#64 = 0#64 from by decide, BitVec.add_zero]
  have hobl : b_sg_lz_cp.res.obligs h := by
    simp only [Result.obligs, b_sg_lz_cp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]
    rw [hsrc_addr, hinv.s0]
    exact ⟨uops_dword_valid acc.length (by unfold SG_N_UOPS at hlen ⊢; omega),
           uops_dword_valid (acc.length - (d0 + 1)) (by unfold SG_N_UOPS at hlen ⊢; omega)⟩
  have st0 := sgVmBlk b_sg_lz_cp (by decide) h hpc hobl
  set hm := b_sg_lz_cp.res.toState h
  have hm_pc : hm.pc = SG_PV 110 := rfl
  have stx := sgVmBlk b_sg_lit_next (by decide) hm hm_pc trivial
  have st1 := st0.trans stx
  set h1 := b_sg_lit_next.res.toState hm
  have h1_s0 : h1.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * (some (wsrc + bias) :: acc).length) := by
    change h.getReg .x8 + 8#64 = _
    rw [hinv.s0]; simp only [List.length_cons]
    apply BitVec.eq_of_toNat_eq
    simp only [SG_VM_UOPS, SG_N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hlen ⊢; omega
  have h1_s9 : h1.getReg .x12 = BitVec.ofNat 64 m := by
    change h.getReg .x12 + 0xffffffffffffffff#64 = _
    rw [hs9]; exact bv_succ_add_neg1 m
  have h1_mem : ∀ a, h1.getMem a =
      if a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then wsrc + bias else h.getMem a := by
    intro a
    simp only [h1, hm, Result.toState_getMem, b_sg_lz_cp.res, b_sg_lit_next.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]
    rw [hsrc_addr, hinv.s0, ht2, hsrc_mem]
  have h1_pc : h1.pc = (if m = 0 then SG_PV 112 else SG_PV 21) := by
    by_cases hm0 : m = 0
    · subst hm0
      rw [if_pos rfl]
      simp only [h1, Result.toState_pc, b_sg_lit_next.res, E.eval, BinOp.eval, CmpOp.eval,
        show hm.getReg .x12 = h.getReg .x12 + 0xffffffffffffffff#64 from rfl]
      simp only [show h.getReg .x12 + 0xffffffffffffffff#64 = 0#64 from h1_s9]; decide
    · rw [if_neg hm0]
      have hnz : (BitVec.ofNat 64 m != 0#64) = true := bv_ofNat_bne_zero hm0 (by omega)
      simp only [h1, Result.toState_pc, b_sg_lit_next.res, E.eval, BinOp.eval, CmpOp.eval,
        show hm.getReg .x12 = h.getReg .x12 + 0xffffffffffffffff#64 from rfl]
      simp only [show h.getReg .x12 + 0xffffffffffffffff#64 = BitVec.ofNat 64 m from h1_s9, hnz]; decide
  have hacc_lt : acc.length < SG_N_UOPS := by unfold SG_N_UOPS at hlen ⊢; omega
  refine ⟨h1, Steps.of_eq st1 (by dsimp only [b_sg_lz_cp.res, b_sg_lit_next.res]) (by dsimp only [b_sg_lz_cp.res, b_sg_lit_next.res]),
    h1_pc, ht2, h1_s9, {
      lenLe := by simp only [List.length_cons]; omega
      sp := hinv.sp
      s0 := h1_s0
      s1 := hinv.s1
      s6 := hinv.s6
      lastDLt := hinv.lastDLt
      blob := hinv.blob.of_set_uop (idx := acc.length) hacc_lt (fun a hne => by rw [h1_mem, if_neg hne])
      bs := { posLe := hinv.bs.posLe, bsEq := hinv.bs.bsEq, bufLt := hinv.bs.bufLt,
              remLe := hinv.bs.remLe, s2 := hinv.bs.s2, s3 := hinv.bs.s3, s4 := hinv.bs.s4, a2 := h1_s9 }
      uops := fun i hi => by
        rw [h1_mem]
        simp only [List.length_cons] at hi
        by_cases heq : i = acc.length
        · subst heq
          rw [if_pos rfl, List.reverse_cons, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [List.length_reverse])]
          simp [List.length_reverse, optWordVal]
        · have hlt : i < acc.length := by omega
          rw [if_neg (uops_slot_ne_earlier acc.length i hlt hacc_lt)]
          rw [List.reverse_cons, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [List.length_reverse]; exact hlt)]
          rw [← List.getD_eq_getElem?_getD]
          exact hinv.uops i hlt
      zeroTail := fun i hi1 hi2 => by
        simp only [List.length_cons] at hi1
        rw [h1_mem, if_neg (uops_slot_ne_later acc.length i (by omega) hi2)]
        exact hinv.zeroTail i (by omega) hi2
      pre0 := by rw [h1_mem, if_neg (Ne.symm (uops_slot_ne_pre0 acc.length hacc_lt))]; exact hinv.pre0
      outM := fun a ha => by
        rw [h1_mem, if_neg (uops_slot_ne_outside acc.length hacc_lt ha)]
        exact hinv.outM a ha }⟩

private theorem step_lz_cp {h0 : MachineState} (bias : Word) (d0 : Nat) :
    ∀ (cnt : Nat) (h : MachineState) (acc acc' : List (Option Word)) (st : SgBitSt),
      0 < cnt → cnt ≤ 15 → d0 + 1 ≤ acc.length → acc.length + cnt ≤ SG_N_UOPS →
      sgLzCopy bias cnt (d0 + 1) acc = some acc' →
      SgBootInv h h0 acc st d0 cnt →
      h.pc = SG_PV 21 →
      h.getReg .x7 = bias →
      h.getReg .x12 = BitVec.ofNat 64 cnt →
      ∃ h' k, k ≤ 8 * cnt ∧ Steps emuSignImage h k k h' ∧
        h'.pc = SG_PV 112 ∧ SgBootInv h' h0 acc' st d0 := by
  intro cnt
  induction cnt with
  | zero => intro _ _ _ _ h0; omega
  | succ m ih =>
    intro h acc acc' st _ hmle hda hlen hlz hinv hpc ht2 hs9
    unfold sgLzCopy at hlz
    have hsrc_lt : d0 < acc.length := by omega
    rw [show d0 + 1 - 1 = d0 from by omega, List.getElem?_eq_getElem hsrc_lt, opt_bind_some] at hlz
    cases hsrc_eq : acc[d0]'hsrc_lt with
    | none => rw [hsrc_eq] at hlz; cases hlz
    | some wsrc =>
      rw [hsrc_eq] at hlz
      obtain ⟨h1, st1, h1_pc, h1_t2, h1_s9, h1_inv⟩ :=
        step_lz_cp_one hda hlen hmle hsrc_eq hinv hpc ht2 hs9
      by_cases hm0 : m = 0
      · subst hm0
        simp only [sgLzCopy, Option.some.injEq] at hlz
        rw [if_pos rfl] at h1_pc
        rw [← hlz]
        exact ⟨h1, 8, by omega, st1, h1_pc, h1_inv⟩
      · rw [if_neg hm0] at h1_pc
        obtain ⟨h', k', hk', st', hpc', hinv'⟩ :=
          ih h1 (some (wsrc + bias) :: acc) acc' st (by omega) (by omega) (by simp; omega) (by simp; omega) hlz
            h1_inv h1_pc h1_t2 h1_s9
        exact ⟨h', 8 + k', by omega, st1.trans st', hpc', hinv'⟩

/-! ### 5. Literal branch (`SG_PV 60 .. SG_PV 34` → `SG_PV 97`) -/

private theorem boot_slot_valid (idx : Nat) (hi : idx < SG_N_UOPS) :
    accessValid (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx)) 1 = true ∧
    accessValid (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) + 1#64) 1 = true ∧
    accessValid (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) + 2#64) 1 = true ∧
    accessValid (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) + 3#64) 1 = true ∧
    accessValid (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) + 4#64) 4 = true ∧
    (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx)).toNat % 8 = 0 := by
  have ht := uops_slot_toNat idx hi
  have hadd : ∀ (c : Nat), c ≤ 4 →
      (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) + BitVec.ofNat 64 c).toNat = 0xfd0000 + 8 * idx + c := by
    intro c hc
    unfold SG_N_UOPS at hi
    rw [BitVec.toNat_add, ht, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega : 0xfd0000 + 8 * idx + c < 2 ^ 64)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact accessValid_of_nat _ 1 (by rw [ht]; unfold SG_N_UOPS at hi; unfold MEMORY_BYTES; omega) (Nat.mod_one _)
  · exact accessValid_of_nat _ 1 (by rw [hadd 1 (by omega)]; unfold SG_N_UOPS at hi; unfold MEMORY_BYTES; omega) (Nat.mod_one _)
  · exact accessValid_of_nat _ 1 (by rw [hadd 2 (by omega)]; unfold SG_N_UOPS at hi; unfold MEMORY_BYTES; omega) (Nat.mod_one _)
  · exact accessValid_of_nat _ 1 (by rw [hadd 3 (by omega)]; unfold SG_N_UOPS at hi; unfold MEMORY_BYTES; omega) (Nat.mod_one _)
  · exact accessValid_of_nat _ 4
      (by rw [hadd 4 (by omega)]; unfold SG_N_UOPS at hi; unfold MEMORY_BYTES; omega)
      (by rw [hadd 4 (by omega)]; omega)
  · rw [ht]; omega

private theorem prev_rs1_eq (idx : Nat) (hi : idx < SG_N_UOPS) :
    SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) + 0xfffffffffffffffa#64 =
      BitVec.ofNat 64 (0xfcfffa + 8 * idx) := by
  have hbase : SG_VM_UOPS + 0xfffffffffffffffa#64 = 0xfcfffa#64 := by decide
  rw [BitVec.add_comm SG_VM_UOPS _, BitVec.add_assoc, hbase, BitVec.add_comm]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  unfold SG_N_UOPS at hi
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem prev_rs1_valid (idx : Nat) (hi : idx < SG_N_UOPS) :
    accessValid (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) + 0xfffffffffffffffa#64) 1 = true := by
  rw [prev_rs1_eq idx hi]
  exact accessValid_of_nat _ 1 (by
    rw [BitVec.toNat_ofNat]; unfold SG_N_UOPS at hi; unfold MEMORY_BYTES
    rw [Nat.mod_eq_of_lt (by omega)]; omega) (Nat.mod_one _)

private theorem prev_rs1_addr_zero :
    alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * 0) + 0xfffffffffffffffa#64) = 0xfcfff8#64 ∧
    byteOffset (SG_VM_UOPS + BitVec.ofNat 64 (8 * 0) + 0xfffffffffffffffa#64) = 2 := by
  decide

private theorem prev_rs1_addr_succ (k : Nat) (hk : k + 1 < SG_N_UOPS) :
    alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * (k + 1)) + 0xfffffffffffffffa#64) =
      SG_VM_UOPS + BitVec.ofNat 64 (8 * k) ∧
    byteOffset (SG_VM_UOPS + BitVec.ofNat 64 (8 * (k + 1)) + 0xfffffffffffffffa#64) = 2 := by
  have h1 : SG_VM_UOPS + BitVec.ofNat 64 (8 * (k + 1)) + 0xfffffffffffffffa#64 =
      BitVec.ofNat 64 (0xfd0000 + 8 * k + 2) := by
    rw [prev_rs1_eq (k + 1) hk]; congr 1; omega
  rw [h1]
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat]
    simp only [SG_VM_UOPS, SG_N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hk ⊢; omega
  · unfold byteOffset
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    have hmod : (0xfd0000 + 8 * k + 2) % 2 ^ 64 = 0xfd0000 + 8 * k + 2 :=
      Nat.mod_eq_of_lt (by unfold SG_N_UOPS at hk; omega)
    rw [hmod, show (7 : Nat) % 2 ^ 64 = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega

private theorem prev_rs1_ne_cur (idx : Nat) (hi : idx < SG_N_UOPS) :
    alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) + 0xfffffffffffffffa#64) ≠
      SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
  cases idx with
  | zero => rw [prev_rs1_addr_zero.1]; decide
  | succ k =>
    rw [(prev_rs1_addr_succ k hi).1]
    exact uops_slot_ne_earlier (k + 1) k (by omega) hi


private theorem prev_rs1_m8_eq (idx : Nat) (hi : idx < SG_N_UOPS) :
    SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) + 0xfffffffffffffff8#64 =
      alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) + 0xfffffffffffffffa#64) ∧
    byteOffset (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) + 0xfffffffffffffffa#64) = 2 := by
  cases idx with
  | zero => rw [prev_rs1_addr_zero.1, prev_rs1_addr_zero.2]; exact ⟨by decide, rfl⟩
  | succ k =>
    rw [(prev_rs1_addr_succ k hi).1, (prev_rs1_addr_succ k hi).2]
    refine ⟨?_, rfl⟩
    have h8 : BitVec.ofNat 64 (8 * (k + 1)) + 0xfffffffffffffff8#64 = BitVec.ofNat 64 (8 * k) := by
      have hsplit : BitVec.ofNat 64 (8 * (k + 1)) = BitVec.ofNat 64 (8 * k) + 8#64 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        unfold SG_N_UOPS at hi
        rw [Nat.mod_eq_of_lt (by omega : 8 * (k + 1) < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 8 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 8 * k + 8 < 2 ^ 64)]; omega
      rw [hsplit, BitVec.add_assoc, show (8#64 : Word) + 0xfffffffffffffff8#64 = 0#64 from by decide, BitVec.add_zero]
    rw [BitVec.add_assoc, h8]

private def prevRs1Of : List (Option Word) → Nat
  | some p :: _ => sgUopRs1_8 p
  | _ => 0

private theorem prev_rs1_read {h0 h : MachineState} {acc : List (Option Word)} {st : SgBitSt} {lastD : Nat}
    (hacc_lt : acc.length < SG_N_UOPS)
    (hinv : SgBootInv h h0 acc st lastD) :
    (extractByte (h.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 0xfffffffffffffff8#64)) 2).zeroExtend 64 =
    BitVec.ofNat 64 (prevRs1Of acc) ∧ prevRs1Of acc < 256 := by
  rw [(prev_rs1_m8_eq acc.length hacc_lt).1, ← (prev_rs1_m8_eq acc.length hacc_lt).2]
  cases acc with
  | nil =>
    simp only [List.length_nil]
    rw [prev_rs1_addr_zero.1, prev_rs1_addr_zero.2, hinv.pre0]
    exact ⟨by decide, by decide⟩
  | cons ow rest =>
    simp only [List.length_cons] at hacc_lt ⊢
    rw [(prev_rs1_addr_succ rest.length hacc_lt).1, (prev_rs1_addr_succ rest.length hacc_lt).2]
    have hmem := hinv.uops rest.length (by simp)
    rw [hmem, List.reverse_cons, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [List.length_reverse]), List.length_reverse, Nat.sub_self]
    cases ow with
    | none =>
      unfold prevRs1Of; dsimp only
      exact ⟨by decide, by decide⟩
    | some p =>
      unfold prevRs1Of; dsimp only
      refine ⟨?_, (p.extractLsb' 16 8).isLt⟩
      simp only [Option.getD_some, optWordVal, sgUopRs1_8, extractByte]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, BitVec.extractLsb'_toNat]
      have hp : p.toNat < 2 ^ 64 := p.isLt
      have hdiv : p.toNat / 2 ^ 16 % 256 < 2 ^ 64 := by omega
      simp [Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hdiv]

private theorem prev_rd_eq (idx : Nat) (hi : idx < SG_N_UOPS) :
    SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) + 0xfffffffffffffff9#64 =
      BitVec.ofNat 64 (0xfcfff9 + 8 * idx) := by
  have hbase : SG_VM_UOPS + 0xfffffffffffffff9#64 = 0xfcfff9#64 := by decide
  rw [BitVec.add_comm SG_VM_UOPS _, BitVec.add_assoc, hbase, BitVec.add_comm]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  unfold SG_N_UOPS at hi
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem prev_rd_valid (idx : Nat) (hi : idx < SG_N_UOPS) :
    accessValid (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) + 0xfffffffffffffff9#64) 1 = true := by
  rw [prev_rd_eq idx hi]
  exact accessValid_of_nat _ 1 (by
    rw [BitVec.toNat_ofNat]; unfold SG_N_UOPS at hi; unfold MEMORY_BYTES
    rw [Nat.mod_eq_of_lt (by omega)]; omega) (Nat.mod_one _)

private theorem prev_rd_addr_zero :
    alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * 0) + 0xfffffffffffffff9#64) = 0xfcfff8#64 ∧
    byteOffset (SG_VM_UOPS + BitVec.ofNat 64 (8 * 0) + 0xfffffffffffffff9#64) = 1 := by
  decide

private theorem prev_rd_addr_succ (k : Nat) (hk : k + 1 < SG_N_UOPS) :
    alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * (k + 1)) + 0xfffffffffffffff9#64) =
      SG_VM_UOPS + BitVec.ofNat 64 (8 * k) ∧
    byteOffset (SG_VM_UOPS + BitVec.ofNat 64 (8 * (k + 1)) + 0xfffffffffffffff9#64) = 1 := by
  have h1 : SG_VM_UOPS + BitVec.ofNat 64 (8 * (k + 1)) + 0xfffffffffffffff9#64 =
      BitVec.ofNat 64 (0xfd0000 + 8 * k + 1) := by
    rw [prev_rd_eq (k + 1) hk]; congr 1; omega
  rw [h1]
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat]
    simp only [SG_VM_UOPS, SG_N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hk ⊢; omega
  · unfold byteOffset
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    have hmod : (0xfd0000 + 8 * k + 1) % 2 ^ 64 = 0xfd0000 + 8 * k + 1 :=
      Nat.mod_eq_of_lt (by unfold SG_N_UOPS at hk; omega)
    rw [hmod, show (7 : Nat) % 2 ^ 64 = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega

private theorem prev_rd_ne_cur (idx : Nat) (hi : idx < SG_N_UOPS) :
    alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) + 0xfffffffffffffff9#64) ≠
      SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
  cases idx with
  | zero => rw [prev_rd_addr_zero.1]; decide
  | succ k =>
    rw [(prev_rd_addr_succ k hi).1]
    exact uops_slot_ne_earlier (k + 1) k (by omega) hi

private def prevRdOf : List (Option Word) → Nat
  | some p :: _ => sgUopRd8 p
  | _ => 0

private theorem prev_rd_read {h0 h : MachineState} {acc : List (Option Word)} {st : SgBitSt} {lastD : Nat}
    (hacc_lt : acc.length < SG_N_UOPS)
    (hinv : SgBootInv h h0 acc st lastD) :
    h.getByte (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 0xfffffffffffffff9#64) =
      BitVec.ofNat 8 (prevRdOf acc) ∧ prevRdOf acc < 256 := by
  unfold MachineState.getByte
  cases acc with
  | nil =>
    simp only [List.length_nil]
    rw [prev_rd_addr_zero.1, prev_rd_addr_zero.2, hinv.pre0]
    exact ⟨by decide, by decide⟩
  | cons ow rest =>
    simp only [List.length_cons] at hacc_lt ⊢
    rw [(prev_rd_addr_succ rest.length hacc_lt).1, (prev_rd_addr_succ rest.length hacc_lt).2]
    have hmem := hinv.uops rest.length (by simp)
    rw [hmem, List.reverse_cons, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [List.length_reverse]), List.length_reverse, Nat.sub_self]
    cases ow with
    | none => unfold prevRdOf; dsimp only; exact ⟨by decide, by decide⟩
    | some p =>
      unfold prevRdOf; dsimp only
      refine ⟨?_, (p.extractLsb' 8 8).isLt⟩
      simp only [Option.getD_some, optWordVal, sgUopRd8, extractByte]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, BitVec.extractLsb'_toNat]
      have hp : p.toNat < 2 ^ 64 := p.isLt
      simp [Nat.shiftRight_eq_div_pow]

/-- Literal branch (`SG_PV 23 .. SG_PV 92` → `SG_PV 98`). -/

private theorem and6_eq4_parts (n : Nat) (hn : n < 256) (h : (n &&& 96) = 64) :
    (n &&& 64) ≠ 0 ∧ (n &&& 32) = 0 := by
  have : n < 256 := hn; interval_cases n <;> simp_all

private theorem and6_ne4_and2_zero_and4_zero (n : Nat) (hn : n < 256) (h6 : (n &&& 96) ≠ 64) (h2 : (n &&& 32) = 0) :
    (n &&& 64) = 0 := by
  have : n < 256 := hn; interval_cases n <;> simp_all

private theorem byte_and_6_eq4 (n : Nat) (hn : n < 256) :
    ((BitVec.ofNat 64 n &&& 96#64) != 64#64) = decide ((n &&& 96) ≠ 64) := by
  have : n < 256 := hn; interval_cases n <;> decide

private theorem sg_imm_scale_shift_nat (n : Nat) (hn : n < 16) :
    ((776#64 >>> ((BitVec.ofNat 64 n).toNat % 64)).toNat % 64) = ((776 >>> n) % 64) := by
  interval_cases n <;> decide

private theorem step_boot_imm {hl6 : MachineState} {fl14 idx : Nat} {st4 st5 : SgBitSt} {imm : Word}
    (hfl14 : fl14 < 16)
    (hl6_pc : hl6.pc = SG_PV 96) (hl6_blob : SgBlobAt hl6) (hl6_bs : SgBitStAt hl6 st4)
    (hl6_s8 : hl6.getReg .x24 = BitVec.ofNat 64 fl14)
    (hl6_sp : hl6.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE)
    (hidx : idx < SG_N_UOPS)
    (hl6_s0 : hl6.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * idx))
    (hl6_s1 : hl6.getReg .x9 = 0xfd87a8#64)
    (himm_call : sgImmDecode sgTImm fl14 st4 = some (imm, st5)) :
    ∃ h82 k82, k82 ≤ 630 ∧ Steps emuSignImage hl6 k82 k82 h82 ∧
      h82.pc = SG_PV 109 ∧ h82.getReg .x11 = imm ∧
      h82.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE ∧
      h82.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) ∧
      h82.getReg .x9 = 0xfd87a8#64 ∧
      h82.getReg .x22 = hl6.getReg .x22 ∧
      SgBitStAt h82 st5 ∧ (∀ a, h82.getMem a = hl6.getMem a) := by
  unfold sgImmDecode at himm_call
  cases him : sgHuffDecImm sgTImm st4 with
  | none => rw [him] at himm_call; cases himm_call
  | some pim =>
    rcases pim with ⟨sym, st'⟩
    rw [him] at himm_call
    simp only [Bind.bind, Option.bind_some] at himm_call
    have st_imc := sgVmBlk b_sg_lit_imm_call (by decide) hl6 hl6_pc trivial
    set him1 := b_sg_lit_imm_call.res.toState hl6
    have him1_a0 : him1.getReg .x10 = BitVec.ofNat 64 (SG_VM_DATA_BASE + SG_OFF_T_IMM) := by
      change hl6.getReg .x2 + BitVec.ofNat 64 SG_OFF_T_IMM = _
      rw [hl6_sp]; decide
    have him1_bs : SgBitStAt him1 st4 :=
      { posLe := hl6_bs.posLe, bsEq := hl6_bs.bsEq, bufLt := hl6_bs.bufLt, remLe := hl6_bs.remLe,
        s2 := hl6_bs.s2, s3 := hl6_bs.s3, s4 := hl6_bs.s4, a2 := hl6_bs.a2 }
    obtain ⟨him2, kimd, hkimd, st_imd, him2_pc, him2_a1, hsym_lt, him2_bs, him2_boot, him2_mem⟩ :=
      step_huff_dec false SG_OFF_T_IMM SG_IMM_TBL_LEN SG_IMM_HLEN (by rw [vmSgData_len]; decide) (by decide)
        (by decide) (fun _ => rfl) sumBytes_tImm (by intro h; cases h) (retpc := SG_PV 98)
        (hl6_blob.of_mem_eq (h' := him1) (fun _ => rfl)) him1_bs him rfl him1_a0 rfl (by decide)
        (by change accessValid (hl6.getReg .x8 + 0xfffffffffffffff9#64) 1 = true; rw [hl6_s0]; exact prev_rd_valid idx hidx)
    simp only [Bool.false_eq_true, ↓reduceIte] at him2_a1
    have st_chk := sgVmBlk b_sg_lit_imm_chk (by decide) him2 him2_pc trivial
    set him3 := b_sg_lit_imm_chk.res.toState him2
    have hreach_scale :
        ∃ hsc ksc imm0, ksc ≤ 620 ∧ Steps emuSignImage hl6 ksc ksc hsc ∧
          hsc.pc = SG_PV 106 ∧ hsc.getReg .x11 = imm0 ∧
          imm = imm0 <<< ((776 >>> fl14) % 64) ∧
          hsc.getReg .x24 = BitVec.ofNat 64 fl14 ∧
          hsc.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE ∧
          hsc.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) ∧
          hsc.getReg .x9 = 0xfd87a8#64 ∧
          hsc.getReg .x22 = hl6.getReg .x22 ∧
          SgBitStAt hsc st5 ∧ (∀ a, hsc.getMem a = hl6.getMem a) := by
      by_cases hwide : 128 ≤ sym ∧ sym < 192
      · have him3_pc : him3.pc = SG_PV 100 := by
          simp only [him3, Result.toState_pc, b_sg_lit_imm_chk.res, E.eval, BinOp.eval, CmpOp.eval,
            him2_a1, imm_wide_branch_all sym hsym_lt, decide_eq_false (by omega : ¬¬(128 ≤ sym ∧ sym < 192))]; decide
        have him3_a1 : him3.getReg .x11 = (BitVec.ofNat 8 sym).signExtend 64 := him2_a1
        have st_s5 := sgVmBlk b_sg_lit_imm_s5 (by decide) him3 him3_pc trivial
        set him4 := b_sg_lit_imm_s5.res.toState him3
        have him4_a7 : him4.getReg .x17 = BitVec.ofNat 64 (sym &&& 31) := by
          change him2.getReg .x11 &&& 31#64 = _
          rw [him2_a1]; exact imm_s5_and31 sym hsym_lt
        have hk_lt : (sym &&& 31) < 32 := Nat.and_lt_two_pow sym (n := 5) (by decide : 31 < 2 ^ 5)
        by_cases hpos : 160 ≤ sym
        · rw [if_pos ⟨hpos, hwide.2⟩] at himm_call
          cases hrb : sgReadBitsWord (sym &&& 31) 1#64 st' with
          | none => rw [hrb] at himm_call; cases himm_call
          | some prb =>
            rcases prb with ⟨imm0, st''⟩
            rw [hrb] at himm_call
            simp only [Bind.bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at himm_call
            obtain ⟨himm_eq, rfl⟩ := himm_call
            have him4_pc : him4.pc = SG_PV 105 := by
              simp only [him4, Result.toState_pc, b_sg_lit_imm_s5.res, E.eval, BinOp.eval, CmpOp.eval,
                him3_a1, imm_s5_pos_chk sym hwide.1 hwide.2, decide_eq_true hpos]; decide
            have st_rbc := sgVmBlk b_sg_lit_imm_rb (by decide) him4 him4_pc trivial
            set him5 := b_sg_lit_imm_rb.res.toState him4
            have him5_mem : ∀ a, him5.getMem a = hl6.getMem a := fun a => by
              simp only [him5, him4, him3, Result.toState_getMem, b_sg_lit_imm_rb.res, b_sg_lit_imm_s5.res, b_sg_lit_imm_chk.res, memEval]
              exact (him2_mem a).trans (by simp only [him1, Result.toState_getMem, b_sg_lit_imm_call.res, memEval])
            have him5_bs : SgBitStAt him5 st' :=
              { posLe := him2_bs.posLe, bsEq := him2_bs.bsEq, bufLt := him2_bs.bufLt, remLe := him2_bs.remLe,
                s2 := by simp only [him5, him4, him3, Result.toState_getReg, b_sg_lit_imm_rb.res, b_sg_lit_imm_s5.res, b_sg_lit_imm_chk.res, RegFile.get, E.eval]; exact him2_bs.s2
                s3 := by simp only [him5, him4, him3, Result.toState_getReg, b_sg_lit_imm_rb.res, b_sg_lit_imm_s5.res, b_sg_lit_imm_chk.res, RegFile.get, E.eval]; exact him2_bs.s3
                s4 := by simp only [him5, him4, him3, Result.toState_getReg, b_sg_lit_imm_rb.res, b_sg_lit_imm_s5.res, b_sg_lit_imm_chk.res, RegFile.get, E.eval]; exact him2_bs.s4
                a2 := by simp only [him5, him4, him3, Result.toState_getReg, b_sg_lit_imm_rb.res, b_sg_lit_imm_s5.res, b_sg_lit_imm_chk.res, RegFile.get, E.eval]; exact him2_bs.a2 }
            have him5_pc : him5.pc = SG_PV 51 := by
              simp only [him5, Result.toState_pc, b_sg_lit_imm_rb.res, E.eval]; decide
            have him5_ra : him5.getReg .x1 = SG_PV 106 := by
              simp only [him5, Result.toState_getReg, b_sg_lit_imm_rb.res, RegFile.get, E.eval]; decide
            have him5_a7 : him5.getReg .x17 = BitVec.ofNat 64 (sym &&& 31) := by
              simp only [him5, Result.toState_getReg, b_sg_lit_imm_rb.res, RegFile.get, E.eval]; exact him4_a7
            have him5_a1 : him5.getReg .x11 = 1#64 := by
              simp only [him5, him4, Result.toState_getReg, b_sg_lit_imm_rb.res, b_sg_lit_imm_s5.res, RegFile.get, E.eval]
            obtain ⟨him6, krb, hkrb, st_irb, him6_pc, him6_a1, him6_bs, him6_boot, him6_mem⟩ :=
              step_read_bits_app (retpc := SG_PV 106) (by omega)
                (hl6_blob.of_mem_eq (h' := him5) him5_mem) him5_bs hrb him5_pc him5_a7 him5_a1 him5_ra (by decide)
            exact ⟨him6, 2 + kimd + 2 + 4 + 1 + krb, imm0, by omega,
              Steps.of_eq (((((st_imc.trans st_imd).trans st_chk).trans st_s5).trans st_rbc).trans st_irb)
                (by dsimp only [b_sg_lit_imm_call.res, b_sg_lit_imm_chk.res, b_sg_lit_imm_s5.res, b_sg_lit_imm_rb.res])
                (by dsimp only [b_sg_lit_imm_call.res, b_sg_lit_imm_chk.res, b_sg_lit_imm_s5.res, b_sg_lit_imm_rb.res]),
              him6_pc, him6_a1, himm_eq.symm,
              him6_boot.2.2.2.2.1.trans (by simp only [him5, him4, him3, Result.toState_getReg, b_sg_lit_imm_rb.res, b_sg_lit_imm_s5.res, b_sg_lit_imm_chk.res, RegFile.get, E.eval]; exact him2_boot.2.2.2.2.1.trans hl6_s8),
              him6_boot.1.trans (by simp only [him5, him4, him3, Result.toState_getReg, b_sg_lit_imm_rb.res, b_sg_lit_imm_s5.res, b_sg_lit_imm_chk.res, RegFile.get, E.eval]; exact him2_boot.1.trans hl6_sp),
              him6_boot.2.1.trans (by simp only [him5, him4, him3, Result.toState_getReg, b_sg_lit_imm_rb.res, b_sg_lit_imm_s5.res, b_sg_lit_imm_chk.res, RegFile.get, E.eval]; exact him2_boot.2.1.trans hl6_s0),
              him6_boot.2.2.1.trans (by simp only [him5, him4, him3, Result.toState_getReg, b_sg_lit_imm_rb.res, b_sg_lit_imm_s5.res, b_sg_lit_imm_chk.res, RegFile.get, E.eval]; exact him2_boot.2.2.1.trans hl6_s1),
              him6_boot.2.2.2.1.2.trans (by simp only [him5, him4, him3, Result.toState_getReg, b_sg_lit_imm_rb.res, b_sg_lit_imm_s5.res, b_sg_lit_imm_chk.res, RegFile.get, E.eval]; exact him2_boot.2.2.2.1.2),
              { posLe := him6_bs.posLe, bsEq := him6_bs.bsEq, bufLt := him6_bs.bufLt, remLe := him6_bs.remLe,
                s2 := him6_bs.s2, s3 := him6_bs.s3, s4 := him6_bs.s4, a2 := him6_bs.a2 },
              fun a => (him6_mem a).trans (him5_mem a)⟩
        · rw [if_neg (by omega), if_pos ⟨hwide.1, by omega⟩] at himm_call
          cases hrb : sgReadBitsWord (sym &&& 31) 0xfffffffffffffffe#64 st' with
          | none => rw [hrb] at himm_call; cases himm_call
          | some prb =>
            rcases prb with ⟨imm0, st''⟩
            rw [hrb] at himm_call
            simp only [Bind.bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at himm_call
            obtain ⟨himm_eq, rfl⟩ := himm_call
            have him4_pc : him4.pc = SG_PV 104 := by
              simp only [him4, Result.toState_pc, b_sg_lit_imm_s5.res, E.eval, BinOp.eval, CmpOp.eval,
                him3_a1, imm_s5_pos_chk sym hwide.1 hwide.2, decide_eq_false hpos]; decide
            have st_neg := sgVmBlk b_sg_lit_imm_neg (by decide) him4 him4_pc trivial
            set him4b := b_sg_lit_imm_neg.res.toState him4
            have him4b_pc : him4b.pc = SG_PV 105 := by
              simp only [him4b, Result.toState_pc, b_sg_lit_imm_neg.res, E.eval]; decide
            have st_rbc := sgVmBlk b_sg_lit_imm_rb (by decide) him4b him4b_pc trivial
            set him5 := b_sg_lit_imm_rb.res.toState him4b
            have him5_mem : ∀ a, him5.getMem a = hl6.getMem a := fun a => by
              simp only [him5, him4b, him4, him3, Result.toState_getMem, b_sg_lit_imm_rb.res, b_sg_lit_imm_neg.res, b_sg_lit_imm_s5.res, b_sg_lit_imm_chk.res, memEval]
              exact (him2_mem a).trans (by simp only [him1, Result.toState_getMem, b_sg_lit_imm_call.res, memEval])
            have him5_bs : SgBitStAt him5 st' :=
              { posLe := him2_bs.posLe, bsEq := him2_bs.bsEq, bufLt := him2_bs.bufLt, remLe := him2_bs.remLe,
                s2 := by simp only [him5, him4b, him4, him3, Result.toState_getReg, b_sg_lit_imm_rb.res, b_sg_lit_imm_neg.res, b_sg_lit_imm_s5.res, b_sg_lit_imm_chk.res, RegFile.get, E.eval]; exact him2_bs.s2
                s3 := by simp only [him5, him4b, him4, him3, Result.toState_getReg, b_sg_lit_imm_rb.res, b_sg_lit_imm_neg.res, b_sg_lit_imm_s5.res, b_sg_lit_imm_chk.res, RegFile.get, E.eval]; exact him2_bs.s3
                s4 := by simp only [him5, him4b, him4, him3, Result.toState_getReg, b_sg_lit_imm_rb.res, b_sg_lit_imm_neg.res, b_sg_lit_imm_s5.res, b_sg_lit_imm_chk.res, RegFile.get, E.eval]; exact him2_bs.s4
                a2 := by simp only [him5, him4b, him4, him3, Result.toState_getReg, b_sg_lit_imm_rb.res, b_sg_lit_imm_neg.res, b_sg_lit_imm_s5.res, b_sg_lit_imm_chk.res, RegFile.get, E.eval]; exact him2_bs.a2 }
            have him5_pc : him5.pc = SG_PV 51 := by
              simp only [him5, Result.toState_pc, b_sg_lit_imm_rb.res, E.eval]; decide
            have him5_ra : him5.getReg .x1 = SG_PV 106 := by
              simp only [him5, Result.toState_getReg, b_sg_lit_imm_rb.res, RegFile.get, E.eval]; decide
            have him5_a7 : him5.getReg .x17 = BitVec.ofNat 64 (sym &&& 31) := by
              simp only [him5, him4b, Result.toState_getReg, b_sg_lit_imm_rb.res, b_sg_lit_imm_neg.res, RegFile.get, E.eval]; exact him4_a7
            have him5_a1 : him5.getReg .x11 = 0xfffffffffffffffe#64 := by
              simp only [him5, him4b, Result.toState_getReg, b_sg_lit_imm_rb.res, b_sg_lit_imm_neg.res, RegFile.get, E.eval]
            obtain ⟨him6, krb, hkrb, st_irb, him6_pc, him6_a1, him6_bs, him6_boot, him6_mem⟩ :=
              step_read_bits_app (retpc := SG_PV 106) (by omega)
                (hl6_blob.of_mem_eq (h' := him5) him5_mem) him5_bs hrb him5_pc him5_a7 him5_a1 him5_ra (by decide)
            exact ⟨him6, 2 + kimd + 2 + 4 + 1 + 1 + krb, imm0, by omega,
              Steps.of_eq ((((((st_imc.trans st_imd).trans st_chk).trans st_s5).trans st_neg).trans st_rbc).trans st_irb)
                (by dsimp only [b_sg_lit_imm_call.res, b_sg_lit_imm_chk.res, b_sg_lit_imm_s5.res, b_sg_lit_imm_neg.res, b_sg_lit_imm_rb.res])
                (by dsimp only [b_sg_lit_imm_call.res, b_sg_lit_imm_chk.res, b_sg_lit_imm_s5.res, b_sg_lit_imm_neg.res, b_sg_lit_imm_rb.res]),
              him6_pc, him6_a1, himm_eq.symm,
              him6_boot.2.2.2.2.1.trans (by simp only [him5, him4b, him4, him3, Result.toState_getReg, b_sg_lit_imm_rb.res, b_sg_lit_imm_neg.res, b_sg_lit_imm_s5.res, b_sg_lit_imm_chk.res, RegFile.get, E.eval]; exact him2_boot.2.2.2.2.1.trans hl6_s8),
              him6_boot.1.trans (by simp only [him5, him4b, him4, him3, Result.toState_getReg, b_sg_lit_imm_rb.res, b_sg_lit_imm_neg.res, b_sg_lit_imm_s5.res, b_sg_lit_imm_chk.res, RegFile.get, E.eval]; exact him2_boot.1.trans hl6_sp),
              him6_boot.2.1.trans (by simp only [him5, him4b, him4, him3, Result.toState_getReg, b_sg_lit_imm_rb.res, b_sg_lit_imm_neg.res, b_sg_lit_imm_s5.res, b_sg_lit_imm_chk.res, RegFile.get, E.eval]; exact him2_boot.2.1.trans hl6_s0),
              him6_boot.2.2.1.trans (by simp only [him5, him4b, him4, him3, Result.toState_getReg, b_sg_lit_imm_rb.res, b_sg_lit_imm_neg.res, b_sg_lit_imm_s5.res, b_sg_lit_imm_chk.res, RegFile.get, E.eval]; exact him2_boot.2.2.1.trans hl6_s1),
              him6_boot.2.2.2.1.2.trans (by simp only [him5, him4b, him4, him3, Result.toState_getReg, b_sg_lit_imm_rb.res, b_sg_lit_imm_neg.res, b_sg_lit_imm_s5.res, b_sg_lit_imm_chk.res, RegFile.get, E.eval]; exact him2_boot.2.2.2.1.2),
              { posLe := him6_bs.posLe, bsEq := him6_bs.bsEq, bufLt := him6_bs.bufLt, remLe := him6_bs.remLe,
                s2 := him6_bs.s2, s3 := him6_bs.s3, s4 := him6_bs.s4, a2 := him6_bs.a2 },
              fun a => (him6_mem a).trans (him5_mem a)⟩
      · rw [if_neg (by omega), if_neg (by omega)] at himm_call
        simp only [Bind.bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at himm_call
        obtain ⟨himm_eq, rfl⟩ := himm_call
        have him3_pc : him3.pc = SG_PV 106 := by
          simp only [him3, Result.toState_pc, b_sg_lit_imm_chk.res, E.eval, BinOp.eval, CmpOp.eval,
            him2_a1, imm_wide_branch_all sym hsym_lt, decide_eq_true (by omega : ¬(128 ≤ sym ∧ sym < 192))]; decide
        exact ⟨him3, 2 + kimd + 2, (BitVec.ofNat 8 sym).signExtend 64, by omega,
          Steps.of_eq ((st_imc.trans st_imd).trans st_chk)
            (by dsimp only [b_sg_lit_imm_call.res, b_sg_lit_imm_chk.res])
            (by dsimp only [b_sg_lit_imm_call.res, b_sg_lit_imm_chk.res]),
          him3_pc, him2_a1, himm_eq.symm,
          him2_boot.2.2.2.2.1.trans hl6_s8,
          him2_boot.1.trans hl6_sp,
          him2_boot.2.1.trans hl6_s0,
          him2_boot.2.2.1.trans hl6_s1,
          him2_boot.2.2.2.1.2,
          { posLe := him2_bs.posLe, bsEq := him2_bs.bsEq, bufLt := him2_bs.bufLt, remLe := him2_bs.remLe,
            s2 := him2_bs.s2, s3 := him2_bs.s3, s4 := him2_bs.s4, a2 := him2_bs.a2 },
          him2_mem⟩
    obtain ⟨hsc, ksc, imm0, hksc, st_sc, hsc_pc, hsc_a1, himm_eq, hsc_s8, hsc_sp, hsc_s0, hsc_s1, hsc_s6, hsc_bs, hsc_mem⟩ := hreach_scale
    have st_scale := sgVmBlk b_sg_lit_scale (by decide) hsc hsc_pc trivial
    set h82 := b_sg_lit_scale.res.toState hsc
    have h82_a1 : h82.getReg .x11 = imm := by
      change hsc.getReg .x11 <<<
        ((776#64 >>> ((hsc.getReg .x24).toNat % 64)).toNat % 64) = _
      rw [hsc_a1, hsc_s8, sg_imm_scale_shift_nat fl14 hfl14, himm_eq]
    exact ⟨h82, ksc + 3, by omega,
      Steps.of_eq (st_sc.trans st_scale) (by dsimp only [b_sg_lit_scale.res]) (by dsimp only [b_sg_lit_scale.res]),
      rfl, h82_a1, hsc_sp, hsc_s0, hsc_s1, hsc_s6,
      { posLe := hsc_bs.posLe, bsEq := hsc_bs.bsEq, bufLt := hsc_bs.bufLt, remLe := hsc_bs.remLe,
        s2 := hsc_bs.s2, s3 := hsc_bs.s3, s4 := hsc_bs.s4, a2 := hsc_bs.a2 },
      hsc_mem⟩

private theorem step_boot_lit_m4 {h0 h7 : MachineState} {acc : List (Option Word)} {st1 st2 : SgBitSt}
    {opB flB : Byte} {rd8 lastD : Nat}
    (hlen : acc.length < SG_N_UOPS)
    (hinv : SgBootInv h7 h0 acc st1 lastD)
    (h7_pc : h7.pc = SG_PV 74)
    (h7_s8 : h7.getReg .x24 = BitVec.ofNat 64 flB.toNat)
    (h7_s9 : h7.getReg .x25 = opB.signExtend 64)
    (hrd_call : (if (flB.toNat &&& 16) ≠ 0 then sgRegDecode sgTRegCnts (prevRdOf acc) st1
      else if (flB.toNat &&& 96) = 64 then some (SG_RA_SLOT8, st1) else some (0, st1)) = some (rd8, st2)) :
    ∃ hm k_m rd_cur, k_m ≤ 200 ∧ Steps emuSignImage h7 k_m k_m hm ∧
      hm.pc = SG_PV 79 ∧ rd_cur < 256 ∧
      ((flB.toNat &&& 16) ≠ 0 → rd_cur = rd8 ∧ (hm.getReg .x14).truncate 8 = BitVec.ofNat 8 rd8) ∧
      ((flB.toNat &&& 16) = 0 → rd_cur = 0) ∧
      hm.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE ∧
      hm.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) ∧
      hm.getReg .x9 = 0xfd87a8#64 ∧
      hm.getReg .x22 = h7.getReg .x22 ∧
      hm.getReg .x24 = BitVec.ofNat 64 flB.toNat ∧ hm.getReg .x25 = BitVec.ofNat 64 flB.toNat &&& 16#64 ∧
      SgBitStAt hm st2 ∧
      (∀ a, hm.getMem a =
        if a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then
          replaceByte (replaceByte 0#64 0 (BitVec.ofNat 8 opB.toNat)) 1 (BitVec.ofNat 8 rd_cur)
        else h7.getMem a) := by
  obtain ⟨hv0, hv1, hv2, hv3, hv4, hmod⟩ := boot_slot_valid acc.length hlen
  have hht := uops_slot_toNat acc.length hlen
  have hadd : ∀ (c : Nat), c ≤ 4 →
      (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + BitVec.ofNat 64 c).toNat = 0xfd0000 + 8 * acc.length + c := by
    intro c hc; unfold SG_N_UOPS at hlen
    rw [BitVec.toNat_add, hht, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega : 0xfd0000 + 8 * acc.length + c < 2 ^ 64)
  have hal0 : alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length)) = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, hht]; omega
  have hal1 : alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 1#64) = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, hadd 1 (by omega), hht]; omega
  have hal2 : alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 2#64) = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, hadd 2 (by omega), hht]; omega
  have hal3 : alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 3#64) = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, hadd 3 (by omega), hht]; omega
  have hal4 : alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 4#64) = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, hadd 4 (by omega), hht]; omega
  have hbo0 : (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length)).toNat % 8 = 0 := hmod
  have hbo1 : (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 1#64).toNat % 8 = 1 := by rw [hadd 1 (by omega)]; omega
  have hbo2 : (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 2#64).toNat % 8 = 2 := by rw [hadd 2 (by omega)]; omega
  have hbo3 : (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 3#64).toNat % 8 = 3 := by rw [hadd 3 (by omega)]; omega
  have hwo4 : ((SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 4#64).toNat / 4) % 2 = 1 := by rw [hadd 4 (by omega)]; omega
  have hcur_zero : h7.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length)) = 0#64 :=
    hinv.zeroTail acc.length (le_refl _) hlen
  -- Step 1: store op byte at offset 0 and test bit 0 (SG_PV 60..40)
  have hobl_op : b_sg_lit_op.res.obligs h7 := by
    simp only [Result.obligs, b_sg_lit_op.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      hinv.s0, BitVec.add_zero]; exact ⟨hmod, hv0⟩
  have st_op := sgVmBlk b_sg_lit_op (by decide) h7 h7_pc hobl_op
  set hl1 := b_sg_lit_op.res.toState h7
  have hl1_mem : ∀ a, hl1.getMem a =
      if a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then
        replaceByte 0#64 0 (BitVec.ofNat 8 opB.toNat)
      else h7.getMem a := by
    intro a
    simp only [hl1, Result.toState_getMem, b_sg_lit_op.res, memEval, Addr.eval, E.eval, BinOp.eval, StoreKind.merge,
      hinv.s0, h7_s9, BitVec.add_zero, hal0, hbo0, hcur_zero, signExtend_byte_truncate8]
    have htr : opB = BitVec.ofNat 8 opB.toNat := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
    rw [← htr]
  -- First handle rd decode (SG_PV 63..42 -> SG_PV 65)
  have hreach_m4 :
      ∃ hm k_m rd_cur, k_m ≤ 200 ∧ Steps emuSignImage h7 k_m k_m hm ∧
        hm.pc = SG_PV 79 ∧ rd_cur < 256 ∧
        ((flB.toNat &&& 16) ≠ 0 → rd_cur = rd8 ∧ (hm.getReg .x14).truncate 8 = BitVec.ofNat 8 rd8) ∧
        ((flB.toNat &&& 16) = 0 → rd_cur = 0) ∧
        hm.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE ∧
        hm.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) ∧
        hm.getReg .x9 = 0xfd87a8#64 ∧
        hm.getReg .x22 = h7.getReg .x22 ∧
        hm.getReg .x24 = BitVec.ofNat 64 flB.toNat ∧ hm.getReg .x25 = BitVec.ofNat 64 flB.toNat &&& 16#64 ∧
        SgBitStAt hm st2 ∧
        (∀ a, hm.getMem a =
          if a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then
            replaceByte (replaceByte 0#64 0 (BitVec.ofNat 8 opB.toNat)) 1 (BitVec.ofNat 8 rd_cur)
          else h7.getMem a) := by
    by_cases hf1 : (flB.toNat &&& 16) ≠ 0
    · rw [if_pos hf1] at hrd_call
      have hl1_pc : hl1.pc = SG_PV 77 := by
        simp only [hl1, Result.toState_pc, b_sg_lit_op.res, E.eval, BinOp.eval, CmpOp.eval, h7_s8]
        rw [byte_flag_eq0 flB.toNat flB.isLt 16 (by decide), decide_eq_false hf1]; decide
      have st_rdc := sgVmBlk b_sg_lit_rd_call (by decide) hl1 hl1_pc trivial
      set hrc := b_sg_lit_rd_call.res.toState hl1
      have hrc_mem : ∀ a, hrc.getMem a = hl1.getMem a := fun _ => rfl
      have hrc_blob : SgBlobAt hrc := hinv.blob.of_set_uop (idx := acc.length) hlen (fun a hne => by rw [hrc_mem, hl1_mem, if_neg hne])
      have hrc_bs : SgBitStAt hrc st1 :=
        { posLe := hinv.bs.posLe, bsEq := hinv.bs.bsEq, bufLt := hinv.bs.bufLt, remLe := hinv.bs.remLe,
          s2 := hinv.bs.s2, s3 := hinv.bs.s3, s4 := hinv.bs.s4, a2 := hinv.bs.a2 }
      obtain ⟨hrd_s, krd, hkrd, st_rdh, hrd_pc, hrd_a0, hrd_lt, hrd_bs, hrd_boot, hrd_mem⟩ :=
        step_huff_reg (retpc := SG_PV 78) hrc_blob hrc_bs hrd_call rfl hinv.sp rfl (by decide)
          (by change accessValid (h7.getReg .x8 + 0xfffffffffffffff9#64) 1 = true; rw [hinv.s0]; exact prev_rd_valid acc.length hlen)
          (by change hrc.getByte (h7.getReg .x8 + 0xfffffffffffffff9#64) = _; rw [hinv.s0]; unfold MachineState.getByte
              rw [hrc_mem, hl1_mem, if_neg (prev_rd_ne_cur acc.length hlen)]; exact (prev_rd_read hlen hinv).1)
          (prev_rd_read hlen hinv).2
      have hobl_rdst : b_sg_lit_rd_st.res.obligs hrd_s := by
        simp only [Result.obligs, b_sg_lit_rd_st.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          hrd_boot.2.1.trans hinv.s0]; exact ⟨hmod, hv1⟩
      have st_rdst := sgVmBlk b_sg_lit_rd_st (by decide) hrd_s hrd_pc hobl_rdst
      set hm := b_sg_lit_rd_st.res.toState hrd_s
      refine ⟨hm, 3 + 1 + krd + 1, rd8, by omega,
        Steps.of_eq (((st_op.trans st_rdc).trans st_rdh).trans st_rdst) (by dsimp only [b_sg_lit_op.res, b_sg_lit_rd_call.res, b_sg_lit_rd_st.res]) (by dsimp only [b_sg_lit_op.res, b_sg_lit_rd_call.res, b_sg_lit_rd_st.res]),
        rfl, hrd_lt, fun _ => ⟨rfl, hrd_a0⟩, fun h => absurd h hf1,
        hrd_boot.1.trans hinv.sp, hrd_boot.2.1.trans hinv.s0, hrd_boot.2.2.1.trans hinv.s1,
        hrd_boot.2.2.2.1.2,
        hrd_boot.2.2.2.2.1.trans h7_s8,
        hrd_boot.2.2.2.2.2.trans (by change h7.getReg .x24 &&& 16#64 = _; rw [h7_s8]),
        { posLe := hrd_bs.posLe, bsEq := hrd_bs.bsEq, bufLt := hrd_bs.bufLt, remLe := hrd_bs.remLe,
          s2 := hrd_bs.s2, s3 := hrd_bs.s3, s4 := hrd_bs.s4, a2 := hrd_bs.a2 },
        fun a => ?_⟩
      simp only [hm, Result.toState_getMem, b_sg_lit_rd_st.res, memEval, Addr.eval, E.eval, BinOp.eval, StoreKind.merge,
        hrd_boot.2.1.trans hinv.s0, hal1, hbo1, hrd_a0, BitVec.add_zero]
      rw [hrd_mem, hrc_mem, hl1_mem, if_pos rfl, hrd_mem, hrc_mem, hl1_mem]
      by_cases he : a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) <;> simp [he]
    · rw [if_neg hf1] at hrd_call
      have hst2_eq : st2 = st1 := by split at hrd_call <;> (simp only [Option.some.injEq, Prod.mk.injEq] at hrd_call; exact hrd_call.2.symm)
      subst hst2_eq
      have hl1_pc : hl1.pc = SG_PV 79 := by
        simp only [hl1, Result.toState_pc, b_sg_lit_op.res, E.eval, BinOp.eval, CmpOp.eval, h7_s8]
        rw [byte_flag_eq0 flB.toNat flB.isLt 16 (by decide), decide_eq_true (by omega)]; decide
      refine ⟨hl1, 3, 0, by omega, Steps.of_eq st_op (by dsimp only [b_sg_lit_op.res]) (by dsimp only [b_sg_lit_op.res]), hl1_pc, by decide, fun h => absurd h hf1, fun _ => rfl,
        hinv.sp, hinv.s0, hinv.s1, rfl, h7_s8, (by change h7.getReg .x24 &&& 16#64 = _; rw [h7_s8]),
        { posLe := hinv.bs.posLe, bsEq := hinv.bs.bsEq, bufLt := hinv.bs.bufLt, remLe := hinv.bs.remLe,
          s2 := hinv.bs.s2, s3 := hinv.bs.s3, s4 := hinv.bs.s4, a2 := hinv.bs.a2 },
        fun a => ?_⟩
      rw [hl1_mem]
      split
      · symm; exact replaceByte_zero_noop _ 1 (by decide) (by rw [extractByte_replaceByte_ne _ 0 1 _ (by decide) (by decide) (by decide)]; rfl)
      · rfl
  exact hreach_m4

private theorem step_boot_lit_rs1_huff {h0 h7 hr2 : MachineState} {acc : List (Option Word)} {st1 st2 st3 : SgBitSt}
    {opB flB : Byte} {rd_cur rs1_8 k2 lastD : Nat}
    (hlen : acc.length < SG_N_UOPS)
    (hinv : SgBootInv h7 h0 acc st1 lastD)
    (hmod : (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length)).toNat % 8 = 0)
    (hv2 : accessValid (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 2#64) 1 = true)
    (hal2 : alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 2#64) = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length))
    (hbo2 : (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 2#64).toNat % 8 = 2)
    (hrs1_call : sgRegDecode sgTRegCnts (prevRdOf acc) st2 = some (rs1_8, st3))
    (hk2 : k2 ≤ 210) (st_to_hr2 : Steps emuSignImage h7 k2 k2 hr2)
    (hr2_pc : hr2.pc = SG_PV 88) (hrc_lt : rd_cur < 256)
    (hr2_sp : hr2.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE)
    (hr2_s0 : hr2.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length))
    (hr2_s1 : hr2.getReg .x9 = 0xfd87a8#64)
    (hr2_s6 : hr2.getReg .x22 = h7.getReg .x22)
    (hr2_s8 : hr2.getReg .x24 = BitVec.ofNat 64 flB.toNat)
    (hr2_bs : SgBitStAt hr2 st2)
    (hr2_mem : ∀ a, hr2.getMem a =
      if a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then
        replaceByte (replaceByte 0#64 0 (BitVec.ofNat 8 opB.toNat)) 1 (BitVec.ofNat 8 rd_cur)
      else h7.getMem a) :
    ∃ hl4 k4, k4 ≤ 420 ∧ Steps emuSignImage h7 k4 k4 hl4 ∧
      hl4.pc = SG_PV 90 ∧ rd_cur < 256 ∧ rs1_8 < 256 ∧
      hl4.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE ∧
      hl4.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) ∧
      hl4.getReg .x9 = 0xfd87a8#64 ∧
      hl4.getReg .x22 = h7.getReg .x22 ∧
      hl4.getReg .x24 = BitVec.ofNat 64 flB.toNat ∧
      SgBitStAt hl4 st3 ∧
      (∀ a, hl4.getMem a =
        if a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then
          replaceByte (replaceByte (replaceByte 0#64 0 (BitVec.ofNat 8 opB.toNat)) 1 (BitVec.ofNat 8 rd_cur)) 2 (BitVec.ofNat 8 rs1_8)
        else h7.getMem a) := by
  have st_r1call := sgVmBlk b_sg_lit_rs1_call (by decide) hr2 hr2_pc trivial
  set hr3 := b_sg_lit_rs1_call.res.toState hr2
  have hr3_mem : ∀ a, hr3.getMem a = hr2.getMem a := fun _ => rfl
  have hr3_blob : SgBlobAt hr3 := hinv.blob.of_set_uop (idx := acc.length) hlen (fun a hne => by rw [hr3_mem, hr2_mem, if_neg hne])
  have hr3_bs : SgBitStAt hr3 st2 :=
    { posLe := hr2_bs.posLe, bsEq := hr2_bs.bsEq, bufLt := hr2_bs.bufLt, remLe := hr2_bs.remLe,
      s2 := hr2_bs.s2, s3 := hr2_bs.s3, s4 := hr2_bs.s4, a2 := hr2_bs.a2 }
  have hr3_pc : hr3.pc = SG_PC_HUFF_REG := by simp only [hr3, Result.toState_pc, b_sg_lit_rs1_call.res, E.eval]; decide
  have hr3_ra : hr3.getReg .x1 = SG_PV 89 := by simp only [hr3, Result.toState_getReg, b_sg_lit_rs1_call.res, RegFile.get, E.eval]; decide
  have hr3_sp : hr3.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE := hr2_sp
  obtain ⟨hr4, kr1, hkr1, st_r1h, hr4_pc, hr4_a0, hr4_lt, hr4_bs, hr4_boot, hr4_mem⟩ :=
    step_huff_reg (retpc := SG_PV 89) hr3_blob hr3_bs hrs1_call hr3_pc hr3_sp hr3_ra (by decide)
      (by change accessValid (hr2.getReg .x8 + 0xfffffffffffffff9#64) 1 = true; rw [hr2_s0]; exact prev_rd_valid acc.length hlen)
      (by change hr3.getByte (hr2.getReg .x8 + 0xfffffffffffffff9#64) = _; rw [hr2_s0]; unfold MachineState.getByte
          rw [hr3_mem, hr2_mem, if_neg (prev_rd_ne_cur acc.length hlen)]; exact (prev_rd_read hlen hinv).1)
      (prev_rd_read hlen hinv).2
  have hobl_st : b_sg_lit_rs1_st.res.obligs hr4 := by
    simp only [Result.obligs, b_sg_lit_rs1_st.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      hr4_boot.2.1.trans hr2_s0]; exact ⟨hmod, hv2⟩
  have st_r1st := sgVmBlk b_sg_lit_rs1_st (by decide) hr4 hr4_pc hobl_st
  set hl4 := b_sg_lit_rs1_st.res.toState hr4
  have hl4_pc : hl4.pc = SG_PV 90 := by simp only [hl4, Result.toState_pc, b_sg_lit_rs1_st.res, E.eval]; decide
  refine ⟨hl4, k2 + 1 + kr1 + 1, by omega,
    Steps.of_eq (((st_to_hr2.trans st_r1call).trans st_r1h).trans st_r1st) (by dsimp only [b_sg_lit_rs1_call.res, b_sg_lit_rs1_st.res]) (by dsimp only [b_sg_lit_rs1_call.res, b_sg_lit_rs1_st.res]),
    hl4_pc, hrc_lt, hr4_lt,
    hr4_boot.1.trans hr2_sp, hr4_boot.2.1.trans hr2_s0, hr4_boot.2.2.1.trans hr2_s1,
    hr4_boot.2.2.2.1.2.trans hr2_s6,
    hr4_boot.2.2.2.2.1.trans hr2_s8,
    { posLe := hr4_bs.posLe, bsEq := hr4_bs.bsEq, bufLt := hr4_bs.bufLt, remLe := hr4_bs.remLe,
      s2 := hr4_bs.s2, s3 := hr4_bs.s3, s4 := hr4_bs.s4, a2 := hr4_bs.a2 },
    fun a => ?_⟩
  simp only [hl4, Result.toState_getMem, b_sg_lit_rs1_st.res, memEval, Addr.eval, E.eval, BinOp.eval, StoreKind.merge,
    hr4_boot.2.1.trans hr2_s0, hal2, hbo2, hr4_a0, BitVec.add_zero]
  rw [hr4_mem, hr3_mem, hr2_mem, if_pos rfl, hr4_mem, hr3_mem, hr2_mem]
  by_cases he : a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) <;> simp [he]

private theorem m4_mode_zero (b : Byte) (h : b.toNat &&& 96 ≠ 64) :
    (!BitVec.slt 0#64 (BitVec.ofNat 64 b.toNat &&& 96#64)) = decide (b.toNat &&& 32 = 0) := by
  revert h b; decide

private theorem m4_mode_huff (b : Byte) :
    BitVec.ult (BitVec.ofNat 64 b.toNat &&& 96#64) 64#64 = decide (b.toNat &&& 64 = 0) := by
  revert b; decide

private theorem fl_and64_eq_zero (b : Byte) (h96 : b.toNat &&& 96 ≠ 64) (h32 : b.toNat &&& 32 = 0) :
    b.toNat &&& 64 = 0 := by
  revert b h96 h32; decide

private theorem step_boot_lit_p1_rs1 {h0 h7 hm hm1 : MachineState} {acc : List (Option Word)} {st1 st2 st3 : SgBitSt}
    {opB flB : Byte} {rd8 rd_cur rs1_8 km lastD : Nat}
    (hlen : acc.length < SG_N_UOPS)
    (hinv : SgBootInv h7 h0 acc st1 lastD)
    (hmod : (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length)).toNat % 8 = 0)
    (hv2 : accessValid (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 2#64) 1 = true)
    (hal2 : alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 2#64) = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length))
    (hbo2 : (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 2#64).toNat % 8 = 2)
    (hrd_call : (if (flB.toNat &&& 16) ≠ 0 then sgRegDecode sgTRegCnts (prevRdOf acc) st1
      else if (flB.toNat &&& 96) = 64 then some (SG_RA_SLOT8, st1) else some (0, st1)) = some (rd8, st2))
    (hrs1_call : (if (flB.toNat &&& 16) = 0 ∧ (flB.toNat &&& 96) = 64 then some (0, st2)
      else if (flB.toNat &&& 64) ≠ 0 then
        if (flB.toNat &&& 32) = 0 then some (rd8, st2)
        else some (prevRs1Of acc, st2)
      else if (flB.toNat &&& 32) ≠ 0 then sgRegDecode sgTRegCnts (prevRdOf acc) st2 else some (0, st2)) = some (rs1_8, st3))
    (hkm : km ≤ 200) (st_m : Steps emuSignImage h7 km km hm)
    (hrc_lt : rd_cur < 256)
    (hrc1 : (flB.toNat &&& 16) ≠ 0 → rd_cur = rd8 ∧ (hm.getReg .x14).truncate 8 = BitVec.ofNat 8 rd8)
    (hrc0 : (flB.toNat &&& 16) = 0 → rd_cur = 0)
    (hm_sp : hm.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE)
    (hm_s0 : hm.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length))
    (hm_s1 : hm.getReg .x9 = 0xfd87a8#64)
    (hm_s6 : hm.getReg .x22 = h7.getReg .x22)
    (hm_s8 : hm.getReg .x24 = BitVec.ofNat 64 flB.toNat)
    (hm_bs : SgBitStAt hm st2)
    (hm_mem : ∀ a, hm.getMem a =
      if a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then
        replaceByte (replaceByte 0#64 0 (BitVec.ofNat 8 opB.toNat)) 1 (BitVec.ofNat 8 rd_cur)
      else h7.getMem a)
    (st_m4a : Steps emuSignImage hm 3 3 hm1)
    (h_hm1 : hm1 = b_sg_lit_m4_a.res.toState hm)
    (hm1_s8 : hm1.getReg .x24 = BitVec.ofNat 64 flB.toNat)
    (hm1_s0 : hm1.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length))
    (hm1_mem : ∀ a, hm1.getMem a = hm.getMem a)
    (hf64 : ¬(flB.toNat &&& 96) = 64) :
    ∃ hl4 k4, k4 ≤ 420 ∧ Steps emuSignImage h7 k4 k4 hl4 ∧
      hl4.pc = SG_PV 90 ∧ rd8 < 256 ∧ rs1_8 < 256 ∧
      hl4.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE ∧
      hl4.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) ∧
      hl4.getReg .x9 = 0xfd87a8#64 ∧
      hl4.getReg .x22 = h7.getReg .x22 ∧
      hl4.getReg .x24 = BitVec.ofNat 64 flB.toNat ∧
      SgBitStAt hl4 st3 ∧
      (∀ a, hl4.getMem a =
        if a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then
          replaceByte (replaceByte (replaceByte 0#64 0 (BitVec.ofNat 8 opB.toNat)) 1 (BitVec.ofNat 8 rd8)) 2 (BitVec.ofNat 8 rs1_8)
        else h7.getMem a) := by
  have hrd_eq : rd_cur = rd8 := by
    by_cases hf1 : (flB.toNat &&& 16) ≠ 0
    · exact (hrc1 hf1).1
    · rw [if_neg hf1, if_neg hf64] at hrd_call
      simp only [Option.some.injEq, Prod.mk.injEq] at hrd_call
      rw [hrc0 (by omega), hrd_call.1]
  subst hrd_eq
  subst h_hm1
  have hm1_pc : (b_sg_lit_m4_a.res.toState hm).pc = SG_PV 85 := by
    simp only [Result.toState_pc, b_sg_lit_m4_a.res, E.eval, BinOp.eval, CmpOp.eval, hm_s8]
    rw [byte_and_6_eq4 flB.toNat flB.isLt, decide_eq_true hf64]; decide
  have hm1_t0 : (b_sg_lit_m4_a.res.toState hm).getReg .x5 = BitVec.ofNat 64 flB.toNat &&& 96#64 := by
    change hm.getReg .x24 &&& 96#64 = _; rw [hm_s8]
  have st_r1c := sgVmBlk b_sg_lit_rs1_chk (by decide) (b_sg_lit_m4_a.res.toState hm) hm1_pc trivial
  set hr1 := b_sg_lit_rs1_chk.res.toState (b_sg_lit_m4_a.res.toState hm)
  have hr1_s8 : hr1.getReg .x24 = BitVec.ofNat 64 flB.toNat := hm1_s8
  have hr1_mem : ∀ a, hr1.getMem a = hm.getMem a := fun a => hm1_mem a
  by_cases hf2 : (flB.toNat &&& 32) = 0
  · have hf4 : (flB.toNat &&& 64) = 0 := fl_and64_eq_zero flB hf64 hf2
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hrs1_call
    simp only [Option.some.injEq, Prod.mk.injEq] at hrs1_call
    obtain ⟨hrs1_eq, rfl⟩ := hrs1_call; subst hrs1_eq
    have hr1_pc : hr1.pc = SG_PV 90 := by
      simp only [hr1, Result.toState_pc, b_sg_lit_rs1_chk.res, E.eval, BinOp.eval, CmpOp.eval, hm1_t0]
      rw [m4_mode_zero flB hf64, decide_eq_true hf2]; decide
    refine ⟨hr1, km + 3 + 1, by omega,
      Steps.of_eq ((st_m.trans st_m4a).trans st_r1c) (by dsimp only [b_sg_lit_rs1_chk.res]) (by dsimp only [b_sg_lit_rs1_chk.res]),
      hr1_pc, hrc_lt, by decide, hm_sp, hm_s0, hm_s1, hm_s6, hr1_s8,
      { posLe := hm_bs.posLe, bsEq := hm_bs.bsEq, bufLt := hm_bs.bufLt, remLe := hm_bs.remLe,
        s2 := hm_bs.s2, s3 := hm_bs.s3, s4 := hm_bs.s4, a2 := hm_bs.a2 },
      fun a => ?_⟩
    rw [hr1_mem, hm_mem]
    split
    · symm; exact replaceByte_zero_noop _ 2 (by decide) (by
        rw [extractByte_replaceByte_ne _ 1 2 _ (by decide) (by decide) (by decide),
            extractByte_replaceByte_ne _ 0 2 _ (by decide) (by decide) (by decide)]; rfl)
    · rfl
  · rw [if_neg (by omega)] at hrs1_call
    have hr1_pc : hr1.pc = SG_PV 86 := by
      simp only [hr1, Result.toState_pc, b_sg_lit_rs1_chk.res, E.eval, BinOp.eval, CmpOp.eval, hm1_t0]
      rw [m4_mode_zero flB hf64, decide_eq_false hf2]; decide
    have hr1_s0 : hr1.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := hm1_s0
    have hobl_p : b_sg_lit_rs1_pchk.res.obligs hr1 := by
      simp only [Result.obligs, b_sg_lit_rs1_pchk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hr1_s0]
      exact ⟨hmod, prev_rs1_valid acc.length hlen⟩
    have st_r1p := sgVmBlk b_sg_lit_rs1_pchk (by decide) hr1 hr1_pc hobl_p
    set hr2 := b_sg_lit_rs1_pchk.res.toState hr1
    have hr1_t0 : hr1.getReg .x5 = BitVec.ofNat 64 flB.toNat &&& 96#64 := hm1_t0
    have hr1_t1 : hr1.getReg .x6 = 64#64 := rfl
    have hr2_s0 : hr2.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := hr1_s0
    have st_to_hr2 : Steps emuSignImage h7 (km + 3 + 1 + 2) (km + 3 + 1 + 2) hr2 :=
      Steps.of_eq (((st_m.trans st_m4a).trans st_r1c).trans st_r1p)
        (by dsimp only [b_sg_lit_rs1_chk.res, b_sg_lit_rs1_pchk.res])
        (by dsimp only [b_sg_lit_rs1_chk.res, b_sg_lit_rs1_pchk.res])
    have hr2_sp : hr2.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE := hm_sp
    have hr2_s1 : hr2.getReg .x9 = 0xfd87a8#64 := hm_s1
    have hr2_s6 : hr2.getReg .x22 = h7.getReg .x22 := hm_s6
    have hr2_s8 : hr2.getReg .x24 = BitVec.ofNat 64 flB.toNat := hr1_s8
    have hr2_bs : SgBitStAt hr2 st2 :=
      { posLe := hm_bs.posLe, bsEq := hm_bs.bsEq, bufLt := hm_bs.bufLt, remLe := hm_bs.remLe,
        s2 := hm_bs.s2, s3 := hm_bs.s3, s4 := hm_bs.s4, a2 := hm_bs.a2 }
    have hr2_mem : ∀ a, hr2.getMem a =
        if a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then
          replaceByte (replaceByte 0#64 0 (BitVec.ofNat 8 opB.toNat)) 1 (BitVec.ofNat 8 rd_cur)
        else h7.getMem a := fun a => (hr1_mem a).trans (hm_mem a)
    by_cases hf4 : (flB.toNat &&& 64) = 0
    · rw [if_neg (by omega), if_pos hf2] at hrs1_call
      have hr2_pc : hr2.pc = SG_PV 88 := by
        simp only [hr2, Result.toState_pc, b_sg_lit_rs1_pchk.res, E.eval, BinOp.eval, CmpOp.eval, hr1_t0, hr1_t1]
        rw [m4_mode_huff flB, decide_eq_true hf4]; decide
      exact step_boot_lit_rs1_huff hlen hinv hmod hv2 hal2 hbo2 hrs1_call (by omega) st_to_hr2 hr2_pc hrc_lt
        hr2_sp hr2_s0 hr2_s1 hr2_s6 hr2_s8 hr2_bs hr2_mem
    · rw [if_pos hf4, if_neg hf2] at hrs1_call
      simp only [Option.some.injEq, Prod.mk.injEq] at hrs1_call
      obtain ⟨hrs1_eq, rfl⟩ := hrs1_call
      have hr2_pc : hr2.pc = SG_PV 89 := by
        simp only [hr2, Result.toState_pc, b_sg_lit_rs1_pchk.res, E.eval, BinOp.eval, CmpOp.eval, hr1_t0, hr1_t1]
        rw [m4_mode_huff flB, decide_eq_false hf4]; decide
      have hprev_val : hr2.getReg .x14 = BitVec.ofNat 64 (prevRs1Of acc) := by
        have heval : hr2.getReg .x14 =
            (extractByte (hr1.getMem (hr1.getReg .x8 + 0xfffffffffffffff8#64)) 2).zeroExtend 64 := by
          simp only [hr2, Result.toState_getReg, b_sg_lit_rs1_pchk.res, RegFile.get, E.eval, BinOp.eval,
            UnOp.eval, LoadKind.fromWord, BitVec.zeroExtend_eq_setWidth]
        rw [heval, hr1_s0]
        have hne : SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 0xfffffffffffffff8#64 ≠
            SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := by
          rw [(prev_rs1_m8_eq acc.length hlen).1]
          exact prev_rs1_ne_cur acc.length hlen
        rw [hr1_mem, hm_mem, if_neg hne]; exact (prev_rs1_read hlen hinv).1
      have hprev_lt : prevRs1Of acc < 256 := (prev_rs1_read hlen hinv).2
      have hobl_st : b_sg_lit_rs1_st.res.obligs hr2 := by
        simp only [Result.obligs, b_sg_lit_rs1_st.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hr2_s0]; exact ⟨hmod, hv2⟩
      have st_r1st := sgVmBlk b_sg_lit_rs1_st (by decide) hr2 hr2_pc hobl_st
      set hl4 := b_sg_lit_rs1_st.res.toState hr2
      have hl4_pc : hl4.pc = SG_PV 90 := by simp only [hl4, Result.toState_pc, b_sg_lit_rs1_st.res, E.eval]; decide
      refine ⟨hl4, km + 3 + 1 + 2 + 1, by omega,
        Steps.of_eq (st_to_hr2.trans st_r1st) (by dsimp only [b_sg_lit_rs1_st.res]) (by dsimp only [b_sg_lit_rs1_st.res]),
        hl4_pc, hrc_lt, by rw [← hrs1_eq]; exact hprev_lt, hr2_sp, hr2_s0, hr2_s1, hr2_s6, hr2_s8,
        { posLe := hr2_bs.posLe, bsEq := hr2_bs.bsEq, bufLt := hr2_bs.bufLt, remLe := hr2_bs.remLe,
          s2 := hr2_bs.s2, s3 := hr2_bs.s3, s4 := hr2_bs.s4, a2 := hr2_bs.a2 },
        fun a => ?_⟩
      have htr : (BitVec.ofNat 64 (prevRs1Of acc)).truncate 8 = BitVec.ofNat 8 (prevRs1Of acc) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      simp only [hl4, Result.toState_getMem, b_sg_lit_rs1_st.res, memEval, Addr.eval, E.eval, BinOp.eval, StoreKind.merge,
        hr2_s0, hal2, hbo2, hprev_val, htr, BitVec.add_zero]
      rw [hr2_mem, if_pos rfl, hr2_mem, ← hrs1_eq]
      by_cases he : a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) <;> simp [he]

private theorem step_boot_lit_p1 {h0 h7 : MachineState} {acc : List (Option Word)} {st1 st2 st3 : SgBitSt}
    {opB flB : Byte} {rd8 rs1_8 lastD : Nat}
    (hlen : acc.length < SG_N_UOPS)
    (hinv : SgBootInv h7 h0 acc st1 lastD)
    (h7_pc : h7.pc = SG_PV 74)
    (h7_s8 : h7.getReg .x24 = BitVec.ofNat 64 flB.toNat)
    (h7_s9 : h7.getReg .x25 = opB.signExtend 64)
    (hfl_lo : (flB.toNat &&& 128) = 0)
    (hrd_call : (if (flB.toNat &&& 16) ≠ 0 then sgRegDecode sgTRegCnts (prevRdOf acc) st1
      else if (flB.toNat &&& 96) = 64 then some (SG_RA_SLOT8, st1) else some (0, st1)) = some (rd8, st2))
    (hrs1_call : (if (flB.toNat &&& 16) = 0 ∧ (flB.toNat &&& 96) = 64 then some (0, st2)
      else if (flB.toNat &&& 64) ≠ 0 then
        if (flB.toNat &&& 32) = 0 then some (rd8, st2)
        else some (prevRs1Of acc, st2)
      else if (flB.toNat &&& 32) ≠ 0 then sgRegDecode sgTRegCnts (prevRdOf acc) st2 else some (0, st2)) = some (rs1_8, st3)) :
    ∃ hl4 k4, k4 ≤ 420 ∧ Steps emuSignImage h7 k4 k4 hl4 ∧
      hl4.pc = SG_PV 90 ∧ rd8 < 256 ∧ rs1_8 < 256 ∧
      hl4.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE ∧
      hl4.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) ∧
      hl4.getReg .x9 = 0xfd87a8#64 ∧
      hl4.getReg .x22 = h7.getReg .x22 ∧
      hl4.getReg .x24 = BitVec.ofNat 64 flB.toNat ∧
      SgBitStAt hl4 st3 ∧
      (∀ a, hl4.getMem a =
        if a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then
          replaceByte (replaceByte (replaceByte 0#64 0 (BitVec.ofNat 8 opB.toNat)) 1 (BitVec.ofNat 8 rd8)) 2 (BitVec.ofNat 8 rs1_8)
        else h7.getMem a) := by
  obtain ⟨hv0, hv1, hv2, hv3, hv4, hmod⟩ := boot_slot_valid acc.length hlen
  have hht := uops_slot_toNat acc.length hlen
  have hadd : ∀ (c : Nat), c ≤ 4 →
      (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + BitVec.ofNat 64 c).toNat = 0xfd0000 + 8 * acc.length + c := by
    intro c hc; unfold SG_N_UOPS at hlen
    rw [BitVec.toNat_add, hht, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega : 0xfd0000 + 8 * acc.length + c < 2 ^ 64)
  have hal0 : alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length)) = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, hht]; omega
  have hal1 : alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 1#64) = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, hadd 1 (by omega), hht]; omega
  have hal2 : alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 2#64) = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, hadd 2 (by omega), hht]; omega
  have hal3 : alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 3#64) = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, hadd 3 (by omega), hht]; omega
  have hal4 : alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 4#64) = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, hadd 4 (by omega), hht]; omega
  have hbo0 : (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length)).toNat % 8 = 0 := hmod
  have hbo1 : (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 1#64).toNat % 8 = 1 := by rw [hadd 1 (by omega)]; omega
  have hbo2 : (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 2#64).toNat % 8 = 2 := by rw [hadd 2 (by omega)]; omega
  have hbo3 : (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 3#64).toNat % 8 = 3 := by rw [hadd 3 (by omega)]; omega
  have hwo4 : ((SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 4#64).toNat / 4) % 2 = 1 := by rw [hadd 4 (by omega)]; omega
  have hcur_zero : h7.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length)) = 0#64 :=
    hinv.zeroTail acc.length (le_refl _) hlen
  obtain ⟨hm, km, rd_cur, hkm, st_m, hm_pc, hrc_lt, hrc1, hrc0, hm_sp, hm_s0, hm_s1, hm_s6, hm_s8, hm_flag, hm_bs, hm_mem⟩ :=
  step_boot_lit_m4 hlen hinv h7_pc h7_s8 h7_s9 hrd_call
  -- Now handle lit_m4 (SG_PV 65..45): check (fl & 6) == 4
  have st_m4a := sgVmBlk b_sg_lit_m4_a (by decide) hm hm_pc trivial
  set hm1 := b_sg_lit_m4_a.res.toState hm
  have hm1_s8 : hm1.getReg .x24 = BitVec.ofNat 64 flB.toNat := hm_s8
  have hm1_s0 : hm1.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := hm_s0
  have hm1_mem : ∀ a, hm1.getMem a = hm.getMem a := fun _ => rfl
  by_cases hf64 : (flB.toNat &&& 96) = 64
  · have hm1_pc : hm1.pc = SG_PV 82 := by
      simp only [hm1, Result.toState_pc, b_sg_lit_m4_a.res, E.eval, BinOp.eval, CmpOp.eval, hm_s8]
      rw [byte_and_6_eq4 flB.toNat flB.isLt, decide_eq_false (by omega)]; decide
    have hm1_flag : hm1.getReg .x25 = BitVec.ofNat 64 flB.toNat &&& 16#64 := hm_flag
    have st_m4b := sgVmBlk b_sg_lit_m4_b (by decide) hm1 hm1_pc trivial
    set hm2 := b_sg_lit_m4_b.res.toState hm1
    have hm2_s0 : hm2.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := hm1_s0
    have hm2_mem : ∀ a, hm2.getMem a = hm.getMem a := fun _ => rfl
    by_cases hf1 : (flB.toNat &&& 16) ≠ 0
    · -- fl & 7 == 5: rs1 = rd (already in x10!) -> branch to SG_PV 89!
      have hm2_pc : hm2.pc = SG_PV 89 := by
        simp only [hm2, Result.toState_pc, b_sg_lit_m4_b.res, E.eval, BinOp.eval, CmpOp.eval, hm1_flag]
        rw [byte_flag_ne0 flB.toNat flB.isLt 16 (by decide), decide_eq_true hf1]; decide
      obtain ⟨hrd_eq, hx10⟩ := hrc1 hf1
      subst hrd_eq
      obtain ⟨hfl4, hfl2⟩ := and6_eq4_parts flB.toNat flB.isLt hf64
      rw [if_neg (by omega), if_pos hfl4, if_pos hfl2] at hrs1_call
      simp only [Option.some.injEq, Prod.mk.injEq] at hrs1_call
      obtain ⟨hrs1_eq, rfl⟩ := hrs1_call
      subst hrs1_eq
      have hobl_st : b_sg_lit_rs1_st.res.obligs hm2 := by
        simp only [Result.obligs, b_sg_lit_rs1_st.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hm2_s0]; exact ⟨hmod, hv2⟩
      have st_rs1st := sgVmBlk b_sg_lit_rs1_st (by decide) hm2 hm2_pc hobl_st
      set hl4 := b_sg_lit_rs1_st.res.toState hm2
      have hl4_pc : hl4.pc = SG_PV 90 := by simp only [hl4, Result.toState_pc, b_sg_lit_rs1_st.res, E.eval]; decide
      refine ⟨hl4, km + 3 + 1 + 1, by omega, Steps.of_eq (((st_m.trans st_m4a).trans st_m4b).trans st_rs1st) (by dsimp only [b_sg_lit_m4_a.res, b_sg_lit_m4_b.res, b_sg_lit_rs1_st.res]) (by dsimp only [b_sg_lit_m4_a.res, b_sg_lit_m4_b.res, b_sg_lit_rs1_st.res]),
        hl4_pc, hrc_lt, hrc_lt, hm_sp, hm_s0, hm_s1, hm_s6, hm_s8,
        { posLe := hm_bs.posLe, bsEq := hm_bs.bsEq, bufLt := hm_bs.bufLt, remLe := hm_bs.remLe,
          s2 := hm_bs.s2, s3 := hm_bs.s3, s4 := hm_bs.s4, a2 := hm_bs.a2 },
        fun a => ?_⟩
      have hm2_x14 : (hm2.getReg .x14).truncate 8 = BitVec.ofNat 8 rd_cur := hx10
      simp only [hl4, Result.toState_getMem, b_sg_lit_rs1_st.res, memEval, Addr.eval, E.eval, BinOp.eval, StoreKind.merge,
        hm2_s0, hal2, hbo2, hm2_x14, BitVec.add_zero]
      rw [hm2_mem, hm_mem, if_pos rfl, hm2_mem, hm_mem]
      by_cases he : a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) <;> simp [he]
    · -- fl & 7 == 4: rd = 8, rs1 = 0 -> fall into SG_PV 83..50 -> SG_PV 90!
      have hm2_pc : hm2.pc = SG_PV 83 := by
        simp only [hm2, Result.toState_pc, b_sg_lit_m4_b.res, E.eval, BinOp.eval, CmpOp.eval, hm1_flag]
        rw [byte_flag_ne0 flB.toNat flB.isLt 16 (by decide), decide_eq_false hf1]; decide
      have hrd_c0 := hrc0 (by omega)
      subst hrd_c0
      rw [if_neg hf1, if_pos hf64] at hrd_call
      simp only [Option.some.injEq, Prod.mk.injEq] at hrd_call
      obtain ⟨hrd8_eq, _⟩ := hrd_call; subst hrd8_eq
      rw [if_pos ⟨by omega, hf64⟩] at hrs1_call
      simp only [Option.some.injEq, Prod.mk.injEq] at hrs1_call
      obtain ⟨hrs1_eq, rfl⟩ := hrs1_call; subst hrs1_eq
      have hobl_c : b_sg_lit_m4_c.res.obligs hm2 := by
        simp only [Result.obligs, b_sg_lit_m4_c.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hm2_s0]; exact ⟨hmod, hv1⟩
      have st_m4c := sgVmBlk b_sg_lit_m4_c (by decide) hm2 hm2_pc hobl_c
      set hm3 := b_sg_lit_m4_c.res.toState hm2
      have hm3_pc : hm3.pc = SG_PV 85 := by simp only [hm3, Result.toState_pc, b_sg_lit_m4_c.res, E.eval]; decide
      have st_r1 := sgVmBlk b_sg_lit_rs1_chk (by decide) hm3 hm3_pc trivial
      set hl4 := b_sg_lit_rs1_chk.res.toState hm3
      have hl4_pc : hl4.pc = SG_PV 90 := by
        have hm3_t0 : hm3.getReg .x5 = 0xffffffffffffff68#64 := rfl
        simp only [hl4, Result.toState_pc, b_sg_lit_rs1_chk.res, E.eval, BinOp.eval, CmpOp.eval, hm3_t0]
        decide
      refine ⟨hl4, km + 3 + 1 + 2 + 1, by omega, Steps.of_eq ((((st_m.trans st_m4a).trans st_m4b).trans st_m4c).trans st_r1) (by dsimp only [b_sg_lit_m4_a.res, b_sg_lit_m4_b.res, b_sg_lit_m4_c.res, b_sg_lit_rs1_chk.res]) (by dsimp only [b_sg_lit_m4_a.res, b_sg_lit_m4_b.res, b_sg_lit_m4_c.res, b_sg_lit_rs1_chk.res]),
        hl4_pc, by decide, by decide, hm_sp, hm_s0, hm_s1, hm_s6, hm_s8,
        { posLe := hm_bs.posLe, bsEq := hm_bs.bsEq, bufLt := hm_bs.bufLt, remLe := hm_bs.remLe,
          s2 := hm_bs.s2, s3 := hm_bs.s3, s4 := hm_bs.s4, a2 := hm_bs.a2 },
        fun a => ?_⟩
      simp only [hl4, hm3, Result.toState_getMem, b_sg_lit_rs1_chk.res, b_sg_lit_m4_c.res, memEval, Addr.eval, E.eval, BinOp.eval, StoreKind.merge,
        hm2_s0, hal1, hbo1, BitVec.add_zero]
      rw [hm2_mem, hm_mem, if_pos rfl, hm2_mem, hm_mem]
      by_cases he : a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length)
      · rw [if_pos he, if_pos he]
        have hrb0 : replaceByte (replaceByte 0#64 0 (BitVec.ofNat 8 opB.toNat)) 1 0#8 =
            replaceByte 0#64 0 (BitVec.ofNat 8 opB.toNat) :=
          replaceByte_zero_noop _ 1 (by decide) (by rw [extractByte_replaceByte_ne _ 0 1 _ (by decide) (by decide) (by decide)]; rfl)
        rw [hrb0]
        have hrb2 : replaceByte (replaceByte (replaceByte 0#64 0 (BitVec.ofNat 8 opB.toNat)) 1 (BitVec.ofNat 8 SG_RA_SLOT8)) 2 0#8 =
            replaceByte (replaceByte 0#64 0 (BitVec.ofNat 8 opB.toNat)) 1 (BitVec.ofNat 8 SG_RA_SLOT8) :=
          replaceByte_zero_noop _ 2 (by decide) (by
            rw [extractByte_replaceByte_ne _ 1 2 _ (by decide) (by decide) (by decide),
                extractByte_replaceByte_ne _ 0 2 _ (by decide) (by decide) (by decide)]; rfl)
        rw [hrb2]; rfl
      · rw [if_neg he, if_neg he, if_neg he]
  · exact step_boot_lit_p1_rs1 hlen hinv hmod hv2 hal2 hbo2 hrd_call hrs1_call
      hkm st_m hrc_lt hrc1 hrc0 hm_sp hm_s0 hm_s1 hm_s6 hm_s8 hm_bs hm_mem st_m4a rfl hm1_s8 hm1_s0 hm1_mem hf64

private theorem step_boot_lit {h0 h7 : MachineState} {acc : List (Option Word)} {st1 st2 st3 st4 st5 : SgBitSt}
    {opB flB : Byte} {rd8 rs1_8 rs2_8 lastD : Nat} {imm : Word}
    (hlen : acc.length < SG_N_UOPS)
    (hinv : SgBootInv h7 h0 acc st1 lastD)
    (h7_pc : h7.pc = SG_PV 74)
    (h7_s8 : h7.getReg .x24 = BitVec.ofNat 64 flB.toNat)
    (h7_s9 : h7.getReg .x25 = opB.signExtend 64)
    (hfl_lo : (flB.toNat &&& 128) = 0)
    (hrd_call : (if (flB.toNat &&& 16) ≠ 0 then sgRegDecode sgTRegCnts (prevRdOf acc) st1
                 else if (flB.toNat &&& 96) = 64 then some (SG_RA_SLOT8, st1) else some (0, st1)) = some (rd8, st2))
    (hrs1_call : (if (flB.toNat &&& 16) = 0 ∧ (flB.toNat &&& 96) = 64 then some (0, st2)
                  else if (flB.toNat &&& 64) ≠ 0 then
                    if (flB.toNat &&& 32) = 0 then some (rd8, st2)
                    else some (prevRs1Of acc, st2)
                  else if (flB.toNat &&& 32) ≠ 0 then sgRegDecode sgTRegCnts (prevRdOf acc) st2 else some (0, st2)) = some (rs1_8, st3))
    (hrs2_call : (if (flB.toNat &&& 1) ≠ 0 then sgRegDecode sgTRegCnts (prevRdOf acc) st3 else some (0, st3)) = some (rs2_8, st4))
    (himm_call : (if (flB.toNat &&& 14) ≠ 0 then sgImmDecode sgTImm (flB.toNat &&& 14) st4
      else some (0#64, st4)) = some (imm, st5)) :
    ∃ h' k, k ≤ 1310 ∧ Steps emuSignImage h7 k k h' ∧
      h'.pc = SG_PV 112 ∧
      SgBootInv h' h0 (some (sgPackUop opB.toNat rd8 rs1_8 rs2_8 imm) :: acc) st5 lastD := by
  obtain ⟨hv0, hv1, hv2, hv3, hv4, hmod⟩ := boot_slot_valid acc.length hlen
  have hht := uops_slot_toNat acc.length hlen
  have hadd : ∀ (c : Nat), c ≤ 4 →
      (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + BitVec.ofNat 64 c).toNat = 0xfd0000 + 8 * acc.length + c := by
    intro c hc; unfold SG_N_UOPS at hlen
    rw [BitVec.toNat_add, hht, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega : 0xfd0000 + 8 * acc.length + c < 2 ^ 64)
  have hal0 : alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length)) = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, hht]; omega
  have hal1 : alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 1#64) = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, hadd 1 (by omega), hht]; omega
  have hal2 : alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 2#64) = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, hadd 2 (by omega), hht]; omega
  have hal3 : alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 3#64) = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, hadd 3 (by omega), hht]; omega
  have hal4 : alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 4#64) = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, hadd 4 (by omega), hht]; omega
  have hbo0 : (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length)).toNat % 8 = 0 := hmod
  have hbo1 : (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 1#64).toNat % 8 = 1 := by rw [hadd 1 (by omega)]; omega
  have hbo2 : (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 2#64).toNat % 8 = 2 := by rw [hadd 2 (by omega)]; omega
  have hbo3 : (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 3#64).toNat % 8 = 3 := by rw [hadd 3 (by omega)]; omega
  have hwo4 : ((SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 4#64).toNat / 4) % 2 = 1 := by rw [hadd 4 (by omega)]; omega
  have hcur_zero : h7.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length)) = 0#64 :=
    hinv.zeroTail acc.length (le_refl _) hlen
  obtain ⟨hl4, k4, hk4, st_4, hl4_pc, hrd_lt, hrs1_lt, hl4_sp, hl4_s0, hl4_s1, hl4_s6, hl4_s8, hl4_bs, hl4_mem⟩ :=
    step_boot_lit_p1 hlen hinv h7_pc h7_s8 h7_s9 hfl_lo hrd_call hrs1_call
  -- Step 3: rs2 (SG_PV 76..62 -> SG_PV 80)
  have st_r2c := sgVmBlk b_sg_lit_rs2_chk (by decide) hl4 hl4_pc trivial
  set hr2c := b_sg_lit_rs2_chk.res.toState hl4
  have hreach_imm :
      ∃ hl6 k6, k6 ≤ 620 ∧ Steps emuSignImage h7 k6 k6 hl6 ∧
        hl6.pc = SG_PV 94 ∧ rs2_8 < 256 ∧
        hl6.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE ∧
        hl6.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) ∧
        hl6.getReg .x9 = 0xfd87a8#64 ∧
        hl6.getReg .x22 = h7.getReg .x22 ∧
        hl6.getReg .x24 = BitVec.ofNat 64 flB.toNat ∧
        SgBitStAt hl6 st4 ∧
        (∀ a, hl6.getMem a =
          if a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then
            replaceByte (replaceByte (replaceByte (replaceByte 0#64 0 (BitVec.ofNat 8 opB.toNat)) 1 (BitVec.ofNat 8 rd8)) 2 (BitVec.ofNat 8 rs1_8)) 3 (BitVec.ofNat 8 rs2_8)
          else h7.getMem a) := by
    by_cases hf8 : (flB.toNat &&& 1) ≠ 0
    · rw [if_pos hf8] at hrs2_call
      have hr2c_pc : hr2c.pc = SG_PV 92 := by
        simp only [hr2c, Result.toState_pc, b_sg_lit_rs2_chk.res, E.eval, BinOp.eval, CmpOp.eval, hl4_s8]
        rw [byte_flag_eq0 flB.toNat flB.isLt 1 (by decide), decide_eq_false hf8]; decide
      have st_r2call := sgVmBlk b_sg_lit_rs2_call (by decide) hr2c hr2c_pc trivial
      set hr2a := b_sg_lit_rs2_call.res.toState hr2c
      have hr2a_mem : ∀ a, hr2a.getMem a = hl4.getMem a := fun _ => rfl
      have hr2a_blob : SgBlobAt hr2a := hinv.blob.of_set_uop (idx := acc.length) hlen (fun a hne => by rw [hr2a_mem, hl4_mem, if_neg hne])
      have hr2a_bs : SgBitStAt hr2a st3 :=
        { posLe := hl4_bs.posLe, bsEq := hl4_bs.bsEq, bufLt := hl4_bs.bufLt, remLe := hl4_bs.remLe,
          s2 := hl4_bs.s2, s3 := hl4_bs.s3, s4 := hl4_bs.s4, a2 := hl4_bs.a2 }
      obtain ⟨hr2b, kr2, hkr2, st_r2h, hr2b_pc, hr2b_a0, hr2b_lt, hr2b_bs, hr2b_boot, hr2b_mem⟩ :=
        step_huff_reg (retpc := SG_PV 93) hr2a_blob hr2a_bs hrs2_call rfl hl4_sp rfl (by decide)
        (by change accessValid (hl4.getReg .x8 + 0xfffffffffffffff9#64) 1 = true; rw [hl4_s0]; exact prev_rd_valid acc.length hlen)
        (by change hr2a.getByte (hl4.getReg .x8 + 0xfffffffffffffff9#64) = _; rw [hl4_s0]; unfold MachineState.getByte
            rw [hr2a_mem, hl4_mem, if_neg (prev_rd_ne_cur acc.length hlen)]; exact (prev_rd_read hlen hinv).1)
        (prev_rd_read hlen hinv).2
      have hobl_st : b_sg_lit_rs2_st.res.obligs hr2b := by
        simp only [Result.obligs, b_sg_lit_rs2_st.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          hr2b_boot.2.1.trans hl4_s0]; exact ⟨hmod, hv3⟩
      have st_r2st := sgVmBlk b_sg_lit_rs2_st (by decide) hr2b hr2b_pc hobl_st
      set hl6 := b_sg_lit_rs2_st.res.toState hr2b
      refine ⟨hl6, k4 + 2 + 1 + kr2 + 1, by omega,
        Steps.of_eq ((((st_4.trans st_r2c).trans st_r2call).trans st_r2h).trans st_r2st) (by dsimp only [b_sg_lit_rs2_chk.res, b_sg_lit_rs2_call.res, b_sg_lit_rs2_st.res]) (by dsimp only [b_sg_lit_rs2_chk.res, b_sg_lit_rs2_call.res, b_sg_lit_rs2_st.res]),
        rfl, hr2b_lt, hr2b_boot.1.trans hl4_sp, hr2b_boot.2.1.trans hl4_s0,
        hr2b_boot.2.2.1.trans hl4_s1, hr2b_boot.2.2.2.1.2.trans hl4_s6, hr2b_boot.2.2.2.2.1.trans hl4_s8,
        { posLe := hr2b_bs.posLe, bsEq := hr2b_bs.bsEq, bufLt := hr2b_bs.bufLt, remLe := hr2b_bs.remLe,
          s2 := hr2b_bs.s2, s3 := hr2b_bs.s3, s4 := hr2b_bs.s4, a2 := hr2b_bs.a2 },
        fun a => ?_⟩
      simp only [hl6, Result.toState_getMem, b_sg_lit_rs2_st.res, memEval, Addr.eval, E.eval, BinOp.eval, StoreKind.merge,
        hr2b_boot.2.1.trans hl4_s0, hal3, hbo3, hr2b_a0, BitVec.add_zero]
      rw [hr2b_mem, hr2a_mem, hl4_mem, if_pos rfl, hr2b_mem, hr2a_mem, hl4_mem]
      by_cases he : a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) <;> simp [he]
    · rw [if_neg hf8] at hrs2_call
      simp only [Option.some.injEq, Prod.mk.injEq] at hrs2_call
      obtain ⟨hrs2_eq, rfl⟩ := hrs2_call; subst hrs2_eq
      have hr2c_pc : hr2c.pc = SG_PV 94 := by
        simp only [hr2c, Result.toState_pc, b_sg_lit_rs2_chk.res, E.eval, BinOp.eval, CmpOp.eval, hl4_s8]
        rw [byte_flag_eq0 flB.toNat flB.isLt 1 (by decide), decide_eq_true (by omega)]; decide
      refine ⟨hr2c, k4 + 2, by omega, Steps.of_eq (st_4.trans st_r2c) (by dsimp only [b_sg_lit_rs2_chk.res]) (by dsimp only [b_sg_lit_rs2_chk.res]), hr2c_pc, by decide,
        hl4_sp, hl4_s0, hl4_s1, hl4_s6, hl4_s8,
        { posLe := hl4_bs.posLe, bsEq := hl4_bs.bsEq, bufLt := hl4_bs.bufLt, remLe := hl4_bs.remLe,
          s2 := hl4_bs.s2, s3 := hl4_bs.s3, s4 := hl4_bs.s4, a2 := hl4_bs.a2 },
        fun a => ?_⟩
      change hl4.getMem a = _; rw [hl4_mem]
      split
      · symm; exact replaceByte_zero_noop _ 3 (by decide) (by
          rw [extractByte_replaceByte_ne _ 2 3 _ (by decide) (by decide) (by decide),
              extractByte_replaceByte_ne _ 1 3 _ (by decide) (by decide) (by decide),
              extractByte_replaceByte_ne _ 0 3 _ (by decide) (by decide) (by decide)]; rfl)
      · rfl
  obtain ⟨hl6, k6, hk6, st_6, hl6_pc, hrs2_lt, hl6_sp, hl6_s0, hl6_s1, hl6_s6, hl6_s8, hl6_bs, hl6_mem⟩ := hreach_imm
  -- Step 4: immediate (SG_PV 80..82 -> SG_PV 30)
  have st_ic0 := sgVmBlk b_sg_lit_imm_chk0 (by decide) hl6 hl6_pc trivial
  set hi0 := b_sg_lit_imm_chk0.res.toState hl6
  have hreach_next :
      ∃ hl8 k8, k8 ≤ 1300 ∧ Steps emuSignImage h7 k8 k8 hl8 ∧
        hl8.pc = SG_PV 110 ∧
        hl8.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE ∧
        hl8.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) ∧
        hl8.getReg .x9 = 0xfd87a8#64 ∧
        hl8.getReg .x22 = h7.getReg .x22 ∧
        SgBitStAt hl8 st5 ∧
        (∀ a, hl8.getMem a =
          if a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then
            sgPackUop opB.toNat rd8 rs1_8 rs2_8 imm
          else h7.getMem a) := by
    by_cases hf16 : (flB.toNat &&& 14) ≠ 0
    · rw [if_pos hf16] at himm_call
      have hi0_pc : hi0.pc = SG_PV 96 := by
        simp only [hi0, Result.toState_pc, b_sg_lit_imm_chk0.res, E.eval, BinOp.eval, CmpOp.eval, hl6_s8]
        rw [byte_flag_eq0 flB.toNat flB.isLt 14 (by decide), decide_eq_false hf16]; decide
      have hi0_mem : ∀ a, hi0.getMem a = hl6.getMem a := fun _ => rfl
      have hi0_blob : SgBlobAt hi0 := hinv.blob.of_set_uop (idx := acc.length) hlen (fun a hne => by rw [hi0_mem, hl6_mem, if_neg hne])
      have hi0_bs : SgBitStAt hi0 st4 :=
        { posLe := hl6_bs.posLe, bsEq := hl6_bs.bsEq, bufLt := hl6_bs.bufLt, remLe := hl6_bs.remLe,
          s2 := hl6_bs.s2, s3 := hl6_bs.s3, s4 := hl6_bs.s4, a2 := hl6_bs.a2 }
      have hi0_s8 : hi0.getReg .x24 = BitVec.ofNat 64 (flB.toNat &&& 14) := by
        change (hl6.getReg .x24 &&& 14#64) = _
        rw [hl6_s8]; exact sg_byte_and_14 flB
      obtain ⟨h82, k82, hk82, st_82, h82_pc, h82_a1, h82_sp, h82_s0, h82_s1, h82_s6, h82_bs, h82_mem⟩ :=
        step_boot_imm (Nat.and_lt_two_pow flB.toNat (n := 4) (by decide : 14 < 2 ^ 4))
          hi0_pc hi0_blob hi0_bs hi0_s8 hl6_sp hlen hl6_s0 hl6_s1 himm_call
      have hobl_st : b_sg_lit_imm_st.res.obligs h82 := by
        simp only [Result.obligs, b_sg_lit_imm_st.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h82_s0]; exact ⟨hmod, hv4⟩
      have st_ist := sgVmBlk b_sg_lit_imm_st (by decide) h82 h82_pc hobl_st
      set hl8 := b_sg_lit_imm_st.res.toState h82
      refine ⟨hl8, k6 + 2 + k82 + 1, by omega, Steps.of_eq (((st_6.trans st_ic0).trans st_82).trans st_ist) (by dsimp only [b_sg_lit_imm_chk0.res, b_sg_lit_imm_st.res]) (by dsimp only [b_sg_lit_imm_chk0.res, b_sg_lit_imm_st.res]),
        rfl, h82_sp, h82_s0, h82_s1, h82_s6.trans hl6_s6,
        { posLe := h82_bs.posLe, bsEq := h82_bs.bsEq, bufLt := h82_bs.bufLt, remLe := h82_bs.remLe,
          s2 := h82_bs.s2, s3 := h82_bs.s3, s4 := h82_bs.s4, a2 := h82_bs.a2 },
        fun a => ?_⟩
      simp only [hl8, Result.toState_getMem, b_sg_lit_imm_st.res, memEval, Addr.eval, E.eval, BinOp.eval, StoreKind.merge,
        h82_s0, hal4, hwo4, h82_a1, BitVec.add_zero]
      rw [h82_mem, hi0_mem, hl6_mem, if_pos rfl, h82_mem, hi0_mem, hl6_mem]
      have htr8 : ∀ n : Nat, (BitVec.ofNat 64 n).truncate 8 = BitVec.ofNat 8 n := fun n => by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      by_cases he : a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length)
      · rw [if_pos he, if_pos he]
        simpa only [htr8] using replace_bytes_word_eq_sgPackUop 0#64 opB.toNat rd8 rs1_8 rs2_8 opB.isLt hrd_lt hrs1_lt hrs2_lt imm
      · rw [if_neg he, if_neg he, if_neg he]
    · rw [if_neg hf16] at himm_call
      simp only [Option.some.injEq, Prod.mk.injEq] at himm_call
      obtain ⟨himm_eq, rfl⟩ := himm_call; subst himm_eq
      have hi0_pc : hi0.pc = SG_PV 110 := by
        simp only [hi0, Result.toState_pc, b_sg_lit_imm_chk0.res, E.eval, BinOp.eval, CmpOp.eval, hl6_s8]
        rw [byte_flag_eq0 flB.toNat flB.isLt 14 (by decide), decide_eq_true (by omega)]; decide
      refine ⟨hi0, k6 + 2, by omega, Steps.of_eq (st_6.trans st_ic0) (by dsimp only [b_sg_lit_imm_chk0.res]) (by dsimp only [b_sg_lit_imm_chk0.res]), hi0_pc,
        hl6_sp, hl6_s0, hl6_s1, hl6_s6,
        { posLe := hl6_bs.posLe, bsEq := hl6_bs.bsEq, bufLt := hl6_bs.bufLt, remLe := hl6_bs.remLe,
          s2 := hl6_bs.s2, s3 := hl6_bs.s3, s4 := hl6_bs.s4, a2 := hl6_bs.a2 },
        fun a => ?_⟩
      change hl6.getMem a = _; rw [hl6_mem]
      split
      · have htr8 : ∀ n : Nat, (BitVec.ofNat 64 n).truncate 8 = BitVec.ofNat 8 n := fun n => by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        have hpk := replace_bytes_word_eq_sgPackUop 0#64 opB.toNat rd8 rs1_8 rs2_8 opB.isLt hrd_lt hrs1_lt hrs2_lt 0#64
        simp only [htr8] at hpk
        rw [← hpk]
        symm; exact replaceWord32_1_zero_noop _ (by
          rw [extractWord32_1_replaceByte_lo _ 3 _ (by decide),
              extractWord32_1_replaceByte_lo _ 2 _ (by decide),
              extractWord32_1_replaceByte_lo _ 1 _ (by decide),
              extractWord32_1_replaceByte_lo _ 0 _ (by decide)]; rfl)
      · rfl
  obtain ⟨hl8, k8, hk8, st_8, hl8_pc, hl8_sp, hl8_s0, hl8_s1, hl8_s6, hl8_bs, hl8_mem⟩ := hreach_next
  -- Step 5: advance x8 by 8 and jump to SG_PV 97 (SG_PV 30..84)
  have st_nxt := sgVmBlk b_sg_lit_next (by decide) hl8 hl8_pc trivial
  set h9 := b_sg_lit_next.res.toState hl8
  have h9_s0 : h9.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * (acc.length + 1)) := by
    change hl8.getReg .x8 + 8#64 = _
    rw [hl8_s0, BitVec.add_assoc]
    exact congrArg (SG_VM_UOPS + ·) (by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have h9_pc : h9.pc = SG_PV 112 := by simp only [h9, Result.toState_pc, b_sg_lit_next.res, E.eval, CmpOp.eval, hl8_bs.a2]; decide
  refine ⟨h9, k8 + 2, by omega, Steps.of_eq (st_8.trans st_nxt) (by dsimp only [b_sg_lit_next.res]) (by dsimp only [b_sg_lit_next.res]), h9_pc, {
    lenLe := by simp; omega
    sp := hl8_sp, s0 := h9_s0, s1 := hl8_s1
    s6 := hl8_s6.trans hinv.s6
    lastDLt := hinv.lastDLt
    blob := hinv.blob.of_set_uop (idx := acc.length) hlen (fun a hne => by change hl8.getMem a = _; rw [hl8_mem, if_neg hne])
    bs := { posLe := hl8_bs.posLe, bsEq := hl8_bs.bsEq, bufLt := hl8_bs.bufLt, remLe := hl8_bs.remLe,
            s2 := hl8_bs.s2, s3 := hl8_bs.s3, s4 := hl8_bs.s4, a2 := hl8_bs.a2 }
    uops := fun i hi => by
      change hl8.getMem _ = _
      rw [hl8_mem]
      simp only [List.length_cons] at hi
      by_cases heq : i = acc.length
      · subst heq
        rw [if_pos rfl, List.reverse_cons, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [List.length_reverse])]
        simp [List.length_reverse, optWordVal]
      · have hlt : i < acc.length := by omega
        rw [if_neg (uops_slot_ne_earlier acc.length i hlt hlen)]
        rw [List.reverse_cons, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [List.length_reverse]; exact hlt)]
        rw [← List.getD_eq_getElem?_getD]
        exact hinv.uops i hlt
    zeroTail := fun i hi1 hi2 => by
      change hl8.getMem _ = _
      rw [hl8_mem, if_neg (uops_slot_ne_later acc.length i (by simp at hi1; omega) hi2)]
      exact hinv.zeroTail i (by simp at hi1; omega) hi2
    pre0 := by
      change hl8.getMem _ = _
      rw [hl8_mem, if_neg (Ne.symm (uops_slot_ne_pre0 acc.length hlen))]; exact hinv.pre0
    outM := fun a ha => by
      change hl8.getMem _ = _
      rw [hl8_mem, if_neg (uops_slot_ne_outside acc.length hlen ha)]
      exact hinv.outM a ha }⟩

/-! ### 5b. Main boot loop (`sg_step_boot_loop`: SKIP + Biased LZ77 + LIT) -/

private theorem ite_bind {α β : Type} (p : Prop) [Decidable p] (a b : Option α) (f : α → Option β) :
    ((if p then a else b) >>= f) = if p then (a >>= f) else (b >>= f) := by
  split <;> rfl

private theorem opt_getD_replicate_append (d : Nat) (acc : List (Option Word)) (i : Nat) :
    (List.replicate d none ++ acc).reverse[i]?.getD none =
      if i < acc.length then acc.reverse[i]?.getD none else none := by
  rw [List.reverse_append, List.reverse_replicate]
  by_cases h : i < acc.length
  · rw [if_pos h, List.getElem?_append_left (by rw [List.length_reverse]; exact h)]
  · rw [if_neg h, List.getElem?_append_right (by rw [List.length_reverse]; omega)]
    by_cases h2 : i - acc.length < d
    · rw [List.getElem?_eq_getElem (by rw [List.length_replicate, List.length_reverse]; exact h2), List.getElem_replicate]; rfl
    · rw [List.getElem?_eq_none (by rw [List.length_replicate, List.length_reverse]; omega)]; rfl

private theorem sgDecodeAux_zero (tTagCnts tReg tImm tagInfo : List Byte) (fuel : Nat) (st : SgBitSt) (lastD : Nat) (acc : List (Option Word)) :
    sgDecodeAux tTagCnts tReg tImm tagInfo fuel 0 st lastD acc = some (acc.reverse, st) := by
  cases fuel <;> rfl

private theorem sgDecodeAux_zero_succ (tTagCnts tReg tImm tagInfo : List Byte) (r : Nat) (st : SgBitSt) (lastD : Nat) (acc : List (Option Word)) :
    sgDecodeAux tTagCnts tReg tImm tagInfo 0 (r + 1) st lastD acc = none := rfl

private theorem sgDecodeAux_succ (tTagCnts tReg tImm tagInfo : List Byte) (f r : Nat) (st : SgBitSt) (lastD : Nat) (acc : List (Option Word)) :
    sgDecodeAux tTagCnts tReg tImm tagInfo (f + 1) (r + 1) st lastD acc = (do
      let (tid, st) ← sgHuffDecOrd tTagCnts st
      let opB ← tagInfo[tid]?
      let flB ← tagInfo[SG_N_TAGS + tid]?
      let op := opB.toNat
      let flags := flB.toNat
      if (flags &&& 128) ≠ 0 then do
        let (d0, st, lastD') ←
          if (flags &&& 32) ≠ 0 then some (lastD, st, lastD)
          else do
            let db := flags &&& 15
            let (d0, st) ← sgReadBits db st
            some (d0, st, d0)
        let d := d0 + 1
        let opLo := op &&& 15
        if opLo = 0 then
          if (flags &&& 16) = 0 then
            if d > r + 1 then none
            else sgDecodeAux tTagCnts tReg tImm tagInfo f (r + 1 - d) st lastD' (List.replicate d none ++ acc)
          else
            if d = 0 ∨ d > acc.length then none
            else do
              let ow ← acc[d - 1]?
              let src ← ow
              let prevRd : Nat := match acc with | some p :: _ => sgUopRd8 p | _ => 0
              let (w3, st) ← sgDecodeMask tReg tImm op flags src prevRd st
              sgDecodeAux tTagCnts tReg tImm tagInfo f r st lastD' (some w3 :: acc)
        else
          if opLo > r + 1 ∨ d = 0 ∨ d > acc.length then none
          else do
            let biasImm : Word := (opB.signExtend 64 &&& 0xfffffffffffffff0#64) <<< 31
            let biasReg : Word := BitVec.ofNat 64 (flags &&& 64) <<< ((flags ||| 5) % 64)
            let bias : Word := biasImm ||| biasReg
            let acc' ← sgLzCopy bias opLo d acc
            sgDecodeAux tTagCnts tReg tImm tagInfo f (r + 1 - opLo) st lastD' acc'
      else do
        let prevRs1 : Nat := match acc with | some p :: _ => sgUopRs1_8 p | _ => 0
        let prevRd : Nat := match acc with | some p :: _ => sgUopRd8 p | _ => 0
        let (rd8, st) ←
          if (flags &&& 16) ≠ 0 then sgRegDecode tReg prevRd st
          else if (flags &&& 96) = 64 then some (SG_RA_SLOT8, st)
          else some (0, st)
        let (rs1_8, st) ←
          if (flags &&& 16) = 0 ∧ (flags &&& 96) = 64 then some (0, st)
          else if (flags &&& 64) ≠ 0 then
            if (flags &&& 32) = 0 then some (rd8, st)
            else some (prevRs1, st)
          else if (flags &&& 32) ≠ 0 then sgRegDecode tReg prevRd st
          else some (0, st)
        let (rs2_8, st) ← if (flags &&& 1) ≠ 0 then sgRegDecode tReg prevRd st else some (0, st)
        let (imm, st) ←
          if (flags &&& 14) ≠ 0 then sgImmDecode tImm (flags &&& 14) st
          else some (0#64, st)
        sgDecodeAux tTagCnts tReg tImm tagInfo f r st lastD (some (sgPackUop op rd8 rs1_8 rs2_8 imm) :: acc)) := rfl

private theorem sgDecodeAux_lit_split (tTagCnts tReg tImm tagInfo : List Byte)
    (f r : Nat) (st1 : SgBitSt) (lastD : Nat) (acc : List (Option Word)) (opB flB : Byte) (out : List (Option Word) × SgBitSt)
    (hfl_hi : ¬ (flB.toNat &&& 128) ≠ 0)
    (hdec : (let op := opB.toNat; let flags := flB.toNat;
      if (flags &&& 128) ≠ 0 then do
        let (d0, st, lastD') ←
          if (flags &&& 32) ≠ 0 then some (lastD, st1, lastD)
          else do
            let db := flags &&& 15
            let (d0, st) ← sgReadBits db st1
            some (d0, st, d0)
        let d := d0 + 1
        let opLo := op &&& 15
        if opLo = 0 then
          if (flags &&& 16) = 0 then
            if d > r + 1 then none
            else sgDecodeAux tTagCnts tReg tImm tagInfo f (r + 1 - d) st lastD' (List.replicate d none ++ acc)
          else
            if d = 0 ∨ d > acc.length then none
            else do
              let ow ← acc[d - 1]?
              let src ← ow
              let prevRd : Nat := match acc with | some p :: _ => sgUopRd8 p | _ => 0
              let (w3, st) ← sgDecodeMask tReg tImm op flags src prevRd st
              sgDecodeAux tTagCnts tReg tImm tagInfo f r st lastD' (some w3 :: acc)
        else
          if opLo > r + 1 ∨ d = 0 ∨ d > acc.length then none
          else do
            let biasImm : Word := (opB.signExtend 64 &&& 0xfffffffffffffff0#64) <<< 31
            let biasReg : Word := BitVec.ofNat 64 (flags &&& 64) <<< ((flags ||| 5) % 64)
            let bias : Word := biasImm ||| biasReg
            let acc' ← sgLzCopy bias opLo d acc
            sgDecodeAux tTagCnts tReg tImm tagInfo f (r + 1 - opLo) st lastD' acc'
      else do
        let prevRs1 : Nat := match acc with | some p :: _ => sgUopRs1_8 p | _ => 0
        let prevRd : Nat := match acc with | some p :: _ => sgUopRd8 p | _ => 0
        let (rd8, st) ←
          if (flags &&& 16) ≠ 0 then sgRegDecode tReg prevRd st1
          else if (flags &&& 96) = 64 then some (SG_RA_SLOT8, st1)
          else some (0, st1)
        let (rs1_8, st) ←
          if (flags &&& 16) = 0 ∧ (flags &&& 96) = 64 then some (0, st)
          else if (flags &&& 64) ≠ 0 then
            if (flags &&& 32) = 0 then some (rd8, st)
            else some (prevRs1, st)
          else if (flags &&& 32) ≠ 0 then sgRegDecode tReg prevRd st
          else some (0, st)
        let (rs2_8, st) ← if (flags &&& 1) ≠ 0 then sgRegDecode tReg prevRd st else some (0, st)
        let (imm, st) ←
          if (flags &&& 14) ≠ 0 then sgImmDecode tImm (flags &&& 14) st
          else some (0#64, st)
        sgDecodeAux tTagCnts tReg tImm tagInfo f r st lastD (some (sgPackUop op rd8 rs1_8 rs2_8 imm) :: acc)) = some out) :
    ∃ rd8 st2 rs1_8 st3 rs2_8 st4 imm st5,
      (if (flB.toNat &&& 16) ≠ 0 then sgRegDecode tReg (prevRdOf acc) st1
        else if (flB.toNat &&& 96) = 64 then some (SG_RA_SLOT8, st1) else some (0, st1)) = some (rd8, st2) ∧
      (if (flB.toNat &&& 16) = 0 ∧ (flB.toNat &&& 96) = 64 then some (0, st2)
        else if (flB.toNat &&& 64) ≠ 0 then
          if (flB.toNat &&& 32) = 0 then some (rd8, st2)
          else some (prevRs1Of acc, st2)
        else if (flB.toNat &&& 32) ≠ 0 then sgRegDecode tReg (prevRdOf acc) st2 else some (0, st2)) = some (rs1_8, st3) ∧
      (if (flB.toNat &&& 1) ≠ 0 then sgRegDecode tReg (prevRdOf acc) st3 else some (0, st3)) = some (rs2_8, st4) ∧
      (if (flB.toNat &&& 14) ≠ 0 then sgImmDecode tImm (flB.toNat &&& 14) st4
        else some (0#64, st4)) = some (imm, st5) ∧
      sgDecodeAux tTagCnts tReg tImm tagInfo f r st5 lastD
        (some (sgPackUop opB.toNat rd8 rs1_8 rs2_8 imm) :: acc) = some out := by
  dsimp only at hdec
  rw [if_neg hfl_hi] at hdec
  have if_bind : ∀ {α β : Type} {p : Prop} [Decidable p] (a b : Option α) (k : α → Option β),
      (if p then a >>= k else b >>= k) = ((if p then a else b) >>= k) := fun _ _ _ => by split <;> rfl
  have bind_assoc' : ∀ {α β γ : Type} (x : Option α) (f : α → Option β) (g : β → Option γ),
      (x >>= fun a => f a >>= g) = ((x >>= f) >>= g) := fun x _ _ => by cases x <;> rfl
  have hbind : ∀ {α : Type} (x : Option α) (k : α → Option (List (Option Word) × SgBitSt)),
      (x >>= k) = some out → ∃ a, x = some a ∧ k a = some out := by
    intro α x k hx; cases x with | none => cases hx | some a => exact ⟨a, rfl, hx⟩
  simp only [bind_assoc', if_bind] at hdec
  obtain ⟨⟨rd8, st2⟩, hrd, h2⟩ := hbind _ _ hdec
  obtain ⟨⟨rs1_8, st3⟩, hrs1, h3⟩ := hbind _ _ h2
  obtain ⟨⟨rs2_8, st4⟩, hrs2, h4⟩ := hbind _ _ h3
  obtain ⟨⟨imm, st5⟩, himm, h5⟩ := hbind _ _ h4
  exact ⟨rd8, st2, rs1_8, st3, rs2_8, st4, imm, st5, hrd, hrs1, hrs2,
    by simpa only [bind_assoc', if_bind] using himm, h5⟩

private theorem sg_boot_fetch_tag {h0 : MachineState} {acc : List (Option Word)} {st st1 : SgBitSt}
    {h : MachineState} {tid lastD : Nat} {opB flB : Byte}
    (hlen : acc.length < SG_N_UOPS)
    (hinv : SgBootInv h h0 acc st lastD)
    (h1_pc : (b_sg_bl_chk.res.toState h).pc = SG_PV 3)
    (htag : sgHuffDecOrd sgTTagCnts st = some (tid, st1))
    (hop : sgTagInfo[tid]? = some opB)
    (hfl : sgTagInfo[SG_N_TAGS + tid]? = some flB) :
    ∃ h7 kt, kt ≤ 187 ∧
      Steps emuSignImage (b_sg_bl_chk.res.toState h) (2 + kt + 1 + 1 + 1) (2 + kt + 1 + 1 + 1) h7 ∧
      SgBootInv h7 h0 acc st1 lastD ∧
      h7.pc = (if (flB.toNat &&& 128) = 0 then SG_PV 74 else SG_PV 8) ∧
      h7.getReg .x24 = flB.signExtend 64 ∧
      h7.getReg .x25 = opB.signExtend 64 := by
  set h1 := b_sg_bl_chk.res.toState h
  have st2 := sgVmBlk b_sg_bl_tag (by decide) h1 h1_pc trivial
  set h2 := b_sg_bl_tag.res.toState h1
  have h2_a0 : h2.getReg .x10 = BitVec.ofNat 64 (SG_VM_DATA_BASE + SG_OFF_T_TAG) := by
    simp only [h2, h1, Result.toState_getReg, b_sg_bl_tag.res, b_sg_bl_chk.res, RegFile.get, E.eval, BinOp.eval, hinv.sp]; decide
  have h2_bs : SgBitStAt h2 st :=
    { posLe := hinv.bs.posLe, bsEq := hinv.bs.bsEq, bufLt := hinv.bs.bufLt,
      remLe := hinv.bs.remLe, s2 := hinv.bs.s2, s3 := hinv.bs.s3, s4 := hinv.bs.s4, a2 := hinv.bs.a2 }
  have htag_m : sgHuffDecAux true (((vmSgData.drop SG_OFF_T_TAG).take SG_MAX_HLEN).drop SG_MAX_HLEN)
      ((vmSgData.drop SG_OFF_T_TAG).take SG_MAX_HLEN) 0 0 st = some (tid, st1) := by
    rw [List.drop_eq_nil_of_le (by simp [List.length_take])]; exact htag
  obtain ⟨h3, kt, hkt, st3, h3_pc, h3_res, htid_lt, h3_bs, h3_boot, h3_mem⟩ :=
    step_huff_dec true SG_OFF_T_TAG SG_MAX_HLEN SG_MAX_HLEN (by rw [vmSgData_len]; decide) (by decide)
      (by decide) (by intro h; cases h) sumBytes_tTag (fun _ => by rw [vmSgData_len]; decide) (retpc := SG_PV 5)
      (hinv.blob.of_mem_eq (h' := h2) (fun _ => rfl)) h2_bs htag_m rfl h2_a0 rfl (by decide)
      (by change accessValid (h.getReg .x8 + 0xfffffffffffffff9#64) 1 = true; rw [hinv.s0]; exact prev_rd_valid acc.length (by omega))
  simp only [↓reduceIte] at h3_res
  have h3_a3 := h3_res.1
  let h4 := h3
  have htid_tag : SG_N_TAGS + tid < sgTagInfo.length := (List.getElem?_eq_some_iff.mp hfl).1
  have hti_len : sgTagInfo.length = 2 * SG_N_TAGS := by
    simp [sgTagInfo, vmSgData_len, SG_OFF_TAG_INFO, SG_N_TAGS]
  have h4_t0 : h4.getReg .x13 = BitVec.ofNat 64 (SG_VM_DATA_BASE + SG_OFF_T_TAG + tid) := h3_a3
  have h4_blob : SgBlobAt h4 := hinv.blob.of_mem_eq (h' := h4) h3_mem
  have h_op_at : vmSgData[SG_OFF_TAG_INFO + tid]? = some opB := by
    have hlt : tid < 2 * SG_N_TAGS := by omega
    rw [← hop]; unfold sgTagInfo; rw [List.getElem?_take_of_lt hlt, List.getElem?_drop]
  have h_fl_at : vmSgData[SG_OFF_TAG_INFO + (SG_N_TAGS + tid)]? = some flB := by
    have hlt : SG_N_TAGS + tid < 2 * SG_N_TAGS := by omega
    rw [← hfl]; unfold sgTagInfo; rw [List.getElem?_take_of_lt hlt, List.getElem?_drop]
  have h5_st : Steps emuSignImage h4 1 1 (h4.setReg .x25 (opB.signExtend 64) |>.setPC (SG_PV 6)) := by
    have haddr : h4.getReg .x13 + signExtend12 10#12 = BitVec.ofNat 64 (SG_VM_DATA_BASE + (SG_OFF_TAG_INFO + tid)) := by
      rw [h4_t0, show signExtend12 10#12 = BitVec.ofNat 64 10 from by decide, ← BitVec.ofNat_add]
      congr 1; unfold SG_VM_DATA_BASE SG_OFF_T_TAG SG_OFF_TAG_INFO; omega
    have hval : h4.getByte (h4.getReg .x13 + signExtend12 10#12) = opB := by
      rw [haddr, h4_blob (SG_OFF_TAG_INFO + tid) (by rw [vmSgData_len]; unfold SG_N_TAGS at hti_len htid_tag; unfold SG_OFF_TAG_INFO; omega)]
      exact Option.some.inj ((List.getElem?_eq_getElem (by rw [vmSgData_len]; unfold SG_N_TAGS at hti_len htid_tag; unfold SG_OFF_TAG_INFO; omega)).symm.trans h_op_at)
    have hv : accessValid (h4.getReg .x13 + signExtend12 10#12) 1 = true := by
      rw [haddr]; exact blob_addr_valid (SG_OFF_TAG_INFO + tid) (by rw [vmSgData_len]; unfold SG_N_TAGS at hti_len htid_tag; unfold SG_OFF_TAG_INFO; omega)
    have hf : fetch emuSignImage h4 = some (.base (.LB .x25 .x13 10#12)) := by rw [sgVm_fetch_word 5 0x00a68c83#32 (by decide) h4 h3_pc]; rfl
    have st := Steps.of_lb hf hv
    rw [hval] at st
    have hpc10 : h4.pc + 4#64 = SG_PV 6 := by change h3.pc + 4#64 = SG_PV 6; rw [h3_pc]; decide
    rw [hpc10] at st; exact st
  set h5 := (h4.setReg .x25 (opB.signExtend 64)).setPC (SG_PV 6)
  have h6_st : Steps emuSignImage h5 1 1 (h5.setReg .x24 (flB.signExtend 64) |>.setPC (SG_PV 7)) := by
    have h5_t0 : h5.getReg .x13 = BitVec.ofNat 64 (SG_VM_DATA_BASE + SG_OFF_T_TAG + tid) := by
      simp only [h5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x25 ≠ .x13), h4_t0]
    have haddr : h5.getReg .x13 + signExtend12 121#12 = BitVec.ofNat 64 (SG_VM_DATA_BASE + (SG_OFF_TAG_INFO + (SG_N_TAGS + tid))) := by
      rw [h5_t0, show signExtend12 121#12 = BitVec.ofNat 64 121 from by decide, ← BitVec.ofNat_add]
      congr 1; unfold SG_VM_DATA_BASE SG_OFF_T_TAG SG_OFF_TAG_INFO SG_N_TAGS; omega
    have hval : h5.getByte (h5.getReg .x13 + signExtend12 121#12) = flB := by
      change h4.getByte (h5.getReg .x13 + signExtend12 121#12) = flB
      rw [haddr, h4_blob (SG_OFF_TAG_INFO + (SG_N_TAGS + tid)) (by rw [vmSgData_len]; unfold SG_N_TAGS at hti_len htid_tag ⊢; unfold SG_OFF_TAG_INFO; omega)]
      exact Option.some.inj ((List.getElem?_eq_getElem (by rw [vmSgData_len]; unfold SG_N_TAGS at hti_len htid_tag ⊢; unfold SG_OFF_TAG_INFO; omega)).symm.trans h_fl_at)
    have hv : accessValid (h5.getReg .x13 + signExtend12 121#12) 1 = true := by
      rw [haddr]; exact blob_addr_valid (SG_OFF_TAG_INFO + (SG_N_TAGS + tid)) (by rw [vmSgData_len]; unfold SG_N_TAGS at hti_len htid_tag ⊢; unfold SG_OFF_TAG_INFO; omega)
    have hf : fetch emuSignImage h5 = some (.base (.LB .x24 .x13 121#12)) := by rw [sgVm_fetch_word 6 0x07968c03#32 (by decide) h5 rfl]; rfl
    have st := Steps.of_lb hf hv
    rw [hval] at st
    have hpc11 : h5.pc + 4#64 = SG_PV 7 := by change SG_PV 6 + 4#64 = SG_PV 7; decide
    rw [hpc11] at st; exact st
  set h6 := (h5.setReg .x24 (flB.signExtend 64)).setPC (SG_PV 7)
  have st7 := sgVmBlk b_sg_bl_lz_chk (by decide) h6 rfl trivial
  set h7 := b_sg_bl_lz_chk.res.toState h6
  have h6_s8 : h6.getReg .x24 = flB.signExtend 64 := by
    simp [h6, MachineState.getReg_setPC, MachineState.getReg_setReg_eq]
  have h7_s8 : h7.getReg .x24 = flB.signExtend 64 := h6_s8
  have h7_s9 : h7.getReg .x25 = opB.signExtend 64 := by
    change h6.getReg .x25 = _
    simp [h6, h5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne, MachineState.getReg_setReg_eq]
  refine ⟨h7, kt, hkt, Steps.of_eq ((((st2.trans st3).trans h5_st).trans h6_st).trans st7)
      (by dsimp only [b_sg_bl_tag.res, b_sg_bl_lz_chk.res])
      (by dsimp only [b_sg_bl_tag.res, b_sg_bl_lz_chk.res]),
    { lenLe := hinv.lenLe
      sp := h3_boot.1.trans hinv.sp
      s0 := h3_boot.2.1.trans hinv.s0
      s1 := h3_boot.2.2.1.trans hinv.s1
      s6 := h3_boot.2.2.2.1.2.trans hinv.s6
      lastDLt := hinv.lastDLt
      blob := hinv.blob.of_mem_eq (h' := h7) h3_mem
      bs := { posLe := h3_bs.posLe, bsEq := h3_bs.bsEq, bufLt := h3_bs.bufLt,
              remLe := h3_bs.remLe, s2 := h3_bs.s2, s3 := h3_bs.s3, s4 := h3_bs.s4, a2 := h3_bs.a2 }
      uops := fun i hi => (h3_mem _).trans (hinv.uops i hi)
      zeroTail := fun i hi1 hi2 => (h3_mem _).trans (hinv.zeroTail i hi1 hi2)
      pre0 := (h3_mem _).trans hinv.pre0
      outM := fun a ha => (h3_mem a).trans (hinv.outM a ha) },
    ?_, h7_s8, h7_s9⟩
  simp only [h7, Result.toState_pc, b_sg_bl_lz_chk.res, E.eval, CmpOp.eval, h6_s8]
  rw [signExtend_byte_bge_zero flB]
  by_cases h0 : (flB.toNat &&& 128) = 0
  · rw [if_pos h0, decide_eq_true h0]; decide
  · rw [if_neg h0, decide_eq_false h0]; decide

private theorem step_boot_mask {h0 hsh : MachineState} {acc : List (Option Word)} {st2 st5 : SgBitSt}
    {opB flB : Byte} {src w3 : Word} {d0 : Nat}
    (hlen : acc.length < SG_N_UOPS)
    (hda : d0 + 1 ≤ acc.length)
    (hsrc_eq : acc[d0]'(by omega) = some src)
    (hinv : SgBootInv hsh h0 acc st2 d0)
    (hsh_pc : hsh.pc = SG_PV 27)
    (hsh_s8 : hsh.getReg .x24 = flB.signExtend 64)
    (hsh_s9 : hsh.getReg .x25 = opB.signExtend 64)
    (hfl16 : (flB.toNat &&& 16) ≠ 0)
    (hmask : sgDecodeMask sgTRegCnts sgTImm opB.toNat flB.toNat src (prevRdOf acc) st2 = some (w3, st5)) :
    ∃ h' k, k ≤ 1060 ∧ Steps emuSignImage hsh k k h' ∧
      h'.pc = SG_PV 112 ∧
      SgBootInv h' h0 (some w3 :: acc) st5 d0 := by
  set s8 : Nat := ((opB.toNat &&& 240) >>> 3) ||| ((flB.toNat &&& 64) >>> 1)
  have hs8_lt64 : s8 < 64 := sg_mask_s8_lt64 opB flB
  have hs8_lt256 : s8 < 256 := by omega
  have hs8_even : (s8 &&& 1) = 0 := sg_mask_s8_even opB flB
  have hs8_ne64 : (s8 &&& 96) ≠ 64 := sg_mask_s8_ne64 s8 hs8_lt64
  have hs8_m4_zero : (!BitVec.slt 0#64 (BitVec.ofNat 64 s8 &&& 96#64)) = decide ((s8 &&& 32) = 0) :=
    sg_mask_s8_m4_zero s8 hs8_lt64
  have hs8_m4_huff : BitVec.ult (BitVec.ofNat 64 s8 &&& 96#64) 64#64 = true :=
    sg_mask_s8_m4_huff s8 hs8_lt64
  have hs8_and14 : (BitVec.ofNat 64 s8 &&& 14#64) = BitVec.ofNat 64 (s8 &&& 14) :=
    sg_mask_s8_and14 s8 hs8_lt64
  -- Unpack sgDecodeMask
  unfold sgDecodeMask at hmask
  dsimp only at hmask
  have if_bind_m : ∀ {α β : Type} {p : Prop} [Decidable p] (a b : Option α) (k : α → Option β),
      (if p then a >>= k else b >>= k) = ((if p then a else b) >>= k) := fun _ _ _ => by split <;> rfl
  have bind_assoc_m : ∀ {α β γ : Type} (x : Option α) (f : α → Option β) (g : β → Option γ),
      (x >>= fun a => f a >>= g) = ((x >>= f) >>= g) := fun x _ _ => by cases x <;> rfl
  have hbind_m : ∀ {α β : Type} (x : Option α) (f : α → Option β) (res : β),
      (x >>= f) = some res → ∃ a, x = some a ∧ f a = some res := fun x _ _ hx => by
    cases x with | none => cases hx | some a => exact ⟨a, rfl, hx⟩
  simp only [bind_assoc_m, if_bind_m] at hmask
  obtain ⟨⟨w2, st4⟩, hmask12, hw3_eq⟩ := hbind_m _ _ _ hmask
  obtain ⟨⟨w1, st3⟩, hw1_eq, hw2_eq⟩ := hbind_m _ _ _ hmask12
  dsimp only at hw2_eq hw3_eq
  -- Slot address / alignment helpers
  obtain ⟨hv0, hv1, hv2, hv3, hv4, hmod⟩ := boot_slot_valid acc.length hlen
  have hht := uops_slot_toNat acc.length hlen
  have hadd : ∀ (c : Nat), c ≤ 4 →
      (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + BitVec.ofNat 64 c).toNat = 0xfd0000 + 8 * acc.length + c := by
    intro c hc; unfold SG_N_UOPS at hlen
    rw [BitVec.toNat_add, hht, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega : 0xfd0000 + 8 * acc.length + c < 2 ^ 64)
  have hal1 : alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 1#64) = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, hadd 1 (by omega), hht]; omega
  have hal2 : alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 2#64) = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, hadd 2 (by omega), hht]; omega
  have hal4 : alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 4#64) = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, hadd 4 (by omega), hht]; omega
  have hbo1 : (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 1#64).toNat % 8 = 1 := by rw [hadd 1 (by omega)]; omega
  have hbo2 : (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 2#64).toNat % 8 = 2 := by rw [hadd 2 (by omega)]; omega
  have hwo4 : ((SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 4#64).toNat / 4) % 2 = 1 := by rw [hadd 4 (by omega)]; omega
  -- Step 0: b_sg_skip_chk (27..28 -> 29) + b_sg_mask_prep (29..37 -> 75)
  have st_skc := sgVmBlk b_sg_skip_chk (by decide) hsh hsh_pc trivial
  set hskc := b_sg_skip_chk.res.toState hsh
  have hskc_pc : hskc.pc = SG_PV 29 := by
    simp only [hskc, Result.toState_pc, b_sg_skip_chk.res, E.eval, BinOp.eval, CmpOp.eval,
      hsh_s8, signExtend_byte_and_16_eq0 flB, decide_eq_false hfl16]; decide
  have hsrc_idx_lt : acc.length - (d0 + 1) < acc.length := by omega
  have hsrc_rev : acc.reverse[acc.length - (d0 + 1)]?.getD none = some src := by
    rw [List.getElem?_eq_getElem (by rw [List.length_reverse]; exact hsrc_idx_lt), List.getElem_reverse]
    have heq_idx : acc.length - 1 - (acc.length - (d0 + 1)) = d0 := by omega
    simp only [heq_idx, Option.getD_some, hsrc_eq]
  have hsrc_mem : hsh.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * (acc.length - (d0 + 1)))) = src := by
    have hm := hinv.uops (acc.length - (d0 + 1)) hsrc_idx_lt
    rw [List.getD_eq_getElem?_getD, hsrc_rev] at hm; exact hm
  have hsrc_addr : (hsh.getReg .x8 - hsh.getReg .x22) + 0xfffffffffffffff8#64 = SG_VM_UOPS + BitVec.ofNat 64 (8 * (acc.length - (d0 + 1))) := by
    rw [hinv.s0, hinv.s6]
    have hsum : 8 * acc.length = 8 * (acc.length - (d0 + 1)) + 8 + 8 * d0 := by omega
    have hsplit : BitVec.ofNat 64 (8 * acc.length) =
        BitVec.ofNat 64 (8 * (acc.length - (d0 + 1))) + 8#64 + BitVec.ofNat 64 (8 * d0) := by
      rw [hsum, BitVec.ofNat_add, BitVec.ofNat_add]
    rw [hsplit, ← BitVec.add_assoc, add_sub_cancel_right, BitVec.add_assoc, BitVec.add_assoc,
        show (8#64 : Word) + 0xfffffffffffffff8#64 = 0#64 from by decide, BitVec.add_zero]
  have hobl_mp : b_sg_mask_prep.res.obligs hskc := by
    simp only [Result.obligs, b_sg_mask_prep.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]
    change accessValid (hsh.getReg .x8) 8 = true ∧ accessValid ((hsh.getReg .x8 - hsh.getReg .x22) + 0xfffffffffffffff8#64) 8 = true
    rw [hsrc_addr, hinv.s0]
    exact ⟨uops_dword_valid acc.length hlen, uops_dword_valid (acc.length - (d0 + 1)) (by omega)⟩
  have st_mp := sgVmBlk b_sg_mask_prep (by decide) hskc hskc_pc hobl_mp
  set hmp := b_sg_mask_prep.res.toState hskc
  have hmp_pc : hmp.pc = SG_PV 75 := rfl
  have hmp_s8 : hmp.getReg .x24 = BitVec.ofNat 64 s8 := by
    change (((hsh.getReg .x25 &&& 240#64) >>> ((3#64 : Word).toNat % 64)) |||
            ((hsh.getReg .x24 &&& 64#64) >>> ((1#64 : Word).toNat % 64))) = _
    rw [hsh_s9, hsh_s8]; exact sg_mask_s8_eq opB flB
  have hmp_mem : ∀ a, hmp.getMem a = if a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then src else hsh.getMem a := by
    intro a
    simp only [hmp, Result.toState_getMem, b_sg_mask_prep.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]
    change (if a = hsh.getReg .x8 then hsh.getMem ((hsh.getReg .x8 - hsh.getReg .x22) + 0xfffffffffffffff8#64) else hsh.getMem a) = _
    rw [hsrc_addr, hinv.s0, hsrc_mem]
  have hmp_bs : SgBitStAt hmp st2 :=
    { posLe := hinv.bs.posLe, bsEq := hinv.bs.bsEq, bufLt := hinv.bs.bufLt, remLe := hinv.bs.remLe,
      s2 := hinv.bs.s2, s3 := hinv.bs.s3, s4 := hinv.bs.s4, a2 := hinv.bs.a2 }
  -- Step 1: rd override (75..78 -> 79)
  have st_rdchk := sgVmBlk b_sg_lit_rd_chk (by decide) hmp hmp_pc trivial
  set hr0 := b_sg_lit_rd_chk.res.toState hmp
  have hreach_rs1 :
      ∃ hm1 k1, k1 ≤ 210 ∧ Steps emuSignImage hsh k1 k1 hm1 ∧
        hm1.pc = SG_PV 79 ∧
        hm1.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE ∧
        hm1.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) ∧
        hm1.getReg .x9 = 0xfd87a8#64 ∧
        hm1.getReg .x22 = hsh.getReg .x22 ∧
        hm1.getReg .x24 = BitVec.ofNat 64 s8 ∧
        SgBitStAt hm1 st3 ∧
        (∀ a, hm1.getMem a = if a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then w1 else hsh.getMem a) := by
    by_cases hf16 : (s8 &&& 16) ≠ 0
    · rw [if_pos hf16] at hw1_eq
      obtain ⟨⟨rd8, st3'⟩, hrd_c, hw1_s⟩ := hbind_m _ _ _ hw1_eq
      simp only [Option.some.injEq, Prod.mk.injEq] at hw1_s
      obtain ⟨rfl, rfl⟩ := hw1_s
      have hr0_pc : hr0.pc = SG_PV 77 := by
        simp only [hr0, Result.toState_pc, b_sg_lit_rd_chk.res, E.eval, BinOp.eval, CmpOp.eval, hmp_s8]
        rw [byte_flag_eq0 s8 hs8_lt256 16 (by decide), decide_eq_false hf16]; decide
      have st_rdc := sgVmBlk b_sg_lit_rd_call (by decide) hr0 hr0_pc trivial
      set hrc := b_sg_lit_rd_call.res.toState hr0
      have hrc_mem : ∀ a, hrc.getMem a = hmp.getMem a := fun a => by
        simp only [hrc, hr0, Result.toState_getMem, b_sg_lit_rd_call.res, b_sg_lit_rd_chk.res, memEval]
      have hrc_blob : SgBlobAt hrc := hinv.blob.of_set_uop (idx := acc.length) hlen (fun a hne => by rw [hrc_mem, hmp_mem, if_neg hne])
      have hrc_bs : SgBitStAt hrc st2 :=
        { posLe := hinv.bs.posLe, bsEq := hinv.bs.bsEq, bufLt := hinv.bs.bufLt, remLe := hinv.bs.remLe,
          s2 := hinv.bs.s2, s3 := hinv.bs.s3, s4 := hinv.bs.s4, a2 := hinv.bs.a2 }
      have hrc_s8 : hrc.getReg .x24 = BitVec.ofNat 64 s8 := by
        simp only [hrc, hr0, Result.toState_getReg, b_sg_lit_rd_call.res, b_sg_lit_rd_chk.res, RegFile.get, E.eval]; exact hmp_s8
      obtain ⟨hrd_s, krd, hkrd, st_rdh, hrd_pc, hrd_a4, _, hrd_bs, hrd_boot, hrd_mem⟩ :=
        step_huff_reg (retpc := SG_PV 78) hrc_blob hrc_bs hrd_c rfl hinv.sp rfl (by decide)
          (by change accessValid (hsh.getReg .x8 + 0xfffffffffffffff9#64) 1 = true; rw [hinv.s0]; exact prev_rd_valid acc.length hlen)
          (by change hrc.getByte (hsh.getReg .x8 + 0xfffffffffffffff9#64) = _; rw [hinv.s0]; unfold MachineState.getByte
              rw [hrc_mem, hmp_mem, if_neg (prev_rd_ne_cur acc.length hlen)]; exact (prev_rd_read hlen hinv).1)
          (prev_rd_read hlen hinv).2
      have hobl_st : b_sg_lit_rd_st.res.obligs hrd_s := by
        simp only [Result.obligs, b_sg_lit_rd_st.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          hrd_boot.2.1.trans hinv.s0]; exact ⟨hmod, hv1⟩
      have st_rdst := sgVmBlk b_sg_lit_rd_st (by decide) hrd_s hrd_pc hobl_st
      set hm1 := b_sg_lit_rd_st.res.toState hrd_s
      refine ⟨hm1, 2 + 9 + 2 + 1 + krd + 1, by omega,
        Steps.of_eq (((((st_skc.trans st_mp).trans st_rdchk).trans st_rdc).trans st_rdh).trans st_rdst)
          (by dsimp only [b_sg_skip_chk.res, b_sg_mask_prep.res, b_sg_lit_rd_chk.res, b_sg_lit_rd_call.res, b_sg_lit_rd_st.res])
          (by dsimp only [b_sg_skip_chk.res, b_sg_mask_prep.res, b_sg_lit_rd_chk.res, b_sg_lit_rd_call.res, b_sg_lit_rd_st.res]),
        rfl, hrd_boot.1.trans hinv.sp, hrd_boot.2.1.trans hinv.s0, hrd_boot.2.2.1.trans hinv.s1,
        hrd_boot.2.2.2.1.2, hrd_boot.2.2.2.2.1.trans hrc_s8,
        { posLe := hrd_bs.posLe, bsEq := hrd_bs.bsEq, bufLt := hrd_bs.bufLt, remLe := hrd_bs.remLe,
          s2 := hrd_bs.s2, s3 := hrd_bs.s3, s4 := hrd_bs.s4, a2 := hrd_bs.a2 },
        fun a => ?_⟩
      simp only [hm1, Result.toState_getMem, b_sg_lit_rd_st.res, memEval, Addr.eval, E.eval, BinOp.eval, StoreKind.merge,
        hrd_boot.2.1.trans hinv.s0, hal1, hbo1, hrd_a4, BitVec.add_zero]
      rw [hrd_mem, hrc_mem, hmp_mem, if_pos rfl, hrd_mem, hrc_mem, hmp_mem]
      by_cases he : a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) <;> simp [he]
    · rw [if_neg hf16] at hw1_eq
      simp only [Option.some.injEq, Prod.mk.injEq] at hw1_eq
      obtain ⟨rfl, rfl⟩ := hw1_eq
      have hr0_pc : hr0.pc = SG_PV 79 := by
        simp only [hr0, Result.toState_pc, b_sg_lit_rd_chk.res, E.eval, BinOp.eval, CmpOp.eval, hmp_s8]
        rw [byte_flag_eq0 s8 hs8_lt256 16 (by decide), decide_eq_true (by omega)]; decide
      have hr0_s8 : hr0.getReg .x24 = BitVec.ofNat 64 s8 := by
        simp only [hr0, Result.toState_getReg, b_sg_lit_rd_chk.res, RegFile.get, E.eval]; exact hmp_s8
      have hr0_mem : ∀ a, hr0.getMem a = if a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then src else hsh.getMem a := fun a => by
        simp only [hr0, Result.toState_getMem, b_sg_lit_rd_chk.res, memEval]; exact hmp_mem a
      exact ⟨hr0, 2 + 9 + 2, by omega,
        Steps.of_eq ((st_skc.trans st_mp).trans st_rdchk)
          (by dsimp only [b_sg_skip_chk.res, b_sg_mask_prep.res, b_sg_lit_rd_chk.res])
          (by dsimp only [b_sg_skip_chk.res, b_sg_mask_prep.res, b_sg_lit_rd_chk.res]),
        hr0_pc, hinv.sp, hinv.s0, hinv.s1, rfl, hr0_s8,
        { posLe := hinv.bs.posLe, bsEq := hinv.bs.bsEq, bufLt := hinv.bs.bufLt, remLe := hinv.bs.remLe,
          s2 := hinv.bs.s2, s3 := hinv.bs.s3, s4 := hinv.bs.s4, a2 := hinv.bs.a2 }, hr0_mem⟩
  obtain ⟨hm1, k1, hk1, st_1, hm1_pc, hm1_sp, hm1_s0, hm1_s1, hm1_s6, hm1_s8, hm1_bs, hm1_mem⟩ := hreach_rs1
  -- Step 2: rs1 override (79..89 -> 90)
  have st_m4a := sgVmBlk b_sg_lit_m4_a (by decide) hm1 hm1_pc trivial
  set hm2 := b_sg_lit_m4_a.res.toState hm1
  have hm2_pc : hm2.pc = SG_PV 85 := by
    simp only [hm2, Result.toState_pc, b_sg_lit_m4_a.res, E.eval, BinOp.eval, CmpOp.eval, hm1_s8]
    rw [byte_and_6_eq4 s8 hs8_lt256, decide_eq_true hs8_ne64]; decide
  have hm2_t0 : hm2.getReg .x5 = BitVec.ofNat 64 s8 &&& 96#64 := by
    change hm1.getReg .x24 &&& 96#64 = _; rw [hm1_s8]
  have st_r1c := sgVmBlk b_sg_lit_rs1_chk (by decide) hm2 hm2_pc trivial
  set hr1 := b_sg_lit_rs1_chk.res.toState hm2
  have hreach_rs2 :
      ∃ hm3 k2, k2 ≤ 420 ∧ Steps emuSignImage hsh k2 k2 hm3 ∧
        hm3.pc = SG_PV 90 ∧
        hm3.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE ∧
        hm3.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) ∧
        hm3.getReg .x9 = 0xfd87a8#64 ∧
        hm3.getReg .x22 = hsh.getReg .x22 ∧
        hm3.getReg .x24 = BitVec.ofNat 64 s8 ∧
        SgBitStAt hm3 st4 ∧
        (∀ a, hm3.getMem a = if a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then w2 else hsh.getMem a) := by
    by_cases hf32 : (s8 &&& 32) ≠ 0
    · rw [if_pos hf32] at hw2_eq
      obtain ⟨⟨rs1_8, st4'⟩, hrs1_c, hw2_s⟩ := hbind_m _ _ _ hw2_eq
      simp only [Option.some.injEq, Prod.mk.injEq] at hw2_s
      obtain ⟨rfl, rfl⟩ := hw2_s
      have hr1_pc : hr1.pc = SG_PV 86 := by
        simp only [hr1, Result.toState_pc, b_sg_lit_rs1_chk.res, E.eval, BinOp.eval, CmpOp.eval, hm2_t0]
        rw [hs8_m4_zero, decide_eq_false hf32]; decide
      have hr1_s0 : hr1.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := hm1_s0
      have hobl_p : b_sg_lit_rs1_pchk.res.obligs hr1 := by
        simp only [Result.obligs, b_sg_lit_rs1_pchk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hr1_s0]
        exact ⟨hmod, prev_rs1_valid acc.length hlen⟩
      have st_r1p := sgVmBlk b_sg_lit_rs1_pchk (by decide) hr1 hr1_pc hobl_p
      set hr2 := b_sg_lit_rs1_pchk.res.toState hr1
      have hr2_pc : hr2.pc = SG_PV 88 := by
        have hr1_t0 : hr1.getReg .x5 = BitVec.ofNat 64 s8 &&& 96#64 := by
          simp only [hr1, Result.toState_getReg, b_sg_lit_rs1_chk.res, RegFile.get, E.eval]; exact hm2_t0
        have hr1_t1 : hr1.getReg .x6 = 64#64 := rfl
        simp only [hr2, Result.toState_pc, b_sg_lit_rs1_pchk.res, E.eval, BinOp.eval, CmpOp.eval,
          hr1_t0, hr1_t1, hs8_m4_huff]; decide
      have st_r1call := sgVmBlk b_sg_lit_rs1_call (by decide) hr2 hr2_pc trivial
      set hr3 := b_sg_lit_rs1_call.res.toState hr2
      have hr3_mem : ∀ a, hr3.getMem a = hm1.getMem a := fun _ => rfl
      have hr3_blob : SgBlobAt hr3 := hinv.blob.of_set_uop (idx := acc.length) hlen (fun a hne => by rw [hr3_mem, hm1_mem, if_neg hne])
      have hr3_bs : SgBitStAt hr3 st3 :=
        { posLe := hm1_bs.posLe, bsEq := hm1_bs.bsEq, bufLt := hm1_bs.bufLt, remLe := hm1_bs.remLe,
          s2 := hm1_bs.s2, s3 := hm1_bs.s3, s4 := hm1_bs.s4, a2 := hm1_bs.a2 }
      obtain ⟨hr4, kr1, hkr1, st_r1h, hr4_pc, hr4_a4, _, hr4_bs, hr4_boot, hr4_mem⟩ :=
        step_huff_reg (retpc := SG_PV 89) hr3_blob hr3_bs hrs1_c rfl hm1_sp rfl (by decide)
          (by change accessValid (hm1.getReg .x8 + 0xfffffffffffffff9#64) 1 = true; rw [hm1_s0]; exact prev_rd_valid acc.length hlen)
          (by change hr3.getByte (hm1.getReg .x8 + 0xfffffffffffffff9#64) = _; rw [hm1_s0]; unfold MachineState.getByte
              rw [hr3_mem, hm1_mem, if_neg (prev_rd_ne_cur acc.length hlen)]; exact (prev_rd_read hlen hinv).1)
          (prev_rd_read hlen hinv).2
      have hobl_st : b_sg_lit_rs1_st.res.obligs hr4 := by
        simp only [Result.obligs, b_sg_lit_rs1_st.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          hr4_boot.2.1.trans hm1_s0]; exact ⟨hmod, hv2⟩
      have st_r1st := sgVmBlk b_sg_lit_rs1_st (by decide) hr4 hr4_pc hobl_st
      set hm3 := b_sg_lit_rs1_st.res.toState hr4
      refine ⟨hm3, k1 + 3 + 1 + 2 + 1 + kr1 + 1, by omega,
        Steps.of_eq ((((((st_1.trans st_m4a).trans st_r1c).trans st_r1p).trans st_r1call).trans st_r1h).trans st_r1st)
          (by dsimp only [b_sg_lit_m4_a.res, b_sg_lit_rs1_chk.res, b_sg_lit_rs1_pchk.res, b_sg_lit_rs1_call.res, b_sg_lit_rs1_st.res])
          (by dsimp only [b_sg_lit_m4_a.res, b_sg_lit_rs1_chk.res, b_sg_lit_rs1_pchk.res, b_sg_lit_rs1_call.res, b_sg_lit_rs1_st.res]),
        rfl, hr4_boot.1.trans hm1_sp, hr4_boot.2.1.trans hm1_s0, hr4_boot.2.2.1.trans hm1_s1,
        hr4_boot.2.2.2.1.2.trans hm1_s6, hr4_boot.2.2.2.2.1.trans hm1_s8,
        { posLe := hr4_bs.posLe, bsEq := hr4_bs.bsEq, bufLt := hr4_bs.bufLt, remLe := hr4_bs.remLe,
          s2 := hr4_bs.s2, s3 := hr4_bs.s3, s4 := hr4_bs.s4, a2 := hr4_bs.a2 },
        fun a => ?_⟩
      simp only [hm3, Result.toState_getMem, b_sg_lit_rs1_st.res, memEval, Addr.eval, E.eval, BinOp.eval, StoreKind.merge,
        hr4_boot.2.1.trans hm1_s0, hal2, hbo2, hr4_a4, BitVec.add_zero]
      rw [hr4_mem, hr3_mem, hm1_mem, if_pos rfl, hr4_mem, hr3_mem, hm1_mem]
      by_cases he : a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) <;> simp [he]
    · rw [if_neg hf32] at hw2_eq
      simp only [Option.some.injEq, Prod.mk.injEq] at hw2_eq
      obtain ⟨rfl, rfl⟩ := hw2_eq
      have hr1_pc : hr1.pc = SG_PV 90 := by
        simp only [hr1, Result.toState_pc, b_sg_lit_rs1_chk.res, E.eval, BinOp.eval, CmpOp.eval, hm2_t0]
        rw [hs8_m4_zero, decide_eq_true (by omega)]; decide
      exact ⟨hr1, k1 + 3 + 1, by omega,
        Steps.of_eq ((st_1.trans st_m4a).trans st_r1c)
          (by dsimp only [b_sg_lit_m4_a.res, b_sg_lit_rs1_chk.res])
          (by dsimp only [b_sg_lit_m4_a.res, b_sg_lit_rs1_chk.res]),
        hr1_pc, hm1_sp, hm1_s0, hm1_s1, hm1_s6, hm1_s8,
        { posLe := hm1_bs.posLe, bsEq := hm1_bs.bsEq, bufLt := hm1_bs.bufLt, remLe := hm1_bs.remLe,
          s2 := hm1_bs.s2, s3 := hm1_bs.s3, s4 := hm1_bs.s4, a2 := hm1_bs.a2 }, hm1_mem⟩
  obtain ⟨hm3, k2, hk2, st_2, hm3_pc, hm3_sp, hm3_s0, hm3_s1, hm3_s6, hm3_s8, hm3_bs, hm3_mem⟩ := hreach_rs2
  -- Step 3: rs2 skipped (s8 & 1 = 0 -> 94)
  have st_r2c := sgVmBlk b_sg_lit_rs2_chk (by decide) hm3 hm3_pc trivial
  set hl6 := b_sg_lit_rs2_chk.res.toState hm3
  have hl6_pc : hl6.pc = SG_PV 94 := by
    simp only [hl6, Result.toState_pc, b_sg_lit_rs2_chk.res, E.eval, BinOp.eval, CmpOp.eval, hm3_s8]
    rw [byte_flag_eq0 s8 hs8_lt256 1 (by decide), decide_eq_true hs8_even]; decide
  have hl6_s8 : hl6.getReg .x24 = BitVec.ofNat 64 s8 := hm3_s8
  -- Step 4: imm override (94..109 -> 110)
  have st_ic0 := sgVmBlk b_sg_lit_imm_chk0 (by decide) hl6 hl6_pc trivial
  set hi0 := b_sg_lit_imm_chk0.res.toState hl6
  have hreach_next :
      ∃ hl8 k8, k8 ≤ 1055 ∧ Steps emuSignImage hsh k8 k8 hl8 ∧
        hl8.pc = SG_PV 110 ∧
        hl8.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE ∧
        hl8.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) ∧
        hl8.getReg .x9 = 0xfd87a8#64 ∧
        hl8.getReg .x22 = hsh.getReg .x22 ∧
        SgBitStAt hl8 st5 ∧
        (∀ a, hl8.getMem a = if a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then w3 else hsh.getMem a) := by
    by_cases hf14 : (s8 &&& 14) ≠ 0
    · rw [if_pos hf14] at hw3_eq
      obtain ⟨⟨imm, st5'⟩, himm_c, hw3_s⟩ := hbind_m _ _ _ hw3_eq
      simp only [Option.some.injEq, Prod.mk.injEq] at hw3_s
      obtain ⟨rfl, rfl⟩ := hw3_s
      have hi0_pc : hi0.pc = SG_PV 96 := by
        simp only [hi0, Result.toState_pc, b_sg_lit_imm_chk0.res, E.eval, BinOp.eval, CmpOp.eval,
          hl6_s8, byte_flag_eq0 s8 hs8_lt256 14 (by decide), decide_eq_false hf14]; decide
      have hi0_mem : ∀ a, hi0.getMem a = hm3.getMem a := fun _ => rfl
      have hi0_blob : SgBlobAt hi0 := hinv.blob.of_set_uop (idx := acc.length) hlen (fun a hne => by rw [hi0_mem, hm3_mem, if_neg hne])
      have hi0_bs : SgBitStAt hi0 st4 :=
        { posLe := hm3_bs.posLe, bsEq := hm3_bs.bsEq, bufLt := hm3_bs.bufLt, remLe := hm3_bs.remLe,
          s2 := hm3_bs.s2, s3 := hm3_bs.s3, s4 := hm3_bs.s4, a2 := hm3_bs.a2 }
      have hi0_s8 : hi0.getReg .x24 = BitVec.ofNat 64 (s8 &&& 14) := by
        change hl6.getReg .x24 &&& 14#64 = _; rw [hl6_s8]; exact hs8_and14
      obtain ⟨h82, k82, hk82, st_82, h82_pc, h82_a1, h82_sp, h82_s0, h82_s1, h82_s6, h82_bs, h82_mem⟩ :=
        step_boot_imm (Nat.and_lt_two_pow s8 (n := 4) (by decide : 14 < 2 ^ 4))
          hi0_pc hi0_blob hi0_bs hi0_s8 hm3_sp hlen hm3_s0 hm3_s1 himm_c
      have hobl_st : b_sg_lit_imm_st.res.obligs h82 := by
        simp only [Result.obligs, b_sg_lit_imm_st.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h82_s0]; exact ⟨hmod, hv4⟩
      have st_ist := sgVmBlk b_sg_lit_imm_st (by decide) h82 h82_pc hobl_st
      set hl8 := b_sg_lit_imm_st.res.toState h82
      refine ⟨hl8, k2 + 2 + 2 + k82 + 1, by omega,
        Steps.of_eq ((((st_2.trans st_r2c).trans st_ic0).trans st_82).trans st_ist)
          (by dsimp only [b_sg_lit_rs2_chk.res, b_sg_lit_imm_chk0.res, b_sg_lit_imm_st.res])
          (by dsimp only [b_sg_lit_rs2_chk.res, b_sg_lit_imm_chk0.res, b_sg_lit_imm_st.res]),
        rfl, h82_sp, h82_s0, h82_s1, h82_s6.trans hm3_s6,
        { posLe := h82_bs.posLe, bsEq := h82_bs.bsEq, bufLt := h82_bs.bufLt, remLe := h82_bs.remLe,
          s2 := h82_bs.s2, s3 := h82_bs.s3, s4 := h82_bs.s4, a2 := h82_bs.a2 },
        fun a => ?_⟩
      simp only [hl8, Result.toState_getMem, b_sg_lit_imm_st.res, memEval, Addr.eval, E.eval, BinOp.eval, StoreKind.merge,
        h82_s0, hal4, hwo4, h82_a1, BitVec.add_zero]
      rw [h82_mem, hi0_mem, hm3_mem, if_pos rfl, h82_mem, hi0_mem, hm3_mem]
      by_cases he : a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) <;> simp [he]
    · rw [if_neg hf14] at hw3_eq
      simp only [Option.some.injEq, Prod.mk.injEq] at hw3_eq
      obtain ⟨rfl, rfl⟩ := hw3_eq
      have hi0_pc : hi0.pc = SG_PV 110 := by
        simp only [hi0, Result.toState_pc, b_sg_lit_imm_chk0.res, E.eval, BinOp.eval, CmpOp.eval, hl6_s8]
        rw [byte_flag_eq0 s8 hs8_lt256 14 (by decide), decide_eq_true (by omega)]; decide
      exact ⟨hi0, k2 + 2 + 2, by omega,
        Steps.of_eq ((st_2.trans st_r2c).trans st_ic0)
          (by dsimp only [b_sg_lit_rs2_chk.res, b_sg_lit_imm_chk0.res])
          (by dsimp only [b_sg_lit_rs2_chk.res, b_sg_lit_imm_chk0.res]),
        hi0_pc, hm3_sp, hm3_s0, hm3_s1, hm3_s6,
        { posLe := hm3_bs.posLe, bsEq := hm3_bs.bsEq, bufLt := hm3_bs.bufLt, remLe := hm3_bs.remLe,
          s2 := hm3_bs.s2, s3 := hm3_bs.s3, s4 := hm3_bs.s4, a2 := hm3_bs.a2 }, hm3_mem⟩
  obtain ⟨hl8, k8, hk8, st_8, hl8_pc, hl8_sp, hl8_s0, hl8_s1, hl8_s6, hl8_bs, hl8_mem⟩ := hreach_next
  -- Step 5: advance x8 by 8 and fall through to SG_PV 112
  have st_nxt := sgVmBlk b_sg_lit_next (by decide) hl8 hl8_pc trivial
  set h9 := b_sg_lit_next.res.toState hl8
  have h9_s0 : h9.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * (acc.length + 1)) := by
    change hl8.getReg .x8 + 8#64 = _
    rw [hl8_s0, BitVec.add_assoc]
    exact congrArg (SG_VM_UOPS + ·) (by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have h9_pc : h9.pc = SG_PV 112 := by
    simp only [h9, Result.toState_pc, b_sg_lit_next.res, E.eval, CmpOp.eval, hl8_bs.a2]; decide
  refine ⟨h9, k8 + 2, by omega,
    Steps.of_eq (st_8.trans st_nxt) (by dsimp only [b_sg_lit_next.res]) (by dsimp only [b_sg_lit_next.res]),
    h9_pc, {
      lenLe := by simp; omega
      sp := hl8_sp, s0 := h9_s0, s1 := hl8_s1
      s6 := hl8_s6.trans hinv.s6
      lastDLt := hinv.lastDLt
      blob := hinv.blob.of_set_uop (idx := acc.length) hlen (fun a hne => by change hl8.getMem a = _; rw [hl8_mem, if_neg hne])
      bs := { posLe := hl8_bs.posLe, bsEq := hl8_bs.bsEq, bufLt := hl8_bs.bufLt, remLe := hl8_bs.remLe,
              s2 := hl8_bs.s2, s3 := hl8_bs.s3, s4 := hl8_bs.s4, a2 := hl8_bs.a2 }
      uops := fun i hi => by
        change hl8.getMem _ = _
        rw [hl8_mem]
        simp only [List.length_cons] at hi
        by_cases heq : i = acc.length
        · subst heq
          rw [if_pos rfl, List.reverse_cons, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [List.length_reverse])]
          simp [List.length_reverse, optWordVal]
        · have hlt : i < acc.length := by omega
          rw [if_neg (uops_slot_ne_earlier acc.length i hlt hlen)]
          rw [List.reverse_cons, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [List.length_reverse]; exact hlt)]
          rw [← List.getD_eq_getElem?_getD]
          exact hinv.uops i hlt
      zeroTail := fun i hi1 hi2 => by
        change hl8.getMem _ = _
        rw [hl8_mem, if_neg (uops_slot_ne_later acc.length i (by simp at hi1; omega) hi2)]
        exact hinv.zeroTail i (by simp at hi1; omega) hi2
      pre0 := by
        change hl8.getMem _ = _
        rw [hl8_mem, if_neg (Ne.symm (uops_slot_ne_pre0 acc.length hlen))]; exact hinv.pre0
      outM := fun a ha => by
        change hl8.getMem _ = _
        rw [hl8_mem, if_neg (uops_slot_ne_outside acc.length hlen ha)]
        exact hinv.outM a ha }⟩

private theorem sg_step_boot_loop {h0 : MachineState} :
    ∀ (fuel rem : Nat) (h : MachineState) (acc : List (Option Word)) (st : SgBitSt) (lastD : Nat) (out : List (Option Word)) (stf : SgBitSt),
      acc.length + rem = SG_N_UOPS →
      sgDecodeAux sgTTagCnts sgTRegCnts sgTImm sgTagInfo fuel rem st lastD acc = some (out, stf) →
      SgBootInv h h0 acc st lastD →
      (h.pc = SG_PV 112 ∨ h.pc = SG_PV 3 ∧ 0 < rem) →
      ∃ h' k, k ≤ 1520 * (fuel + 1) ∧ Steps emuSignImage h k k h' ∧
        h'.pc = SG_PV 113 ∧
        (∃ lastDf, SgBootInv h' h0 out.reverse stf lastDf) ∧ out.length = SG_N_UOPS := by
  intro fuel
  induction fuel with
  | zero =>
    intro rem h acc st lastD out stf hsum hdec hinv hpc
    cases rem with
    | zero =>
      rw [sgDecodeAux_zero] at hdec; cases hdec
      have hpc : h.pc = SG_PV 112 := hpc.resolve_right (by simp)
      have st1 := sgVmBlk b_sg_bl_chk (by decide) h hpc trivial
      set h1 := b_sg_bl_chk.res.toState h
      have h1_pc : h1.pc = SG_PV 113 := by
        simp only [h1, Result.toState_pc, b_sg_bl_chk.res, E.eval, CmpOp.eval, hinv.s0, hinv.s1]
        have heq : acc.length = SG_N_UOPS := by omega
        rw [heq]; decide
      refine ⟨h1, 1, by omega, st1, h1_pc, ⟨lastD, ?_⟩, by simp; omega⟩
      rw [List.reverse_reverse]
      exact { lenLe := hinv.lenLe, sp := hinv.sp, s0 := hinv.s0, s1 := hinv.s1, s6 := hinv.s6, lastDLt := hinv.lastDLt, blob := hinv.blob,
              bs := { posLe := hinv.bs.posLe, bsEq := hinv.bs.bsEq, bufLt := hinv.bs.bufLt, remLe := hinv.bs.remLe, s2 := hinv.bs.s2, s3 := hinv.bs.s3, s4 := hinv.bs.s4, a2 := hinv.bs.a2 },
              uops := hinv.uops, zeroTail := hinv.zeroTail, pre0 := hinv.pre0, outM := hinv.outM }
    | succ r => rw [sgDecodeAux_zero_succ] at hdec; cases hdec
  | succ f ih =>
    intro rem h acc st lastD out stf hsum hdec hinv hpc
    cases rem with
    | zero =>
      rw [sgDecodeAux_zero] at hdec; cases hdec
      have hpc : h.pc = SG_PV 112 := hpc.resolve_right (by simp)
      have st1 := sgVmBlk b_sg_bl_chk (by decide) h hpc trivial
      set h1 := b_sg_bl_chk.res.toState h
      have h1_pc : h1.pc = SG_PV 113 := by
        simp only [h1, Result.toState_pc, b_sg_bl_chk.res, E.eval, CmpOp.eval, hinv.s0, hinv.s1]
        have heq : acc.length = SG_N_UOPS := by omega
        rw [heq]; decide
      refine ⟨h1, 1, by omega, st1, h1_pc, ⟨lastD, ?_⟩, by simp; omega⟩
      rw [List.reverse_reverse]
      exact { lenLe := hinv.lenLe, sp := hinv.sp, s0 := hinv.s0, s1 := hinv.s1, s6 := hinv.s6, lastDLt := hinv.lastDLt, blob := hinv.blob,
              bs := { posLe := hinv.bs.posLe, bsEq := hinv.bs.bsEq, bufLt := hinv.bs.bufLt, remLe := hinv.bs.remLe, s2 := hinv.bs.s2, s3 := hinv.bs.s3, s4 := hinv.bs.s4, a2 := hinv.bs.a2 },
              uops := hinv.uops, zeroTail := hinv.zeroTail, pre0 := hinv.pre0, outM := hinv.outM }
    | succ r =>
      have hlen : acc.length < SG_N_UOPS := by omega
      set h1 := b_sg_bl_chk.res.toState h
      have h1_pc : h1.pc = SG_PV 3 := by
        simp only [h1, Result.toState_pc, b_sg_bl_chk.res, E.eval, CmpOp.eval, hinv.s0, hinv.s1]
        have hult : BitVec.ult (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length))
            (0xfd87a8#64) = true := by
          simp only [BitVec.ult, SG_VM_UOPS, SG_N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_true_eq]
          simp only [SG_N_UOPS] at hlen; omega
        rw [hult]; decide
      have hchk : ∃ c, c ≤ 1 ∧ Steps emuSignImage h c c h1 := by
        rcases hpc with hp | ⟨hp, _⟩
        · exact ⟨1, le_rfl, sgVmBlk b_sg_bl_chk (by decide) h hp trivial⟩
        · have heq : h = h1 := by
            exact ShrincsGolfCandidate.M167_2832.Machine.Rv.MachineState.ext'
              (by funext r; cases r <;> rfl) rfl rfl (hp.trans h1_pc.symm) rfl rfl rfl rfl
          exact ⟨0, by decide, by rw [← heq]; exact Steps.refl h⟩
      obtain ⟨kchk, hkchk, st_chk1⟩ := hchk
      rw [sgDecodeAux_succ] at hdec
      cases htag : sgHuffDecOrd sgTTagCnts st with
      | none => rw [htag] at hdec; cases hdec
      | some pt =>
        rcases pt with ⟨tid, st1⟩
        rw [htag, opt_bind_some] at hdec; dsimp only at hdec
        cases hop : sgTagInfo[tid]? with
        | none => rw [hop] at hdec; cases hdec
        | some opB =>
          rw [hop, opt_bind_some] at hdec
          cases hfl : sgTagInfo[SG_N_TAGS + tid]? with
          | none => rw [hfl] at hdec; cases hdec
          | some flB =>
            rw [hfl, opt_bind_some] at hdec
            obtain ⟨h7, kt, hkt, st_tag, h7_inv, h7_pc_if, h7_s8, h7_s9⟩ :=
              sg_boot_fetch_tag hlen hinv h1_pc htag hop hfl
            have st_pre : Steps emuSignImage h (kchk + 2 + kt + 1 + 1 + 1) (kchk + 2 + kt + 1 + 1 + 1) h7 :=
              Steps.of_eq (st_chk1.trans st_tag) (by omega) (by omega)
            by_cases hfl_hi : (flB.toNat &&& 128) ≠ 0
            · -- LZ / SKIP branch (S2 MRU[0] + S1 signed bias + S3 sub inside lz_cp)
              rw [if_pos hfl_hi] at hdec
              have h7_pc : h7.pc = SG_PV 8 := by rw [h7_pc_if, if_neg hfl_hi]
              have st_mru := sgVmBlk b_sg_lz_mru_chk (by decide) h7 h7_pc trivial
              set hmru := b_sg_lz_mru_chk.res.toState h7
              have hreach_dist :
                  ∃ hd kd d0 st2, kd ≤ 205 ∧ d0 < 2 ^ 15 ∧
                    Steps emuSignImage h7 kd kd hd ∧
                    hd.pc = SG_PV 13 ∧
                    hd.getReg .x24 = flB.signExtend 64 ∧
                    hd.getReg .x25 = opB.signExtend 64 ∧
                    SgBootInv hd h0 acc st2 d0 ∧
                    (let opLo := opB.toNat &&& 15
                     let d := d0 + 1
                     if opLo = 0 then
                       if (flB.toNat &&& 16) = 0 then
                         if d > r + 1 then none
                         else sgDecodeAux sgTTagCnts sgTRegCnts sgTImm sgTagInfo f (r + 1 - d) st2 d0 (List.replicate d none ++ acc)
                       else
                         if d = 0 ∨ d > acc.length then none
                         else do
                           let ow ← acc[d - 1]?
                           let src ← ow
                           let (w3, st) ← sgDecodeMask sgTRegCnts sgTImm opB.toNat flB.toNat src (prevRdOf acc) st2
                           sgDecodeAux sgTTagCnts sgTRegCnts sgTImm sgTagInfo f r st d0 (some w3 :: acc)
                     else
                       if opLo > r + 1 ∨ d = 0 ∨ d > acc.length then none
                       else do
                         let biasImm : Word := (opB.signExtend 64 &&& 0xfffffffffffffff0#64) <<< 31
                         let biasReg : Word := BitVec.ofNat 64 (flB.toNat &&& 64) <<< ((flB.toNat ||| 5) % 64)
                         let bias : Word := biasImm ||| biasReg
                         let acc' ← sgLzCopy bias opLo d acc
                         sgDecodeAux sgTTagCnts sgTRegCnts sgTImm sgTagInfo f (r + 1 - opLo) st2 d0 acc') = some (out, stf) := by
                by_cases hmru32 : (flB.toNat &&& 32) ≠ 0
                · rw [if_pos hmru32, opt_bind_some] at hdec; dsimp only at hdec
                  have hmru_pc : hmru.pc = SG_PV 13 := by
                    simp only [hmru, Result.toState_pc, b_sg_lz_mru_chk.res, E.eval, BinOp.eval, CmpOp.eval, h7_s8]
                    rw [signExtend_byte_and_32_ne_zero flB, decide_eq_true hmru32]; decide
                  refine ⟨hmru, 2, lastD, st1, by decide, h7_inv.lastDLt, st_mru, hmru_pc, h7_s8, h7_s9,
                    { lenLe := h7_inv.lenLe, sp := h7_inv.sp, s0 := h7_inv.s0, s1 := h7_inv.s1,
                      s6 := h7_inv.s6, lastDLt := h7_inv.lastDLt,
                      blob := h7_inv.blob,
                      bs := { posLe := h7_inv.bs.posLe, bsEq := h7_inv.bs.bsEq, bufLt := h7_inv.bs.bufLt,
                              remLe := h7_inv.bs.remLe, s2 := h7_inv.bs.s2, s3 := h7_inv.bs.s3,
                              s4 := h7_inv.bs.s4, a2 := h7_inv.bs.a2 },
                      uops := h7_inv.uops, zeroTail := h7_inv.zeroTail, pre0 := h7_inv.pre0, outM := h7_inv.outM }, hdec⟩
                · rw [if_neg hmru32] at hdec
                  cases hrb : sgReadBits (flB.toNat &&& 15) st1 with
                  | none => rw [hrb] at hdec; cases hdec
                  | some prb =>
                    rcases prb with ⟨d0, st2⟩
                    rw [hrb, opt_bind_some, opt_bind_some] at hdec; dsimp only at hdec
                    have hmru_pc : hmru.pc = SG_PV 10 := by
                      simp only [hmru, Result.toState_pc, b_sg_lz_mru_chk.res, E.eval, BinOp.eval, CmpOp.eval, h7_s8]
                      rw [signExtend_byte_and_32_ne_zero flB, decide_eq_false hmru32]; decide
                    have st_dc := sgVmBlk b_sg_lz_dist_call (by decide) hmru hmru_pc trivial
                    set hdc := b_sg_lz_dist_call.res.toState hmru
                    have hdc_a7 : hdc.getReg .x17 = BitVec.ofNat 64 (flB.toNat &&& 15) := by
                      change h7.getReg .x24 &&& 15#64 = _; rw [h7_s8]; exact signExtend_byte_and_15 flB
                    have hdc_bs : SgBitStAt hdc st1 :=
                      { posLe := h7_inv.bs.posLe, bsEq := h7_inv.bs.bsEq, bufLt := h7_inv.bs.bufLt,
                        remLe := h7_inv.bs.remLe, s2 := h7_inv.bs.s2, s3 := h7_inv.bs.s3, s4 := h7_inv.bs.s4, a2 := h7_inv.bs.a2 }
                    have hdb_le : (flB.toNat &&& 15) ≤ 15 := by have := Nat.and_lt_two_pow flB.toNat (n := 4) (by decide : 15 < 2 ^ 4); omega
                    obtain ⟨hd0, krb, hkrb, st_rb, hd0_pc, hd0_a1, _, hd0_lt, hd0_bs, hd0_boot, hd0_mem⟩ :=
                      step_read_bits (retpc := SG_PV 12) (by omega) (h7_inv.blob.of_mem_eq (h' := hdc) (fun _ => rfl)) hdc_bs hrb rfl hdc_a7 rfl (by decide)
                    have st_s6 := sgVmBlk b_sg_lz_set_s6 (by decide) hd0 hd0_pc trivial
                    set hd := b_sg_lz_set_s6.res.toState hd0
                    have hd0_lt' : d0 < 2 ^ 15 := lt_of_lt_of_le hd0_lt (Nat.pow_le_pow_right (by omega) hdb_le)
                    have hd_s6 : hd.getReg .x22 = BitVec.ofNat 64 (8 * d0) := by
                      change hd0.getReg .x11 <<< ((3#64 : Word).toNat % 64) = _
                      rw [hd0_a1]
                      have h3m : ((3#64 : Word).toNat % 64) = 3 := by decide
                      rw [h3m]; apply BitVec.eq_of_toNat_eq
                      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
                      omega
                    refine ⟨hd, 2 + 2 + krb + 1, d0, st2, by omega, hd0_lt',
                      Steps.of_eq (((st_mru.trans st_dc).trans st_rb).trans st_s6)
                        (by dsimp only [b_sg_lz_mru_chk.res, b_sg_lz_dist_call.res, b_sg_lz_set_s6.res])
                        (by dsimp only [b_sg_lz_mru_chk.res, b_sg_lz_dist_call.res, b_sg_lz_set_s6.res]),
                      rfl, hd0_boot.2.2.2.2.1.trans h7_s8, hd0_boot.2.2.2.2.2.trans h7_s9,
                      { lenLe := h7_inv.lenLe
                        sp := hd0_boot.1.trans h7_inv.sp
                        s0 := hd0_boot.2.1.trans h7_inv.s0
                        s1 := hd0_boot.2.2.1.trans h7_inv.s1
                        s6 := hd_s6
                        lastDLt := hd0_lt'
                        blob := h7_inv.blob.of_mem_eq (h' := hd) hd0_mem
                        bs := { posLe := hd0_bs.posLe, bsEq := hd0_bs.bsEq, bufLt := hd0_bs.bufLt,
                                remLe := hd0_bs.remLe, s2 := hd0_bs.s2, s3 := hd0_bs.s3, s4 := hd0_bs.s4, a2 := hd0_bs.a2 }
                        uops := fun i hi => (hd0_mem _).trans (h7_inv.uops i hi)
                        zeroTail := fun i hi1 hi2 => (hd0_mem _).trans (h7_inv.zeroTail i hi1 hi2)
                        pre0 := (hd0_mem _).trans h7_inv.pre0
                        outM := fun a ha => (hd0_mem a).trans (h7_inv.outM a ha) }, hdec⟩
              obtain ⟨hd, kd, d0, st2, hkd, hd0_lt, st_dist, hd_pc, hd_s8, hd_s9, hd_inv, hdec_d⟩ := hreach_dist
              dsimp only at hdec_d
              have st_sh := sgVmBlk b_sg_lz_sh (by decide) hd hd_pc trivial
              set hsh := b_sg_lz_sh.res.toState hd
              have hsh_a2 : hsh.getReg .x12 = BitVec.ofNat 64 (opB.toNat &&& 15) := by
                change hd.getReg .x25 &&& 15#64 = _; rw [hd_s9]; exact signExtend_byte_and_15 opB
              by_cases hop0 : (opB.toNat &&& 15) = 0
              · -- SKIP / MASK LZ branch (`SG_PV 27`)
                rw [if_pos hop0] at hdec_d
                have hsh_pc : hsh.pc = SG_PV 27 := by
                  simp only [hsh, Result.toState_pc, b_sg_lz_sh.res, E.eval, BinOp.eval, CmpOp.eval, hd_s9, signExtend_byte_and_15, hop0]
                  decide
                by_cases hfl16 : (flB.toNat &&& 16) = 0
                · -- SKIP branch
                  rw [if_pos hfl16] at hdec_d
                  by_cases hgt : d0 + 1 > r + 1
                  · rw [if_pos hgt] at hdec_d; cases hdec_d
                  · rw [if_neg hgt] at hdec_d
                    have hsh_s8 : hsh.getReg .x24 = flB.signExtend 64 := hd_s8
                    have st_skc := sgVmBlk b_sg_skip_chk (by decide) hsh hsh_pc trivial
                    set hskc := b_sg_skip_chk.res.toState hsh
                    have hskc_pc : hskc.pc = SG_PV 38 := by
                      simp only [hskc, Result.toState_pc, b_sg_skip_chk.res, E.eval, BinOp.eval, CmpOp.eval,
                        hsh_s8, signExtend_byte_and_16_eq0 flB, decide_eq_true hfl16]; decide
                    have st_sk1 := sgVmBlk b_sg_skip (by decide) hskc hskc_pc trivial
                    set hsk1 := b_sg_skip.res.toState hskc
                    have st_sk2 := sgVmBlk b_sg_lit_next (by decide) hsk1 rfl trivial
                    set hsk := b_sg_lit_next.res.toState hsk1
                    have hsk_pc : hsk.pc = SG_PV 112 := by
                      simp only [hsk, hsk1, hskc, Result.toState_pc, Result.toState_getReg, b_sg_lit_next.res, b_sg_skip.res, b_sg_skip_chk.res,
                        RegFile.get, E.eval, CmpOp.eval, hsh_a2, hop0]
                      decide
                    have hsk_s0 : hsk.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * (acc.length + (d0 + 1))) := by
                      change (hd.getReg .x8 + hd.getReg .x22) + 8#64 = _
                      rw [hd_inv.s0, hd_inv.s6, BitVec.add_assoc, BitVec.add_assoc]; congr 1
                      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                    have hsk_inv : SgBootInv hsk h0 (List.replicate (d0 + 1) none ++ acc) st2 d0 := {
                      lenLe := by simp; omega
                      sp := hd_inv.sp
                      s0 := by rw [List.length_append, List.length_replicate, Nat.add_comm]; exact hsk_s0
                      s1 := hd_inv.s1
                      s6 := hd_inv.s6
                      lastDLt := hd0_lt
                      blob := hd_inv.blob
                      bs := { posLe := hd_inv.bs.posLe, bsEq := hd_inv.bs.bsEq, bufLt := hd_inv.bs.bufLt,
                              remLe := hd_inv.bs.remLe, s2 := hd_inv.bs.s2, s3 := hd_inv.bs.s3, s4 := hd_inv.bs.s4, a2 := by rw [← hop0]; exact hsh_a2 }
                      uops := fun i hi => by
                        change hd.getMem _ = _
                        rw [List.getD_eq_getElem?_getD, opt_getD_replicate_append]
                        by_cases hlt : i < acc.length
                        · rw [if_pos hlt, ← List.getD_eq_getElem?_getD]; exact hd_inv.uops i hlt
                        · rw [if_neg hlt]; simp only [optWordVal]
                          exact hd_inv.zeroTail i (by omega) (by simp at hi; omega)
                      zeroTail := fun i hi1 hi2 => hd_inv.zeroTail i (by simp at hi1; omega) hi2
                      pre0 := hd_inv.pre0
                      outM := hd_inv.outM }
                    obtain ⟨hf', kf, hkf, st_f, hf_pc, hf_inv, hf_len⟩ :=
                      ih (r + 1 - (d0 + 1)) hsk (List.replicate (d0 + 1) none ++ acc) st2 d0 out stf
                        (by simp; omega) hdec_d hsk_inv (.inl hsk_pc)
                    exact ⟨hf', (kchk + 2 + kt + 1 + 1 + 1) + kd + 2 + 2 + 2 + 2 + kf, by omega,
                      Steps.of_eq ((((((st_pre.trans st_dist).trans st_sh).trans st_skc).trans st_sk1).trans st_sk2).trans st_f)
                        (by dsimp only [b_sg_lz_sh.res, b_sg_skip_chk.res, b_sg_skip.res, b_sg_lit_next.res])
                        (by dsimp only [b_sg_lz_sh.res, b_sg_skip_chk.res, b_sg_skip.res, b_sg_lit_next.res]),
                      hf_pc, hf_inv, hf_len⟩
                · -- MASK LZ branch (`flB & 16 ≠ 0`)
                  rw [if_neg hfl16] at hdec_d
                  by_cases hbad : d0 + 1 = 0 ∨ d0 + 1 > acc.length
                  · rw [if_pos hbad] at hdec_d; cases hdec_d
                  · rw [if_neg hbad] at hdec_d
                    have hda : d0 + 1 ≤ acc.length := by omega
                    have hget_eq : acc[d0 + 1 - 1]? = some (acc[d0]'(by omega)) := by
                      simpa using List.getElem?_eq_getElem (l := acc) (i := d0) (by omega)
                    rw [hget_eq, opt_bind_some] at hdec_d
                    cases hsrc : acc[d0]'(by omega) with
                    | none => rw [hsrc] at hdec_d; cases hdec_d
                    | some src =>
                      rw [hsrc, opt_bind_some] at hdec_d
                      cases hmk : sgDecodeMask sgTRegCnts sgTImm opB.toNat flB.toNat src (prevRdOf acc) st2 with
                      | none => rw [hmk] at hdec_d; cases hdec_d
                      | some pmk =>
                        rcases pmk with ⟨w3, st5⟩
                        rw [hmk, opt_bind_some] at hdec_d
                        have hsh_inv : SgBootInv hsh h0 acc st2 d0 := {
                          lenLe := hd_inv.lenLe, sp := hd_inv.sp, s0 := hd_inv.s0, s1 := hd_inv.s1,
                          s6 := hd_inv.s6, lastDLt := hd0_lt, blob := hd_inv.blob,
                          bs := { posLe := hd_inv.bs.posLe, bsEq := hd_inv.bs.bsEq, bufLt := hd_inv.bs.bufLt,
                                  remLe := hd_inv.bs.remLe, s2 := hd_inv.bs.s2, s3 := hd_inv.bs.s3,
                                  s4 := hd_inv.bs.s4, a2 := by rw [← hop0]; exact hsh_a2 },
                          uops := hd_inv.uops, zeroTail := hd_inv.zeroTail, pre0 := hd_inv.pre0, outM := hd_inv.outM }
                        obtain ⟨hmk_s, kmk, hkmk, st_mk, hmk_pc, hmk_inv⟩ :=
                          step_boot_mask hlen hda hsrc hsh_inv hsh_pc hd_s8 hd_s9 hfl16 hmk
                        obtain ⟨hf', kf, hkf, st_f, hf_pc, hf_inv, hf_len⟩ :=
                          ih r hmk_s (some w3 :: acc) st5 d0 out stf (by simp; omega) hdec_d hmk_inv (.inl hmk_pc)
                        exact ⟨hf', (kchk + 2 + kt + 1 + 1 + 1) + kd + 2 + kmk + kf, by omega,
                          Steps.of_eq ((((st_pre.trans st_dist).trans st_sh).trans st_mk).trans st_f)
                            (by dsimp only [b_sg_lz_sh.res])
                            (by dsimp only [b_sg_lz_sh.res]),
                          hf_pc, hf_inv, hf_len⟩
              · -- Biased LZ branch
                rw [if_neg hop0] at hdec_d
                by_cases hbad : (opB.toNat &&& 15) > r + 1 ∨ d0 + 1 = 0 ∨ d0 + 1 > acc.length
                · rw [if_pos hbad] at hdec_d; cases hdec_d
                · rw [if_neg hbad] at hdec_d
                  set bias : Word := ((opB.signExtend 64 &&& 0xfffffffffffffff0#64) <<< 31) |||
                    ((BitVec.ofNat 64 (flB.toNat &&& 64)) <<< ((flB.toNat ||| 5) % 64))
                  cases hlz : sgLzCopy bias (opB.toNat &&& 15) (d0 + 1) acc with
                  | none => rw [hlz] at hdec_d; cases hdec_d
                  | some acc' =>
                    rw [hlz, opt_bind_some] at hdec_d
                    have hop_lt : (opB.toNat &&& 15) < 16 := Nat.and_lt_two_pow _ (n := 4) (by decide : 15 < 2 ^ 4)
                    have hsh_pc : hsh.pc = SG_PV 15 := by
                      simp only [hsh, Result.toState_pc, b_sg_lz_sh.res, E.eval, BinOp.eval, CmpOp.eval, hd_s9, signExtend_byte_and_15]
                      rw [beq_eq_false_iff_ne.mpr (bne_iff_ne.mp (bv_ofNat_bne_zero hop0 (by omega)))]; decide
                    have st_bi := sgVmBlk b_sg_lz_bias (by decide) hsh hsh_pc trivial
                    set hbi := b_sg_lz_bias.res.toState hsh
                    have hbi_t2 : hbi.getReg .x7 = bias := by
                      change (((hd.getReg .x25 &&& 0xfffffffffffffff0#64) <<< ((31#64 : Word).toNat % 64)) |||
                        ((hd.getReg .x24 &&& 64#64) <<< ((hd.getReg .x24 ||| 5#64).toNat % 64))) = bias
                      rw [hd_s9, hd_s8]; exact sg_lz_bias_eq opB flB
                    have hbi_s9 : hbi.getReg .x12 = BitVec.ofNat 64 (opB.toNat &&& 15) := hsh_a2
                    have hbi_inv : SgBootInv hbi h0 acc st2 d0 (opB.toNat &&& 15) := {
                      lenLe := hd_inv.lenLe
                      sp := hd_inv.sp
                      s0 := hd_inv.s0
                      s1 := hd_inv.s1
                      s6 := hd_inv.s6
                      lastDLt := hd0_lt
                      blob := hd_inv.blob
                      bs := { posLe := hd_inv.bs.posLe, bsEq := hd_inv.bs.bsEq, bufLt := hd_inv.bs.bufLt,
                              remLe := hd_inv.bs.remLe, s2 := hd_inv.bs.s2, s3 := hd_inv.bs.s3, s4 := hd_inv.bs.s4, a2 := hbi_s9 }
                      uops := hd_inv.uops
                      zeroTail := hd_inv.zeroTail
                      pre0 := hd_inv.pre0
                      outM := hd_inv.outM }
                    obtain ⟨hcp, kcp, hkcp, st_cp, hcp_pc, hcp_inv⟩ :=
                      step_lz_cp bias d0 (opB.toNat &&& 15) hbi acc acc' st2
                        (by omega) (by omega) (by omega) (by omega) hlz hbi_inv rfl hbi_t2 hbi_s9
                    have hlen' := sgLzCopy_dist_le bias (opB.toNat &&& 15) (d0 + 1) acc acc' hlz
                    obtain ⟨hf', kf, hkf, st_f, hf_pc, hf_inv, hf_len⟩ :=
                      ih (r + 1 - (opB.toNat &&& 15)) hcp acc' st2 d0 out stf (by omega) hdec_d hcp_inv (.inl hcp_pc)
                    exact ⟨hf', (kchk + 2 + kt + 1 + 1 + 1) + kd + 2 + 6 + kcp + kf, by omega,
                      Steps.of_eq (((((st_pre.trans st_dist).trans st_sh).trans st_bi).trans st_cp).trans st_f)
                        (by dsimp only [b_sg_lz_sh.res, b_sg_lz_bias.res])
                        (by dsimp only [b_sg_lz_sh.res, b_sg_lz_bias.res]),
                      hf_pc, hf_inv, hf_len⟩
            · -- LIT branch
              obtain ⟨rd8, st2, rs1_8, st3, rs2_8, st4, imm, st5, hrd_c, hrs1_c, hrs2_c, himm_c, hdec'⟩ :=
                sgDecodeAux_lit_split sgTTagCnts sgTRegCnts sgTImm sgTagInfo f r st1 lastD acc opB flB (out, stf) hfl_hi hdec
              have hfl_lo : (flB.toNat &&& 128) = 0 := by omega
              have h7_pc : h7.pc = SG_PV 74 := by rw [h7_pc_if, if_pos hfl_lo]
              have h7_s8' : h7.getReg .x24 = BitVec.ofNat 64 flB.toNat := by
                rw [h7_s8]; exact signExtend_byte_eq_ofNat flB hfl_lo
              obtain ⟨hlit, klit, hklit, st_lit, hlit_pc, hlit_inv⟩ :=
                step_boot_lit hlen h7_inv h7_pc h7_s8' h7_s9 hfl_lo hrd_c hrs1_c hrs2_c himm_c
              obtain ⟨hf', kf, hkf, st_f, hf_pc, hf_inv, hf_len⟩ :=
                ih r hlit (some (sgPackUop opB.toNat rd8 rs1_8 rs2_8 imm) :: acc) st5 lastD out stf
                  (by simp; omega) hdec' hlit_inv (.inl hlit_pc)
              exact ⟨hf', (kchk + 2 + kt + 1 + 1 + 1) + klit + kf, by omega,
                (st_pre.trans st_lit).trans st_f, hf_pc, hf_inv, hf_len⟩

/-! ### 6. Zeroing the packed boot blob `[SG_VM_DATA_BASE, SG_DB)` -/

theorem sg_step_zero_blob :
    ∀ n k (_hn : 0 < n) (_hk : k + n = SG_BLOB_ZERO_DWORDS) {h : MachineState},
      h.pc = SG_PV 115 →
      h.getReg .x2 = BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * k) →
      h.getReg .x18 = SG_BLOB_RAW_END →
      ∃ h', Steps emuSignImage h (3 * n) (3 * n) h' ∧
        h'.pc = SG_PV 118 ∧
        (∀ r : Reg, r ≠ .x2 → h'.getReg r = h.getReg r) ∧
        (∀ a : Word, h'.getMem a =
          if ∃ j < n, a = BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * (k + j)) then 0#64 else h.getMem a) := by
  intro n
  induction n with
  | zero => intro _ hn; omega
  | succ n ih =>
    intro k _ hk h hpc hsp ht0
    have hv : accessValid (BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * k)) 8 = true := by
      apply accessValid_of_nat _ 8
      · simp only [BitVec.toNat_ofNat, SG_VM_DATA_BASE, SG_BLOB_ZERO_DWORDS, MEMORY_BYTES] at hk ⊢; omega
      · simp only [BitVec.toNat_ofNat, SG_VM_DATA_BASE, SG_BLOB_ZERO_DWORDS, MEMORY_BYTES] at hk ⊢; omega
    have hobl : b_sg_zero_blob.res.obligs h := by
      simp only [Result.obligs, b_sg_zero_blob.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        hsp, BitVec.add_zero]
      exact hv
    have st1 := sgVmBlk b_sg_zero_blob (by decide) h hpc hobl
    set h1 := b_sg_zero_blob.res.toState h
    have h1_sp : h1.getReg .x2 = BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * (k + 1)) := by
      change h.getReg .x2 + 8#64 = _
      rw [hsp]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE, SG_BLOB_ZERO_DWORDS] at hk ⊢; omega
    have h1_mem : ∀ a, h1.getMem a =
        if a = BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * k) then 0#64 else h.getMem a := by
      intro a
      simp only [h1, Result.toState_getMem, b_sg_zero_blob.res, memEval, Addr.eval, E.eval,
        hsp, BitVec.add_zero]
    have h1_reg : ∀ r : Reg, r ≠ .x2 → h1.getReg r = h.getReg r := fun r hr => by
      cases r <;> first | exact absurd rfl hr | rfl
    by_cases hn0 : n = 0
    · rw [hn0] at hk ⊢
      have hk_last : k = SG_BLOB_ZERO_DWORDS - 1 := by unfold SG_BLOB_ZERO_DWORDS at hk ⊢; omega
      have h1_pc : h1.pc = SG_PV 118 := by
        simp only [h1, Result.toState_pc, b_sg_zero_blob.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [show h.getReg .x2 + 8#64 = BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * (k + 1)) from h1_sp,
            hk_last, ht0]; decide
      refine ⟨h1, Steps.of_eq st1 (by dsimp only [b_sg_zero_blob.res]) (by dsimp only [b_sg_zero_blob.res]),
        h1_pc, h1_reg, fun a => ?_⟩
      rw [h1_mem]
      by_cases heq : a = BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * k)
      · rw [if_pos heq, if_pos ⟨0, by omega, by simpa using heq⟩]
      · rw [if_neg heq, if_neg (by rintro ⟨j, hj, rfl⟩; exact heq (by congr 2; omega))]
    · have hult : BitVec.ult (BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * (k + 1))) SG_BLOB_RAW_END = true := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, SG_VM_DATA_BASE, SG_BLOB_ZERO_DWORDS, SG_BLOB_RAW_END, decide_eq_true_eq] at hk ⊢; omega
      have h1_pc : h1.pc = SG_PV 115 := by
        simp only [h1, Result.toState_pc, b_sg_zero_blob.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [show h.getReg .x2 + 8#64 = BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * (k + 1)) from h1_sp,
            ht0, hult]; decide
      obtain ⟨h2, st2, h2_pc, h2_reg, h2_mem⟩ :=
        ih (k + 1) (by omega) (by omega) h1_pc h1_sp ((h1_reg .x18 (by decide)).trans ht0)
      refine ⟨h2, Steps.of_eq (st1.trans st2) (by dsimp only [b_sg_zero_blob.res]; omega) (by dsimp only [b_sg_zero_blob.res]; omega),
        h2_pc, fun r hr => (h2_reg r hr).trans (h1_reg r hr), fun a => ?_⟩
      rw [h2_mem a, h1_mem a]
      by_cases hex : ∃ j < n, a = BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * (k + 1 + j))
      · rw [if_pos hex]
        rcases hex with ⟨j, hj, rfl⟩
        rw [if_pos ⟨j + 1, by omega, by congr 2; omega⟩]
      · rw [if_neg hex]
        by_cases heq : a = BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * k)
        · rw [if_pos heq, if_pos ⟨0, by omega, by simpa using heq⟩]
        · rw [if_neg heq, if_neg]
          rintro ⟨j, hj, rfl⟩
          cases j with
          | zero => exact heq (by simp)
          | succ j' => exact hex ⟨j', by omega, by congr 2; omega⟩

/-! ### 7. End-to-end boot theorem `sg_boot_unpack` -/

private abbrev SG_BLOB_PAD : Nat := 8 * SG_BLOB_DWORDS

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
      · rw [setMem_getMem_ne _ _ hhit, setMem_getMem_ne _ _ hhit, heq]

private theorem getMem_emuSgInit_vs_bootGuestInit (sk : SecretKey) (msg : Message) (a : Word)
    (hnotblob : ∀ j < SG_BLOB_ZERO_DWORDS, a ≠ BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * j)) :
    (emuSgInit sk msg).getMem a = (bootGuestInit sk msg).getMem a := by
  unfold emuSgInit bootGuestInit
  rw [MachineState.getMem_setReg, MachineState.getMem_setReg]
  apply writeBytesAsWords_congr_mem
  apply writeBytesAsWords_congr_mem
  rw [emuSign_dataBase]
  change (initialMachine.writeBytesAsWords (BitVec.ofNat 64 SG_VM_DATA_BASE) vmSgData).getMem a =
         (initialMachine.writeBytesAsWords SG_DB sgData656).getMem a
  have hsplit : vmSgData = vmSgData.take SG_BLOB_PAD ++ vmSgData.drop SG_BLOB_PAD :=
    (List.take_append_drop SG_BLOB_PAD vmSgData).symm
  rw [hsplit, writeBytesAsWords_append_mul8 SG_BLOB_DWORDS initialMachine (BitVec.ofNat 64 SG_VM_DATA_BASE)
      (vmSgData.take SG_BLOB_PAD) (vmSgData.drop SG_BLOB_PAD) (by simp [vmSgData_len, SG_BLOB_PAD, SG_BLOB_DWORDS])]
  have hbase_eq : BitVec.ofNat 64 SG_VM_DATA_BASE + BitVec.ofNat 64 (8 * SG_BLOB_DWORDS) = SG_DB := by decide
  rw [hbase_eq, show SG_BLOB_PAD = SG_BLOB_PAD_LEN from rfl, vmSgData_tail]
  apply writeBytesAsWords_congr_mem
  apply writeBytesAsWords_mem_only SG_BLOB_ZERO_DWORDS initialMachine (BitVec.ofNat 64 SG_VM_DATA_BASE)
    (vmSgData.take SG_BLOB_PAD_LEN) a (by simp [vmSgData_len, SG_BLOB_PAD_LEN, SG_BLOB_ZERO_DWORDS])
  intro j hj
  have heq : BitVec.ofNat 64 SG_VM_DATA_BASE + BitVec.ofNat 64 (8 * j) = BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * j) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE, SG_BLOB_ZERO_DWORDS] at hj ⊢; omega
  rw [heq]; exact hnotblob j hj

private theorem getMem_bootGuestInit_blob_zero (sk : SecretKey) (msg : Message) (j : Nat) (hj : j < SG_BLOB_DWORDS) :
    (bootGuestInit sk msg).getMem (BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * j)) = 0#64 := by
  unfold bootGuestInit
  change (((initialMachine.writeBytesAsWords SG_DB sgData656).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).getMem
    (BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * j)) = 0#64
  rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 48) (bytes msg) _ (by simp [bytes]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE, SG_BLOB_DWORDS] at hj hto; omega)]
  rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 0) (bytes sk) _ (by simp [bytes]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE, SG_BLOB_DWORDS] at hj hto; omega)]
  rw [writeBytesAsWords_mem_only 82 initialMachine SG_DB sgData656 _ (by simp [sgData656_len]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_DB, SG_VM_DATA_BASE, SG_BLOB_DWORDS] at hj hto; omega)]
  rfl

private theorem getMem_emuSgInit_vm_zero (sk : SecretKey) (msg : Message) (a : Word)
    (ha : VM_LO ≤ a.toNat ∧ a.toNat < VM_HI) :
    (emuSgInit sk msg).getMem a = 0#64 := by
  unfold emuSgInit
  change (((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase emuSignImage)) emuSignImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).getMem a = 0#64
  rw [emuSign_dataBase]
  rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 48) (bytes msg) _ (by simp [bytes]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_LO, VM_HI] at ha hto; omega)]
  rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 0) (bytes sk) _ (by simp [bytes]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_LO, VM_HI] at ha hto; omega)]
  change (initialMachine.writeBytesAsWords (BitVec.ofNat 64 SG_VM_DATA_BASE) vmSgData).getMem a = 0#64
  rw [writeBytesAsWords_mem_only 876 initialMachine (BitVec.ofNat 64 SG_VM_DATA_BASE)
      vmSgData a (by simp [vmSgData_len]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE, VM_LO, VM_HI] at hi ha hto; omega)]
  rfl

private theorem getMem_emuSgInit_pre0 (sk : SecretKey) (msg : Message) :
    (emuSgInit sk msg).getMem 0xfcfff8#64 = 0#64 := by
  unfold emuSgInit
  change (((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase emuSignImage)) emuSignImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).getMem 0xfcfff8#64 = 0#64
  rw [emuSign_dataBase]
  rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 48) (bytes msg) _ (by simp [bytes]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega)]
  rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 0) (bytes sk) _ (by simp [bytes]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega)]
  change (initialMachine.writeBytesAsWords (BitVec.ofNat 64 SG_VM_DATA_BASE) vmSgData).getMem 0xfcfff8#64 = 0#64
  rw [writeBytesAsWords_mem_only 876 initialMachine (BitVec.ofNat 64 SG_VM_DATA_BASE)
      vmSgData 0xfcfff8#64 (by simp [vmSgData_len]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE] at hi hto; omega)]
  rfl

private theorem sg_blobAt_emuSgInit (sk : SecretKey) (msg : Message) : SgBlobAt (emuSgInit sk msg) := by
  intro k hk
  unfold emuSgInit
  change (((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase emuSignImage)) emuSignImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).getByte
    (BitVec.ofNat 64 (SG_VM_DATA_BASE + k)) = vmSgData[k]'hk
  rw [emuSign_dataBase]
  unfold MachineState.getByte
  rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 48) (bytes msg) _ (by simp [bytes]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    rw [alignToDword_toNat] at hto
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE] at hto
    rw [vmSgData_len] at hk; omega)]
  rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 0) (bytes sk) _ (by simp [bytes]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    rw [alignToDword_toNat] at hto
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE] at hto
    rw [vmSgData_len] at hk; omega)]
  have hb := getByte_writeBytesAsWords_eq initialMachine (BitVec.ofNat 64 SG_VM_DATA_BASE) vmSgData
    (by decide) (by rw [vmSgData_len]; decide) k hk
  have heq : BitVec.ofNat 64 SG_VM_DATA_BASE + BitVec.ofNat 64 k = BitVec.ofNat 64 (SG_VM_DATA_BASE + k) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE]
    rw [vmSgData_len] at hk; omega
  rw [heq] at hb
  exact hb

/-- Full boot unpack theorem: `emuSignImage` starting from `emuSgInit sk msg` reaches
`SG_PC_VM_FETCH` in at most `6,700,000` steps (with `cycles = steps`) satisfying
`SgHostMatches h' (bootGuestInit sk msg)`. -/
theorem sg_boot_unpack (sk : SecretKey) (msg : Message) :
    ∃ h k, k ≤ 6_700_000 ∧ Steps emuSignImage (emuSgInit sk msg) k k h ∧
      SgHostMatches h (bootGuestInit sk msg) := by
  set h0 := emuSgInit sk msg
  have h0_pc : h0.pc = SG_PV 0 := by
    simp only [h0, emuSgInit, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl
  have h0_sp : h0.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE := by
    simp only [h0, emuSgInit, emuSign_dataBase]; exact MachineState.getReg_setReg_eq (by decide)
  have h0_reg_ne2 : ∀ r : Reg, r ≠ .x2 → h0.getReg r = 0#64 := by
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
    simp only [h0, emuSgInit, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr), hwb]
    cases r <;> rfl
  have hblob0 : SgBlobAt h0 := sg_blobAt_emuSgInit sk msg
  have h0_lwu : (extractWord32 (h0.getMem (BitVec.ofNat 64 SG_VM_DATA_BASE)) 0).zeroExtend 64 = 0xfd87a8#64 := by
    have hgetb : ∀ j (hj : j < 4), h0.getByte (BitVec.ofNat 64 (SG_VM_DATA_BASE + j)) = vmSgData[j]'(by rw [vmSgData_len]; omega) :=
      fun j hj => hblob0 j (by rw [vmSgData_len]; omega)
    have hb0 := hgetb 0 (by decide)
    have hb1 := hgetb 1 (by decide)
    have hb2 := hgetb 2 (by decide)
    have hb3 := hgetb 3 (by decide)
    have hal : ∀ j < 4, alignToDword (BitVec.ofNat 64 (SG_VM_DATA_BASE + j)) = BitVec.ofNat 64 SG_VM_DATA_BASE ∧
        byteOffset (BitVec.ofNat 64 (SG_VM_DATA_BASE + j)) = j := by
      intro j hj; interval_cases j <;> decide
    simp only [MachineState.getByte] at hb0 hb1 hb2 hb3
    rw [(hal 0 (by decide)).1, (hal 0 (by decide)).2] at hb0
    rw [(hal 1 (by decide)).1, (hal 1 (by decide)).2] at hb1
    rw [(hal 2 (by decide)).1, (hal 2 (by decide)).2] at hb2
    rw [(hal 3 (by decide)).1, (hal 3 (by decide)).2] at hb3
    have hv0 : vmSgData[0]'(by rw [vmSgData_len]; decide) = 0xa8#8 := rfl
    have hv1 : vmSgData[1]'(by rw [vmSgData_len]; decide) = 0x87#8 := rfl
    have hv2 : vmSgData[2]'(by rw [vmSgData_len]; decide) = 0xfd#8 := rfl
    have hv3 : vmSgData[3]'(by rw [vmSgData_len]; decide) = 0x00#8 := rfl
    rw [hv0] at hb0; rw [hv1] at hb1; rw [hv2] at hb2; rw [hv3] at hb3
    set w := h0.getMem (BitVec.ofNat 64 SG_VM_DATA_BASE)
    have hbit : ∀ k < 8, ∀ bo < 4, ∀ v : BitVec 8, extractByte w bo = v → w.getLsbD (bo * 8 + k) = v.getLsbD k := by
      intro k hk bo _ v hbo
      have := congrArg (fun x : BitVec 8 => x.getLsbD k) hbo
      simpa [extractByte, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hk, show bo * 8 + k < 64 by omega] using this
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [extractWord32, BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, Nat.zero_mul, Nat.zero_add, hi, decide_true, Bool.true_and]
    by_cases h32 : i < 32
    · simp only [h32, decide_true, Bool.true_and]
      have h0' : ∀ k < 8, w.getLsbD k = (0xa8#8).getLsbD k := fun k hk => by simpa using hbit k hk 0 (by decide) _ hb0
      have h1' : ∀ k < 8, w.getLsbD (8 + k) = (0x87#8).getLsbD k := fun k hk => by simpa using hbit k hk 1 (by decide) _ hb1
      have h2' : ∀ k < 8, w.getLsbD (16 + k) = (0xfd#8).getLsbD k := fun k hk => by simpa using hbit k hk 2 (by decide) _ hb2
      have h3' : ∀ k < 8, w.getLsbD (24 + k) = (0x00#8).getLsbD k := fun k hk => by simpa using hbit k hk 3 (by decide) _ hb3
      interval_cases i
      all_goals first
        | (rw [h0' _ (by decide)]; decide)
        | (first | (rw [h1' 0 (by decide)]; decide) | (rw [h1' 1 (by decide)]; decide) | (rw [h1' 2 (by decide)]; decide) | (rw [h1' 3 (by decide)]; decide) | (rw [h1' 4 (by decide)]; decide) | (rw [h1' 5 (by decide)]; decide) | (rw [h1' 6 (by decide)]; decide) | (rw [h1' 7 (by decide)]; decide)
                 | (rw [h2' 0 (by decide)]; decide) | (rw [h2' 1 (by decide)]; decide) | (rw [h2' 2 (by decide)]; decide) | (rw [h2' 3 (by decide)]; decide) | (rw [h2' 4 (by decide)]; decide) | (rw [h2' 5 (by decide)]; decide) | (rw [h2' 6 (by decide)]; decide) | (rw [h2' 7 (by decide)]; decide)
                 | (rw [h3' 0 (by decide)]; decide) | (rw [h3' 1 (by decide)]; decide) | (rw [h3' 2 (by decide)]; decide) | (rw [h3' 3 (by decide)]; decide) | (rw [h3' 4 (by decide)]; decide) | (rw [h3' 5 (by decide)]; decide) | (rw [h3' 6 (by decide)]; decide) | (rw [h3' 7 (by decide)]; decide))
    · simp only [h32, decide_false, Bool.false_and]
      symm; simp only [BitVec.getLsbD, BitVec.toNat_ofNat]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 0xfd87a8 < 2 ^ 32) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
  have hobl_init : b_sg_boot_init.res.obligs h0 := by
    simp only [Result.obligs, b_sg_boot_init.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h0_sp, BitVec.add_zero]
    decide
  have st_init := sgVmBlk b_sg_boot_init (by decide) h0 h0_pc hobl_init
  set h1 := b_sg_boot_init.res.toState h0
  have h1_inv : SgBootInv h1 h0 [] ⟨SG_OFF_BS, vmSgData.drop SG_OFF_BS, 0, 0⟩ 0 :=
    { lenLe := by decide
      sp := h0_sp
      s0 := rfl
      s1 := by
        simp only [h1, Result.toState_getReg, b_sg_boot_init.res, RegFile.get, E.eval, Addr.eval,
          UnOp.eval, LoadKind.fromWord, h0_sp, BitVec.add_zero]
        exact h0_lwu
      s6 := h0_reg_ne2 .x22 (by decide)
      lastDLt := by decide
      bs := { posLe := by rw [vmSgData_len]; decide
              bsEq := rfl
              bufLt := by decide
              remLe := by decide
              s2 := by change h0.getReg .x2 + BitVec.ofNat 64 SG_OFF_BS = _; rw [h0_sp]; decide
              s3 := h0_reg_ne2 .x19 (by decide)
              a2 := h0_reg_ne2 .x12 (by decide), s4 := h0_reg_ne2 .x20 (by decide) }
      blob := sg_blobAt_emuSgInit sk msg
      uops := fun _ hi => absurd hi (Nat.not_lt_zero _)
      zeroTail := fun i _ hilt =>
        getMem_emuSgInit_vm_zero sk msg _ (by
          simp only [SG_VM_UOPS, VM_LO, VM_HI, SG_N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hilt ⊢; omega)
      pre0 := getMem_emuSgInit_pre0 sk msg
      outM := fun _ _ => rfl }
  obtain ⟨⟨out', stf⟩, hdec_eq, hp_eq⟩ := Option.map_eq_some_iff.mp vmDecodeSg_eq
  have hout' : out' = sgUopsOpt := congrArg Prod.fst hp_eq
  have hend : stf.pos = SG_BLOB_RAW_LEN := congrArg Prod.snd hp_eq
  subst hout'
  obtain ⟨h2, klp, hklp, st_lp, h2_pc, ⟨_, h2_inv⟩, _⟩ :=
    sg_step_boot_loop SG_N_UOPS SG_N_UOPS h1 [] ⟨SG_OFF_BS, vmSgData.drop SG_OFF_BS, 0, 0⟩ 0 sgUopsOpt stf (by simp) hdec_eq h1_inv (.inr ⟨rfl, by decide⟩)
  have h2_end : h2.getReg .x18 = SG_BLOB_RAW_END := by
    rw [h2_inv.bs.s2, hend]; decide
  have hobl_done : b_sg_boot_done.res.obligs h2 := by
    simp only [Result.obligs, b_sg_boot_done.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      BinOp.eval, h2_inv.s1, BitVec.add_zero]; decide
  have st_done := sgVmBlk b_sg_boot_done (by decide) h2 h2_pc hobl_done
  set h3 := b_sg_boot_done.res.toState h2
  have h3_mem : ∀ a, h3.getMem a = if a = 0xfd8808#64 then SG_BLOB_RAW_END else h2.getMem a := by
    intro a
    simp only [h3, Result.toState_getMem, b_sg_boot_done.res, memEval, Addr.eval, E.eval, BinOp.eval, h2_inv.s1, h2_end]
    rfl
  have h3_sp : h3.getReg .x2 = BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * 0) := by
    change h2.getReg .x2 = _; simpa using h2_inv.sp
  obtain ⟨h4, st_zb, h4_pc, h4_reg, h4_mem⟩ :=
    sg_step_zero_blob SG_BLOB_ZERO_DWORDS 0 (by decide) rfl rfl h3_sp h2_end
  have st_fin := sgVmBlk b_sg_boot_fin (by decide) h4 h4_pc trivial
  set h5 := b_sg_boot_fin.res.toState h4
  have h5_mem : ∀ a, h5.getMem a = h4.getMem a := fun _ => rfl
  have hnat_pc : (bootGuestInit sk msg).pc = 0x1000#64 := by
    simp only [bootGuestInit, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl
  have hnat_reg : ∀ r : Reg, (bootGuestInit sk msg).getReg r = if r = .x2 then SG_BLOB_RAW_END else 0#64 := by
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
    unfold bootGuestInit
    by_cases hr2 : r = .x2
    · subst hr2; rw [if_pos rfl]; exact MachineState.getReg_setReg_eq (by decide)
    · rw [if_neg hr2, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr2), hwb, hwb, hwb]; cases r <;> rfl
  refine ⟨h5, 3 + klp + 2 + 3 * SG_BLOB_ZERO_DWORDS + 2, by simp only [SG_N_UOPS, SG_BLOB_ZERO_DWORDS] at hklp ⊢; omega,
    Steps.of_eq ((((st_init.trans st_lp).trans st_done).trans st_zb).trans st_fin)
      (by dsimp only [b_sg_boot_init.res, b_sg_boot_done.res, b_sg_boot_fin.res])
      (by dsimp only [b_sg_boot_init.res, b_sg_boot_done.res, b_sg_boot_fin.res]),
    { pcH := rfl
      s0H := (h4_reg .x8 (by decide)).trans rfl
      s1H := (h4_reg .x9 (by decide)).trans h2_inv.s1
      s2H := by change (0xfce000#64 + (0x1000#64 <<< 1)) = _; rw [hnat_pc]
      s4H := rfl
      uopsH := fun idx u hi hu => by
        rw [h5_mem, h4_mem]
        have hnotz : ¬ ∃ j < SG_BLOB_ZERO_DWORDS, SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) = BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * (0 + j)) := by
          rintro ⟨j, hj, heq⟩; have hto := congrArg BitVec.toNat heq
          simp only [SG_VM_UOPS, SG_VM_DATA_BASE, SG_BLOB_ZERO_DWORDS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto hj ⊢; omega
        rw [if_neg hnotz, h3_mem]
        have hne_sp : SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) ≠ 0xfd8808#64 := by
          intro heq; have hto := congrArg BitVec.toNat heq
          simp only [SG_VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega
        rw [if_neg hne_sp]
        have hu' := h2_inv.uops idx (by simp [sgUopsOpt_len, hi])
        rw [List.reverse_reverse, List.getD_eq_getElem?_getD, hu] at hu'
        exact hu'
      regsH := fun r => by
        rw [h5_mem, h4_mem, hnat_reg r]
        have hr : sgSlot r < 32 := sgSlot_lt r
        have hnotz : ¬ ∃ j < SG_BLOB_ZERO_DWORDS, SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot r) = BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * (0 + j)) := by
          rintro ⟨j, hj, heq⟩; have hto := congrArg BitVec.toNat heq
          simp only [SG_VM_REGS, SG_VM_DATA_BASE, SG_BLOB_ZERO_DWORDS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto hj; omega
        rw [if_neg hnotz, h3_mem]
        by_cases hr2 : r = .x2
        · subst hr2
          rw [if_pos (by decide : SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot .x2) = 0xfd8808#64), if_pos rfl]
        · have hne2 : SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot r) ≠ 0xfd8808#64 := by
            intro heq; have hto := congrArg BitVec.toNat heq
            simp only [SG_VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto
            have h12 : sgSlot .x2 = 12 := rfl
            exact hr2 (sgSlot_inj (by omega : sgSlot r = sgSlot .x2))
          rw [if_neg hne2, if_neg hr2]
          rw [h2_inv.outM _ (Or.inr (by simp only [SG_VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
          exact getMem_emuSgInit_vm_zero sk msg _ (by simp only [SG_VM_REGS, VM_LO, VM_HI, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      memH := fun a ha => by
        rw [h5_mem, h4_mem]
        by_cases hz : ∃ j < SG_BLOB_ZERO_DWORDS, a = BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * (0 + j))
        · rw [if_pos hz]
          obtain ⟨j, hj, rfl⟩ := hz
          simpa [Nat.zero_add] using (getMem_bootGuestInit_blob_zero sk msg j (by unfold SG_BLOB_ZERO_DWORDS at hj; unfold SG_BLOB_DWORDS; omega)).symm
        · rw [if_neg hz, h3_mem]
          have hne_sp : a ≠ 0xfd8808#64 := by
            unfold SafeWord VM_LO VM_HI at ha; rintro rfl; simp at ha
          rw [if_neg hne_sp]
          have hout : a.toNat < VM_LO ∨ 0xfd87a8 ≤ a.toNat := by
            unfold SafeWord VM_LO VM_HI at ha; unfold VM_LO; omega
          rw [h2_inv.outM a hout]
          exact getMem_emuSgInit_vs_bootGuestInit sk msg a (fun j hj heq => hz ⟨j, hj, by simpa using heq⟩)
      cbZeroH := by
        rw [h5_mem, h4_mem]
        have hnotz : ¬ ∃ j < SG_BLOB_ZERO_DWORDS, SG_CB_REGS = BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * (0 + j)) := by
          rintro ⟨j, hj, heq⟩; have hto := congrArg BitVec.toNat heq
          simp only [SG_CB_REGS, SG_VM_DATA_BASE, SG_BLOB_ZERO_DWORDS, BitVec.toNat_ofNat] at hto hj; omega
        rw [if_neg hnotz, h3_mem, if_neg (by decide : SG_CB_REGS ≠ 0xfd8808#64)]
        rw [h2_inv.outM _ (Or.inr (by simp only [SG_CB_REGS, BitVec.toNat_ofNat]; omega))]
        exact getMem_emuSgInit_vm_zero sk msg _ (by simp only [SG_CB_REGS, VM_LO, VM_HI, BitVec.toNat_ofNat]; omega) }⟩

end ShrincsGolfCandidate.S2769.Machine.SgVm
