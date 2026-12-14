import ShrincsGolfCandidate.Match.Machine.Predict
import ShrincsGolfCandidate.Match.Machine.SgVmExec

/-!
# Hybrid Bytecode VM v2.4 Boot Unpacker Proof (`SgVmBoot.lean`)

Proves `sg_boot_unpack`: executing `emuSignImage` from `emuSgInit sk msg` unpacks all `3,567`
entries of `sgUopsOpt` (`LZ77` + `SKIP` + `m67 prev_rs1` + canonical Huffman), zeroes
`[SG_VM_DATA_BASE, 0xfffd60)`, initializes `x8/x9/x18/x20` and guest `x2 = 0xfffd60`, and enters
`SG_PC_VM_FETCH` satisfying `SgHostMatches h (natSgInit sk msg)`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.SgVm

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### Initial states -/

def emuSgInit (sk : SecretKey) (msg : Message) : MachineState :=
  let s0 := initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase emuSignImage)) emuSignImage.data
  let s1 := s0.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)
  let s2 := s1.writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)
  s2.setReg .x2 (BitVec.ofNat 64 (dataBase emuSignImage))

def natSgInit (sk : SecretKey) (msg : Message) : MachineState :=
  let s0 := initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase signImage)) signImage.data
  let s1 := s0.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)
  let s2 := s1.writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)
  s2.setReg .x2 (BitVec.ofNat 64 (dataBase signImage))

/-! ### Symbolic block witnesses for `vmSgCode` boot unpacker (`SG_PV 0 .. SG_PV 106`) -/

shrincs_block b_sg_boot_init      := symRun {} ((vmSgCode.drop 0).take 3)    (SG_PV 0)   15
shrincs_block b_sg_bl_chk         := symRun {} ((vmSgCode.drop 92).take 1)    (SG_PV 92)   10
shrincs_block b_sg_bl_tag         := symRun {} ((vmSgCode.drop 3).take 2)    (SG_PV 3)   10
shrincs_block b_sg_bl_lz_chk      := symRun {} ((vmSgCode.drop 7).take 1)   (SG_PV 7)  10
shrincs_block b_sg_lz_dist_call   := symRun {} ((vmSgCode.drop 8).take 2)   (SG_PV 8)  10
shrincs_block b_sg_lz_sh          := symRun {} ((vmSgCode.drop 10).take 3)   (SG_PV 10)  10
shrincs_block b_sg_skip           := symRun {} sgSkipCode NAT_PC_skip 10
shrincs_block b_sg_lz_bias        := symRun {} ((vmSgCode.drop 13).take 7)   (SG_PV 13)  20
shrincs_block b_sg_lz_cp          := symRun {} ((vmSgCode.drop 20).take 6)   (SG_PV 20)  15
shrincs_block b_sg_lit_op         := symRun {} ((vmSgCode.drop 55).take 3)   (SG_PV 55)  10
shrincs_block b_sg_lit_rd_call    := symRun {} ((vmSgCode.drop 58).take 1)   (SG_PV 58)  10
shrincs_block b_sg_lit_rd_st      := symRun {} ((vmSgCode.drop 59).take 1)   (SG_PV 59)  10
shrincs_block b_sg_lit_m4_a       := symRun {} ((vmSgCode.drop 60).take 3)   (SG_PV 60)  10
shrincs_block b_sg_lit_m4_b       := symRun {} ((vmSgCode.drop 63).take 1)   (SG_PV 63)  10
shrincs_block b_sg_lit_m4_c       := symRun {} ((vmSgCode.drop 64).take 2)   (SG_PV 64)  10
shrincs_block b_sg_lit_rs1_chk    := symRun {} ((vmSgCode.drop 66).take 1)   (SG_PV 66)  10
shrincs_block b_sg_lit_rs1_pchk   := symRun {} ((vmSgCode.drop 67).take 2)   (SG_PV 67)  10
shrincs_block b_sg_lit_rs1_prev   := symRun {} ((vmSgCode.drop 67).take 2)   (SG_PV 67)  10
shrincs_block b_sg_lit_rs1_call   := symRun {} ((vmSgCode.drop 69).take 1)   (SG_PV 69)  10
shrincs_block b_sg_lit_rs1_st     := symRun {} ((vmSgCode.drop 70).take 1)   (SG_PV 70)  10
shrincs_block b_sg_lit_rs2_chk    := symRun {} ((vmSgCode.drop 71).take 2)   (SG_PV 71)  10
shrincs_block b_sg_lit_rs2_call   := symRun {} ((vmSgCode.drop 73).take 1)   (SG_PV 73)  10
shrincs_block b_sg_lit_rs2_st     := symRun {} ((vmSgCode.drop 74).take 1)   (SG_PV 74)  10
shrincs_block b_sg_lit_imm_chk0   := symRun {} ((vmSgCode.drop 75).take 2)   (SG_PV 75)  10
shrincs_block b_sg_lit_imm_call   := symRun {} ((vmSgCode.drop 77).take 2)   (SG_PV 77)  10
shrincs_block b_sg_lit_imm_chk    := symRun {} ((vmSgCode.drop 79).take 2)   (SG_PV 79)  10
shrincs_block b_sg_lit_imm_rb     := symRun {} ((vmSgCode.drop 81).take 3)   (SG_PV 81)  10
shrincs_block b_sg_lit_imm_sext   := symRun {} ((vmSgCode.drop 84).take 2)   (SG_PV 84)  10
shrincs_block b_sg_lit_scale      := symRun {} ((vmSgCode.drop 86).take 3)   (SG_PV 86)  15
shrincs_block b_sg_lit_imm_st     := symRun {} ((vmSgCode.drop 89).take 1)   (SG_PV 89)  10
shrincs_block b_sg_lit_next       := symRun {} ((vmSgCode.drop 90).take 2)   (SG_PV 90)  10
shrincs_block b_sg_rbit_chk       := symRun {} ((vmSgCode.drop 26).take 1)   (SG_PV 26)  10
shrincs_block b_sg_rbit_refill    := symRun {} ((vmSgCode.drop 28).take 2)   (SG_PV 28)  10
shrincs_block b_sg_rbit_ok        := symRun {} ((vmSgCode.drop 30).take 6)   (SG_PV 30)  15
shrincs_block b_sg_rb_init        := symRun {} ((vmSgCode.drop 36).take 2)   (SG_PV 36)  10
shrincs_block b_sg_rb_call        := symRun {} ((vmSgCode.drop 38).take 1)   (SG_PV 38)  10
shrincs_block b_sg_rb_step        := symRun {} ((vmSgCode.drop 39).take 2)   (SG_PV 39)  10
shrincs_block b_sg_rb_ret         := symRun {} ((vmSgCode.drop 41).take 1)   (SG_PV 41)  10
shrincs_block b_sg_huff_reg       := symRun {} ((vmSgCode.drop 42).take 1)   (SG_PV 42)  10
shrincs_block b_sg_huff_init      := symRun {} ((vmSgCode.drop 43).take 2)   (SG_PV 43)  10
shrincs_block b_sg_huff_call      := symRun {} ((vmSgCode.drop 45).take 1)   (SG_PV 45)  10
shrincs_block b_sg_huff_cmp       := symRun {} ((vmSgCode.drop 47).take 4)   (SG_PV 47)  10
shrincs_block b_sg_huff_hit       := symRun {} ((vmSgCode.drop 51).take 1)  (SG_PV 51) 10
shrincs_block b_sg_boot_done      := symRun {} ((vmSgCode.drop 93).take 3)  (SG_PV 93) 15
shrincs_block b_sg_zero_blob      := symRun {} ((vmSgCode.drop 96).take 3)  (SG_PV 96) 10
shrincs_block b_sg_boot_fin       := symRun {} ((vmSgCode.drop 99).take 2)  (SG_PV 99) 10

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

theorem setMem_getMem_ne (s : MachineState) {a b : Word} (v : Word) (hne : b ≠ a) :
    (s.setMem a v).getMem b = s.getMem b := by
  simp [MachineState.setMem, MachineState.getMem, hne]

theorem imm_wide_branch_all (sym : Nat) (hsym : sym < 256) :
    (!BitVec.slt ((BitVec.ofNat 8 sym).signExtend 64) 0xffffffffffffffa1#64) =
      decide (¬(128 ≤ sym ∧ sym ≤ 160)) := by
  have : sym < 256 := hsym
  interval_cases sym <;> decide

theorem imm_add128_eq (sym : Nat) (h1 : 128 ≤ sym) (h2 : sym ≤ 160) :
    (BitVec.ofNat 8 sym).signExtend 64 + 128#64 = BitVec.ofNat 64 (sym - 128) := by
  interval_cases sym <;> decide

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

theorem op_and_15 (b : Byte) :
    BitVec.ofNat 64 b.toNat &&& 15#64 = BitVec.ofNat 64 (b.toNat &&& 15) := by
  revert b; decide

theorem sg_imm_scale_shift_eq (b : Byte) :
    ((776#64 >>> ((BitVec.ofNat 64 (b.toNat &&& 14)).toNat % 64)).toNat % 64) =
      ((776 >>> (b.toNat &&& 14)) % 64) := by
  revert b; decide

theorem sg_byte_and_14 (b : Byte) :
    (BitVec.ofNat 64 b.toNat &&& 14#64) = BitVec.ofNat 64 (b.toNat &&& 14) := by
  revert b; decide

theorem sub_zero_neg_mod64 (w : Nat) (hw : 0 < w) (hw2 : w ≤ 32) :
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

theorem sg_lz_bias_eq (opB flB : Byte) :
    (((BitVec.ofNat 64 opB.toNat &&& 0xfffffffffffffff0#64) <<< ((31#64 : Word).toNat % 64)) |||
      ((flB.signExtend 64 &&& 64#64) <<< ((flB.signExtend 64 ||| 5#64).toNat % 64))) =
      ((BitVec.ofNat 64 (opB.toNat >>> 4) <<< 35) |||
       (BitVec.ofNat 64 (flB.toNat &&& 64) <<< ((flB.toNat ||| 5) % 64))) := by
  rw [op_and_neg16]
  have hop := opB.isLt
  have h1 : (BitVec.ofNat 64 ((opB.toNat >>> 4) * 16) <<< ((31#64 : Word).toNat % 64)) =
      (BitVec.ofNat 64 (opB.toNat >>> 4) <<< 35) := by
    have : opB.toNat >>> 4 < 16 := by omega
    revert this; generalize opB.toNat >>> 4 = k; intro hk; interval_cases k <;> decide
  have h2 : ((flB.signExtend 64 &&& 64#64) <<< ((flB.signExtend 64 ||| 5#64).toNat % 64)) =
      (BitVec.ofNat 64 (flB.toNat &&& 64) <<< ((flB.toNat ||| 5) % 64)) := by
    revert flB; decide
  rw [h1, h2]

theorem signExtend_byte_bge_zero (b : Byte) :
    (!BitVec.slt (b.signExtend 64) 0#64) = decide ((b.toNat &&& 128) = 0) := by
  have hb : b.toNat < 256 := b.isLt
  have hbeq : b = BitVec.ofNat 8 b.toNat := by apply BitVec.eq_of_toNat_eq; simp
  rw [hbeq]
  generalize b.toNat = n at hb
  interval_cases n <;> decide

theorem signExtend_byte_and_15 (b : Byte) :
    (b.signExtend 64 &&& 15#64) = BitVec.ofNat 64 (b.toNat &&& 15) := by
  have hb : b.toNat < 256 := b.isLt
  have hbeq : b = BitVec.ofNat 8 b.toNat := by apply BitVec.eq_of_toNat_eq; simp
  rw [hbeq]
  generalize b.toNat = n at hb
  interval_cases n <;> decide

theorem signExtend_byte_eq_ofNat (b : Byte) (h : (b.toNat &&& 128) = 0) :
    b.signExtend 64 = BitVec.ofNat 64 b.toNat := by
  have hb : b.toNat < 256 := b.isLt
  have hbeq : b = BitVec.ofNat 8 b.toNat := by apply BitVec.eq_of_toNat_eq; simp
  rw [hbeq]
  generalize b.toNat = n at hb h
  interval_cases n <;> first | decide | (simp at h)

theorem blob_addr_valid (k : Nat) (hk : k < vmSgData.length) :
    accessValid (BitVec.ofNat 64 (SG_VM_DATA_BASE + k)) 1 = true := by
  have hlen : vmSgData.length = 3697 := vmSgData_len
  apply accessValid_of_nat _ 1 _ (by omega)
  simp only [SG_VM_DATA_BASE, MEMORY_BYTES, BitVec.toNat_ofNat]; omega

theorem replaceByte_zero_noop (w : Word) (bo : Nat) (hbo : bo < 8)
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

theorem replaceWord32_1_zero_noop (w : Word) (hz : extractWord32 w 1 = 0#32) :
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

theorem extractByte_replaceByte_ne (w : Word) (bo1 bo2 : Nat) (b : BitVec 8)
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

theorem extractWord32_1_replaceByte_lo (w : Word) (bo : Nat) (b : BitVec 8) (hbo : bo < 4) :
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

theorem bv_succ_add_neg1 (k : Nat) :
    BitVec.ofNat 64 (k + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 k := by
  rw [show (0xffffffffffffffff#64 : Word) = -1#64 from by decide,
      BitVec.ofNat_add, BitVec.add_assoc,
      show BitVec.ofNat 64 1 + (-1#64) = 0#64 from by decide, BitVec.add_zero]

theorem bv_ofNat_bne_zero {k : Nat} (hk0 : k ≠ 0) (hklt : k < 2 ^ 64) :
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

theorem byte_flag_eq0 :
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

theorem byte_flag_ne0 :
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
    (ha : a.toNat < VM_LO ∨ 0xfd6f78 ≤ a.toNat) :
    a ≠ SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
  intro h; subst h
  simp only [SG_VM_UOPS, VM_LO, SG_N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at ha hi; omega

theorem uops_slot_ne_blob (idx : Nat) (hi : idx < SG_N_UOPS) (k : Nat) (hk : k < vmSgData.length) :
    alignToDword (BitVec.ofNat 64 (SG_VM_DATA_BASE + k)) ≠ SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
  intro h
  have hlen : vmSgData.length = 3697 := vmSgData_len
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
  h'.getReg .x16 = h.getReg .x16 ∧
  h'.getReg .x24 = h.getReg .x24 ∧
  h'.getReg .x25 = h.getReg .x25

theorem SgBootRegsPreserved.trans {a b c : MachineState}
    (h1 : SgBootRegsPreserved a b) (h2 : SgBootRegsPreserved b c) : SgBootRegsPreserved a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
   h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
   h2.2.2.2.2.2.trans h1.2.2.2.2.2⟩

def optWordVal : Option Word → Word
  | some w => w
  | none => 0#64

structure SgBootInv (h h0 : MachineState) (acc : List (Option Word)) (st : SgBitSt) (lz : Nat := 0) : Prop where
  lenLe : acc.length ≤ SG_N_UOPS
  sp    : h.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE
  s0    : h.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length)
  s1    : h.getReg .x9 = 0xfd6f78#64
  bs    : SgBitStAt h st lz
  blob  : SgBlobAt h
  uops  : ∀ i < acc.length, h.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * i)) = optWordVal (acc.reverse.getD i none)
  zeroTail : ∀ i, acc.length ≤ i → i < SG_N_UOPS → h.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * i)) = 0#64
  pre0  : h.getMem 0xfcfff8#64 = 0#64
  outM  : ∀ a : Word, (a.toNat < VM_LO ∨ 0xfd6f78 ≤ a.toNat) → h.getMem a = h0.getMem a

/-! ### 1. `read_bit` (`SG_PV 30 .. SG_PV 40`): shifts next bit into `x11`, returns via `x28` -/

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
      have h1_pc : h1.pc = SG_PV 27 := by
        simp only [h1, Result.toState_pc, b_sg_rbit_chk.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [hbs.s4, hrem0]; decide
      have hf_lbu : fetch emuSignImage h1 = some (.base (.LBU .x19 .x18 0#12)) := by
        rw [sgVm_fetch_word 27 0x00094983#32 (by decide) h1 h1_pc]; rfl
      have h1_s2 : h1.getReg .x18 = BitVec.ofNat 64 (SG_VM_DATA_BASE + st.pos) := hbs.s2
      have hv_lbu : accessValid (h1.getReg .x18 + signExtend12 0#12) 1 = true := by
        rw [h1_s2, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
        exact blob_addr_valid st.pos hpos_lt
      have st_lbu := sg_Steps_of_lbu hf_lbu hv_lbu
      set h2 := (h1.setReg .x19 ((h1.getByte (h1.getReg .x18 + signExtend12 0#12)).zeroExtend 64)).setPC (h1.pc + 4#64)
      have h2_pc : h2.pc = SG_PV 28 := by
        change h1.pc + 4#64 = SG_PV 28; rw [h1_pc]; decide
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
      have h3_pc : h3.pc = SG_PV 30 := rfl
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
    have h1_pc : h1.pc = SG_PV 30 := by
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

/-! ### 2. `read_bits` (`SG_PV 41 .. SG_PV 45`): count in `x10` (`k ≥ 1`), result in `x10` -/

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
      h.pc = SG_PV 38 →
      h.getReg .x10 = BitVec.ofNat 64 k →
      h.getReg .x11 = BitVec.ofNat 64 acc →
      ∃ h' steps, steps ≤ 13 * k ∧ Steps emuSignImage h steps steps h' ∧
        h'.pc = SG_PV 41 ∧
        h'.getReg .x11 = BitVec.ofNat 64 val ∧
        h'.getReg .x1 = h.getReg .x1 ∧
        val < (acc + 1) * 2 ^ k ∧
        SgBitStAt h' st' ∧ SgBootRegsPreserved h h' ∧ (∀ a, h'.getMem a = h.getMem a) := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ hklt acc hacc h st st' val hblob hbs hcall hpc ha0 ha1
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
        step_read_bit (retpc := SG_PV 39) (hblob.of_mem_eq (h' := h1) (fun _ => rfl)) h1_bs hrb rfl rfl (by decide)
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
      have h2_a0 : h2.getReg .x10 = BitVec.ofNat 64 (k + 1) :=
        (h2_pres .x10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha0
      have st_step := sgVmBlk b_sg_rb_step (by decide) h2 h2_pc trivial
      set h3 := b_sg_rb_step.res.toState h2
      have h3_a0 : h3.getReg .x10 = BitVec.ofNat 64 k := by
        change h2.getReg .x10 + 0xffffffffffffffff#64 = _
        rw [h2_a0, bv_succ_add_neg1]
      have h3_a1 : h3.getReg .x11 = BitVec.ofNat 64 (acc * 2 + bit) := h2_a1
      have h3_ra : h3.getReg .x1 = h.getReg .x1 :=
        h2_pres .x1 (by decide) (by decide) (by decide) (by decide) (by decide)
      have h3_boot : SgBootRegsPreserved h h3 :=
        ⟨h2_pres .x2 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x8 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x9 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x16 (by decide) (by decide) (by decide) (by decide) (by decide),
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
        have h3_pc : h3.pc = SG_PV 41 := by
          simp only [h3, Result.toState_pc, b_sg_rb_step.res, E.eval, BinOp.eval, CmpOp.eval]
          simp only [show h2.getReg .x10 + 0xffffffffffffffff#64 = 0#64 from h3_a0]; decide
        exact ⟨h3, 1 + krb + 2, by omega,
          Steps.of_eq ((st_call.trans st_rb).trans st_step)
            (by dsimp only [b_sg_rb_call.res, b_sg_rb_step.res])
            (by dsimp only [b_sg_rb_call.res, b_sg_rb_step.res]),
          h3_pc, h3_a1, h3_ra, by omega, h3_bs, h3_boot, h3_mem⟩
      · have hnz : (BitVec.ofNat 64 k != 0#64) = true := bv_ofNat_bne_zero hk0 (by omega)
        have h3_pc : h3.pc = SG_PV 38 := by
          simp only [h3, Result.toState_pc, b_sg_rb_step.res, E.eval, BinOp.eval, CmpOp.eval]
          simp only [show h2.getReg .x10 + 0xffffffffffffffff#64 = BitVec.ofNat 64 k from h3_a0, hnz]; decide
        have hacc' : acc * 2 + bit < 2 ^ (64 - k) := by
          have hpow : 2 ^ (64 - k) = 2 ^ (64 - (k + 1)) * 2 := by
            rw [show 64 - k = (64 - (k + 1)) + 1 by omega, Nat.pow_succ]
          omega
        obtain ⟨h4, ktail, hktail, st_tail, h4_pc, h4_a1, h4_ra, hval_lt, h4_bs, h4_boot, h4_mem⟩ :=
          ih (by omega) (by omega) (acc * 2 + bit) hacc' h3_blob h3_bs hcall h3_pc h3_a0 h3_a1
        have hval_lt' : val < (acc + 1) * 2 ^ (k + 1) := by
          have hpow : (acc * 2 + bit + 1) * 2 ^ k ≤ (acc + 1) * 2 ^ (k + 1) := by
            rw [Nat.pow_succ]; nlinarith
          omega
        exact ⟨h4, 1 + krb + 2 + ktail, by omega,
          Steps.of_eq (((st_call.trans st_rb).trans st_step).trans st_tail)
            (by dsimp only [b_sg_rb_call.res, b_sg_rb_step.res])
            (by dsimp only [b_sg_rb_call.res, b_sg_rb_step.res]),
          h4_pc, h4_a1, h4_ra.trans h3_ra, hval_lt', h4_bs,
          h3_boot.trans h4_boot, fun a => (h4_mem a).trans (h3_mem a)⟩

theorem step_read_bits {h : MachineState} {k val : Nat} {st st' : SgBitSt} {retpc : Word}
    (hklt : k < 64)
    (hblob : SgBlobAt h) (hbs : SgBitStAt h st)
    (hcall : sgReadBits k st = some (val, st'))
    (hpc : h.pc = SG_PC_READ_BITS)
    (ha0 : h.getReg .x10 = BitVec.ofNat 64 k)
    (hra : h.getReg .x1 = retpc)
    (hret : (retpc &&& 0xfffffffffffffffe#64) = retpc) :
    ∃ h' steps, steps ≤ 13 * k + 3 ∧ Steps emuSignImage h steps steps h' ∧
      h'.pc = retpc ∧
      h'.getReg .x11 = BitVec.ofNat 64 val ∧
      val < 2 ^ k ∧
      SgBitStAt h' st' ∧ SgBootRegsPreserved h h' ∧ (∀ a, h'.getMem a = h.getMem a) := by
  have st_init := sgVmBlk b_sg_rb_init (by decide) h hpc trivial
  set h1 := b_sg_rb_init.res.toState h
  have h1_bs : SgBitStAt h1 st :=
    { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := hbs.bufLt, remLe := hbs.remLe,
      s2 := hbs.s2, s3 := hbs.s3, s4 := hbs.s4, a2 := hbs.a2 }
  by_cases hk0 : 0 < k
  · have h1_pc : h1.pc = SG_PV 38 := by
      have hn : (BitVec.ofNat 64 k == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro heq
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at this; omega
      simp only [h1, Result.toState_pc, b_sg_rb_init.res, E.eval, CmpOp.eval, ha0, hn]
      decide
    have h0_lt : 0 < 2 ^ (64 - k) := Nat.two_pow_pos _
    obtain ⟨h2, kloop, hkloop, st_lp, h2_pc, h2_a1, h2_ra, hval_lt, h2_bs, h2_boot, h2_mem⟩ :=
      step_read_bits_aux k hk0 hklt 0 h0_lt (hblob.of_mem_eq (h' := h1) (fun _ => rfl)) h1_bs hcall h1_pc ha0 rfl
    have st_ret := sgVmBlk b_sg_rb_ret (by decide) h2 h2_pc trivial
    set h3 := b_sg_rb_ret.res.toState h2
    refine ⟨h3, 2 + kloop + 1, by omega,
      Steps.of_eq ((st_init.trans st_lp).trans st_ret)
        (by dsimp only [b_sg_rb_init.res, b_sg_rb_ret.res])
        (by dsimp only [b_sg_rb_init.res, b_sg_rb_ret.res]),
      ?_, ?_, by simpa using hval_lt,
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
    have h1_pc : h1.pc = SG_PV 41 := by
      simp only [h1, Result.toState_pc, b_sg_rb_init.res, E.eval, CmpOp.eval, ha0]
      decide
    have st_ret := sgVmBlk b_sg_rb_ret (by decide) h1 h1_pc trivial
    set h2 := b_sg_rb_ret.res.toState h1
    refine ⟨h2, 3, by decide, st_init.trans st_ret, ?_, rfl, by decide, ?_, ?_, fun _ => rfl⟩
    · change (h.getReg .x1 &&& 0xfffffffffffffffe#64) = retpc
      rw [hra]; exact hret
    · exact { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := hbs.bufLt, remLe := hbs.remLe,
              s2 := hbs.s2, s3 := hbs.s3, s4 := hbs.s4, a2 := hbs.a2 }
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 3. `huff_dec` (`SG_PV 47 .. SG_PV 96`) & `huff_reg` (`SG_PV 46`) -/

def sumBytes : List Byte → Nat
  | [] => 0
  | b :: bs => b.toNat + sumBytes bs

private def sgHuffDecMode (ordOnly : Bool) (tbl : List Byte) (st : SgBitSt) : Option (Nat × SgBitSt) :=
  sgHuffDecAux ordOnly (tbl.drop SG_MAX_HLEN) (tbl.take SG_MAX_HLEN) 0 0 st


private def testMarker (_ : Byte) (i : Nat) : Bool :=
  decide (((vmSgData.getD (SG_OFF_T_REG + SG_MAX_HLEN + i) 0#8).signExtend 64) =
    0#64)

private theorem regMarkers : Predict.marks testMarker sgTReg 0 = true := by decide +kernel

private theorem predictReturn {h : MachineState} {ra : Word}
    (hp : h.pc = SG_PV 53) (hv : Predict.valid h)
    (hra : h.getReg .x1 = ra) (hal : ra &&& 0xfffffffffffffffe#64 = ra) :
    ∃ k ≤ 5, Steps emuSignImage h k k
      ((h.setReg .x14 (Predict.result h .x0)).setPC ra) := by
  have code : CodeAt emuSignImage 0x1000#64 emuSgCode :=
    ⟨by decide, by decide, by decide +kernel, List.prefix_rfl⟩
  have at53 : Predict.At emuSignImage (SG_PV 53) (.base (.SLLI .x14 .x13 3#6)) := by
    intro u hu
    rw [CodeAt.fetch_at code 53 0x00369713#32 (by decide +kernel) u hu]; rfl
  have at54 : Predict.At emuSignImage (SG_PV 54) (.base (.JAL .x0 464#21)) := by
    intro u hu
    rw [CodeAt.fetch_at code 54 0x1d00006f#32 (by decide +kernel) u hu]; rfl
  have at170 : Predict.At emuSignImage (SG_PV 170) (.base (.BNE .x10 .x0 7676#13)) := by
    intro u hu
    rw [CodeAt.fetch_at code 170 0xde051ee3#32 (by decide +kernel) u hu]; rfl
  have at171 : Predict.At emuSignImage (SG_PV 171) (.base (.LBU .x14 .x8 4089#12)) := by
    intro u hu
    rw [CodeAt.fetch_at code 171 0xff944703#32 (by decide +kernel) u hu]; rfl
  have at172 : Predict.At emuSignImage (SG_PV 172) (.base (.JALR .x0 .x1 0#12)) := by
    intro u hu
    rw [CodeAt.fetch_at code 172 0x00008067#32 (by decide +kernel) u hu]; rfl
  have at41 : Predict.At emuSignImage (SG_PV 41) (.base (.JALR .x0 .x1 0#12)) := by
    intro u hu
    rw [CodeAt.fetch_at code 41 0x00008067#32 (by decide +kernel) u hu]; rfl
  have hs : Predict.Start emuSignImage (SG_PV 53) (SG_PV 170) := Predict.skip at53 at54
  exact Predict.run hs (r := .x0) (off := 7676#13) (by decide) at170 at41 at171 at172 hp hv hra hal


theorem predValid {s : MachineState} {i : Nat} (hi : i < SG_N_UOPS)
    (hx : s.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8*i)) : Predict.valid s :=
  Predict.valid_at (i := i) (by unfold SG_N_UOPS at hi; omega) hx

theorem predSlot {h s h0 : MachineState} {acc : List (Option Word)} {st : SgBitSt}
    (hinv : SgBootInv h h0 acc st)
    (hx : s.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length))
    (hm : ∀ a, a ≠ SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) → s.getMem a = h.getMem a) :
    Predict.prior s = sgPrevRd acc := by
  have hn := hinv.lenLe
  rw [Predict.unmodified (h := h) (i := acc.length) (by unfold SG_N_UOPS at hn; omega) hx hm]
  cases acc with
  | nil =>
    change (h.getMem 0xfcfff8#64).extractLsb' 8 8 = 0#8
    rw [hinv.pre0]; rfl
  | cons ow rest =>
    rw [List.length_cons, Predict.preceding]
    have hmem := hinv.uops rest.length (by simp)
    rw [hmem, List.reverse_cons, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [List.length_reverse]), List.length_reverse, Nat.sub_self]
    cases ow <;> rfl

theorem step_huff_dec_aux (ordOnly : Bool) (tblOff tblLen : Nat)
    (htbl_end : tblOff + tblLen ≤ vmSgData.length)
    (htbl_hdr : SG_MAX_HLEN ≤ tblLen)
    (hord_valid : ordOnly = true → tblOff + SG_MAX_HLEN + 256 ≤ vmSgData.length) :
    ∀ (cnts : List Byte) (step code idx : Nat)
      {h : MachineState} {st st' : SgBitSt} {sym : Nat} {retpc : Word},
      step + cnts.length = SG_MAX_HLEN →
      cnts = ((vmSgData.drop tblOff).take SG_MAX_HLEN).drop step →
      idx + sumBytes cnts ≤ 256 →
      (ordOnly = true → tblOff = SG_OFF_T_REG → Predict.marks testMarker cnts idx = true) →
      Predict.valid h →
      code < 2 ^ step →
      SgBlobAt h → SgBitStAt h st →
      sgHuffDecAux ordOnly (((vmSgData.drop tblOff).take tblLen).drop SG_MAX_HLEN) cnts code idx st = some (sym, st') →
      h.pc = SG_PV 45 →
      h.getReg .x10 = BitVec.ofNat 64 (SG_VM_DATA_BASE + tblOff + step) →
      h.getReg .x11 = BitVec.ofNat 64 code →
      h.getReg .x13 = BitVec.ofNat 64 (SG_VM_DATA_BASE + tblOff + idx) →
      h.getReg .x1 = retpc →
      (retpc &&& 0xfffffffffffffffe#64) = retpc →
      ∃ h' steps, steps ≤ 17 * cnts.length + 6 ∧ Steps emuSignImage h steps steps h' ∧
        h'.pc = retpc ∧
        (if ordOnly then h'.getReg .x13 = BitVec.ofNat 64 (SG_VM_DATA_BASE + tblOff + sym) ∧
            (tblOff = SG_OFF_T_REG → h'.getReg .x14 =
              if sym = 0 then (Predict.prior h).zeroExtend 64
              else BitVec.ofNat 64 (SG_VM_DATA_BASE + tblOff + sym) <<< 3)
         else h'.getReg .x10 = (BitVec.ofNat 8 sym).signExtend 64) ∧
        sym < 256 ∧
        SgBitStAt h' st' ∧ SgBootRegsPreserved h h' ∧ (∀ a, h'.getMem a = h.getMem a) := by
  intro cnts
  induction cnts with
  | nil =>
    intro step code idx h st st' sym retpc _ _ _ _ _ _ _ _ hcall
    simp [sgHuffDecAux] at hcall
  | cons cb rest ih =>
    intro step code idx h st st' sym retpc hlen hcnts hsum hmark hv hcode hblob hbs hcall hpc ha0 ha1 ha3 hra hret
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
        step_read_bit (retpc := SG_PV 46) (hblob.of_mem_eq (h' := h1) (fun _ => rfl)) h1_bs hrb rfl rfl (by decide)
      have hstep_lt : step < SG_MAX_HLEN := by simp only [List.length_cons] at hlen; omega
      have hcode_lt : code * 2 + bit < 2 ^ (step + 1) := by rw [Nat.pow_succ]; omega
      have hcode_64 : code * 2 + bit < 2 ^ 64 := by
        have : 2 ^ (step + 1) ≤ 2 ^ SG_MAX_HLEN := Nat.pow_le_pow_right (by decide) (by omega)
        unfold SG_MAX_HLEN at this; omega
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
        rw [sgVm_fetch_word 46 0x00054303#32 (by decide) h2 h2_pc]; rfl
      have hv_lbu : accessValid (h2.getReg .x10 + signExtend12 0#12) 1 = true := by
        rw [h2_a0, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
        have heq : SG_VM_DATA_BASE + tblOff + step = SG_VM_DATA_BASE + (tblOff + step) := by omega
        rw [heq]; exact blob_addr_valid _ hpos_lt
      have st_lbu := sg_Steps_of_lbu hf_lbu hv_lbu
      set h3 := (h2.setReg .x6 ((h2.getByte (h2.getReg .x10 + signExtend12 0#12)).zeroExtend 64)).setPC (h2.pc + 4#64)
      have h3_pc : h3.pc = SG_PV 47 := by change h2.pc + 4#64 = SG_PV 47; rw [h2_pc]; decide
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
         h2_pres .x16 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x24 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x25 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
      have st_cmp := sgVmBlk b_sg_huff_cmp (by decide) h3 h3_pc trivial
      set h4 := b_sg_huff_cmp.res.toState h3
      have hcb_lt : cb.toNat < 256 := cb.isLt
      have hult_eq : BitVec.ult (BitVec.ofNat 64 (code * 2 + bit) - BitVec.ofNat 64 cb.toNat)
          (BitVec.ofNat 64 (SG_VM_DATA_BASE + tblOff + idx) + BitVec.ofNat 64 cb.toNat) =
          decide (¬ code * 2 + bit < cb.toNat) := by
        have hidx : idx ≤ 256 := by omega
        have hsmall : code * 2 + bit < 512 := lt_of_lt_of_le hcode_lt
          (Nat.pow_le_pow_right (by decide : 0 < 2) (show step + 1 ≤ 9 by unfold SG_MAX_HLEN at hstep_lt; omega))
        rw [vmSgData_len] at htbl_end
        simp only [BitVec.ult, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]; omega
      by_cases hhit : code * 2 + bit < cb.toNat
      · simp only [hhit, ↓reduceIte] at hcall
        have hord_lt : idx + (code * 2 + bit) < 256 := by
          simp only [sumBytes] at hsum; omega
        have h4_pc : h4.pc = SG_PV 51 := by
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
        have h5_pc : h5.pc = SG_PV 52 := rfl
        have hf_lb : fetch emuSignImage h5 = some (.base (.LB .x10 .x13 9#12)) := by
          rw [sgVm_fetch_word 52 0x00968503#32 (by decide) h5 h5_pc]; rfl
        cases ordOnly with
        | true =>
          simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hcall
          obtain ⟨rfl, rfl⟩ := hcall
          have hsym_pos_lt : tblOff + SG_MAX_HLEN + (idx + (code * 2 + bit)) < vmSgData.length := by
            have := hord_valid rfl; omega
          have haddr_sym : h5.getReg .x13 + signExtend12 9#12 =
              BitVec.ofNat 64 (SG_VM_DATA_BASE + (tblOff + SG_MAX_HLEN + (idx + (code * 2 + bit)))) := by
            rw [h5_a3, show signExtend12 9#12 = 9#64 from by decide]
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE, SG_MAX_HLEN]
            rw [vmSgData_len] at hsym_pos_lt; omega
          have hv_lb : accessValid (h5.getReg .x13 + signExtend12 9#12) 1 = true := by
            rw [haddr_sym]; exact blob_addr_valid _ hsym_pos_lt
          have st_lb := Steps.of_lb hf_lb hv_lb
          set h6 := (h5.setReg .x10 ((h5.getByte (h5.getReg .x13 + signExtend12 9#12)).signExtend 64)).setPC (h5.pc + 4#64)
          have h6_pc : h6.pc = SG_PV 53 := by change h5.pc + 4#64 = SG_PV 53; rw [h5_pc]; decide
          have h6_ra : h6.getReg .x1 = retpc := h3_ra
          obtain ⟨kl, hkl, st_ret⟩ := predictReturn h6_pc
            (Predict.safe (s := h6) h3_boot.2.1 hv) h6_ra hret
          let h7 := (h6.setReg .x14 (Predict.result h6 .x0)).setPC retpc
          refine ⟨h7, 1 + krb + 1 + 4 + 1 + 1 + kl, by simp only [List.length_cons]; omega,
            Steps.of_eq ((((((st_call.trans st_rb).trans st_lbu).trans st_cmp).trans st_hit).trans st_lb).trans st_ret)
              (by dsimp only [b_sg_huff_call.res, b_sg_huff_cmp.res, b_sg_huff_hit.res])
              (by dsimp only [b_sg_huff_call.res, b_sg_huff_cmp.res, b_sg_huff_hit.res]),
            ?_, ?_, hord_lt,
            { posLe := h2_bs.posLe, bsEq := h2_bs.bsEq, bufLt := h2_bs.bufLt, remLe := h2_bs.remLe,
              s2 := h2_bs.s2, s3 := h2_bs.s3, s4 := h2_bs.s4, a2 := h2_bs.a2 },
            h3_boot, h2_mem⟩
          · rfl
          · simp only [↓reduceIte]
            have h6_a3 : h6.getReg .x13 = BitVec.ofNat 64 (SG_VM_DATA_BASE + tblOff + (idx + (code * 2 + bit))) := by
              simpa [h6, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h5_a3
            refine ⟨h6_a3, ?_⟩
            intro ht
            have hh := Predict.marker (hmark rfl ht) hhit
            unfold testMarker at hh
            simp only [decide_eq_true_eq] at hh
            rw [← ht] at hh
            have hm : h6.getReg .x10 = h6.getReg .x0 ↔ idx + (code * 2 + bit) = 0 := by
              have ha : h6.getReg .x10 = (vmSgData.getD (tblOff + SG_MAX_HLEN + (idx + (code * 2 + bit))) 0#8).signExtend 64 := by
                change (h5.getByte (h5.getReg .x13 + signExtend12 9#12)).signExtend 64 = _
                rw [haddr_sym, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsym_pos_lt]
                rw [(hblob.of_mem_eq (h' := h5) h2_mem) _ hsym_pos_lt]; rfl
              have hr : h6.getReg .x0 = 0#64 := rfl
              rw [ha, hr]
              exact hh
            have hp : Predict.prior h6 = Predict.prior h := Predict.transport h3_boot.2.1 h2_mem
            change Predict.result h6 .x0 = _
            unfold Predict.result
            rw [if_congr hm rfl rfl, hp, h6_a3]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hcall
          cases hgetsym : (((vmSgData.drop tblOff).take tblLen).drop SG_MAX_HLEN)[idx + (code * 2 + bit)]? with
          | none => rw [hgetsym] at hcall; cases hcall
          | some sb =>
            rw [hgetsym] at hcall
            simp only [Bind.bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hcall
            obtain ⟨rfl, rfl⟩ := hcall
            have hsym_idx_lt : idx + (code * 2 + bit) < tblLen - SG_MAX_HLEN := by
              have := (List.getElem?_eq_some_iff.mp hgetsym).1
              simp only [List.length_drop, List.length_take] at this; omega
            have hsym_pos_lt : tblOff + SG_MAX_HLEN + (idx + (code * 2 + bit)) < vmSgData.length := by omega
            have hsb_eq : sb = vmSgData[tblOff + SG_MAX_HLEN + (idx + (code * 2 + bit))]'hsym_pos_lt := by
              rw [List.getElem?_drop, List.getElem?_take, if_pos (by omega), List.getElem?_drop,
                  List.getElem?_eq_getElem (by omega)] at hgetsym
              have := Option.some.inj hgetsym
              have heq_idx : tblOff + (SG_MAX_HLEN + (idx + (code * 2 + bit))) =
                  tblOff + SG_MAX_HLEN + (idx + (code * 2 + bit)) := by omega
              simpa [heq_idx] using this.symm
            have haddr_sym : h5.getReg .x13 + signExtend12 9#12 =
                BitVec.ofNat 64 (SG_VM_DATA_BASE + (tblOff + SG_MAX_HLEN + (idx + (code * 2 + bit)))) := by
              rw [h5_a3, show signExtend12 9#12 = 9#64 from by decide]
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE, SG_MAX_HLEN]
              rw [vmSgData_len] at hsym_pos_lt; omega
            have hv_lb : accessValid (h5.getReg .x13 + signExtend12 9#12) 1 = true := by
              rw [haddr_sym]; exact blob_addr_valid _ hsym_pos_lt
            have st_lb := Steps.of_lb hf_lb hv_lb
            set h6 := (h5.setReg .x10 ((h5.getByte (h5.getReg .x13 + signExtend12 9#12)).signExtend 64)).setPC (h5.pc + 4#64)
            have h6_pc : h6.pc = SG_PV 53 := by change h5.pc + 4#64 = SG_PV 53; rw [h5_pc]; decide
            have h6_a0 : h6.getReg .x10 = (BitVec.ofNat 8 sb.toNat).signExtend 64 := by
              have hg : h6.getReg .x10 = (h5.getByte (h5.getReg .x13 + signExtend12 9#12)).signExtend 64 := by
                simp [h6, MachineState.getReg_setPC, MachineState.getReg_setReg_eq]
              rw [hg, haddr_sym]
              have hgetb : h5.getByte (BitVec.ofNat 64 (SG_VM_DATA_BASE + (tblOff + SG_MAX_HLEN + (idx + (code * 2 + bit))))) = sb := by
                rw [hsb_eq]; exact (hblob.of_mem_eq h2_mem) _ hsym_pos_lt
              rw [hgetb]; simp [BitVec.ofNat_toNat]
            have h6_ra : h6.getReg .x1 = retpc := h3_ra
            obtain ⟨kl, hkl, st_ret⟩ := predictReturn h6_pc
              (Predict.safe (s := h6) h3_boot.2.1 hv) h6_ra hret
            let h7 := (h6.setReg .x14 (Predict.result h6 .x0)).setPC retpc
            refine ⟨h7, 1 + krb + 1 + 4 + 1 + 1 + kl, by simp only [List.length_cons]; omega,
              Steps.of_eq ((((((st_call.trans st_rb).trans st_lbu).trans st_cmp).trans st_hit).trans st_lb).trans st_ret)
                (by dsimp only [b_sg_huff_call.res, b_sg_huff_cmp.res, b_sg_huff_hit.res])
                (by dsimp only [b_sg_huff_call.res, b_sg_huff_cmp.res, b_sg_huff_hit.res]),
              ?_, ?_, sb.isLt,
              { posLe := h2_bs.posLe, bsEq := h2_bs.bsEq, bufLt := h2_bs.bufLt, remLe := h2_bs.remLe,
                s2 := h2_bs.s2, s3 := h2_bs.s3, s4 := h2_bs.s4, a2 := h2_bs.a2 },
              h3_boot, h2_mem⟩
            · rfl
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact h6_a0
      · simp only [hhit, ↓reduceIte] at hcall
        have h4_pc : h4.pc = SG_PV 45 := by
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
        have hrest_eq : rest = ((vmSgData.drop tblOff).take SG_MAX_HLEN).drop (step + 1) := by
          have hdrop_succ : ∀ (l : List Byte) (n : Nat), l.drop (n + 1) = (l.drop n).tail := by
            intro l n; induction n generalizing l with
            | zero => cases l <;> rfl
            | succ n ih => cases l with | nil => rfl | cons _ t => exact ih t
          rw [hdrop_succ, ← hcnts]; rfl
        have h5_bs : SgBitStAt h5 st1 :=
          { posLe := h2_bs.posLe, bsEq := h2_bs.bsEq, bufLt := h2_bs.bufLt, remLe := h2_bs.remLe,
            s2 := h2_bs.s2, s3 := h2_bs.s3, s4 := h2_bs.s4, a2 := h2_bs.a2 }
        obtain ⟨h6, ktail, hktail, st_tail, h6_pc, h6_res, hsym_lt, h6_bs, h6_boot, h6_mem⟩ :=
          ih (step + 1) (code * 2 + bit - cb.toNat) (idx + cb.toNat)
            (by simp only [List.length_cons] at hlen; omega) hrest_eq
            (by simp only [sumBytes] at hsum; omega)
            (fun he hf => Predict.suffix (hmark he hf))
            (Predict.safe (s := h5) h3_boot.2.1 hv) (by omega)
            (hblob.of_mem_eq (h' := h5) h2_mem) h5_bs hcall h4_pc h5_a0 h5_a1 h5_a3 h3_ra hret
        have hprev : Predict.prior h5 = Predict.prior h := Predict.transport h3_boot.2.1 h2_mem
        rw [hprev] at h6_res
        exact ⟨h6, 1 + krb + 1 + 4 + ktail, by simp only [List.length_cons]; omega,
          Steps.of_eq ((((st_call.trans st_rb).trans st_lbu).trans st_cmp).trans st_tail)
            (by dsimp only [b_sg_huff_call.res, b_sg_huff_cmp.res])
            (by dsimp only [b_sg_huff_call.res, b_sg_huff_cmp.res]),
          h6_pc, h6_res, hsym_lt, h6_bs,
          h3_boot.trans h6_boot, fun a => (h6_mem a).trans (h2_mem a)⟩

theorem step_huff_dec (ordOnly : Bool) (tblOff tblLen : Nat)
    (htbl_end : tblOff + tblLen ≤ vmSgData.length)
    (htbl_hdr : SG_MAX_HLEN ≤ tblLen)
    (hsum : sumBytes ((vmSgData.drop tblOff).take SG_MAX_HLEN) ≤ 256)
    (hord_valid : ordOnly = true → tblOff + SG_MAX_HLEN + 256 ≤ vmSgData.length)
    {h : MachineState} {st st' : SgBitSt} {sym : Nat} {retpc : Word}
    (hv : Predict.valid h) (hblob : SgBlobAt h) (hbs : SgBitStAt h st)
    (hcall : sgHuffDecAux ordOnly (((vmSgData.drop tblOff).take tblLen).drop SG_MAX_HLEN)
      ((vmSgData.drop tblOff).take SG_MAX_HLEN) 0 0 st = some (sym, st'))
    (hpc : h.pc = SG_PC_HUFF_DEC)
    (ha0 : h.getReg .x10 = BitVec.ofNat 64 (SG_VM_DATA_BASE + tblOff))
    (hra : h.getReg .x1 = retpc)
    (hret : (retpc &&& 0xfffffffffffffffe#64) = retpc) :
    ∃ h' steps, steps ≤ 165 ∧ Steps emuSignImage h steps steps h' ∧
      h'.pc = retpc ∧
      (if ordOnly then h'.getReg .x13 = BitVec.ofNat 64 (SG_VM_DATA_BASE + tblOff + sym) ∧
            (tblOff = SG_OFF_T_REG → h'.getReg .x14 =
              if sym = 0 then (Predict.prior h).zeroExtend 64
              else BitVec.ofNat 64 (SG_VM_DATA_BASE + tblOff + sym) <<< 3)
       else h'.getReg .x10 = (BitVec.ofNat 8 sym).signExtend 64) ∧
      sym < 256 ∧
      SgBitStAt h' st' ∧ SgBootRegsPreserved h h' ∧ (∀ a, h'.getMem a = h.getMem a) := by
  have st_init := sgVmBlk b_sg_huff_init (by decide) h hpc trivial
  set h1 := b_sg_huff_init.res.toState h
  have hcnts_len : ((vmSgData.drop tblOff).take SG_MAX_HLEN).length = SG_MAX_HLEN := by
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
    step_huff_dec_aux ordOnly tblOff tblLen htbl_end htbl_hdr hord_valid
      ((vmSgData.drop tblOff).take SG_MAX_HLEN) 0 0 0
      (by omega) rfl (by omega)
      (by intro ho ht; subst ordOnly; subst tblOff; exact regMarkers) (show Predict.valid h1 from hv) (by decide)
      (hblob.of_mem_eq (h' := h1) (fun _ => rfl)) h1_bs hcall rfl h1_a0 rfl h1_a3 hra hret
  exact ⟨h2, 2 + ktail, by rw [hcnts_len] at hktail; unfold SG_MAX_HLEN at hktail; omega,
    Steps.of_eq (st_init.trans st_tail) (by dsimp only [b_sg_huff_init.res]) (by dsimp only [b_sg_huff_init.res]),
    h2_pc, h2_res, hsym_lt, h2_bs, h2_boot, h2_mem⟩

end ShrincsGolfCandidate.S2769.Machine.SgVm
