import ShrincsGolfCandidate.Match.Machine.SgVmExec

/-!
# Hybrid Bytecode VM v2.6 Boot Unpacker Proof (`SgVmBoot.lean`)

Proves `sg_boot_unpack`: executing `emuSignImage` from `emuSgInit sk msg` initializes the
32-byte MTF register table at `[0xfd7fe0, 0xfd8000)`, unpacks all `3,567` entries of
`sgUopsOpt` (`LZ77` + `SKIP` + `MTF-32 (r2 → r1 → rd)` + canonical Huffman), zeroes
`[SG_VM_DATA_BASE, 0xfffd60)`, initializes `x8/x9/x18/x20` and guest `x2 = 0xfffd60`, and
enters `SG_PC_VM_FETCH` satisfying `SgHostMatches h (natSgInit sk msg)`.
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

/-! ### Symbolic block witnesses for `vmSgCode` boot unpacker (`SG_PV 0 .. SG_PV 110`) -/

shrincs_block b_sg_boot_init      := symRun {} ((vmSgCode.drop 0).take 5)    (SG_PV 0)   15
shrincs_block b_sg_mtf_init       := symRun {} ((vmSgCode.drop 6).take 3)    (SG_PV 6)   10
shrincs_block b_sg_mtf_s6         := symRun {} ((vmSgCode.drop 9).take 1)    (SG_PV 9)   10
shrincs_block b_sg_bl_tag         := symRun {} ((vmSgCode.drop 10).take 2)   (SG_PV 10)  10
shrincs_block b_sg_bl_lz_chk      := symRun {} ((vmSgCode.drop 14).take 1)   (SG_PV 14)  10
shrincs_block b_sg_lz_dist_call   := symRun {} ((vmSgCode.drop 15).take 2)   (SG_PV 15)  10
shrincs_block b_sg_lz_sh          := symRun {} ((vmSgCode.drop 17).take 3)   (SG_PV 17)  10
shrincs_block b_sg_skip           := symRun {} sgSkipCode NAT_PC_skip 10
shrincs_block b_sg_lz_bias        := symRun {} ((vmSgCode.drop 20).take 7)   (SG_PV 20)  20
shrincs_block b_sg_lz_cp          := symRun {} ((vmSgCode.drop 27).take 6)   (SG_PV 27)  15
shrincs_block b_sg_rbit_chk       := symRun {} ((vmSgCode.drop 33).take 1)   (SG_PV 33)  10
shrincs_block b_sg_rbit_refill    := symRun {} ((vmSgCode.drop 35).take 2)   (SG_PV 35)  10
shrincs_block b_sg_rbit_ok        := symRun {} ((vmSgCode.drop 37).take 6)   (SG_PV 37)  15
shrincs_block b_sg_rb_init        := symRun {} ((vmSgCode.drop 43).take 2)   (SG_PV 43)  10
shrincs_block b_sg_rb_call        := symRun {} ((vmSgCode.drop 45).take 1)   (SG_PV 45)  10
shrincs_block b_sg_rb_step        := symRun {} ((vmSgCode.drop 46).take 2)   (SG_PV 46)  10
shrincs_block b_sg_rb_ret         := symRun {} ((vmSgCode.drop 48).take 1)   (SG_PV 48)  10
shrincs_block b_sg_mtf_call       := symRun {} ((vmSgCode.drop 49).take 2)   (SG_PV 49)  10
shrincs_block b_sg_mtf_sub        := symRun {} ((vmSgCode.drop 51).take 1)   (SG_PV 51)  10
shrincs_block b_sg_mtf_sh_st      := symRun {} ((vmSgCode.drop 55).take 2)   (SG_PV 55)  10
shrincs_block b_sg_mtf_ret        := symRun {} ((vmSgCode.drop 58).take 1)   (SG_PV 58)  10
shrincs_block b_sg_huff_init      := symRun {} ((vmSgCode.drop 59).take 2)   (SG_PV 59)  10
shrincs_block b_sg_huff_call      := symRun {} ((vmSgCode.drop 61).take 1)   (SG_PV 61)  10
shrincs_block b_sg_huff_cmp       := symRun {} ((vmSgCode.drop 63).take 4)   (SG_PV 63)  10
shrincs_block b_sg_huff_hit       := symRun {} ((vmSgCode.drop 67).take 1)   (SG_PV 67)  10
shrincs_block b_sg_huff_ret       := symRun {} ((vmSgCode.drop 69).take 1)   (SG_PV 69)  10
shrincs_block b_sg_lit_op         := symRun {} ((vmSgCode.drop 70).take 3)   (SG_PV 70)  10
shrincs_block b_sg_lit_r2_call    := symRun {} ((vmSgCode.drop 73).take 1)   (SG_PV 73)  10
shrincs_block b_sg_lit_r2_st      := symRun {} ((vmSgCode.drop 74).take 1)   (SG_PV 74)  10
shrincs_block b_sg_lit_r1_chk     := symRun {} ((vmSgCode.drop 75).take 3)   (SG_PV 75)  10
shrincs_block b_sg_lit_r1_call    := symRun {} ((vmSgCode.drop 78).take 1)   (SG_PV 78)  10
shrincs_block b_sg_lit_r1_st      := symRun {} ((vmSgCode.drop 79).take 1)   (SG_PV 79)  10
shrincs_block b_sg_lit_rd_chk64   := symRun {} ((vmSgCode.drop 80).take 2)   (SG_PV 80)  10
shrincs_block b_sg_lit_rd_chk16   := symRun {} ((vmSgCode.drop 82).take 2)   (SG_PV 82)  10
shrincs_block b_sg_lit_rd_call    := symRun {} ((vmSgCode.drop 84).take 1)   (SG_PV 84)  10
shrincs_block b_sg_lit_rd_st      := symRun {} ((vmSgCode.drop 85).take 1)   (SG_PV 85)  10
shrincs_block b_sg_lit_imm_chk0   := symRun {} ((vmSgCode.drop 86).take 2)   (SG_PV 86)  10
shrincs_block b_sg_lit_imm_call   := symRun {} ((vmSgCode.drop 88).take 2)   (SG_PV 88)  10
shrincs_block b_sg_lit_imm_chk    := symRun {} ((vmSgCode.drop 90).take 2)   (SG_PV 90)  10
shrincs_block b_sg_lit_imm_rb     := symRun {} ((vmSgCode.drop 92).take 3)   (SG_PV 92)  10
shrincs_block b_sg_lit_imm_sext   := symRun {} ((vmSgCode.drop 95).take 2)   (SG_PV 95)  10
shrincs_block b_sg_lit_scale      := symRun {} ((vmSgCode.drop 97).take 3)   (SG_PV 97)  15
shrincs_block b_sg_lit_imm_st     := symRun {} ((vmSgCode.drop 100).take 1)  (SG_PV 100) 10
shrincs_block b_sg_lit_next       := symRun {} ((vmSgCode.drop 101).take 2)  (SG_PV 101) 10
shrincs_block b_sg_bl_chk         := symRun {} ((vmSgCode.drop 103).take 1)  (SG_PV 103) 10
shrincs_block b_sg_boot_done      := symRun {} ((vmSgCode.drop 104).take 2)  (SG_PV 104) 15
shrincs_block b_sg_zero_blob      := symRun {} ((vmSgCode.drop 106).take 3)  (SG_PV 106) 10
shrincs_block b_sg_boot_fin       := symRun {} ((vmSgCode.drop 109).take 2)  (SG_PV 109) 10

/-! ### Helper lemmas for `LBU`, `LB`, byte flags, `replaceByte`, and packing -/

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

theorem Steps.of_sb {image : Image} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.SB rs1 rs2 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true) :
    Steps image s 1 1
      ((s.setByte (s.getReg rs1 + signExtend12 off) ((s.getReg rs2).truncate 8)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.SB rs1 rs2 off)) =
      some ((s.setByte (s.getReg rs1 + signExtend12 off) ((s.getReg rs2).truncate 8)).setPC (s.pc + 4#64)) := by
    rw [classify_sound (m := .store .b rs1 rs2 (signExtend12 off)) rfl s]
    simp [Micro.exec, hv, StoreKind.write, StoreKind.width]
  exact Steps.step hf hs (Steps.refl _)

private theorem setByte_getReg (s : MachineState) (a : Word) (v : Byte) (r : Reg) :
    (s.setByte a v).getReg r = s.getReg r := rfl

private theorem setByte_getMem (s : MachineState) (a w : Word) (v : Byte) :
    (s.setByte a v).getMem w =
      if w = alignToDword a then replaceByte (s.getMem (alignToDword a)) (a.toNat % 8) v else s.getMem w := by
  by_cases h : w = alignToDword a <;>
    simp [MachineState.setByte, MachineState.setMem, MachineState.getMem, byteOffset_eq, h]

private theorem setMem_getMem_ne (s : MachineState) {a b : Word} (v : Word) (hne : b ≠ a) :
    (s.setMem a v).getMem b = s.getMem b := by
  simp [MachineState.setMem, MachineState.getMem, hne]

private theorem imm_wide_branch_all (sym : Nat) (hsym : sym < 256) :
    (!BitVec.slt ((BitVec.ofNat 8 sym).signExtend 64) 0xffffffffffffffa1#64) =
      decide (¬(128 ≤ sym ∧ sym ≤ 160)) := by
  have : sym < 256 := hsym
  interval_cases sym <;> decide

private theorem imm_add128_eq (sym : Nat) (h1 : 128 ≤ sym) (h2 : sym ≤ 160) :
    (BitVec.ofNat 8 sym).signExtend 64 + 128#64 = BitVec.ofNat 64 (sym - 128) := by
  interval_cases sym <;> decide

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

private theorem signExtend_byte_bge_zero (b : Byte) :
    (!BitVec.slt (b.signExtend 64) 0#64) = decide ((b.toNat &&& 128) = 0) := by
  have hb : b.toNat < 256 := b.isLt
  have hbeq : b = BitVec.ofNat 8 b.toNat := by apply BitVec.eq_of_toNat_eq; simp
  rw [hbeq]; generalize b.toNat = n at hb; interval_cases n <;> decide

private theorem signExtend_byte_and_15 (b : Byte) :
    (b.signExtend 64 &&& 15#64) = BitVec.ofNat 64 (b.toNat &&& 15) := by
  have hb : b.toNat < 256 := b.isLt
  have hbeq : b = BitVec.ofNat 8 b.toNat := by apply BitVec.eq_of_toNat_eq; simp
  rw [hbeq]; generalize b.toNat = n at hb; interval_cases n <;> decide

private theorem signExtend_byte_eq_ofNat (b : Byte) (h : (b.toNat &&& 128) = 0) :
    b.signExtend 64 = BitVec.ofNat 64 b.toNat := by
  have hb : b.toNat < 256 := b.isLt
  have hbeq : b = BitVec.ofNat 8 b.toNat := by apply BitVec.eq_of_toNat_eq; simp
  rw [hbeq]; generalize b.toNat = n at hb h
  interval_cases n <;> first | decide | (simp at h)

theorem blob_addr_valid (k : Nat) (hk : k < vmSgData.length) :
    accessValid (BitVec.ofNat 64 (SG_VM_DATA_BASE + k)) 1 = true := by
  have hlen : vmSgData.length = 4753 := vmSgData_len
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
    rw [hidx] at hbit; simp [hbit]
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
    rw [hidx] at hbit; simp [hbit]
  · have hlt : i < 32 := by omega
    simp [hlt]

private theorem extractByte_replaceByte_eq (w : Word) (bo : Nat) (b : BitVec 8) (hbo : bo < 8) :
    extractByte (replaceByte w bo b) bo = b := by
  have h255 : ∀ k < 64, Nat.testBit 255 k = decide (k < 8) := by decide +kernel
  unfold extractByte replaceByte
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  have hlt64 : bo * 8 + i < 64 := by omega
  have hnot : ¬ (bo * 8 + i < bo * 8) := by omega
  have hsub : bo * 8 + i - bo * 8 = i := by omega
  simp [hlt64, hnot, hsub, h255 i (by omega), hi, show i < 64 by omega]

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

private theorem getByte_after_sb (s : MachineState) (a b : Word) (v : Byte) :
    extractByte (if alignToDword b = alignToDword a then replaceByte (s.getMem (alignToDword a)) (a.toNat % 8) v
      else s.getMem (alignToDword b)) (byteOffset b) =
    if b = a then v else s.getByte b := by
  have hbo_a : a.toNat % 8 < 8 := Nat.mod_lt _ (by decide)
  have hbo_b : byteOffset b = b.toNat % 8 := byteOffset_eq b
  have hbo_blt : byteOffset b < 8 := by rw [hbo_b]; exact Nat.mod_lt _ (by decide)
  by_cases hal : alignToDword b = alignToDword a
  · rw [if_pos hal]
    by_cases hmod : b.toNat % 8 = a.toNat % 8
    · have hba : b = a := by
        apply BitVec.eq_of_toNat_eq
        have h1 := alignToDword_toNat a; have h2 := alignToDword_toNat b
        have h3 := congrArg BitVec.toNat hal; omega
      rw [if_pos hba, hbo_b, hmod]
      exact extractByte_replaceByte_eq _ _ _ hbo_a
    · have hne : b ≠ a := fun h => hmod (by rw [h])
      rw [if_neg hne, extractByte_replaceByte_ne _ _ _ _ (by rw [hbo_b]; exact Ne.symm hmod) hbo_a hbo_blt]
      unfold MachineState.getByte; rw [hal]
  · have hne : b ≠ a := fun h => hal (by rw [h])
    rw [if_neg hal, if_neg hne]; rfl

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
            3 ((BitVec.ofNat 64 rs2_8).truncate 8))
          2 ((BitVec.ofNat 64 rs1_8).truncate 8))
        1 ((BitVec.ofNat 64 rd8).truncate 8))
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
      · simp [h8, h16, h24, show ¬(i - 8 < 8) by omega, show ¬(24 ≤ i) by omega,
          show i - 16 < 8 by omega, show i - 16 < 64 by omega, show i < 32 by omega,
          b_hi op h0 i (by omega), b_hi rd8 h1 (i - 8) (by omega)]
      · by_cases h32 : i < 32
        · simp [h8, h16, h24, h32, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
            show i - 24 < 8 by omega, show i - 24 < 64 by omega,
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

theorem uops_slot_ne_outside (idx : Nat) (hi : idx < SG_N_UOPS) {a : Word}
    (ha : a.toNat < VM_LO ∨ 0xfd8000 ≤ a.toNat) :
    a ≠ SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
  intro h; subst h
  simp only [SG_VM_UOPS, VM_LO, SG_N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at ha hi; omega

theorem uops_slot_ne_mtf (idx : Nat) (hi : idx < SG_N_UOPS) (i : Nat) (hit : i < 32) :
    alignToDword (BitVec.ofNat 64 (0xfd7fff - i)) ≠ SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
  intro h
  have h1 := alignToDword_toNat (BitVec.ofNat 64 (0xfd7fff - i))
  have h2 := congrArg BitVec.toNat h
  simp only [SG_VM_UOPS, SG_N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at h1 h2 hi; omega

theorem uops_slot_ne_blob (idx : Nat) (hi : idx < SG_N_UOPS) (k : Nat) (hk : k < vmSgData.length) :
    alignToDword (BitVec.ofNat 64 (SG_VM_DATA_BASE + k)) ≠ SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
  intro h
  have hlen : vmSgData.length = 4753 := vmSgData_len
  have h1 := alignToDword_toNat (BitVec.ofNat 64 (SG_VM_DATA_BASE + k))
  have h2 := congrArg BitVec.toNat h
  simp only [SG_VM_DATA_BASE, SG_VM_UOPS, SG_N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at h1 h2 hi; omega

theorem uops_slot_ne_earlier (idx i : Nat) (hi : i < idx) (hlt : idx < SG_N_UOPS) :
    SG_VM_UOPS + BitVec.ofNat 64 (8 * i) ≠ SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
  intro h
  have hto := congrArg BitVec.toNat h
  simp only [SG_VM_UOPS, SG_N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto hlt; omega

theorem uops_slot_ne_later (idx i : Nat) (hi : idx < i) (hlt : i < SG_N_UOPS) :
    SG_VM_UOPS + BitVec.ofNat 64 (8 * i) ≠ SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
  intro h
  have hto := congrArg BitVec.toNat h
  simp only [SG_VM_UOPS, SG_N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto hlt; omega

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

theorem SgBlobAt.of_mtf_only {h h' : MachineState} (hb : SgBlobAt h)
    (hm : ∀ a : Word, (a.toNat < 0xfd7fe0 ∨ 0xfd8000 ≤ a.toNat) → h'.getMem a = h.getMem a) : SgBlobAt h' :=
  fun k hk => by
    simp only [MachineState.getByte]
    rw [hm _ (by
      have hlen : vmSgData.length = 4753 := vmSgData_len
      have h1 := alignToDword_toNat (BitVec.ofNat 64 (SG_VM_DATA_BASE + k))
      right; rw [h1]
      simp only [SG_VM_DATA_BASE, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega)]; omega)]
    exact hb k hk

def SgMtfAt (h : MachineState) (mtf : List Nat) : Prop :=
  mtf.length = 32 ∧
  ∀ i < 32, mtf.getD i 0 < 256 ∧
    h.getByte (BitVec.ofNat 64 (0xfd7fff - i)) = BitVec.ofNat 8 (mtf.getD i 0)

theorem SgMtfAt.of_mem_eq {h h' : MachineState} {mtf : List Nat} (hm : SgMtfAt h mtf)
    (heq : ∀ a, h'.getMem a = h.getMem a) : SgMtfAt h' mtf :=
  ⟨hm.1, fun i hi => ⟨(hm.2 i hi).1, by simp only [MachineState.getByte, heq]; exact (hm.2 i hi).2⟩⟩

theorem SgMtfAt.of_set_uop {h h' : MachineState} {mtf : List Nat} {idx : Nat}
    (hm : SgMtfAt h mtf) (hi : idx < SG_N_UOPS)
    (heq : ∀ a, a ≠ SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) → h'.getMem a = h.getMem a) : SgMtfAt h' mtf :=
  ⟨hm.1, fun i hit => ⟨(hm.2 i hit).1, by
    simp only [MachineState.getByte]
    rw [heq _ (uops_slot_ne_mtf idx hi i hit)]
    exact (hm.2 i hit).2⟩⟩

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
  h'.getReg .x21 = h.getReg .x21 ∧
  h'.getReg .x22 = h.getReg .x22 ∧
  h'.getReg .x24 = h.getReg .x24 ∧
  h'.getReg .x25 = h.getReg .x25

theorem SgBootRegsPreserved.trans {a b c : MachineState}
    (h1 : SgBootRegsPreserved a b) (h2 : SgBootRegsPreserved b c) : SgBootRegsPreserved a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
   h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
   h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2⟩

def optWordVal : Option Word → Word
  | some w => w
  | none => 0#64

structure SgBootInv (h h0 : MachineState) (acc : List (Option Word)) (mtf : List Nat) (st : SgBitSt) (lz : Nat := 0) : Prop where
  lenLe    : acc.length ≤ SG_N_UOPS
  sp       : h.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE
  s0       : h.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length)
  s1       : h.getReg .x9 = 0xfd8000#64
  s5       : h.getReg .x21 = 0xfd6f78#64
  s6       : h.getReg .x22 = BitVec.ofNat 64 (0xfd8000 + SG_VM_DATA_BASE)
  bs       : SgBitStAt h st lz
  blob     : SgBlobAt h
  mtfAt    : SgMtfAt h mtf
  uops     : ∀ i < acc.length, h.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * i)) = optWordVal (acc.reverse.getD i none)
  zeroTail : ∀ i, acc.length ≤ i → i < SG_N_UOPS → h.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * i)) = 0#64
  outM     : ∀ a : Word, (a.toNat < VM_LO ∨ 0xfd8000 ≤ a.toNat) → h.getMem a = h0.getMem a

/-! ### 1. `read_bit` (`SG_PV 33 .. SG_PV 42`): shifts next bit into `x11`, returns via `x28` -/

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
      have h1_pc : h1.pc = SG_PV 34 := by
        simp only [h1, Result.toState_pc, b_sg_rbit_chk.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [hbs.s4, hrem0]; decide
      have hf_lbu : fetch emuSignImage h1 = some (.base (.LBU .x19 .x18 0#12)) := by
        rw [sgVm_fetch_word 34 0x00094983#32 (by decide) h1 h1_pc]; rfl
      have h1_s2 : h1.getReg .x18 = BitVec.ofNat 64 (SG_VM_DATA_BASE + st.pos) := hbs.s2
      have hv_lbu : accessValid (h1.getReg .x18 + signExtend12 0#12) 1 = true := by
        rw [h1_s2, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
        exact blob_addr_valid st.pos hpos_lt
      have st_lbu := sg_Steps_of_lbu hf_lbu hv_lbu
      set h2 := (h1.setReg .x19 ((h1.getByte (h1.getReg .x18 + signExtend12 0#12)).zeroExtend 64)).setPC (h1.pc + 4#64)
      have h2_pc : h2.pc = SG_PV 35 := by
        change h1.pc + 4#64 = SG_PV 35; rw [h1_pc]; decide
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
      have h3_pc : h3.pc = SG_PV 37 := rfl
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
      · change (h3.getReg .x28 &&& 0xfffffffffffffffe#64) = retpc; rw [h3_t3]; exact hret
      · change (h3.getReg .x19 &&& 1#64) = BitVec.ofNat 64 (b.toNat % 2); rw [h3_s3, hand1]
      · change ((h3.getReg .x11 <<< ((1#64 : Word).toNat % 64)) ||| (h3.getReg .x19 &&& 1#64)) = _
        rw [h3_a1, h3_s3, hand1]; rfl
  · simp only [hrem0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hcall
    obtain ⟨rfl, rfl⟩ := hcall
    have hrem_nz : (BitVec.ofNat 64 st.cnt != 0#64) = true :=
      bv_ofNat_bne_zero hrem0 (by have := hbs.remLe; omega)
    have h1_pc : h1.pc = SG_PV 37 := by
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
    · change (h.getReg .x28 &&& 0xfffffffffffffffe#64) = retpc; rw [ht3]; exact hret
    · change (h.getReg .x19 &&& 1#64) = BitVec.ofNat 64 (st.buf % 2); rw [hbs.s3, hand1]
    · change ((h.getReg .x11 <<< ((1#64 : Word).toNat % 64)) ||| (h.getReg .x19 &&& 1#64)) = _
      rw [hbs.s3, hand1]; rfl

/-! ### 2. `read_bits` (`SG_PV 43 .. SG_PV 48`): count in `x10`, result in `x11` -/

theorem step_read_bits_aux :
    ∀ k (_hk : 0 < k) (_hklt : k < 64) (acc : Nat) (_hacc : acc < 2 ^ (64 - k))
      {h : MachineState} {st st' : SgBitSt} {val : Nat},
      SgBlobAt h → SgBitStAt h st →
      sgReadBitsAux k acc st = some (val, st') →
      h.pc = SG_PV 45 →
      h.getReg .x10 = BitVec.ofNat 64 k →
      h.getReg .x11 = BitVec.ofNat 64 acc →
      ∃ h' steps, steps ≤ 13 * k ∧ Steps emuSignImage h steps steps h' ∧
        h'.pc = SG_PV 48 ∧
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
        step_read_bit (retpc := SG_PV 46) (hblob.of_mem_eq (h' := h1) (fun _ => rfl)) h1_bs hrb rfl rfl (by decide)
      have hacc_lt : acc * 2 + bit < 2 ^ 64 := by
        have hpow : 2 ^ (64 - (k + 1)) * 2 ≤ 2 ^ 64 := by
          have : 64 - (k + 1) + 1 ≤ 64 := by omega
          calc 2 ^ (64 - (k + 1)) * 2 = 2 ^ (64 - (k + 1) + 1) := (Nat.pow_succ _ _).symm
            _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) this
        omega
      have h2_a1 : h2.getReg .x11 = BitVec.ofNat 64 (acc * 2 + bit) := by
        rw [h2_a1_raw]
        change ((h.getReg .x11 <<< 1) ||| BitVec.ofNat 64 bit) = _
        rw [ha1]; exact sg_append_bit_nat hbit hacc_lt
      have h2_a0 : h2.getReg .x10 = BitVec.ofNat 64 (k + 1) :=
        (h2_pres .x10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha0
      have st_step := sgVmBlk b_sg_rb_step (by decide) h2 h2_pc trivial
      set h3 := b_sg_rb_step.res.toState h2
      have h3_a0 : h3.getReg .x10 = BitVec.ofNat 64 k := by
        change h2.getReg .x10 + 0xffffffffffffffff#64 = _; rw [h2_a0, bv_succ_add_neg1]
      have h3_a1 : h3.getReg .x11 = BitVec.ofNat 64 (acc * 2 + bit) := h2_a1
      have h3_ra : h3.getReg .x1 = h.getReg .x1 :=
        h2_pres .x1 (by decide) (by decide) (by decide) (by decide) (by decide)
      have h3_boot : SgBootRegsPreserved h h3 :=
        ⟨h2_pres .x2 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x8 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x9 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x16 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x21 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x22 (by decide) (by decide) (by decide) (by decide) (by decide),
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
        have h3_pc : h3.pc = SG_PV 48 := by
          simp only [h3, Result.toState_pc, b_sg_rb_step.res, E.eval, BinOp.eval, CmpOp.eval]
          simp only [show h2.getReg .x10 + 0xffffffffffffffff#64 = 0#64 from h3_a0]; decide
        exact ⟨h3, 1 + krb + 2, by omega,
          Steps.of_eq ((st_call.trans st_rb).trans st_step)
            (by dsimp only [b_sg_rb_call.res, b_sg_rb_step.res])
            (by dsimp only [b_sg_rb_call.res, b_sg_rb_step.res]),
          h3_pc, h3_a1, h3_ra, by omega, h3_bs, h3_boot, h3_mem⟩
      · have hnz : (BitVec.ofNat 64 k != 0#64) = true := bv_ofNat_bne_zero hk0 (by omega)
        have h3_pc : h3.pc = SG_PV 45 := by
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
  · have h1_pc : h1.pc = SG_PV 45 := by
      have hn : (BitVec.ofNat 64 k == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro heq
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at this; omega
      simp only [h1, Result.toState_pc, b_sg_rb_init.res, E.eval, CmpOp.eval, ha0, hn]; decide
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
    have h1_pc : h1.pc = SG_PV 48 := by
      simp only [h1, Result.toState_pc, b_sg_rb_init.res, E.eval, CmpOp.eval, ha0]; decide
    have st_ret := sgVmBlk b_sg_rb_ret (by decide) h1 h1_pc trivial
    set h2 := b_sg_rb_ret.res.toState h1
    refine ⟨h2, 3, by decide, st_init.trans st_ret, ?_, rfl, by decide, ?_, ?_, fun _ => rfl⟩
    · change (h.getReg .x1 &&& 0xfffffffffffffffe#64) = retpc; rw [hra]; exact hret
    · exact { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := hbs.bufLt, remLe := hbs.remLe,
              s2 := hbs.s2, s3 := hbs.s3, s4 := hbs.s4, a2 := hbs.a2 }
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 3. `huff_dec` (`SG_PV 59 .. SG_PV 69`, returns via `t2 = x7`) & `mtf_reg` (`SG_PV 49 .. SG_PV 58`) -/

private def sumBytes : List Byte → Nat
  | [] => 0
  | b :: bs => b.toNat + sumBytes bs

theorem step_huff_dec_aux (ordOnly : Bool) (tblOff maxHlen symOff : Nat) (syms : List Byte)
    (hmax : maxHlen ≤ 9)
    (htbl_end : tblOff + maxHlen ≤ vmSgData.length)
    (hord_valid : ordOnly = true → tblOff + 20 + 256 ≤ vmSgData.length)
    (hsym_eq : ordOnly = false → symOff = 20 ∧ tblOff + 20 + syms.length ≤ vmSgData.length ∧
      syms = (vmSgData.drop (tblOff + 20)).take syms.length) :
    ∀ (cnts : List Byte) (step code idx : Nat)
      {h : MachineState} {st st' : SgBitSt} {sym : Nat} {retpc : Word},
      step + cnts.length = maxHlen →
      cnts = ((vmSgData.drop tblOff).take maxHlen).drop step →
      idx + sumBytes cnts ≤ 256 →
      code < 2 ^ step →
      SgBlobAt h → SgBitStAt h st →
      sgHuffDecAux ordOnly syms cnts code idx st = some (sym, st') →
      h.pc = SG_PV 61 →
      h.getReg .x10 = BitVec.ofNat 64 (SG_VM_DATA_BASE + tblOff + step) →
      h.getReg .x11 = BitVec.ofNat 64 code →
      h.getReg .x13 = BitVec.ofNat 64 (SG_VM_DATA_BASE + tblOff + idx) →
      h.getReg .x7 = retpc →
      (retpc &&& 0xfffffffffffffffe#64) = retpc →
      ∃ h' steps, steps ≤ 16 * cnts.length + 3 ∧ Steps emuSignImage h steps steps h' ∧
        h'.pc = retpc ∧
        h'.getReg .x1 = h.getReg .x1 ∧
        (if ordOnly then h'.getReg .x13 = BitVec.ofNat 64 (SG_VM_DATA_BASE + tblOff + sym)
         else h'.getReg .x10 = (BitVec.ofNat 8 sym).signExtend 64) ∧
        sym < 256 ∧
        SgBitStAt h' st' ∧ SgBootRegsPreserved h h' ∧ (∀ a, h'.getMem a = h.getMem a) := by
  intro cnts
  induction cnts with
  | nil =>
    intro step code idx h st st' sym retpc _ _ _ _ _ _ hcall
    simp [sgHuffDecAux] at hcall
  | cons cb rest ih =>
    intro step code idx h st st' sym retpc hlen hcnts hsum hcode hblob hbs hcall hpc ha0 ha1 ha3 ht2 hret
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
        step_read_bit (retpc := SG_PV 62) (hblob.of_mem_eq (h' := h1) (fun _ => rfl)) h1_bs hrb rfl rfl (by decide)
      have hstep_lt : step < maxHlen := by simp only [List.length_cons] at hlen; omega
      have hcode_lt : code * 2 + bit < 2 ^ (step + 1) := by rw [Nat.pow_succ]; omega
      have hcode_64 : code * 2 + bit < 2 ^ 64 := by
        have : 2 ^ (step + 1) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have h2_a1 : h2.getReg .x11 = BitVec.ofNat 64 (code * 2 + bit) := by
        rw [h2_a1_raw]; change ((h.getReg .x11 <<< 1) ||| BitVec.ofNat 64 bit) = _
        rw [ha1]; exact sg_append_bit_nat hbit hcode_64
      have h2_a0 : h2.getReg .x10 = BitVec.ofNat 64 (SG_VM_DATA_BASE + tblOff + step) :=
        (h2_pres .x10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha0
      have h2_a3 : h2.getReg .x13 = BitVec.ofNat 64 (SG_VM_DATA_BASE + tblOff + idx) :=
        (h2_pres .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha3
      have h2_t2 : h2.getReg .x7 = retpc :=
        (h2_pres .x7 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ht2
      have h2_ra : h2.getReg .x1 = h.getReg .x1 :=
        h2_pres .x1 (by decide) (by decide) (by decide) (by decide) (by decide)
      have hpos_lt : tblOff + step < vmSgData.length := by omega
      have hcb_eq : cb = vmSgData[tblOff + step]'hpos_lt := by
        have h0 := congrArg (fun l => l[0]?) hcnts
        simp only [List.getElem?_cons_zero, List.getElem?_drop, Nat.add_zero, List.getElem?_take,
          if_pos hstep_lt, List.getElem?_eq_getElem hpos_lt, Option.some.injEq] at h0
        exact h0
      have hf_lbu : fetch emuSignImage h2 = some (.base (.LBU .x6 .x10 0#12)) := by
        rw [sgVm_fetch_word 62 0x00054303#32 (by decide) h2 h2_pc]; rfl
      have hv_lbu : accessValid (h2.getReg .x10 + signExtend12 0#12) 1 = true := by
        rw [h2_a0, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
        have heq : SG_VM_DATA_BASE + tblOff + step = SG_VM_DATA_BASE + (tblOff + step) := by omega
        rw [heq]; exact blob_addr_valid _ hpos_lt
      have st_lbu := sg_Steps_of_lbu hf_lbu hv_lbu
      set h3 := (h2.setReg .x6 ((h2.getByte (h2.getReg .x10 + signExtend12 0#12)).zeroExtend 64)).setPC (h2.pc + 4#64)
      have h3_pc : h3.pc = SG_PV 63 := by change h2.pc + 4#64 = SG_PV 63; rw [h2_pc]; decide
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
      have h3_t2 : h3.getReg .x7 = retpc := by
        simpa [h3, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h2_t2
      have h3_ra : h3.getReg .x1 = h.getReg .x1 := by
        simpa [h3, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h2_ra
      have h3_boot : SgBootRegsPreserved h h3 :=
        ⟨h2_pres .x2 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x8 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x9 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x16 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x21 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x22 (by decide) (by decide) (by decide) (by decide) (by decide),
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
          (Nat.pow_le_pow_right (by decide : 0 < 2) (show step + 1 ≤ 9 by omega))
        rw [vmSgData_len] at htbl_end
        simp only [BitVec.ult, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE]
        apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
      by_cases hhit : code * 2 + bit < cb.toNat
      · simp only [hhit, ↓reduceIte] at hcall
        have hord_lt : idx + (code * 2 + bit) < 256 := by
          simp only [sumBytes] at hsum; omega
        have h4_pc : h4.pc = SG_PV 67 := by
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
        have h5_pc : h5.pc = SG_PV 68 := rfl
        have hf_lb : fetch emuSignImage h5 = some (.base (.LB .x10 .x13 20#12)) := by
          rw [sgVm_fetch_word 68 0x01468503#32 (by decide) h5 h5_pc]; rfl
        cases ordOnly with
        | true =>
          simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hcall
          obtain ⟨rfl, rfl⟩ := hcall
          have hsym_pos_lt : tblOff + 20 + (idx + (code * 2 + bit)) < vmSgData.length := by
            have := hord_valid rfl; omega
          have haddr_sym : h5.getReg .x13 + signExtend12 20#12 =
              BitVec.ofNat 64 (SG_VM_DATA_BASE + (tblOff + 20 + (idx + (code * 2 + bit)))) := by
            rw [h5_a3, show signExtend12 20#12 = 20#64 from by decide]
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE]
            rw [vmSgData_len] at hsym_pos_lt; omega
          have hv_lb : accessValid (h5.getReg .x13 + signExtend12 20#12) 1 = true := by
            rw [haddr_sym]; exact blob_addr_valid _ hsym_pos_lt
          have st_lb := Steps.of_lb hf_lb hv_lb
          set h6 := (h5.setReg .x10 ((h5.getByte (h5.getReg .x13 + signExtend12 20#12)).signExtend 64)).setPC (h5.pc + 4#64)
          have h6_pc : h6.pc = SG_PV 69 := by change h5.pc + 4#64 = SG_PV 69; rw [h5_pc]; decide
          have st_ret := sgVmBlk b_sg_huff_ret (by decide) h6 h6_pc trivial
          set h7 := b_sg_huff_ret.res.toState h6
          refine ⟨h7, 1 + krb + 1 + 4 + 1 + 1 + 1, by simp only [List.length_cons]; omega,
            Steps.of_eq ((((((st_call.trans st_rb).trans st_lbu).trans st_cmp).trans st_hit).trans st_lb).trans st_ret)
              (by dsimp only [b_sg_huff_call.res, b_sg_huff_cmp.res, b_sg_huff_hit.res, b_sg_huff_ret.res])
              (by dsimp only [b_sg_huff_call.res, b_sg_huff_cmp.res, b_sg_huff_hit.res, b_sg_huff_ret.res]),
            ?_, ?_, ?_, hord_lt,
            { posLe := h2_bs.posLe, bsEq := h2_bs.bsEq, bufLt := h2_bs.bufLt, remLe := h2_bs.remLe,
              s2 := h2_bs.s2, s3 := h2_bs.s3, s4 := h2_bs.s4, a2 := h2_bs.a2 },
            h3_boot, h2_mem⟩
          · change (h6.getReg .x7 &&& 0xfffffffffffffffe#64) = retpc
            have h5_t2 : h5.getReg .x7 = retpc := h3_t2
            have h6_t2 : h6.getReg .x7 = retpc := by
              simpa [h6, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h5_t2
            rw [h6_t2]; exact hret
          · change h6.getReg .x1 = h.getReg .x1
            have h5_ra : h5.getReg .x1 = h.getReg .x1 := h3_ra
            simpa [h6, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h5_ra
          · simp only [↓reduceIte]
            change h6.getReg .x13 = _
            simpa [h6, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h5_a3
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hcall
          cases hgetsym : syms[idx + (code * 2 + bit)]? with
          | none => rw [hgetsym] at hcall; cases hcall
          | some sb =>
            rw [hgetsym] at hcall
            simp only [Bind.bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hcall
            obtain ⟨rfl, rfl⟩ := hcall
            obtain ⟨_, hsym_end, hsyms_def⟩ := hsym_eq rfl
            have hsym_idx_lt : idx + (code * 2 + bit) < syms.length := (List.getElem?_eq_some_iff.mp hgetsym).1
            have hsym_pos_lt : tblOff + 20 + (idx + (code * 2 + bit)) < vmSgData.length := by omega
            have hsb_eq : sb = vmSgData[tblOff + 20 + (idx + (code * 2 + bit))]'hsym_pos_lt := by
              have h1 := congrArg (fun l => l[idx + (code * 2 + bit)]?) hsyms_def
              rw [hgetsym, List.getElem?_take_of_lt hsym_idx_lt, List.getElem?_drop, List.getElem?_eq_getElem hsym_pos_lt] at h1
              exact Option.some.inj h1
            have haddr_sym : h5.getReg .x13 + signExtend12 20#12 =
                BitVec.ofNat 64 (SG_VM_DATA_BASE + (tblOff + 20 + (idx + (code * 2 + bit)))) := by
              rw [h5_a3, show signExtend12 20#12 = 20#64 from by decide]
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE]
              rw [vmSgData_len] at hsym_pos_lt; omega
            have hv_lb : accessValid (h5.getReg .x13 + signExtend12 20#12) 1 = true := by
              rw [haddr_sym]; exact blob_addr_valid _ hsym_pos_lt
            have st_lb := Steps.of_lb hf_lb hv_lb
            set h6 := (h5.setReg .x10 ((h5.getByte (h5.getReg .x13 + signExtend12 20#12)).signExtend 64)).setPC (h5.pc + 4#64)
            have h6_pc : h6.pc = SG_PV 69 := by change h5.pc + 4#64 = SG_PV 69; rw [h5_pc]; decide
            have h6_a0 : h6.getReg .x10 = (BitVec.ofNat 8 sb.toNat).signExtend 64 := by
              have hg : h6.getReg .x10 = (h5.getByte (h5.getReg .x13 + signExtend12 20#12)).signExtend 64 := by
                simp [h6, MachineState.getReg_setPC, MachineState.getReg_setReg_eq]
              rw [hg, haddr_sym]
              have hgetb : h5.getByte (BitVec.ofNat 64 (SG_VM_DATA_BASE + (tblOff + 20 + (idx + (code * 2 + bit))))) = sb := by
                rw [hsb_eq]; exact (hblob.of_mem_eq h2_mem) _ hsym_pos_lt
              rw [hgetb]; simp [BitVec.ofNat_toNat]
            have st_ret := sgVmBlk b_sg_huff_ret (by decide) h6 h6_pc trivial
            set h7 := b_sg_huff_ret.res.toState h6
            refine ⟨h7, 1 + krb + 1 + 4 + 1 + 1 + 1, by simp only [List.length_cons]; omega,
              Steps.of_eq ((((((st_call.trans st_rb).trans st_lbu).trans st_cmp).trans st_hit).trans st_lb).trans st_ret)
                (by dsimp only [b_sg_huff_call.res, b_sg_huff_cmp.res, b_sg_huff_hit.res, b_sg_huff_ret.res])
                (by dsimp only [b_sg_huff_call.res, b_sg_huff_cmp.res, b_sg_huff_hit.res, b_sg_huff_ret.res]),
              ?_, ?_, ?_, sb.isLt,
              { posLe := h2_bs.posLe, bsEq := h2_bs.bsEq, bufLt := h2_bs.bufLt, remLe := h2_bs.remLe,
                s2 := h2_bs.s2, s3 := h2_bs.s3, s4 := h2_bs.s4, a2 := h2_bs.a2 },
              h3_boot, h2_mem⟩
            · change (h6.getReg .x7 &&& 0xfffffffffffffffe#64) = retpc
              have h5_t2 : h5.getReg .x7 = retpc := h3_t2
              have h6_t2 : h6.getReg .x7 = retpc := by
                simpa [h6, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h5_t2
              rw [h6_t2]; exact hret
            · change h6.getReg .x1 = h.getReg .x1
              have h5_ra : h5.getReg .x1 = h.getReg .x1 := h3_ra
              simpa [h6, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h5_ra
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact h6_a0
      · simp only [hhit, ↓reduceIte] at hcall
        have h4_pc : h4.pc = SG_PV 61 := by
          simp only [h4, Result.toState_pc, b_sg_huff_cmp.res, E.eval, BinOp.eval, CmpOp.eval]
          simp only [h3_a1, h3_a3, h3_t1, hult_eq, hhit]; decide
        let h5 := h4
        have h5_a1 : h5.getReg .x11 = BitVec.ofNat 64 (code * 2 + bit - cb.toNat) := by
          change h3.getReg .x11 - h3.getReg .x6 = _
          rw [h3_a1, h3_t1]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt hcode_64, Nat.mod_eq_of_lt (by omega : cb.toNat < 2 ^ 64)]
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
        have hrest_eq : rest = ((vmSgData.drop tblOff).take maxHlen).drop (step + 1) := by
          have hdrop_succ : ∀ (l : List Byte) (n : Nat), l.drop (n + 1) = (l.drop n).tail := by
            intro l n; induction n generalizing l with
            | zero => cases l <;> rfl
            | succ n ih => cases l with | nil => rfl | cons _ t => exact ih t
          rw [hdrop_succ, ← hcnts]; rfl
        have h5_bs : SgBitStAt h5 st1 :=
          { posLe := h2_bs.posLe, bsEq := h2_bs.bsEq, bufLt := h2_bs.bufLt, remLe := h2_bs.remLe,
            s2 := h2_bs.s2, s3 := h2_bs.s3, s4 := h2_bs.s4, a2 := h2_bs.a2 }
        obtain ⟨h6, ktail, hktail, st_tail, h6_pc, h6_ra, h6_res, hsym_lt, h6_bs, h6_boot, h6_mem⟩ :=
          ih (step + 1) (code * 2 + bit - cb.toNat) (idx + cb.toNat)
            (by simp only [List.length_cons] at hlen; omega) hrest_eq
            (by simp only [sumBytes] at hsum; omega) (by omega)
            (hblob.of_mem_eq (h' := h5) h2_mem) h5_bs hcall h4_pc h5_a0 h5_a1 h5_a3 h3_t2 hret
        exact ⟨h6, 1 + krb + 1 + 4 + ktail, by simp only [List.length_cons]; omega,
          Steps.of_eq ((((st_call.trans st_rb).trans st_lbu).trans st_cmp).trans st_tail)
            (by dsimp only [b_sg_huff_call.res, b_sg_huff_cmp.res])
            (by dsimp only [b_sg_huff_call.res, b_sg_huff_cmp.res]),
          h6_pc, h6_ra.trans h3_ra, h6_res, hsym_lt, h6_bs,
          h3_boot.trans h6_boot, fun a => (h6_mem a).trans (h2_mem a)⟩

theorem step_huff_dec (ordOnly : Bool) (tblOff maxHlen : Nat) (syms : List Byte)
    (hmax : maxHlen ≤ 9)
    (htbl_end : tblOff + maxHlen ≤ vmSgData.length)
    (hsum : sumBytes ((vmSgData.drop tblOff).take maxHlen) ≤ 256)
    (hord_valid : ordOnly = true → tblOff + 20 + 256 ≤ vmSgData.length)
    (hsym_eq : ordOnly = false → tblOff + 20 + syms.length ≤ vmSgData.length ∧
      syms = (vmSgData.drop (tblOff + 20)).take syms.length)
    {h : MachineState} {st st' : SgBitSt} {sym : Nat} {retpc : Word}
    (hblob : SgBlobAt h) (hbs : SgBitStAt h st)
    (hcall : sgHuffDecAux ordOnly syms ((vmSgData.drop tblOff).take maxHlen) 0 0 st = some (sym, st'))
    (hpc : h.pc = SG_PC_HUFF_DEC)
    (ha0 : h.getReg .x10 = BitVec.ofNat 64 (SG_VM_DATA_BASE + tblOff))
    (ht2 : h.getReg .x7 = retpc)
    (hret : (retpc &&& 0xfffffffffffffffe#64) = retpc) :
    ∃ h' steps, steps ≤ 16 * maxHlen + 5 ∧ Steps emuSignImage h steps steps h' ∧
      h'.pc = retpc ∧
      h'.getReg .x1 = h.getReg .x1 ∧
      (if ordOnly then h'.getReg .x13 = BitVec.ofNat 64 (SG_VM_DATA_BASE + tblOff + sym)
       else h'.getReg .x10 = (BitVec.ofNat 8 sym).signExtend 64) ∧
      sym < 256 ∧
      SgBitStAt h' st' ∧ SgBootRegsPreserved h h' ∧ (∀ a, h'.getMem a = h.getMem a) := by
  have st_init := sgVmBlk b_sg_huff_init (by decide) h hpc trivial
  set h1 := b_sg_huff_init.res.toState h
  have hcnts_len : ((vmSgData.drop tblOff).take maxHlen).length = maxHlen := by
    simp only [List.length_take, List.length_drop]; omega
  have h1_bs : SgBitStAt h1 st :=
    { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := hbs.bufLt, remLe := hbs.remLe,
      s2 := hbs.s2, s3 := hbs.s3, s4 := hbs.s4, a2 := hbs.a2 }
  have h1_a0 : h1.getReg .x10 = BitVec.ofNat 64 (SG_VM_DATA_BASE + tblOff + 0) := by
    change h.getReg .x10 = _; rw [ha0]; simp
  have h1_a3 : h1.getReg .x13 = BitVec.ofNat 64 (SG_VM_DATA_BASE + tblOff + 0) := by
    have : h1.getReg .x13 = h.getReg .x10 := rfl
    rw [this, ha0]; simp
  obtain ⟨h2, ktail, hktail, st_tail, h2_pc, h2_ra, h2_res, hsym_lt, h2_bs, h2_boot, h2_mem⟩ :=
    step_huff_dec_aux ordOnly tblOff maxHlen 20 syms hmax htbl_end hord_valid
      (fun hf => ⟨rfl, hsym_eq hf⟩)
      ((vmSgData.drop tblOff).take maxHlen) 0 0 0
      (by omega) rfl (by omega) (by decide)
      (hblob.of_mem_eq (h' := h1) (fun _ => rfl)) h1_bs hcall rfl h1_a0 rfl h1_a3 ht2 hret
  exact ⟨h2, 2 + ktail, by rw [hcnts_len] at hktail; omega,
    Steps.of_eq (st_init.trans st_tail) (by dsimp only [b_sg_huff_init.res]) (by dsimp only [b_sg_huff_init.res]),
    h2_pc, h2_ra, h2_res, hsym_lt, h2_bs, h2_boot, h2_mem⟩

private theorem sumBytes_tTag : sumBytes ((vmSgData.drop SG_OFF_T_TAG).take SG_MAX_HLEN_TAG) ≤ 256 := by decide +kernel
private theorem sumBytes_tReg : sumBytes ((vmSgData.drop SG_OFF_T_REG).take SG_MAX_HLEN_REG) ≤ 32 := by decide +kernel
private theorem sumBytes_tImm : sumBytes ((vmSgData.drop SG_OFF_T_IMM).take SG_MAX_HLEN_IMM) ≤ 256 := by decide +kernel
theorem sgTImm_no_128 : ∀ b ∈ sgTImmSyms, b.toNat ≠ 128 := by decide +kernel
theorem sgTImm_wide_le16 : ∀ b ∈ sgTImmSyms, b.toNat < 161 → b.toNat ≤ 148 := by decide +kernel

private theorem sgHuffDecOrd_lt : ∀ (cnts : List Byte) (code idx : Nat) (st st' : SgBitSt) (sym : Nat),
    sgHuffDecAux true [] cnts code idx st = some (sym, st') →
    sym < idx + sumBytes cnts := by
  intro cnts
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
      · rename_i hlt; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; simp only [sumBytes]; omega
      · have := ih _ _ _ _ _ h; simp only [sumBytes]; omega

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

/-! ### 3b. MTF-32 table init & `mtf_reg` (`SG_PV 49 .. SG_PV 58`) -/

private theorem mtf_byte_valid (a : Nat) (hlo : 0xfd7fe0 ≤ a) (hhi : a ≤ 0xfd8000) :
    accessValid (BitVec.ofNat 64 a) 1 = true := by
  apply accessValid_of_nat _ 1 _ (by omega)
  simp only [MEMORY_BYTES, BitVec.toNat_ofNat]; omega

private theorem mtf_align_in_range (a : Nat) (hlo : 0xfd7fe0 ≤ a) (hhi : a < 0xfd8000) :
    0xfd7fe0 ≤ (alignToDword (BitVec.ofNat 64 a)).toNat ∧
    (alignToDword (BitVec.ofNat 64 a)).toNat < 0xfd8000 := by
  have h1 := alignToDword_toNat (BitVec.ofNat 64 a)
  simp only [BitVec.toNat_ofNat] at h1; omega

private theorem step_mtf_init :
    ∀ n k (_hn : 0 < n) (_hk : k + n = 32) {h : MachineState},
      h.pc = SG_PV 5 →
      h.getReg .x5 = BitVec.ofNat 64 (8 * k) →
      h.getReg .x6 = BitVec.ofNat 64 (0xfd7fe0 + k) →
      h.getReg .x9 = 0xfd8000#64 →
      ∃ h', Steps emuSignImage h (4 * n) (4 * n) h' ∧
        h'.pc = SG_PV 9 ∧
        (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → h'.getReg r = h.getReg r) ∧
        (∀ i < 32, h'.getByte (BitVec.ofNat 64 (0xfd7fe0 + i)) =
          if k ≤ i then BitVec.ofNat 8 (8 * i) else h.getByte (BitVec.ofNat 64 (0xfd7fe0 + i))) ∧
        (∀ a : Word, (a.toNat < 0xfd7fe0 ∨ 0xfd8000 ≤ a.toNat) → h'.getMem a = h.getMem a) := by
  intro n
  induction n with
  | zero => intro _ hn; omega
  | succ n ih =>
    intro k _ hk h hpc ht0 ht1 hs1
    have hf_sb : fetch emuSignImage h = some (.base (.SB .x6 .x5 0#12)) := by
      rw [sgVm_fetch_word 5 0x00530023#32 (by decide) h hpc]; rfl
    have haddr5 : h.getReg .x6 + signExtend12 0#12 = BitVec.ofNat 64 (0xfd7fe0 + k) := by
      rw [ht1, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have hv : accessValid (h.getReg .x6 + signExtend12 0#12) 1 = true := by
      rw [haddr5]; exact mtf_byte_valid _ (by omega) (by omega)
    have st_sb := Steps.of_sb hf_sb hv
    set h0s := (h.setByte (h.getReg .x6 + signExtend12 0#12) ((h.getReg .x5).truncate 8)).setPC (h.pc + 4#64)
    have h0s_pc : h0s.pc = SG_PV 6 := by change h.pc + 4#64 = SG_PV 6; rw [hpc]; decide
    have st1 := sgVmBlk b_sg_mtf_init (by decide) h0s h0s_pc trivial
    set h1 := b_sg_mtf_init.res.toState h0s
    have h1_t0 : h1.getReg .x5 = BitVec.ofNat 64 (8 * (k + 1)) := by
      change h.getReg .x5 + 8#64 = _; rw [ht0]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h1_t1 : h1.getReg .x6 = BitVec.ofNat 64 (0xfd7fe0 + (k + 1)) := by
      change h.getReg .x6 + 1#64 = _; rw [ht1]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h1_reg : ∀ r : Reg, r ≠ .x5 → r ≠ .x6 → h1.getReg r = h.getReg r := fun r h5 h6 => by
      cases r <;> first | exact absurd rfl h5 | exact absurd rfl h6 | rfl
    have h1_mem : ∀ a, h1.getMem a =
        if a = alignToDword (BitVec.ofNat 64 (0xfd7fe0 + k)) then
          replaceByte (h.getMem (alignToDword (BitVec.ofNat 64 (0xfd7fe0 + k))))
            ((BitVec.ofNat 64 (0xfd7fe0 + k)).toNat % 8) (BitVec.ofNat 8 (8 * k))
        else h.getMem a := by
      intro a
      change (h.setByte (h.getReg .x6 + signExtend12 0#12) ((h.getReg .x5).truncate 8)).getMem a = _
      rw [setByte_getMem, haddr5, ht0]
      have htr : (BitVec.ofNat 64 (8 * k)).truncate 8 = BitVec.ofNat 8 (8 * k) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [htr]
    have h1_out : ∀ a : Word, (a.toNat < 0xfd7fe0 ∨ 0xfd8000 ≤ a.toNat) → h1.getMem a = h.getMem a := by
      intro a ha; rw [h1_mem]
      have hrng := mtf_align_in_range (0xfd7fe0 + k) (by omega) (by omega)
      rw [if_neg (fun heq => by rw [heq] at ha; omega)]
    have h1_byte : ∀ b : Word, h1.getByte b =
        if b = BitVec.ofNat 64 (0xfd7fe0 + k) then BitVec.ofNat 8 (8 * k) else h.getByte b := fun b => by
      unfold MachineState.getByte; rw [h1_mem]; exact getByte_after_sb h _ b _
    by_cases hn0 : n = 0
    · subst hn0
      have h1_pc : h1.pc = SG_PV 9 := by
        simp only [h1, Result.toState_pc, b_sg_mtf_init.res, E.eval, BinOp.eval, CmpOp.eval]
        have h0s_s1 : h0s.getReg .x9 = 0xfd8000#64 := hs1
        have h0s_t1' : h0s.getReg .x6 + 1#64 = BitVec.ofNat 64 (0xfd7fe0 + (k + 1)) := h1_t1
        simp only [h0s_t1', show k + 1 = 32 by omega, h0s_s1]; decide
      refine ⟨h1, Steps.of_eq (st_sb.trans st1) (by dsimp only [b_sg_mtf_init.res]) (by dsimp only [b_sg_mtf_init.res]),
        h1_pc, h1_reg, fun i hi => ?_, h1_out⟩
      rw [h1_byte]
      by_cases hki : k ≤ i
      · have hik : i = k := by omega
        subst hik; rw [if_pos rfl, if_pos (le_refl _)]
      · have hne : BitVec.ofNat 64 (0xfd7fe0 + i) ≠ BitVec.ofNat 64 (0xfd7fe0 + k) := by
          intro heq; have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at this; omega
        rw [if_neg hne, if_neg hki]
    · have hult : BitVec.ult (BitVec.ofNat 64 (0xfd7fe0 + (k + 1))) 0xfd8000#64 = true := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
      have h1_pc : h1.pc = SG_PV 5 := by
        simp only [h1, Result.toState_pc, b_sg_mtf_init.res, E.eval, BinOp.eval, CmpOp.eval]
        have h0s_s1 : h0s.getReg .x9 = 0xfd8000#64 := hs1
        have h0s_t1' : h0s.getReg .x6 + 1#64 = BitVec.ofNat 64 (0xfd7fe0 + (k + 1)) := h1_t1
        simp only [h0s_t1', h0s_s1, hult]; decide
      obtain ⟨h2, st2, h2_pc, h2_reg, h2_bytes, h2_out⟩ :=
        ih (k + 1) (by omega) (by omega) h1_pc h1_t0 h1_t1 ((h1_reg .x9 (by decide) (by decide)).trans hs1)
      refine ⟨h2, Steps.of_eq ((st_sb.trans st1).trans st2) (by dsimp only [b_sg_mtf_init.res]; omega) (by dsimp only [b_sg_mtf_init.res]; omega),
        h2_pc, fun r h5 h6 => (h2_reg r h5 h6).trans (h1_reg r h5 h6), fun i hi => ?_,
        fun a ha => (h2_out a ha).trans (h1_out a ha)⟩
      rw [h2_bytes i hi]
      by_cases hk1 : k + 1 ≤ i
      · rw [if_pos hk1, if_pos (by omega)]
      · rw [if_neg hk1, h1_byte]
        by_cases hki : k ≤ i
        · have hik : i = k := by omega
          subst hik; rw [if_pos rfl, if_pos (le_refl _)]
        · have hne : BitVec.ofNat 64 (0xfd7fe0 + i) ≠ BitVec.ofNat 64 (0xfd7fe0 + k) := by
            intro heq; have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at this; omega
          rw [if_neg hne, if_neg hki]

private theorem sgInitMtf_eq : ∀ i < 32, sgInitMtf.getD i 0 = 8 * (31 - i) := by decide +kernel

private theorem sgMtfMove_spec (mtf : List Nat) (rk : Nat) (hlen : mtf.length = 32) (hrk : rk < 32) :
    (sgMtfMove mtf rk).1 = mtf.getD rk 0 ∧
    (sgMtfMove mtf rk).2.length = 32 ∧
    ∀ i < 32, (sgMtfMove mtf rk).2.getD i 0 =
      if i = 0 then mtf.getD rk 0
      else if i ≤ rk then mtf.getD (i - 1) 0
      else mtf.getD i 0 := by
  unfold sgMtfMove
  refine ⟨rfl, ?_, fun i hi => ?_⟩
  · simp [List.length_cons, List.length_append, List.length_take, List.length_drop, hlen]; omega
  · cases i with
    | zero => simp
    | succ j =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, List.getD_eq_getElem?_getD]
      by_cases hle : j + 1 ≤ rk
      · rw [if_pos hle, List.getElem?_append_left (by simp [List.length_cons, List.length_take, hlen]; omega),
            List.getElem?_cons_succ, List.getElem?_take_of_lt (by omega), show j + 1 - 1 = j by omega]
      · rw [if_neg hle, List.getElem?_append_right (by simp [List.length_cons, List.length_take, hlen]; omega),
            List.getElem?_drop]
        have hlen_t : (mtf[rk]?.getD 0 :: mtf.take rk).length = rk + 1 := by simp [List.length_cons, List.length_take, hlen]; omega
        rw [hlen_t, show rk + 1 + (j + 1 - (rk + 1)) = j + 1 by omega]

private theorem step_mtf_shift :
    ∀ n (_hn : 0 < n) (_hnlt : n < 32) {h : MachineState},
      h.pc = SG_PV 53 →
      h.getReg .x5 = BitVec.ofNat 64 (0xfd8000 - n) →
      h.getReg .x9 = 0xfd8000#64 →
      ∃ h', Steps emuSignImage h (4 * n) (4 * n) h' ∧
        h'.pc = SG_PV 57 ∧
        (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → h'.getReg r = h.getReg r) ∧
        (∀ i < 32, h'.getByte (BitVec.ofNat 64 (0xfd7fff - i)) =
          if 1 ≤ i ∧ i ≤ n then h.getByte (BitVec.ofNat 64 (0xfd7fff - (i - 1)))
          else h.getByte (BitVec.ofNat 64 (0xfd7fff - i))) ∧
        (∀ a : Word, (a.toNat < 0xfd7fe0 ∨ 0xfd8000 ≤ a.toNat) → h'.getMem a = h.getMem a) := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ m ih =>
    intro _ hnlt h hpc ht0 hs1
    have hf_lbu : fetch emuSignImage h = some (.base (.LBU .x6 .x5 0#12)) := by
      rw [sgVm_fetch_word 53 0x0002c303#32 (by decide) h hpc]; rfl
    have hv_rd : accessValid (h.getReg .x5 + signExtend12 0#12) 1 = true := by
      rw [ht0, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact mtf_byte_valid _ (by omega) (by omega)
    have st_lbu := sg_Steps_of_lbu hf_lbu hv_rd
    set h1 := (h.setReg .x6 ((h.getByte (h.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (h.pc + 4#64)
    have h1_pc : h1.pc = SG_PV 54 := by change h.pc + 4#64 = SG_PV 54; rw [hpc]; decide
    have h1_t0 : h1.getReg .x5 = BitVec.ofNat 64 (0xfd8000 - (m + 1)) := by
      simpa [h1, MachineState.setPC, MachineState.setReg, MachineState.getReg] using ht0
    have h1_s1 : h1.getReg .x9 = 0xfd8000#64 := by
      simpa [h1, MachineState.setPC, MachineState.setReg, MachineState.getReg] using hs1
    have h1_t1 : (h1.getReg .x6).truncate 8 = h.getByte (BitVec.ofNat 64 (0xfd7fff - m)) := by
      have hg : h1.getReg .x6 = (h.getByte (h.getReg .x5 + signExtend12 0#12)).zeroExtend 64 := by
        simp [h1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq]
      rw [hg, ht0, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero,
          show 0xfd8000 - (m + 1) = 0xfd7fff - m by omega]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    have hdst_eq : h1.getReg .x5 + signExtend12 0xfff#12 = BitVec.ofNat 64 (0xfd7fff - (m + 1)) := by
      rw [h1_t0, show signExtend12 0xfff#12 = 0xffffffffffffffff#64 from by decide,
          show 0xfd8000 - (m + 1) = (0xfd7fff - (m + 1)) + 1 by omega, bv_succ_add_neg1]
    have hf_sb : fetch emuSignImage h1 = some (.base (.SB .x5 .x6 0xfff#12)) := by
      rw [sgVm_fetch_word 54 0xfe628fa3#32 (by decide) h1 h1_pc]; rfl
    have hv_sb : accessValid (h1.getReg .x5 + signExtend12 0xfff#12) 1 = true := by
      rw [hdst_eq]; exact mtf_byte_valid _ (by omega) (by omega)
    have st_sb := Steps.of_sb hf_sb hv_sb
    set h1s := (h1.setByte (h1.getReg .x5 + signExtend12 0xfff#12) ((h1.getReg .x6).truncate 8)).setPC (h1.pc + 4#64)
    have h1s_pc : h1s.pc = SG_PV 55 := by change h1.pc + 4#64 = SG_PV 55; rw [h1_pc]; decide
    have st_st := sgVmBlk b_sg_mtf_sh_st (by decide) h1s h1s_pc trivial
    set h2 := b_sg_mtf_sh_st.res.toState h1s
    have h2_t0 : h2.getReg .x5 = BitVec.ofNat 64 (0xfd8000 - m) := by
      change h1.getReg .x5 + 1#64 = _; rw [h1_t0]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h2_reg : ∀ r : Reg, r ≠ .x5 → r ≠ .x6 → h2.getReg r = h.getReg r := fun r h5 h6 => by
      have hr21 : h2.getReg r = h1.getReg r := by cases r <;> first | exact absurd rfl h5 | rfl
      rw [hr21]; simp [h1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h6)]
    have h2_mem : ∀ a, h2.getMem a =
        if a = alignToDword (BitVec.ofNat 64 (0xfd7fff - (m + 1))) then
          replaceByte (h.getMem (alignToDword (BitVec.ofNat 64 (0xfd7fff - (m + 1)))))
            ((BitVec.ofNat 64 (0xfd7fff - (m + 1))).toNat % 8) (h.getByte (BitVec.ofNat 64 (0xfd7fff - m)))
        else h.getMem a := by
      intro a
      change (h1.setByte (h1.getReg .x5 + signExtend12 0xfff#12) ((h1.getReg .x6).truncate 8)).getMem a = _
      rw [setByte_getMem, hdst_eq, h1_t1]; rfl
    have h2_out : ∀ a : Word, (a.toNat < 0xfd7fe0 ∨ 0xfd8000 ≤ a.toNat) → h2.getMem a = h.getMem a := by
      intro a ha; rw [h2_mem]
      have hrng := mtf_align_in_range (0xfd7fff - (m + 1)) (by omega) (by omega)
      rw [if_neg (fun heq => by rw [heq] at ha; omega)]
    have h2_byte : ∀ b : Word, h2.getByte b =
        if b = BitVec.ofNat 64 (0xfd7fff - (m + 1)) then h.getByte (BitVec.ofNat 64 (0xfd7fff - m))
        else h.getByte b := fun b => by
      unfold MachineState.getByte; rw [h2_mem]; exact getByte_after_sb h _ b _
    by_cases hm0 : m = 0
    · subst hm0
      have h2_pc : h2.pc = SG_PV 57 := by
        simp only [h2, Result.toState_pc, b_sg_mtf_sh_st.res, E.eval, BinOp.eval, CmpOp.eval]
        have h1s_s1 : h1s.getReg .x9 = 0xfd8000#64 := h1_s1
        have h1s_t0' : h1s.getReg .x5 + 1#64 = 0xfd8000#64 := h2_t0
        simp only [h1s_t0', h1s_s1]; decide
      refine ⟨h2, Steps.of_eq ((st_lbu.trans st_sb).trans st_st) (by dsimp only [b_sg_mtf_sh_st.res]) (by dsimp only [b_sg_mtf_sh_st.res]),
        h2_pc, h2_reg, fun i hi => ?_, h2_out⟩
      rw [h2_byte]
      by_cases hi1 : i = 1
      · subst hi1; rw [if_pos rfl, if_pos ⟨by omega, by omega⟩]
      · have hne : BitVec.ofNat 64 (0xfd7fff - i) ≠ BitVec.ofNat 64 (0xfd7fff - 1) := by
          intro heq; have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at this; omega
        rw [if_neg hne, if_neg (by omega)]
    · have hult : BitVec.ult (BitVec.ofNat 64 (0xfd8000 - m)) 0xfd8000#64 = true := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
      have h2_pc : h2.pc = SG_PV 53 := by
        simp only [h2, Result.toState_pc, b_sg_mtf_sh_st.res, E.eval, BinOp.eval, CmpOp.eval]
        have h1s_s1 : h1s.getReg .x9 = 0xfd8000#64 := h1_s1
        have h1s_t0' : h1s.getReg .x5 + 1#64 = BitVec.ofNat 64 (0xfd8000 - m) := h2_t0
        simp only [h1s_t0', h1s_s1, hult]; decide
      obtain ⟨h3, st3, h3_pc, h3_reg, h3_bytes, h3_out⟩ :=
        ih (by omega) (by omega) h2_pc h2_t0 ((h2_reg .x9 (by decide) (by decide)).trans hs1)
      refine ⟨h3, Steps.of_eq (((st_lbu.trans st_sb).trans st_st).trans st3) (by dsimp only [b_sg_mtf_sh_st.res]; omega) (by dsimp only [b_sg_mtf_sh_st.res]; omega),
        h3_pc, fun r h5 h6 => (h3_reg r h5 h6).trans (h2_reg r h5 h6), fun i hi => ?_,
        fun a ha => (h3_out a ha).trans (h2_out a ha)⟩
      rw [h3_bytes i hi]
      by_cases h1m : 1 ≤ i ∧ i ≤ m
      · rw [if_pos h1m, if_pos (by omega), h2_byte]
        have hne : BitVec.ofNat 64 (0xfd7fff - (i - 1)) ≠ BitVec.ofNat 64 (0xfd7fff - (m + 1)) := by
          intro heq; have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at this; omega
        rw [if_neg hne]
      · rw [if_neg h1m, h2_byte]
        by_cases him1 : i = m + 1
        · subst him1; rw [if_pos rfl, if_pos ⟨by omega, by omega⟩]; simp
        · have hne : BitVec.ofNat 64 (0xfd7fff - i) ≠ BitVec.ofNat 64 (0xfd7fff - (m + 1)) := by
            intro heq; have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at this; omega
          rw [if_neg hne, if_neg (by omega)]

theorem step_mtf_reg {h : MachineState} {mtf mtf' : List Nat} {st st' : SgBitSt} {val : Nat} {retpc : Word}
    (hblob : SgBlobAt h) (hbs : SgBitStAt h st) (hmtf : SgMtfAt h mtf)
    (hcall : sgRegDecode sgTRegCnts mtf st = some (val, mtf', st'))
    (hpc : h.pc = SG_PC_MTF_REG)
    (hsp : h.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE)
    (hs1 : h.getReg .x9 = 0xfd8000#64)
    (hs6 : h.getReg .x22 = BitVec.ofNat 64 (0xfd8000 + SG_VM_DATA_BASE))
    (hra : h.getReg .x1 = retpc)
    (hret : (retpc &&& 0xfffffffffffffffe#64) = retpc) :
    ∃ h' steps, steps ≤ 263 ∧ Steps emuSignImage h steps steps h' ∧
      h'.pc = retpc ∧
      (h'.getReg .x14).truncate 8 = BitVec.ofNat 8 val ∧
      val < 256 ∧
      SgBitStAt h' st' ∧ SgMtfAt h' mtf' ∧ SgBootRegsPreserved h h' ∧
      (∀ a : Word, (a.toNat < 0xfd7fe0 ∨ 0xfd8000 ≤ a.toNat) → h'.getMem a = h.getMem a) := by
  unfold sgRegDecode at hcall
  cases hd : sgHuffDecOrd sgTRegCnts st with
  | none => rw [hd] at hcall; cases hcall
  | some p =>
    rcases p with ⟨rk, st1⟩
    rw [hd] at hcall; simp only [Bind.bind, Option.bind_some, Pure.pure, Option.some.injEq, Prod.mk.injEq] at hcall
    obtain ⟨rfl, rfl, rfl⟩ := hcall
    have hrk_lt : rk < 32 := by
      have hlt := sgHuffDecOrd_lt sgTRegCnts 0 0 st st1 rk hd
      have hsum := sumBytes_tReg
      unfold sgTRegCnts at hlt; omega
    have hspec := sgMtfMove_spec mtf rk hmtf.1 hrk_lt
    have hval_lt : mtf.getD rk 0 < 256 := (hmtf.2 rk hrk_lt).1
    have st_mc := sgVmBlk b_sg_mtf_call (by decide) h hpc trivial
    set h1 := b_sg_mtf_call.res.toState h
    have h1_reg : ∀ r : Reg, r ≠ .x10 → r ≠ .x7 → h1.getReg r = h.getReg r := fun r h10 h7 =>
      SymState.regsPreserved (clob := [.x7, .x10]) (st := b_sg_mtf_call.res.st) rfl h _ r (by simp [h10, h7])
    have h1_mem : ∀ a, h1.getMem a = h.getMem a := fun _ => rfl
    have h1_pc : h1.pc = SG_PC_HUFF_DEC := rfl
    have h1_t2 : h1.getReg .x7 = SG_PV 51 := rfl
    have h1_a0 : h1.getReg .x10 = BitVec.ofNat 64 (SG_VM_DATA_BASE + SG_OFF_T_REG) := by
      have h10 : h1.getReg .x10 = h.getReg .x2 := by
        simp only [h1, Result.toState_getReg, b_sg_mtf_call.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]
      rw [h10, hsp]; simp [SG_OFF_T_REG]
    have h1_bs : SgBitStAt h1 st :=
      { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := hbs.bufLt, remLe := hbs.remLe,
        s2 := (h1_reg .x18 (by decide) (by decide)).trans hbs.s2,
        s3 := (h1_reg .x19 (by decide) (by decide)).trans hbs.s3,
        s4 := (h1_reg .x20 (by decide) (by decide)).trans hbs.s4,
        a2 := (h1_reg .x12 (by decide) (by decide)).trans hbs.a2 }
    clear_value h1
    obtain ⟨h2, kd, hkd, st_hd, h2_pc, h2_ra, h2_a3, _, h2_bs, h2_boot, h2_mem⟩ :=
      step_huff_dec true SG_OFF_T_REG SG_MAX_HLEN_REG [] (by decide) (by rw [vmSgData_len]; decide)
        (Nat.le_trans sumBytes_tReg (by decide)) (fun _ => by rw [vmSgData_len]; decide) (fun h => by cases h)
        (retpc := SG_PV 51) (hblob.of_mem_eq h1_mem) h1_bs hd h1_pc h1_a0 h1_t2 (by decide)
    simp only [↓reduceIte] at h2_a3
    have st_sub := sgVmBlk b_sg_mtf_sub (by decide) h2 h2_pc trivial
    set h3 := b_sg_mtf_sub.res.toState h2
    have h3_reg : ∀ r : Reg, r ≠ .x5 → h3.getReg r = h2.getReg r := fun r h5 =>
      SymState.regsPreserved (clob := [.x5]) (st := b_sg_mtf_sub.res.st) rfl h2 _ r (by simp [h5])
    have h3_mem : ∀ a, h3.getMem a = h2.getMem a := fun _ => rfl
    have h3_pc : h3.pc = SG_PV 52 := rfl
    have h3_t0 : h3.getReg .x5 = BitVec.ofNat 64 (0xfd8000 - rk) := by
      have h3r : h3.getReg .x5 = h2.getReg .x22 - h2.getReg .x13 := by
        simp only [h3, Result.toState_getReg, b_sg_mtf_sub.res, RegFile.get, E.eval, BinOp.eval]
      rw [h3r, h2_boot.2.2.2.2.2.1, h1_reg .x22 (by decide) (by decide), hs6, h2_a3]
      have hsub : BitVec.ofNat 64 (0xfd8000 - rk) + BitVec.ofNat 64 (SG_VM_DATA_BASE + SG_OFF_T_REG + rk) =
          BitVec.ofNat 64 (0xfd8000 + SG_VM_DATA_BASE) := by
        rw [← BitVec.ofNat_add]; congr 1; simp only [SG_VM_DATA_BASE, SG_OFF_T_REG]; omega
      rw [← hsub, BitVec.add_sub_cancel]
    clear_value h3
    have h3_s1 : h3.getReg .x9 = 0xfd8000#64 :=
      (h3_reg .x9 (by decide)).trans ((h2_boot.2.2.1).trans ((h1_reg .x9 (by decide) (by decide)).trans hs1))
    have h3_ra : h3.getReg .x1 = retpc :=
      (h3_reg .x1 (by decide)).trans (h2_ra.trans ((h1_reg .x1 (by decide) (by decide)).trans hra))
    have h3_mem_h : ∀ a, h3.getMem a = h.getMem a := fun a => (h3_mem a).trans ((h2_mem a).trans (h1_mem a))
    have h3_mtf : SgMtfAt h3 mtf := hmtf.of_mem_eq h3_mem_h
    have hf_lbu52 : fetch emuSignImage h3 = some (.base (.LBU .x14 .x5 0xfff#12)) := by
      rw [sgVm_fetch_word 52 0xfff2c703#32 (by decide) h3 h3_pc]; rfl
    have haddr52 : h3.getReg .x5 + signExtend12 0xfff#12 = BitVec.ofNat 64 (0xfd7fff - rk) := by
      rw [h3_t0, show signExtend12 0xfff#12 = 0xffffffffffffffff#64 from by decide,
          show 0xfd8000 - rk = (0xfd7fff - rk) + 1 by omega, bv_succ_add_neg1]
    have hv52 : accessValid (h3.getReg .x5 + signExtend12 0xfff#12) 1 = true := by
      rw [haddr52]; exact mtf_byte_valid _ (by omega) (by omega)
    have st_lbu52 := sg_Steps_of_lbu hf_lbu52 hv52
    set h4 := (h3.setReg .x14 ((h3.getByte (h3.getReg .x5 + signExtend12 0xfff#12)).zeroExtend 64)).setPC (h3.pc + 4#64)
    have h4_pc : h4.pc = SG_PV 53 := by
      change h3.pc + 4#64 = SG_PV 53; rw [h3_pc]; decide
    have h4_reg : ∀ r : Reg, r ≠ .x14 → h4.getReg r = h3.getReg r := fun r h14 => by
      simp only [h4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h14)]
    have h4_mem_h3 : ∀ a, h4.getMem a = h3.getMem a := fun a => by
      simp only [h4, MachineState.getMem_setPC, MachineState.getMem_setReg]
    have h4_a4 : (h4.getReg .x14).truncate 8 = BitVec.ofNat 8 (mtf.getD rk 0) := by
      have hg : h4.getReg .x14 = (h3.getByte (h3.getReg .x5 + signExtend12 0xfff#12)).zeroExtend 64 := by
        simp only [h4, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x14 ≠ Reg.x0)]
      rw [hg, haddr52, (h3_mtf.2 rk hrk_lt).2]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    clear_value h4
    have h4_t0 : h4.getReg .x5 = BitVec.ofNat 64 (0xfd8000 - rk) := (h4_reg .x5 (by decide)).trans h3_t0
    have h4_s1 : h4.getReg .x9 = 0xfd8000#64 := (h4_reg .x9 (by decide)).trans h3_s1
    have h4_ra : h4.getReg .x1 = retpc := (h4_reg .x1 (by decide)).trans h3_ra
    have h4_boot : SgBootRegsPreserved h h4 :=
      ⟨(h4_reg .x2 (by decide)).trans ((h3_reg .x2 (by decide)).trans (h2_boot.1.trans (h1_reg .x2 (by decide) (by decide)))),
       (h4_reg .x8 (by decide)).trans ((h3_reg .x8 (by decide)).trans (h2_boot.2.1.trans (h1_reg .x8 (by decide) (by decide)))),
       (h4_reg .x9 (by decide)).trans ((h3_reg .x9 (by decide)).trans (h2_boot.2.2.1.trans (h1_reg .x9 (by decide) (by decide)))),
       (h4_reg .x16 (by decide)).trans ((h3_reg .x16 (by decide)).trans (h2_boot.2.2.2.1.trans (h1_reg .x16 (by decide) (by decide)))),
       (h4_reg .x21 (by decide)).trans ((h3_reg .x21 (by decide)).trans (h2_boot.2.2.2.2.1.trans (h1_reg .x21 (by decide) (by decide)))),
       (h4_reg .x22 (by decide)).trans ((h3_reg .x22 (by decide)).trans (h2_boot.2.2.2.2.2.1.trans (h1_reg .x22 (by decide) (by decide)))),
       (h4_reg .x24 (by decide)).trans ((h3_reg .x24 (by decide)).trans (h2_boot.2.2.2.2.2.2.1.trans (h1_reg .x24 (by decide) (by decide)))),
       (h4_reg .x25 (by decide)).trans ((h3_reg .x25 (by decide)).trans (h2_boot.2.2.2.2.2.2.2.trans (h1_reg .x25 (by decide) (by decide))))⟩
    have h4_bs : SgBitStAt h4 st1 :=
      { posLe := h2_bs.posLe, bsEq := h2_bs.bsEq, bufLt := h2_bs.bufLt, remLe := h2_bs.remLe,
        s2 := (h4_reg .x18 (by decide)).trans ((h3_reg .x18 (by decide)).trans h2_bs.s2),
        s3 := (h4_reg .x19 (by decide)).trans ((h3_reg .x19 (by decide)).trans h2_bs.s3),
        s4 := (h4_reg .x20 (by decide)).trans ((h3_reg .x20 (by decide)).trans h2_bs.s4),
        a2 := (h4_reg .x12 (by decide)).trans ((h3_reg .x12 (by decide)).trans h2_bs.a2) }
    have h4_mem : ∀ a, h4.getMem a = h.getMem a := fun a => (h4_mem_h3 a).trans (h3_mem_h a)
    have h4_mtf : SgMtfAt h4 mtf := h3_mtf.of_mem_eq h4_mem_h3
    have hreach57 :
        ∃ h5 k5, k5 ≤ 124 ∧ Steps emuSignImage h4 k5 k5 h5 ∧
          h5.pc = SG_PV 57 ∧
          (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → h5.getReg r = h4.getReg r) ∧
          (∀ i < 32, 0 < i → h5.getByte (BitVec.ofNat 64 (0xfd7fff - i)) =
            if i ≤ rk then BitVec.ofNat 8 (mtf.getD (i - 1) 0)
            else BitVec.ofNat 8 (mtf.getD i 0)) ∧
          (∀ a : Word, (a.toNat < 0xfd7fe0 ∨ 0xfd8000 ≤ a.toNat) → h5.getMem a = h4.getMem a) := by
      by_cases hrk0 : rk = 0
      · subst hrk0
        have hf53 : fetch emuSignImage h4 = some (.base (.LBU .x6 .x5 0#12)) := by
          rw [sgVm_fetch_word 53 0x0002c303#32 (by decide) h4 h4_pc]; rfl
        have hv53 : accessValid (h4.getReg .x5 + signExtend12 0#12) 1 = true := by
          rw [h4_t0, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
          exact mtf_byte_valid 0xfd8000 (by omega) (by omega)
        have st53 := sg_Steps_of_lbu hf53 hv53
        set h4a := (h4.setReg .x6 ((h4.getByte (h4.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (h4.pc + 4#64)
        have h4a_pc : h4a.pc = SG_PV 54 := by change h4.pc + 4#64 = SG_PV 54; rw [h4_pc]; decide
        have h4a_reg : ∀ r : Reg, r ≠ .x6 → h4a.getReg r = h4.getReg r := fun r h6 => by
          simp only [h4a, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h6)]
        have h4a_mem : ∀ a, h4a.getMem a = h4.getMem a := fun a => by
          simp only [h4a, MachineState.getMem_setPC, MachineState.getMem_setReg]
        clear_value h4a
        have h4a_t0 : h4a.getReg .x5 = 0xfd8000#64 := (h4a_reg .x5 (by decide)).trans h4_t0
        have h4a_s1 : h4a.getReg .x9 = 0xfd8000#64 := (h4a_reg .x9 (by decide)).trans h4_s1
        have hf54 : fetch emuSignImage h4a = some (.base (.SB .x5 .x6 0xfff#12)) := by
          rw [sgVm_fetch_word 54 0xfe628fa3#32 (by decide) h4a h4a_pc]; rfl
        have haddr54 : h4a.getReg .x5 + signExtend12 0xfff#12 = 0xfd7fff#64 := by
          rw [h4a_t0]; decide
        have hv54 : accessValid (h4a.getReg .x5 + signExtend12 0xfff#12) 1 = true := by
          rw [haddr54]; exact mtf_byte_valid 0xfd7fff (by omega) (by omega)
        have st54s := Steps.of_sb hf54 hv54
        set h4b := (h4a.setByte (h4a.getReg .x5 + signExtend12 0xfff#12) ((h4a.getReg .x6).truncate 8)).setPC (h4a.pc + 4#64)
        have h4b_pc : h4b.pc = SG_PV 55 := by change h4a.pc + 4#64 = SG_PV 55; rw [h4a_pc]; decide
        have h4b_reg : ∀ r : Reg, h4b.getReg r = h4a.getReg r := fun r => by
          simp only [h4b, MachineState.getReg_setPC, setByte_getReg]
        have h4b_mem : ∀ a, h4b.getMem a =
            if a = alignToDword (0xfd7fff#64) then
              replaceByte (h4.getMem (alignToDword (0xfd7fff#64)))
                ((0xfd7fff#64 : Word).toNat % 8) ((h4a.getReg .x6).truncate 8)
            else h4.getMem a := fun a => by
          simp only [h4b, MachineState.getMem_setPC, setByte_getMem, haddr54, h4a_mem]
        clear_value h4b
        have st54 := sgVmBlk b_sg_mtf_sh_st (by decide) h4b h4b_pc trivial
        set h5 := b_sg_mtf_sh_st.res.toState h4b
        have h5_pc : h5.pc = SG_PV 57 := by
          have h4b_t0 : h4b.getReg .x5 + 1#64 = 0xfd8001#64 := by
            rw [(h4b_reg .x5).trans h4a_t0]; apply BitVec.eq_of_toNat_eq; simp
          have h4b_s1 : h4b.getReg .x9 = 0xfd8000#64 := (h4b_reg .x9).trans h4a_s1
          have hult : BitVec.ult 0xfd8001#64 0xfd8000#64 = false := by
            simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
          simp only [h5, Result.toState_pc, b_sg_mtf_sh_st.res, E.eval, BinOp.eval, CmpOp.eval, h4b_t0, h4b_s1, hult]; decide
        have h5_reg_b : ∀ r : Reg, r ≠ .x5 → h5.getReg r = h4b.getReg r := fun r h5r =>
          SymState.regsPreserved (clob := [.x5]) (st := b_sg_mtf_sh_st.res.st) rfl h4b _ r (by simp [h5r])
        have h5_mem_b : ∀ a, h5.getMem a = h4b.getMem a := fun _ => rfl
        clear_value h5
        have h5_mem : ∀ a, h5.getMem a =
            if a = alignToDword (0xfd7fff#64) then
              replaceByte (h4.getMem (alignToDword (0xfd7fff#64)))
                ((0xfd7fff#64 : Word).toNat % 8) ((h4a.getReg .x6).truncate 8)
            else h4.getMem a := fun a => (h5_mem_b a).trans (h4b_mem a)
        refine ⟨h5, 4, by decide,
          Steps.of_eq ((st53.trans st54s).trans st54) (by dsimp only [b_sg_mtf_sh_st.res]) (by dsimp only [b_sg_mtf_sh_st.res]),
          h5_pc,
          fun r h5r h6r => (h5_reg_b r h5r).trans ((h4b_reg r).trans (h4a_reg r h6r)),
          fun i hi hipos => ?_,
          fun a ha => by
            rw [h5_mem]
            have hrng := mtf_align_in_range 0xfd7fff (by omega) (by omega)
            rw [if_neg (fun heq => by rw [heq] at ha; omega)]⟩
        have h5_b : h5.getByte (BitVec.ofNat 64 (0xfd7fff - i)) =
            if BitVec.ofNat 64 (0xfd7fff - i) = 0xfd7fff#64 then (h4a.getReg .x6).truncate 8
            else h4.getByte (BitVec.ofNat 64 (0xfd7fff - i)) := by
          unfold MachineState.getByte; rw [h5_mem]; exact getByte_after_sb h4 0xfd7fff#64 _ _
        have hne : BitVec.ofNat 64 (0xfd7fff - i) ≠ 0xfd7fff#64 := by
          intro heq; have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at this; omega
        rw [h5_b, if_neg hne, if_neg (by omega), (h4_mtf.2 i hi).2]
      · obtain ⟨h5, st5, h5_pc, h5_reg, h5_bytes, h5_out⟩ :=
          step_mtf_shift rk (by omega) hrk_lt h4_pc h4_t0 h4_s1
        refine ⟨h5, 4 * rk, by omega, st5, h5_pc, h5_reg, fun i hi hipos => ?_, h5_out⟩
        rw [h5_bytes i hi]
        by_cases hle : i ≤ rk
        · rw [if_pos ⟨hipos, hle⟩, if_pos hle, (h4_mtf.2 (i - 1) (by omega)).2]
        · rw [if_neg (by omega), if_neg hle, (h4_mtf.2 i hi).2]
    obtain ⟨h5, k5, hk5, st5, h5_pc, h5_reg, h5_bytes, h5_out⟩ := hreach57
    have h5_s1 : h5.getReg .x9 = 0xfd8000#64 := (h5_reg .x9 (by decide) (by decide)).trans h4_s1
    have h5_ra : h5.getReg .x1 = retpc := (h5_reg .x1 (by decide) (by decide)).trans h4_ra
    have h5_a4 : (h5.getReg .x14).truncate 8 = BitVec.ofNat 8 (mtf.getD rk 0) := by
      rw [h5_reg .x14 (by decide) (by decide)]; exact h4_a4
    have hf57 : fetch emuSignImage h5 = some (.base (.SB .x9 .x14 0xfff#12)) := by
      rw [sgVm_fetch_word 57 0xfee48fa3#32 (by decide) h5 h5_pc]; rfl
    have haddr57 : h5.getReg .x9 + signExtend12 0xfff#12 = 0xfd7fff#64 := by
      rw [h5_s1]; decide
    have hv57 : accessValid (h5.getReg .x9 + signExtend12 0xfff#12) 1 = true := by
      rw [haddr57]; exact mtf_byte_valid 0xfd7fff (by omega) (by omega)
    have st_sb57 := Steps.of_sb hf57 hv57
    set h5s := (h5.setByte (h5.getReg .x9 + signExtend12 0xfff#12) ((h5.getReg .x14).truncate 8)).setPC (h5.pc + 4#64)
    have h5s_pc : h5s.pc = SG_PV 58 := by change h5.pc + 4#64 = SG_PV 58; rw [h5_pc]; decide
    have h5s_reg : ∀ r : Reg, h5s.getReg r = h5.getReg r := fun r => by
      simp only [h5s, MachineState.getReg_setPC, setByte_getReg]
    have h5s_mem : ∀ a, h5s.getMem a =
        if a = alignToDword (0xfd7fff#64) then
          replaceByte (h5.getMem (alignToDword (0xfd7fff#64)))
            ((0xfd7fff#64 : Word).toNat % 8) (BitVec.ofNat 8 (mtf.getD rk 0))
        else h5.getMem a := fun a => by
      simp only [h5s, MachineState.getMem_setPC, setByte_getMem, haddr57, h5_a4]
    clear_value h5s
    have st_ret := sgVmBlk b_sg_mtf_ret (by decide) h5s h5s_pc trivial
    set h6 := b_sg_mtf_ret.res.toState h5s
    have h6_pc : h6.pc = retpc := by
      have h5s_ra : h5s.getReg .x1 = retpc := (h5s_reg .x1).trans h5_ra
      simp only [h6, Result.toState_pc, b_sg_mtf_ret.res, E.eval, BinOp.eval, h5s_ra]; exact hret
    have h6_reg : ∀ r : Reg, h6.getReg r = h5.getReg r := fun r =>
      (SymState.regsPreserved (clob := []) (st := b_sg_mtf_ret.res.st) rfl h5s _ r (by simp)).trans (h5s_reg r)
    have h6_mem : ∀ a, h6.getMem a =
        if a = alignToDword (0xfd7fff#64) then
          replaceByte (h5.getMem (alignToDword (0xfd7fff#64)))
            ((0xfd7fff#64 : Word).toNat % 8) (BitVec.ofNat 8 (mtf.getD rk 0))
        else h5.getMem a := fun a => (show h6.getMem a = h5s.getMem a from rfl).trans (h5s_mem a)
    clear_value h6
    have h6_out : ∀ a : Word, (a.toNat < 0xfd7fe0 ∨ 0xfd8000 ≤ a.toNat) → h6.getMem a = h.getMem a := by
      intro a ha; rw [h6_mem]
      have hrng := mtf_align_in_range 0xfd7fff (by omega) (by omega)
      rw [if_neg (fun heq => by rw [heq] at ha; omega), h5_out a ha, h4_mem a]
    have h6_mtf : SgMtfAt h6 (sgMtfMove mtf rk).2 := by
      refine ⟨hspec.2.1, fun i hi => ?_⟩
      rw [hspec.2.2 i hi]
      have hlt_i : (if i = 0 then mtf.getD rk 0 else if i ≤ rk then mtf.getD (i - 1) 0 else mtf.getD i 0) < 256 := by
        split
        · exact hval_lt
        · split
          · exact (hmtf.2 (i - 1) (by omega)).1
          · exact (hmtf.2 i hi).1
      refine ⟨hlt_i, ?_⟩
      have h6_b : h6.getByte (BitVec.ofNat 64 (0xfd7fff - i)) =
          if BitVec.ofNat 64 (0xfd7fff - i) = 0xfd7fff#64 then BitVec.ofNat 8 (mtf.getD rk 0)
          else h5.getByte (BitVec.ofNat 64 (0xfd7fff - i)) := by
        unfold MachineState.getByte; rw [h6_mem]; exact getByte_after_sb h5 0xfd7fff#64 _ _
      rw [h6_b]
      by_cases hi0 : i = 0
      · subst hi0; rw [if_pos rfl, if_pos rfl]
      · have hne : BitVec.ofNat 64 (0xfd7fff - i) ≠ 0xfd7fff#64 := by
          intro heq; have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at this; omega
        rw [if_neg hne, if_neg hi0, h5_bytes i hi (by omega)]
        split <;> rfl
    refine ⟨h6, 2 + kd + 1 + 1 + k5 + 2, by unfold SG_MAX_HLEN_REG at hkd; omega,
      Steps.of_eq ((((((st_mc.trans st_hd).trans st_sub).trans st_lbu52).trans st5).trans st_sb57).trans st_ret)
        (by dsimp only [b_sg_mtf_call.res, b_sg_mtf_sub.res, b_sg_mtf_ret.res])
        (by dsimp only [b_sg_mtf_call.res, b_sg_mtf_sub.res, b_sg_mtf_ret.res]),
      h6_pc, by rw [h6_reg .x14]; exact h5_a4, hval_lt,
      { posLe := h4_bs.posLe, bsEq := h4_bs.bsEq, bufLt := h4_bs.bufLt, remLe := h4_bs.remLe,
        s2 := (h6_reg .x18).trans ((h5_reg .x18 (by decide) (by decide)).trans h4_bs.s2),
        s3 := (h6_reg .x19).trans ((h5_reg .x19 (by decide) (by decide)).trans h4_bs.s3),
        s4 := (h6_reg .x20).trans ((h5_reg .x20 (by decide) (by decide)).trans h4_bs.s4),
        a2 := (h6_reg .x12).trans ((h5_reg .x12 (by decide) (by decide)).trans h4_bs.a2) },
      h6_mtf,
      ⟨(h6_reg .x2).trans ((h5_reg .x2 (by decide) (by decide)).trans h4_boot.1),
       (h6_reg .x8).trans ((h5_reg .x8 (by decide) (by decide)).trans h4_boot.2.1),
       (h6_reg .x9).trans ((h5_reg .x9 (by decide) (by decide)).trans h4_boot.2.2.1),
       (h6_reg .x16).trans ((h5_reg .x16 (by decide) (by decide)).trans h4_boot.2.2.2.1),
       (h6_reg .x21).trans ((h5_reg .x21 (by decide) (by decide)).trans h4_boot.2.2.2.2.1),
       (h6_reg .x22).trans ((h5_reg .x22 (by decide) (by decide)).trans h4_boot.2.2.2.2.2.1),
       (h6_reg .x24).trans ((h5_reg .x24 (by decide) (by decide)).trans h4_boot.2.2.2.2.2.2.1),
       (h6_reg .x25).trans ((h5_reg .x25 (by decide) (by decide)).trans h4_boot.2.2.2.2.2.2.2)⟩,
      h6_out⟩

/-! ### 4. Biased LZ77 copy loop (`SG_PV 27 .. SG_PV 32`, `SG_PV 101 .. SG_PV 102` → `SG_PV 103`) -/

private theorem uops_slot_toNat (idx : Nat) (hi : idx < SG_N_UOPS) :
    (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx)).toNat = 0xfd0000 + 8 * idx := by
  simp only [SG_VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat, SG_N_UOPS] at hi ⊢; omega

private theorem uops_dword_valid (idx : Nat) (hi : idx < SG_N_UOPS) :
    accessValid (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx)) 8 = true := by
  apply accessValid_of_nat _ 8
  · rw [uops_slot_toNat idx hi, MEMORY_BYTES]; simp only [SG_N_UOPS] at hi; omega
  · rw [uops_slot_toNat idx hi]; omega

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

private theorem step_lz_cp_one {h0 h : MachineState} {bias wsrc : Word} {dist m : Nat}
    {acc : List (Option Word)} {mtf : List Nat} {st : SgBitSt}
    (hd_pos : 0 < dist) (hda : dist ≤ acc.length) (hlen : acc.length + (m + 1) ≤ SG_N_UOPS)
    (hmle : m + 1 ≤ 15)
    (hsrc_eq : acc[dist - 1]'(by omega) = some wsrc)
    (hinv : SgBootInv h h0 acc mtf st (m + 1))
    (hpc : h.pc = SG_PV 27)
    (ht0 : h.getReg .x5 = SG_VM_UOPS + BitVec.ofNat 64 (8 * (acc.length - dist)) + 8#64)
    (ht2 : h.getReg .x7 = bias)
    (hs9 : h.getReg .x12 = BitVec.ofNat 64 (m + 1)) :
    ∃ h1, Steps emuSignImage h 8 8 h1 ∧
      h1.pc = (if m = 0 then SG_PV 103 else SG_PV 27) ∧
      h1.getReg .x5 = SG_VM_UOPS + BitVec.ofNat 64 (8 * ((some (wsrc + bias) :: acc).length - dist)) + 8#64 ∧
      h1.getReg .x7 = bias ∧
      h1.getReg .x12 = BitVec.ofNat 64 m ∧
      SgBootInv h1 h0 (some (wsrc + bias) :: acc) mtf st m := by
  have hsrc_idx_lt : acc.length - dist < acc.length := by omega
  have hsrc_rev : acc.reverse[acc.length - dist]?.getD none = some wsrc := by
    rw [List.getElem?_eq_getElem (by rw [List.length_reverse]; exact hsrc_idx_lt)]
    rw [List.getElem_reverse]
    have heq_idx : acc.length - 1 - (acc.length - dist) = dist - 1 := by omega
    simp only [heq_idx, Option.getD_some, hsrc_eq]
  have hsrc_mem : h.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * (acc.length - dist))) = wsrc := by
    have hm := hinv.uops (acc.length - dist) hsrc_idx_lt
    rw [List.getD_eq_getElem?_getD, hsrc_rev] at hm; exact hm
  have hsrc_addr : h.getReg .x5 + 0xfffffffffffffff8#64 = SG_VM_UOPS + BitVec.ofNat 64 (8 * (acc.length - dist)) := by
    rw [ht0, BitVec.add_assoc, show (8#64 : Word) + 0xfffffffffffffff8#64 = 0#64 from by decide, BitVec.add_zero]
  have hobl : b_sg_lz_cp.res.obligs h := by
    simp only [Result.obligs, b_sg_lz_cp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      hsrc_addr, hinv.s0, BitVec.add_zero]
    exact ⟨uops_dword_valid acc.length (by unfold SG_N_UOPS at hlen ⊢; omega),
           uops_dword_valid (acc.length - dist) (by unfold SG_N_UOPS at hlen ⊢; omega)⟩
  have st0 := sgVmBlk b_sg_lz_cp (by decide) h hpc hobl
  set hm := b_sg_lz_cp.res.toState h
  have hm_pc : hm.pc = SG_PV 101 := rfl
  have stx := sgVmBlk b_sg_lit_next (by decide) hm hm_pc trivial
  have st1 := st0.trans stx
  set h1 := b_sg_lit_next.res.toState hm
  have h1_s0 : h1.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * (some (wsrc + bias) :: acc).length) := by
    change h.getReg .x8 + 8#64 = _
    rw [hinv.s0]; simp only [List.length_cons]
    apply BitVec.eq_of_toNat_eq
    simp only [SG_VM_UOPS, SG_N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hlen ⊢; omega
  have h1_t0 : h1.getReg .x5 = SG_VM_UOPS + BitVec.ofNat 64 (8 * ((some (wsrc + bias) :: acc).length - dist)) + 8#64 := by
    change h.getReg .x5 + 8#64 = _
    rw [ht0]; simp only [List.length_cons]
    apply BitVec.eq_of_toNat_eq
    simp only [SG_VM_UOPS, SG_N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hlen hda ⊢; omega
  have h1_s9 : h1.getReg .x12 = BitVec.ofNat 64 m := by
    change h.getReg .x12 + 0xffffffffffffffff#64 = _
    rw [hs9]; exact bv_succ_add_neg1 m
  have h1_mem : ∀ a, h1.getMem a =
      if a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then wsrc + bias else h.getMem a := by
    intro a
    simp only [h1, hm, Result.toState_getMem, b_sg_lz_cp.res, b_sg_lit_next.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hinv.s0, hsrc_addr, ht2, BitVec.add_zero, hsrc_mem]
  have h1_pc : h1.pc = (if m = 0 then SG_PV 103 else SG_PV 27) := by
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
    h1_pc, h1_t0, ht2, h1_s9, {
      lenLe := by simp only [List.length_cons]; omega
      sp := hinv.sp
      s0 := h1_s0
      s1 := hinv.s1
      s5 := hinv.s5
      s6 := hinv.s6
      blob := hinv.blob.of_set_uop (idx := acc.length) hacc_lt (fun a hne => by rw [h1_mem, if_neg hne])
      mtfAt := hinv.mtfAt.of_set_uop (idx := acc.length) hacc_lt (fun a hne => by rw [h1_mem, if_neg hne])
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
      outM := fun a ha => by
        rw [h1_mem, if_neg (uops_slot_ne_outside acc.length hacc_lt ha)]
        exact hinv.outM a ha }⟩

private theorem step_lz_cp {h0 : MachineState} (bias : Word) (dist : Nat) (hd_pos : 0 < dist) :
    ∀ (cnt : Nat) (h : MachineState) (acc acc' : List (Option Word)) (mtf : List Nat) (st : SgBitSt),
      0 < cnt → cnt ≤ 15 → dist ≤ acc.length → acc.length + cnt ≤ SG_N_UOPS →
      sgLzCopy bias cnt dist acc = some acc' →
      SgBootInv h h0 acc mtf st cnt →
      h.pc = SG_PV 27 →
      h.getReg .x5 = SG_VM_UOPS + BitVec.ofNat 64 (8 * (acc.length - dist)) + 8#64 →
      h.getReg .x7 = bias →
      h.getReg .x12 = BitVec.ofNat 64 cnt →
      ∃ h' k, k ≤ 8 * cnt ∧ Steps emuSignImage h k k h' ∧
        h'.pc = SG_PV 103 ∧ SgBootInv h' h0 acc' mtf st := by
  intro cnt
  induction cnt with
  | zero => intro _ _ _ _ _ h0; omega
  | succ m ih =>
    intro h acc acc' mtf st _ hmle hda hlen hlz hinv hpc ht0 ht2 hs9
    unfold sgLzCopy at hlz
    have hsrc_lt : dist - 1 < acc.length := by omega
    rw [List.getElem?_eq_getElem hsrc_lt, opt_bind_some] at hlz
    cases hsrc_eq : acc[dist - 1]'hsrc_lt with
    | none => rw [hsrc_eq] at hlz; cases hlz
    | some wsrc =>
      rw [hsrc_eq] at hlz
      obtain ⟨h1, st1, h1_pc, h1_t0, h1_t2, h1_s9, h1_inv⟩ :=
        step_lz_cp_one hd_pos hda hlen hmle hsrc_eq hinv hpc ht0 ht2 hs9
      by_cases hm0 : m = 0
      · subst hm0
        simp only [sgLzCopy, Option.some.injEq] at hlz
        rw [if_pos rfl] at h1_pc
        rw [← hlz]
        exact ⟨h1, 8, by omega, st1, h1_pc, h1_inv⟩
      · rw [if_neg hm0] at h1_pc
        obtain ⟨h', k', hk', st', hpc', hinv'⟩ :=
          ih h1 (some (wsrc + bias) :: acc) acc' mtf st (by omega) (by omega) (by simp; omega) (by simp; omega) hlz
            h1_inv h1_pc h1_t0 h1_t2 h1_s9
        exact ⟨h', 8 + k', by omega, st1.trans st', hpc', hinv'⟩

/-! ### 5. Literal branch (`SG_PV 70 .. SG_PV 102` → `SG_PV 103`) -/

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

private theorem step_boot_imm {hl6 : MachineState} {flB : Byte} {idx : Nat} {st4 st5 : SgBitSt} {imm : Word}
    (hl6_pc : hl6.pc = SG_PV 88) (hl6_blob : SgBlobAt hl6) (hl6_bs : SgBitStAt hl6 st4)
    (hl6_s8 : hl6.getReg .x24 = BitVec.ofNat 64 (flB.toNat &&& 14))
    (hl6_sp : hl6.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE)
    (hl6_s0 : hl6.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * idx))
    (hl6_s1 : hl6.getReg .x9 = 0xfd8000#64)
    (hl6_s5 : hl6.getReg .x21 = 0xfd6f78#64)
    (hl6_s6 : hl6.getReg .x22 = BitVec.ofNat 64 (0xfd8000 + SG_VM_DATA_BASE))
    (himm_call : (do
        let (sym, st) ← sgHuffDec sgTImmCnts sgTImmSyms st4
        let (imm0, st) ←
          if 128 < sym ∧ sym < 161 then do
            let (raw, st) ← sgReadBits (sym - 128) st
            some (sgSextNat raw (sym - 128), st)
          else if sym = 128 then none
          else some ((BitVec.ofNat 8 sym).signExtend 64, st)
        some (imm0 <<< ((776 >>> (flB.toNat &&& 14)) % 64), st)) = some (imm, st5)) :
    ∃ h82 k82, k82 ≤ 408 ∧ Steps emuSignImage hl6 k82 k82 h82 ∧
      h82.pc = SG_PV 100 ∧ h82.getReg .x10 = imm ∧
      h82.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE ∧
      h82.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) ∧
      h82.getReg .x9 = 0xfd8000#64 ∧
      h82.getReg .x21 = 0xfd6f78#64 ∧
      h82.getReg .x22 = BitVec.ofNat 64 (0xfd8000 + SG_VM_DATA_BASE) ∧
      SgBitStAt h82 st5 ∧ (∀ a, h82.getMem a = hl6.getMem a) := by
  cases him : sgHuffDec sgTImmCnts sgTImmSyms st4 with
  | none => rw [him] at himm_call; cases himm_call
  | some pim =>
    rcases pim with ⟨sym, st'⟩
    rw [him] at himm_call
    simp only [Bind.bind, Option.bind_some] at himm_call
    have hsym_mem : ∃ b ∈ sgTImmSyms, b.toNat = sym := by
      unfold sgHuffDec at him
      exact sgHuffDecAux_mem_syms _ _ _ _ _ _ _ him
    have hsym_ne128 : sym ≠ 128 := by
      obtain ⟨b, hb, rfl⟩ := hsym_mem; exact sgTImm_no_128 b hb
    have hsym_wide_le : sym < 161 → sym ≤ 148 := by
      obtain ⟨b, hb, rfl⟩ := hsym_mem; exact sgTImm_wide_le16 b hb
    have st_imc := sgVmBlk b_sg_lit_imm_call (by decide) hl6 hl6_pc trivial
    set him1 := b_sg_lit_imm_call.res.toState hl6
    have him1_a0 : him1.getReg .x10 = BitVec.ofNat 64 (SG_VM_DATA_BASE + SG_OFF_T_IMM) := by
      change hl6.getReg .x2 + BitVec.ofNat 64 SG_OFF_T_IMM = _
      rw [hl6_sp]; decide
    have him1_bs : SgBitStAt him1 st4 :=
      { posLe := hl6_bs.posLe, bsEq := hl6_bs.bsEq, bufLt := hl6_bs.bufLt, remLe := hl6_bs.remLe,
        s2 := hl6_bs.s2, s3 := hl6_bs.s3, s4 := hl6_bs.s4, a2 := hl6_bs.a2 }
    obtain ⟨him2, kimd, hkimd, st_imd, him2_pc, _, him2_a0, hsym_lt, him2_bs, him2_boot, him2_mem⟩ :=
      step_huff_dec false SG_OFF_T_IMM SG_MAX_HLEN_IMM sgTImmSyms (by decide) (by rw [vmSgData_len]; decide)
        sumBytes_tImm (fun h => by cases h)
        (fun _ => ⟨by simp [sgTImmSyms, vmSgData_len, SG_OFF_T_IMM, SG_OFF_IMM_SYMS, SG_N_IMMS], rfl⟩)
        (retpc := SG_PV 90) (hl6_blob.of_mem_eq (h' := him1) (fun _ => rfl)) him1_bs him rfl him1_a0 rfl (by decide)
    simp only [Bool.false_eq_true, ↓reduceIte] at him2_a0
    have st_chk := sgVmBlk b_sg_lit_imm_chk (by decide) him2 him2_pc trivial
    set him3 := b_sg_lit_imm_chk.res.toState him2
    have hreach_scale :
        ∃ hsc ksc imm0, ksc ≤ 405 ∧ Steps emuSignImage hl6 ksc ksc hsc ∧
          hsc.pc = SG_PV 97 ∧ hsc.getReg .x10 = imm0 ∧
          imm = imm0 <<< ((776 >>> (flB.toNat &&& 14)) % 64) ∧
          hsc.getReg .x24 = BitVec.ofNat 64 (flB.toNat &&& 14) ∧
          hsc.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE ∧
          hsc.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) ∧
          hsc.getReg .x9 = 0xfd8000#64 ∧
          hsc.getReg .x21 = 0xfd6f78#64 ∧
          hsc.getReg .x22 = BitVec.ofNat 64 (0xfd8000 + SG_VM_DATA_BASE) ∧
          SgBitStAt hsc st5 ∧ (∀ a, hsc.getMem a = hl6.getMem a) := by
      by_cases hwide : 128 < sym ∧ sym < 161
      · rw [if_pos hwide] at himm_call
        have hsym_le148 : sym ≤ 148 := hsym_wide_le hwide.2
        cases hrb : sgReadBits (sym - 128) st' with
        | none => rw [hrb] at himm_call; cases himm_call
        | some prb =>
          rcases prb with ⟨raw, st''⟩
          rw [hrb] at himm_call
          simp only [Bind.bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at himm_call
          obtain ⟨himm_eq, rfl⟩ := himm_call
          have him3_pc : him3.pc = SG_PV 92 := by
            simp only [him3, Result.toState_pc, b_sg_lit_imm_chk.res, E.eval, BinOp.eval, CmpOp.eval, him2_a0]
            rw [imm_wide_branch_all sym hsym_lt, decide_eq_false (by omega)]; decide
          have him3_a0 : him3.getReg .x10 = (BitVec.ofNat 8 sym).signExtend 64 := him2_a0
          have st_irbc := sgVmBlk b_sg_lit_imm_rb (by decide) him3 him3_pc trivial
          set him4 := b_sg_lit_imm_rb.res.toState him3
          have him4_a0 : him4.getReg .x10 = BitVec.ofNat 64 (sym - 128) := by
            change him3.getReg .x10 + 128#64 = _
            rw [him3_a0]; exact imm_add128_eq sym (by omega) (by omega)
          have him4_a6 : him4.getReg .x16 = 0#64 - BitVec.ofNat 64 (sym - 128) := by
            change 0#64 - (him3.getReg .x10 + 128#64) = _
            rw [him3_a0, imm_add128_eq sym (by omega) (by omega)]
          have him4_bs : SgBitStAt him4 st' :=
            { posLe := him2_bs.posLe, bsEq := him2_bs.bsEq, bufLt := him2_bs.bufLt, remLe := him2_bs.remLe,
              s2 := him2_bs.s2, s3 := him2_bs.s3, s4 := him2_bs.s4, a2 := him2_bs.a2 }
          obtain ⟨him5, krb, hkrb, st_rb, him5_pc, him5_a1, _, him5_bs, him5_boot, him5_mem⟩ :=
            step_read_bits (retpc := SG_PV 95) (by omega) (hl6_blob.of_mem_eq (h' := him4) him2_mem) him4_bs hrb rfl him4_a0 rfl (by decide)
          have st_sext := sgVmBlk b_sg_lit_imm_sext (by decide) him5 him5_pc trivial
          set him6 := b_sg_lit_imm_sext.res.toState him5
          have him5_a6 : him5.getReg .x16 = 0#64 - BitVec.ofNat 64 (sym - 128) :=
            him5_boot.2.2.2.1.trans him4_a6
          have him6_a0 : him6.getReg .x10 = sgSextNat raw (sym - 128) := by
            change ((him5.getReg .x11 <<< ((him5.getReg .x16).toNat % 64)).sshiftRight ((him5.getReg .x16).toNat % 64)) = _
            rw [him5_a1, him5_a6, sub_zero_neg_mod64 (sym - 128) (by omega) (by omega)]; rfl
          refine ⟨him6, 2 + kimd + 2 + 3 + krb + 2, sgSextNat raw (sym - 128), by unfold SG_MAX_HLEN_IMM at hkimd; omega,
            Steps.of_eq (((((st_imc.trans st_imd).trans st_chk).trans st_irbc).trans st_rb).trans st_sext)
              (by dsimp only [b_sg_lit_imm_call.res, b_sg_lit_imm_chk.res, b_sg_lit_imm_rb.res, b_sg_lit_imm_sext.res])
              (by dsimp only [b_sg_lit_imm_call.res, b_sg_lit_imm_chk.res, b_sg_lit_imm_rb.res, b_sg_lit_imm_sext.res]),
            rfl, him6_a0, himm_eq.symm,
            him5_boot.2.2.2.2.2.2.1.trans (him2_boot.2.2.2.2.2.2.1.trans hl6_s8),
            him5_boot.1.trans (him2_boot.1.trans hl6_sp),
            him5_boot.2.1.trans (him2_boot.2.1.trans hl6_s0),
            him5_boot.2.2.1.trans (him2_boot.2.2.1.trans hl6_s1),
            him5_boot.2.2.2.2.1.trans (him2_boot.2.2.2.2.1.trans hl6_s5),
            him5_boot.2.2.2.2.2.1.trans (him2_boot.2.2.2.2.2.1.trans hl6_s6),
            { posLe := him5_bs.posLe, bsEq := him5_bs.bsEq, bufLt := him5_bs.bufLt, remLe := him5_bs.remLe,
              s2 := him5_bs.s2, s3 := him5_bs.s3, s4 := him5_bs.s4, a2 := him5_bs.a2 },
            fun a => (him5_mem a).trans (him2_mem a)⟩
      · rw [if_neg hwide, if_neg hsym_ne128] at himm_call
        simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at himm_call
        obtain ⟨himm_eq, rfl⟩ := himm_call
        have him3_pc : him3.pc = SG_PV 97 := by
          simp only [him3, Result.toState_pc, b_sg_lit_imm_chk.res, E.eval, BinOp.eval, CmpOp.eval, him2_a0]
          rw [imm_wide_branch_all sym hsym_lt, decide_eq_true (by omega)]; decide
        exact ⟨him3, 2 + kimd + 2, (BitVec.ofNat 8 sym).signExtend 64, by unfold SG_MAX_HLEN_IMM at hkimd; omega,
          Steps.of_eq ((st_imc.trans st_imd).trans st_chk)
            (by dsimp only [b_sg_lit_imm_call.res, b_sg_lit_imm_chk.res])
            (by dsimp only [b_sg_lit_imm_call.res, b_sg_lit_imm_chk.res]),
          him3_pc, him2_a0, himm_eq.symm,
          him2_boot.2.2.2.2.2.2.1.trans hl6_s8, him2_boot.1.trans hl6_sp,
          him2_boot.2.1.trans hl6_s0, him2_boot.2.2.1.trans hl6_s1,
          him2_boot.2.2.2.2.1.trans hl6_s5, him2_boot.2.2.2.2.2.1.trans hl6_s6,
          { posLe := him2_bs.posLe, bsEq := him2_bs.bsEq, bufLt := him2_bs.bufLt, remLe := him2_bs.remLe,
            s2 := him2_bs.s2, s3 := him2_bs.s3, s4 := him2_bs.s4, a2 := him2_bs.a2 },
          him2_mem⟩
    obtain ⟨hsc, ksc, imm0, hksc, st_sc, hsc_pc, hsc_a0, himm_eq, hsc_s8, hsc_sp, hsc_s0, hsc_s1, hsc_s5, hsc_s6, hsc_bs, hsc_mem⟩ := hreach_scale
    have st_scl := sgVmBlk b_sg_lit_scale (by decide) hsc hsc_pc trivial
    set h82 := b_sg_lit_scale.res.toState hsc
    have h82_a0 : h82.getReg .x10 = imm := by
      change (hsc.getReg .x10 <<< ((776#64 >>> ((hsc.getReg .x24).toNat % 64)).toNat % 64)) = _
      rw [hsc_a0, hsc_s8, sg_imm_scale_shift_eq flB, himm_eq]
    exact ⟨h82, ksc + 3, by omega,
      Steps.of_eq (st_sc.trans st_scl) (by dsimp only [b_sg_lit_scale.res]) (by dsimp only [b_sg_lit_scale.res]),
      rfl, h82_a0, hsc_sp, hsc_s0, hsc_s1, hsc_s5, hsc_s6,
      { posLe := hsc_bs.posLe, bsEq := hsc_bs.bsEq, bufLt := hsc_bs.bufLt, remLe := hsc_bs.remLe,
        s2 := hsc_bs.s2, s3 := hsc_bs.s3, s4 := hsc_bs.s4, a2 := hsc_bs.a2 },
      hsc_mem⟩

private theorem step_boot_lit {h0 h7 : MachineState} {acc : List (Option Word)}
    {mtf mtf2 mtf3 mtf4 : List Nat} {st1 st2 st3 st4 st5 : SgBitSt}
    {opB flB : Byte} {rs2_8 rs1_8 a4v rd8 : Nat} {imm : Word}
    (hlen : acc.length < SG_N_UOPS)
    (hinv : SgBootInv h7 h0 acc mtf st1)
    (h7_pc : h7.pc = SG_PV 70)
    (h7_s8 : h7.getReg .x24 = BitVec.ofNat 64 flB.toNat)
    (h7_s9 : h7.getReg .x25 = BitVec.ofNat 64 opB.toNat)
    (hfl_lo : (flB.toNat &&& 128) = 0)
    (hrs2_call : (if (flB.toNat &&& 1) ≠ 0 then sgRegDecode sgTRegCnts mtf st1 else some (0, mtf, st1)) = some (rs2_8, mtf2, st2))
    (hrs1_call : (if (flB.toNat &&& 32) ≠ 0 then do
        let (v, mtf', st') ← sgRegDecode sgTRegCnts mtf2 st2
        some (v, v, mtf', st')
      else some (0, 248, mtf2, st2)) = some (rs1_8, a4v, mtf3, st3))
    (hrd_call : (if (flB.toNat &&& 64) ≠ 0 then some (a4v, mtf3, st3)
      else if (flB.toNat &&& 16) ≠ 0 then sgRegDecode sgTRegCnts mtf3 st3
      else some (0, mtf3, st3)) = some (rd8, mtf4, st4))
    (himm_call : (if (flB.toNat &&& 14) ≠ 0 then do
        let (sym, st) ← sgHuffDec sgTImmCnts sgTImmSyms st4
        let (imm0, st) ←
          if 128 < sym ∧ sym < 161 then do
            let (raw, st) ← sgReadBits (sym - 128) st
            some (sgSextNat raw (sym - 128), st)
          else if sym = 128 then none
          else some ((BitVec.ofNat 8 sym).signExtend 64, st)
        some (imm0 <<< ((776 >>> (flB.toNat &&& 14)) % 64), st)
      else some (0#64, st4)) = some (imm, st5)) :
    ∃ h' k, k ≤ 1222 ∧ Steps emuSignImage h7 k k h' ∧
      h'.pc = SG_PV 103 ∧
      SgBootInv h' h0 (some (sgPackUop opB.toNat rd8 rs1_8 rs2_8 imm) :: acc) mtf4 st5 := by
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
  have hslot_lt_mtf : (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length)).toNat < 0xfd7fe0 := by
    rw [hht]; unfold SG_N_UOPS at hlen; omega
  have hcur_zero : h7.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length)) = 0#64 :=
    hinv.zeroTail acc.length (le_refl _) hlen
  have htr8 : ∀ n : Nat, (BitVec.ofNat 64 n).truncate 8 = BitVec.ofNat 8 n := fun n => by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  -- Step 1: store op at byte 0 & decode rs2 (`SG_PV 70 .. SG_PV 74` → `SG_PV 75`)
  have hobl_op : b_sg_lit_op.res.obligs h7 := by
    simp only [Result.obligs, b_sg_lit_op.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hinv.s0, BitVec.add_zero]
    exact ⟨hmod, hv0⟩
  have st_op := sgVmBlk b_sg_lit_op (by decide) h7 h7_pc hobl_op
  set hop := b_sg_lit_op.res.toState h7
  have hop_mem : ∀ a, hop.getMem a =
      if a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then replaceByte 0#64 0 (BitVec.ofNat 8 opB.toNat)
      else h7.getMem a := by
    intro a
    simp only [hop, Result.toState_getMem, b_sg_lit_op.res, memEval, Addr.eval, E.eval, BinOp.eval,
      StoreKind.merge, hinv.s0, h7_s9, hal0, hbo0, hcur_zero, htr8, BitVec.add_zero]
  have hop_bs : SgBitStAt hop st1 :=
    { posLe := hinv.bs.posLe, bsEq := hinv.bs.bsEq, bufLt := hinv.bs.bufLt, remLe := hinv.bs.remLe,
      s2 := hinv.bs.s2, s3 := hinv.bs.s3, s4 := hinv.bs.s4, a2 := hinv.bs.a2 }
  have hop_blob : SgBlobAt hop := hinv.blob.of_set_uop hlen (fun a hne => by rw [hop_mem, if_neg hne])
  have hop_mtf : SgMtfAt hop mtf := hinv.mtfAt.of_set_uop hlen (fun a hne => by rw [hop_mem, if_neg hne])
  have hreach_r1 :
      ∃ hr1 kr1, kr1 ≤ 268 ∧ Steps emuSignImage h7 kr1 kr1 hr1 ∧
        hr1.pc = SG_PV 75 ∧ rs2_8 < 256 ∧
        hr1.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE ∧
        hr1.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) ∧
        hr1.getReg .x9 = 0xfd8000#64 ∧
        hr1.getReg .x21 = 0xfd6f78#64 ∧
        hr1.getReg .x22 = BitVec.ofNat 64 (0xfd8000 + SG_VM_DATA_BASE) ∧
        hr1.getReg .x24 = BitVec.ofNat 64 flB.toNat ∧
        SgBitStAt hr1 st2 ∧ SgMtfAt hr1 mtf2 ∧
        hr1.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length)) =
          replaceByte (replaceByte 0#64 0 (BitVec.ofNat 8 opB.toNat)) 3 (BitVec.ofNat 8 rs2_8) ∧
        (∀ a : Word, a ≠ SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) →
          (a.toNat < 0xfd7fe0 ∨ 0xfd8000 ≤ a.toNat) → hr1.getMem a = h7.getMem a) := by
    by_cases hf1 : (flB.toNat &&& 1) ≠ 0
    · rw [if_pos hf1] at hrs2_call
      have hop_pc : hop.pc = SG_PV 73 := by
        simp only [hop, Result.toState_pc, b_sg_lit_op.res, E.eval, BinOp.eval, CmpOp.eval, h7_s8]
        rw [byte_flag_eq0 flB.toNat flB.isLt 1 (by decide), decide_eq_false hf1]; decide
      have st_c := sgVmBlk b_sg_lit_r2_call (by decide) hop hop_pc trivial
      set hc := b_sg_lit_r2_call.res.toState hop
      have hc_bs : SgBitStAt hc st1 :=
        { posLe := hop_bs.posLe, bsEq := hop_bs.bsEq, bufLt := hop_bs.bufLt, remLe := hop_bs.remLe,
          s2 := hop_bs.s2, s3 := hop_bs.s3, s4 := hop_bs.s4, a2 := hop_bs.a2 }
      obtain ⟨hm, km, hkm, st_m, hm_pc, hm_a4, hrs2_lt, hm_bs, hm_mtf, hm_boot, hm_out⟩ :=
        step_mtf_reg (h := hc) (retpc := SG_PV 74) (hop_blob.of_mem_eq (fun _ => rfl)) hc_bs (hop_mtf.of_mem_eq (fun _ => rfl))
          hrs2_call rfl hinv.sp hinv.s1 hinv.s6 rfl (by decide)
      have hm_s0 : hm.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := hm_boot.2.1.trans hinv.s0
      have hobl_st : b_sg_lit_r2_st.res.obligs hm := by
        simp only [Result.obligs, b_sg_lit_r2_st.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hm_s0]
        exact ⟨hmod, hv3⟩
      have st_st := sgVmBlk b_sg_lit_r2_st (by decide) hm hm_pc hobl_st
      set hr1 := b_sg_lit_r2_st.res.toState hm
      have hr1_mem : ∀ a, hr1.getMem a =
          if a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then
            replaceByte (hm.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length))) 3 (BitVec.ofNat 8 rs2_8)
          else hm.getMem a := by
        intro a
        simp only [hr1, Result.toState_getMem, b_sg_lit_r2_st.res, memEval, Addr.eval, E.eval, BinOp.eval,
          StoreKind.merge, hm_s0, hal3, hbo3, hm_a4, BitVec.add_zero]
      refine ⟨hr1, 3 + 1 + km + 1, by omega,
        Steps.of_eq (((st_op.trans st_c).trans st_m).trans st_st)
          (by dsimp only [b_sg_lit_op.res, b_sg_lit_r2_call.res, b_sg_lit_r2_st.res])
          (by dsimp only [b_sg_lit_op.res, b_sg_lit_r2_call.res, b_sg_lit_r2_st.res]),
        rfl, hrs2_lt, hm_boot.1.trans hinv.sp, hm_s0, hm_boot.2.2.1.trans hinv.s1,
        hm_boot.2.2.2.2.1.trans hinv.s5, hm_boot.2.2.2.2.2.1.trans hinv.s6,
        hm_boot.2.2.2.2.2.2.1.trans h7_s8,
        { posLe := hm_bs.posLe, bsEq := hm_bs.bsEq, bufLt := hm_bs.bufLt, remLe := hm_bs.remLe,
          s2 := hm_bs.s2, s3 := hm_bs.s3, s4 := hm_bs.s4, a2 := hm_bs.a2 },
        hm_mtf.of_set_uop hlen (fun a hne => by rw [hr1_mem, if_neg hne]), ?_, ?_⟩
      · rw [hr1_mem, if_pos rfl, hm_out _ (Or.inl hslot_lt_mtf), show hc.getMem _ = hop.getMem _ from rfl, hop_mem, if_pos rfl]
      · intro a hne ha; rw [hr1_mem, if_neg hne, hm_out a ha, show hc.getMem a = hop.getMem a from rfl, hop_mem, if_neg hne]
    · rw [if_neg hf1] at hrs2_call
      simp only [Option.some.injEq, Prod.mk.injEq] at hrs2_call
      obtain ⟨rfl, rfl, rfl⟩ := hrs2_call
      have hop_pc : hop.pc = SG_PV 75 := by
        simp only [hop, Result.toState_pc, b_sg_lit_op.res, E.eval, BinOp.eval, CmpOp.eval, h7_s8]
        rw [byte_flag_eq0 flB.toNat flB.isLt 1 (by decide), decide_eq_true (by omega)]; decide
      refine ⟨hop, 3, by omega,
        Steps.of_eq st_op (by dsimp only [b_sg_lit_op.res]) (by dsimp only [b_sg_lit_op.res]),
        hop_pc, by decide, hinv.sp, hinv.s0, hinv.s1, hinv.s5, hinv.s6, h7_s8, hop_bs, hop_mtf, ?_, ?_⟩
      · rw [hop_mem, if_pos rfl]; symm
        exact replaceByte_zero_noop _ 3 (by decide) (by rw [extractByte_replaceByte_ne _ 0 3 _ (by decide) (by decide) (by decide)]; rfl)
      · intro a hne _; rw [hop_mem, if_neg hne]
  obtain ⟨hr1, kr1, hkr1, st_r1, hr1_pc, hrs2_lt, hr1_sp, hr1_s0, hr1_s1, hr1_s5, hr1_s6, hr1_s8, hr1_bs, hr1_mtf, hr1_slot, hr1_out⟩ := hreach_r1
  -- Step 2: decode rs1 (`SG_PV 75 .. SG_PV 79` → `SG_PV 80`)
  have st_r1c := sgVmBlk b_sg_lit_r1_chk (by decide) hr1 hr1_pc trivial
  set hrc1 := b_sg_lit_r1_chk.res.toState hr1
  have hrc1_bs : SgBitStAt hrc1 st2 :=
    { posLe := hr1_bs.posLe, bsEq := hr1_bs.bsEq, bufLt := hr1_bs.bufLt, remLe := hr1_bs.remLe,
      s2 := hr1_bs.s2, s3 := hr1_bs.s3, s4 := hr1_bs.s4, a2 := hr1_bs.a2 }
  have blob_of_out : ∀ {s : MachineState},
      (∀ a : Word, a ≠ SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) →
        (a.toNat < 0xfd7fe0 ∨ 0xfd8000 ≤ a.toNat) → s.getMem a = h7.getMem a) →
      SgBlobAt s := fun {s} hout k hk => by
    simp only [MachineState.getByte]
    rw [hout _ (uops_slot_ne_blob acc.length hlen k hk) (Or.inr (by
      have hlen_d : vmSgData.length = 4753 := vmSgData_len
      have h1 := alignToDword_toNat (BitVec.ofNat 64 (SG_VM_DATA_BASE + k))
      rw [h1]; simp only [SG_VM_DATA_BASE, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega)]; omega))]
    exact hinv.blob k hk
  have hrc1_blob : SgBlobAt hrc1 := blob_of_out hr1_out
  have hreach_rd :
      ∃ hrd krd, krd ≤ 536 ∧ Steps emuSignImage h7 krd krd hrd ∧
        hrd.pc = SG_PV 80 ∧ rs1_8 < 256 ∧ a4v < 256 ∧
        (hrd.getReg .x14).truncate 8 = BitVec.ofNat 8 a4v ∧
        hrd.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE ∧
        hrd.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) ∧
        hrd.getReg .x9 = 0xfd8000#64 ∧
        hrd.getReg .x21 = 0xfd6f78#64 ∧
        hrd.getReg .x22 = BitVec.ofNat 64 (0xfd8000 + SG_VM_DATA_BASE) ∧
        hrd.getReg .x24 = BitVec.ofNat 64 flB.toNat ∧
        SgBitStAt hrd st3 ∧ SgMtfAt hrd mtf3 ∧
        hrd.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length)) =
          replaceByte (replaceByte (replaceByte 0#64 0 (BitVec.ofNat 8 opB.toNat)) 3 (BitVec.ofNat 8 rs2_8)) 2 (BitVec.ofNat 8 rs1_8) ∧
        (∀ a : Word, a ≠ SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) →
          (a.toNat < 0xfd7fe0 ∨ 0xfd8000 ≤ a.toNat) → hrd.getMem a = h7.getMem a) := by
    by_cases hf32 : (flB.toNat &&& 32) ≠ 0
    · rw [if_pos hf32] at hrs1_call
      cases hd1 : sgRegDecode sgTRegCnts mtf2 st2 with
      | none => rw [hd1] at hrs1_call; cases hrs1_call
      | some p =>
        rcases p with ⟨v, mtf', st'⟩
        rw [hd1] at hrs1_call; simp only [Bind.bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hrs1_call
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hrs1_call
        have hrc1_pc : hrc1.pc = SG_PV 78 := by
          simp only [hrc1, Result.toState_pc, b_sg_lit_r1_chk.res, E.eval, BinOp.eval, CmpOp.eval, hr1_s8]
          rw [byte_flag_eq0 flB.toNat flB.isLt 32 (by decide), decide_eq_false hf32]; decide
        have st_c := sgVmBlk b_sg_lit_r1_call (by decide) hrc1 hrc1_pc trivial
        set hc := b_sg_lit_r1_call.res.toState hrc1
        have hc_bs : SgBitStAt hc st2 :=
          { posLe := hrc1_bs.posLe, bsEq := hrc1_bs.bsEq, bufLt := hrc1_bs.bufLt, remLe := hrc1_bs.remLe,
            s2 := hrc1_bs.s2, s3 := hrc1_bs.s3, s4 := hrc1_bs.s4, a2 := hrc1_bs.a2 }
        obtain ⟨hm, km, hkm, st_m, hm_pc, hm_a4, hv_lt, hm_bs, hm_mtf, hm_boot, hm_out⟩ :=
          step_mtf_reg (h := hc) (retpc := SG_PV 79) (hrc1_blob.of_mem_eq (fun _ => rfl)) hc_bs (hr1_mtf.of_mem_eq (fun _ => rfl))
            hd1 rfl hr1_sp hr1_s1 hr1_s6 rfl (by decide)
        have hm_s0 : hm.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := hm_boot.2.1.trans hr1_s0
        have hobl_st : b_sg_lit_r1_st.res.obligs hm := by
          simp only [Result.obligs, b_sg_lit_r1_st.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hm_s0]
          exact ⟨hmod, hv2⟩
        have st_st := sgVmBlk b_sg_lit_r1_st (by decide) hm hm_pc hobl_st
        set hrd := b_sg_lit_r1_st.res.toState hm
        have hrd_mem : ∀ a, hrd.getMem a =
            if a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then
              replaceByte (hm.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length))) 2 (BitVec.ofNat 8 v)
            else hm.getMem a := by
          intro a
          simp only [hrd, Result.toState_getMem, b_sg_lit_r1_st.res, memEval, Addr.eval, E.eval, BinOp.eval,
            StoreKind.merge, hm_s0, hal2, hbo2, hm_a4, BitVec.add_zero]
        refine ⟨hrd, kr1 + 3 + 1 + km + 1, by omega,
          Steps.of_eq ((((st_r1.trans st_r1c).trans st_c).trans st_m).trans st_st)
            (by dsimp only [b_sg_lit_r1_chk.res, b_sg_lit_r1_call.res, b_sg_lit_r1_st.res])
            (by dsimp only [b_sg_lit_r1_chk.res, b_sg_lit_r1_call.res, b_sg_lit_r1_st.res]),
          rfl, hv_lt, hv_lt, hm_a4, hm_boot.1.trans hr1_sp, hm_s0, hm_boot.2.2.1.trans hr1_s1,
          hm_boot.2.2.2.2.1.trans hr1_s5, hm_boot.2.2.2.2.2.1.trans hr1_s6,
          hm_boot.2.2.2.2.2.2.1.trans hr1_s8,
          { posLe := hm_bs.posLe, bsEq := hm_bs.bsEq, bufLt := hm_bs.bufLt, remLe := hm_bs.remLe,
            s2 := hm_bs.s2, s3 := hm_bs.s3, s4 := hm_bs.s4, a2 := hm_bs.a2 },
          hm_mtf.of_set_uop hlen (fun a hne => by rw [hrd_mem, if_neg hne]), ?_, ?_⟩
        · rw [hrd_mem, if_pos rfl, hm_out _ (Or.inl hslot_lt_mtf), show hc.getMem _ = hr1.getMem _ from rfl, hr1_slot]
        · intro a hne ha; rw [hrd_mem, if_neg hne, hm_out a ha, show hc.getMem a = hr1.getMem a from rfl, hr1_out a hne ha]
    · rw [if_neg hf32] at hrs1_call
      simp only [Option.some.injEq, Prod.mk.injEq] at hrs1_call
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hrs1_call
      have hrc1_pc : hrc1.pc = SG_PV 80 := by
        simp only [hrc1, Result.toState_pc, b_sg_lit_r1_chk.res, E.eval, BinOp.eval, CmpOp.eval, hr1_s8]
        rw [byte_flag_eq0 flB.toNat flB.isLt 32 (by decide), decide_eq_true (by omega)]; decide
      refine ⟨hrc1, kr1 + 3, by omega,
        Steps.of_eq (st_r1.trans st_r1c) (by dsimp only [b_sg_lit_r1_chk.res]) (by dsimp only [b_sg_lit_r1_chk.res]),
        hrc1_pc, by decide, by decide, by change (0xfffffffffffffff8#64 : Word).truncate 8 = BitVec.ofNat 8 248; decide,
        hr1_sp, hr1_s0, hr1_s1, hr1_s5, hr1_s6, hr1_s8, hrc1_bs, hr1_mtf, ?_, hr1_out⟩
      change hr1.getMem _ = _; rw [hr1_slot]; symm
      exact replaceByte_zero_noop _ 2 (by decide) (by
        rw [extractByte_replaceByte_ne _ 3 2 _ (by decide) (by decide) (by decide),
            extractByte_replaceByte_ne _ 0 2 _ (by decide) (by decide) (by decide)]; rfl)
  obtain ⟨hrd, krd, hkrd, st_rd, hrd_pc, hrs1_lt, ha4_lt, hrd_a4, hrd_sp, hrd_s0, hrd_s1, hrd_s5, hrd_s6, hrd_s8, hrd_bs, hrd_mtf, hrd_slot, hrd_out⟩ := hreach_rd
  -- Step 3: decode rd (`SG_PV 80 .. SG_PV 85` → `SG_PV 86`)
  have st_rd64 := sgVmBlk b_sg_lit_rd_chk64 (by decide) hrd hrd_pc trivial
  set hr64 := b_sg_lit_rd_chk64.res.toState hrd
  have hr64_s0 : hr64.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := hrd_s0
  have hr64_s8 : hr64.getReg .x24 = BitVec.ofNat 64 flB.toNat := hrd_s8
  have hr64_a4 : (hr64.getReg .x14).truncate 8 = BitVec.ofNat 8 a4v := hrd_a4
  have hreach_imm :
      ∃ hl6 k6, k6 ≤ 805 ∧ Steps emuSignImage h7 k6 k6 hl6 ∧
        hl6.pc = SG_PV 86 ∧ rd8 < 256 ∧
        hl6.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE ∧
        hl6.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) ∧
        hl6.getReg .x9 = 0xfd8000#64 ∧
        hl6.getReg .x21 = 0xfd6f78#64 ∧
        hl6.getReg .x22 = BitVec.ofNat 64 (0xfd8000 + SG_VM_DATA_BASE) ∧
        hl6.getReg .x24 = BitVec.ofNat 64 flB.toNat ∧
        SgBitStAt hl6 st4 ∧ SgMtfAt hl6 mtf4 ∧
        hl6.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length)) =
          replaceByte (replaceByte (replaceByte (replaceByte 0#64 0 (BitVec.ofNat 8 opB.toNat)) 3 (BitVec.ofNat 8 rs2_8)) 2 (BitVec.ofNat 8 rs1_8)) 1 (BitVec.ofNat 8 rd8) ∧
        (∀ a : Word, a ≠ SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) →
          (a.toNat < 0xfd7fe0 ∨ 0xfd8000 ≤ a.toNat) → hl6.getMem a = h7.getMem a) := by
    by_cases hf64 : (flB.toNat &&& 64) ≠ 0
    · rw [if_pos hf64] at hrd_call
      simp only [Option.some.injEq, Prod.mk.injEq] at hrd_call
      obtain ⟨rfl, rfl, rfl⟩ := hrd_call
      have hr64_pc : hr64.pc = SG_PV 85 := by
        simp only [hr64, Result.toState_pc, b_sg_lit_rd_chk64.res, E.eval, BinOp.eval, CmpOp.eval, hrd_s8]
        rw [byte_flag_ne0 flB.toNat flB.isLt 64 (by decide), decide_eq_true hf64]; decide
      have hobl_st : b_sg_lit_rd_st.res.obligs hr64 := by
        simp only [Result.obligs, b_sg_lit_rd_st.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hr64_s0]
        exact ⟨hmod, hv1⟩
      have st_st := sgVmBlk b_sg_lit_rd_st (by decide) hr64 hr64_pc hobl_st
      set hl6 := b_sg_lit_rd_st.res.toState hr64
      have hl6_mem : ∀ a, hl6.getMem a =
          if a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then
            replaceByte (hrd.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length))) 1 (BitVec.ofNat 8 a4v)
          else hrd.getMem a := by
        intro a
        simp only [hl6, Result.toState_getMem, b_sg_lit_rd_st.res, memEval, Addr.eval, E.eval, BinOp.eval,
          StoreKind.merge, hr64_s0, hal1, hbo1, hr64_a4, BitVec.add_zero]; rfl
      refine ⟨hl6, krd + 2 + 1, by omega,
        Steps.of_eq ((st_rd.trans st_rd64).trans st_st)
          (by dsimp only [b_sg_lit_rd_chk64.res, b_sg_lit_rd_st.res])
          (by dsimp only [b_sg_lit_rd_chk64.res, b_sg_lit_rd_st.res]),
        rfl, ha4_lt, hrd_sp, hrd_s0, hrd_s1, hrd_s5, hrd_s6, hrd_s8,
        { posLe := hrd_bs.posLe, bsEq := hrd_bs.bsEq, bufLt := hrd_bs.bufLt, remLe := hrd_bs.remLe,
          s2 := hrd_bs.s2, s3 := hrd_bs.s3, s4 := hrd_bs.s4, a2 := hrd_bs.a2 },
        hrd_mtf.of_set_uop hlen (fun a hne => by rw [hl6_mem, if_neg hne]), ?_, ?_⟩
      · rw [hl6_mem, if_pos rfl, hrd_slot]
      · intro a hne ha; rw [hl6_mem, if_neg hne, hrd_out a hne ha]
    · rw [if_neg hf64] at hrd_call
      have hr64_pc : hr64.pc = SG_PV 82 := by
        simp only [hr64, Result.toState_pc, b_sg_lit_rd_chk64.res, E.eval, BinOp.eval, CmpOp.eval, hrd_s8]
        rw [byte_flag_ne0 flB.toNat flB.isLt 64 (by decide), decide_eq_false hf64]; decide
      have st_rd16 := sgVmBlk b_sg_lit_rd_chk16 (by decide) hr64 hr64_pc trivial
      set hr16 := b_sg_lit_rd_chk16.res.toState hr64
      by_cases hf16 : (flB.toNat &&& 16) ≠ 0
      · rw [if_pos hf16] at hrd_call
        have hr16_pc : hr16.pc = SG_PV 84 := by
          simp only [hr16, Result.toState_pc, b_sg_lit_rd_chk16.res, E.eval, BinOp.eval, CmpOp.eval, hr64_s8]
          rw [byte_flag_eq0 flB.toNat flB.isLt 16 (by decide), decide_eq_false hf16]; decide
        have st_c := sgVmBlk b_sg_lit_rd_call (by decide) hr16 hr16_pc trivial
        set hc := b_sg_lit_rd_call.res.toState hr16
        have hc_bs : SgBitStAt hc st3 :=
          { posLe := hrd_bs.posLe, bsEq := hrd_bs.bsEq, bufLt := hrd_bs.bufLt, remLe := hrd_bs.remLe,
            s2 := hrd_bs.s2, s3 := hrd_bs.s3, s4 := hrd_bs.s4, a2 := hrd_bs.a2 }
        obtain ⟨hm, km, hkm, st_m, hm_pc, hm_a4, hrd_lt, hm_bs, hm_mtf, hm_boot, hm_out⟩ :=
          step_mtf_reg (h := hc) (retpc := SG_PV 85) (blob_of_out (s := hc) hrd_out) hc_bs (hrd_mtf.of_mem_eq (fun _ => rfl))
            hrd_call rfl hrd_sp hrd_s1 hrd_s6 rfl (by decide)
        have hm_s0 : hm.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := hm_boot.2.1.trans hrd_s0
        have hobl_st : b_sg_lit_rd_st.res.obligs hm := by
          simp only [Result.obligs, b_sg_lit_rd_st.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hm_s0]
          exact ⟨hmod, hv1⟩
        have st_st := sgVmBlk b_sg_lit_rd_st (by decide) hm hm_pc hobl_st
        set hl6 := b_sg_lit_rd_st.res.toState hm
        have hl6_mem : ∀ a, hl6.getMem a =
            if a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then
              replaceByte (hm.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length))) 1 (BitVec.ofNat 8 rd8)
            else hm.getMem a := by
          intro a
          simp only [hl6, Result.toState_getMem, b_sg_lit_rd_st.res, memEval, Addr.eval, E.eval, BinOp.eval,
            StoreKind.merge, hm_s0, hal1, hbo1, hm_a4, BitVec.add_zero]
        refine ⟨hl6, krd + 2 + 2 + 1 + km + 1, by omega,
          Steps.of_eq (((((st_rd.trans st_rd64).trans st_rd16).trans st_c).trans st_m).trans st_st)
            (by dsimp only [b_sg_lit_rd_chk64.res, b_sg_lit_rd_chk16.res, b_sg_lit_rd_call.res, b_sg_lit_rd_st.res])
            (by dsimp only [b_sg_lit_rd_chk64.res, b_sg_lit_rd_chk16.res, b_sg_lit_rd_call.res, b_sg_lit_rd_st.res]),
          rfl, hrd_lt, hm_boot.1.trans hrd_sp, hm_s0, hm_boot.2.2.1.trans hrd_s1,
          hm_boot.2.2.2.2.1.trans hrd_s5, hm_boot.2.2.2.2.2.1.trans hrd_s6,
          hm_boot.2.2.2.2.2.2.1.trans hrd_s8,
          { posLe := hm_bs.posLe, bsEq := hm_bs.bsEq, bufLt := hm_bs.bufLt, remLe := hm_bs.remLe,
            s2 := hm_bs.s2, s3 := hm_bs.s3, s4 := hm_bs.s4, a2 := hm_bs.a2 },
          hm_mtf.of_set_uop hlen (fun a hne => by rw [hl6_mem, if_neg hne]), ?_, ?_⟩
        · rw [hl6_mem, if_pos rfl, hm_out _ (Or.inl hslot_lt_mtf), show hc.getMem _ = hrd.getMem _ from rfl, hrd_slot]
        · intro a hne ha; rw [hl6_mem, if_neg hne, hm_out a ha, show hc.getMem a = hrd.getMem a from rfl, hrd_out a hne ha]
      · rw [if_neg hf16] at hrd_call
        simp only [Option.some.injEq, Prod.mk.injEq] at hrd_call
        obtain ⟨rfl, rfl, rfl⟩ := hrd_call
        have hr16_pc : hr16.pc = SG_PV 86 := by
          simp only [hr16, Result.toState_pc, b_sg_lit_rd_chk16.res, E.eval, BinOp.eval, CmpOp.eval, hr64_s8]
          rw [byte_flag_eq0 flB.toNat flB.isLt 16 (by decide), decide_eq_true (by omega)]; decide
        refine ⟨hr16, krd + 2 + 2, by omega,
          Steps.of_eq ((st_rd.trans st_rd64).trans st_rd16)
            (by dsimp only [b_sg_lit_rd_chk64.res, b_sg_lit_rd_chk16.res])
            (by dsimp only [b_sg_lit_rd_chk64.res, b_sg_lit_rd_chk16.res]),
          hr16_pc, by decide, hrd_sp, hrd_s0, hrd_s1, hrd_s5, hrd_s6, hrd_s8,
          { posLe := hrd_bs.posLe, bsEq := hrd_bs.bsEq, bufLt := hrd_bs.bufLt, remLe := hrd_bs.remLe,
            s2 := hrd_bs.s2, s3 := hrd_bs.s3, s4 := hrd_bs.s4, a2 := hrd_bs.a2 },
          hrd_mtf, ?_, hrd_out⟩
        change hrd.getMem _ = _; rw [hrd_slot]; symm
        exact replaceByte_zero_noop _ 1 (by decide) (by
          rw [extractByte_replaceByte_ne _ 2 1 _ (by decide) (by decide) (by decide),
              extractByte_replaceByte_ne _ 3 1 _ (by decide) (by decide) (by decide),
              extractByte_replaceByte_ne _ 0 1 _ (by decide) (by decide) (by decide)]; rfl)
  obtain ⟨hl6, k6, hk6, st_6, hl6_pc, hrd_lt, hl6_sp, hl6_s0, hl6_s1, hl6_s5, hl6_s6, hl6_s8, hl6_bs, hl6_mtf, hl6_slot, hl6_out⟩ := hreach_imm
  -- Step 4: immediate (`SG_PV 86 .. SG_PV 100` → `SG_PV 101`)
  have st_ic0 := sgVmBlk b_sg_lit_imm_chk0 (by decide) hl6 hl6_pc trivial
  set hi0 := b_sg_lit_imm_chk0.res.toState hl6
  have hreach_next :
      ∃ hl8 k8, k8 ≤ 1216 ∧ Steps emuSignImage h7 k8 k8 hl8 ∧
        hl8.pc = SG_PV 101 ∧
        hl8.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE ∧
        hl8.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) ∧
        hl8.getReg .x9 = 0xfd8000#64 ∧
        hl8.getReg .x21 = 0xfd6f78#64 ∧
        hl8.getReg .x22 = BitVec.ofNat 64 (0xfd8000 + SG_VM_DATA_BASE) ∧
        SgBitStAt hl8 st5 ∧ SgMtfAt hl8 mtf4 ∧
        hl8.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length)) = sgPackUop opB.toNat rd8 rs1_8 rs2_8 imm ∧
        (∀ a : Word, a ≠ SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) →
          (a.toNat < 0xfd7fe0 ∨ 0xfd8000 ≤ a.toNat) → hl8.getMem a = h7.getMem a) := by
    by_cases hf14 : (flB.toNat &&& 14) ≠ 0
    · rw [if_pos hf14] at himm_call
      have hi0_pc : hi0.pc = SG_PV 88 := by
        simp only [hi0, Result.toState_pc, b_sg_lit_imm_chk0.res, E.eval, BinOp.eval, CmpOp.eval, hl6_s8]
        rw [byte_flag_eq0 flB.toNat flB.isLt 14 (by decide), decide_eq_false hf14]; decide
      have hi0_bs : SgBitStAt hi0 st4 :=
        { posLe := hl6_bs.posLe, bsEq := hl6_bs.bsEq, bufLt := hl6_bs.bufLt, remLe := hl6_bs.remLe,
          s2 := hl6_bs.s2, s3 := hl6_bs.s3, s4 := hl6_bs.s4, a2 := hl6_bs.a2 }
      have hi0_s8 : hi0.getReg .x24 = BitVec.ofNat 64 (flB.toNat &&& 14) := by
        change (hl6.getReg .x24 &&& 14#64) = _
        rw [hl6_s8]; exact sg_byte_and_14 flB
      obtain ⟨h82, k82, hk82, st_82, h82_pc, h82_a0, h82_sp, h82_s0, h82_s1, h82_s5, h82_s6, h82_bs, h82_mem⟩ :=
        step_boot_imm hi0_pc (blob_of_out hl6_out) hi0_bs hi0_s8 hl6_sp hl6_s0 hl6_s1 hl6_s5 hl6_s6 himm_call
      have hobl_st : b_sg_lit_imm_st.res.obligs h82 := by
        simp only [Result.obligs, b_sg_lit_imm_st.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h82_s0]
        exact ⟨hmod, hv4⟩
      have st_ist := sgVmBlk b_sg_lit_imm_st (by decide) h82 h82_pc hobl_st
      set hl8 := b_sg_lit_imm_st.res.toState h82
      have hl8_mem : ∀ a, hl8.getMem a =
          if a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then
            replaceWord32 (hl6.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length))) 1 (imm.truncate 32)
          else hl6.getMem a := by
        intro a
        simp only [hl8, Result.toState_getMem, b_sg_lit_imm_st.res, memEval, Addr.eval, E.eval, BinOp.eval,
          StoreKind.merge, h82_s0, hal4, hwo4, h82_a0, BitVec.add_zero, h82_mem]; rfl
      refine ⟨hl8, k6 + 2 + k82 + 1, by omega,
        Steps.of_eq (((st_6.trans st_ic0).trans st_82).trans st_ist)
          (by dsimp only [b_sg_lit_imm_chk0.res, b_sg_lit_imm_st.res])
          (by dsimp only [b_sg_lit_imm_chk0.res, b_sg_lit_imm_st.res]),
        rfl, h82_sp, h82_s0, h82_s1, h82_s5, h82_s6,
        { posLe := h82_bs.posLe, bsEq := h82_bs.bsEq, bufLt := h82_bs.bufLt, remLe := h82_bs.remLe,
          s2 := h82_bs.s2, s3 := h82_bs.s3, s4 := h82_bs.s4, a2 := h82_bs.a2 },
        hl6_mtf.of_set_uop hlen (fun a hne => by rw [hl8_mem, if_neg hne]), ?_, ?_⟩
      · rw [hl8_mem, if_pos rfl, hl6_slot]
        simpa only [htr8] using replace_bytes_word_eq_sgPackUop 0#64 opB.toNat rd8 rs1_8 rs2_8 opB.isLt hrd_lt hrs1_lt hrs2_lt imm
      · intro a hne ha; rw [hl8_mem, if_neg hne, hl6_out a hne ha]
    · rw [if_neg hf14] at himm_call
      simp only [Option.some.injEq, Prod.mk.injEq] at himm_call
      obtain ⟨rfl, rfl⟩ := himm_call
      have hi0_pc : hi0.pc = SG_PV 101 := by
        simp only [hi0, Result.toState_pc, b_sg_lit_imm_chk0.res, E.eval, BinOp.eval, CmpOp.eval, hl6_s8]
        rw [byte_flag_eq0 flB.toNat flB.isLt 14 (by decide), decide_eq_true (by omega)]; decide
      refine ⟨hi0, k6 + 2, by omega,
        Steps.of_eq (st_6.trans st_ic0) (by dsimp only [b_sg_lit_imm_chk0.res]) (by dsimp only [b_sg_lit_imm_chk0.res]),
        hi0_pc, hl6_sp, hl6_s0, hl6_s1, hl6_s5, hl6_s6,
        { posLe := hl6_bs.posLe, bsEq := hl6_bs.bsEq, bufLt := hl6_bs.bufLt, remLe := hl6_bs.remLe,
          s2 := hl6_bs.s2, s3 := hl6_bs.s3, s4 := hl6_bs.s4, a2 := hl6_bs.a2 },
        hl6_mtf, ?_, hl6_out⟩
      change hl6.getMem _ = _; rw [hl6_slot]
      have hpk := replace_bytes_word_eq_sgPackUop 0#64 opB.toNat rd8 rs1_8 rs2_8 opB.isLt hrd_lt hrs1_lt hrs2_lt 0#64
      simp only [htr8] at hpk; rw [← hpk]; symm
      exact replaceWord32_1_zero_noop _ (by
        rw [extractWord32_1_replaceByte_lo _ 1 _ (by decide),
            extractWord32_1_replaceByte_lo _ 2 _ (by decide),
            extractWord32_1_replaceByte_lo _ 3 _ (by decide),
            extractWord32_1_replaceByte_lo _ 0 _ (by decide)]; rfl)
  obtain ⟨hl8, k8, hk8, st_8, hl8_pc, hl8_sp, hl8_s0, hl8_s1, hl8_s5, hl8_s6, hl8_bs, hl8_mtf, hl8_slot, hl8_out⟩ := hreach_next
  -- Step 5: advance x8 by 8 and fall through to `SG_PV 103` (`SG_PV 101..102`)
  have st_nxt := sgVmBlk b_sg_lit_next (by decide) hl8 hl8_pc trivial
  set h9 := b_sg_lit_next.res.toState hl8
  have h9_s0 : h9.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * (acc.length + 1)) := by
    change hl8.getReg .x8 + 8#64 = _
    rw [hl8_s0, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h9_pc : h9.pc = SG_PV 103 := by
    simp only [h9, Result.toState_pc, b_sg_lit_next.res, E.eval, CmpOp.eval, hl8_bs.a2]; decide
  refine ⟨h9, k8 + 2, by omega,
    Steps.of_eq (st_8.trans st_nxt) (by dsimp only [b_sg_lit_next.res]) (by dsimp only [b_sg_lit_next.res]),
    h9_pc, {
      lenLe := by simp; omega
      sp := hl8_sp, s0 := h9_s0, s1 := hl8_s1, s5 := hl8_s5, s6 := hl8_s6
      blob := blob_of_out hl8_out
      mtfAt := hl8_mtf
      bs := { posLe := hl8_bs.posLe, bsEq := hl8_bs.bsEq, bufLt := hl8_bs.bufLt, remLe := hl8_bs.remLe,
              s2 := hl8_bs.s2, s3 := hl8_bs.s3, s4 := hl8_bs.s4, a2 := hl8_bs.a2 }
      uops := fun i hi => by
        change hl8.getMem _ = _
        simp only [List.length_cons] at hi
        by_cases heq : i = acc.length
        · subst heq
          rw [hl8_slot, List.reverse_cons, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [List.length_reverse])]
          simp [List.length_reverse, optWordVal]
        · have hlt : i < acc.length := by omega
          have hilt_mtf : (SG_VM_UOPS + BitVec.ofNat 64 (8 * i)).toNat < 0xfd7fe0 := by
            rw [uops_slot_toNat i (by omega)]; unfold SG_N_UOPS at hlen; omega
          rw [hl8_out _ (uops_slot_ne_earlier acc.length i hlt hlen) (Or.inl hilt_mtf)]
          rw [List.reverse_cons, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [List.length_reverse]; exact hlt)]
          rw [← List.getD_eq_getElem?_getD]
          exact hinv.uops i hlt
      zeroTail := fun i hi1 hi2 => by
        change hl8.getMem _ = _
        have hilt_mtf : (SG_VM_UOPS + BitVec.ofNat 64 (8 * i)).toNat < 0xfd7fe0 := by
          rw [uops_slot_toNat i hi2]; unfold SG_N_UOPS at hi2; omega
        rw [hl8_out _ (uops_slot_ne_later acc.length i (by simp at hi1; omega) hi2) (Or.inl hilt_mtf)]
        exact hinv.zeroTail i (by simp at hi1; omega) hi2
      outM := fun a ha => by
        change hl8.getMem a = _
        have ha' : a.toNat < 0xfd7fe0 ∨ 0xfd8000 ≤ a.toNat := by
          rcases ha with hlt | hge
          · left; unfold VM_LO at hlt; omega
          · right; exact hge
        rw [hl8_out a (uops_slot_ne_outside acc.length hlen ha) ha']
        exact hinv.outM a ha }⟩

/-! ### 5b. Main boot loop (`sg_step_boot_loop`: SKIP + Biased LZ77 + LIT) -/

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

private theorem sgDecodeAux_zero (tTagCnts tRegCnts tImmCnts tImmSyms tagInfo : List Byte)
    (fuel : Nat) (st : SgBitSt) (mtf : List Nat) (acc : List (Option Word)) :
    sgDecodeAux tTagCnts tRegCnts tImmCnts tImmSyms tagInfo fuel 0 st mtf acc =
      (if st.pos = SG_BLOB_PAD_LEN then some acc.reverse else none) := by
  cases fuel <;> rfl

private theorem sgDecodeAux_zero_succ (tTagCnts tRegCnts tImmCnts tImmSyms tagInfo : List Byte)
    (r : Nat) (st : SgBitSt) (mtf : List Nat) (acc : List (Option Word)) :
    sgDecodeAux tTagCnts tRegCnts tImmCnts tImmSyms tagInfo 0 (r + 1) st mtf acc = none := rfl

private theorem sgDecodeAux_succ (tTagCnts tRegCnts tImmCnts tImmSyms tagInfo : List Byte)
    (f r : Nat) (st : SgBitSt) (mtf : List Nat) (acc : List (Option Word)) :
    sgDecodeAux tTagCnts tRegCnts tImmCnts tImmSyms tagInfo (f + 1) (r + 1) st mtf acc = (do
      let (tid, st) ← sgHuffDecOrd tTagCnts st
      let opB ← tagInfo[tid]?
      let flB ← tagInfo[SG_N_TAGS + tid]?
      let op := opB.toNat
      let flags := flB.toNat
      if (flags &&& 128) ≠ 0 then
        let db := flags &&& 15
        do
          let (d0, st) ← sgReadBits db st
          let d := d0 + 1
          let opLo := op &&& 15
          if opLo = 0 then
            if d > r + 1 then none
            else sgDecodeAux tTagCnts tRegCnts tImmCnts tImmSyms tagInfo f (r + 1 - d) st mtf (List.replicate d none ++ acc)
          else
            if opLo > r + 1 ∨ d = 0 ∨ d > acc.length then none
            else do
              let k := op >>> 4
              let bias : Word := (BitVec.ofNat 64 k <<< 35) ||| (BitVec.ofNat 64 (flags &&& 64) <<< ((flags ||| 5) % 64))
              let acc' ← sgLzCopy bias opLo d acc
              sgDecodeAux tTagCnts tRegCnts tImmCnts tImmSyms tagInfo f (r + 1 - opLo) st mtf acc'
      else do
        let (rs2_8, mtf, st) ← if (flags &&& 1) ≠ 0 then sgRegDecode tRegCnts mtf st else some (0, mtf, st)
        let (rs1_8, a4, mtf, st) ←
          if (flags &&& 32) ≠ 0 then do
            let (v, mtf', st') ← sgRegDecode tRegCnts mtf st
            some (v, v, mtf', st')
          else some (0, 248, mtf, st)
        let (rd8, mtf, st) ←
          if (flags &&& 64) ≠ 0 then some (a4, mtf, st)
          else if (flags &&& 16) ≠ 0 then sgRegDecode tRegCnts mtf st
          else some (0, mtf, st)
        let (imm, st) ←
          if (flags &&& 14) ≠ 0 then do
            let (sym, st) ← sgHuffDec tImmCnts tImmSyms st
            let (imm0, st) ←
              if 128 < sym ∧ sym < 161 then do
                let (raw, st) ← sgReadBits (sym - 128) st
                some (sgSextNat raw (sym - 128), st)
              else if sym = 128 then none
              else some ((BitVec.ofNat 8 sym).signExtend 64, st)
            some (imm0 <<< ((776 >>> (flags &&& 14)) % 64), st)
          else some (0#64, st)
        sgDecodeAux tTagCnts tRegCnts tImmCnts tImmSyms tagInfo f r st mtf (some (sgPackUop op rd8 rs1_8 rs2_8 imm) :: acc)) := rfl

private theorem sgDecodeAux_lit_split (tTagCnts tRegCnts tImmCnts tImmSyms tagInfo : List Byte)
    (f r : Nat) (st1 : SgBitSt) (mtf : List Nat) (acc : List (Option Word)) (opB flB : Byte) (out : List (Option Word))
    (hfl_hi : ¬ (flB.toNat &&& 128) ≠ 0)
    (hdec : (let op := opB.toNat; let flags := flB.toNat;
      if (flags &&& 128) ≠ 0 then
        let db := flags &&& 15
        do
          let (d0, st) ← sgReadBits db st1
          let d := d0 + 1
          let opLo := op &&& 15
          if opLo = 0 then
            if d > r + 1 then none
            else sgDecodeAux tTagCnts tRegCnts tImmCnts tImmSyms tagInfo f (r + 1 - d) st mtf (List.replicate d none ++ acc)
          else
            if opLo > r + 1 ∨ d = 0 ∨ d > acc.length then none
            else do
              let k := op >>> 4
              let bias : Word := (BitVec.ofNat 64 k <<< 35) ||| (BitVec.ofNat 64 (flags &&& 64) <<< ((flags ||| 5) % 64))
              let acc' ← sgLzCopy bias opLo d acc
              sgDecodeAux tTagCnts tRegCnts tImmCnts tImmSyms tagInfo f (r + 1 - opLo) st mtf acc'
      else do
        let (rs2_8, mtf, st) ← if (flags &&& 1) ≠ 0 then sgRegDecode tRegCnts mtf st1 else some (0, mtf, st1)
        let (rs1_8, a4, mtf, st) ←
          if (flags &&& 32) ≠ 0 then do
            let (v, mtf', st') ← sgRegDecode tRegCnts mtf st
            some (v, v, mtf', st')
          else some (0, 248, mtf, st)
        let (rd8, mtf, st) ←
          if (flags &&& 64) ≠ 0 then some (a4, mtf, st)
          else if (flags &&& 16) ≠ 0 then sgRegDecode tRegCnts mtf st
          else some (0, mtf, st)
        let (imm, st) ←
          if (flags &&& 14) ≠ 0 then do
            let (sym, st) ← sgHuffDec tImmCnts tImmSyms st
            let (imm0, st) ←
              if 128 < sym ∧ sym < 161 then do
                let (raw, st) ← sgReadBits (sym - 128) st
                some (sgSextNat raw (sym - 128), st)
              else if sym = 128 then none
              else some ((BitVec.ofNat 8 sym).signExtend 64, st)
            some (imm0 <<< ((776 >>> (flags &&& 14)) % 64), st)
          else some (0#64, st)
        sgDecodeAux tTagCnts tRegCnts tImmCnts tImmSyms tagInfo f r st mtf (some (sgPackUop op rd8 rs1_8 rs2_8 imm) :: acc)) = some out) :
    ∃ rs2_8 mtf2 st2 rs1_8 a4v mtf3 st3 rd8 mtf4 st4 imm st5,
      (if (flB.toNat &&& 1) ≠ 0 then sgRegDecode tRegCnts mtf st1 else some (0, mtf, st1)) = some (rs2_8, mtf2, st2) ∧
      (if (flB.toNat &&& 32) ≠ 0 then do
          let (v, mtf', st') ← sgRegDecode tRegCnts mtf2 st2
          some (v, v, mtf', st')
        else some (0, 248, mtf2, st2)) = some (rs1_8, a4v, mtf3, st3) ∧
      (if (flB.toNat &&& 64) ≠ 0 then some (a4v, mtf3, st3)
        else if (flB.toNat &&& 16) ≠ 0 then sgRegDecode tRegCnts mtf3 st3
        else some (0, mtf3, st3)) = some (rd8, mtf4, st4) ∧
      (if (flB.toNat &&& 14) ≠ 0 then do
          let (sym, st) ← sgHuffDec tImmCnts tImmSyms st4
          let (imm0, st) ←
            if 128 < sym ∧ sym < 161 then do
              let (raw, st) ← sgReadBits (sym - 128) st
              some (sgSextNat raw (sym - 128), st)
            else if sym = 128 then none
            else some ((BitVec.ofNat 8 sym).signExtend 64, st)
          some (imm0 <<< ((776 >>> (flB.toNat &&& 14)) % 64), st)
        else some (0#64, st4)) = some (imm, st5) ∧
      sgDecodeAux tTagCnts tRegCnts tImmCnts tImmSyms tagInfo f r st5 mtf4
        (some (sgPackUop opB.toNat rd8 rs1_8 rs2_8 imm) :: acc) = some out := by
  dsimp only at hdec
  rw [if_neg hfl_hi] at hdec
  have hbind : ∀ {α : Type} (x : Option α) (k : α → Option (List (Option Word))),
      (x >>= k) = some out → ∃ a, x = some a ∧ k a = some out := by
    intro α x k hx; cases x with | none => cases hx | some a => exact ⟨a, rfl, hx⟩
  -- Pull out rs2_8, mtf2, st2
  have hrs2_ex : ∃ rs2_8 mtf2 st2,
      (if (flB.toNat &&& 1) ≠ 0 then sgRegDecode tRegCnts mtf st1 else some (0, mtf, st1)) = some (rs2_8, mtf2, st2) ∧
      (do
        let (rs1_8, a4, mtf, st) ←
          if (flB.toNat &&& 32) ≠ 0 then do
            let (v, mtf', st') ← sgRegDecode tRegCnts mtf2 st2
            some (v, v, mtf', st')
          else some (0, 248, mtf2, st2)
        let (rd8, mtf, st) ←
          if (flB.toNat &&& 64) ≠ 0 then some (a4, mtf, st)
          else if (flB.toNat &&& 16) ≠ 0 then sgRegDecode tRegCnts mtf st
          else some (0, mtf, st)
        let (imm, st) ←
          if (flB.toNat &&& 14) ≠ 0 then do
            let (sym, st) ← sgHuffDec tImmCnts tImmSyms st
            let (imm0, st) ←
              if 128 < sym ∧ sym < 161 then do
                let (raw, st) ← sgReadBits (sym - 128) st
                some (sgSextNat raw (sym - 128), st)
              else if sym = 128 then none
              else some ((BitVec.ofNat 8 sym).signExtend 64, st)
            some (imm0 <<< ((776 >>> (flB.toNat &&& 14)) % 64), st)
          else some (0#64, st)
        sgDecodeAux tTagCnts tRegCnts tImmCnts tImmSyms tagInfo f r st mtf (some (sgPackUop opB.toNat rd8 rs1_8 rs2_8 imm) :: acc)) = some out := by
    by_cases h1 : (flB.toNat &&& 1) ≠ 0
    · simp only [if_pos h1] at hdec ⊢
      obtain ⟨⟨v, m, s⟩, h, hk⟩ := hbind _ _ hdec; exact ⟨v, m, s, h, hk⟩
    · simp only [if_neg h1] at hdec ⊢; exact ⟨0, mtf, st1, rfl, hdec⟩
  obtain ⟨rs2_8, mtf2, st2, hrs2, hdec2⟩ := hrs2_ex
  -- Pull out rs1_8, a4v, mtf3, st3
  have hrs1_ex : ∃ rs1_8 a4v mtf3 st3,
      (if (flB.toNat &&& 32) ≠ 0 then do
          let (v, mtf', st') ← sgRegDecode tRegCnts mtf2 st2
          some (v, v, mtf', st')
        else some (0, 248, mtf2, st2)) = some (rs1_8, a4v, mtf3, st3) ∧
      (do
        let (rd8, mtf, st) ←
          if (flB.toNat &&& 64) ≠ 0 then some (a4v, mtf3, st3)
          else if (flB.toNat &&& 16) ≠ 0 then sgRegDecode tRegCnts mtf3 st3
          else some (0, mtf3, st3)
        let (imm, st) ←
          if (flB.toNat &&& 14) ≠ 0 then do
            let (sym, st) ← sgHuffDec tImmCnts tImmSyms st
            let (imm0, st) ←
              if 128 < sym ∧ sym < 161 then do
                let (raw, st) ← sgReadBits (sym - 128) st
                some (sgSextNat raw (sym - 128), st)
              else if sym = 128 then none
              else some ((BitVec.ofNat 8 sym).signExtend 64, st)
            some (imm0 <<< ((776 >>> (flB.toNat &&& 14)) % 64), st)
          else some (0#64, st)
        sgDecodeAux tTagCnts tRegCnts tImmCnts tImmSyms tagInfo f r st mtf (some (sgPackUop opB.toNat rd8 rs1_8 rs2_8 imm) :: acc)) = some out := by
    by_cases h32 : (flB.toNat &&& 32) ≠ 0
    · simp only [if_pos h32] at hdec2 ⊢
      obtain ⟨⟨v, m, s⟩, h, hk⟩ := hbind _ _ hdec2
      rw [h, opt_bind_some]; exact ⟨v, v, m, s, rfl, hk⟩
    · simp only [if_neg h32] at hdec2 ⊢; exact ⟨0, 248, mtf2, st2, rfl, hdec2⟩
  obtain ⟨rs1_8, a4v, mtf3, st3, hrs1, hdec3⟩ := hrs1_ex
  -- Pull out rd8, mtf4, st4
  have hrd_ex : ∃ rd8 mtf4 st4,
      (if (flB.toNat &&& 64) ≠ 0 then some (a4v, mtf3, st3)
        else if (flB.toNat &&& 16) ≠ 0 then sgRegDecode tRegCnts mtf3 st3
        else some (0, mtf3, st3)) = some (rd8, mtf4, st4) ∧
      (do
        let (imm, st) ←
          if (flB.toNat &&& 14) ≠ 0 then do
            let (sym, st) ← sgHuffDec tImmCnts tImmSyms st4
            let (imm0, st) ←
              if 128 < sym ∧ sym < 161 then do
                let (raw, st) ← sgReadBits (sym - 128) st
                some (sgSextNat raw (sym - 128), st)
              else if sym = 128 then none
              else some ((BitVec.ofNat 8 sym).signExtend 64, st)
            some (imm0 <<< ((776 >>> (flB.toNat &&& 14)) % 64), st)
          else some (0#64, st4)
        sgDecodeAux tTagCnts tRegCnts tImmCnts tImmSyms tagInfo f r st mtf4 (some (sgPackUop opB.toNat rd8 rs1_8 rs2_8 imm) :: acc)) = some out := by
    by_cases h64 : (flB.toNat &&& 64) ≠ 0
    · simp only [if_pos h64] at hdec3 ⊢; exact ⟨a4v, mtf3, st3, rfl, hdec3⟩
    · simp only [if_neg h64] at hdec3 ⊢
      by_cases h16 : (flB.toNat &&& 16) ≠ 0
      · simp only [if_pos h16] at hdec3 ⊢
        obtain ⟨⟨v, m, s⟩, h, hk⟩ := hbind _ _ hdec3; exact ⟨v, m, s, h, hk⟩
      · simp only [if_neg h16] at hdec3 ⊢; exact ⟨0, mtf3, st3, rfl, hdec3⟩
  obtain ⟨rd8, mtf4, st4, hrd, hdec4⟩ := hrd_ex
  -- Pull out imm, st5
  have himm_ex : ∃ imm st5,
      (if (flB.toNat &&& 14) ≠ 0 then do
          let (sym, st) ← sgHuffDec tImmCnts tImmSyms st4
          let (imm0, st) ←
            if 128 < sym ∧ sym < 161 then do
              let (raw, st) ← sgReadBits (sym - 128) st
              some (sgSextNat raw (sym - 128), st)
            else if sym = 128 then none
            else some ((BitVec.ofNat 8 sym).signExtend 64, st)
          some (imm0 <<< ((776 >>> (flB.toNat &&& 14)) % 64), st)
        else some (0#64, st4)) = some (imm, st5) ∧
      sgDecodeAux tTagCnts tRegCnts tImmCnts tImmSyms tagInfo f r st5 mtf4
        (some (sgPackUop opB.toNat rd8 rs1_8 rs2_8 imm) :: acc) = some out := by
    by_cases h14 : (flB.toNat &&& 14) ≠ 0
    · simp only [if_pos h14] at hdec4 ⊢
      obtain ⟨⟨sym, stA⟩, hs, hk1⟩ := hbind _ _ hdec4
      rw [hs, opt_bind_some]; dsimp only
      by_cases hw : 128 < sym ∧ sym < 161
      · simp only [if_pos hw] at hk1 ⊢
        obtain ⟨⟨raw, stB⟩, hr, hk2⟩ := hbind _ _ hk1
        rw [hr, opt_bind_some]; dsimp only
        exact ⟨_, stB, rfl, hk2⟩
      · simp only [if_neg hw] at hk1 ⊢
        by_cases h128 : sym = 128
        · simp only [if_pos h128] at hk1; cases hk1
        · simp only [if_neg h128] at hk1 ⊢
          exact ⟨_, stA, rfl, hk1⟩
    · simp only [if_neg h14] at hdec4 ⊢; exact ⟨0#64, st4, rfl, hdec4⟩
  obtain ⟨imm, st5, himm, hdec5⟩ := himm_ex
  exact ⟨rs2_8, mtf2, st2, rs1_8, a4v, mtf3, st3, rd8, mtf4, st4, imm, st5, hrs2, hrs1, hrd, himm, hdec5⟩

private theorem sg_step_boot_loop {h0 : MachineState} :
    ∀ (fuel rem : Nat) (h : MachineState) (acc : List (Option Word)) (mtf : List Nat) (st : SgBitSt) (out : List (Option Word)),
      acc.length + rem = SG_N_UOPS →
      sgDecodeAux sgTTagCnts sgTRegCnts sgTImmCnts sgTImmSyms sgTagInfo fuel rem st mtf acc = some out →
      SgBootInv h h0 acc mtf st →
      (h.pc = SG_PV 103 ∨ h.pc = SG_PV 10 ∧ 0 < rem) →
      ∃ h' k mtf' st', k ≤ 1377 * (fuel + 1) ∧ Steps emuSignImage h k k h' ∧
        h'.pc = SG_PV 104 ∧
        SgBootInv h' h0 out.reverse mtf' st' ∧ out.length = SG_N_UOPS ∧ st'.pos = SG_BLOB_PAD_LEN := by
  intro fuel
  induction fuel with
  | zero =>
    intro rem h acc mtf st out hsum hdec hinv hpc
    cases rem with
    | zero =>
      rw [sgDecodeAux_zero] at hdec
      have hpos : st.pos = SG_BLOB_PAD_LEN := by
        by_contra hn; rw [if_neg hn] at hdec; cases hdec
      rw [if_pos hpos] at hdec; cases hdec
      have hpc : h.pc = SG_PV 103 := hpc.resolve_right (by simp)
      have st1 := sgVmBlk b_sg_bl_chk (by decide) h hpc trivial
      set h1 := b_sg_bl_chk.res.toState h
      have h1_pc : h1.pc = SG_PV 104 := by
        simp only [h1, Result.toState_pc, b_sg_bl_chk.res, E.eval, CmpOp.eval, hinv.s0, hinv.s5]
        have heq : acc.length = SG_N_UOPS := by omega
        rw [heq]; decide
      refine ⟨h1, 1, mtf, st, by omega, st1, h1_pc, ?_, by simp; omega, hpos⟩
      rw [List.reverse_reverse]
      exact { lenLe := hinv.lenLe, sp := hinv.sp, s0 := hinv.s0, s1 := hinv.s1, s5 := hinv.s5, s6 := hinv.s6,
              blob := hinv.blob, mtfAt := hinv.mtfAt,
              bs := { posLe := hinv.bs.posLe, bsEq := hinv.bs.bsEq, bufLt := hinv.bs.bufLt,
                      remLe := hinv.bs.remLe, s2 := hinv.bs.s2, s3 := hinv.bs.s3, s4 := hinv.bs.s4, a2 := hinv.bs.a2 },
              uops := hinv.uops, zeroTail := hinv.zeroTail, outM := hinv.outM }
    | succ r => rw [sgDecodeAux_zero_succ] at hdec; cases hdec
  | succ f ih =>
    intro rem h acc mtf st out hsum hdec hinv hpc
    cases rem with
    | zero =>
      rw [sgDecodeAux_zero] at hdec
      have hpos : st.pos = SG_BLOB_PAD_LEN := by
        by_contra hn; rw [if_neg hn] at hdec; cases hdec
      rw [if_pos hpos] at hdec; cases hdec
      have hpc : h.pc = SG_PV 103 := hpc.resolve_right (by simp)
      have st1 := sgVmBlk b_sg_bl_chk (by decide) h hpc trivial
      set h1 := b_sg_bl_chk.res.toState h
      have h1_pc : h1.pc = SG_PV 104 := by
        simp only [h1, Result.toState_pc, b_sg_bl_chk.res, E.eval, CmpOp.eval, hinv.s0, hinv.s5]
        have heq : acc.length = SG_N_UOPS := by omega
        rw [heq]; decide
      refine ⟨h1, 1, mtf, st, by omega, st1, h1_pc, ?_, by simp; omega, hpos⟩
      rw [List.reverse_reverse]
      exact { lenLe := hinv.lenLe, sp := hinv.sp, s0 := hinv.s0, s1 := hinv.s1, s5 := hinv.s5, s6 := hinv.s6,
              blob := hinv.blob, mtfAt := hinv.mtfAt,
              bs := { posLe := hinv.bs.posLe, bsEq := hinv.bs.bsEq, bufLt := hinv.bs.bufLt,
                      remLe := hinv.bs.remLe, s2 := hinv.bs.s2, s3 := hinv.bs.s3, s4 := hinv.bs.s4, a2 := hinv.bs.a2 },
              uops := hinv.uops, zeroTail := hinv.zeroTail, outM := hinv.outM }
    | succ r =>
      have hlen : acc.length < SG_N_UOPS := by omega
      set h1 := b_sg_bl_chk.res.toState h
      have h1_pc : h1.pc = SG_PV 10 := by
        simp only [h1, Result.toState_pc, b_sg_bl_chk.res, E.eval, CmpOp.eval, hinv.s0, hinv.s5]
        have hult : BitVec.ult (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length)) 0xfd6f78#64 = true := by
          simp only [BitVec.ult, SG_VM_UOPS, SG_N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_true_eq]
          simp only [SG_N_UOPS] at hlen; omega
        rw [hult]; decide
      have hchk : ∃ c, c ≤ 1 ∧ Steps emuSignImage h c c h1 := by
        rcases hpc with hp | ⟨hp, _⟩
        · exact ⟨1, le_rfl, sgVmBlk b_sg_bl_chk (by decide) h hp trivial⟩
        · have heq : h = h1 :=
            ShrincsGolfCandidate.M167_2832.Machine.Rv.MachineState.ext'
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
            have st2 := sgVmBlk b_sg_bl_tag (by decide) h1 h1_pc trivial
            set h2 := b_sg_bl_tag.res.toState h1
            have h2_a0 : h2.getReg .x10 = BitVec.ofNat 64 (SG_VM_DATA_BASE + SG_OFF_T_TAG) := by
              change h.getReg .x2 + BitVec.ofNat 64 SG_OFF_T_TAG = _
              rw [hinv.sp]; decide
            have h2_bs : SgBitStAt h2 st :=
              { posLe := hinv.bs.posLe, bsEq := hinv.bs.bsEq, bufLt := hinv.bs.bufLt,
                remLe := hinv.bs.remLe, s2 := hinv.bs.s2, s3 := hinv.bs.s3, s4 := hinv.bs.s4, a2 := hinv.bs.a2 }
            obtain ⟨h3, kt, hkt, st3, h3_pc, _, h3_a3, htid_lt, h3_bs, h3_boot, h3_mem⟩ :=
              step_huff_dec true SG_OFF_T_TAG SG_MAX_HLEN_TAG [] (by decide) (by rw [vmSgData_len]; decide)
                sumBytes_tTag (fun _ => by rw [vmSgData_len]; decide) (fun h => by cases h)
                (retpc := SG_PV 12) (hinv.blob.of_mem_eq (h' := h2) (fun _ => rfl)) h2_bs htag rfl h2_a0 rfl (by decide)
            simp only [↓reduceIte] at h3_a3
            have htid_tag : SG_N_TAGS + tid < sgTagInfo.length := (List.getElem?_eq_some_iff.mp hfl).1
            have hti_len : sgTagInfo.length = 2 * SG_N_TAGS := by
              simp [sgTagInfo, vmSgData_len, SG_OFF_TAG_INFO, SG_N_TAGS]
            have h4_blob : SgBlobAt h3 := hinv.blob.of_mem_eq h3_mem
            have h_op_at : vmSgData[SG_OFF_TAG_INFO + tid]? = some opB := by
              have hlt : tid < 2 * SG_N_TAGS := by omega
              rw [← hop]; unfold sgTagInfo; rw [List.getElem?_take_of_lt hlt, List.getElem?_drop]
            have h_fl_at : vmSgData[SG_OFF_TAG_INFO + (SG_N_TAGS + tid)]? = some flB := by
              have hlt : SG_N_TAGS + tid < 2 * SG_N_TAGS := by omega
              rw [← hfl]; unfold sgTagInfo; rw [List.getElem?_take_of_lt hlt, List.getElem?_drop]
            have h5_st : Steps emuSignImage h3 1 1 (h3.setReg .x25 (BitVec.ofNat 64 opB.toNat) |>.setPC (SG_PV 13)) := by
              have haddr : h3.getReg .x13 + signExtend12 46#12 = BitVec.ofNat 64 (SG_VM_DATA_BASE + (SG_OFF_TAG_INFO + tid)) := by
                rw [h3_a3, show signExtend12 46#12 = 46#64 from by decide]
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE, SG_OFF_T_TAG, SG_OFF_TAG_INFO]
                unfold SG_N_TAGS at hti_len htid_tag; omega
              have hpos_op : SG_OFF_TAG_INFO + tid < vmSgData.length := by
                rw [vmSgData_len]; unfold SG_OFF_TAG_INFO; unfold SG_N_TAGS at hti_len htid_tag; omega
              have hval : h3.getByte (h3.getReg .x13 + signExtend12 46#12) = opB := by
                rw [haddr, h4_blob _ hpos_op]
                exact Option.some.inj ((List.getElem?_eq_getElem hpos_op).symm.trans h_op_at)
              have hv : accessValid (h3.getReg .x13 + signExtend12 46#12) 1 = true := by
                rw [haddr]; exact blob_addr_valid _ hpos_op
              have hf : fetch emuSignImage h3 = some (.base (.LBU .x25 .x13 46#12)) := by
                rw [sgVm_fetch_word 12 0x02e6cc83#32 (by decide) h3 h3_pc]; rfl
              have st := sg_Steps_of_lbu hf hv
              rw [hval] at st
              have hz : opB.zeroExtend 64 = BitVec.ofNat 64 opB.toNat := by
                apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := opB.isLt; omega : opB.toNat < 2 ^ 64)]
              rw [hz, show h3.pc + 4#64 = SG_PV 13 by rw [h3_pc]; decide] at st; exact st
            set h5 := (h3.setReg .x25 (BitVec.ofNat 64 opB.toNat)).setPC (SG_PV 13)
            have h6_st : Steps emuSignImage h5 1 1 (h5.setReg .x24 (flB.signExtend 64) |>.setPC (SG_PV 14)) := by
              have h5_t0 : h5.getReg .x13 = BitVec.ofNat 64 (SG_VM_DATA_BASE + SG_OFF_T_TAG + tid) := by
                simp only [h5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x25 ≠ .x13), h3_a3]
              have haddr : h5.getReg .x13 + signExtend12 135#12 = BitVec.ofNat 64 (SG_VM_DATA_BASE + (SG_OFF_TAG_INFO + (SG_N_TAGS + tid))) := by
                rw [h5_t0, show signExtend12 135#12 = 135#64 from by decide]
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE, SG_OFF_T_TAG, SG_OFF_TAG_INFO, SG_N_TAGS]
                unfold SG_N_TAGS at hti_len htid_tag; omega
              have hpos_fl : SG_OFF_TAG_INFO + (SG_N_TAGS + tid) < vmSgData.length := by
                rw [vmSgData_len]; unfold SG_OFF_TAG_INFO SG_N_TAGS at hti_len htid_tag ⊢; omega
              have hval : h5.getByte (h5.getReg .x13 + signExtend12 135#12) = flB := by
                change h3.getByte (h5.getReg .x13 + signExtend12 135#12) = flB
                rw [haddr, h4_blob _ hpos_fl]
                exact Option.some.inj ((List.getElem?_eq_getElem hpos_fl).symm.trans h_fl_at)
              have hv : accessValid (h5.getReg .x13 + signExtend12 135#12) 1 = true := by
                rw [haddr]; exact blob_addr_valid _ hpos_fl
              have hf : fetch emuSignImage h5 = some (.base (.LB .x24 .x13 135#12)) := by
                rw [sgVm_fetch_word 13 0x08768c03#32 (by decide) h5 rfl]; rfl
              have st := Steps.of_lb hf hv
              rw [hval, show h5.pc + 4#64 = SG_PV 14 by change SG_PV 13 + 4#64 = SG_PV 14; decide] at st; exact st
            set h6 := (h5.setReg .x24 (flB.signExtend 64)).setPC (SG_PV 14)
            have st7 := sgVmBlk b_sg_bl_lz_chk (by decide) h6 rfl trivial
            set h7 := b_sg_bl_lz_chk.res.toState h6
            have h7_inv : SgBootInv h7 h0 acc mtf st1 := {
              lenLe := hinv.lenLe
              sp := h3_boot.1.trans hinv.sp
              s0 := h3_boot.2.1.trans hinv.s0
              s1 := h3_boot.2.2.1.trans hinv.s1
              s5 := h3_boot.2.2.2.2.1.trans hinv.s5
              s6 := h3_boot.2.2.2.2.2.1.trans hinv.s6
              blob := hinv.blob.of_mem_eq (h' := h7) h3_mem
              mtfAt := hinv.mtfAt.of_mem_eq (h' := h7) h3_mem
              bs := { posLe := h3_bs.posLe, bsEq := h3_bs.bsEq, bufLt := h3_bs.bufLt,
                      remLe := h3_bs.remLe, s2 := h3_bs.s2, s3 := h3_bs.s3, s4 := h3_bs.s4, a2 := h3_bs.a2 }
              uops := fun i hi => (h3_mem _).trans (hinv.uops i hi)
              zeroTail := fun i hi1 hi2 => (h3_mem _).trans (hinv.zeroTail i hi1 hi2)
              outM := fun a ha => (h3_mem a).trans (hinv.outM a ha) }
            have h6_s8 : h6.getReg .x24 = flB.signExtend 64 := by
              simp [h6, MachineState.getReg_setPC, MachineState.getReg_setReg_eq]
            have h7_s8 : h7.getReg .x24 = flB.signExtend 64 := h6_s8
            have h7_s9 : h7.getReg .x25 = BitVec.ofNat 64 opB.toNat := by
              change h6.getReg .x25 = _
              simp [h6, h5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne, MachineState.getReg_setReg_eq]
            have st_pre : Steps emuSignImage h (kchk + 2 + kt + 1 + 1 + 1) (kchk + 2 + kt + 1 + 1 + 1) h7 :=
              Steps.of_eq (((((st_chk1.trans st2).trans st3).trans h5_st).trans h6_st).trans st7)
                (by dsimp only [b_sg_bl_tag.res, b_sg_bl_lz_chk.res])
                (by dsimp only [b_sg_bl_tag.res, b_sg_bl_lz_chk.res])
            by_cases hfl_hi : (flB.toNat &&& 128) ≠ 0
            · -- LZ / SKIP branch
              rw [if_pos hfl_hi] at hdec
              cases hrb : sgReadBits (flB.toNat &&& 15) st1 with
              | none => rw [hrb] at hdec; cases hdec
              | some prb =>
                rcases prb with ⟨d0, st2⟩
                rw [hrb, opt_bind_some] at hdec; dsimp only at hdec
                have h7_pc : h7.pc = SG_PV 15 := by
                  simp only [h7, Result.toState_pc, b_sg_bl_lz_chk.res, E.eval, CmpOp.eval, h6_s8]
                  rw [signExtend_byte_bge_zero flB, decide_eq_false (by omega)]; decide
                have st_dc := sgVmBlk b_sg_lz_dist_call (by decide) h7 h7_pc trivial
                set hdc := b_sg_lz_dist_call.res.toState h7
                have hdc_a0 : hdc.getReg .x10 = BitVec.ofNat 64 (flB.toNat &&& 15) := by
                  change h7.getReg .x24 &&& 15#64 = _; rw [h7_s8]; exact signExtend_byte_and_15 flB
                have hdc_bs : SgBitStAt hdc st1 :=
                  { posLe := h7_inv.bs.posLe, bsEq := h7_inv.bs.bsEq, bufLt := h7_inv.bs.bufLt,
                    remLe := h7_inv.bs.remLe, s2 := h7_inv.bs.s2, s3 := h7_inv.bs.s3, s4 := h7_inv.bs.s4, a2 := h7_inv.bs.a2 }
                have hdb_le : (flB.toNat &&& 15) ≤ 15 := by
                  have := Nat.and_lt_two_pow flB.toNat (n := 4) (by decide : 15 < 2 ^ 4); omega
                obtain ⟨hd, krb, hkrb, st_rb, hd_pc, hd_a0, hd_lt, hd_bs, hd_boot, hd_mem⟩ :=
                  step_read_bits (retpc := SG_PV 17) (by omega) (h7_inv.blob.of_mem_eq (h' := hdc) (fun _ => rfl)) hdc_bs hrb rfl hdc_a0 rfl (by decide)
                have hd_s9 : hd.getReg .x25 = BitVec.ofNat 64 opB.toNat := hd_boot.2.2.2.2.2.2.2.trans h7_s9
                have hd_s8 : hd.getReg .x24 = flB.signExtend 64 := hd_boot.2.2.2.2.2.2.1.trans h7_s8
                have st_sh := sgVmBlk b_sg_lz_sh (by decide) hd hd_pc trivial
                set hsh := b_sg_lz_sh.res.toState hd
                have hd0_lt : d0 < 2 ^ 15 := lt_of_lt_of_le hd_lt (Nat.pow_le_pow_right (by omega) hdb_le)
                have hsh_a1 : hsh.getReg .x11 = BitVec.ofNat 64 (8 * d0) := by
                  change hd.getReg .x11 <<< ((3#64 : Word).toNat % 64) = _
                  rw [hd_a0]
                  have h3m : ((3#64 : Word).toNat % 64) = 3 := by decide
                  rw [h3m]; apply BitVec.eq_of_toNat_eq
                  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
                have hsh_a2 : hsh.getReg .x12 = BitVec.ofNat 64 (opB.toNat &&& 15) := by
                  change hd.getReg .x25 &&& 15#64 = _; rw [hd_s9]; exact op_and_15 opB
                by_cases hop0 : (opB.toNat &&& 15) = 0
                · -- SKIP branch
                  rw [if_pos hop0] at hdec
                  by_cases hgt : d0 + 1 > r + 1
                  · rw [if_pos hgt] at hdec; cases hdec
                  · rw [if_neg hgt] at hdec
                    have hsh_pc : hsh.pc = NAT_PC_skip := by
                      simp only [hsh, Result.toState_pc, b_sg_lz_sh.res, E.eval, BinOp.eval, CmpOp.eval, hd_s9, op_and_15, hop0]
                      decide
                    have st_sk := symRun_sound b_sg_skip codeAt_sg_skip hsh hsh_pc trivial
                    set hsk := b_sg_skip.res.toState hsh
                    have hsk_s0 : hsk.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * (acc.length + (d0 + 1))) := by
                      change (hd.getReg .x8 + hsh.getReg .x11) + 8#64 = _
                      rw [hd_boot.2.1.trans h7_inv.s0, hsh_a1, BitVec.add_assoc, BitVec.add_assoc]; congr 1
                      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                    have hsk_inv : SgBootInv hsk h0 (List.replicate (d0 + 1) none ++ acc) mtf st2 := {
                      lenLe := by simp; omega
                      sp := hd_boot.1.trans h7_inv.sp
                      s0 := by rw [List.length_append, List.length_replicate, Nat.add_comm]; exact hsk_s0
                      s1 := hd_boot.2.2.1.trans h7_inv.s1
                      s5 := hd_boot.2.2.2.2.1.trans h7_inv.s5
                      s6 := hd_boot.2.2.2.2.2.1.trans h7_inv.s6
                      blob := h7_inv.blob.of_mem_eq (h' := hsk) hd_mem
                      mtfAt := h7_inv.mtfAt.of_mem_eq (h' := hsk) hd_mem
                      bs := { posLe := hd_bs.posLe, bsEq := hd_bs.bsEq, bufLt := hd_bs.bufLt,
                              remLe := hd_bs.remLe, s2 := hd_bs.s2, s3 := hd_bs.s3, s4 := hd_bs.s4, a2 := by rw [← hop0]; exact hsh_a2 }
                      uops := fun i hi => by
                        change hd.getMem _ = _
                        rw [hd_mem, List.getD_eq_getElem?_getD, opt_getD_replicate_append]
                        by_cases hlt : i < acc.length
                        · rw [if_pos hlt, ← List.getD_eq_getElem?_getD]; exact h7_inv.uops i hlt
                        · rw [if_neg hlt]; simp only [optWordVal]
                          exact h7_inv.zeroTail i (by omega) (by simp at hi; omega)
                      zeroTail := fun i hi1 hi2 => by
                        change hd.getMem _ = _
                        rw [hd_mem]; exact h7_inv.zeroTail i (by simp at hi1; omega) hi2
                      outM := fun a ha => (hd_mem a).trans (h7_inv.outM a ha) }
                    obtain ⟨hf', kf, mtff, stf, hkf, st_f, hf_pc, hf_inv, hf_len, hf_pos⟩ :=
                      ih (r + 1 - (d0 + 1)) hsk (List.replicate (d0 + 1) none ++ acc) mtf st2 out
                        (by simp; omega) hdec hsk_inv (.inl rfl)
                    exact ⟨hf', (kchk + 2 + kt + 1 + 1 + 1) + 2 + krb + 3 + 3 + kf, mtff, stf,
                      by unfold SG_MAX_HLEN_TAG at hkt; omega,
                      Steps.of_eq (((((st_pre.trans st_dc).trans st_rb).trans st_sh).trans st_sk).trans st_f)
                        (by dsimp only [b_sg_lz_dist_call.res, b_sg_lz_sh.res, b_sg_skip.res])
                        (by dsimp only [b_sg_lz_dist_call.res, b_sg_lz_sh.res, b_sg_skip.res]),
                      hf_pc, hf_inv, hf_len, hf_pos⟩
                · -- Biased LZ branch
                  rw [if_neg hop0] at hdec
                  by_cases hbad : (opB.toNat &&& 15) > r + 1 ∨ d0 + 1 = 0 ∨ d0 + 1 > acc.length
                  · rw [if_pos hbad] at hdec; cases hdec
                  · rw [if_neg hbad] at hdec
                    set bias : Word := (BitVec.ofNat 64 (opB.toNat >>> 4) <<< 35) |||
                      (BitVec.ofNat 64 (flB.toNat &&& 64) <<< ((flB.toNat ||| 5) % 64))
                    cases hlz : sgLzCopy bias (opB.toNat &&& 15) (d0 + 1) acc with
                    | none => rw [hlz] at hdec; cases hdec
                    | some acc' =>
                      rw [hlz, opt_bind_some] at hdec
                      have hop_lt : (opB.toNat &&& 15) < 16 := Nat.and_lt_two_pow _ (n := 4) (by decide : 15 < 2 ^ 4)
                      have hsh_pc : hsh.pc = SG_PV 20 := by
                        simp only [hsh, Result.toState_pc, b_sg_lz_sh.res, E.eval, BinOp.eval, CmpOp.eval, hd_s9, op_and_15]
                        rw [beq_eq_false_iff_ne.mpr (bne_iff_ne.mp (bv_ofNat_bne_zero hop0 (by omega)))]; decide
                      have st_bi := sgVmBlk b_sg_lz_bias (by decide) hsh hsh_pc trivial
                      set hbi := b_sg_lz_bias.res.toState hsh
                      have hbi_t0 : hbi.getReg .x5 = SG_VM_UOPS + BitVec.ofNat 64 (8 * (acc.length - (d0 + 1))) + 8#64 := by
                        change hd.getReg .x8 - hsh.getReg .x11 = _
                        rw [hd_boot.2.1.trans h7_inv.s0, hsh_a1]
                        apply BitVec.eq_of_toNat_eq
                        simp only [SG_VM_UOPS, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                      have hbi_t2 : hbi.getReg .x7 = bias := by
                        change (((hd.getReg .x25 &&& 0xfffffffffffffff0#64) <<< ((31#64 : Word).toNat % 64)) |||
                          ((hd.getReg .x24 &&& 64#64) <<< ((hd.getReg .x24 ||| 5#64).toNat % 64))) = bias
                        rw [hd_s9, hd_s8]; exact sg_lz_bias_eq opB flB
                      have hbi_s9 : hbi.getReg .x12 = BitVec.ofNat 64 (opB.toNat &&& 15) := hsh_a2
                      have hbi_inv : SgBootInv hbi h0 acc mtf st2 (opB.toNat &&& 15) := {
                        lenLe := h7_inv.lenLe
                        sp := hd_boot.1.trans h7_inv.sp
                        s0 := hd_boot.2.1.trans h7_inv.s0
                        s1 := hd_boot.2.2.1.trans h7_inv.s1
                        s5 := hd_boot.2.2.2.2.1.trans h7_inv.s5
                        s6 := hd_boot.2.2.2.2.2.1.trans h7_inv.s6
                        blob := h7_inv.blob.of_mem_eq (h' := hbi) hd_mem
                        mtfAt := h7_inv.mtfAt.of_mem_eq (h' := hbi) hd_mem
                        bs := { posLe := hd_bs.posLe, bsEq := hd_bs.bsEq, bufLt := hd_bs.bufLt,
                                remLe := hd_bs.remLe, s2 := hd_bs.s2, s3 := hd_bs.s3, s4 := hd_bs.s4, a2 := hbi_s9 }
                        uops := fun i hi => (hd_mem _).trans (h7_inv.uops i hi)
                        zeroTail := fun i hi1 hi2 => (hd_mem _).trans (h7_inv.zeroTail i hi1 hi2)
                        outM := fun a ha => (hd_mem a).trans (h7_inv.outM a ha) }
                      obtain ⟨hcp, kcp, hkcp, st_cp, hcp_pc, hcp_inv⟩ :=
                        step_lz_cp bias (d0 + 1) (by omega) (opB.toNat &&& 15) hbi acc acc' mtf st2
                          (by omega) (by omega) (by omega) (by omega) hlz hbi_inv rfl hbi_t0 hbi_t2 hbi_s9
                      have hlen' := sgLzCopy_dist_le bias (opB.toNat &&& 15) (d0 + 1) acc acc' hlz
                      obtain ⟨hf', kf, mtff, stf, hkf, st_f, hf_pc, hf_inv, hf_len, hf_pos⟩ :=
                        ih (r + 1 - (opB.toNat &&& 15)) hcp acc' mtf st2 out (by omega) hdec hcp_inv (.inl hcp_pc)
                      exact ⟨hf', (kchk + 2 + kt + 1 + 1 + 1) + 2 + krb + 3 + 7 + kcp + kf, mtff, stf,
                        by unfold SG_MAX_HLEN_TAG at hkt; omega,
                        Steps.of_eq ((((((st_pre.trans st_dc).trans st_rb).trans st_sh).trans st_bi).trans st_cp).trans st_f)
                          (by dsimp only [b_sg_lz_dist_call.res, b_sg_lz_sh.res, b_sg_lz_bias.res])
                          (by dsimp only [b_sg_lz_dist_call.res, b_sg_lz_sh.res, b_sg_lz_bias.res]),
                        hf_pc, hf_inv, hf_len, hf_pos⟩
            · -- LIT branch
              obtain ⟨rs2_8, mtf2, st2, rs1_8, a4v, mtf3, st3, rd8, mtf4, st4, imm, st5, hrs2_c, hrs1_c, hrd_c, himm_c, hdec'⟩ :=
                sgDecodeAux_lit_split sgTTagCnts sgTRegCnts sgTImmCnts sgTImmSyms sgTagInfo f r st1 mtf acc opB flB out hfl_hi hdec
              have hfl_lo : (flB.toNat &&& 128) = 0 := by omega
              have h7_pc : h7.pc = SG_PV 70 := by
                simp only [h7, Result.toState_pc, b_sg_bl_lz_chk.res, E.eval, CmpOp.eval, h6_s8]
                rw [signExtend_byte_bge_zero flB, decide_eq_true hfl_lo]; decide
              have h7_s8' : h7.getReg .x24 = BitVec.ofNat 64 flB.toNat := by
                rw [h7_s8]; exact signExtend_byte_eq_ofNat flB hfl_lo
              obtain ⟨hlit, klit, hklit, st_lit, hlit_pc, hlit_inv⟩ :=
                step_boot_lit hlen h7_inv h7_pc h7_s8' h7_s9 hfl_lo hrs2_c hrs1_c hrd_c himm_c
              obtain ⟨hf', kf, mtff, stf, hkf, st_f, hf_pc, hf_inv, hf_len, hf_pos⟩ :=
                ih r hlit (some (sgPackUop opB.toNat rd8 rs1_8 rs2_8 imm) :: acc) mtf4 st5 out
                  (by simp; omega) hdec' hlit_inv (.inl hlit_pc)
              exact ⟨hf', (kchk + 2 + kt + 1 + 1 + 1) + klit + kf, mtff, stf,
                by unfold SG_MAX_HLEN_TAG at hkt; omega,
                (st_pre.trans st_lit).trans st_f, hf_pc, hf_inv, hf_len, hf_pos⟩

/-! ### 6. Zeroing the packed boot blob `[SG_VM_DATA_BASE, 0xfffd60)` (`SG_PV 106 .. SG_PV 108`) -/

theorem sg_step_zero_blob :
    ∀ n k (_hn : 0 < n) (_hk : k + n = SG_BLOB_DWORDS) {h : MachineState},
      h.pc = SG_PV 106 →
      h.getReg .x2 = BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * k) →
      h.getReg .x18 = 0xfffd60#64 →
      ∃ h', Steps emuSignImage h (3 * n) (3 * n) h' ∧
        h'.pc = SG_PV 109 ∧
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
      · simp only [BitVec.toNat_ofNat, SG_VM_DATA_BASE, SG_BLOB_DWORDS, MEMORY_BYTES] at hk ⊢; omega
      · simp only [BitVec.toNat_ofNat, SG_VM_DATA_BASE, SG_BLOB_DWORDS, MEMORY_BYTES] at hk ⊢; omega
    have hobl : b_sg_zero_blob.res.obligs h := by
      simp only [Result.obligs, b_sg_zero_blob.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp, BitVec.add_zero]
      exact hv
    have st1 := sgVmBlk b_sg_zero_blob (by decide) h hpc hobl
    set h1 := b_sg_zero_blob.res.toState h
    have h1_sp : h1.getReg .x2 = BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * (k + 1)) := by
      change h.getReg .x2 + 8#64 = _
      rw [hsp]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE, SG_BLOB_DWORDS] at hk ⊢; omega
    have h1_mem : ∀ a, h1.getMem a =
        if a = BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * k) then 0#64 else h.getMem a := by
      intro a
      simp only [h1, Result.toState_getMem, b_sg_zero_blob.res, memEval, Addr.eval, E.eval, hsp, BitVec.add_zero]
    have h1_reg : ∀ r : Reg, r ≠ .x2 → h1.getReg r = h.getReg r := fun r hr => by
      cases r <;> first | exact absurd rfl hr | rfl
    by_cases hn0 : n = 0
    · rw [hn0] at hk ⊢
      have hk_last : k = SG_BLOB_DWORDS - 1 := by unfold SG_BLOB_DWORDS at hk ⊢; omega
      have h1_pc : h1.pc = SG_PV 109 := by
        simp only [h1, Result.toState_pc, b_sg_zero_blob.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [show h.getReg .x2 + 8#64 = BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * (k + 1)) from h1_sp,
            hk_last, ht0]; decide
      refine ⟨h1, Steps.of_eq st1 (by dsimp only [b_sg_zero_blob.res]) (by dsimp only [b_sg_zero_blob.res]),
        h1_pc, h1_reg, fun a => ?_⟩
      rw [h1_mem]
      by_cases heq : a = BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * k)
      · rw [if_pos heq, if_pos ⟨0, by omega, by simpa using heq⟩]
      · rw [if_neg heq, if_neg (by rintro ⟨j, hj, rfl⟩; exact heq (by congr 2; omega))]
    · have hult : BitVec.ult (BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * (k + 1))) 0xfffd60#64 = true := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, SG_VM_DATA_BASE, SG_BLOB_DWORDS, decide_eq_true_eq] at hk ⊢; omega
      have h1_pc : h1.pc = SG_PV 106 := by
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

private theorem writeBytesAsWords_sgData_mem_only (s : MachineState) (a : Word)
    (hne : ∀ j < 83, a ≠ 0xfffd60#64 + BitVec.ofNat 64 (8 * j)) :
    (s.writeBytesAsWords 0xfffd60#64 sgData).getMem a = s.getMem a := by
  have hlen : sgData.length = 657 := by decide +kernel
  have hsplit : sgData = sgData.take 656 ++ sgData.drop 656 := (List.take_append_drop 656 sgData).symm
  have hdrop_len : (sgData.drop 656).length = 1 := by simp [hlen]
  obtain ⟨b0, hdrop⟩ : ∃ b0, sgData.drop 656 = [b0] := by
    match hd : sgData.drop 656 with
    | [b0] => exact ⟨b0, rfl⟩
    | [] | _ :: _ :: _ => simp [hd] at hdrop_len
  rw [hsplit, writeBytesAsWords_append_mul8 82 s 0xfffd60#64 (sgData.take 656) (sgData.drop 656) (by simp [hlen]),
      hdrop, MachineState.writeBytesAsWords]
  simp only [List.take, List.drop, writeBytesAsWords_nil]
  rw [setMem_getMem_ne _ _ (hne 82 (by omega))]
  exact writeBytesAsWords_mem_only 82 s 0xfffd60#64 (sgData.take 656) a (by simp [hlen])
    (fun j hj => hne j (by omega))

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

private theorem getMem_emuSgInit_vs_natSgInit (sk : SecretKey) (msg : Message) (a : Word)
    (hnotblob : ∀ j < SG_BLOB_DWORDS, a ≠ BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * j)) :
    (emuSgInit sk msg).getMem a = (natSgInit sk msg).getMem a := by
  unfold emuSgInit natSgInit
  rw [MachineState.getMem_setReg, MachineState.getMem_setReg]
  apply writeBytesAsWords_congr_mem
  apply writeBytesAsWords_congr_mem
  rw [emuSign_dataBase, dataBase_sign]
  change (initialMachine.writeBytesAsWords (BitVec.ofNat 64 SG_VM_DATA_BASE) vmSgData).getMem a =
         (initialMachine.writeBytesAsWords 0xfffd60#64 sgData).getMem a
  have hsplit : vmSgData = vmSgData.take SG_BLOB_PAD ++ vmSgData.drop SG_BLOB_PAD :=
    (List.take_append_drop SG_BLOB_PAD vmSgData).symm
  rw [hsplit, writeBytesAsWords_append_mul8 SG_BLOB_DWORDS initialMachine (BitVec.ofNat 64 SG_VM_DATA_BASE)
      (vmSgData.take SG_BLOB_PAD) (vmSgData.drop SG_BLOB_PAD) (by simp [vmSgData_len, SG_BLOB_PAD, SG_BLOB_DWORDS])]
  have hbase_eq : BitVec.ofNat 64 SG_VM_DATA_BASE + BitVec.ofNat 64 (8 * SG_BLOB_DWORDS) = 0xfffd60#64 := by decide
  rw [hbase_eq, show SG_BLOB_PAD = 4096 from rfl, vmSgData_tail]
  apply writeBytesAsWords_congr_mem
  apply writeBytesAsWords_mem_only SG_BLOB_DWORDS initialMachine (BitVec.ofNat 64 SG_VM_DATA_BASE)
    (vmSgData.take SG_BLOB_PAD) a (by simp [vmSgData_len, SG_BLOB_PAD, SG_BLOB_DWORDS])
  intro j hj
  have heq : BitVec.ofNat 64 SG_VM_DATA_BASE + BitVec.ofNat 64 (8 * j) = BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * j) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE, SG_BLOB_DWORDS] at hj ⊢; omega
  rw [heq]; exact hnotblob j hj

private theorem getMem_natSgInit_blob_zero (sk : SecretKey) (msg : Message) (j : Nat) (hj : j < SG_BLOB_DWORDS) :
    (natSgInit sk msg).getMem (BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * j)) = 0#64 := by
  unfold natSgInit
  change (((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase signImage)) signImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).getMem
    (BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * j)) = 0#64
  rw [dataBase_sign]
  rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 48) (bytes msg) _ (by simp [bytes]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE, SG_BLOB_DWORDS] at hj hto; omega)]
  rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 0) (bytes sk) _ (by simp [bytes]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE, SG_BLOB_DWORDS] at hj hto; omega)]
  change (initialMachine.writeBytesAsWords 0xfffd60#64 sgData).getMem (BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * j)) = 0#64
  rw [writeBytesAsWords_sgData_mem_only initialMachine _ (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE, SG_BLOB_DWORDS] at hj hto; omega)]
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
  have hsplit : vmSgData = vmSgData.take SG_BLOB_PAD ++ vmSgData.drop SG_BLOB_PAD :=
    (List.take_append_drop SG_BLOB_PAD vmSgData).symm
  rw [hsplit, writeBytesAsWords_append_mul8 SG_BLOB_DWORDS initialMachine (BitVec.ofNat 64 SG_VM_DATA_BASE)
      (vmSgData.take SG_BLOB_PAD) (vmSgData.drop SG_BLOB_PAD) (by simp [vmSgData_len, SG_BLOB_PAD, SG_BLOB_DWORDS])]
  have hbase_eq : BitVec.ofNat 64 SG_VM_DATA_BASE + BitVec.ofNat 64 (8 * SG_BLOB_DWORDS) = 0xfffd60#64 := by decide
  rw [hbase_eq, show SG_BLOB_PAD = 4096 from rfl, vmSgData_tail]
  rw [writeBytesAsWords_sgData_mem_only _ a (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_LO, VM_HI] at ha hto; omega)]
  rw [writeBytesAsWords_mem_only SG_BLOB_DWORDS initialMachine (BitVec.ofNat 64 SG_VM_DATA_BASE)
      (vmSgData.take 4096) a (by simp [vmSgData_len, SG_BLOB_DWORDS]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE, VM_LO, VM_HI, SG_BLOB_DWORDS] at hi ha hto; omega)]
  rfl

private theorem sg_blobAt_emuSgInit (sk : SecretKey) (msg : Message) : SgBlobAt (emuSgInit sk msg) := by
  intro k hk
  unfold emuSgInit
  change (((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase emuSignImage)) emuSignImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).getByte
    (BitVec.ofNat 64 (SG_VM_DATA_BASE + k)) = vmSgData[k]'hk
  rw [emuSign_dataBase]
  simp only [MachineState.getByte]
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
`SG_PC_VM_FETCH` in at most `5,000,000` steps (with `cycles = steps`) satisfying
`SgHostMatches h' (natSgInit sk msg)`. -/
theorem sg_boot_unpack (sk : SecretKey) (msg : Message) :
    ∃ h k, k ≤ 5_000_000 ∧ Steps emuSignImage (emuSgInit sk msg) k k h ∧
      SgHostMatches h (natSgInit sk msg) := by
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
  -- Phase 1a: `b_sg_boot_init` (`SG_PV 0 .. SG_PV 4` → `SG_PV 5`)
  have hobl0 : b_sg_boot_init.res.obligs h0 := by
    simp only [Result.obligs, b_sg_boot_init.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h0_sp]
    decide
  have htab : h0.getMem (BitVec.ofNat 64 SG_VM_DATA_BASE + 16#64) = 0x0405000000fd6f78#64 := by
    change (((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase emuSignImage)) emuSignImage.data).writeBytesAsWords
      (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).getMem
      (BitVec.ofNat 64 SG_VM_DATA_BASE + 16#64) = _
    rw [emuSign_dataBase]
    rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 48) (bytes msg) _ (by simp [bytes]) (fun i hi => by
      intro heq; have hto := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE] at hto; omega)]
    rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 0) (bytes sk) _ (by simp [bytes]) (fun i hi => by
      intro heq; have hto := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SG_VM_DATA_BASE] at hto; omega)]
    decide +kernel
  have st_init := sgVmBlk b_sg_boot_init (by decide) h0 h0_pc hobl0
  set h0a := b_sg_boot_init.res.toState h0
  -- Phase 1b: `step_mtf_init` (`SG_PV 5 .. SG_PV 8`, `32` iters → `SG_PV 9`)
  have h0a_t0 : h0a.getReg .x5 = BitVec.ofNat 64 (8 * 0) := h0_reg_ne2 .x5 (by decide)
  have h0a_t1 : h0a.getReg .x6 = BitVec.ofNat 64 (0xfd7fe0 + 0) := by
    simp only [h0a, Result.toState_getReg, b_sg_boot_init.res, RegFile.get, E.eval, BinOp.eval]
  have h0a_s1 : h0a.getReg .x9 = 0xfd8000#64 := rfl
  obtain ⟨h0b, st_mtf, h0b_pc, h0b_reg, h0b_bytes, h0b_out⟩ :=
    step_mtf_init 32 0 (by decide) rfl rfl h0a_t0 h0a_t1 h0a_s1
  -- Phase 1c: `b_sg_mtf_s6` (`SG_PV 9` → `SG_PV 10`)
  have st_s6 := sgVmBlk b_sg_mtf_s6 (by decide) h0b h0b_pc trivial
  set h1 := b_sg_mtf_s6.res.toState h0b
  have h1_s5 : h1.getReg .x21 = 0xfd6f78#64 := by
    have h0a_s5 : h0a.getReg .x21 = 0xfd6f78#64 := by
      simp only [h0a, Result.toState_getReg, b_sg_boot_init.res, RegFile.get, E.eval, UnOp.eval,
        BinOp.eval, Addr.eval, h0_sp, htab]; decide
    exact (h0b_reg .x21 (by decide) (by decide)).trans h0a_s5
  have h1_s6 : h1.getReg .x22 = BitVec.ofNat 64 (0xfd8000 + SG_VM_DATA_BASE) := by
    change h0b.getReg .x9 + h0b.getReg .x2 = _
    rw [(h0b_reg .x9 (by decide) (by decide)).trans h0a_s1,
        (h0b_reg .x2 (by decide) (by decide)).trans h0_sp]; decide
  have h1_inv : SgBootInv h1 h0 [] sgInitMtf ⟨SG_OFF_BS, vmSgData.drop SG_OFF_BS, 0, 0⟩ :=
    { lenLe := by decide
      sp := (h0b_reg .x2 (by decide) (by decide)).trans h0_sp
      s0 := (h0b_reg .x8 (by decide) (by decide)).trans rfl
      s1 := (h0b_reg .x9 (by decide) (by decide)).trans h0a_s1
      s5 := h1_s5
      s6 := h1_s6
      bs := { posLe := by rw [vmSgData_len]; decide
              bsEq := rfl
              bufLt := by decide
              remLe := by decide
              s2 := (h0b_reg .x18 (by decide) (by decide)).trans (by
                change h0.getReg .x2 + BitVec.ofNat 64 SG_OFF_BS = _; rw [h0_sp]; decide)
              s3 := (h0b_reg .x19 (by decide) (by decide)).trans (h0_reg_ne2 .x19 (by decide))
              a2 := (h0b_reg .x12 (by decide) (by decide)).trans (h0_reg_ne2 .x12 (by decide))
              s4 := (h0b_reg .x20 (by decide) (by decide)).trans (h0_reg_ne2 .x20 (by decide)) }
      blob := (sg_blobAt_emuSgInit sk msg).of_mtf_only (fun a ha => h0b_out a ha)
      mtfAt := ⟨by decide, fun i hi => by
        rw [sgInitMtf_eq i hi]
        refine ⟨by omega, ?_⟩
        have hb := h0b_bytes (31 - i) (by omega)
        rw [if_pos (Nat.zero_le _)] at hb
        have haddr : BitVec.ofNat 64 (0xfd7fff - i) = BitVec.ofNat 64 (0xfd7fe0 + (31 - i)) := by
          congr 1; omega
        change h0b.getByte _ = _
        rw [haddr]; exact hb⟩
      uops := fun _ hi => absurd hi (Nat.not_lt_zero _)
      zeroTail := fun i _ hilt => by
        change h0b.getMem _ = 0#64
        have hlt_mtf : (SG_VM_UOPS + BitVec.ofNat 64 (8 * i)).toNat < 0xfd7fe0 := by
          rw [uops_slot_toNat i hilt]; unfold SG_N_UOPS at hilt; omega
        rw [h0b_out _ (Or.inl hlt_mtf)]
        exact getMem_emuSgInit_vm_zero sk msg _ (by
          simp only [SG_VM_UOPS, VM_LO, VM_HI, SG_N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hilt ⊢; omega)
      outM := fun a ha => by
        change h0b.getMem a = h0.getMem a
        apply h0b_out a
        rcases ha with hlt | hge
        · left; unfold VM_LO at hlt; omega
        · right; exact hge }
  -- Phase 2: `sg_step_boot_loop` (`SG_PV 10 ..` → `SG_PV 104`)
  obtain ⟨h2, klp, mtff, stf, hklp, st_lp, h2_pc, h2_inv, _, hend⟩ :=
    sg_step_boot_loop SG_N_UOPS SG_N_UOPS h1 [] sgInitMtf ⟨SG_OFF_BS, vmSgData.drop SG_OFF_BS, 0, 0⟩ sgUopsOpt
      (by simp) vmDecodeSg_eq h1_inv (.inr ⟨rfl, by decide⟩)
  -- Phase 3: `b_sg_boot_done` (`SG_PV 104 .. SG_PV 105` → `SG_PV 106`)
  have h2_end : h2.getReg .x18 = 0xfffd60#64 := by
    rw [h2_inv.bs.s2, hend]; decide
  have hobl_done : b_sg_boot_done.res.obligs h2 := by
    simp only [Result.obligs, b_sg_boot_done.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      BinOp.eval, h2_inv.s1]; decide
  have st_done := sgVmBlk b_sg_boot_done (by decide) h2 h2_pc hobl_done
  set h3 := b_sg_boot_done.res.toState h2
  have h3_mem : ∀ a, h3.getMem a = if a = 0xfd80c0#64 then 0xfffd60#64 else h2.getMem a := by
    intro a
    simp only [h3, Result.toState_getMem, b_sg_boot_done.res, memEval, Addr.eval, E.eval, BinOp.eval,
      h2_inv.s1, h2_end]; rfl
  -- Phase 4: `sg_step_zero_blob` (`SG_PV 106 .. SG_PV 108`, `408` iters → `SG_PV 109`)
  have h3_sp : h3.getReg .x2 = BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * 0) := by
    change h2.getReg .x2 = _; simpa using h2_inv.sp
  obtain ⟨h4, st_zb, h4_pc, h4_reg, h4_mem⟩ :=
    sg_step_zero_blob SG_BLOB_DWORDS 0 (by decide) rfl rfl h3_sp h2_end
  -- Phase 5: `b_sg_boot_fin` (`SG_PV 109 .. SG_PV 110` → `SG_PV 111 = SG_PC_VM_FETCH`)
  have st_fin := sgVmBlk b_sg_boot_fin (by decide) h4 h4_pc trivial
  set h5 := b_sg_boot_fin.res.toState h4
  have h5_mem : ∀ a, h5.getMem a = h4.getMem a := fun _ => rfl
  -- Verify `SgHostMatches h5 (natSgInit sk msg)`!
  have hnat_pc : (natSgInit sk msg).pc = 0x1000#64 := by
    simp only [natSgInit, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl
  have hnat_reg : ∀ r : Reg, (natSgInit sk msg).getReg r = if r = .x2 then 0xfffd60#64 else 0#64 := by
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
    unfold natSgInit
    by_cases hr2 : r = .x2
    · subst hr2; rw [if_pos rfl, dataBase_sign]; exact MachineState.getReg_setReg_eq (by decide)
    · rw [if_neg hr2, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr2), hwb, hwb, hwb]; cases r <;> rfl
  refine ⟨h5, 5 + 4 * 32 + 1 + klp + 2 + 3 * SG_BLOB_DWORDS + 2,
    by simp only [SG_N_UOPS, SG_BLOB_DWORDS] at hklp ⊢; omega,
    Steps.of_eq ((((((st_init.trans st_mtf).trans st_s6).trans st_lp).trans st_done).trans st_zb).trans st_fin)
      (by dsimp only [b_sg_boot_init.res, b_sg_mtf_s6.res, b_sg_boot_done.res, b_sg_boot_fin.res])
      (by dsimp only [b_sg_boot_init.res, b_sg_mtf_s6.res, b_sg_boot_done.res, b_sg_boot_fin.res]),
    { pcH := rfl
      s0H := (h4_reg .x8 (by decide)).trans rfl
      s1H := (h4_reg .x9 (by decide)).trans h2_inv.s1
      s2H := hnat_pc.symm
      s4H := by change 0x1204#64 = SG_PC_HANDLERS_BASE; decide
      uopsH := fun idx u hi hu => by
        rw [h5_mem, h4_mem]
        have hnotz : ¬ ∃ j < SG_BLOB_DWORDS, SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) = BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * (0 + j)) := by
          rintro ⟨j, hj, heq⟩; have hto := congrArg BitVec.toNat heq
          simp only [SG_VM_UOPS, SG_VM_DATA_BASE, SG_BLOB_DWORDS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto hj ⊢; omega
        rw [if_neg hnotz, h3_mem]
        have hne_sp : SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) ≠ 0xfd80c0#64 := by
          intro heq; have hto := congrArg BitVec.toNat heq
          simp only [SG_VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega
        rw [if_neg hne_sp]
        have hu' := h2_inv.uops idx (by simp [sgUopsOpt_len, hi])
        rw [List.reverse_reverse, List.getD_eq_getElem?_getD, hu] at hu'
        exact hu'
      regsH := fun r => by
        rw [h5_mem, h4_mem, hnat_reg r]
        have hr : sgSlot r < 32 := by cases r <;> decide
        have hnotz : ¬ ∃ j < SG_BLOB_DWORDS, SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot r) = BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * (0 + j)) := by
          rintro ⟨j, hj, heq⟩; have hto := congrArg BitVec.toNat heq
          simp only [SG_VM_REGS, SG_VM_DATA_BASE, SG_BLOB_DWORDS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto hj; omega
        rw [if_neg hnotz, h3_mem]
        by_cases hr2 : r = .x2
        · subst hr2
          rw [if_pos (by decide : SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot Reg.x2) = 0xfd80c0#64), if_pos rfl]
        · have hne2 : SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot r) ≠ 0xfd80c0#64 := by
            intro heq; have hto := congrArg BitVec.toNat heq
            simp only [SG_VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto
            have h2 : sgSlot r = 24 := by omega
            cases r <;> first | exact hr2 rfl | (simp [sgSlot] at h2)
          rw [if_neg hne2, if_neg hr2]
          rw [h2_inv.outM _ (Or.inr (by simp only [SG_VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
          exact getMem_emuSgInit_vm_zero sk msg _ (by simp only [SG_VM_REGS, VM_LO, VM_HI, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      memH := fun a ha => by
        rw [h5_mem, h4_mem]
        by_cases hz : ∃ j < SG_BLOB_DWORDS, a = BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * (0 + j))
        · rw [if_pos hz]
          obtain ⟨j, hj, rfl⟩ := hz
          simpa [Nat.zero_add] using (getMem_natSgInit_blob_zero sk msg j hj).symm
        · rw [if_neg hz, h3_mem]
          have hne_sp : a ≠ 0xfd80c0#64 := by
            unfold SafeWord VM_LO VM_HI at ha; rintro rfl; simp at ha
          rw [if_neg hne_sp]
          have hout : a.toNat < VM_LO ∨ 0xfd8000 ≤ a.toNat := by
            unfold SafeWord VM_LO VM_HI at ha; unfold VM_LO; omega
          rw [h2_inv.outM a hout]
          exact getMem_emuSgInit_vs_natSgInit sk msg a (fun j hj heq => hz ⟨j, hj, by simpa using heq⟩)
      cbZeroH := by
        rw [h5_mem, h4_mem]
        have hnotz : ¬ ∃ j < SG_BLOB_DWORDS, SG_CB_REGS = BitVec.ofNat 64 (SG_VM_DATA_BASE + 8 * (0 + j)) := by
          rintro ⟨j, hj, heq⟩; have hto := congrArg BitVec.toNat heq
          simp only [SG_CB_REGS, SG_VM_DATA_BASE, SG_BLOB_DWORDS, BitVec.toNat_ofNat] at hto hj; omega
        rw [if_neg hnotz, h3_mem, if_neg (by decide : SG_CB_REGS ≠ 0xfd80c0#64)]
        rw [h2_inv.outM _ (Or.inr (by simp only [SG_CB_REGS, BitVec.toNat_ofNat]; omega))]
        exact getMem_emuSgInit_vm_zero sk msg _ (by simp only [SG_CB_REGS, VM_LO, VM_HI, BitVec.toNat_ofNat]; omega) }⟩

end ShrincsGolfCandidate.S2769.Machine.SgVm

