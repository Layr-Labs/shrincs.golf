import ShrincsGolfCandidate.Match.Machine.VmSignExec
import ShrincsGolfCandidate.Match.Machine.SignBoot
import ShrincsGolfCandidate.Match.Machine.RodInit

/-!
# RV64IM Bytecode VM Boot Unpacker Verification (`VmBoot.lean`)

Proves that `hybridSignImage`'s boot unpacker (`PVSg 0 .. PVSg 104`) starting from `emuKgInit sk`
reaches `PC_VM_FETCH` (`PVSg 105`) in at most `1,900,000` steps (and equal cycles), producing a
machine state satisfying `HostMatches kgUops64 vmKgJtab h_boot (natKgInit sk)`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.VmSgBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine ShrincsGolfCandidate.S2769.Machine.Vm ShrincsGolfCandidate.S2769.Machine.VmSg ShrincsGolfCandidate.S2769.Machine.VmHybrid

set_option maxRecDepth 8000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false


/-! ### Symbolic block witnesses for `CODE_vm_boot` -/

shrincs_block b_boot_init    := symRun {} ((vmSgCode.drop 0).take 4)    (PVSg 0)   20
shrincs_block b_bl_chk       := symRun {} ((vmSgCode.drop 4).take 1)    (PVSg 4)   10
shrincs_block b_bl_tag       := symRun {} ((vmSgCode.drop 5).take 2)   (PVSg 5)  10
shrincs_block b_bl_tptr      := symRun {} ((vmSgCode.drop 7).take 2)   (PVSg 7)  10
shrincs_block b_bl_mchk      := symRun {} ((vmSgCode.drop 11).take 2)   (PVSg 11)  10
shrincs_block b_bm_mlen      := symRun {} ((vmSgCode.drop 13).take 2)   (PVSg 13)  10
shrincs_block b_bm_dist      := symRun {} ((vmSgCode.drop 15).take 3)   (PVSg 15)  10
shrincs_block b_bm_ptr       := symRun {} ((vmSgCode.drop 18).take 3)   (PVSg 18)  10
shrincs_block b_lz_cp        := symRun {} ((vmSgCode.drop 21).take 9)   (PVSg 21)  15
shrincs_block b_bm_j         := symRun {} ((vmSgCode.drop 30).take 1)   (PVSg 30)  10
shrincs_block b_lit_rd_call  := symRun {} ((vmSgCode.drop 34).take 1)   (PVSg 34)  10
shrincs_block b_lit_rs1_call := symRun {} ((vmSgCode.drop 40).take 1)   (PVSg 40)  10
shrincs_block b_lit_rs2_call := symRun {} ((vmSgCode.drop 44).take 1)   (PVSg 44)  10
shrincs_block b_lit_imm_a    := symRun {} ((vmSgCode.drop 46).take 2)   (PVSg 46)  10
shrincs_block b_lit_imm_call := symRun {} ((vmSgCode.drop 48).take 2)   (PVSg 48)  10
shrincs_block b_lit_imm_ptr  := symRun {} ((vmSgCode.drop 50).take 1)   (PVSg 50)  10
shrincs_block b_lit_imm_cmp  := symRun {} ((vmSgCode.drop 50).take 1)   (PVSg 50)  10
shrincs_block b_lit_imm_rb   := symRun {} ((vmSgCode.drop 51).take 3)   (PVSg 51)  10
shrincs_block b_lit_imm_sext := symRun {} ((vmSgCode.drop 54).take 2)   (PVSg 54)  10
shrincs_block b_lit_scale := symRun {} ((vmSgCode.drop 56).take 6) (PVSg 56) 10
shrincs_block b_lit_store    := symRun {} ((vmSgCode.drop 62).take 1)   (PVSg 62)  10
shrincs_block b_lit_advance  := symRun {} ((vmSgCode.drop 63).take 2)   (PVSg 63)  10
shrincs_block b_rbit_chk     := symRun {} ((vmSgCode.drop 65).take 1)   (PVSg 65)  10
shrincs_block b_rbit_refill  := symRun {} ((vmSgCode.drop 67).take 2)   (PVSg 67)  10
shrincs_block b_rbit_ok      := symRun {} ((vmSgCode.drop 69).take 6)   (PVSg 69)  10
shrincs_block b_rb_init      := symRun {} ((vmSgCode.drop 75).take 1)   (PVSg 75)  10
shrincs_block b_rb_call      := symRun {} ((vmSgCode.drop 76).take 1)   (PVSg 76)  10
shrincs_block b_rb_step      := symRun {} ((vmSgCode.drop 77).take 2)   (PVSg 77)  10
shrincs_block b_rb_ret       := symRun {} ((vmSgCode.drop 79).take 2)   (PVSg 79)  10
shrincs_block b_hd_reg_table := symRun {} ((vmSgCode.drop 81).take 1) (PVSg 81) 10
shrincs_block b_hd_init      := symRun {} ((vmSgCode.drop 82).take 3)   (PVSg 82)  10
shrincs_block b_hd_call      := symRun {} ((vmSgCode.drop 85).take 1)  (PVSg 85) 10
shrincs_block b_hd_cmp       := symRun {} ((vmSgCode.drop 87).take 1)  (PVSg 87) 10
shrincs_block b_hd_next      := symRun {} ((vmSgCode.drop 88).take 4)  (PVSg 88) 10
shrincs_block b_hd_hit1      := symRun {} ((vmSgCode.drop 92).take 2)  (PVSg 92) 10
shrincs_block b_hd_ret       := symRun {} ((vmSgCode.drop 95).take 1)  (PVSg 95) 10
shrincs_block b_boot_done    := symRun {} ((vmSgCode.drop 96).take 3)   (PVSg 96) 20
shrincs_block b_zero_blob    := symRun {} ((vmSgCode.drop 99).take 3)   (PVSg 99) 10
shrincs_block b_boot_fin     := symRun ⟨true⟩ ((vmSgCode.drop 102).take 3) (PVSg 102) 20
shrincs_block b_boot_exit    := symRun {} ((vmSgCode.drop 105).take 2) (PVSg 105) 10
shrincs_block b_sg_start_boot := symRun {} ((CODE_sg_start.drop 128).take 3) (SG_PC_sg_start + BitVec.ofNat 64 (4 * 128)) 10

/-! ### Helper lemmas for unaligned `lb`, byte/word packing, and flag bitmasks -/

private theorem steps_of_lb {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LB rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true) :
    Steps image s 1 1
      ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).signExtend 64)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LB rd rs1 off)) =
      some ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).signExtend 64)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

theorem vmSgData_len : vmSgData.length = 2982 := by decide +kernel

private def tagInfoCleanAux : List Byte → Bool
  | _ :: fl :: rest =>
      decide ((fl.toNat &&& 16) = 0 → (fl.toNat &&& 32) = 0 ∧ (fl.toNat &&& 64) = 0) &&
      tagInfoCleanAux rest
  | _ => true

private theorem tagInfoCleanAux_get : ∀ (l : List Byte) (j : Nat) (hj : 2 * j + 1 < l.length),
    tagInfoCleanAux l = true →
    let fl := (l[2 * j + 1]'hj).toNat
    (fl &&& 16) = 0 → (fl &&& 32) = 0 ∧ (fl &&& 64) = 0 := by
  intro l
  induction l using WellFounded.induction (measure List.length).wf with
  | h l ih =>
    intro j hj hc
    match l with
    | [] | [_] => simp at hj
    | _ :: fl :: rest =>
      simp only [tagInfoCleanAux, Bool.and_eq_true, decide_eq_true_eq] at hc
      cases j with
      | zero => exact hc.1
      | succ j' =>
        have hlt : rest.length < (fl :: rest).length + 1 := by simp
        have hj' : 2 * j' + 1 < rest.length := by simp at hj; omega
        have := ih rest hlt j' hj' hc.2
        simpa [Nat.mul_succ, Nat.add_assoc] using this

private theorem vmSgTagInfo_clean_all : tagInfoCleanAux vmSgTagInfo = true := by
  decide +kernel

private theorem vmSgTagInfo_imm_flags_clean :
    ∀ j (hj : j < vmSgTagInfo.length / 2),
      let fl := (vmSgTagInfo[2 * j + 1]'(by omega)).toNat
      (fl &&& 16) = 0 → (fl &&& 32) = 0 ∧ (fl &&& 64) = 0 := by
  intro j hj
  exact tagInfoCleanAux_get vmSgTagInfo j (by omega) vmSgTagInfo_clean_all

private theorem vmSgTagInfo_scales_exclusive :
    ∀ j (hj : j < vmSgTagInfo.length / 2),
      (vmSgTagInfo[2 * j + 1]'(by omega)).toNat &&& 96 ≠ 96 := by
  intro j hj
  have check : ∀ i : Fin (vmSgTagInfo.length / 2),
      (vmSgTagInfo.getD (2 * i.val + 1) 0#8).toNat &&& 96 ≠ 96 := by
    decide +kernel
  have found := check ⟨j, hj⟩
  have bound : 2 * j + 1 < vmSgTagInfo.length := by omega
  change (vmSgTagInfo.getD (2 * j + 1) 0#8).toNat &&& 96 ≠ 96 at found
  rwa [List.getD_eq_getElem _ _ bound] at found

theorem blob_addr_valid (k : Nat) (hk : k < vmSgData.length) :
    accessValid (BitVec.ofNat 64 (VM_SG_DATA_BASE + k)) 1 = true := by
  rw [vmSgData_len] at hk
  apply accessValid_of_nat _ 1
  · simp only [BitVec.toNat_ofNat, VM_SG_DATA_BASE, MEMORY_BYTES]; omega
  · omega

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
  simp only [htr op h0, htr rd8 h1, htr rs1_8 h2, htr rs2_8 h3]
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
    ∀ n < 256, ∀ mask ∈ [1, 2, 4, 8, 16, 32, 64, 128],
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
    ∀ n < 256, ∀ mask ∈ [1, 2, 4, 8, 16, 32, 64, 128],
      ((BitVec.ofNat 64 n &&& BitVec.ofNat 64 mask) != 0#64) = decide ((n &&& mask) ≠ 0) := by
  intro n hn mask hm
  rw [bne, byte_flag_eq0 n hn mask hm]
  cases h : decide ((n &&& mask) = 0) <;> simp_all

theorem uops_slot_ne_outside (idx : Nat) (hi : idx < SG_N_UOPS) {a : Word}
    (ha : a.toNat < VM_LO ∨ 0xe01c38 ≤ a.toNat) :
    a ≠ VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
  intro heq
  have hto := congrArg BitVec.toNat heq
  simp only [VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat, VM_LO, SG_N_UOPS] at ha hto hi
  omega

theorem uops_slot_ne_blob (idx : Nat) (hi : idx < SG_N_UOPS) (k : Nat) (hk : k < vmSgData.length) :
    alignToDword (BitVec.ofNat 64 (VM_SG_DATA_BASE + k)) ≠ VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
  rw [vmSgData_len] at hk
  intro heq
  have hto := congrArg BitVec.toNat heq
  rw [alignToDword_toNat] at hto
  simp only [VM_UOPS, VM_SG_DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat, SG_N_UOPS] at hto hi
  omega

theorem uops_slot_ne_earlier (idx i : Nat) (hi : i < idx) (hlt : idx < SG_N_UOPS) :
    VM_UOPS + BitVec.ofNat 64 (8 * i) ≠ VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
  intro heq
  have hto := congrArg BitVec.toNat heq
  simp only [VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat, SG_N_UOPS] at hto hlt
  omega

/-! ### Invariants for `read_bit`, `read_bits`, `huff_dec`, and `boot_loop` -/

def BlobAt (h : MachineState) : Prop :=
  ∀ k (hk : k < vmSgData.length), h.getByte (BitVec.ofNat 64 (VM_SG_DATA_BASE + k)) = vmSgData[k]'hk

theorem BlobAt.of_mem_eq {h h' : MachineState} (hb : BlobAt h)
    (hm : ∀ a, h'.getMem a = h.getMem a) : BlobAt h' := fun k hk => by
  simp only [MachineState.getByte, hm]; exact hb k hk

theorem BlobAt.of_set_uop {h h' : MachineState} {idx : Nat} (hb : BlobAt h) (hi : idx < SG_N_UOPS)
    (hm : ∀ a, a ≠ VM_UOPS + BitVec.ofNat 64 (8 * idx) → h'.getMem a = h.getMem a) : BlobAt h' :=
  fun k hk => by
    simp only [MachineState.getByte]
    rw [hm _ (uops_slot_ne_blob idx hi k hk)]
    exact hb k hk

structure BitStAt (h : MachineState) (st : BitSt) : Prop where
  posLe : st.pos ≤ vmSgData.length
  bsEq  : st.bs = vmSgData.drop st.pos
  bufLt : st.buf < 256
  nbLe  : st.nbits ≤ 8
  s2    : h.getReg .x18 = BitVec.ofNat 64 (VM_SG_DATA_BASE + st.pos)
  s3    : st.nbits ≠ 0 → h.getReg .x19 = BitVec.ofNat 64 st.buf
  s4    : h.getReg .x20 = BitVec.ofNat 64 st.nbits

/-- The bit reader changes the extracted bit, accumulator, and three stream registers. -/
def RbitPreserved (h h' : MachineState) : Prop :=
  ∀ r : Reg, r ≠ .x5 → r ≠ .x11 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → h'.getReg r = h.getReg r

/-- Registers preserved by `read_bits` and `huff_dec` (boot loop live registers). -/
def BootRegsPreserved (h h' : MachineState) : Prop :=
  h'.getReg .x8  = h.getReg .x8  ∧
  h'.getReg .x9  = h.getReg .x9  ∧
  h'.getReg .x16 = h.getReg .x16 ∧
  h'.getReg .x2 = h.getReg .x2 ∧
  h'.getReg .x22 = h.getReg .x22 ∧
  h'.getReg .x23 = h.getReg .x23 ∧
  h'.getReg .x24 = h.getReg .x24 ∧
  h'.getReg .x25 = h.getReg .x25 ∧
  h'.getReg .x26 = h.getReg .x26

theorem BootRegsPreserved.trans {a b c : MachineState}
    (h1 : BootRegsPreserved a b) (h2 : BootRegsPreserved b c) : BootRegsPreserved a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
   h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
   h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2.2⟩

structure BootInv (h h0 : MachineState) (acc : List Word) (st : BitSt) : Prop where
  lenLe : acc.length ≤ SG_N_UOPS
  s0    : h.getReg .x8  = VM_UOPS + BitVec.ofNat 64 (8 * acc.length)
  s1    : h.getReg .x9  = VM_UOPS + BitVec.ofNat 64 (8 * SG_N_UOPS)
  s5    : h.getReg .x2 = BitVec.ofNat 64 VM_SG_DATA_BASE
  bs    : BitStAt h st
  blob  : BlobAt h
  uops  : ∀ i (hi : i < acc.length),
    h.getMem (VM_UOPS + BitVec.ofNat 64 (8 * i)) = acc.reverse[i]'(by simp [hi])
  outM  : ∀ a : Word, (a.toNat < VM_LO ∨ 0xe01c38 ≤ a.toNat) → h.getMem a = h0.getMem a

/-! ### 1. `read_bit` (`PVSg 65 .. PVSg 74`) -/

theorem step_read_bit {h : MachineState} {st st' : BitSt} {bit : Nat} {retpc : Word}
    (hblob : BlobAt h) (hbs : BitStAt h st)
    (hcall : readBit st = some (bit, st'))
    (hpc : h.pc = PVSg 65)
    (ht3 : h.getReg .x28 = retpc) (hret : retpc &&& ~~~1#64 = retpc) :
    ∃ h' k, k ≤ 10 ∧ Steps hybridSignImage h k k h' ∧
      h'.pc = retpc ∧
      h'.getReg .x5 = BitVec.ofNat 64 bit ∧
      h'.getReg .x11 = ((h.getReg .x11 <<< 1) ||| BitVec.ofNat 64 bit) ∧
      bit < 2 ∧
      BitStAt h' st' ∧
      RbitPreserved h h' ∧
      (∀ a, h'.getMem a = h.getMem a) := by
  have st_chk := vmSgBlk b_rbit_chk (by decide) h hpc trivial
  set h1 := b_rbit_chk.res.toState h
  have h1_reg : ∀ r : Reg, h1.getReg r = h.getReg r := fun r => by cases r <;> rfl
  have h1_mem : ∀ a, h1.getMem a = h.getMem a := fun _ => rfl
  unfold readBit at hcall
  by_cases hnb0 : st.nbits = 0
  · simp only [hnb0, ↓reduceIte] at hcall
    cases hdrop : st.bs with
    | nil => rw [hdrop] at hcall; cases hcall
    | cons b rest =>
      rw [hdrop] at hcall
      simp only [Option.some.injEq, Prod.mk.injEq] at hcall
      obtain ⟨rfl, rfl⟩ := hcall
      have hpos_lt : st.pos < vmSgData.length := by
        by_contra hge
        have : vmSgData.drop st.pos = [] := List.drop_eq_nil_iff.mpr (by omega)
        rw [hbs.bsEq, this] at hdrop; cases hdrop
      have hb_eq : b = vmSgData[st.pos]'hpos_lt := by
        have hcons := List.drop_eq_getElem_cons hpos_lt
        rw [hbs.bsEq, hcons] at hdrop
        exact (List.cons.inj hdrop).1.symm
      have hrest_eq : rest = vmSgData.drop (st.pos + 1) := by
        have hcons := List.drop_eq_getElem_cons hpos_lt
        rw [hbs.bsEq, hcons] at hdrop
        exact (List.cons.inj hdrop).2.symm
      have h1_pc : h1.pc = PVSg 66 := by
        simp only [h1, Result.toState_pc, b_rbit_chk.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [hbs.s4, hnb0]; decide
      have hf_lbu : fetch hybridSignImage h1 = some (.base (.LBU .x19 .x18 0#12)) := by
        rw [vmSg_fetch_word 66 0x00094983#32 (by decide) h1 h1_pc]; rfl
      have hv_lbu : accessValid (h1.getReg .x18 + signExtend12 0#12) 1 = true := by
        rw [h1_reg .x18, hbs.s2, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
        exact blob_addr_valid st.pos hpos_lt
      have st_lbu := Steps.of_lbu hf_lbu hv_lbu
      set h2 := (h1.setReg .x19 ((h1.getByte (h1.getReg .x18 + signExtend12 0#12)).zeroExtend 64)).setPC (h1.pc + 4#64)
      have h2_pc : h2.pc = PVSg 67 := by change h1.pc + 4#64 = PVSg 67; rw [h1_pc]; decide
      have h2_s3 : h2.getReg .x19 = BitVec.ofNat 64 b.toNat := by
        have hg : h2.getReg .x19 = (h1.getByte (h1.getReg .x18 + signExtend12 0#12)).zeroExtend 64 := by
          simp [h2, MachineState.setPC, MachineState.setReg, MachineState.getReg]
        rw [hg, h1_reg .x18, hbs.s2, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
        have hgetb : h1.getByte (BitVec.ofNat 64 (VM_SG_DATA_BASE + st.pos)) = b := by
          simp only [MachineState.getByte, h1_mem]; exact (hblob st.pos hpos_lt).trans hb_eq.symm
        rw [hgetb]; apply BitVec.eq_of_toNat_eq
        simp [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
      have h2_s2 : h2.getReg .x18 = BitVec.ofNat 64 (VM_SG_DATA_BASE + st.pos) := by
        rw [show h2.getReg .x18 = h1.getReg .x18 from rfl, h1_reg .x18, hbs.s2]
      have h2_t3 : h2.getReg .x28 = retpc := by
        rw [show h2.getReg .x28 = h1.getReg .x28 from rfl, h1_reg .x28, ht3]
      have st_ref := vmSgBlk b_rbit_refill (by decide) h2 h2_pc trivial
      set h3 := b_rbit_refill.res.toState h2
      have st_ok := vmSgBlk b_rbit_ok (by decide) h3 rfl trivial
      set h4 := b_rbit_ok.res.toState h3
      have hb_lt : b.toNat < 256 := b.isLt
      have hand1 : (BitVec.ofNat 64 b.toNat &&& 1#64) = BitVec.ofNat 64 (b.toNat % 2) :=
        byte_and_1 b.toNat hb_lt
      have hshr1 : (BitVec.ofNat 64 b.toNat >>> ((1#64 : Word).toNat % 64)) = BitVec.ofNat 64 (b.toNat / 2) := by
        have : ((1#64 : Word).toNat % 64) = 1 := by decide
        rw [this]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]; omega
      refine ⟨h4, 10, le_rfl,
        Steps.of_eq (((st_chk.trans st_lbu).trans st_ref).trans st_ok)
          (by dsimp only [b_rbit_chk.res, b_rbit_refill.res, b_rbit_ok.res])
          (by dsimp only [b_rbit_chk.res, b_rbit_refill.res, b_rbit_ok.res]),
        ?_, ?_, ?_, by omega,
        { posLe := by dsimp only; omega, bsEq := hrest_eq, bufLt := by dsimp only; omega,
          nbLe := by dsimp only; decide,
          s2 := by
            change h2.getReg .x18 + 1#64 = _
            rw [h2_s2]; apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_SG_DATA_BASE]; rw [vmSgData_len] at hpos_lt; omega,
          s3 := by
            intro _
            change (h2.getReg .x19 >>> ((1#64 : Word).toNat % 64)) = _
            rw [h2_s3, hshr1],
          s4 := by change 8#64 + 0xffffffffffffffff#64 = BitVec.ofNat 64 7; decide },
        fun r h5 h11 h18 h19 h20 => by
          cases r <;> first | exact absurd rfl h5 | exact absurd rfl h11 | exact absurd rfl h18 | exact absurd rfl h19 | exact absurd rfl h20 | rfl,
        fun _ => rfl⟩
      · change (h2.getReg .x28 &&& 0xfffffffffffffffe#64) = retpc
        rw [h2_t3]; exact hret
      · change (h2.getReg .x19 &&& 1#64) = BitVec.ofNat 64 (b.toNat % 2)
        rw [h2_s3, hand1]
      · change ((h2.getReg .x11 <<< 1) ||| (h2.getReg .x19 &&& 1#64)) = _
        rw [show h2.getReg .x11 = h.getReg .x11 from rfl, h2_s3, hand1]
  · simp only [hnb0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hcall
    obtain ⟨rfl, rfl⟩ := hcall
    have hnb_nz : (BitVec.ofNat 64 st.nbits != 0#64) = true := by
      have : st.nbits ≤ 8 := hbs.nbLe; interval_cases st.nbits <;> first | exact absurd rfl hnb0 | decide
    have h1_pc : h1.pc = PVSg 69 := by
      simp only [h1, Result.toState_pc, b_rbit_chk.res, E.eval, BinOp.eval, CmpOp.eval]
      simp only [hbs.s4, hnb_nz]; decide
    have st_ok := vmSgBlk b_rbit_ok (by decide) h1 h1_pc trivial
    set h4 := b_rbit_ok.res.toState h1
    have hand1 : (BitVec.ofNat 64 st.buf &&& 1#64) = BitVec.ofNat 64 (st.buf % 2) :=
      byte_and_1 st.buf hbs.bufLt
    have hshr1 : (BitVec.ofNat 64 st.buf >>> ((1#64 : Word).toNat % 64)) = BitVec.ofNat 64 (st.buf / 2) := by
      have := hbs.bufLt; have : ((1#64 : Word).toNat % 64) = 1 := by decide
      rw [this]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]; omega
    have hsub1 : BitVec.ofNat 64 st.nbits + 0xffffffffffffffff#64 = BitVec.ofNat 64 (st.nbits - 1) := by
      have := hbs.nbLe; interval_cases st.nbits <;> first | exact absurd rfl hnb0 | decide
    refine ⟨h4, 7, by decide,
      Steps.of_eq (st_chk.trans st_ok)
        (by dsimp only [b_rbit_chk.res, b_rbit_ok.res])
        (by dsimp only [b_rbit_chk.res, b_rbit_ok.res]),
      ?_, ?_, ?_, by omega,
      { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := by dsimp only; have := hbs.bufLt; omega,
        nbLe := by dsimp only; have := hbs.nbLe; omega,
        s2 := hbs.s2,
        s3 := by intro _; change (h.getReg .x19 >>> ((1#64 : Word).toNat % 64)) = _; rw [hbs.s3 hnb0, hshr1],
        s4 := by change h.getReg .x20 + 0xffffffffffffffff#64 = _; rw [hbs.s4, hsub1] },
      fun r h5 h11 h18 h19 h20 => by
        cases r <;> first | exact absurd rfl h5 | exact absurd rfl h11 | exact absurd rfl h18 | exact absurd rfl h19 | exact absurd rfl h20 | rfl,
      fun _ => rfl⟩
    · change (h.getReg .x28 &&& 0xfffffffffffffffe#64) = retpc
      rw [ht3]; exact hret
    · change (h.getReg .x19 &&& 1#64) = BitVec.ofNat 64 (st.buf % 2)
      rw [hbs.s3 hnb0, hand1]
    · change ((h.getReg .x11 <<< 1) ||| (h.getReg .x19 &&& 1#64)) = _
      rw [hbs.s3 hnb0, hand1]

private theorem append_bit_nat {acc bit : Nat} (hbit : bit < 2) (hacc : acc * 2 + bit < 2 ^ 64) :
    ((BitVec.ofNat 64 acc <<< 1) ||| BitVec.ofNat 64 bit) = BitVec.ofNat 64 (acc * 2 + bit) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have hacc_mod : acc % 2 ^ 64 * 2 % 2 ^ 64 = acc * 2 := by omega
  rw [hacc_mod, Nat.mod_eq_of_lt (by omega : bit < 2 ^ 64),
    show acc * 2 = acc <<< 1 by rw [Nat.shiftLeft_eq],
    Nat.or_comm, nat_lor_eq_add_of_shift (a := bit) (b := acc) (k := 1) hbit]
  have hshift := Nat.shiftLeft_eq acc 1
  omega

/-! ### 2. `read_bits` (`PVSg 75 .. PVSg 80`) -/

theorem step_read_bits_aux :
    ∀ k (_hk : 0 < k) (_hklt : k < 64) (acc : Nat) (_hacc : acc < 2 ^ (64 - k))
      {h : MachineState} {st st' : BitSt} {val : Nat},
      BlobAt h → BitStAt h st →
      readBitsAux k acc st = some (val, st') →
      h.pc = PVSg 76 →
      h.getReg .x10 = BitVec.ofNat 64 k →
      h.getReg .x11 = BitVec.ofNat 64 acc →
      ∃ h' steps, steps ≤ 13 * k ∧ Steps hybridSignImage h steps steps h' ∧
        h'.pc = PVSg 79 ∧
        h'.getReg .x11 = BitVec.ofNat 64 val ∧
        h'.getReg .x1 = h.getReg .x1 ∧
        val < 2 ^ 64 ∧
        BitStAt h' st' ∧
        BootRegsPreserved h h' ∧
        (∀ a, h'.getMem a = h.getMem a) := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ hklt acc hacc h st st' val hblob hbs hcall hpc ha0 ha1
    unfold readBitsAux at hcall
    cases hr : readBit st with
    | none => rw [hr] at hcall; cases hcall
    | some p =>
      rcases p with ⟨bit, st1⟩
      rw [hr] at hcall
      simp only [Bind.bind, Option.bind_some] at hcall
      have st_call := vmSgBlk b_rb_call (by decide) h hpc trivial
      set h1 := b_rb_call.res.toState h
      have h1_bs : BitStAt h1 st :=
        { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := hbs.bufLt, nbLe := hbs.nbLe,
          s2 := hbs.s2, s3 := hbs.s3, s4 := hbs.s4 }
      obtain ⟨h2, krb, hkrb, st_rb, h2_pc, _, h2_acc, hbit_lt, h2_bs, h2_pres, h2_mem⟩ :=
        step_read_bit (retpc := PVSg 77) (hblob.of_mem_eq (h' := h1) (fun _ => rfl)) h1_bs hr rfl rfl (by decide)
      have st_step := vmSgBlk b_rb_step (by decide) h2 h2_pc trivial
      set h3 := b_rb_step.res.toState h2
      have h3_a1 : h3.getReg .x11 = BitVec.ofNat 64 (acc * 2 + bit) := by
        change h2.getReg .x11 = _
        rw [h2_acc, show h1.getReg .x11 = BitVec.ofNat 64 acc from ha1]
        apply append_bit_nat hbit_lt
        have hpow : 2 ^ (64 - (k + 1)) * 2 ≤ 2 ^ 64 := by
          rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have h3_a0 : h3.getReg .x10 = BitVec.ofNat 64 k := by
        change h2.getReg .x10 + 0xffffffffffffffff#64 = BitVec.ofNat 64 k
        rw [h2_pres .x10 (by decide) (by decide) (by decide) (by decide) (by decide),
            show h1.getReg .x10 = BitVec.ofNat 64 (k + 1) from ha0]
        exact bv_succ_add_neg1 k
      have h3_ra : h3.getReg .x1 = h.getReg .x1 :=
        h2_pres .x1 (by decide) (by decide) (by decide) (by decide) (by decide)
      have h3_boot : BootRegsPreserved h h3 :=
        ⟨h2_pres .x8 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x9 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x16 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x2 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x22 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x23 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x24 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x25 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x26 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
      have h3_bs : BitStAt h3 st1 :=
        { posLe := h2_bs.posLe, bsEq := h2_bs.bsEq, bufLt := h2_bs.bufLt, nbLe := h2_bs.nbLe,
          s2 := h2_bs.s2, s3 := h2_bs.s3, s4 := h2_bs.s4 }
      have h3_mem : ∀ a, h3.getMem a = h.getMem a := fun a => h2_mem a
      have h3_blob : BlobAt h3 := hblob.of_mem_eq h3_mem
      by_cases hk0 : k = 0
      · rw [hk0] at hcall h3_a0 hacc
        simp only [readBitsAux, Option.some.injEq, Prod.mk.injEq] at hcall
        obtain ⟨rfl, rfl⟩ := hcall
        have h3_pc : h3.pc = PVSg 79 := by
          simp only [h3, Result.toState_pc, b_rb_step.res, E.eval, BinOp.eval, CmpOp.eval]
          have hz : h2.getReg .x10 + 0xffffffffffffffff#64 = 0#64 := h3_a0
          simp only [hz]; decide
        have hval_lt : acc * 2 + bit < 2 ^ 64 := by
          have : 2 ^ (64 - (0 + 1)) * 2 = 2 ^ 64 := by rw [← Nat.pow_succ]
          omega
        exact ⟨h3, 1 + krb + 2, by omega,
          Steps.of_eq ((st_call.trans st_rb).trans st_step)
            (by dsimp only [b_rb_call.res, b_rb_step.res])
            (by dsimp only [b_rb_call.res, b_rb_step.res]),
          h3_pc, h3_a1, h3_ra, hval_lt, h3_bs, h3_boot, h3_mem⟩
      · have hnz : (BitVec.ofNat 64 k != 0#64) = true :=
          bv_ofNat_bne_zero hk0 (by omega)
        have h3_pc : h3.pc = PVSg 76 := by
          simp only [h3, Result.toState_pc, b_rb_step.res, E.eval, BinOp.eval, CmpOp.eval]
          simp only [show h2.getReg .x10 + 0xffffffffffffffff#64 = BitVec.ofNat 64 k from h3_a0, hnz]
          decide
        have hacc' : acc * 2 + bit < 2 ^ (64 - k) := by
          have hpow : 2 ^ (64 - k) = 2 ^ (64 - (k + 1)) * 2 := by
            rw [show 64 - k = (64 - (k + 1)) + 1 by omega, Nat.pow_succ]
          omega
        obtain ⟨h4, ktail, hktail, st_tail, h4_pc, h4_a1, h4_ra, hval_lt, h4_bs, h4_boot, h4_mem⟩ :=
          ih (by omega) (by omega) (acc * 2 + bit) hacc' h3_blob h3_bs hcall h3_pc h3_a0 h3_a1
        exact ⟨h4, 1 + krb + 2 + ktail, by omega,
          Steps.of_eq (((st_call.trans st_rb).trans st_step).trans st_tail)
            (by dsimp only [b_rb_call.res, b_rb_step.res])
            (by dsimp only [b_rb_call.res, b_rb_step.res]),
          h4_pc, h4_a1, h4_ra.trans h3_ra, hval_lt, h4_bs,
          h3_boot.trans h4_boot, fun a => (h4_mem a).trans (h3_mem a)⟩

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
      have hblt : bit < 2 := by
        unfold readBit at hr
        split_ifs at hr
        · cases hs : st.bs with
          | nil => simp [hs] at hr
          | cons b rest => simp [hs] at hr; rcases hr with ⟨rfl, rfl⟩; omega
        · simp at hr; rcases hr with ⟨rfl, rfl⟩; omega
      have h1 := ih (acc * 2 + bit) st1 val st' h
      have hpow : (acc * 2 + bit + 1) * 2 ^ k ≤ (acc + 1) * 2 ^ (k + 1) := by
        rw [pow_succ]; nlinarith
      omega

theorem step_read_bits {h : MachineState} {k val : Nat} {st st' : BitSt} {retpc : Word}
    (hblob : BlobAt h) (hbs : BitStAt h st)
    (hklt : k < 64)
    (hcall : readBits k st = some (val, st'))
    (hpc : h.pc = PVSg 75)
    (ha0 : h.getReg .x10 = BitVec.ofNat 64 k)
    (hra : h.getReg .x1 = retpc) (hret : retpc &&& ~~~1#64 = retpc) :
    ∃ h' steps, steps ≤ 13 * k + 3 ∧ Steps hybridSignImage h steps steps h' ∧
      h'.pc = retpc ∧
      h'.getReg .x10 = BitVec.ofNat 64 val ∧
      val < 2 ^ k ∧
      BitStAt h' st' ∧
      BootRegsPreserved h h' ∧
      (∀ a, h'.getMem a = h.getMem a) := by
  unfold readBits at hcall
  by_cases hk0 : k = 0
  · simp [hk0] at hcall
  simp only [hk0, ↓reduceIte] at hcall
  have hval_lt : val < 2 ^ k := by simpa using readBitsAux_lt k 0 st val st' hcall
  have st_init := vmSgBlk b_rb_init (by decide) h hpc trivial
  set h1 := b_rb_init.res.toState h
  have h1_bs : BitStAt h1 st :=
    { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := hbs.bufLt, nbLe := hbs.nbLe,
      s2 := hbs.s2, s3 := hbs.s3, s4 := hbs.s4 }
  obtain ⟨h2, klp, hklp, st_lp, h2_pc, h2_a1, h2_ra, _, h2_bs, h2_boot, h2_mem⟩ :=
    step_read_bits_aux k (by omega) hklt 0 (Nat.two_pow_pos _) (hblob.of_mem_eq (h' := h1) (fun _ => rfl)) h1_bs hcall rfl ha0 rfl
  have st_ret := vmSgBlk b_rb_ret (by decide) h2 h2_pc trivial
  set h3 := b_rb_ret.res.toState h2
  exact ⟨h3, 1 + klp + 2, by omega,
    Steps.of_eq ((st_init.trans st_lp).trans st_ret)
      (by dsimp only [b_rb_init.res, b_rb_ret.res])
      (by dsimp only [b_rb_init.res, b_rb_ret.res]),
    by change (h2.getReg .x1 &&& 0xfffffffffffffffe#64) = retpc; rw [h2_ra, show h1.getReg .x1 = h.getReg .x1 from rfl, hra]; exact hret,
    h2_a1, hval_lt,
    { posLe := h2_bs.posLe, bsEq := h2_bs.bsEq, bufLt := h2_bs.bufLt, nbLe := h2_bs.nbLe,
      s2 := h2_bs.s2, s3 := h2_bs.s3, s4 := h2_bs.s4 },
    h2_boot, h2_mem⟩

/-! ### 3. `huff_dec` (`PVSg 82 .. PVSg 95`) -/

private def signedHuffSymbol (value : Nat) : Word :=
  (BitVec.ofNat 8 value).signExtend 64

private def huffValue (indexed : Bool) (value : Nat) : Word :=
  if indexed then BitVec.ofNat 64 value else signedHuffSymbol value

private theorem signedHuffSymbol_truncate (value : Nat) (bound : value < 256) :
    (signedHuffSymbol value).truncate 8 = (BitVec.ofNat 64 value).truncate 8 := by
  have allSymbols : ∀ i : Fin 256,
      (signedHuffSymbol i.val).truncate 8 = (BitVec.ofNat 64 i.val).truncate 8 := by decide +kernel
  exact allSymbols ⟨value, bound⟩

theorem step_huff_dec_aux (indexed : Bool) (tblOff tblLen : Nat)
    (htbl_end : tblOff + tblLen ≤ vmSgData.length) (htbl_ge : MAX_HLEN ≤ tblLen) (htbl_max : tblLen ≤ MAX_HLEN + 256) :
    ∀ (cnts : List Byte) (step code first idx : Nat)
      {h : MachineState} {st st' : BitSt} {sym : Nat},
      step + cnts.length = MAX_HLEN →
      cnts = ((vmSgData.drop tblOff).take MAX_HLEN).drop step →
      code < 2 ^ step → first ≤ 2 * code → first % 2 = 0 → idx ≤ 256 * step →
      BlobAt h → BitStAt h st →
      huffDecAux indexed (((vmSgData.drop tblOff).take tblLen).drop MAX_HLEN) cnts code first idx st = some (sym, st') →
      h.pc = PVSg 85 →
      h.getReg .x10 = BitVec.ofNat 64 (VM_SG_DATA_BASE + tblOff) →
      h.getReg .x11 = BitVec.ofNat 64 (code - first / 2) →
      h.getReg .x13 = BitVec.ofNat 64 idx →
      h.getReg .x14 = BitVec.ofNat 64 (VM_SG_DATA_BASE + tblOff + step) →
      ∃ h' steps, steps ≤ 18 * cnts.length + 5 ∧ Steps hybridSignImage h steps steps h' ∧
        h'.pc = PVSg 95 ∧
        h'.getReg (if indexed then .x13 else .x10) = huffValue indexed sym ∧
        h'.getReg .x1 = h.getReg .x1 ∧
        sym < 256 ∧
        BitStAt h' st' ∧
        BootRegsPreserved h h' ∧
        (∀ a, h'.getMem a = h.getMem a) := by
  intro cnts
  induction cnts with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcall; simp [huffDecAux] at hcall
  | cons cb rest ih =>
    intro step code first idx h st st' sym hlen hcnts hcode hfirst heven hidx hblob hbs hcall
      hpc ha0 ha1 ha3 ha4
    unfold huffDecAux at hcall
    cases hr : readBit st with
    | none => rw [hr] at hcall; cases hcall
    | some p =>
      rcases p with ⟨bit, st1⟩
      rw [hr] at hcall
      simp only [Bind.bind, Option.bind_some] at hcall
      have hstep_lt : step < MAX_HLEN := by simp at hlen; omega
      have hpos_lt : tblOff + step < vmSgData.length := by omega
      have hcb_eq : cb = vmSgData[tblOff + step]'hpos_lt := by
        have h0 : (cb :: rest)[0]? = some cb := rfl
        rw [hcnts, List.getElem?_drop, List.getElem?_take, if_pos (by omega),
            List.getElem?_drop, List.getElem?_eq_getElem (by omega)] at h0
        simpa [Nat.add_zero] using h0.symm
      have st_call := vmSgBlk b_hd_call (by decide) h hpc trivial
      set h1 := b_hd_call.res.toState h
      have h1_bs : BitStAt h1 st :=
        { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := hbs.bufLt, nbLe := hbs.nbLe,
          s2 := hbs.s2, s3 := hbs.s3, s4 := hbs.s4 }
      obtain ⟨h2, krb, hkrb, st_rb, h2_pc, _, h2_acc, hbit_lt, h2_bs, h2_pres, h2_mem⟩ :=
        step_read_bit (retpc := PVSg 86) (hblob.of_mem_eq (h' := h1) (fun _ => rfl)) h1_bs hr rfl rfl (by decide)
      have hcode'_lt : code * 2 + bit < 2 ^ (step + 1) := by rw [pow_succ]; omega
      have hpow_step : 2 ^ (step + 1) ≤ 512 := by
        have : 2 ^ MAX_HLEN = 512 := by decide
        rw [← this]; exact Nat.pow_le_pow_right (by decide) (by omega)
      -- x11 holds the code relative to the first canonical code at this depth.
      have hres_eq : (code - first / 2) * 2 + bit = code * 2 + bit - first := by omega
      have h3_a1 : h2.getReg .x11 = BitVec.ofNat 64 (code * 2 + bit - first) := by
        rw [h2_acc, show h1.getReg .x11 = BitVec.ofNat 64 (code - first / 2) from ha1, ← hres_eq]
        exact append_bit_nat hbit_lt (by omega)
      have h3_a4 : h2.getReg .x14 = BitVec.ofNat 64 (VM_SG_DATA_BASE + tblOff + step) :=
        (h2_pres .x14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha4
      have hf_lbu1 : fetch hybridSignImage h2 = some (.base (.LBU .x6 .x14 0#12)) := by
        rw [vmSg_fetch_word 86 0x00074303#32 (by decide) h2 h2_pc]; rfl
      have hv_lbu1 : accessValid (h2.getReg .x14 + signExtend12 0#12) 1 = true := by
        rw [h3_a4, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, Nat.add_assoc]
        exact blob_addr_valid (tblOff + step) hpos_lt
      have st_lbu1 := Steps.of_lbu hf_lbu1 hv_lbu1
      set h4 := (h2.setReg .x6 ((h2.getByte (h2.getReg .x14 + signExtend12 0#12)).zeroExtend 64)).setPC (h2.pc + 4#64)
      have h4_pc : h4.pc = PVSg 87 := by change h2.pc + 4#64 = PVSg 87; rw [h2_pc]; decide
      have h4_mem : ∀ a, h4.getMem a = h.getMem a := fun a => h2_mem a
      have h4_t1 : h4.getReg .x6 = BitVec.ofNat 64 cb.toNat := by
        have hg : h4.getReg .x6 = (h2.getByte (h2.getReg .x14 + signExtend12 0#12)).zeroExtend 64 := by
          simp [h4, MachineState.setPC, MachineState.setReg, MachineState.getReg]
        rw [hg, h3_a4, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, Nat.add_assoc]
        have hgetb : h2.getByte (BitVec.ofNat 64 (VM_SG_DATA_BASE + (tblOff + step))) = cb := by
          simp only [MachineState.getByte]
          have : ∀ a, h2.getMem a = h.getMem a := fun a => h2_mem a
          rw [this]; exact (hblob (tblOff + step) hpos_lt).trans hcb_eq.symm
        rw [hgetb]; apply BitVec.eq_of_toNat_eq
        simp [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
      have h4_a1 : h4.getReg .x11 = BitVec.ofNat 64 (code * 2 + bit - first) := h3_a1
      have h4_a0 : h4.getReg .x10 = BitVec.ofNat 64 (VM_SG_DATA_BASE + tblOff) :=
        (h2_pres .x10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha0
      have h4_a3 : h4.getReg .x13 = BitVec.ofNat 64 idx :=
        (h2_pres .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha3
      have h4_a4 : h4.getReg .x14 = BitVec.ofNat 64 (VM_SG_DATA_BASE + tblOff + step) := h3_a4
      have h4_ra : h4.getReg .x1 = h.getReg .x1 :=
        h2_pres .x1 (by decide) (by decide) (by decide) (by decide) (by decide)
      have h4_boot : BootRegsPreserved h h4 :=
        ⟨h2_pres .x8 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x9 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x16 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x2 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x22 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x23 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x24 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x25 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x26 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
      have st_cmp := vmSgBlk b_hd_cmp (by decide) h4 h4_pc trivial
      set h5 := b_hd_cmp.res.toState h4
      have hcb_lt : cb.toNat < 256 := cb.isLt
      have hult_eq : BitVec.ult (BitVec.ofNat 64 (code * 2 + bit - first)) (BitVec.ofNat 64 cb.toNat) =
          decide (code * 2 + bit < first + cb.toNat) := by
        simp only [BitVec.ult, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : code * 2 + bit - first < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : cb.toNat < 2 ^ 64)]
        have hit_iff : code * 2 + bit - first < cb.toNat ↔ code * 2 + bit < first + cb.toNat := by omega
        by_cases hit : code * 2 + bit < first + cb.toNat
        · simp only [decide_eq_true hit, decide_eq_true (hit_iff.mpr hit)]
        · simp only [decide_eq_false hit, decide_eq_false (fun h => hit (hit_iff.mp h))]
      by_cases hhit : code * 2 + bit < first + cb.toNat
      · -- HIT branch
        simp only [hhit, ↓reduceIte] at hcall
        cases hgetsym : (((vmSgData.drop tblOff).take tblLen).drop MAX_HLEN)[idx + (code * 2 + bit - first)]? with
        | none => rw [hgetsym] at hcall; cases hcall
        | some sb =>
          rw [hgetsym] at hcall
          simp only [Bind.bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hcall
          obtain ⟨rfl, rfl⟩ := hcall
          have hsym_idx_lt : idx + (code * 2 + bit - first) < tblLen - MAX_HLEN := by
            have := (List.getElem?_eq_some_iff.mp hgetsym).1
            simp only [List.length_drop, List.length_take] at this; omega
          have hsym_pos_lt : tblOff + MAX_HLEN + (idx + (code * 2 + bit - first)) < vmSgData.length := by omega
          have hsb_eq : sb = vmSgData[tblOff + MAX_HLEN + (idx + (code * 2 + bit - first))]'hsym_pos_lt := by
            rw [List.getElem?_drop, List.getElem?_take, if_pos (by omega), List.getElem?_drop,
                List.getElem?_eq_getElem (by omega)] at hgetsym
            have := Option.some.inj hgetsym
            have heq_idx : tblOff + (MAX_HLEN + (idx + (code * 2 + bit - first))) =
                tblOff + MAX_HLEN + (idx + (code * 2 + bit - first)) := by omega
            simpa [heq_idx] using this.symm
          have h5_pc : h5.pc = PVSg 92 := by
            simp only [h5, Result.toState_pc, b_hd_cmp.res, E.eval, BinOp.eval, CmpOp.eval]
            simp only [h4_a1, h4_t1, hult_eq, decide_eq_true hhit]; decide
          have st_hit1 := vmSgBlk b_hd_hit1 (by decide) h5 h5_pc trivial
          set h6 := b_hd_hit1.res.toState h5
          have h6_a0 : h6.getReg .x10 = BitVec.ofNat 64 (VM_SG_DATA_BASE + tblOff + (idx + (code * 2 + bit - first))) := by
            change h4.getReg .x10 + (h4.getReg .x13 + h4.getReg .x11) = _
            rw [h4_a0, h4_a3, h4_a1]
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_SG_DATA_BASE]
            rw [vmSgData_len] at hsym_pos_lt; omega
          have haddr_sym : h6.getReg .x10 + signExtend12 9#12 =
              BitVec.ofNat 64 (VM_SG_DATA_BASE + (tblOff + MAX_HLEN + (idx + (code * 2 + bit - first)))) := by
            rw [h6_a0, show signExtend12 9#12 = 9#64 from by decide]
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_SG_DATA_BASE, MAX_HLEN]
            rw [vmSgData_len] at hsym_pos_lt; omega
          have hf_lb2 : fetch hybridSignImage h6 = some (.base (.LB .x10 .x10 9#12)) := by
            rw [vmSg_fetch_word 94 0x00950503#32 (by decide) h6 rfl]; rfl
          have hv_lb2 : accessValid (h6.getReg .x10 + signExtend12 9#12) 1 = true := by
            rw [haddr_sym]; exact blob_addr_valid _ hsym_pos_lt
          have st_lb2 := steps_of_lb hf_lb2 hv_lb2
          set h7 := (h6.setReg .x10 ((h6.getByte (h6.getReg .x10 + signExtend12 9#12)).signExtend 64)).setPC (h6.pc + 4#64)
          have h7_pc : h7.pc = PVSg 95 := by change h6.pc + 4#64 = PVSg 95; change PVSg 94 + 4#64 = PVSg 95; decide
          have h7_a0 : h7.getReg .x10 = signedHuffSymbol sb.toNat := by
            have hg : h7.getReg .x10 = (h6.getByte (h6.getReg .x10 + signExtend12 9#12)).signExtend 64 := by
              simp [h7, MachineState.setPC, MachineState.setReg, MachineState.getReg]
            rw [hg, haddr_sym]
            have hgetb : h6.getByte (BitVec.ofNat 64 (VM_SG_DATA_BASE + (tblOff + MAX_HLEN + (idx + (code * 2 + bit - first))))) = sb := by
              simp only [MachineState.getByte]
              have hm6 : ∀ a, h6.getMem a = h.getMem a := fun a => h4_mem a
              rw [hm6]; exact (hblob _ hsym_pos_lt).trans hsb_eq.symm
            rw [hgetb]
            simp only [signedHuffSymbol, BitVec.ofNat_toNat, BitVec.setWidth_eq]
          have h7_a3 : h7.getReg .x13 = BitVec.ofNat 64 (idx + (code * 2 + bit - first)) := by
            change h4.getReg .x13 + h4.getReg .x11 = _
            rw [h4_a3, h4_a1]
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
            omega
          have h7_sym :
              h7.getReg (if indexed then .x13 else .x10) =
                huffValue indexed (if indexed then idx + (code * 2 + bit - first) else sb.toNat) := by
            cases indexed <;> first | exact h7_a0 | exact h7_a3
          have h7_sym_lt : (if indexed then idx + (code * 2 + bit - first) else sb.toNat) < 256 := by
            cases indexed
            · exact sb.isLt
            · change idx + (code * 2 + bit - first) < 256
              omega
          refine ⟨h7, 1 + krb + 1 + 1 + 2 + 1, by simp; omega,
            Steps.of_eq (((((st_call.trans st_rb).trans st_lbu1).trans st_cmp).trans st_hit1).trans st_lb2)
              (by dsimp only [b_hd_call.res, b_hd_cmp.res, b_hd_hit1.res])
              (by dsimp only [b_hd_call.res, b_hd_cmp.res, b_hd_hit1.res]),
            h7_pc, h7_sym, h4_ra, h7_sym_lt,
            { posLe := h2_bs.posLe, bsEq := h2_bs.bsEq, bufLt := h2_bs.bufLt, nbLe := h2_bs.nbLe,
              s2 := h2_bs.s2, s3 := h2_bs.s3, s4 := h2_bs.s4 },
            h4_boot, h4_mem⟩
      · -- MISS branch: `b_hd_next` (4 insns) → loop back to `PVSg 85`!
        simp only [hhit, ↓reduceIte] at hcall
        have h5_pc : h5.pc = PVSg 88 := by
          simp only [h5, Result.toState_pc, b_hd_cmp.res, E.eval, BinOp.eval, CmpOp.eval]
          simp only [h4_a1, h4_t1, hult_eq, decide_eq_false hhit]; decide
        have st_next := vmSgBlk b_hd_next (by decide) h5 h5_pc trivial
        set h6 := b_hd_next.res.toState h5
        have h6_a1 : h6.getReg .x11 = BitVec.ofNat 64 (code * 2 + bit - ((first + cb.toNat) * 2) / 2) := by
          change h4.getReg .x11 - h4.getReg .x6 = _
          rw [h4_a1, h4_t1]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
          omega
        have h6_a3 : h6.getReg .x13 = BitVec.ofNat 64 (idx + cb.toNat) := by
          change h4.getReg .x13 + h4.getReg .x6 = _
          rw [h4_a3, h4_t1]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have h6_a4 : h6.getReg .x14 = BitVec.ofNat 64 (VM_SG_DATA_BASE + tblOff + (step + 1)) := by
          change h4.getReg .x14 + 1#64 = _
          rw [h4_a4]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_SG_DATA_BASE]
          rw [vmSgData_len] at hpos_lt; omega
        have hrest_eq : rest = ((vmSgData.drop tblOff).take MAX_HLEN).drop (step + 1) := by
          have hdrop_succ : ∀ (l : List Byte) (n : Nat), l.drop (n + 1) = (l.drop n).tail := by
            intro l n; induction n generalizing l with
            | zero => cases l <;> rfl
            | succ n ih => cases l with | nil => rfl | cons _ t => exact ih t
          rw [hdrop_succ, ← hcnts]; rfl
        have h6_bs : BitStAt h6 st1 :=
          { posLe := h2_bs.posLe, bsEq := h2_bs.bsEq, bufLt := h2_bs.bufLt, nbLe := h2_bs.nbLe,
            s2 := h2_bs.s2, s3 := h2_bs.s3, s4 := h2_bs.s4 }
        have h6_mem : ∀ a, h6.getMem a = h.getMem a := fun a => h4_mem a
        obtain ⟨h7, ktail, hktail, st_tail, h7_pc, h7_a0, h7_ra, hsym_lt, h7_bs, h7_boot, h7_mem⟩ :=
          ih (step + 1) (code * 2 + bit) ((first + cb.toNat) * 2) (idx + cb.toNat)
            (by simp at hlen; omega) hrest_eq hcode'_lt (by omega) (by omega) (by omega)
            (hblob.of_mem_eq h6_mem) h6_bs hcall rfl h4_a0 h6_a1 h6_a3 h6_a4
        exact ⟨h7, 1 + krb + 1 + 1 + 4 + ktail, by simp; omega,
          Steps.of_eq (((((st_call.trans st_rb).trans st_lbu1).trans st_cmp).trans st_next).trans st_tail)
            (by dsimp only [b_hd_call.res, b_hd_cmp.res, b_hd_next.res])
            (by dsimp only [b_hd_call.res, b_hd_cmp.res, b_hd_next.res]),
          h7_pc, h7_a0, h7_ra.trans h4_ra, hsym_lt, h7_bs,
          h4_boot.trans h7_boot, fun a => (h7_mem a).trans (h6_mem a)⟩

theorem step_huff_dec_mode (indexed : Bool) (tblOff tblLen : Nat)
    (htbl_end : tblOff + tblLen ≤ vmSgData.length) (htbl_ge : MAX_HLEN ≤ tblLen) (htbl_max : tblLen ≤ MAX_HLEN + 256)
    {h : MachineState} {st st' : BitSt} {sym : Nat} {retpc : Word}
    (hblob : BlobAt h) (hbs : BitStAt h st)
    (hcall : huffDecMode indexed ((vmSgData.drop tblOff).take tblLen) st = some (sym, st'))
    (hpc : h.pc = PVSg 82)
    (ha0 : h.getReg .x10 = BitVec.ofNat 64 (VM_SG_DATA_BASE + tblOff))
    (hra : h.getReg .x1 = retpc) (hret : retpc &&& ~~~1#64 = retpc) :
    ∃ h' steps, steps ≤ 210 ∧ Steps hybridSignImage h steps steps h' ∧
      h'.pc = retpc ∧
      h'.getReg (if indexed then .x13 else .x10) = huffValue indexed sym ∧
      sym < 256 ∧
      BitStAt h' st' ∧
      BootRegsPreserved h h' ∧
      (∀ a, h'.getMem a = h.getMem a) := by
  have htake_eq : ((vmSgData.drop tblOff).take tblLen).take MAX_HLEN =
      (vmSgData.drop tblOff).take MAX_HLEN := by
    rw [List.take_take, Nat.min_eq_left htbl_ge]
  unfold huffDecMode at hcall
  rw [htake_eq] at hcall
  have hst_init := vmSgBlk b_hd_init (by decide) h hpc trivial
  set h1 := b_hd_init.res.toState h
  have h1_bs : BitStAt h1 st :=
    { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := hbs.bufLt, nbLe := hbs.nbLe,
      s2 := hbs.s2, s3 := hbs.s3, s4 := hbs.s4 }
  have hcnts_len : ((vmSgData.drop tblOff).take MAX_HLEN).length = MAX_HLEN := by
    simp only [List.length_take, List.length_drop]; omega
  obtain ⟨h2, klp, hklp, st_lp, h2_pc, h2_a0, h2_ra, hsym_lt, h2_bs, h2_boot, h2_mem⟩ :=
    step_huff_dec_aux indexed tblOff tblLen htbl_end htbl_ge htbl_max
      ((vmSgData.drop tblOff).take MAX_HLEN) 0 0 0 0
      (by omega) rfl (by decide) (by decide) (by decide) (by decide)
      (hblob.of_mem_eq (h' := h1) (fun _ => rfl)) h1_bs hcall rfl ha0 rfl rfl
      (by change h.getReg .x10 = BitVec.ofNat 64 (VM_SG_DATA_BASE + tblOff + 0); simpa using ha0)
  have st_ret := vmSgBlk b_hd_ret (by decide) h2 h2_pc trivial
  set h3 := b_hd_ret.res.toState h2
  exact ⟨h3, 3 + klp + 1, by rw [hcnts_len] at hklp; unfold MAX_HLEN at hklp; omega,
    Steps.of_eq ((hst_init.trans st_lp).trans st_ret)
      (by dsimp only [b_hd_init.res, b_hd_ret.res])
      (by dsimp only [b_hd_init.res, b_hd_ret.res]),
    by change (h2.getReg .x1 &&& 0xfffffffffffffffe#64) = retpc; rw [h2_ra, show h1.getReg .x1 = h.getReg .x1 from rfl, hra]; exact hret,
    by cases indexed <;> exact h2_a0, hsym_lt,
    { posLe := h2_bs.posLe, bsEq := h2_bs.bsEq, bufLt := h2_bs.bufLt, nbLe := h2_bs.nbLe,
      s2 := h2_bs.s2, s3 := h2_bs.s3, s4 := h2_bs.s4 },
    h2_boot, h2_mem⟩

/-! ### 4. `lz_cp` (`PVSg 21 .. PVSg 29`) -/

theorem step_lz_cp {h0 : MachineState} {st : BitSt} (op : Word) :
    ∀ (ln dist : Nat) (_hln : 0 < ln) (_hdist : 0 < dist)
      {acc acc' : List Word} {h : MachineState},
      dist ≤ acc.length → acc.length + ln ≤ SG_N_UOPS →
      copyBiasedRev (copyBias op) ln dist acc = some acc' →
      BootInv h h0 acc st →
      h.pc = PVSg 21 →
      h.getReg .x5 = VM_UOPS + BitVec.ofNat 64 (8 * (acc.length - dist)) →
      h.getReg .x26 = BitVec.ofNat 64 ln →
      h.getReg .x25 = op →
      ∃ h', Steps hybridSignImage h (9 * ln) (9 * ln) h' ∧
        h'.pc = PVSg 30 ∧
        BootInv h' h0 acc' st := by
  intro ln
  induction ln with
  | zero => intro _ hln; omega
  | succ ln ih =>
    intro dist _ hdist acc acc' h hdle hle hcp hinv hpc ht0 hs10 hop
    unfold copyBiasedRev at hcp
    have hidx_lt : dist - 1 < acc.length := by omega
    have hget : acc[dist - 1]? = some (acc[dist - 1]'hidx_lt) := List.getElem?_eq_getElem hidx_lt
    rw [hget] at hcp
    simp only [Bind.bind, Option.bind_some] at hcp
    set w := acc[dist - 1]'hidx_lt
    have hsrc_idx : acc.length - dist < acc.length := by omega
    have hw_rev : acc.reverse[acc.length - dist]'(by simp [hsrc_idx]) = w := by
      rw [List.getElem_reverse]
      congr 1; omega
    have hv_src : accessValid (VM_UOPS + BitVec.ofNat 64 (8 * (acc.length - dist))) 8 = true := by
      apply accessValid_of_nat _ 8
      · simp only [VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat, MEMORY_BYTES, SG_N_UOPS] at hle ⊢; omega
      · simp only [VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat, SG_N_UOPS] at hle ⊢; omega
    have hv_dst : accessValid (VM_UOPS + BitVec.ofNat 64 (8 * acc.length)) 8 = true := by
      apply accessValid_of_nat _ 8
      · simp only [VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat, MEMORY_BYTES, SG_N_UOPS] at hle ⊢; omega
      · simp only [VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat, SG_N_UOPS] at hle ⊢; omega
    have hobl : b_lz_cp.res.obligs h := by
      simp only [Result.obligs, b_lz_cp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        ht0, hinv.s0, BitVec.add_zero]
      exact ⟨hv_dst, hv_src⟩
    have st1 := vmSgBlk b_lz_cp (by decide) h hpc hobl
    set h1 := b_lz_cp.res.toState h
    have h1_mem : ∀ a, h1.getMem a =
        if a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then w + copyBias op else h.getMem a := by
      intro a
      simp only [h1, Result.toState_getMem, b_lz_cp.res, memEval, Addr.eval, E.eval,
        ht0, hinv.s0, BitVec.add_zero, hinv.uops (acc.length - dist) hsrc_idx, hw_rev, BinOp.eval,
        copyBias, hop, show ((33#64 : Word).toNat % 64) = 33 by decide]
    have h1_s0 : h1.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * ((w + copyBias op) :: acc).length) := by
      change h.getReg .x8 + 8#64 = _
      rw [hinv.s0]; apply BitVec.eq_of_toNat_eq
      simp only [VM_UOPS, List.length_cons, BitVec.toNat_add, BitVec.toNat_ofNat, SG_N_UOPS] at hle ⊢; omega
    have h1_t0 : h1.getReg .x5 = VM_UOPS + BitVec.ofNat 64 (8 * (((w + copyBias op) :: acc).length - dist)) := by
      change h.getReg .x5 + 8#64 = _
      rw [ht0]; apply BitVec.eq_of_toNat_eq
      simp only [VM_UOPS, List.length_cons, BitVec.toNat_add, BitVec.toNat_ofNat, SG_N_UOPS] at hle hdle ⊢; omega
    have h1_s10 : h1.getReg .x26 = BitVec.ofNat 64 ln := by
      change h.getReg .x26 + 0xffffffffffffffff#64 = BitVec.ofNat 64 ln
      rw [hs10]; exact bv_succ_add_neg1 ln
    have h1_inv : BootInv h1 h0 ((w + copyBias op) :: acc) st :=
      { lenLe := by simp; omega, s0 := h1_s0, s1 := hinv.s1, s5 := hinv.s5,
        bs := { posLe := hinv.bs.posLe, bsEq := hinv.bs.bsEq, bufLt := hinv.bs.bufLt, nbLe := hinv.bs.nbLe,
                s2 := hinv.bs.s2, s3 := hinv.bs.s3, s4 := hinv.bs.s4 },
        blob := hinv.blob.of_set_uop (idx := acc.length) (by omega) (fun a hne => by rw [h1_mem, if_neg hne]),
        uops := fun i hi => by
          rw [h1_mem]
          simp only [List.length_cons] at hi
          by_cases heq : i = acc.length
          · subst heq; rw [if_pos rfl]
            simp [List.reverse_cons]
          · rw [if_neg (uops_slot_ne_earlier acc.length i (by omega) (by omega)), hinv.uops i (by omega)]
            simp [List.reverse_cons, List.getElem_append_left (show i < acc.reverse.length by simp; omega)],
        outM := fun a ha => by
          rw [h1_mem, if_neg (uops_slot_ne_outside acc.length (by omega) ha)]
          exact hinv.outM a ha }
    by_cases hln0 : ln = 0
    · rw [hln0] at hcp h1_s10 ⊢
      simp only [copyBiasedRev, Option.some.injEq] at hcp; subst hcp
      have h1_pc : h1.pc = PVSg 30 := by
        simp only [h1, Result.toState_pc, b_lz_cp.res, E.eval, BinOp.eval, CmpOp.eval]
        have hz : h.getReg .x26 + 0xffffffffffffffff#64 = 0#64 := h1_s10
        simp only [hz]; decide
      exact ⟨h1, Steps.of_eq st1 (by dsimp only [b_lz_cp.res]) (by dsimp only [b_lz_cp.res]), h1_pc, h1_inv⟩
    · have hnz : (BitVec.ofNat 64 ln != 0#64) = true :=
        bv_ofNat_bne_zero hln0 (by unfold SG_N_UOPS at hle; omega)
      have h1_pc : h1.pc = PVSg 21 := by
        simp only [h1, Result.toState_pc, b_lz_cp.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [show h.getReg .x26 + 0xffffffffffffffff#64 = BitVec.ofNat 64 ln from h1_s10, hnz]
        decide
      obtain ⟨h2, st2, h2_pc, h2_inv⟩ :=
        ih dist (by omega) hdist (by simp; omega) (by simp; omega) hcp h1_inv h1_pc h1_t0 h1_s10 (show h1.getReg .x25 = op from hop)
      exact ⟨h2, Steps.of_eq (st1.trans st2) (by dsimp only [b_lz_cp.res]; omega) (by dsimp only [b_lz_cp.res]; omega),
        h2_pc, h2_inv⟩

/-! ### 5. Main `boot_loop` (`PVSg 4 .. PVSg 64` → `PVSg 96`) -/

private theorem boot_slot_valid (idx : Nat) (hi : idx < SG_N_UOPS) :
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx)) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 1#64) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 2#64) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 3#64) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 4#64) 4 = true ∧
    (VM_UOPS + BitVec.ofNat 64 (8 * idx)).toNat % 8 = 0 := by
  unfold SG_N_UOPS at hi
  have h1 : (VM_UOPS + BitVec.ofNat 64 (8 * idx)).toNat = 0xe00000 + 8 * idx := by
    simp only [VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, by omega⟩
  · simp only [accessValid, rangeValid, MEMORY_BYTES, h1, Bool.and_eq_true, decide_eq_true_eq]; omega
  · have h2 : (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 1#64).toNat = 0xe00000 + 8 * idx + 1 := by
      simp only [BitVec.toNat_add, h1, BitVec.toNat_ofNat]; omega
    simp only [accessValid, rangeValid, MEMORY_BYTES, h2, Bool.and_eq_true, decide_eq_true_eq]; omega
  · have h2 : (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 2#64).toNat = 0xe00000 + 8 * idx + 2 := by
      simp only [BitVec.toNat_add, h1, BitVec.toNat_ofNat]; omega
    simp only [accessValid, rangeValid, MEMORY_BYTES, h2, Bool.and_eq_true, decide_eq_true_eq]; omega
  · have h2 : (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 3#64).toNat = 0xe00000 + 8 * idx + 3 := by
      simp only [BitVec.toNat_add, h1, BitVec.toNat_ofNat]; omega
    simp only [accessValid, rangeValid, MEMORY_BYTES, h2, Bool.and_eq_true, decide_eq_true_eq]; omega
  · have h2 : (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 4#64).toNat = 0xe00000 + 8 * idx + 4 := by
      simp only [BitVec.toNat_add, h1, BitVec.toNat_ofNat]; omega
    simp only [accessValid, rangeValid, MEMORY_BYTES, h2, Bool.and_eq_true, decide_eq_true_eq]; omega

private theorem copyBiasedRev_length (bias : Word) :
    ∀ n d l l', copyBiasedRev bias n d l = some l' → l'.length = l.length + n := by
  intro n; induction n with
  | zero => intro d l l' h; simp [copyBiasedRev] at h; subst h; simp
  | succ n ih =>
    intro d l l' h; unfold copyBiasedRev at h
    cases hg : l[d - 1]? with
    | none => rw [hg] at h; cases h
    | some w => rw [hg] at h; simp only [Bind.bind, Option.bind_some] at h; have := ih d ((w + bias) :: l) l' h; simp at this; omega

/-- LZ match branch (`PVSg 13 .. PVSg 30` → `PVSg 4`). -/
private theorem step_boot_match {h0 h7 : MachineState} {acc acc' : List Word} {st1 st2 st3 : BitSt}
    {rem lenMinusOne d0 : Nat} {opB flB : Byte}
    (hsum : acc.length + (rem + 1) = SG_N_UOPS)
    (hml : readBits (opB.toNat &&& 3) st1 = some (lenMinusOne, st2))
    (hd0 : readBits (flB.toNat &&& 15) st2 = some (d0, st3))
    (hbad : ¬(lenMinusOne + 1 = 0 ∨ lenMinusOne + 1 > rem + 1 ∨ d0 + 1 > acc.length))
    (hcp : copyBiasedRev (copyBias (BitVec.ofNat 64 opB.toNat)) (lenMinusOne + 1) (d0 + 1) acc = some acc')
    (h7_inv : BootInv h7 h0 acc st1) (h7_s8 : h7.getReg .x24 = BitVec.ofNat 64 flB.toNat)
    (h7_s9 : h7.getReg .x25 = BitVec.ofNat 64 opB.toNat) (h7_pc : h7.pc = PVSg 13) :
    ∃ h14 k, k ≤ 9 * (lenMinusOne + 1) + 380 ∧ Steps hybridSignImage h7 k k h14 ∧
      h14.pc = PVSg 4 ∧ BootInv h14 h0 acc' st3 ∧ acc'.length = acc.length + (lenMinusOne + 1) := by
  let ln := lenMinusOne + 1
  have hacc_lt : acc.length < SG_N_UOPS := by omega
  have st_m1 := vmSgBlk b_bm_mlen (by decide) h7 h7_pc trivial
  set h8 := b_bm_mlen.res.toState h7
  have hlw_lt : (opB.toNat &&& 3) < 2 ^ 2 :=
    Nat.and_lt_two_pow _ (by decide)
  have h8_a0 : h8.getReg .x10 = BitVec.ofNat 64 (opB.toNat &&& 3) := by
    change (h7.getReg .x25 &&& 3#64) = _
    rw [h7_s9]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by have := opB.isLt; omega : opB.toNat < 2 ^ 64),
        show (3 : Nat) % 2 ^ 64 = 3 from rfl, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨h9, kml, hkml, st_m2, h9_pc, h9_len, h9_len_lt, h9_bs, h9_boot, h9_mem⟩ :=
    step_read_bits (hblob := h7_inv.blob.of_mem_eq (h' := h8) (fun _ => rfl))
      { posLe := h7_inv.bs.posLe, bsEq := h7_inv.bs.bsEq, bufLt := h7_inv.bs.bufLt,
        nbLe := h7_inv.bs.nbLe, s2 := h7_inv.bs.s2, s3 := h7_inv.bs.s3, s4 := h7_inv.bs.s4 }
      (by omega) (retpc := PVSg 15) hml rfl h8_a0 rfl (by decide)
  have st_d1 := vmSgBlk b_bm_dist (by decide) h9 h9_pc trivial
  set h10 := b_bm_dist.res.toState h9
  have h10_bs : BitStAt h10 st2 :=
    { posLe := h9_bs.posLe, bsEq := h9_bs.bsEq, bufLt := h9_bs.bufLt, nbLe := h9_bs.nbLe,
      s2 := h9_bs.s2, s3 := h9_bs.s3, s4 := h9_bs.s4 }
  have hw_lt : (flB.toNat &&& 15) < 2 ^ 4 :=
    Nat.and_lt_two_pow _ (by decide)
  have h10_a0 : h10.getReg .x10 = BitVec.ofNat 64 (flB.toNat &&& 15) := by
    change (h9.getReg .x24 &&& 15#64) = _
    rw [h9_boot.2.2.2.2.2.2.1, show h8.getReg .x24 = h7.getReg .x24 from rfl, h7_s8]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by have := flB.isLt; omega : flB.toNat < 2 ^ 64),
        show (15 : Nat) % 2 ^ 64 = 15 from rfl, Nat.mod_eq_of_lt (by omega)]
  have h10_s10 : h10.getReg .x26 = BitVec.ofNat 64 ln := by
    change h9.getReg .x10 + 1#64 = _
    rw [h9_len]
    apply BitVec.eq_of_toNat_eq
    simp only [ln, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  obtain ⟨h11, kd0, hkd0, st_d2, h11_pc, h11_d0, hd0_lt, h11_bs, h11_boot, h11_mem⟩ :=
    step_read_bits (hblob := h7_inv.blob.of_mem_eq (h' := h10) h9_mem) h10_bs (by omega)
      (retpc := PVSg 18) hd0 rfl h10_a0 rfl (by decide)
  have st_ptr := vmSgBlk b_bm_ptr (by decide) h11 h11_pc trivial
  set h12 := b_bm_ptr.res.toState h11
  have h12_t0 : h12.getReg .x5 = VM_UOPS + BitVec.ofNat 64 (8 * (acc.length - (d0 + 1))) := by
    change h11.getReg .x8 - ((h11.getReg .x10 + 1#64) <<< ((3#64 : Word).toNat % 64)) = _
    rw [h11_boot.1, show h10.getReg .x8 = h9.getReg .x8 from rfl, h9_boot.1, show h8.getReg .x8 = h7.getReg .x8 from rfl, h7_inv.s0, h11_d0]
    have hsh : ((3#64 : Word).toNat % 64) = 3 := by decide
    rw [hsh]; apply BitVec.eq_of_toNat_eq
    simp only [VM_UOPS, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, SG_N_UOPS] at hbad hacc_lt hd0_lt ⊢
    omega
  have h12_s10 : h12.getReg .x26 = BitVec.ofNat 64 ln :=
    (h11_boot.2.2.2.2.2.2.2.2).trans h10_s10
  have h12_mem : ∀ a, h12.getMem a = h7.getMem a := fun a => (h11_mem a).trans (h9_mem a)
  have h12_inv : BootInv h12 h0 acc st3 :=
    { lenLe := h7_inv.lenLe,
      s0 := h11_boot.1.trans (h9_boot.1.trans h7_inv.s0),
      s1 := h11_boot.2.1.trans (h9_boot.2.1.trans h7_inv.s1),
      s5 := h11_boot.2.2.2.1.trans (h9_boot.2.2.2.1.trans h7_inv.s5),
      bs := { posLe := h11_bs.posLe, bsEq := h11_bs.bsEq, bufLt := h11_bs.bufLt, nbLe := h11_bs.nbLe,
              s2 := h11_bs.s2, s3 := h11_bs.s3, s4 := h11_bs.s4 },
      blob := h7_inv.blob.of_mem_eq h12_mem,
      uops := fun i hi => (h12_mem _).trans (h7_inv.uops i hi),
      outM := fun a ha => (h12_mem a).trans (h7_inv.outM a ha) }
  obtain ⟨h13, st_cp, h13_pc, h13_inv⟩ :=
    step_lz_cp (BitVec.ofNat 64 opB.toNat) ln (d0 + 1) (by omega) (by omega) (by omega)
      (by omega) hcp h12_inv rfl h12_t0 h12_s10
      ((h11_boot.2.2.2.2.2.2.2.1).trans ((h9_boot.2.2.2.2.2.2.2.1).trans h7_s9))
  have st_j := vmSgBlk b_bm_j (by decide) h13 h13_pc trivial
  set h14 := b_bm_j.res.toState h13
  exact ⟨h14, 2 + kml + 3 + kd0 + 3 + 9 * ln + 1, by dsimp [ln]; omega,
    Steps.of_eq ((((((st_m1.trans st_m2).trans st_d1).trans st_d2).trans st_ptr).trans st_cp).trans st_j)
      (by dsimp only [b_bm_mlen.res, b_bm_dist.res, b_bm_ptr.res, b_bm_j.res])
      (by dsimp only [b_bm_mlen.res, b_bm_dist.res, b_bm_ptr.res, b_bm_j.res]),
    rfl,
    { lenLe := h13_inv.lenLe, s0 := h13_inv.s0, s1 := h13_inv.s1,
      s5 := h13_inv.s5,
      bs := { posLe := h13_inv.bs.posLe, bsEq := h13_inv.bs.bsEq, bufLt := h13_inv.bs.bufLt,
              nbLe := h13_inv.bs.nbLe, s2 := h13_inv.bs.s2, s3 := h13_inv.bs.s3, s4 := h13_inv.bs.s4 },
      blob := h13_inv.blob.of_mem_eq (h' := h14) (fun _ => rfl),
      uops := h13_inv.uops, outM := h13_inv.outM },
    copyBiasedRev_length _ ln (d0 + 1) acc acc' hcp⟩

/-- Immediate post-fixup (`PVSg 56 .. PVSg 56` → `PVSg 62`). -/
private def literalScaleShift (flags : Word) : Nat :=
  let part := (flags >>> 4) &&& 6#64
  (part ||| ((part &&& 4#64) <<< 1)).toNat % 64

private theorem literalScaleShift_eq (fl : Byte) (exclusive : fl.toNat &&& 96 ≠ 96) :
    literalScaleShift (BitVec.ofNat 64 fl.toNat) =
      if fl.toNat &&& 32 ≠ 0 then 2 else if fl.toNat &&& 64 ≠ 0 then 12 else 0 := by
  have all : ∀ i : Fin 256, i.val &&& 96 ≠ 96 →
      literalScaleShift (BitVec.ofNat 64 i.val) =
        if i.val &&& 32 ≠ 0 then 2 else if i.val &&& 64 ≠ 0 then 12 else 0 := by
    decide +kernel
  exact all ⟨fl.toNat, fl.isLt⟩ exclusive

private theorem step_boot_imm_fix {hfx : MachineState} {flB : Byte} {imm0 : Word} {idx : Nat} {st5 : BitSt}
    (hfx_pc : hfx.pc = PVSg 56) (hfx_a0 : hfx.getReg .x10 = imm0)
    (hfx_s8 : hfx.getReg .x24 = BitVec.ofNat 64 flB.toNat)
    (hfx_s0 : hfx.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * idx))
    (hfx_s1 : hfx.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * SG_N_UOPS))
    (hfx_s5 : hfx.getReg .x2 = BitVec.ofNat 64 VM_SG_DATA_BASE)
    (exclusive : flB.toNat &&& 96 ≠ 96) (hfx_bs : BitStAt hfx st5) :
    let imm : Word :=
      if (flB.toNat &&& 32) ≠ 0 then imm0 <<< 2
      else if (flB.toNat &&& 64) ≠ 0 then imm0 <<< 12
      else imm0
    ∃ h80 k80, k80 ≤ 7 ∧ Steps hybridSignImage hfx k80 k80 h80 ∧
      h80.pc = PVSg 62 ∧ h80.getReg .x10 = imm ∧
      h80.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * idx) ∧
      h80.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * SG_N_UOPS) ∧
      h80.getReg .x2 = BitVec.ofNat 64 VM_SG_DATA_BASE ∧
      BitStAt h80 st5 ∧ (∀ a, h80.getMem a = hfx.getMem a) := by
  intro imm
  have run := vmSgBlk b_lit_scale (by decide) hfx hfx_pc trivial
  refine ⟨b_lit_scale.res.toState hfx, 6, by decide, run, rfl, ?_,
    hfx_s0, hfx_s1, hfx_s5,
    { posLe := hfx_bs.posLe, bsEq := hfx_bs.bsEq, bufLt := hfx_bs.bufLt, nbLe := hfx_bs.nbLe,
      s2 := hfx_bs.s2, s3 := hfx_bs.s3, s4 := hfx_bs.s4 }, fun _ => rfl⟩
  change hfx.getReg .x10 <<< literalScaleShift (hfx.getReg .x24) = imm
  rw [hfx_s8, literalScaleShift_eq flB exclusive, hfx_a0]
  by_cases branch : flB.toNat &&& 32 ≠ 0
  · simp [imm, branch]
  · by_cases upper : flB.toNat &&& 64 ≠ 0 <;> simp [imm, branch, upper]

private theorem huffSymbol_mem (symbols counts : List Byte) :
    ∀ (code first idx : Nat) (st st' : BitSt) (symbol : Nat),
      huffDecAux false symbols counts code first idx st = some (symbol, st') →
      ∃ b ∈ symbols, b.toNat = symbol := by
  induction counts with
  | nil => intro code first idx st st' symbol h; simp [huffDecAux] at h
  | cons count rest ih =>
    intro code first idx st st' symbol h
    unfold huffDecAux at h
    cases read : readBit st with
    | none => simp [read] at h
    | some result =>
      rcases result with ⟨bit, next⟩
      simp only [read, Bind.bind, Option.bind_some] at h
      split at h
      · cases hb : symbols[idx + (code * 2 + bit - first)]? with
        | none => simp [hb] at h
        | some b =>
          simp only [hb, Bind.bind, Option.bind_some, Bool.false_eq_true, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq] at h
          exact ⟨b, List.mem_of_getElem? hb, h.1⟩
      · exact ih _ _ _ _ _ _ h

private theorem immSymbol_lt {st st' : BitSt} {symbol : Nat}
    (h : huffDec vmSgTImm st = some (symbol, st')) : symbol < 149 := by
  have bounds : (vmSgTImm.drop MAX_HLEN).all (fun b => decide (b.toNat < 149)) = true := by
    decide +kernel
  obtain ⟨b, hb, eq⟩ := huffSymbol_mem _ _ 0 0 0 st st' symbol h
  rw [← eq]
  exact of_decide_eq_true (List.all_eq_true.mp bounds b hb)

private theorem immediate_symbol (it : Nat) (hit : it < 149) :
    let value : Word := signedHuffSymbol it
    let raw := 128 ≤ it ∧ it ≤ 148
    CmpOp.eval .ge value 0#64 = decide (¬ raw) ∧
    (raw → value + 128#64 = BitVec.ofNat 64 (it - 128)) ∧
    (raw → (-BitVec.ofNat 64 (it - 128)).toNat % 64 = (64 - (it - 128)) % 64) := by
  have allSymbols : ∀ i : Fin 149,
      let n := i.val
      let value : Word := signedHuffSymbol n
      let raw := 128 ≤ n ∧ n ≤ 148
      CmpOp.eval .ge value 0#64 = decide (¬ raw) ∧
      (raw → value + 128#64 = BitVec.ofNat 64 (n - 128)) ∧
      (raw → (-BitVec.ofNat 64 (n - 128)).toNat % 64 = (64 - (n - 128)) % 64) := by
    decide +kernel
  exact allSymbols ⟨it, hit⟩

/-- Immediate decode (`PVSg 48 .. PVSg 56` → `PVSg 62`) when `flags &&& 16 ≠ 0`. -/
private theorem step_boot_imm {hl6 : MachineState} {flB : Byte} {idx : Nat} {st4 st5 : BitSt} {imm0 : Word}
    (hl6_pc : hl6.pc = PVSg 48)
    (hl6_s8 : hl6.getReg .x24 = BitVec.ofNat 64 flB.toNat)
    (hl6_s0 : hl6.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * idx))
    (hl6_s1 : hl6.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * SG_N_UOPS))
    (hl6_s5 : hl6.getReg .x2 = BitVec.ofNat 64 VM_SG_DATA_BASE)
    (exclusive : flB.toNat &&& 96 ≠ 96) (hl6_bs : BitStAt hl6 st4) (hl6_blob : BlobAt hl6)
    (himm_call : vmImmediate vmSgTImm st4 = some (imm0, st5)) :
    let imm : Word :=
      if (flB.toNat &&& 32) ≠ 0 then imm0 <<< 2
      else if (flB.toNat &&& 64) ≠ 0 then imm0 <<< 12
      else imm0
    ∃ hl7 k4, k4 ≤ 500 ∧ Steps hybridSignImage hl6 k4 k4 hl7 ∧
      hl7.pc = PVSg 62 ∧ hl7.getReg .x10 = imm ∧
      hl7.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * idx) ∧
      hl7.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * SG_N_UOPS) ∧
      hl7.getReg .x2 = BitVec.ofNat 64 VM_SG_DATA_BASE ∧
      BitStAt hl7 st5 ∧ (∀ a, hl7.getMem a = hl6.getMem a) := by
  intro imm
  unfold vmImmediate at himm_call
  cases hit : huffDec vmSgTImm st4 with
  | none => rw [hit] at himm_call; cases himm_call
  | some pit =>
    rcases pit with ⟨it, st4a⟩
    rw [hit] at himm_call
    simp only [Bind.bind, Option.bind_some] at himm_call
    have st_ic := vmSgBlk b_lit_imm_call (by decide) hl6 hl6_pc trivial
    set hic := b_lit_imm_call.res.toState hl6
    have hic_a0 : hic.getReg .x10 = BitVec.ofNat 64 (VM_SG_DATA_BASE + SG_OFF_T_IMM) := by
      change hl6.getReg .x2 + BitVec.ofNat 64 SG_OFF_T_IMM = _; rw [hl6_s5]; decide
    obtain ⟨hir, kir, hkir, st_ir, hir_pc, hir_it, hit_lt, hir_bs, hir_boot, hir_mem⟩ :=
      step_huff_dec_mode false SG_OFF_T_IMM (SG_OFF_TAG_INFO - SG_OFF_T_IMM) (by rw [vmSgData_len]; decide) (by decide) (by decide)
        (hl6_blob.of_mem_eq (h' := hic) (fun _ => rfl))
        { posLe := hl6_bs.posLe, bsEq := hl6_bs.bsEq, bufLt := hl6_bs.bufLt,
          nbLe := hl6_bs.nbLe, s2 := hl6_bs.s2, s3 := hl6_bs.s3, s4 := hl6_bs.s4 }
        (retpc := PVSg 50) hit rfl hic_a0 rfl (by decide)
    let value : Word := signedHuffSymbol it
    have hsym := immediate_symbol it (immSymbol_lt hit)
    have hir_value : hir.getReg .x10 = value := hir_it
    have st_icmp := vmSgBlk b_lit_imm_cmp (by decide) hir hir_pc trivial
    set hcmp := b_lit_imm_cmp.res.toState hir
    have hbranch : CmpOp.eval .ge (hir.getReg .x10) 0#64 =
        decide (¬ (128 ≤ it ∧ it ≤ 148)) := by
      rw [hir_value]
      exact hsym.1
    have hreach_imm0 : ∃ hfx kfx, kfx ≤ 270 ∧ Steps hybridSignImage hcmp kfx kfx hfx ∧
        hfx.pc = PVSg 56 ∧ hfx.getReg .x10 = imm0 ∧
        hfx.getReg .x24 = BitVec.ofNat 64 flB.toNat ∧
        hfx.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * idx) ∧
        hfx.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * SG_N_UOPS) ∧
        hfx.getReg .x2 = BitVec.ofNat 64 VM_SG_DATA_BASE ∧
        BitStAt hfx st5 ∧ (∀ a, hfx.getMem a = hl6.getMem a) := by
      by_cases hraw : 128 ≤ it ∧ it ≤ 148
      · simp only [if_pos hraw] at himm_call
        cases hrb : readBits (it - 128) st4a with
        | none => rw [hrb] at himm_call; cases himm_call
        | some prb =>
          rcases prb with ⟨raw, st5'⟩
          rw [hrb] at himm_call
          simp only [Bind.bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at himm_call
          obtain ⟨rfl, rfl⟩ := himm_call
          have hwidth : 0 < it - 128 := by
            by_contra hn
            have hz : it - 128 = 0 := by omega
            simp [hz, readBits] at hrb
          have hcmp_pc : hcmp.pc = PVSg 51 := by
            simp only [hcmp, Result.toState_pc, b_lit_imm_cmp.res, E.eval, hbranch,
              hraw, not_true_eq_false, decide_false, ↓reduceIte]
            decide
          have st_rb1 := vmSgBlk b_lit_imm_rb (by decide) hcmp hcmp_pc trivial
          set hrb1 := b_lit_imm_rb.res.toState hcmp
          have hrb1_a0 : hrb1.getReg .x10 = BitVec.ofNat 64 (it - 128) := by
            change hir.getReg .x10 + 128#64 = _
            rw [hir_value]
            exact hsym.2.1 hraw
          have hrb1_shift : hrb1.getReg .x16 = -BitVec.ofNat 64 (it - 128) := by
            change 0#64 - (hir.getReg .x10 + 128#64) = _
            rw [hir_value, hsym.2.1 hraw]
            rfl
          obtain ⟨hrb2, krb, hkrb, st_rb2, hrb2_pc, hrb2_raw, _, hrb2_bs, hrb2_boot, hrb2_mem⟩ :=
            step_read_bits (retpc := PVSg 54) (hblob := hl6_blob.of_mem_eq (h' := hrb1) hir_mem)
              { posLe := hir_bs.posLe, bsEq := hir_bs.bsEq, bufLt := hir_bs.bufLt,
                nbLe := hir_bs.nbLe, s2 := hir_bs.s2, s3 := hir_bs.s3, s4 := hir_bs.s4 }
              (by omega) hrb rfl hrb1_a0 rfl (by decide)
          have st_sx := vmSgBlk b_lit_imm_sext (by decide) hrb2 hrb2_pc trivial
          set hsx := b_lit_imm_sext.res.toState hrb2
          have hsx_a0 : hsx.getReg .x10 = sextNat raw (it - 128) := by
            change BitVec.sshiftRight (hrb2.getReg .x10 <<< ((hrb2.getReg .x16).toNat % 64))
                ((hrb2.getReg .x16).toNat % 64) = _
            have hshift := hrb2_boot.2.2.1.trans hrb1_shift
            rw [hrb2_raw, hshift, hsym.2.2 hraw, Nat.mod_eq_of_lt (by omega)]
            rfl
          exact ⟨hsx, 3 + krb + 2, by omega,
            Steps.of_eq ((st_rb1.trans st_rb2).trans st_sx)
              (by dsimp only [b_lit_imm_rb.res, b_lit_imm_sext.res])
              (by dsimp only [b_lit_imm_rb.res, b_lit_imm_sext.res]),
            rfl, hsx_a0,
            hrb2_boot.2.2.2.2.2.2.1.trans (hir_boot.2.2.2.2.2.2.1.trans hl6_s8),
            hrb2_boot.1.trans (hir_boot.1.trans hl6_s0),
            hrb2_boot.2.1.trans (hir_boot.2.1.trans hl6_s1),
            hrb2_boot.2.2.2.1.trans (hir_boot.2.2.2.1.trans hl6_s5),
            { posLe := hrb2_bs.posLe, bsEq := hrb2_bs.bsEq, bufLt := hrb2_bs.bufLt, nbLe := hrb2_bs.nbLe,
              s2 := hrb2_bs.s2, s3 := hrb2_bs.s3, s4 := hrb2_bs.s4 },
            fun a => (hrb2_mem a).trans (hir_mem a)⟩
      · simp only [if_neg hraw, Option.some.injEq, Prod.mk.injEq] at himm_call
        obtain ⟨rfl, rfl⟩ := himm_call
        have hcmp_pc : hcmp.pc = PVSg 56 := by
          simp only [hcmp, Result.toState_pc, b_lit_imm_cmp.res, E.eval, hbranch,
            hraw, not_false_eq_true, decide_true, ↓reduceIte]
          decide
        exact ⟨hcmp, 0, by decide, Steps.refl _, hcmp_pc, hir_value,
          hir_boot.2.2.2.2.2.2.1.trans hl6_s8,
          hir_boot.1.trans hl6_s0, hir_boot.2.1.trans hl6_s1,
          hir_boot.2.2.2.1.trans hl6_s5,
          { posLe := hir_bs.posLe, bsEq := hir_bs.bsEq, bufLt := hir_bs.bufLt, nbLe := hir_bs.nbLe,
            s2 := hir_bs.s2, s3 := hir_bs.s3, s4 := hir_bs.s4 }, hir_mem⟩
    obtain ⟨hfx, kfx, hkfx, st_fx, hfx_pc, hfx_a6, hfx_s8, hfx_s0, hfx_s1,
            hfx_s5, hfx_bs, hfx_mem⟩ := hreach_imm0
    obtain ⟨h80, k80, hk80, st_80, h80_pc, h80_a6, h80_s0, h80_s1,
            h80_s5, h80_bs, h80_mem⟩ :=
      step_boot_imm_fix hfx_pc hfx_a6 hfx_s8 hfx_s0 hfx_s1 hfx_s5 exclusive hfx_bs
    exact ⟨h80, 2 + kir + 1 + kfx + k80, by omega,
      Steps.of_eq ((((st_ic.trans st_ir).trans st_icmp).trans st_fx).trans st_80)
        (by dsimp only [b_lit_imm_call.res, b_lit_imm_cmp.res])
        (by dsimp only [b_lit_imm_call.res, b_lit_imm_cmp.res]),
      h80_pc, h80_a6, h80_s0, h80_s1, h80_s5, h80_bs,
      fun a => (h80_mem a).trans (hfx_mem a)⟩

private def BitsBelow (word : Word) (bound : Nat) : Prop :=
  ∀ i, bound ≤ i → word.getLsbD i = false

private theorem opcodeBitsBelow (op : Byte) : BitsBelow (BitVec.ofNat 64 op.toNat) 8 := by
  intro i hi
  rw [BitVec.getLsbD_ofNat]
  have h := op.isLt
  have hb : op.toNat < 2 ^ i := lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hi)
  simp [Nat.testBit_lt_two_pow hb]

private theorem replaceByteBitsBelow (w : Word) (pos : Nat) (b : Byte)
    (low : BitsBelow w (pos * 8)) : BitsBelow (replaceByte w pos b) ((pos + 1) * 8) := by
  intro i hi
  have hb : b.getLsbD (i - pos * 8) = false := BitVec.getLsbD_of_ge _ _ (by omega)
  simp [replaceByte, low i (by omega), hb]

private theorem replaceByteZeroOfBitsBelow (w : Word) (pos : Nat)
    (low : BitsBelow w (pos * 8)) : replaceByte w pos 0#8 = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : pos * 8 ≤ i
  · simp [replaceByte, low i h]
  · simp [replaceByte, hi, show i < pos * 8 by omega]

private theorem replaceWord32ZeroOfBitsBelow (w : Word) (low : BitsBelow w 32) :
    replaceWord32 w 1 0#32 = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : 32 ≤ i
  · simp [replaceWord32, low i h]
  · have hsmall : i < 32 := by omega
    have maskOn : ∀ i < 32, Nat.testBit 4294967295 i = true := by decide +kernel
    have maskBit : (4294967295#64 : Word)[i] = true := by
      change (4294967295#64 : Word).getLsbD i = true
      rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]
      exact maskOn i hsmall
    simp [replaceWord32, hi, maskBit]

private theorem BitStAt.of_kept {s t : MachineState} {st : BitSt} (bs : BitStAt s st)
    (s2 : t.getReg .x18 = s.getReg .x18) (s3 : t.getReg .x19 = s.getReg .x19)
    (s4 : t.getReg .x20 = s.getReg .x20) : BitStAt t st :=
  { bs with s2 := s2.trans bs.s2, s3 := fun hn => s3.trans (bs.s3 hn), s4 := s4.trans bs.s4 }

private theorem step_boot_lit_tail {h0 h7 hl5 : MachineState} {acc : List Word} {st1 st4 st5 : BitSt}
    {opB flB : Byte} {rd8 rs1_8 rs2_8 : Nat} {imm0 : Word}
    (hacc_lt : acc.length < SG_N_UOPS) (h7_inv : BootInv h7 h0 acc st1)
    (hl5_pc : hl5.pc = PVSg 46) (hl5_boot : BootRegsPreserved h7 hl5)
    (hl5_bs : BitStAt hl5 st4)
    (h7_s8 : h7.getReg .x24 = BitVec.ofNat 64 flB.toNat)
    (hfl_clean : (flB.toNat &&& 16) = 0 → (flB.toNat &&& 32) = 0 ∧ (flB.toNat &&& 64) = 0)
    (exclusive : flB.toNat &&& 96 ≠ 96)
    (hrd_lt : rd8 < 256) (hrs1_lt : rs1_8 < 256) (hrs2_lt : rs2_8 < 256)
    (hl5_mem : ∀ a, hl5.getMem a =
      if a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then
        replaceByte
          (replaceByte
            (replaceByte (BitVec.ofNat 64 opB.toNat) 1 ((BitVec.ofNat 64 rd8).truncate 8))
            2 ((BitVec.ofNat 64 rs1_8).truncate 8))
          3 ((BitVec.ofNat 64 rs2_8).truncate 8)
      else h7.getMem a)
    (himm_call : (if (flB.toNat &&& 16) ≠ 0 then vmImmediate vmSgTImm st4 else some (0#64, st4)) =
      some (imm0, st5)) :
    let imm : Word :=
      if (flB.toNat &&& 32) ≠ 0 then imm0 <<< 2
      else if (flB.toNat &&& 64) ≠ 0 then imm0 <<< 12
      else imm0
    let uop := packUop opB.toNat rd8 rs1_8 rs2_8 imm
    ∃ hl8 k, k ≤ 506 ∧ Steps hybridSignImage hl5 k k hl8 ∧
      hl8.pc = PVSg 4 ∧ BootInv hl8 h0 (uop :: acc) st5 := by
  intro imm uop
  have hslot := boot_slot_valid acc.length hacc_lt
  have hl5_s0 := hl5_boot.1.trans h7_inv.s0
  have hl5_s1 := hl5_boot.2.1.trans h7_inv.s1
  have hl5_s5 := hl5_boot.2.2.2.1.trans h7_inv.s5
  have hl5_s8 := hl5_boot.2.2.2.2.2.2.1.trans h7_s8
  have st_limma := vmSgBlk b_lit_imm_a (by decide) hl5 hl5_pc trivial
  set hl6 := b_lit_imm_a.res.toState hl5
  let slot := VM_UOPS + BitVec.ofNat 64 (8 * acc.length)
  let row := replaceByte
    (replaceByte
      (replaceByte (BitVec.ofNat 64 opB.toNat) 1 ((BitVec.ofNat 64 rd8).truncate 8))
      2 ((BitVec.ofNat 64 rs1_8).truncate 8))
    3 ((BitVec.ofNat 64 rs2_8).truncate 8)
  have hl6_mem : ∀ a, hl6.getMem a = if a = slot then row else h7.getMem a := hl5_mem
  have hl6_bs : BitStAt hl6 st4 :=
    { posLe := hl5_bs.posLe, bsEq := hl5_bs.bsEq, bufLt := hl5_bs.bufLt, nbLe := hl5_bs.nbLe,
      s2 := hl5_bs.s2, s3 := hl5_bs.s3, s4 := hl5_bs.s4 }
  have hlo : replaceByte 0#64 0 ((BitVec.ofNat 64 opB.toNat).truncate 8) = BitVec.ofNat 64 opB.toNat := by
    have h := opB.isLt
    apply BitVec.eq_of_toNat_eq
    simp [replaceByte, BitVec.toNat_ofNat, BitVec.truncate_eq_setWidth]
  have packed : replaceWord32 row 1 (imm.truncate 32) = uop := by
    unfold row
    rw [← hlo]
    exact replace_bytes_word_eq_packUop 0#64 opB.toNat rd8 rs1_8 rs2_8 opB.isLt hrd_lt hrs1_lt hrs2_lt imm
  have hreach : ∃ hl7 k4, k4 ≤ 501 ∧ Steps hybridSignImage hl6 k4 k4 hl7 ∧
      hl7.pc = PVSg 63 ∧ hl7.getReg .x8 = slot ∧
      hl7.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * SG_N_UOPS) ∧
      hl7.getReg .x2 = BitVec.ofNat 64 VM_SG_DATA_BASE ∧
      BitStAt hl7 st5 ∧ (∀ a, hl7.getMem a = if a = slot then uop else h7.getMem a) := by
    by_cases hf16 : (flB.toNat &&& 16) ≠ 0
    · rw [if_pos hf16] at himm_call
      have hl6_pc : hl6.pc = PVSg 48 := by
        simp only [hl6, Result.toState_pc, b_lit_imm_a.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [hl5_s8, byte_flag_eq0 flB.toNat flB.isLt 16 (by decide), decide_eq_false hf16]
        decide
      have hl6_blob := h7_inv.blob.of_set_uop hacc_lt (fun a hne => by rw [hl6_mem, if_neg hne])
      obtain ⟨hm, km, hkm, step_m, hm_pc, hm_a6, hm_s0, hm_s1,
              hm_s5, hm_bs, hm_mem⟩ :=
        step_boot_imm hl6_pc hl5_s8 hl5_s0 hl5_s1 hl5_s5 exclusive hl6_bs hl6_blob himm_call
      have obligation : b_lit_store.res.obligs hm := by
        simp only [Result.obligs, b_lit_store.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          hm_s0, BitVec.add_zero]
        exact ⟨hslot.2.2.2.2.2, hslot.2.2.2.2.1⟩
      have store := vmSgBlk b_lit_store (by decide) hm hm_pc obligation
      set t := b_lit_store.res.toState hm
      refine ⟨t, km + 1, by omega, step_m.trans store, rfl, hm_s0, hm_s1, hm_s5,
        hm_bs.of_kept rfl rfl rfl, ?_⟩
      intro a
      simp only [t, Result.toState_getMem, b_lit_store.res, memEval, Addr.eval, E.eval,
        BinOp.eval, StoreKind.merge, hm_s0, hm_a6, BitVec.add_zero, hm_mem, hl6_mem]
      by_cases heq : a = slot
      · subst a
        simp only [slot, if_pos rfl]
        exact packed
      · simp only [slot, if_neg heq]
    · rw [if_neg hf16] at himm_call
      obtain ⟨rfl, rfl⟩ := Option.some.inj himm_call
      have hzero : (flB.toNat &&& 16) = 0 := not_ne_iff.mp hf16
      have hl6_pc : hl6.pc = PVSg 63 := by
        simp only [hl6, Result.toState_pc, b_lit_imm_a.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [hl5_s8, byte_flag_eq0 flB.toNat flB.isLt 16 (by decide), decide_eq_true hzero]
        decide
      have hcl := hfl_clean hzero
      have himm_zero : imm = 0#64 := by
        simp only [imm, hcl.1, hcl.2, ne_eq, not_true_eq_false, ↓reduceIte]
      have row_low : BitsBelow row 32 :=
        replaceByteBitsBelow _ 3 _
          (replaceByteBitsBelow _ 2 _ (replaceByteBitsBelow _ 1 _ (opcodeBitsBelow opB)))
      have row_uop : row = uop :=
        (replaceWord32ZeroOfBitsBelow row row_low).symm.trans (by simpa only [himm_zero, show (0#64).truncate 32 = 0#32 from rfl] using packed)
      exact ⟨hl6, 0, by decide, Steps.refl _, hl6_pc, hl5_s0, hl5_s1, hl5_s5,
        hl6_bs, fun a => by rw [hl6_mem, row_uop]⟩
  obtain ⟨hl7, k4, hk4, st_l4, hl7_pc, hl7_s0, hl7_s1,
          hl7_s5, hl7_bs, hl7_mem⟩ := hreach
  have st_end := vmSgBlk b_lit_advance (by decide) hl7 hl7_pc trivial
  set hl8 := b_lit_advance.res.toState hl7
  have hl8_mem : ∀ a, hl8.getMem a = if a = slot then uop else h7.getMem a := hl7_mem
  have hl8_s0 : hl8.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * (uop :: acc).length) := by
    change hl7.getReg .x8 + 8#64 = _
    rw [hl7_s0]; unfold slot; apply BitVec.eq_of_toNat_eq
    simp only [VM_UOPS, List.length_cons, BitVec.toNat_add, BitVec.toNat_ofNat, SG_N_UOPS] at hacc_lt ⊢; omega
  exact ⟨hl8, 2 + k4 + 2, by omega, (st_limma.trans st_l4).trans st_end,
    rfl,
    { lenLe := by simp; omega, s0 := hl8_s0, s1 := hl7_s1, s5 := hl7_s5,
      bs := { posLe := hl7_bs.posLe, bsEq := hl7_bs.bsEq, bufLt := hl7_bs.bufLt, nbLe := hl7_bs.nbLe,
              s2 := hl7_bs.s2, s3 := hl7_bs.s3, s4 := hl7_bs.s4 },
      blob := h7_inv.blob.of_set_uop hacc_lt (fun a hne => by rw [hl8_mem, if_neg hne]),
      uops := fun i hi => by
        rw [hl8_mem]
        simp only [List.length_cons] at hi
        by_cases heq : i = acc.length
        · subst heq; rw [if_pos rfl]; simp [List.reverse_cons]
        · rw [if_neg (uops_slot_ne_earlier acc.length i (by omega) hacc_lt), h7_inv.uops i (by omega)]
          simp [List.reverse_cons, List.getElem_append_left (show i < acc.reverse.length by simp; omega)],
      outM := fun a ha => by
        rw [hl8_mem, if_neg (uops_slot_ne_outside acc.length hacc_lt ha)]
        exact h7_inv.outM a ha }⟩


private def operandRdSelectCode : List (BitVec 32) := [0x001c7293#32, 0x00028663#32]
shrincs_block operandRdSelectRun := symRun {} operandRdSelectCode 0x1080#64 3

private theorem operandRdSelectStep (s : MachineState) (pc : s.pc = 0x1080#64) :
    ∃ t, Steps hybridSignImage s 2 2 t ∧
      t.pc = (if s.getReg .x24 &&& 1#64 = 0#64 then 0x1090#64 else 0x1088#64) ∧
      (∀ r : Reg, r ≠ .x5 → t.getReg r = s.getReg r) ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have code : CodeAt hybridSignImage 0x1080#64 operandRdSelectCode := by
    apply CodeAt.of_take
    all_goals decide +kernel
  refine ⟨operandRdSelectRun.res.toState s, symRun_sound operandRdSelectRun code s pc trivial, ?_, ?_, fun _ => rfl⟩
  · simp only [Result.toState_pc, operandRdSelectRun.res, E.eval, BinOp.eval, CmpOp.eval]
    by_cases h : s.getReg .x24 &&& 1#64 = 0#64 <;> simp [h]
  · intro r hr
    cases r <;> first | exact absurd rfl hr | rfl


private def operandRs1TieSelectCode : List (BitVec 32) := [0x004c7293#32, 0x00029863#32]
shrincs_block operandRs1TieSelectRun := symRun {} operandRs1TieSelectCode 0x1090#64 3

private theorem operandRs1TieSelectStep (s : MachineState) (pc : s.pc = 0x1090#64) :
    ∃ t, Steps hybridSignImage s 2 2 t ∧
      t.pc = (if s.getReg .x24 &&& 4#64 = 0#64 then 0x1098#64 else 0x10a4#64) ∧
      (∀ r : Reg, r ≠ .x5 → t.getReg r = s.getReg r) ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have code : CodeAt hybridSignImage 0x1090#64 operandRs1TieSelectCode := by
    apply CodeAt.of_take
    all_goals decide +kernel
  refine ⟨operandRs1TieSelectRun.res.toState s, symRun_sound operandRs1TieSelectRun code s pc trivial, ?_, ?_, fun _ => rfl⟩
  · simp only [Result.toState_pc, operandRs1TieSelectRun.res, E.eval, BinOp.eval, CmpOp.eval]
    by_cases h : s.getReg .x24 &&& 4#64 = 0#64 <;> simp [h]
  · intro r hr
    cases r <;> first | exact absurd rfl hr | rfl


private def operandRs1SelectCode : List (BitVec 32) := [0x002c7293#32, 0x00028663#32]
shrincs_block operandRs1SelectRun := symRun {} operandRs1SelectCode 0x1098#64 3

private theorem operandRs1SelectStep (s : MachineState) (pc : s.pc = 0x1098#64) :
    ∃ t, Steps hybridSignImage s 2 2 t ∧
      t.pc = (if s.getReg .x24 &&& 2#64 = 0#64 then 0x10a8#64 else 0x10a0#64) ∧
      (∀ r : Reg, r ≠ .x5 → t.getReg r = s.getReg r) ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have code : CodeAt hybridSignImage 0x1098#64 operandRs1SelectCode := by
    apply CodeAt.of_take
    all_goals decide +kernel
  refine ⟨operandRs1SelectRun.res.toState s, symRun_sound operandRs1SelectRun code s pc trivial, ?_, ?_, fun _ => rfl⟩
  · simp only [Result.toState_pc, operandRs1SelectRun.res, E.eval, BinOp.eval, CmpOp.eval]
    by_cases h : s.getReg .x24 &&& 2#64 = 0#64 <;> simp [h]
  · intro r hr
    cases r <;> first | exact absurd rfl hr | rfl


private def operandRs2SelectCode : List (BitVec 32) := [0x008c7293#32, 0x00028663#32]
shrincs_block operandRs2SelectRun := symRun {} operandRs2SelectCode 0x10a8#64 3

private theorem operandRs2SelectStep (s : MachineState) (pc : s.pc = 0x10a8#64) :
    ∃ t, Steps hybridSignImage s 2 2 t ∧
      t.pc = (if s.getReg .x24 &&& 8#64 = 0#64 then 0x10b8#64 else 0x10b0#64) ∧
      (∀ r : Reg, r ≠ .x5 → t.getReg r = s.getReg r) ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have code : CodeAt hybridSignImage 0x10a8#64 operandRs2SelectCode := by
    apply CodeAt.of_take
    all_goals decide +kernel
  refine ⟨operandRs2SelectRun.res.toState s, symRun_sound operandRs2SelectRun code s pc trivial, ?_, ?_, fun _ => rfl⟩
  · simp only [Result.toState_pc, operandRs2SelectRun.res, E.eval, BinOp.eval, CmpOp.eval]
    by_cases h : s.getReg .x24 &&& 8#64 = 0#64 <;> simp [h]
  · intro r hr
    cases r <;> first | exact absurd rfl hr | rfl

private theorem operandStoreAddr (base : Word) (offset : Nat)
    (aligned : base.toNat % 8 = 0) (bound : offset < 8) :
    alignToDword (base + BitVec.ofNat 64 offset) = base ∧
      (base + BitVec.ofNat 64 offset).toNat % 8 = offset := by
  have b := base.isLt
  have hsum : base.toNat + offset < 2 ^ 64 := by omega
  have val : (base + BitVec.ofNat 64 offset).toNat = base.toNat + offset := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2 ^ 64), Nat.mod_eq_of_lt hsum]
  have rem : (base + BitVec.ofNat 64 offset).toNat % 8 = offset := by omega
  exact ⟨BitVec.eq_of_toNat_eq (by rw [alignToDword_toNat, rem, val]; omega), rem⟩

private def operandRdStoreCode : List (BitVec 32) := [0x00a400a3#32]
shrincs_block operandRdStoreRun := symRun {} operandRdStoreCode 0x108c#64 3

private theorem operandRdStoreStep (s : MachineState) (pc : s.pc = 0x108c#64)
    (aligned : (s.getReg .x8).toNat % 8 = 0)
    (valid : accessValid (s.getReg .x8 + 1#64) 1 = true) :
    ∃ t, Steps hybridSignImage s 1 1 t ∧ t.pc = 0x1090#64 ∧
      (∀ r : Reg, t.getReg r = s.getReg r) ∧
      (∀ a, t.getMem a = if a = s.getReg .x8 then
        replaceByte (s.getMem a) 1 ((s.getReg .x10).truncate 8) else s.getMem a) := by
  have code : CodeAt hybridSignImage 0x108c#64 operandRdStoreCode := by
    apply CodeAt.of_take
    all_goals decide +kernel
  obtain ⟨base, i⟩ := operandStoreAddr (s.getReg .x8) 1 aligned (by decide)
  have hvalid : operandRdStoreRun.res.obligs s := by
    simp only [Result.obligs, operandRdStoreRun.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨aligned, valid⟩
  refine ⟨operandRdStoreRun.res.toState s, symRun_sound operandRdStoreRun code s pc hvalid,
    rfl, (fun r => by cases r <;> rfl), ?_⟩
  intro a
  simp only [Result.toState_getMem, operandRdStoreRun.res, memEval, Addr.eval, E.eval, BinOp.eval, StoreKind.merge,
    BitVec.add_zero]
  split <;> simp_all

private def operandRs1StoreCode : List (BitVec 32) := [0x00a40123#32]
shrincs_block operandRs1StoreRun := symRun {} operandRs1StoreCode 0x10a4#64 3

private theorem operandRs1StoreStep (s : MachineState) (pc : s.pc = 0x10a4#64)
    (aligned : (s.getReg .x8).toNat % 8 = 0)
    (valid : accessValid (s.getReg .x8 + 2#64) 1 = true) :
    ∃ t, Steps hybridSignImage s 1 1 t ∧ t.pc = 0x10a8#64 ∧
      (∀ r : Reg, t.getReg r = s.getReg r) ∧
      (∀ a, t.getMem a = if a = s.getReg .x8 then
        replaceByte (s.getMem a) 2 ((s.getReg .x10).truncate 8) else s.getMem a) := by
  have code : CodeAt hybridSignImage 0x10a4#64 operandRs1StoreCode := by
    apply CodeAt.of_take
    all_goals decide +kernel
  obtain ⟨base, i⟩ := operandStoreAddr (s.getReg .x8) 2 aligned (by decide)
  have hvalid : operandRs1StoreRun.res.obligs s := by
    simp only [Result.obligs, operandRs1StoreRun.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨aligned, valid⟩
  refine ⟨operandRs1StoreRun.res.toState s, symRun_sound operandRs1StoreRun code s pc hvalid,
    rfl, (fun r => by cases r <;> rfl), ?_⟩
  intro a
  simp only [Result.toState_getMem, operandRs1StoreRun.res, memEval, Addr.eval, E.eval, BinOp.eval, StoreKind.merge,
    BitVec.add_zero]
  split <;> simp_all

private def operandRs2StoreCode : List (BitVec 32) := [0x00a401a3#32]
shrincs_block operandRs2StoreRun := symRun {} operandRs2StoreCode 0x10b4#64 3

private theorem operandRs2StoreStep (s : MachineState) (pc : s.pc = 0x10b4#64)
    (aligned : (s.getReg .x8).toNat % 8 = 0)
    (valid : accessValid (s.getReg .x8 + 3#64) 1 = true) :
    ∃ t, Steps hybridSignImage s 1 1 t ∧ t.pc = 0x10b8#64 ∧
      (∀ r : Reg, t.getReg r = s.getReg r) ∧
      (∀ a, t.getMem a = if a = s.getReg .x8 then
        replaceByte (s.getMem a) 3 ((s.getReg .x10).truncate 8) else s.getMem a) := by
  have code : CodeAt hybridSignImage 0x10b4#64 operandRs2StoreCode := by
    apply CodeAt.of_take
    all_goals decide +kernel
  obtain ⟨base, i⟩ := operandStoreAddr (s.getReg .x8) 3 aligned (by decide)
  have hvalid : operandRs2StoreRun.res.obligs s := by
    simp only [Result.obligs, operandRs2StoreRun.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨aligned, valid⟩
  refine ⟨operandRs2StoreRun.res.toState s, symRun_sound operandRs2StoreRun code s pc hvalid,
    rfl, (fun r => by cases r <;> rfl), ?_⟩
  intro a
  simp only [Result.toState_getMem, operandRs2StoreRun.res, memEval, Addr.eval, E.eval, BinOp.eval, StoreKind.merge,
    BitVec.add_zero]
  split <;> simp_all

private def OperandSetup (pc ret : Word) : Prop :=
  ∀ s : MachineState, s.pc = pc → s.getReg .x2 = BitVec.ofNat 64 VM_SG_DATA_BASE →
    ∃ t, Steps hybridSignImage s 2 2 t ∧ t.pc = PVSg 82 ∧
      t.getReg .x10 = BitVec.ofNat 64 (VM_SG_DATA_BASE + SG_OFF_T_REG) ∧ t.getReg .x1 = ret ∧
      (∀ r : Reg, r ≠ .x1 → r ≠ .x10 → t.getReg r = s.getReg r) ∧
      (∀ a, t.getMem a = s.getMem a)

private def OperandStore (pc next : Word) (offset : Nat) : Prop :=
  ∀ s : MachineState, s.pc = pc → (s.getReg .x8).toNat % 8 = 0 →
    accessValid (s.getReg .x8 + BitVec.ofNat 64 offset) 1 = true →
    ∃ t, Steps hybridSignImage s 1 1 t ∧ t.pc = next ∧
      (∀ r : Reg, t.getReg r = s.getReg r) ∧
      (∀ a, t.getMem a = if a = s.getReg .x8 then
        replaceByte (s.getMem a) offset ((s.getReg .x10).truncate 8) else s.getMem a)

private theorem readOperandAndStore {pc ret next : Word} {offset value : Nat}
    (setup : OperandSetup pc ret) (store : OperandStore ret next offset) (hret : ret &&& ~~~1#64 = ret)
    {s : MachineState} {st st' : BitSt}
    (hpc : s.pc = pc) (hdata : s.getReg .x2 = BitVec.ofNat 64 VM_SG_DATA_BASE)
    (blob : BlobAt s) (bs : BitStAt s st)
    (aligned : (s.getReg .x8).toNat % 8 = 0)
    (valid : accessValid (s.getReg .x8 + BitVec.ofNat 64 offset) 1 = true)
    (decode : huffDec vmSgTReg st = some (value, st')) :
    ∃ t k, k ≤ 213 ∧ Steps hybridSignImage s k k t ∧ t.pc = next ∧ value < 256 ∧
      t.getReg .x10 = signedHuffSymbol value ∧ BootRegsPreserved s t ∧ BitStAt t st' ∧
      (∀ a, t.getMem a = if a = s.getReg .x8 then
        replaceByte (s.getMem a) offset ((BitVec.ofNat 64 value).truncate 8) else s.getMem a) := by
  obtain ⟨t, st_t, t_pc, a0, ra, t_regs, t_mem⟩ := setup s hpc hdata
  have t_boot : BootRegsPreserved s t := by
    unfold BootRegsPreserved
    repeat' constructor
    all_goals exact t_regs _ (by decide) (by decide)
  obtain ⟨u, n, hn, st_u, u_pc, u_a0, v_bound, u_bs, u_boot, u_mem⟩ :=
    step_huff_dec_mode false SG_OFF_T_REG (SG_OFF_T_IMM - SG_OFF_T_REG) (by rw [vmSgData_len]; decide)
      (by decide) (by decide) (blob.of_mem_eq t_mem)
      (bs.of_kept (t_regs _ (by decide) (by decide)) (t_regs _ (by decide) (by decide))
        (t_regs _ (by decide) (by decide))) decode t_pc a0 ra hret
  change u.getReg .x10 = signedHuffSymbol value at u_a0
  have us0 := u_boot.1.trans t_boot.1
  obtain ⟨v, st_v, v_pc, v_regs, v_mem⟩ := store u u_pc (by rwa [us0]) (by rwa [us0])
  have v_boot : BootRegsPreserved u v := by
    unfold BootRegsPreserved
    repeat' constructor
    all_goals exact v_regs _
  exact ⟨v, 2 + n + 1, by omega, (st_t.trans st_u).trans st_v, v_pc, v_bound, (v_regs _).trans u_a0,
    (t_boot.trans u_boot).trans v_boot, u_bs.of_kept (v_regs _) (v_regs _) (v_regs _),
    fun a => by rw [v_mem, us0, u_a0, signedHuffSymbol_truncate value v_bound, u_mem, t_mem]⟩

private def OperandSelect (pc yes no : Word) (mask : Nat) : Prop :=
  ∀ s : MachineState, s.pc = pc →
    ∃ t, Steps hybridSignImage s 2 2 t ∧
      t.pc = (if s.getReg .x24 &&& BitVec.ofNat 64 mask = 0#64 then no else yes) ∧
      (∀ r : Reg, r ≠ .x5 → t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a)

private theorem readOptionalOperand {pc present ret next : Word} {offset mask value : Nat}
    (select : OperandSelect pc present next mask) (setup : OperandSetup present ret)
    (store : OperandStore ret next offset) (hret : ret &&& ~~~1#64 = ret)
    (mask_ok : mask ∈ [1, 2, 4, 8, 16, 32, 64, 128])
    {s : MachineState} {st st' : BitSt} {flags : Byte}
    (hpc : s.pc = pc) (hdata : s.getReg .x2 = BitVec.ofNat 64 VM_SG_DATA_BASE)
    (hflags : s.getReg .x24 = BitVec.ofNat 64 flags.toNat)
    (blob : BlobAt s) (bs : BitStAt s st)
    (aligned : (s.getReg .x8).toNat % 8 = 0)
    (valid : accessValid (s.getReg .x8 + BitVec.ofNat 64 offset) 1 = true)
    (decode : (if flags.toNat &&& mask ≠ 0 then huffDec vmSgTReg st else some (0, st)) = some (value, st')) :
    ∃ t k, k ≤ 215 ∧ Steps hybridSignImage s k k t ∧ t.pc = next ∧ value < 256 ∧
      (flags.toNat &&& mask ≠ 0 → t.getReg .x10 = signedHuffSymbol value) ∧
      BootRegsPreserved s t ∧ BitStAt t st' ∧
      (∀ a, t.getMem a = if a = s.getReg .x8 ∧ flags.toNat &&& mask ≠ 0 then
        replaceByte (s.getMem a) offset ((BitVec.ofNat 64 value).truncate 8) else s.getMem a) := by
  obtain ⟨t, st_t, t_pc, t_regs, t_mem⟩ := select s hpc
  have t_boot : BootRegsPreserved s t := by
    unfold BootRegsPreserved
    repeat' constructor
    all_goals exact t_regs _ (by decide)
  have t_bs := bs.of_kept (t_regs _ (by decide)) (t_regs _ (by decide)) (t_regs _ (by decide))
  have hm : (s.getReg .x24 &&& BitVec.ofNat 64 mask = 0#64) ↔ flags.toNat &&& mask = 0 := by
    rw [← beq_iff_eq, hflags, byte_flag_eq0 _ flags.isLt _ mask_ok, decide_eq_true_eq]
  by_cases hf : flags.toNat &&& mask ≠ 0
  · rw [if_pos hf] at decode
    rw [if_neg (fun h => hf (hm.mp h))] at t_pc
    obtain ⟨u, k, hk, st_u, u_pc, bound, a0, u_boot, u_bs, u_mem⟩ :=
      readOperandAndStore setup store hret t_pc (t_boot.2.2.2.1.trans hdata) (blob.of_mem_eq t_mem)
        t_bs (by rwa [t_boot.1]) (by rwa [t_boot.1]) decode
    exact ⟨u, 2 + k, by omega, st_t.trans st_u, u_pc, bound, fun _ => a0,
      t_boot.trans u_boot, u_bs, fun a => by simp [u_mem, t_boot.1, t_mem, hf]⟩
  · rw [if_neg hf] at decode
    obtain ⟨rfl, rfl⟩ := Option.some.inj decode
    rw [if_pos (hm.mpr (not_ne_iff.mp hf))] at t_pc
    exact ⟨t, 2, by decide, st_t, t_pc, by decide, fun h => False.elim (hf h),
      t_boot, t_bs, fun a => by simp [t_mem, hf]⟩

private theorem rd_operand_setup : OperandSetup (PVSg 34) (PVSg 35) := by
  intro s hpc hdata
  have st := vmSgBlk b_lit_rd_call (by decide) s hpc trivial
  set called := b_lit_rd_call.res.toState s
  have table := vmSgBlk b_hd_reg_table (by decide) called rfl trivial
  refine ⟨b_hd_reg_table.res.toState called, st.trans table, rfl, ?_, rfl, ?_, fun _ => rfl⟩
  · change s.getReg .x2 + BitVec.ofNat 64 SG_OFF_T_REG = _
    rw [hdata]
    decide
  · intro r hr1 hr10
    cases r <;> first | exact absurd rfl hr1 | exact absurd rfl hr10 | rfl

private theorem rs1_operand_setup : OperandSetup (PVSg 40) (PVSg 41) := by
  intro s hpc hdata
  have st := vmSgBlk b_lit_rs1_call (by decide) s hpc trivial
  set called := b_lit_rs1_call.res.toState s
  have table := vmSgBlk b_hd_reg_table (by decide) called rfl trivial
  refine ⟨b_hd_reg_table.res.toState called, st.trans table, rfl, ?_, rfl, ?_, fun _ => rfl⟩
  · change s.getReg .x2 + BitVec.ofNat 64 SG_OFF_T_REG = _
    rw [hdata]
    decide
  · intro r hr1 hr10
    cases r <;> first | exact absurd rfl hr1 | exact absurd rfl hr10 | rfl

private theorem rs2_operand_setup : OperandSetup (PVSg 44) (PVSg 45) := by
  intro s hpc hdata
  have st := vmSgBlk b_lit_rs2_call (by decide) s hpc trivial
  set called := b_lit_rs2_call.res.toState s
  have table := vmSgBlk b_hd_reg_table (by decide) called rfl trivial
  refine ⟨b_hd_reg_table.res.toState called, st.trans table, rfl, ?_, rfl, ?_, fun _ => rfl⟩
  · change s.getReg .x2 + BitVec.ofNat 64 SG_OFF_T_REG = _
    rw [hdata]
    decide
  · intro r hr1 hr10
    cases r <;> first | exact absurd rfl hr1 | exact absurd rfl hr10 | rfl

private theorem readFirstSource {s : MachineState} {st st' : BitSt} {flags : Byte} {rd value : Nat}
    (hpc : s.pc = PVSg 36) (hdata : s.getReg .x2 = BitVec.ofNat 64 VM_SG_DATA_BASE)
    (hflags : s.getReg .x24 = BitVec.ofNat 64 flags.toNat)
    (blob : BlobAt s) (bs : BitStAt s st)
    (aligned : (s.getReg .x8).toNat % 8 = 0)
    (valid : accessValid (s.getReg .x8 + 2#64) 1 = true)
    (tied_rd : flags.toNat &&& 4 ≠ 0 → s.getReg .x10 = signedHuffSymbol rd)
    (rd_lt : rd < 256)
    (decode : (if flags.toNat &&& 4 ≠ 0 then some (rd, st)
      else if flags.toNat &&& 2 ≠ 0 then huffDec vmSgTReg st else some (0, st)) = some (value, st')) :
    ∃ t k, k ≤ 217 ∧ Steps hybridSignImage s k k t ∧ t.pc = PVSg 42 ∧ value < 256 ∧
      BootRegsPreserved s t ∧ BitStAt t st' ∧
      (∀ a, t.getMem a =
        if a = s.getReg .x8 ∧ (flags.toNat &&& 4 ≠ 0 ∨ flags.toNat &&& 2 ≠ 0) then
          replaceByte (s.getMem a) 2 ((BitVec.ofNat 64 value).truncate 8) else s.getMem a) := by
  obtain ⟨t, st_t, t_pc, t_regs, t_mem⟩ := operandRs1TieSelectStep s hpc
  have t_boot : BootRegsPreserved s t := by
    unfold BootRegsPreserved
    repeat' constructor
    all_goals exact t_regs _ (by decide)
  have t_bs := bs.of_kept (t_regs _ (by decide)) (t_regs _ (by decide)) (t_regs _ (by decide))
  have hm : (s.getReg .x24 &&& 4#64 = 0#64) ↔ flags.toNat &&& 4 = 0 := by
    rw [← beq_iff_eq, hflags, byte_flag_eq0 _ flags.isLt 4 (by decide), decide_eq_true_eq]
  by_cases hf : flags.toNat &&& 4 ≠ 0
  · rw [if_pos hf] at decode
    obtain ⟨rfl, rfl⟩ := Option.some.inj decode
    rw [if_neg (fun h => hf (hm.mp h))] at t_pc
    have t_rd := (t_regs .x10 (by decide)).trans (tied_rd hf)
    obtain ⟨u, st_u, u_pc, u_regs, u_mem⟩ := operandRs1StoreStep t t_pc
      (by rwa [t_boot.1]) (by rwa [t_boot.1])
    have u_boot : BootRegsPreserved t u := by
      unfold BootRegsPreserved
      repeat' constructor
      all_goals exact u_regs _
    exact ⟨u, 3, by decide, st_t.trans st_u, u_pc, rd_lt, t_boot.trans u_boot,
      t_bs.of_kept (u_regs _) (u_regs _) (u_regs _), fun a => by simp [u_mem, t_boot.1, t_mem, hf, t_rd, signedHuffSymbol_truncate rd rd_lt]⟩
  · rw [if_neg hf] at decode
    rw [if_pos (hm.mpr (not_ne_iff.mp hf))] at t_pc
    obtain ⟨u, k, hk, st_u, u_pc, bound, _, u_boot, u_bs, u_mem⟩ :=
      readOptionalOperand (next := PVSg 42) operandRs1SelectStep rs1_operand_setup operandRs1StoreStep
        (by decide) (by decide) t_pc (t_boot.2.2.2.1.trans hdata) (t_boot.2.2.2.2.2.2.1.trans hflags)
        (blob.of_mem_eq t_mem) t_bs (by rwa [t_boot.1]) (by rwa [t_boot.1]) decode
    exact ⟨u, 2 + k, by omega, st_t.trans st_u, u_pc, bound, t_boot.trans u_boot, u_bs,
      fun a => by simp [u_mem, t_boot.1, t_mem, hf]⟩

private theorem updateOperandRow {s t : MachineState} {slot before : Word} {offset value : Nat}
    {outside : Word → Word} {enabled : Prop} [Decidable enabled]
    (start : ∀ a, s.getMem a = if a = slot then before else outside a)
    (store : ∀ a, t.getMem a = if a = slot ∧ enabled then
      replaceByte (s.getMem a) offset ((BitVec.ofNat 64 value).truncate 8) else s.getMem a)
    (absent : ¬enabled → replaceByte before offset ((BitVec.ofNat 64 value).truncate 8) = before) :
    ∀ a, t.getMem a = if a = slot then replaceByte before offset ((BitVec.ofNat 64 value).truncate 8)
      else outside a := by
  intro a
  rw [store, start]
  by_cases h : a = slot
  · by_cases present : enabled
    · simp [h, present]
    · simp only [h, true_and, if_neg present, if_true]
      exact (absent present).symm
  · simp [h]

private theorem rdZeroKeepsRow (op : Byte) :
    replaceByte (BitVec.ofNat 64 op.toNat) 1 0#8 = BitVec.ofNat 64 op.toNat :=
  replaceByteZeroOfBitsBelow _ 1 (opcodeBitsBelow op)

private theorem rs1ZeroKeepsRow (op rd : Byte) :
    replaceByte (replaceByte (BitVec.ofNat 64 op.toNat) 1 rd) 2 0#8 =
      replaceByte (BitVec.ofNat 64 op.toNat) 1 rd :=
  replaceByteZeroOfBitsBelow _ 2 (replaceByteBitsBelow _ 1 rd (opcodeBitsBelow op))

private theorem rs2ZeroKeepsRow (op rd rs1 : Byte) :
    replaceByte (replaceByte (replaceByte (BitVec.ofNat 64 op.toNat) 1 rd) 2 rs1) 3 0#8 =
      replaceByte (replaceByte (BitVec.ofNat 64 op.toNat) 1 rd) 2 rs1 :=
  replaceByteZeroOfBitsBelow _ 3
    (replaceByteBitsBelow _ 2 rs1 (replaceByteBitsBelow _ 1 rd (opcodeBitsBelow op)))

shrincs_block b_lit_seed := symRun {} ((vmSgCode.drop 31).take 1) (PVSg 31) 10
/-- Literal branch (`PVSg 31 .. PVSg 64` → `PVSg 4`). -/
private theorem step_boot_lit {h0 h7 : MachineState} {acc : List Word} {st1 st2 st3 st4 st5 : BitSt}
    {opB flB : Byte} {rd8 rs1_8 rs2_8 : Nat} {imm0 : Word}
    (hacc_lt : acc.length < SG_N_UOPS)
    (h7_inv : BootInv h7 h0 acc st1) (h7_pc : h7.pc = PVSg 31)
    (h7_s8 : h7.getReg .x24 = BitVec.ofNat 64 flB.toNat)
    (h7_s9 : h7.getReg .x25 = BitVec.ofNat 64 opB.toNat)
    (hfl_clean : (flB.toNat &&& 16) = 0 → (flB.toNat &&& 32) = 0 ∧ (flB.toNat &&& 64) = 0)
    (exclusive : flB.toNat &&& 96 ≠ 96)
    (tied_has_rd : (flB.toNat &&& 4) ≠ 0 → (flB.toNat &&& 1) ≠ 0)
    (hrd_call : (if (flB.toNat &&& 1) ≠ 0 then huffDec vmSgTReg st1 else some (0, st1)) = some (rd8, st2))
    (hrs1_call : (if (flB.toNat &&& 4) ≠ 0 then some (rd8, st2)
                  else if (flB.toNat &&& 2) ≠ 0 then huffDec vmSgTReg st2 else some (0, st2)) = some (rs1_8, st3))
    (hrs2_call : (if (flB.toNat &&& 8) ≠ 0 then huffDec vmSgTReg st3 else some (0, st3)) = some (rs2_8, st4))
    (himm_call : (if (flB.toNat &&& 16) ≠ 0 then vmImmediate vmSgTImm st4 else some (0#64, st4)) =
      some (imm0, st5)) :
    let imm : Word :=
      if (flB.toNat &&& 32) ≠ 0 then imm0 <<< 2
      else if (flB.toNat &&& 64) ≠ 0 then imm0 <<< 12
      else imm0
    let uop := packUop opB.toNat rd8 rs1_8 rs2_8 imm
    ∃ hl8 k, k ≤ 1170 ∧ Steps hybridSignImage h7 k k hl8 ∧
      hl8.pc = PVSg 4 ∧ BootInv hl8 h0 (uop :: acc) st5 := by
  intro imm uop
  let slot := VM_UOPS + BitVec.ofNat 64 (8 * acc.length)
  have hslot := boot_slot_valid acc.length hacc_lt
  have valid_seed : accessValid slot 8 = true := by
    apply accessValid_of_nat
    · simp only [slot, VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat, MEMORY_BYTES, SG_N_UOPS] at *
      omega
    · exact hslot.2.2.2.2.2
  have obl_seed : b_lit_seed.res.obligs h7 := by
    simp only [Result.obligs, b_lit_seed.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h7_inv.s0, BitVec.add_zero]
    exact valid_seed
  have st_seed := vmSgBlk b_lit_seed (by decide) h7 h7_pc obl_seed
  set seed := b_lit_seed.res.toState h7
  have seed_boot : BootRegsPreserved h7 seed :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have seed_mem : ∀ a, seed.getMem a =
      if a = slot then BitVec.ofNat 64 opB.toNat else h7.getMem a := by
    intro a
    simp only [seed, Result.toState_getMem, b_lit_seed.res, memEval, Addr.eval, E.eval,
      BinOp.eval, StoreKind.merge, h7_inv.s0, h7_s9, BitVec.add_zero]
    rfl
  have seed_blob := h7_inv.blob.of_set_uop hacc_lt (fun a hne => by rw [seed_mem, if_neg hne])
  obtain ⟨rd, krd, krd_le, st_rd, rd_pc, rd_lt, rd_a0, rd_boot, rd_bs, rd_mem⟩ :=
    readOptionalOperand (s := seed) (next := PVSg 36) operandRdSelectStep rd_operand_setup operandRdStoreStep
      (by decide) (by decide) rfl h7_inv.s5 h7_s8 seed_blob
      (h7_inv.bs.of_kept rfl rfl rfl) (by rw [seed_boot.1, h7_inv.s0]; exact hslot.2.2.2.2.2)
      (by rw [seed_boot.1, h7_inv.s0]; exact hslot.2.1) hrd_call
  have rd_b := seed_boot.trans rd_boot
  have rd_mem' := updateOperandRow seed_mem (by simpa only [show seed.getReg .x8 = slot from h7_inv.s0] using rd_mem) (by
    intro absent
    have hv : 0 = rd8 := by
      have h : some (0, st1) = some (rd8, st2) := by simpa only [if_neg absent] using hrd_call
      exact congrArg Prod.fst (Option.some.inj h)
    rw [← hv]
    exact rdZeroKeepsRow opB)
  have rd_blob := h7_inv.blob.of_set_uop hacc_lt (fun a hne => by rw [rd_mem', if_neg hne])
  obtain ⟨rs1, krs1, krs1_le, st_rs1, rs1_pc, rs1_lt, rs1_boot, rs1_bs, rs1_mem⟩ :=
    readFirstSource rd_pc (rd_b.2.2.2.1.trans h7_inv.s5) (rd_b.2.2.2.2.2.2.1.trans h7_s8)
      rd_blob rd_bs (by rw [rd_b.1, h7_inv.s0]; exact hslot.2.2.2.2.2)
      (by rw [rd_b.1, h7_inv.s0]; exact hslot.2.2.1)
      (fun tied => rd_a0 (tied_has_rd tied)) rd_lt hrs1_call
  have rs1_b := rd_b.trans rs1_boot
  have rd_slot : rd.getReg .x8 = slot := rd_b.1.trans h7_inv.s0
  have rs1_mem' := updateOperandRow rd_mem' (by simpa only [rd_slot] using rs1_mem) (by
    intro absent
    have h4 : ¬ (flB.toNat &&& 4 ≠ 0) := fun h => absent (Or.inl h)
    have h2 : ¬ (flB.toNat &&& 2 ≠ 0) := fun h => absent (Or.inr h)
    have hv : 0 = rs1_8 := by
      have h : some (0, st2) = some (rs1_8, st3) := by simpa only [if_neg h4, if_neg h2] using hrs1_call
      exact congrArg Prod.fst (Option.some.inj h)
    rw [← hv]
    exact rs1ZeroKeepsRow opB _)
  have rs1_blob := h7_inv.blob.of_set_uop hacc_lt (fun a hne => by rw [rs1_mem', if_neg hne])
  obtain ⟨rs2, krs2, krs2_le, st_rs2, rs2_pc, rs2_lt, _, rs2_boot, rs2_bs, rs2_mem⟩ :=
    readOptionalOperand (next := PVSg 46) operandRs2SelectStep rs2_operand_setup operandRs2StoreStep
      (by decide) (by decide) rs1_pc (rs1_b.2.2.2.1.trans h7_inv.s5) (rs1_b.2.2.2.2.2.2.1.trans h7_s8)
      rs1_blob rs1_bs (by rw [rs1_b.1, h7_inv.s0]; exact hslot.2.2.2.2.2)
      (by rw [rs1_b.1, h7_inv.s0]; exact hslot.2.2.2.1) hrs2_call
  have rs2_b := rs1_b.trans rs2_boot
  have rs1_slot : rs1.getReg .x8 = slot := rs1_b.1.trans h7_inv.s0
  have rs2_mem' := updateOperandRow rs1_mem' (by simpa only [rs1_slot] using rs2_mem) (by
    intro absent
    have hv : 0 = rs2_8 := by
      have h : some (0, st3) = some (rs2_8, st4) := by simpa only [if_neg absent] using hrs2_call
      exact congrArg Prod.fst (Option.some.inj h)
    rw [← hv]
    exact rs2ZeroKeepsRow opB _ _)
  obtain ⟨last, k, hk, st_last, last_pc, last_inv⟩ :=
    step_boot_lit_tail hacc_lt h7_inv rs2_pc rs2_b rs2_bs h7_s8 hfl_clean exclusive rd_lt rs1_lt rs2_lt rs2_mem' himm_call
  exact ⟨last, 1 + krd + krs1 + krs2 + k, by omega, (((st_seed.trans st_rd).trans st_rs1).trans st_rs2).trans st_last,
    last_pc, last_inv⟩

private theorem opt_do_branch {α β : Type} {c : Prop} [Decidable c]
    {t e : Option α} {f : α → Option β} {out : β}
    (h : (if c then t >>= f else e >>= f) = some out) :
    ∃ x, (if c then t else e) = some x ∧ f x = some out := by
  by_cases hc : c
  · rw [if_pos hc] at h ⊢
    cases ht : t with
    | none => rw [ht] at h; cases h
    | some a => rw [ht] at h; exact ⟨a, rfl, h⟩
  · rw [if_neg hc] at h ⊢
    cases he : e with
    | none => rw [he] at h; cases h
    | some a => rw [he] at h; exact ⟨a, rfl, h⟩

private theorem opt_do_branch2 {α β : Type} {c1 c2 : Prop} [Decidable c1] [Decidable c2]
    {t1 t2 e : Option α} {f : α → Option β} {out : β}
    (h : (if c1 then t1 >>= f else if c2 then t2 >>= f else e >>= f) = some out) :
    ∃ x, (if c1 then t1 else if c2 then t2 else e) = some x ∧ f x = some out := by
  by_cases hc1 : c1
  · rw [if_pos hc1] at h ⊢
    cases ht1 : t1 with
    | none => rw [ht1] at h; cases h
    | some a => rw [ht1] at h; exact ⟨a, rfl, h⟩
  · rw [if_neg hc1] at h ⊢
    exact opt_do_branch h

theorem step_boot_loop {h0 : MachineState} :
    ∀ (fuel rem : Nat) {st : BitSt} {acc out : List Word} {h : MachineState},
      acc.length + rem = SG_N_UOPS →
      vmDecodeAux vmSgTTag vmSgTReg vmSgTImm vmSgTagInfo fuel rem st acc = some out →
      BootInv h h0 acc st →
      h.pc = PVSg 4 →
      ∃ h' steps st', steps ≤ 1400 * rem + 1 ∧ Steps hybridSignImage h steps steps h' ∧
        h'.pc = PVSg 96 ∧
        BootInv h' h0 out.reverse st' ∧
        out.length = SG_N_UOPS := by
  intro fuel
  induction fuel with
  | zero =>
    intro rem st acc out h hsum hdec hinv hpc
    cases rem with
    | zero =>
      simp only [vmDecodeAux, Option.some.injEq] at hdec; subst hdec
      have hlen : acc.length = SG_N_UOPS := by omega
      have st_chk := vmSgBlk b_bl_chk (by decide) h hpc trivial
      set h1 := b_bl_chk.res.toState h
      have h1_pc : h1.pc = PVSg 96 := by
        simp only [h1, Result.toState_pc, b_bl_chk.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [hinv.s0, hinv.s1, hlen]; decide
      refine ⟨h1, 1, st, by omega, Steps.of_eq st_chk (by dsimp only [b_bl_chk.res]) (by dsimp only [b_bl_chk.res]),
        h1_pc, ?_, by simp [hlen]⟩
      rw [List.reverse_reverse]
      exact { lenLe := hinv.lenLe, s0 := hinv.s0, s1 := hinv.s1, s5 := hinv.s5,
              bs := { posLe := hinv.bs.posLe, bsEq := hinv.bs.bsEq, bufLt := hinv.bs.bufLt, nbLe := hinv.bs.nbLe,
                      s2 := hinv.bs.s2, s3 := hinv.bs.s3, s4 := hinv.bs.s4 },
              blob := hinv.blob.of_mem_eq (h' := h1) (fun _ => rfl), uops := hinv.uops, outM := hinv.outM }
    | succ _ => simp [vmDecodeAux] at hdec
  | succ fuel ih =>
    intro rem st acc out h hsum hdec hinv hpc
    cases rem with
    | zero =>
      simp only [vmDecodeAux, Option.some.injEq] at hdec; subst hdec
      have hlen : acc.length = SG_N_UOPS := by omega
      have st_chk := vmSgBlk b_bl_chk (by decide) h hpc trivial
      set h1 := b_bl_chk.res.toState h
      have h1_pc : h1.pc = PVSg 96 := by
        simp only [h1, Result.toState_pc, b_bl_chk.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [hinv.s0, hinv.s1, hlen]; decide
      refine ⟨h1, 1, st, by omega, Steps.of_eq st_chk (by dsimp only [b_bl_chk.res]) (by dsimp only [b_bl_chk.res]),
        h1_pc, ?_, by simp [hlen]⟩
      rw [List.reverse_reverse]
      exact { lenLe := hinv.lenLe, s0 := hinv.s0, s1 := hinv.s1, s5 := hinv.s5,
              bs := { posLe := hinv.bs.posLe, bsEq := hinv.bs.bsEq, bufLt := hinv.bs.bufLt, nbLe := hinv.bs.nbLe,
                      s2 := hinv.bs.s2, s3 := hinv.bs.s3, s4 := hinv.bs.s4 },
              blob := hinv.blob.of_mem_eq (h' := h1) (fun _ => rfl), uops := hinv.uops, outM := hinv.outM }
    | succ rem =>
      have hacc_lt : acc.length < SG_N_UOPS := by omega
      have st_chk := vmSgBlk b_bl_chk (by decide) h hpc trivial
      set h1 := b_bl_chk.res.toState h
      have hult_s0_s1 : BitVec.ult (VM_UOPS + BitVec.ofNat 64 (8 * acc.length))
          (VM_UOPS + BitVec.ofNat 64 (8 * SG_N_UOPS)) = true := by
        simp only [BitVec.ult, VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat, SG_N_UOPS, decide_eq_true_eq] at hacc_lt ⊢
        omega
      have h1_pc : h1.pc = PVSg 5 := by
        simp only [h1, Result.toState_pc, b_bl_chk.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [hinv.s0, hinv.s1, hult_s0_s1]; decide
      have hopt_bind : ∀ {α β : Type} (a : α) (f : α → Option β), (some a >>= f) = f a := fun _ _ => rfl
      unfold vmDecodeAux at hdec
      cases htag : huffDecMode true vmSgTTag st with
      | none => rw [htag] at hdec; cases hdec
      | some ptag =>
        rcases ptag with ⟨tid, st1⟩; rw [htag, hopt_bind] at hdec; dsimp only [] at hdec
        cases hopB : vmSgTagInfo[2 * tid]? with
        | none => rw [hopB] at hdec; cases hdec
        | some opB =>
          rw [hopB, hopt_bind] at hdec
          cases hflB : vmSgTagInfo[2 * tid + 1]? with
          | none => rw [hflB] at hdec; cases hdec
          | some flB =>
            rw [hflB, hopt_bind] at hdec
            have st_tag1 := vmSgBlk b_bl_tag (by decide) h1 h1_pc trivial
            set h2 := b_bl_tag.res.toState h1
            have h2_a0 : h2.getReg .x10 = BitVec.ofNat 64 (VM_SG_DATA_BASE + SG_OFF_T_TAG) := by
              change h.getReg .x2 = _
              rw [hinv.s5]; decide
            obtain ⟨h3, ktag, hktag, st_tag2, h3_pc, h3_tid, htid_lt, h3_bs, h3_boot, h3_mem⟩ :=
              step_huff_dec_mode true SG_OFF_T_TAG SG_TAG_DEC_LEN (by rw [vmSgData_len]; decide) (by decide) (by decide)
                (hinv.blob.of_mem_eq (h' := h2) (fun _ => rfl))
                { posLe := hinv.bs.posLe, bsEq := hinv.bs.bsEq, bufLt := hinv.bs.bufLt,
                  nbLe := hinv.bs.nbLe, s2 := hinv.bs.s2, s3 := hinv.bs.s3, s4 := hinv.bs.s4 }
                (retpc := PVSg 7) htag rfl h2_a0 rfl (by decide)
            have st_tptr := vmSgBlk b_bl_tptr (by decide) h3 h3_pc trivial
            set h4 := b_bl_tptr.res.toState h3
            have hti_len : 2 * tid + 1 < SG_OFF_BS - SG_OFF_TAG_INFO := by
              have := (List.getElem?_eq_some_iff.mp hflB).1
              simp only [vmSgTagInfo, List.length_take, List.length_drop, vmSgData_len, SG_OFF_TAG_INFO, SG_OFF_BS] at this
              unfold SG_OFF_TAG_INFO SG_OFF_BS; omega
            have hop_pos : SG_OFF_TAG_INFO + 2 * tid < vmSgData.length := by
              rw [vmSgData_len]; simp only [SG_OFF_TAG_INFO, SG_OFF_BS] at hti_len ⊢; omega
            have hfl_pos : SG_OFF_TAG_INFO + 2 * tid + 1 < vmSgData.length := by
              rw [vmSgData_len]; simp only [SG_OFF_TAG_INFO, SG_OFF_BS] at hti_len ⊢; omega
            have hopB_eq : opB = vmSgData[SG_OFF_TAG_INFO + 2 * tid]'hop_pos := by
              rw [vmSgTagInfo, List.getElem?_take, if_pos (by simp only [SG_OFF_TAG_INFO, SG_OFF_BS] at hti_len ⊢; omega),
                  List.getElem?_drop, List.getElem?_eq_getElem hop_pos] at hopB
              exact (Option.some.inj hopB).symm
            have hflB_eq : flB = vmSgData[SG_OFF_TAG_INFO + 2 * tid + 1]'hfl_pos := by
              rw [vmSgTagInfo, List.getElem?_take, if_pos (by simp only [SG_OFF_TAG_INFO, SG_OFF_BS] at hti_len ⊢; omega),
                  List.getElem?_drop, List.getElem?_eq_getElem (by omega)] at hflB
              have := Option.some.inj hflB
              simpa [Nat.add_assoc] using this.symm
            have h4_t0 : h4.getReg .x5 = BitVec.ofNat 64 (VM_SG_DATA_BASE + 2 * tid) := by
              change h3.getReg .x2 + (h3.getReg .x13 <<< ((1#64 : Word).toNat % 64)) = _
              change h3.getReg .x13 = BitVec.ofNat 64 tid at h3_tid
              rw [h3_boot.2.2.2.1, show h2.getReg .x2 = h.getReg .x2 from rfl, hinv.s5, h3_tid]
              have hsh : ((1#64 : Word).toNat % 64) = 1 := by decide
              rw [hsh]; apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, VM_SG_DATA_BASE, SG_OFF_TAG_INFO]
              unfold SG_OFF_TAG_INFO SG_OFF_BS at hti_len; omega
            have h4_op_addr : h4.getReg .x5 + signExtend12 92#12 =
                BitVec.ofNat 64 (VM_SG_DATA_BASE + (SG_OFF_TAG_INFO + 2 * tid)) := by
              rw [h4_t0, show signExtend12 92#12 = 92#64 from by decide]
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_SG_DATA_BASE, SG_OFF_TAG_INFO]
              unfold SG_OFF_TAG_INFO SG_OFF_BS at hti_len; omega
            have hf_lbu_op : fetch hybridSignImage h4 = some (.base (.LBU .x25 .x5 92#12)) := by
              rw [vmSg_fetch_word 9 0x05c2cc83#32 (by decide) h4 rfl]; rfl
            have hv_lbu_op : accessValid (h4.getReg .x5 + signExtend12 92#12) 1 = true := by
              rw [h4_op_addr]
              exact blob_addr_valid _ hop_pos
            have st_op := Steps.of_lbu hf_lbu_op hv_lbu_op
            set h5 := (h4.setReg .x25 ((h4.getByte (h4.getReg .x5 + signExtend12 92#12)).zeroExtend 64)).setPC (h4.pc + 4#64)
            have h5_pc : h5.pc = PVSg 10 := by change h4.pc + 4#64 = PVSg 10; change PVSg 9 + 4#64 = PVSg 10; decide
            have h5_t0 : h5.getReg .x5 = BitVec.ofNat 64 (VM_SG_DATA_BASE + 2 * tid) := by
              simpa [h5, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h4_t0
            have h5_s9 : h5.getReg .x25 = BitVec.ofNat 64 opB.toNat := by
              have hg : h5.getReg .x25 = (h4.getByte (h4.getReg .x5 + signExtend12 92#12)).zeroExtend 64 := by
                simp [h5, MachineState.setPC, MachineState.setReg, MachineState.getReg]
              rw [hg, h4_op_addr]
              have hgetb : h4.getByte (BitVec.ofNat 64 (VM_SG_DATA_BASE + (SG_OFF_TAG_INFO + 2 * tid))) = opB := by
                simp only [MachineState.getByte]
                have hm4 : ∀ a, h4.getMem a = h.getMem a := fun a => h3_mem a
                rw [hm4]; exact (hinv.blob _ hop_pos).trans hopB_eq.symm
              rw [hgetb]; apply BitVec.eq_of_toNat_eq
              simp [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
            have h5_t0_p1 : h5.getReg .x5 + signExtend12 93#12 =
                BitVec.ofNat 64 (VM_SG_DATA_BASE + (SG_OFF_TAG_INFO + 2 * tid + 1)) := by
              rw [h5_t0, show signExtend12 93#12 = 93#64 from by decide]
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_SG_DATA_BASE, SG_OFF_TAG_INFO]
              unfold SG_OFF_TAG_INFO SG_OFF_BS at hti_len; omega
            have hf_lbu_fl : fetch hybridSignImage h5 = some (.base (.LBU .x24 .x5 93#12)) := by
              rw [vmSg_fetch_word 10 0x05d2cc03#32 (by decide) h5 h5_pc]; rfl
            have hv_lbu_fl : accessValid (h5.getReg .x5 + signExtend12 93#12) 1 = true := by
              rw [h5_t0_p1]; exact blob_addr_valid _ hfl_pos
            have st_fl := Steps.of_lbu hf_lbu_fl hv_lbu_fl
            set h6 := (h5.setReg .x24 ((h5.getByte (h5.getReg .x5 + signExtend12 93#12)).zeroExtend 64)).setPC (h5.pc + 4#64)
            have h6_pc : h6.pc = PVSg 11 := by change h5.pc + 4#64 = PVSg 11; rw [h5_pc]; decide
            have h6_s8 : h6.getReg .x24 = BitVec.ofNat 64 flB.toNat := by
              have hg : h6.getReg .x24 = (h5.getByte (h5.getReg .x5 + signExtend12 93#12)).zeroExtend 64 := by
                simp [h6, MachineState.setPC, MachineState.setReg, MachineState.getReg]
              rw [hg, h5_t0_p1]
              have hgetb : h5.getByte (BitVec.ofNat 64 (VM_SG_DATA_BASE + (SG_OFF_TAG_INFO + 2 * tid + 1))) = flB := by
                simp only [MachineState.getByte]
                have hm5 : ∀ a, h5.getMem a = h.getMem a := fun a => h3_mem a
                rw [hm5]; exact (hinv.blob _ hfl_pos).trans hflB_eq.symm
              rw [hgetb]; apply BitVec.eq_of_toNat_eq
              simp [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
            have h6_s9 : h6.getReg .x25 = BitVec.ofNat 64 opB.toNat := by
              simpa [h6, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h5_s9
            have st_mchk := vmSgBlk b_bl_mchk (by decide) h6 h6_pc trivial
            set h7 := b_bl_mchk.res.toState h6
            have h7_inv : BootInv h7 h0 acc st1 :=
              { lenLe := hinv.lenLe,
                s0 := h3_boot.1.trans hinv.s0, s1 := h3_boot.2.1.trans hinv.s1,
                s5 := h3_boot.2.2.2.1.trans hinv.s5,
                bs := { posLe := h3_bs.posLe, bsEq := h3_bs.bsEq, bufLt := h3_bs.bufLt, nbLe := h3_bs.nbLe,
                        s2 := h3_bs.s2, s3 := h3_bs.s3, s4 := h3_bs.s4 },
                blob := hinv.blob.of_mem_eq (h' := h7) h3_mem,
                uops := fun i hi => (h3_mem _).trans (hinv.uops i hi),
                outM := fun a ha => (h3_mem a).trans (hinv.outM a ha) }
            have st_pre : Steps hybridSignImage h (1 + 2 + ktag + 2 + 1 + 1 + 2) (1 + 2 + ktag + 2 + 1 + 1 + 2) h7 :=
              Steps.of_eq ((((((st_chk.trans st_tag1).trans st_tag2).trans st_tptr).trans st_op).trans st_fl).trans st_mchk)
                (by dsimp only [b_bl_chk.res, b_bl_tag.res, b_bl_tptr.res, b_bl_mchk.res])
                (by dsimp only [b_bl_chk.res, b_bl_tag.res, b_bl_tptr.res, b_bl_mchk.res])
            by_cases hmatch : (flB.toNat &&& 128) ≠ 0
            · rw [if_pos hmatch] at hdec
              cases hml : readBits (opB.toNat &&& 3) st1 with
              | none => rw [hml] at hdec; cases hdec
              | some pml =>
                rcases pml with ⟨lenMinusOne, st2⟩; rw [hml, hopt_bind] at hdec; dsimp only [] at hdec
                cases hd0 : readBits (flB.toNat &&& 15) st2 with
                | none => rw [hd0] at hdec; cases hdec
                | some pd0 =>
                  rcases pd0 with ⟨d0, st3⟩; rw [hd0, hopt_bind] at hdec; dsimp only [] at hdec
                  by_cases hbad : (lenMinusOne + 1) = 0 ∨ (lenMinusOne + 1) > rem + 1 ∨ d0 + 1 > acc.length
                  · rw [if_pos hbad] at hdec; cases hdec
                  rw [if_neg hbad] at hdec
                  cases hcp : copyBiasedRev (copyBias (BitVec.ofNat 64 opB.toNat)) (lenMinusOne + 1) (d0 + 1) acc with
                  | none => rw [hcp] at hdec; cases hdec
                  | some acc' =>
                    rw [hcp, hopt_bind] at hdec
                    have h7_pc : h7.pc = PVSg 13 := by
                      simp only [h7, Result.toState_pc, b_bl_mchk.res, E.eval, BinOp.eval, CmpOp.eval]
                      simp only [h6_s8, byte_flag_eq0 flB.toNat flB.isLt 128 (by decide), decide_eq_false hmatch]
                      decide
                    obtain ⟨h14, km, hkm, st_m, h14_pc, h14_inv, hacc'_len⟩ :=
                      step_boot_match hsum hml hd0 hbad hcp h7_inv h6_s8 h6_s9 h7_pc
                    obtain ⟨hf', ktail, stf, hktail, st_tail, hf'_pc, hf'_inv, hout_len⟩ :=
                      ih (rem + 1 - (lenMinusOne + 1)) (by omega) hdec h14_inv h14_pc
                    exact ⟨hf', (1 + 2 + ktag + 2 + 1 + 1 + 2) + km + ktail, stf, by omega,
                      (st_pre.trans st_m).trans st_tail, hf'_pc, hf'_inv, hout_len⟩
            · rw [if_neg hmatch] at hdec
              have h7_pc : h7.pc = PVSg 31 := by
                have h0 : (flB.toNat &&& 128) = 0 := by omega
                simp only [h7, Result.toState_pc, b_bl_mchk.res, E.eval, BinOp.eval, CmpOp.eval]
                simp only [h6_s8, byte_flag_eq0 flB.toNat flB.isLt 128 (by decide), decide_eq_true h0]
                decide
              obtain ⟨⟨rd8, st2⟩, hrd_call, hdec⟩ := opt_do_branch hdec
              dsimp only [] at hdec
              obtain ⟨⟨rs1_8, st3⟩, hrs1_call, hdec⟩ := opt_do_branch2 hdec
              dsimp only [] at hdec
              obtain ⟨⟨rs2_8, st4⟩, hrs2_call, hdec⟩ := opt_do_branch hdec
              dsimp only [] at hdec
              obtain ⟨⟨imm0, st5⟩, himm_call, hdec⟩ := opt_do_branch hdec
              dsimp only [] at hdec
              have ⟨hfl_clean, exclusive⟩ :
                  ((flB.toNat &&& 16) = 0 → (flB.toNat &&& 32) = 0 ∧ (flB.toNat &&& 64) = 0) ∧
                  flB.toNat &&& 96 ≠ 96 := by
                have hjlt : tid < vmSgTagInfo.length / 2 := by
                  simp only [vmSgTagInfo, List.length_take, List.length_drop, vmSgData_len, SG_OFF_TAG_INFO, SG_OFF_BS]
                  unfold SG_OFF_TAG_INFO SG_OFF_BS at hti_len; omega
                have hfl_get : vmSgTagInfo[2 * tid + 1]'(by omega) = flB := by
                  simp only [vmSgTagInfo, List.getElem_take, List.getElem_drop, hflB_eq]
                  congr 1
                rw [← hfl_get]; exact ⟨vmSgTagInfo_imm_flags_clean tid hjlt, vmSgTagInfo_scales_exclusive tid hjlt⟩
              have tied_has_rd : (flB.toNat &&& 4) ≠ 0 → (flB.toNat &&& 1) ≠ 0 := by
                have htid : tid < 70 := by
                  unfold SG_OFF_TAG_INFO SG_OFF_BS at hti_len
                  omega
                have ht := sgLiteralTagTiedSourceHasDestination ⟨tid, htid⟩
                change let flags := (vmSgTagInfo.getD (2 * tid + 1) 0#8).toNat
                  flags &&& 128 = 0 → flags &&& 4 ≠ 0 → flags &&& 1 ≠ 0 at ht
                have hlt : 2 * tid + 1 < vmSgTagInfo.length := by rw [sgLiteralTagInfoRows]; omega
                have hfl_get : vmSgTagInfo.getD (2 * tid + 1) 0#8 = flB := by
                  rw [List.getD_eq_getElem _ _ hlt]
                  simp only [vmSgTagInfo, List.getElem_take, List.getElem_drop, hflB_eq]
                  congr 1
                rw [hfl_get] at ht
                exact ht (not_ne_iff.mp hmatch)
              obtain ⟨hl8, kl, hkl, st_l, hl8_pc, hl8_inv⟩ :=
                step_boot_lit hacc_lt h7_inv h7_pc h6_s8 h6_s9 hfl_clean exclusive tied_has_rd hrd_call hrs1_call hrs2_call himm_call
              obtain ⟨hf', ktail, stf, hktail, st_tail, hf'_pc, hf'_inv, hout_len⟩ :=
                ih rem (by simp; omega) hdec hl8_inv hl8_pc
              exact ⟨hf', (1 + 2 + ktag + 2 + 1 + 1 + 2) + kl + ktail, stf, by omega,
                (st_pre.trans st_l).trans st_tail, hf'_pc, hf'_inv, hout_len⟩

/-! ### 6. `zero_blob` (`PVSg 99 .. PVSg 101`) -/

theorem step_zero_blob {words : Nat} (limit : VM_SG_DATA_BASE + 8 * words < MEMORY_BYTES) :
    ∀ (n k : Nat) (_hn : 0 < n) (_hk : k + n = words) {h : MachineState},
      h.pc = PVSg 99 →
      h.getReg .x2 = BitVec.ofNat 64 (VM_SG_DATA_BASE + 8 * k) →
      h.getReg .x5 = BitVec.ofNat 64 (VM_SG_DATA_BASE + 8 * words) →
      ∃ h', Steps hybridSignImage h (3 * n) (3 * n) h' ∧
        h'.pc = PVSg 102 ∧
        h'.getReg .x2 = BitVec.ofNat 64 (VM_SG_DATA_BASE + 8 * words) ∧
        (∀ r : Reg, r ≠ .x2 → h'.getReg r = h.getReg r) ∧
        (∀ a : Word, h'.getMem a =
          if ∃ j < n, a = BitVec.ofNat 64 (VM_SG_DATA_BASE + 8 * (k + j)) then 0#64 else h.getMem a) := by
  intro n
  induction n with
  | zero => intro _ hn; omega
  | succ n ih =>
    intro k _ hk h hpc hs5 ht0
    have lastByte : VM_SG_DATA_BASE + 8 * k + 8 ≤ MEMORY_BYTES := by omega
    have noWrap : VM_SG_DATA_BASE + 8 * k < 2 ^ 64 := by
      unfold MEMORY_BYTES at lastByte
      omega
    have hv : accessValid (BitVec.ofNat 64 (VM_SG_DATA_BASE + 8 * k)) 8 = true := by
      apply accessValid_of_nat _ 8
      · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt noWrap]
        exact lastByte
      · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt noWrap]
        unfold VM_SG_DATA_BASE
        omega
    have hobl : b_zero_blob.res.obligs h := by
      simp only [Result.obligs, b_zero_blob.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        hs5, BitVec.add_zero]
      exact hv
    have st1 := vmSgBlk b_zero_blob (by decide) h hpc hobl
    set h1 := b_zero_blob.res.toState h
    have h1_s5 : h1.getReg .x2 = BitVec.ofNat 64 (VM_SG_DATA_BASE + 8 * (k + 1)) := by
      change h.getReg .x2 + 8#64 = _
      rw [hs5]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_SG_DATA_BASE]; omega
    have h1_mem : ∀ a, h1.getMem a =
        if a = BitVec.ofNat 64 (VM_SG_DATA_BASE + 8 * k) then 0#64 else h.getMem a := by
      intro a
      simp only [h1, Result.toState_getMem, b_zero_blob.res, memEval, Addr.eval, E.eval,
        hs5, BitVec.add_zero]
    have h1_reg : ∀ r : Reg, r ≠ .x2 → h1.getReg r = h.getReg r := fun r hr => by
      cases r <;> first | exact absurd rfl hr | rfl
    by_cases hn0 : n = 0
    · rw [hn0] at hk ⊢
      have last : k + 1 = words := by omega
      have endFits : VM_SG_DATA_BASE + 8 * words < 2 ^ 64 := by
        unfold MEMORY_BYTES at limit
        omega
      have stop : (BitVec.ofNat 64 (VM_SG_DATA_BASE + 8 * words)).ult
          (BitVec.ofNat 64 (VM_SG_DATA_BASE + 8 * words)) = false := by
        rw [BitVec.ult, bv_ofNat_toNat_of_lt endFits]
        exact decide_eq_false (by omega)
      have h1_pc : h1.pc = PVSg 102 := by
        simp only [h1, Result.toState_pc, b_zero_blob.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [show h.getReg .x2 + 8#64 = BitVec.ofNat 64 (VM_SG_DATA_BASE + 8 * (k + 1)) from h1_s5,
            last, ht0, stop]; decide
      refine ⟨h1, Steps.of_eq st1 (by dsimp only [b_zero_blob.res]) (by dsimp only [b_zero_blob.res]),
        h1_pc, by simpa only [last] using h1_s5, h1_reg, fun a => ?_⟩
      rw [h1_mem]
      by_cases heq : a = BitVec.ofNat 64 (VM_SG_DATA_BASE + 8 * k)
      · rw [if_pos heq, if_pos ⟨0, by omega, by simpa using heq⟩]
      · rw [if_neg heq, if_neg (by rintro ⟨j, hj, rfl⟩; exact heq (by congr 2; omega))]
    · have advance : VM_SG_DATA_BASE + 8 * (k + 1) < VM_SG_DATA_BASE + 8 * words := by omega
      have endFits : VM_SG_DATA_BASE + 8 * words < 2 ^ 64 := by
        unfold MEMORY_BYTES at limit
        omega
      have hult : (BitVec.ofNat 64 (VM_SG_DATA_BASE + 8 * (k + 1))).ult
          (BitVec.ofNat 64 (VM_SG_DATA_BASE + 8 * words)) = true := by
        rw [BitVec.ult, bv_ofNat_toNat_of_lt (advance.trans endFits), bv_ofNat_toNat_of_lt endFits]
        exact decide_eq_true advance
      have h1_pc : h1.pc = PVSg 99 := by
        simp only [h1, Result.toState_pc, b_zero_blob.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [show h.getReg .x2 + 8#64 = BitVec.ofNat 64 (VM_SG_DATA_BASE + 8 * (k + 1)) from h1_s5,
            ht0, hult]; decide
      obtain ⟨h2, st2, h2_pc, h2_sp, h2_reg, h2_mem⟩ :=
        ih (k + 1) (by omega) (by omega) h1_pc h1_s5 ((h1_reg .x5 (by decide)).trans ht0)
      refine ⟨h2, Steps.of_eq (st1.trans st2) (by dsimp only [b_zero_blob.res]; omega) (by dsimp only [b_zero_blob.res]; omega),
        h2_pc, h2_sp, fun r hr => (h2_reg r hr).trans (h1_reg r hr), fun a => ?_⟩
      rw [h2_mem a, h1_mem a]
      by_cases hex : ∃ j < n, a = BitVec.ofNat 64 (VM_SG_DATA_BASE + 8 * (k + 1 + j))
      · obtain ⟨j, hj, rfl⟩ := hex
        rw [if_pos ⟨j, hj, rfl⟩, if_pos ⟨j + 1, by omega, by congr 2; omega⟩]
      · rw [if_neg hex]
        by_cases heq : a = BitVec.ofNat 64 (VM_SG_DATA_BASE + 8 * k)
        · rw [if_pos heq, if_pos ⟨0, by omega, by simpa using heq⟩]
        · rw [if_neg heq, if_neg]
          rintro ⟨j, hj, rfl⟩
          cases j with
          | zero => exact heq (by simp)
          | succ j' => exact hex ⟨j', by omega, by congr 2; omega⟩


/-! ### 7. End-to-end sign boot unpack & cold `SG_mt_boot` execution -/

def hybSgInit (sk : SecretKey) (msg : Message) : MachineState :=
  (((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase hybridSignImage)) hybridSignImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).setReg .x2
    (BitVec.ofNat 64 (dataBase hybridSignImage))

def natSgBootInit (sk : SecretKey) (msg : Message) : MachineState :=
  (((((RodInit.dataSt SG_DB sgData).writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords
    (BitVec.ofNat 64 48) (bytes msg)).setReg .x2 (BitVec.ofNat 64 SG_DB)).setReg .x1 (BitVec.ofNat 64 SG_DB)).setPC SG_PC_sg_mt_boot

private abbrev sgBlobWords : Nat := VM_SG_BLOB_LEN / 8

private theorem sgBlobBytes : 8 * sgBlobWords = VM_SG_BLOB_LEN := by decide

private theorem sgBlobTakeLen : (vmSgData.take VM_SG_BLOB_LEN).length = 8 * sgBlobWords := by
  rw [sgBlobBytes, List.length_take, vmSgData_len]; decide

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
    (hlo : a.toNat < SG_DB) :
    (s.writeBytesAsWords (BitVec.ofNat 64 SG_DB) sgData).getMem a = s.getMem a := by
  have hlen : sgData.length = 662 := SgGen.data_length
  have hsplit : sgData = sgData.take 656 ++ sgData.drop 656 := (List.take_append_drop 656 sgData).symm
  have hdrop_len : (sgData.drop 656).length = 6 := by simp [hlen]
  obtain ⟨b0, b1, b2, b3, b4, b5, hdrop⟩ : ∃ b0 b1 b2 b3 b4 b5, sgData.drop 656 = [b0, b1, b2, b3, b4, b5] := by
    match hd : sgData.drop 656 with
    | [b0, b1, b2, b3, b4, b5] => exact ⟨b0, b1, b2, b3, b4, b5, rfl⟩
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      simp [hd] at hdrop_len
  rw [hsplit, writeBytesAsWords_append_mul8 82 s (BitVec.ofNat 64 SG_DB) (sgData.take 656) (sgData.drop 656) (by simp [hlen]),
      hdrop, MachineState.writeBytesAsWords]
  simp only [List.take, List.drop, writeBytesAsWords_nil]
  rw [setMem_getMem_ne _ _ (by intro heq; have hto := congrArg BitVec.toNat heq; simp [SG_DB] at hto hlo; omega)]
  exact writeBytesAsWords_mem_only 82 s (BitVec.ofNat 64 SG_DB) (sgData.take 656) a (by simp [hlen])
    (fun j hj heq => by have hto := congrArg BitVec.toNat heq; simp [SG_DB] at hto hlo; omega)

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

private theorem getMem_hybSgInit_vs_natSgBootInit (sk : SecretKey) (msg : Message) (a : Word)
    (hnotblob : ∀ j < sgBlobWords, a ≠ BitVec.ofNat 64 (VM_SG_DATA_BASE + 8 * j)) :
    (hybSgInit sk msg).getMem a = (natSgBootInit sk msg).getMem a := by
  unfold hybSgInit natSgBootInit RodInit.dataSt
  change (((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase hybridSignImage)) hybridSignImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).getMem a =
    (((initialMachine.writeBytesAsWords (BitVec.ofNat 64 SG_DB) sgData).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).getMem a
  apply writeBytesAsWords_congr_mem
  apply writeBytesAsWords_congr_mem
  rw [hybridSign_dataBase]
  change (initialMachine.writeBytesAsWords (BitVec.ofNat 64 VM_SG_DATA_BASE) vmSgData).getMem a =
    (initialMachine.writeBytesAsWords (BitVec.ofNat 64 SG_DB) sgData).getMem a
  have hsplit := (List.take_append_drop VM_SG_BLOB_LEN vmSgData).symm
  rw [hsplit, writeBytesAsWords_append_mul8 sgBlobWords initialMachine (BitVec.ofNat 64 VM_SG_DATA_BASE)
      (vmSgData.take VM_SG_BLOB_LEN) (vmSgData.drop VM_SG_BLOB_LEN) sgBlobTakeLen]
  have hbase_eq : BitVec.ofNat 64 VM_SG_DATA_BASE + BitVec.ofNat 64 (8 * sgBlobWords) = BitVec.ofNat 64 SG_DB := by decide
  rw [hbase_eq, vmSgData_tail]
  apply writeBytesAsWords_congr_mem
  apply writeBytesAsWords_mem_only sgBlobWords initialMachine (BitVec.ofNat 64 VM_SG_DATA_BASE) (vmSgData.take VM_SG_BLOB_LEN) a
    sgBlobTakeLen
  intro j hj
  have heq : BitVec.ofNat 64 VM_SG_DATA_BASE + BitVec.ofNat 64 (8 * j) = BitVec.ofNat 64 (VM_SG_DATA_BASE + 8 * j) := by
    apply BitVec.eq_of_toNat_eq; simp only [sgBlobWords, VM_SG_BLOB_LEN] at hj; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_SG_DATA_BASE]; omega
  rw [heq]; exact hnotblob j hj

private theorem getMem_natSgBootInit_blob_zero (sk : SecretKey) (msg : Message) (j : Nat) (hj : j < sgBlobWords) :
    (natSgBootInit sk msg).getMem (BitVec.ofNat 64 (VM_SG_DATA_BASE + 8 * j)) = 0#64 := by
  simp only [sgBlobWords, VM_SG_BLOB_LEN] at hj
  unfold natSgBootInit RodInit.dataSt
  change (((initialMachine.writeBytesAsWords (BitVec.ofNat 64 SG_DB) sgData).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).getMem (BitVec.ofNat 64 (VM_SG_DATA_BASE + 8 * j)) = 0#64
  rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 48) (bytes msg) _ (by simp [bytes]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_SG_DATA_BASE] at hto; omega)]
  rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 0) (bytes sk) _ (by simp [bytes]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_SG_DATA_BASE] at hto; omega)]
  rw [writeBytesAsWords_sgData_mem_only initialMachine _ (by simp only [BitVec.toNat_ofNat, VM_SG_DATA_BASE, SG_DB]; omega)]
  rfl

private theorem getMem_hybSgInit_vm_zero (sk : SecretKey) (msg : Message) (a : Word)
    (ha : VM_LO ≤ a.toNat ∧ a.toNat < VM_HI) :
    (hybSgInit sk msg).getMem a = 0#64 := by
  unfold hybSgInit
  change (((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase hybridSignImage)) hybridSignImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).getMem a = 0#64
  rw [hybridSign_dataBase]
  rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 48) (bytes msg) _ (by simp [bytes]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_LO, VM_HI] at ha hto; omega)]
  rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 0) (bytes sk) _ (by simp [bytes]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_LO, VM_HI] at ha hto; omega)]
  change (initialMachine.writeBytesAsWords (BitVec.ofNat 64 VM_SG_DATA_BASE) vmSgData).getMem a = 0#64
  have hsplit := (List.take_append_drop VM_SG_BLOB_LEN vmSgData).symm
  rw [hsplit, writeBytesAsWords_append_mul8 sgBlobWords initialMachine (BitVec.ofNat 64 VM_SG_DATA_BASE)
      (vmSgData.take VM_SG_BLOB_LEN) (vmSgData.drop VM_SG_BLOB_LEN) sgBlobTakeLen]
  have hbase_eq : BitVec.ofNat 64 VM_SG_DATA_BASE + BitVec.ofNat 64 (8 * sgBlobWords) = BitVec.ofNat 64 SG_DB := by decide
  rw [hbase_eq, vmSgData_tail]
  rw [writeBytesAsWords_sgData_mem_only _ a (by simp only [VM_LO, VM_HI, SG_DB] at ha ⊢; omega)]
  rw [writeBytesAsWords_mem_only sgBlobWords initialMachine (BitVec.ofNat 64 VM_SG_DATA_BASE) (vmSgData.take VM_SG_BLOB_LEN) a
      sgBlobTakeLen (fun i hi => by
    simp only [sgBlobWords, VM_SG_BLOB_LEN] at hi
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_SG_DATA_BASE, VM_LO, VM_HI] at ha hto; omega)]
  rfl

private theorem blobAt_hybSgInit (sk : SecretKey) (msg : Message) : BlobAt (hybSgInit sk msg) := by
  intro k hk
  unfold hybSgInit
  change (((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase hybridSignImage)) hybridSignImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).getByte (BitVec.ofNat 64 (VM_SG_DATA_BASE + k)) = vmSgData[k]'hk
  rw [hybridSign_dataBase]
  simp only [MachineState.getByte]
  rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 48) (bytes msg) _ (by simp [bytes]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq; rw [alignToDword_toNat] at hto
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_SG_DATA_BASE] at hto; rw [vmSgData_len] at hk; omega)]
  rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 0) (bytes sk) _ (by simp [bytes]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq; rw [alignToDword_toNat] at hto
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_SG_DATA_BASE] at hto; rw [vmSgData_len] at hk; omega)]
  have hb := getByte_writeBytesAsWords_eq initialMachine (BitVec.ofNat 64 VM_SG_DATA_BASE) vmSgData
    (by decide) (by rw [vmSgData_len]; decide) k hk
  have heq : BitVec.ofNat 64 VM_SG_DATA_BASE + BitVec.ofNat 64 k = BitVec.ofNat 64 (VM_SG_DATA_BASE + k) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_SG_DATA_BASE]
    rw [vmSgData_len] at hk; omega
  rw [heq] at hb
  exact hb

private theorem getReg_writeBytesAsWords (r : Reg) : ∀ (s : MachineState) (b : Word) (bs : List Byte), (s.writeBytesAsWords b bs).getReg r = s.getReg r := by
  intro s b bs
  induction bs using WellFounded.induction (measure List.length).wf generalizing s b with
  | h bs ih =>
    cases bs with
    | nil => rw [writeBytesAsWords_nil]
    | cons b' bs' =>
      rw [MachineState.writeBytesAsWords]
      rw [ih _ (by show ((b' :: bs').drop 8).length < (b' :: bs').length; simp)]
      rfl

/-- Phase 1 of sign boot: unpack the 903 cold uops, zero the 2320-byte blob, and enter VM at `SG_PC_sg_mt_boot`. -/
theorem boot_unpack (sk : SecretKey) (msg : Message) :
    ∃ h' k, k ≤ 1800000 ∧ Steps hybridSignImage (hybSgInit sk msg) k k h' ∧
      HostMatchesSg h' (natSgBootInit sk msg) := by
  set h0 := hybSgInit sk msg
  have h0_pc : h0.pc = PVSg 0 := by
    simp only [h0, hybSgInit, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl
  have h0_sp : h0.getReg .x2 = BitVec.ofNat 64 VM_SG_DATA_BASE := by
    simp only [h0, hybSgInit, hybridSign_dataBase]
    exact MachineState.getReg_setReg_eq (by decide)
  have h0_count : h0.getReg .x20 = 0#64 := by
    unfold h0 hybSgInit
    rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      getReg_writeBytesAsWords, getReg_writeBytesAsWords, getReg_writeBytesAsWords]
    rfl
  have st_init := vmSgBlk b_boot_init (by decide) h0 h0_pc trivial
  set h1 := b_boot_init.res.toState h0
  have h1_inv : BootInv h1 h0 [] ⟨SG_OFF_BS, vmSgData.drop SG_OFF_BS, 0, 0⟩ :=
    { lenLe := by decide,
      s0 := by change 0xe00000#64 = _; decide,
      s1 := by change 0xe01c38#64 = _; decide,
      s5 := h0_sp,
      bs := { posLe := by rw [vmSgData_len]; decide, bsEq := rfl, bufLt := by decide, nbLe := by decide,
              s2 := by change h0.getReg .x2 + BitVec.ofNat 64 SG_OFF_BS = _; rw [h0_sp]; decide,
              s3 := by intro hn; exact (hn rfl).elim, s4 := h0_count },
      blob := (blobAt_hybSgInit sk msg).of_mem_eq (h' := h1) (fun _ => rfl),
      uops := fun _ hi => (by cases hi),
      outM := fun _ _ => rfl }
  obtain ⟨h2, klp, _, hklp, st_lp, h2_pc, h2_inv, _⟩ :=
    step_boot_loop SG_N_UOPS SG_N_UOPS (by simp) vmDecodeSg_eq h1_inv rfl
  have st_done := vmSgBlk b_boot_done (by decide) h2 h2_pc trivial
  set h3 := b_boot_done.res.toState h2
  have h3_mem : ∀ a, h3.getMem a = h2.getMem a := fun _ => rfl
  have h3_sp : h3.getReg .x2 = BitVec.ofNat 64 (VM_SG_DATA_BASE + 8 * 0) := by
    change h2.getReg .x2 = _; simpa using h2_inv.s5
  obtain ⟨h4, st_zb, h4_pc, h4_sp, h4_reg, h4_mem⟩ :=
    step_zero_blob (words := sgBlobWords) (by decide) sgBlobWords 0 (by decide) rfl rfl h3_sp (by
      change 0xfffd60#64 = BitVec.ofNat 64 (VM_SG_DATA_BASE + 8 * sgBlobWords); decide)
  have h4_s1 : h4.getReg .x9 = 0xe08000#64 := (h4_reg .x9 (by decide)).trans rfl
  have h4_t0 : h4.getReg .x5 = 0xfffd60#64 := (h4_reg .x5 (by decide)).trans (by change 0xfffd60#64 = _; decide)
  have h4_sp' : h4.getReg .x2 = 0xfffd60#64 := h4_sp
  have hobl_fin : b_boot_fin.res.obligs h4 := by
    simp only [Result.obligs, b_boot_fin.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      BinOp.eval, h4_s1] <;> decide
  have st_fin := vmSgBlk b_boot_fin (by decide) h4 h4_pc hobl_fin
  set h5 := b_boot_fin.res.toState h4
  have h5_pc : h5.pc = SG_PC_VM_SET_REGS := by simp only [h5, Result.toState_pc, b_boot_fin.res, E.eval]; decide
  have h5_s1 : h5.getReg .x9 = VM_REGS := h4_s1
  have h5_t0 : h5.getReg .x5 = 0xfffd60#64 := h4_t0
  have h5_t6 : h5.getReg .x31 = 0#64 := rfl
  have hobl_sr : b_sg_set_regs.res.obligs h5 := by
    simp only [Result.obligs, b_sg_set_regs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5_s1]; decide
  have st_sr := vmSgBlk b_sg_set_regs (by decide) h5 h5_pc hobl_sr
  set h6 := b_sg_set_regs.res.toState h5
  have h6_mem : ∀ a : Word, h6.getMem a =
      if a = 0xe08008#64 then 0xfffd60#64
      else if a = 0xe08010#64 then 0xfffd60#64
      else h4.getMem a := fun a => by
    simp only [h6, h5, Result.toState_getMem, Result.toState_getReg, memEval, b_sg_set_regs.res, b_boot_fin.res,
      Addr.eval, E.eval, BinOp.eval, RegFile.get, h4_s1, h4_t0, h4_sp', VM_REGS,
      show (0xe08000#64 : Word) + 8#64 = 0xe08008#64 from rfl,
      show (0xe08000#64 : Word) + 16#64 = 0xe08010#64 from rfl]
  have hnat_reg : ∀ r : Reg, (natSgBootInit sk msg).getReg r =
      if r = .x1 then 0xfffd60#64 else if r = .x2 then 0xfffd60#64 else 0#64 := by
    intro r
    unfold natSgBootInit RodInit.dataSt
    rw [MachineState.getReg_setPC]
    by_cases hr1 : r = .x1
    · subst hr1; rw [if_pos rfl]; exact MachineState.getReg_setReg_eq (by decide)
    · rw [if_neg hr1, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr1)]
      by_cases hr2 : r = .x2
      · subst hr2; rw [if_pos rfl]; exact MachineState.getReg_setReg_eq (by decide)
      · rw [if_neg hr2, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr2),
            getReg_writeBytesAsWords, getReg_writeBytesAsWords, getReg_writeBytesAsWords]
        cases r <;> rfl
  refine ⟨h6, 4 + klp + 3 + 3 * sgBlobWords + 3 + 9, by unfold SG_N_UOPS at hklp; unfold sgBlobWords VM_SG_BLOB_LEN; omega,
    Steps.of_eq (((((st_init.trans st_lp).trans st_done).trans st_zb).trans st_fin).trans st_sr)
      (by dsimp only [b_boot_init.res, b_boot_done.res, b_boot_fin.res, b_sg_set_regs.res])
      (by dsimp only [b_boot_init.res, b_boot_done.res, b_boot_fin.res, b_sg_set_regs.res]),
    { pc := rfl,
      pcEven := show SG_PC_sg_mt_boot.toNat % 2 = 0 by decide,
      s0 := by simp only [h6, Result.toState_getReg, RegFile.get, b_sg_set_regs.res, E.eval, BinOp.eval],
      s1 := h5_s1,
      s2 := by
        simp only [h6, Result.toState_getReg, RegFile.get, b_sg_set_regs.res, E.eval, BinOp.eval, h5_t6]
        show (0#64 <<< ((2#64 : Word).toNat % 64)) + SG_PC_COLD_BASE = SG_PC_sg_mt_boot
        decide,
      s4 := by simp only [h6, Result.toState_getReg, RegFile.get, b_sg_set_regs.res, E.eval, BinOp.eval]; decide,
      s5 := by simp only [h6, Result.toState_getReg, RegFile.get, b_sg_set_regs.res, E.eval, BinOp.eval],
      uopsH := fun idx hi => by
        rw [h6_mem]
        have hlen : sgUops64.length = SG_N_UOPS := sgUops_len
        have hlt : idx < 903 := by unfold SG_N_UOPS at hlen; omega
        have hne1 : VM_UOPS + BitVec.ofNat 64 (8 * idx) ≠ 0xe08008#64 := by
          intro heq; have hto := congrArg BitVec.toNat heq; simp only [VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega
        have hne2 : VM_UOPS + BitVec.ofNat 64 (8 * idx) ≠ 0xe08010#64 := by
          intro heq; have hto := congrArg BitVec.toNat heq; simp only [VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega
        have hnotz : ¬ ∃ j < sgBlobWords, VM_UOPS + BitVec.ofNat 64 (8 * idx) = BitVec.ofNat 64 (VM_SG_DATA_BASE + 8 * (0 + j)) := by
          rintro ⟨j, hj, heq⟩; simp only [sgBlobWords, VM_SG_BLOB_LEN] at hj
          have hto := congrArg BitVec.toNat heq; simp only [VM_UOPS, VM_SG_DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega
        rw [if_neg hne1, if_neg hne2, h4_mem, if_neg hnotz, h3_mem]
        have hu := h2_inv.uops idx (by simpa using hi)
        simpa [List.reverse_reverse] using hu,
      regsH := fun r => by
        rw [h6_mem, hnat_reg r]
        have hr : r.toNat < 32 := by cases r <;> decide
        have hnotz : ¬ ∃ j < sgBlobWords, VM_REGS + BitVec.ofNat 64 (8 * r.toNat) = BitVec.ofNat 64 (VM_SG_DATA_BASE + 8 * (0 + j)) := by
          rintro ⟨j, hj, heq⟩; simp only [sgBlobWords, VM_SG_BLOB_LEN] at hj
          have hto := congrArg BitVec.toNat heq; simp only [VM_REGS, VM_SG_DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega
        by_cases hr1 : r = .x1
        · subst hr1; rw [if_pos (by decide), if_pos rfl]
        · have hne1 : VM_REGS + BitVec.ofNat 64 (8 * r.toNat) ≠ 0xe08008#64 := by
            intro heq; have hto := congrArg BitVec.toNat heq; simp only [VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto
            have : r.toNat = 1 := by omega
            cases r <;> first | exact hr1 rfl | (simp [Reg.toNat] at this)
          rw [if_neg hne1, if_neg hr1]
          by_cases hr2 : r = .x2
          · subst hr2; rw [if_pos (by decide), if_pos rfl]
          · have hne2 : VM_REGS + BitVec.ofNat 64 (8 * r.toNat) ≠ 0xe08010#64 := by
              intro heq; have hto := congrArg BitVec.toNat heq; simp only [VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto
              have : r.toNat = 2 := by omega
              cases r <;> first | exact hr2 rfl | (simp [Reg.toNat] at this)
            rw [if_neg hne2, if_neg hr2, h4_mem, if_neg hnotz, h3_mem]
            rw [h2_inv.outM _ (Or.inr (by simp only [VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
            exact getMem_hybSgInit_vm_zero sk msg _ (by simp only [VM_REGS, VM_LO, VM_HI, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
      memH := fun a ha => by
        have hne1 : a ≠ 0xe08008#64 := by unfold SafeWord VM_LO VM_HI at ha; rintro rfl; simp at ha
        have hne2 : a ≠ 0xe08010#64 := by unfold SafeWord VM_LO VM_HI at ha; rintro rfl; simp at ha
        rw [h6_mem, if_neg hne1, if_neg hne2, h4_mem]
        by_cases hz : ∃ j < sgBlobWords, a = BitVec.ofNat 64 (VM_SG_DATA_BASE + 8 * (0 + j))
        · rw [if_pos hz]; obtain ⟨j, hj, rfl⟩ := hz
          simpa [Nat.zero_add] using (getMem_natSgBootInit_blob_zero sk msg j hj).symm
        · rw [if_neg hz, h3_mem]
          have hout : a.toNat < VM_LO ∨ 0xe01c38 ≤ a.toNat := by unfold SafeWord VM_LO VM_HI at ha; unfold VM_LO; omega
          rw [h2_inv.outM a hout]
          exact getMem_hybSgInit_vs_natSgBootInit sk msg a (fun j hj heq => hz ⟨j, hj, by simpa using heq⟩) }⟩

/-- Full hybrid sign boot: unpacks cold bytecode uops, runs cold `SG_mt_boot` inside the VM,
    exits via `VM_BOOT_EXIT` into `CODE_sg_start[128..130]`, and lands at `SG_PC_sg_start + 4#64`
    ready for the native sign body, in at most `2,500,000` steps/cycles. -/
theorem boot_run (sk : SecretKey) (msg : Message) :
    ∃ u k cyc, k ≤ 2500000 ∧ cyc ≤ 2500000 ∧ Steps hybridSignImage (hybSgInit sk msg) k cyc u ∧
      u.pc = SG_PC_sg_start + 4#64 ∧
      u.getReg .x2 = BitVec.ofNat 64 RO_R0 ∧
      u.getReg .x3 = 0x1000#64 ∧
      u.getReg .x4 = 0x1000000#64 ∧
      SgUopsAt u ∧
      SkSeedInMem u (skSeedOf sk) ∧
      SkPrfInMem u (skPrfOf sk) ∧
      MsgInMem u msg ∧
      (∀ i < 560, u.getMem (BitVec.ofNat 64 (0xffe7f0 + 8 * i)) = msWords.getD i 0) ∧
      (∀ i < 32, u.getMem (BitVec.ofNat 64 (0xffe4f0 + 8 * i)) = bytesToWordLE ((r0Bytes.drop (8 * i)).take 8)) ∧
      (∀ i < 32, u.getMem (BitVec.ofNat 64 (0xffe5f0 + 8 * i)) = bytesToWordLE ((r1Bytes.drop (8 * i)).take 8)) ∧
      (∀ i < 32, u.getMem (BitVec.ofNat 64 (0xffe6f0 + 8 * i)) = bytesToWordLE ((r14Bytes.drop (8 * i)).take 8)) ∧
      (∀ i < 32, u.getMem (BitVec.ofNat 64 (0xfff970 + 8 * i)) = bytesToWordLE ((mtBytes.drop (8 * i)).take 8)) ∧
      RodataAt u ∧
      (∀ a : Word, 80 ≤ a.toNat → a.toNat < RO_R0 → SafeWord a → u.getMem a = 0#64) := by
  obtain ⟨h1, k1, hk1, st1, hm1⟩ := boot_unpack sk msg
  set g0 := natSgBootInit sk msg
  -- Establish initial invariants of `g0` for `SignBoot.run`
  set d := RodInit.dataSt SG_DB sgData
  set s1 := d.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)
  set s2 := s1.writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)
  have gm : ∀ a, g0.getMem a = s2.getMem a := fun _ => rfl
  have m2 : ∀ a : Word, a.toNat < 48 ∨ 80 ≤ a.toNat → s2.getMem a = s1.getMem a := fun a h =>
    RodInit.load_ne _ 48 32 _ _ (RodInit.len_bytes msg) (by decide) h
  have m1 : ∀ a : Word, 32 ≤ a.toNat → s1.getMem a = d.getMem a := fun a h =>
    RodInit.load_ne _ 0 32 _ _ (RodInit.len_bytes sk) (by decide) (.inr h)
  have hi_eq : ∀ a : Word, 80 ≤ a.toNat → g0.getMem a = d.getMem a := fun a h =>
    (gm a).trans ((m2 a (.inr h)).trans (m1 a (by omega)))
  have ksk : ∀ i, 8 * i + 8 ≤ 32 → s1.getMem (BitVec.ofNat 64 (0 + 8 * i)) = sk.extractLsb' (64 * i) 64 :=
    RodInit.load_bytes _ 0 sk rfl (by decide)
  have hleb : SgGen.LebAt g0 := by
    have h1 : SgGen.LebAt (s2.setReg .x2 (BitVec.ofNat 64 SG_DB)) :=
      ((SgGen.LebAt.of_writeBytesAsWords initialMachine).writeBytesAsWords_below (BitVec.ofNat 64 0) (bytes sk)
        (by rw [RodInit.len_bytes sk]; decide)).writeBytesAsWords_below (BitVec.ofNat 64 48) (bytes msg)
        (by rw [RodInit.len_bytes msg]; decide) |>.setReg .x2 _
    exact h1.setReg .x1 0xfffd60#64
  have hz0 : ∀ a : Word, 80 ≤ a.toNat → a.toNat < SG_DB → g0.getMem a = 0#64 := fun a h1a h2a =>
    (hi_eq a h1a).trans (RodInit.data_zero SG_DB 662 _ _ SgGen.data_length (by decide) h2a)
  have hsd0 : SkSeedInMem g0 (skSeedOf sk) :=
    ⟨(gm _).trans ((m2 _ (.inl (by decide))).trans ((ksk 2 (by decide)).trans (RodInit.seed_lo sk))),
     (gm _).trans ((m2 _ (.inl (by decide))).trans ((ksk 3 (by decide)).trans (RodInit.seed_hi sk)))⟩
  have hpr0 : SkPrfInMem g0 (skPrfOf sk) :=
    ⟨(gm _).trans ((m2 _ (.inl (by decide))).trans ((ksk 0 (by decide)).trans (RodInit.prf_lo sk))),
     (gm _).trans ((m2 _ (.inl (by decide))).trans ((ksk 1 (by decide)).trans (RodInit.prf_hi sk)))⟩
  have hms0 : MsgInMem g0 msg := fun i hi => (gm _).trans (RodInit.load_bytes s1 48 msg rfl (by decide) i (by omega))
  have g0_sp : g0.getReg .x2 = 0xfffd60#64 := by
    unfold g0 natSgBootInit; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    exact MachineState.getReg_setReg_eq (by decide)
  have g0_s0 : g0.getReg .x8 = 0#64 := by
    unfold g0 natSgBootInit
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        getReg_writeBytesAsWords, getReg_writeBytesAsWords, RodInit.dataSt, getReg_writeBytesAsWords]
    rfl
  obtain ⟨g1, kb, cb, hkb, _, st_sb, gp1, g1_27, g1_4, g1_ms, g1_r0, g1_r1, g1_r14, g1_mt, g1_ro, g1_lo⟩ :=
    SignBoot.run g0 rfl g0_sp g0_s0 hleb (fun a ha hb => hz0 a (by omega) (by change a.toNat < 0xfffd60; omega))
  obtain ⟨h2, k2, c2, hk2, hc2, st2, hm2, _⟩ := emu_safeSteps_sg hm1 st_sb
  obtain ⟨h3, st3, h3_pc, _, _, _, h3_4, _, _, h3_s1, _, _, _, h3_mem⟩ :=
    step_enter_native_sg hm2 (gp1 ▸ (by decide : SG_PC_VM_BOOT_EXIT.toNat < SG_PC_COLD_BASE.toNat))
  rw [gp1] at h3_pc
  have hobl_ex : b_boot_exit.res.obligs h3 := by
    simp only [Result.obligs, b_boot_exit.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h3_s1]; decide
  have st4 := vmSgBlk b_boot_exit (by decide) h3 h3_pc hobl_ex
  set h4 := b_boot_exit.res.toState h3
  have h4_pc : h4.pc = SG_PC_sg_start + BitVec.ofNat 64 (4 * 128) := by
    simp only [h4, Result.toState_pc, b_boot_exit.res, E.eval]; decide
  have h4_s11 : h4.getReg .x27 = 0xffe7f0#64 := by
    change h3.getMem (h3.getReg .x9 + 216#64) = 0xffe7f0#64
    rw [h3_s1, h3_mem]
    have hr27 := hm2.regsH .x27
    rw [g1_27] at hr27; exact hr27
  have h4_4 : h4.getReg .x4 = 0x1000000#64 := h3_4.trans g1_4
  have st5 := symRun_sound b_sg_start_boot (CodeAt.sub codeAt_HYB_sg_start 128 3 (by decide)) h4 h4_pc trivial
  set u := b_sg_start_boot.res.toState h4
  have umem : ∀ a, u.getMem a = h2.getMem a := fun a => h3_mem a
  have usafe : ∀ a : Word, SafeWord a → u.getMem a = g1.getMem a := fun a ha => (umem a).trans (hm2.memH a ha)
  have uhi : ∀ n : Nat, VM_HI ≤ n → n < 2 ^ 24 → u.getMem (BitVec.ofNat 64 n) = g1.getMem (BitVec.ofNat 64 n) := fun n h1n h2n =>
    usafe _ (by unfold SafeWord VM_HI at *; rw [bv_ofNat_toNat_of_lt (by omega)]; right; omega)
  have ulo : ∀ n : Nat, n < 80 → u.getMem (BitVec.ofNat 64 n) = g0.getMem (BitVec.ofNat 64 n) := fun n hn => by
    rw [usafe _ (by unfold SafeWord VM_LO; rw [bv_ofNat_toNat_of_lt (by omega)]; left; omega),
        g1_lo _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; change n < 0xffe4f0; omega)]
  refine ⟨u, k1 + k2 + 14 + 2 + 3, k1 + c2 + 14 + 2 + 3, by omega, by omega,
    (((st1.trans st2).trans st3).trans st4).trans st5,
    by simp only [u, Result.toState_pc, b_sg_start_boot.res, E.eval]; decide,
    by change h4.getReg .x27 + 0xfffffffffffffd00#64 = _; rw [h4_s11]; decide,
    by simp only [u, Result.toState_getReg, RegFile.get, b_sg_start_boot.res, E.eval],
    h4_4,
    ⟨by rw [umem]; have h0 := hm2.regsH .x0; rw [show VM_REGS + BitVec.ofNat 64 (8 * Reg.x0.toNat) = 0xe08000#64 from rfl] at h0; exact h0,
     fun i hi => by
       rw [umem, show BitVec.ofNat 64 (0xe00000 + 8 * i) = VM_UOPS + BitVec.ofNat 64 (8 * i) from by
         have hlen : sgUops64.length = 903 := by rw [sgUops_len, coldSgCode_len]
         apply BitVec.eq_of_toNat_eq; simp only [VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
       rw [List.getD_eq_getElem _ _ hi]; exact hm2.uopsH i hi⟩,
    ⟨(ulo 16 (by decide)).trans hsd0.1, (ulo 24 (by decide)).trans hsd0.2⟩,
    ⟨(ulo 0 (by decide)).trans hpr0.1, (ulo 8 (by decide)).trans hpr0.2⟩,
    fun i hi => (ulo (48 + 8 * i) (by omega)).trans (hms0 i hi),
    fun i hi => (uhi (0xffe7f0 + 8 * i) (by unfold VM_HI; omega) (by omega)).trans (g1_ms i hi),
    fun i hi => (uhi (0xffe4f0 + 8 * i) (by unfold VM_HI; omega) (by omega)).trans (g1_r0 i hi),
    fun i hi => (uhi (0xffe5f0 + 8 * i) (by unfold VM_HI; omega) (by omega)).trans (g1_r1 i hi),
    fun i hi => (uhi (0xffe6f0 + 8 * i) (by unfold VM_HI; omega) (by omega)).trans (g1_r14 i hi),
    fun i hi => (uhi (0xfff970 + 8 * i) (by unfold VM_HI; omega) (by omega)).trans (g1_mt i hi),
    fun i hi => (uhi (RODATA_LO + 8 * i) (by unfold VM_HI RODATA_LO; omega) (by unfold RODATA_LO; omega)).trans (g1_ro i hi),
    fun a h1a h2a hsa => by rw [usafe a hsa, g1_lo a h2a]; exact hz0 a h1a (by change a.toNat < 0xffe4f0 at h2a; change a.toNat < 0xfffd60; omega)⟩

end ShrincsGolfCandidate.S2769.Machine.VmSgBoot
