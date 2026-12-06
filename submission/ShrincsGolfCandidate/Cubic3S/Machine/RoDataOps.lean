import ShrincsGolfCandidate.Cubic3S.Codebook
import ShrincsGolfCandidate.Cubic3S.Machine.Base
import ShrincsGolfCandidate.Cubic3S.Machine.StepMem

/-!
# `Cubic3S` `RODATA` Readers & `H_msg` / `H_wots` Subroutines (`RoDataOps.lean`)

1. Exact `RODATA` byte/halfword/word32/word64 accessors from `RoDataAt s`:
   - `CB_MID[0..39]` (`RODATA_BASE + 4*r`) ↔ `Codebook.decodeMidCw`
   - `CB_TERM[0..59]` (`RODATA_BASE + 160 + 4*r`) ↔ `Codebook.decodeTermCw`
   - `HT_PARAMS[0..3]` (`RODATA_BASE + 400 + 64*l`) ↔ `Params.ht*`
2. `checkHMsg_spec` (`check_hmsg`, `29` insns): `a0 = 1` iff `(decodeHMsg dig).isSome`.
3. `extractRanks_spec` (`extract_ranks`, `29` insns): populates `RANKS[0..16]` with
   `out.midRanks 0..15` and `out.termRank`.
4. `decodeWots_spec` (`decode_wots`, `61` insns): `a0 = 1` iff `decodeHWots l ans = some d`,
   populating `DIGITS[0..htL l - 1]` and `CTRS + 32 ← wotsStep1Idx l d`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Machine.RoDataOps

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Lib.Rv
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Codebook
open ShrincsGolfCandidate.Cubic3S.Machine.Images
open ShrincsGolfCandidate.Cubic3S.Machine.AutoLayout
open ShrincsGolfCandidate.Cubic3S.Machine.Base
open ShrincsGolfCandidate.Cubic3S.Machine.StepMem

/-! ============================================================================
    SECTION 1: `RoDataAt` Multi-Byte Accessors & Exact Table Lemmas
    ============================================================================ -/

def roByte (off : Nat) : BitVec 8 := roData.getD off 0#8
def roU16  (off : Nat) : BitVec 16 := roByte (off + 1) ++ roByte off
def roU32  (off : Nat) : BitVec 32 := roU16 (off + 2) ++ roU16 off
def roU64  (off : Nat) : BitVec 64 := roU32 (off + 4) ++ roU32 off

private theorem getLsbD_roU16 (off i : Nat) :
    (roU16 off).getLsbD i = if i < 8 then (roByte off).getLsbD i else (roByte (off + 1)).getLsbD (i - 8) := by
  unfold roU16; exact BitVec.getLsbD_append

private theorem getLsbD_roU32 (off i : Nat) :
    (roU32 off).getLsbD i = if i < 16 then (roU16 off).getLsbD i else (roU16 (off + 2)).getLsbD (i - 16) := by
  unfold roU32; exact BitVec.getLsbD_append

private theorem getLsbD_roU64 (off i : Nat) :
    (roU64 off).getLsbD i = if i < 32 then (roU32 off).getLsbD i else (roU32 (off + 4)).getLsbD (i - 32) := by
  unfold roU64; exact BitVec.getLsbD_append

theorem getByte_setPC (s : MachineState) (pc a : Word) :
    (s.setPC pc).getByte a = s.getByte a := by
  simp [MachineState.getByte, MachineState.getMem_setPC]

theorem bv_ofNat_toNat (w : Word) : BitVec.ofNat 64 w.toNat = w :=
  BitVec.eq_of_toNat_eq (by simp)

theorem roData_getByte {s : MachineState} (h : RoDataAt s) (off : Nat) (hoff : off < RODATA_LEN) :
    s.getByte (RODATA_BASE + BitVec.ofNat 64 off) = roByte off :=
  h off hoff

private theorem getByte_eq_extractByte_of_aligned (s : MachineState) (a : Word) (k : Nat)
    (hal : a.toNat % 8 = 0) (hk : k < 8) (hbound : a.toNat + 8 < 2 ^ 64) :
    s.getByte (a + BitVec.ofNat 64 k) = extractByte (s.getMem a) k := by
  have h := getByte_aligned_eq s a hal 0 k hk (by omega)
  have h1 : BitVec.ofNat 64 (a.toNat + (8 * 0 + k)) = a + BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [← h1, h, show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]

theorem roData_getMem {s : MachineState} (h : RoDataAt s) (off : Nat)
    (hal : off % 8 = 0) (hlt : off + 8 ≤ RODATA_LEN) :
    s.getMem (RODATA_BASE + BitVec.ofNat 64 off) = roU64 off := by
  set a := RODATA_BASE + BitVec.ofNat 64 off
  have ha_toNat : a.toNat = RODATA_LO + off := roData_addr_toNat off (by unfold RODATA_LEN at *; omega)
  have ha_al : a.toNat % 8 = 0 := by rw [ha_toNat, RODATA_LO]; omega
  have ha_bd : a.toNat + 8 < 2 ^ 64 := by rw [ha_toNat, RODATA_LO, RODATA_LEN] at *; omega
  have hbyte : ∀ k < 8, extractByte (s.getMem a) k = roByte (off + k) := by
    intro k hk
    rw [← getByte_eq_extractByte_of_aligned s a k ha_al hk ha_bd]
    have haddr : a + BitVec.ofNat 64 k = RODATA_BASE + BitVec.ofNat 64 (off + k) := by
      simp only [a, BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      unfold RODATA_LEN at hlt; omega
    rw [haddr]
    exact h (off + k) (by omega)
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) (hbyte (i / 8) (by omega))
  rw [extractByte_getLsbD] at hb
  have hlt8 : i % 8 < 8 := Nat.mod_lt i (by decide)
  have hdiv : i / 8 * 8 + i % 8 = i := by omega
  simp only [hlt8, decide_true, Bool.true_and, hdiv] at hb
  rw [hb]
  by_cases h32 : i < 32
  · by_cases h16 : i < 16
    · by_cases h8 : i < 8
      · simp only [getLsbD_roU64, getLsbD_roU32, getLsbD_roU16, h32, h16, h8, ↓reduceIte,
          show i / 8 = 0 by omega, show i % 8 = i by omega, Nat.add_zero]
      · simp only [getLsbD_roU64, getLsbD_roU32, getLsbD_roU16, h32, h16, h8, ↓reduceIte,
          show i / 8 = 1 by omega, show i % 8 = i - 8 by omega]
    · by_cases h24 : i < 24
      · simp only [getLsbD_roU64, getLsbD_roU32, getLsbD_roU16, h32, h16, ↓reduceIte,
          show i - 16 < 8 by omega, show i / 8 = 2 by omega, show i % 8 = i - 16 by omega]
      · simp only [getLsbD_roU64, getLsbD_roU32, getLsbD_roU16, h32, h16, ↓reduceIte,
          show ¬(i - 16 < 8) by omega, show i / 8 = 3 by omega, show i % 8 = i - 16 - 8 by omega,
          show off + 2 + 1 = off + 3 by omega]
  · by_cases h48 : i < 48
    · by_cases h40 : i < 40
      · simp only [getLsbD_roU64, getLsbD_roU32, getLsbD_roU16, h32, ↓reduceIte,
          show i - 32 < 16 by omega, show i - 32 < 8 by omega, show i / 8 = 4 by omega, show i % 8 = i - 32 by omega]
      · simp only [getLsbD_roU64, getLsbD_roU32, getLsbD_roU16, h32, ↓reduceIte,
          show i - 32 < 16 by omega, show ¬(i - 32 < 8) by omega, show i / 8 = 5 by omega,
          show i % 8 = i - 32 - 8 by omega, show off + 4 + 1 = off + 5 by omega]
    · by_cases h56 : i < 56
      · simp only [getLsbD_roU64, getLsbD_roU32, getLsbD_roU16, h32, ↓reduceIte,
          show ¬(i - 32 < 16) by omega, show i - 32 - 16 < 8 by omega, show i / 8 = 6 by omega,
          show i % 8 = i - 32 - 16 by omega, show off + 4 + 2 = off + 6 by omega]
      · simp only [getLsbD_roU64, getLsbD_roU32, getLsbD_roU16, h32, ↓reduceIte,
          show ¬(i - 32 < 16) by omega, show ¬(i - 32 - 16 < 8) by omega, show i / 8 = 7 by omega,
          show i % 8 = i - 32 - 16 - 8 by omega, show off + 4 + 2 + 1 = off + 7 by omega]

theorem roData_getWord32 {s : MachineState} (h : RoDataAt s) (off : Nat)
    (hal : off % 4 = 0) (hlt : off + 4 ≤ RODATA_LEN) :
    s.getWord32 (RODATA_BASE + BitVec.ofNat 64 off) = roU32 off := by
  set a := RODATA_BASE + BitVec.ofNat 64 off
  have ha_toNat : a.toNat = RODATA_LO + off := roData_addr_toNat off (by omega)
  set off8 := (off / 8) * 8
  have hoff8_al : off8 % 8 = 0 := by omega
  have hoff8_lt : off8 + 8 ≤ RODATA_LEN := by unfold RODATA_LEN at *; omega
  have hmem := roData_getMem h off8 hoff8_al hoff8_lt
  have halign : alignToDword a = RODATA_BASE + BitVec.ofNat 64 off8 := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, ha_toNat, roData_addr_toNat off8 (by unfold RODATA_LEN at *; omega)]
    unfold RODATA_LO; omega
  unfold MachineState.getWord32
  rw [halign, hmem, byteOffset_eq, ha_toNat]
  have hcase : off = off8 ∨ off = off8 + 4 := by omega
  rcases hcase with h0 | h0
  · rw [h0]
    have hbo : (RODATA_LO + off8) % 8 / 4 = 0 := by unfold RODATA_LO; omega
    rw [hbo]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [extractWord32_getLsbD]; simp only [hi, decide_true, Bool.true_and, Nat.zero_mul, Nat.zero_add, getLsbD_roU64, ↓reduceIte]
  · rw [h0]
    have hbo : (RODATA_LO + (off8 + 4)) % 8 / 4 = 1 := by unfold RODATA_LO; omega
    rw [hbo]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [extractWord32_getLsbD]
    simp only [hi, decide_true, Bool.true_and, Nat.one_mul, getLsbD_roU64, show ¬ (32 + i < 32) by omega,
      ↓reduceIte, show 32 + i - 32 = i by omega]

theorem roData_getHalfword {s : MachineState} (h : RoDataAt s) (off : Nat)
    (hal : off % 2 = 0) (hlt : off + 2 ≤ RODATA_LEN) :
    s.getHalfword (RODATA_BASE + BitVec.ofNat 64 off) = roU16 off := by
  set a := RODATA_BASE + BitVec.ofNat 64 off
  have ha_toNat : a.toNat = RODATA_LO + off := roData_addr_toNat off (by omega)
  set off8 := (off / 8) * 8
  have hoff8_al : off8 % 8 = 0 := by omega
  have hoff8_lt : off8 + 8 ≤ RODATA_LEN := by unfold RODATA_LEN at *; omega
  have hmem := roData_getMem h off8 hoff8_al hoff8_lt
  have halign : alignToDword a = RODATA_BASE + BitVec.ofNat 64 off8 := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, ha_toNat, roData_addr_toNat off8 (by unfold RODATA_LEN at *; omega)]
    unfold RODATA_LO; omega
  unfold MachineState.getHalfword
  rw [halign, hmem, byteOffset_eq, ha_toNat]
  have hcase : off = off8 ∨ off = off8 + 2 ∨ off = off8 + 4 ∨ off = off8 + 6 := by omega
  rcases hcase with h0 | h0 | h0 | h0
  · rw [h0]
    have hbo : (RODATA_LO + off8) % 8 / 2 = 0 := by unfold RODATA_LO; omega
    rw [hbo]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [extractHalfword_getLsbD]
    simp only [hi, decide_true, Bool.true_and, Nat.zero_mul, Nat.zero_add, getLsbD_roU64, getLsbD_roU32,
      show i < 32 by omega, ↓reduceIte]
  · rw [h0]
    have hbo : (RODATA_LO + (off8 + 2)) % 8 / 2 = 1 := by unfold RODATA_LO; omega
    rw [hbo]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [extractHalfword_getLsbD]
    simp only [hi, decide_true, Bool.true_and, Nat.one_mul, getLsbD_roU64, getLsbD_roU32,
      show 16 + i < 32 by omega, show ¬(16 + i < 16) by omega, ↓reduceIte, show 16 + i - 16 = i by omega]
  · rw [h0]
    have hbo : (RODATA_LO + (off8 + 4)) % 8 / 2 = 2 := by unfold RODATA_LO; omega
    rw [hbo]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [extractHalfword_getLsbD]
    simp only [hi, decide_true, Bool.true_and, show 2 * 16 = 32 from rfl, getLsbD_roU64, getLsbD_roU32,
      show ¬(32 + i < 32) by omega, show 32 + i - 32 = i by omega, ↓reduceIte]
  · rw [h0]
    have hbo : (RODATA_LO + (off8 + 6)) % 8 / 2 = 3 := by unfold RODATA_LO; omega
    rw [hbo]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [extractHalfword_getLsbD]
    simp only [hi, decide_true, Bool.true_and, show 3 * 16 = 48 from rfl, getLsbD_roU64, getLsbD_roU32,
      show ¬(48 + i < 32) by omega, show 48 + i - 32 = 16 + i by omega, show ¬(16 + i < 16) by omega,
      show 16 + i - 16 = i by omega, show off8 + 4 + 2 = off8 + 6 by omega, ↓reduceIte]

/-! ### Exact Table Content Verification (kernel `decide`) -/

def packCw3 (c : Cw3) : BitVec 32 :=
  BitVec.ofNat 32 (c 0 + c 1 * 2 ^ 8 + c 2 * 2 ^ 16)

set_option maxRecDepth 200000 in
theorem roU32_cbMid (r : Fin N_MID) :
    roU32 (4 * r.val) = packCw3 (decodeMidCw r) := by
  fin_cases r <;> decide

set_option maxRecDepth 200000 in
theorem roU32_cbTerm (r : Fin N_TERM) :
    roU32 (160 + 4 * r.val) = packCw3 (decodeTermCw r) := by
  fin_cases r <;> decide

set_option maxRecDepth 200000 in
theorem ro_htParams (l : Fin 4) :
    roU64 (400 + 64 * l.val + 0x00) = BitVec.ofNat 64 (htWordMax l.val 0) ∧
    roU64 (400 + 64 * l.val + 0x08) = BitVec.ofNat 64 (htWordMax l.val 1) ∧
    roU64 (400 + 64 * l.val + 0x10) = BitVec.ofNat 64 (htWordMax l.val 2) ∧
    roU64 (400 + 64 * l.val + 0x18) = BitVec.ofNat 64 (htTHit l.val) ∧
    roU64 (400 + 64 * l.val + 0x20) = BitVec.ofNat 64 (htMaxCtr l.val) ∧
    roU16 (400 + 64 * l.val + 0x28) = BitVec.ofNat 16 (htHeight l.val) ∧
    roU16 (400 + 64 * l.val + 0x2A) = BitVec.ofNat 16 (htN l.val) ∧
    roByte (400 + 64 * l.val + 0x2C) = BitVec.ofNat 8 (htL l.val) ∧
    roByte (400 + 64 * l.val + 0x2D) = BitVec.ofNat 8 (htWLo l.val) ∧
    roByte (400 + 64 * l.val + 0x2E) = BitVec.ofNat 8 (htLHi l.val) ∧
    roByte (400 + 64 * l.val + 0x2F) = BitVec.ofNat 8 l.val ∧
    roU16 (400 + 64 * l.val + 0x30) = BitVec.ofNat 16 (htV l.val) ∧
    roU16 (400 + 64 * l.val + 0x32) = BitVec.ofNat 16 (NARR_HT_OTH_BASE l.val) ∧
    roU16 (400 + 64 * l.val + 0x34) = BitVec.ofNat 16 (NARR_HT_AUTH_BASE l.val) ∧
    roByte (400 + 64 * l.val + 0x36) = BitVec.ofNat 8 (htCnt0 l.val) ∧
    roByte (400 + 64 * l.val + 0x37) = BitVec.ofNat 8 (htCnt1 l.val) ∧
    roByte (400 + 64 * l.val + 0x38) = BitVec.ofNat 8 (htCnt2 l.val) := by
  fin_cases l <;> decide

/-! ============================================================================
    SECTION 2: `check_hmsg` (`29` insns) ↔ `(decodeHMsg dig).isSome`
    ============================================================================ -/

def DigAt (s : MachineState) (dig : BitVec 256) : Prop :=
  s.getMem ADDR_DIG = ansWord dig 0 ∧
  s.getMem (ADDR_DIG + 8#64) = ansWord dig 1 ∧
  s.getMem (ADDR_DIG + 16#64) = ansWord dig 2 ∧
  s.getMem (ADDR_DIG + 24#64) = ansWord dig 3

private def chmBlk0  : List (BitVec 32) := (checkHMsgCode.drop 0).take 6
private def chmBlk1  : List (BitVec 32) := (checkHMsgCode.drop 6).take 9
private def chmBlk2  : List (BitVec 32) := (checkHMsgCode.drop 15).take 4
private def chmBlk3  : List (BitVec 32) := (checkHMsgCode.drop 19).take 6
private def chmBlkOk : List (BitVec 32) := (checkHMsgCode.drop 25).take 1
private def chmBlkNo : List (BitVec 32) := (checkHMsgCode.drop 27).take 1

shrincs_block chmSym0  := symRun {} chmBlk0  0x1000#64 10
shrincs_block chmSym1  := symRun {} chmBlk1  0x1000#64 14
shrincs_block chmSym2  := symRun {} chmBlk2  0x1000#64 8
shrincs_block chmSym3  := symRun {} chmBlk3  0x1000#64 10
shrincs_block chmSymOk := symRun {} chmBlkOk 0x1000#64 4
shrincs_block chmSymNo := symRun {} chmBlkNo 0x1000#64 4

private theorem chmIndep0  : allPcIndep chmBlk0  = true := rfl
private theorem chmIndep1  : allPcIndep chmBlk1  = true := rfl
private theorem chmIndep2  : allPcIndep chmBlk2  = true := rfl
private theorem chmIndep3  : allPcIndep chmBlk3  = true := rfl
private theorem chmIndepOk : allPcIndep chmBlkOk = true := rfl
private theorem chmIndepNo : allPcIndep chmBlkNo = true := rfl

def checkHMsgClob : List Reg := [.x5, .x6, .x7, .x10, .x28]
private theorem chmPres0  : regFilePreserved checkHMsgClob chmSym0.res.st.regs  = true := rfl
private theorem chmPres1  : regFilePreserved checkHMsgClob chmSym1.res.st.regs  = true := rfl
private theorem chmPres2  : regFilePreserved checkHMsgClob chmSym2.res.st.regs  = true := rfl
private theorem chmPres3  : regFilePreserved checkHMsgClob chmSym3.res.st.regs  = true := rfl
private theorem chmPresOk : regFilePreserved checkHMsgClob chmSymOk.res.st.regs = true := rfl
private theorem chmPresNo : regFilePreserved checkHMsgClob chmSymNo.res.st.regs = true := rfl

private theorem chmMem0  : chmSym0.res.st.mem  = [] := rfl
private theorem chmMem1  : chmSym1.res.st.mem  = [] := rfl
private theorem chmMem2  : chmSym2.res.st.mem  = [] := rfl
private theorem chmMem3  : chmSym3.res.st.mem  = [] := rfl
private theorem chmMemOk : chmSymOk.res.st.mem = [] := rfl
private theorem chmMemNo : chmSymNo.res.st.mem = [] := rfl

private theorem gate_expr_toNat (w0 w1 : Word) :
    (((w0 <<< 37) >>> 37) ||| ((w1 >>> 53) <<< 27)).toNat =
      (w0.toNat % 2 ^ 27) + (w1.toNat / 2 ^ 53) * 2 ^ 27 := by
  have hlo : ((w0 <<< 37) >>> 37).toNat = w0.toNat % 2 ^ 27 := bv_shl_shr_toNat w0 37 (by decide)
  rw [bv_or_shl_toNat _ _ 27 (by decide) (by rw [hlo]; exact Nat.mod_lt _ (by decide)), hlo]
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hw1 := w1.isLt
  rw [Nat.mod_eq_of_lt (by omega : w1.toNat / 2 ^ 53 < 2 ^ 37)]

theorem checkHMsg_spec {image : Image} {base : Word}
    (hcode : CodeAt image base checkHMsgCode) (s : MachineState) (hpc : s.pc = base)
    (dig : BitVec 256) (hdig : DigAt s dig) :
    ∃ t : MachineState, ∃ k,
      k ≤ 27 ∧
      Steps image s k k t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (if (decodeHMsg dig).isSome then 1#64 else 0#64) ∧
      RegsPreserved checkHMsgClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  set w0 := ansWord dig 0
  set w1 := ansWord dig 1
  set w2 := ansWord dig 2
  set w3 := ansWord dig 3
  -- Helper for returning from chm_fail (idx 27)
  have hfail : ∀ (u : MachineState) (ku : Nat),
      ku ≤ 25 →
      Steps image s ku ku u →
      u.pc = base + BitVec.ofNat 64 (4 * 27) →
      RegsPreserved checkHMsgClob s u →
      (∀ a, u.getMem a = s.getMem a) →
      (decodeHMsg dig).isSome = false →
      ∃ t : MachineState, ∃ k, k ≤ 27 ∧ Steps image s k k t ∧
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = (if (decodeHMsg dig).isSome then 1#64 else 0#64) ∧
        RegsPreserved checkHMsgClob s t ∧ (∀ a, t.getMem a = s.getMem a) := by
    intro u ku hku hstu hupc hregsu hmemu hnone
    have hsubNo : CodeAt image (base + BitVec.ofNat 64 (4 * 27)) chmBlkNo :=
      CodeAt.sub hcode 27 1 (by decide)
    have hstNo := symRun_reloc chmSymNo chmIndepNo hsubNo u hupc (by simp [Result.obligs, chmSymNo.res, Oblig.all])
    set v := chmSymNo.res.st.toState u (chmSymNo.res.pc.eval u + (base + BitVec.ofNat 64 (4 * 27) - 0x1000#64)) with hv
    have hvpc : v.pc = base + BitVec.ofNat 64 (4 * 28) := by
      simp only [hv, SymState.toState_pc, chmSymNo.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 27)) (BitVec.ofNat 64 (4 * 1))
    have hret := Steps.of_ret hcode 28 rfl v hvpc
    have hregsNo := SymState.regsPreserved chmPresNo u (chmSymNo.res.pc.eval u + (base + BitVec.ofNat 64 (4 * 27) - 0x1000#64))
    have hregsAll := hregsu.trans hregsNo (fun _ h => h) (fun _ h => h)
    refine ⟨_, ku + 2, by omega,
      Steps.of_eq ((hstu.trans hstNo).trans hret) (by change ku + 1 + 1 = _; omega) (by change ku + 1 + 1 = _; omega),
      ?_, ?_, ?_, ?_⟩
    · change v.getReg .x1 &&& ~~~1#64 = _; rw [hregsAll .x1 (by decide)]
    · rw [hnone]; simp [MachineState.getReg_setPC, hv, chmSymNo.res, RegFile.get, E.eval]
    · intro r hr; rw [MachineState.getReg_setPC]; exact hregsAll r hr
    · intro a; rw [MachineState.getMem_setPC]; exact (SymState.memEq_of_nil chmMemNo u _ a).trans (hmemu a)
  -- Block 0: check w0 >>> 55 < 480
  have hsub0 : CodeAt image base chmBlk0 := by
    have := CodeAt.sub hcode 0 6 (by decide); simpa [chmBlk0] using this
  have hst0 := symRun_reloc chmSym0 chmIndep0 hsub0 s hpc (by simp [Result.obligs, chmSym0.res, Oblig.all])
  set s1 := chmSym0.res.st.toState s (chmSym0.res.pc.eval s + (base - 0x1000#64)) with hs1
  have hregs0 : RegsPreserved checkHMsgClob s s1 := SymState.regsPreserved chmPres0 s _
  have hmem0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil chmMem0 s _
  have hs1_5 : s1.getReg .x5 = ADDR_DIG := by simp [hs1, chmSym0.res, RegFile.get, E.eval, ADDR_DIG]
  have hs1_6 : s1.getReg .x6 = w0 := by
    simp only [hs1, SymState.toState_getReg, chmSym0.res, RegFile.get, E.eval, Addr.eval,
      show (0x1240#64 : Word) = ADDR_DIG from rfl, hdig.1]; rfl
  have hpos_iff : (w0 >>> 55).toNat < 480 ↔ w0.toNat / 2 ^ 27 < HT_INST := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, posNat_lt_htInst_iff]; rfl
  by_cases hc0 : w0.toNat / 2 ^ 27 < HT_INST
  · have hbr0 : (w0 >>> 55).toNat < 480 := hpos_iff.mpr hc0
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 6) := by
      simp only [hs1, SymState.toState_pc, chmSym0.res, E.eval, CmpOp.eval, Addr.eval, BinOp.eval,
        show (0x1240#64 : Word) = ADDR_DIG from rfl, hdig.1, show (55#64 : Word).toNat % 64 = 55 from rfl]
      have hcmp : (!BitVec.ult (w0 >>> 55) 480#64) = false := by
        simp only [BitVec.ult, show (480#64 : Word).toNat = 480 from rfl, Bool.not_eq_false', decide_eq_true_eq]; omega
      rw [hcmp]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc0 base (BitVec.ofNat 64 (4 * 6))
    -- Block 1: check gate < T_GATE
    have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 6)) chmBlk1 :=
      CodeAt.sub hcode 6 9 (by decide)
    have hobl1 : chmSym1.res.obligs s1 := by
      simp only [Result.obligs, chmSym1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs1_5]
      exact accessValid_of_nat _ 8 (by simp [ADDR_DIG, MEMORY_BYTES]) (by decide)
    have hst1 := symRun_reloc chmSym1 chmIndep1 hsub1 s1 hs1pc hobl1
    set s2 := chmSym1.res.st.toState s1 (chmSym1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 6) - 0x1000#64)) with hs2
    have hregs1 : RegsPreserved checkHMsgClob s s2 := hregs0.trans (SymState.regsPreserved chmPres1 s1 _) (fun _ h => h) (fun _ h => h)
    have hmem1 : ∀ a, s2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil chmMem1 s1 _ a).trans (hmem0 a)
    have hs2_5 : s2.getReg .x5 = ADDR_DIG := by simp [hs2, chmSym1.res, RegFile.get, E.eval, hs1_5]
    by_cases hc1 : (w0.toNat % 2 ^ 27) + (w1.toNat / 2 ^ 53) * 2 ^ 27 < T_GATE
    · have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 15) := by
        simp only [hs2, SymState.toState_pc, chmSym1.res, E.eval, CmpOp.eval, Addr.eval,
          BinOp.eval, hs1_5, hs1_6, hmem0, hdig.2.1,
          show (37#64 : Word).toNat % 64 = 37 from rfl,
          show (53#64 : Word).toNat % 64 = 53 from rfl,
          show (27#64 : Word).toNat % 64 = 27 from rfl]
        have hcmp : (!BitVec.ult (((w0 <<< 37) >>> 37) ||| ((w1 >>> 53) <<< 27)) 0x444474#64) = false := by
          simp only [BitVec.ult, gate_expr_toNat, show (0x444474#64 : Word).toNat = T_GATE from rfl,
            Bool.not_eq_false', decide_eq_true_eq]; omega
        rw [hcmp]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 6)) (BitVec.ofNat 64 (4 * 9))
      -- Block 2: check w2 < LIM2_HMSG
      have hsub2 : CodeAt image (base + BitVec.ofNat 64 (4 * 15)) chmBlk2 :=
        CodeAt.sub hcode 15 4 (by decide)
      have hobl2 : chmSym2.res.obligs s2 := by
        simp only [Result.obligs, chmSym2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs2_5]
        exact accessValid_of_nat _ 8 (by simp [ADDR_DIG, MEMORY_BYTES]) (by decide)
      have hst2 := symRun_reloc chmSym2 chmIndep2 hsub2 s2 hs2pc hobl2
      set s3 := chmSym2.res.st.toState s2 (chmSym2.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 15) - 0x1000#64)) with hs3
      have hregs2 : RegsPreserved checkHMsgClob s s3 := hregs1.trans (SymState.regsPreserved chmPres2 s2 _) (fun _ h => h) (fun _ h => h)
      have hmem2 : ∀ a, s3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil chmMem2 s2 _ a).trans (hmem1 a)
      have hs3_5 : s3.getReg .x5 = ADDR_DIG := by simp [hs3, chmSym2.res, RegFile.get, E.eval, hs2_5]
      by_cases hc2 : w2.toNat < LIM2_HMSG
      · have hs3pc : s3.pc = base + BitVec.ofNat 64 (4 * 19) := by
          simp only [hs3, SymState.toState_pc, chmSym2.res, E.eval, CmpOp.eval, Addr.eval,
            BinOp.eval, hs2_5, hmem1, hdig.2.2.1, show (12#64 : Word).toNat % 64 = 12 from rfl]
          have hcmp : (!BitVec.ult w2 18446739046400000000#64) = false := by
            simp only [BitVec.ult, show (18446739046400000000#64 : Word).toNat = LIM2_HMSG from rfl,
              Bool.not_eq_false', decide_eq_true_eq]; omega
          rw [hcmp]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 15)) (BitVec.ofNat 64 (4 * 4))
        -- Block 3: check w3 < LIM3_HMSG
        have hsub3 : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) chmBlk3 :=
          CodeAt.sub hcode 19 6 (by decide)
        have hobl3 : chmSym3.res.obligs s3 := by
          simp only [Result.obligs, chmSym3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3_5]
          exact accessValid_of_nat _ 8 (by simp [ADDR_DIG, MEMORY_BYTES]) (by decide)
        have hst3 := symRun_reloc chmSym3 chmIndep3 hsub3 s3 hs3pc hobl3
        set s4 := chmSym3.res.st.toState s3 (chmSym3.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 19) - 0x1000#64)) with hs4
        have hregs3 : RegsPreserved checkHMsgClob s s4 := hregs2.trans (SymState.regsPreserved chmPres3 s3 _) (fun _ h => h) (fun _ h => h)
        have hmem3 : ∀ a, s4.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil chmMem3 s3 _ a).trans (hmem2 a)
        by_cases hc3 : w3.toNat < LIM3_HMSG
        · have hs4pc : s4.pc = base + BitVec.ofNat 64 (4 * 25) := by
            simp only [hs4, SymState.toState_pc, chmSym3.res, E.eval, CmpOp.eval, Addr.eval,
              BinOp.eval, hs3_5, hmem2, hdig.2.2.2, show (12#64 : Word).toNat % 64 = 12 from rfl]
            have hcmp : (!BitVec.ult w3 18446548992000000000#64) = false := by
              simp only [BitVec.ult, show (18446548992000000000#64 : Word).toNat = LIM3_HMSG from rfl,
                Bool.not_eq_false', decide_eq_true_eq]; omega
            rw [hcmp]; simp only [Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 19)) (BitVec.ofNat 64 (4 * 6))
          have hsubOk : CodeAt image (base + BitVec.ofNat 64 (4 * 25)) chmBlkOk :=
            CodeAt.sub hcode 25 1 (by decide)
          have hstOk := symRun_reloc chmSymOk chmIndepOk hsubOk s4 hs4pc
            (by simp [Result.obligs, chmSymOk.res, Oblig.all])
          set s5 := chmSymOk.res.st.toState s4 (chmSymOk.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 25) - 0x1000#64)) with hs5
          have hs5pc : s5.pc = base + BitVec.ofNat 64 (4 * 26) := by
            simp only [hs5, SymState.toState_pc, chmSymOk.res, E.eval]
            exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 25)) (BitVec.ofNat 64 (4 * 1))
          have hret := Steps.of_ret hcode 26 rfl s5 hs5pc
          have hregsAll : RegsPreserved checkHMsgClob s s5 := hregs3.trans (SymState.regsPreserved chmPresOk s4 _) (fun _ h => h) (fun _ h => h)
          have hsome : (decodeHMsg dig).isSome = true := by
            unfold decodeHMsg decodeHMsgWords; simp [w0, w1, w2, w3, hc2, hc3]; exact ⟨hc0, hc1⟩
          refine ⟨_, 27, le_rfl,
            Steps.of_eq (((((hst0.trans hst1).trans hst2).trans hst3).trans hstOk).trans hret)
              (by rfl) (by rfl),
            ?_, ?_, ?_, ?_⟩
          · change s5.getReg .x1 &&& ~~~1#64 = _; rw [hregsAll .x1 (by decide)]
          · rw [hsome]; simp [MachineState.getReg_setPC, hs5, chmSymOk.res, RegFile.get, E.eval]
          · intro r hr; rw [MachineState.getReg_setPC]; exact hregsAll r hr
          · intro a; rw [MachineState.getMem_setPC]; exact (SymState.memEq_of_nil chmMemOk s4 _ a).trans (hmem3 a)
        · have hs4pc : s4.pc = base + BitVec.ofNat 64 (4 * 27) := by
            simp only [hs4, SymState.toState_pc, chmSym3.res, E.eval, CmpOp.eval, Addr.eval,
              BinOp.eval, hs3_5, hmem2, hdig.2.2.2, show (12#64 : Word).toNat % 64 = 12 from rfl]
            have hcmp : (!BitVec.ult w3 18446548992000000000#64) = true := by
              simp only [BitVec.ult, show (18446548992000000000#64 : Word).toNat = LIM3_HMSG from rfl,
                Bool.not_eq_true', decide_eq_false_iff_not]; omega
            rw [hcmp]; simp only [↓reduceIte]
            exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 19)) (BitVec.ofNat 64 (4 * 8))
          exact hfail s4 25 (by decide) (((hst0.trans hst1).trans hst2).trans hst3) hs4pc hregs3 hmem3
            (by unfold decodeHMsg decodeHMsgWords; simp [w0, w1, w2, w3, hc3])
      · have hs3pc : s3.pc = base + BitVec.ofNat 64 (4 * 27) := by
          simp only [hs3, SymState.toState_pc, chmSym2.res, E.eval, CmpOp.eval, Addr.eval,
            BinOp.eval, hs2_5, hmem1, hdig.2.2.1, show (12#64 : Word).toNat % 64 = 12 from rfl]
          have hcmp : (!BitVec.ult w2 18446739046400000000#64) = true := by
            simp only [BitVec.ult, show (18446739046400000000#64 : Word).toNat = LIM2_HMSG from rfl,
              Bool.not_eq_true', decide_eq_false_iff_not]; omega
          rw [hcmp]; simp only [↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 15)) (BitVec.ofNat 64 (4 * 12))
        exact hfail s3 19 (by decide) ((hst0.trans hst1).trans hst2) hs3pc hregs2 hmem2
          (by unfold decodeHMsg decodeHMsgWords; simp [w0, w1, w2, hc2])
    · have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 27) := by
        simp only [hs2, SymState.toState_pc, chmSym1.res, E.eval, CmpOp.eval, Addr.eval,
          BinOp.eval, hs1_5, hs1_6, hmem0, hdig.2.1,
          show (37#64 : Word).toNat % 64 = 37 from rfl,
          show (53#64 : Word).toNat % 64 = 53 from rfl,
          show (27#64 : Word).toNat % 64 = 27 from rfl]
        have hcmp : (!BitVec.ult (((w0 <<< 37) >>> 37) ||| ((w1 >>> 53) <<< 27)) 0x444474#64) = true := by
          simp only [BitVec.ult, gate_expr_toNat, show (0x444474#64 : Word).toNat = T_GATE from rfl,
            Bool.not_eq_true', decide_eq_false_iff_not]; omega
        rw [hcmp]; simp only [↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 6)) (BitVec.ofNat 64 (4 * 21))
      exact hfail s2 15 (by decide) (hst0.trans hst1) hs2pc hregs1 hmem1
        (by unfold decodeHMsg decodeHMsgWords; simp [w0, w1]; intro _ h; exact absurd h hc1)
  · have hbr0 : 480 ≤ (w0 >>> 55).toNat := by have := hpos_iff.not.mpr hc0; omega
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 27) := by
      simp only [hs1, SymState.toState_pc, chmSym0.res, E.eval, CmpOp.eval, Addr.eval, BinOp.eval,
        show (0x1240#64 : Word) = ADDR_DIG from rfl, hdig.1, show (55#64 : Word).toNat % 64 = 55 from rfl]
      have hcmp : (!BitVec.ult (w0 >>> 55) 480#64) = true := by
        simp only [BitVec.ult, show (480#64 : Word).toNat = 480 from rfl, Bool.not_eq_true', decide_eq_false_iff_not]; omega
      rw [hcmp]; simp only [↓reduceIte]
      exact bv_reloc_pc0 base (BitVec.ofNat 64 (4 * 27))
    exact hfail s1 6 (by decide) hst0 hs1pc hregs0 hmem0
      (by unfold decodeHMsg decodeHMsgWords; dsimp only; rw [dif_neg (by intro ⟨h, _⟩; exact hc0 h)]; rfl)

/-! ============================================================================
    SECTION 3: `extract_ranks` (`29` insns) ↔ `HMsgOut.{midRanks, termRank}`
    ============================================================================ -/

def RanksAt (s : MachineState) (out : HMsgOut) : Prop :=
  (∀ i : Fin 16, s.getByte (ADDR_RANKS + BitVec.ofNat 64 i.val) = BitVec.ofNat 8 (out.midRanks i).val) ∧
  s.getByte (ADDR_RANKS + 16#64) = BitVec.ofNat 8 out.termRank.val

private theorem mod_pow40_digit (x j : Nat) (hj : j < 8) :
    ((x % 40 ^ 8) / 40 ^ (7 - j)) % 40 = (x / 40 ^ (7 - j)) % 40 := by
  have hfac : 40 ^ 8 = 40 ^ (7 - j) * (40 * 40 ^ j) := by
    rw [← Nat.mul_assoc, ← Nat.pow_succ, ← Nat.pow_add, show 7 - j + 1 + j = 8 by omega]
  have hpos : 0 < 40 ^ (7 - j) := Nat.pow_pos (by decide)
  have h1 : x = x % 40 ^ 8 + 40 ^ (7 - j) * ((40 * 40 ^ j) * (x / 40 ^ 8)) := by
    calc x = x % 40 ^ 8 + 40 ^ 8 * (x / 40 ^ 8) := (Nat.mod_add_div x (40 ^ 8)).symm
      _ = x % 40 ^ 8 + 40 ^ (7 - j) * ((40 * 40 ^ j) * (x / 40 ^ 8)) := by rw [hfac, Nat.mul_assoc]
  conv_rhs => rw [h1, Nat.add_mul_div_left _ _ hpos, Nat.mul_assoc, Nat.add_mul_mod_self_left]

private theorem mod_r3_term (x : Nat) : (x % R3_HMSG) % 60 = x % 60 := by
  have hfac : R3_HMSG = 60 * 40 ^ 8 := by decide
  rw [hfac, Nat.mod_mul_right_mod]

private theorem mod_r3_mid (x j : Nat) (hj : j < 8) :
    ((x % R3_HMSG) / 60 / 40 ^ (7 - j)) % 40 = ((x / 60) / 40 ^ (7 - j)) % 40 := by
  have hfac : R3_HMSG = 60 * 40 ^ 8 := by decide
  rw [hfac, Nat.mod_mul_right_div_self]
  exact mod_pow40_digit (x / 60) j hj

private def erBlk0   : List (BitVec 32) := (extractRanksCode.drop 0).take 8
private def erBlk1   : List (BitVec 32) := (extractRanksCode.drop 9).take 2
private def erL1A    : List (BitVec 32) := (extractRanksCode.drop 11).take 3
private def erL1B    : List (BitVec 32) := (extractRanksCode.drop 15).take 3
private def erBlk2   : List (BitVec 32) := (extractRanksCode.drop 18).take 4
private def erL0A    : List (BitVec 32) := (extractRanksCode.drop 22).take 3
private def erL0B    : List (BitVec 32) := (extractRanksCode.drop 26).take 2

shrincs_block erSym0   := symRun {} erBlk0 0x1000#64 12
shrincs_block erSym1   := symRun {} erBlk1 0x1000#64 6
shrincs_block erSymL1A := symRun {} erL1A  0x1000#64 6
shrincs_block erSymL1B := symRun {} erL1B  0x1000#64 6
shrincs_block erSym2   := symRun {} erBlk2 0x1000#64 8
shrincs_block erSymL0A := symRun {} erL0A  0x1000#64 6
shrincs_block erSymL0B := symRun {} erL0B  0x1000#64 6

private theorem erIndep0   : allPcIndep erBlk0 = true := rfl
private theorem erIndep1   : allPcIndep erBlk1 = true := rfl
private theorem erIndepL1A : allPcIndep erL1A  = true := rfl
private theorem erIndepL1B : allPcIndep erL1B  = true := rfl
private theorem erIndep2   : allPcIndep erBlk2 = true := rfl
private theorem erIndepL0A : allPcIndep erL0A  = true := rfl
private theorem erIndepL0B : allPcIndep erL0B  = true := rfl

def extractRanksClob : List Reg := [.x5, .x6, .x7, .x28, .x29, .x30]
private theorem erPres0   : regFilePreserved extractRanksClob erSym0.res.st.regs   = true := rfl
private theorem erPres1   : regFilePreserved extractRanksClob erSym1.res.st.regs   = true := rfl
private theorem erPresL1A : regFilePreserved extractRanksClob erSymL1A.res.st.regs = true := rfl
private theorem erPresL1B : regFilePreserved extractRanksClob erSymL1B.res.st.regs = true := rfl
private theorem erPres2   : regFilePreserved extractRanksClob erSym2.res.st.regs   = true := rfl
private theorem erPresL0A : regFilePreserved extractRanksClob erSymL0A.res.st.regs = true := rfl
private theorem erPresL0B : regFilePreserved extractRanksClob erSymL0B.res.st.regs = true := rfl

private theorem erMemNil0   : erSym0.res.st.mem   = [] := rfl
private theorem erMemNil1   : erSym1.res.st.mem   = [] := rfl
private theorem erMemNilL1A : erSymL1A.res.st.mem = [] := rfl
private theorem erMemNilL1B : erSymL1B.res.st.mem = [] := rfl
private theorem erMemNil2   : erSym2.res.st.mem   = [] := rfl
private theorem erMemNilL0A : erSymL0A.res.st.mem = [] := rfl
private theorem erMemNilL0B : erSymL0B.res.st.mem = [] := rfl

private theorem er_loop_hi {image : Image} {base : Word}
    (hcode : CodeAt image base extractRanksCode)
    (n : Nat) (hn : 1 ≤ n) (hn8 : n ≤ 8) :
    ∀ (x : Nat) (hx : x < 2 ^ 64) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 11) →
      s.getReg .x6 = ADDR_RANKS →
      s.getReg .x7 = BitVec.ofNat 64 x →
      s.getReg .x28 = 40#64 →
      s.getReg .x30 = BitVec.ofNat 64 (7 + n) →
      ∃ t : MachineState,
        Steps image s (7 * n) (13 * n) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 18) ∧
        t.getReg .x6 = ADDR_RANKS ∧
        t.getReg .x28 = 40#64 ∧
        (∀ j < n, t.getByte (ADDR_RANKS + BitVec.ofNat 64 (8 + j)) =
          BitVec.ofNat 8 ((x / 40 ^ (n - 1 - j)) % 40)) ∧
        (∀ a : Word, (a.toNat < 0x1288 ∨ 0x1288 + n ≤ a.toNat) → t.getByte a = s.getByte a) ∧
        RegsPreserved extractRanksClob s t ∧
        MemEqOutside [(0x1280, 0x1298)] s t := by
  induction n with
  | zero => omega
  | succ n ih =>
    intro x hx s hpc h6 h7 h28 h30
    have hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) erL1A := CodeAt.sub hcode 11 3 (by decide)
    have hstA := symRun_reloc erSymL1A erIndepL1A hsubA s hpc trivial
    set u := erSymL1A.res.st.toState s (erSymL1A.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 11) - 0x1000#64)) with hu
    have hupc : u.pc = base + BitVec.ofNat 64 (4 * 14) := by
      simp only [hu, SymState.toState_pc, erSymL1A.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 11)) (BitVec.ofNat 64 (4 * 3))
    have hregsA : RegsPreserved extractRanksClob s u := SymState.regsPreserved erPresL1A s _
    have hmemA : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil erMemNilL1A s _
    have huByte : ∀ a, u.getByte a = s.getByte a := fun a => by simp [MachineState.getByte, hmemA]
    have hu5 : u.getReg .x5 = ADDR_RANKS + BitVec.ofNat 64 (8 + n) := by
      simp only [hu, SymState.toState_getReg, erSymL1A.res, RegFile.get, E.eval, BinOp.eval, h6, h30]
      congr 1; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    have hu6 : u.getReg .x6 = ADDR_RANKS := by simp only [hu, SymState.toState_getReg, erSymL1A.res, RegFile.get, E.eval, h6]
    have hu7 : u.getReg .x7 = BitVec.ofNat 64 (x / 40) := by
      simp only [hu, SymState.toState_getReg, erSymL1A.res, RegFile.get, E.eval, BinOp.eval, h7, h28]
      exact rv64_divu_ofNat' x 40 hx (by decide) (by decide)
    have hu28 : u.getReg .x28 = 40#64 := by simp only [hu, SymState.toState_getReg, erSymL1A.res, RegFile.get, E.eval, h28]
    have hu29 : u.getReg .x29 = BitVec.ofNat 64 (x % 40) := by
      simp only [hu, SymState.toState_getReg, erSymL1A.res, RegFile.get, E.eval, BinOp.eval, h7, h28]
      exact rv64_remu_ofNat' x 40 hx (by decide) (by decide)
    have hu30 : u.getReg .x30 = BitVec.ofNat 64 (8 + n) := by
      simp only [hu, SymState.toState_getReg, erSymL1A.res, RegFile.get, E.eval, h30]
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    -- `sb t4, 0(t0)` at idx 14
    have hsb := Steps.of_sb (rs1 := .x5) (rs2 := .x29) (off := 0#12)
      (by rw [CodeAt.fetch_at hcode 14 0x01d28023#32 (by decide) u hupc]; rfl)
      (by rw [hu5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]; exact accessValid_of_nat _ 1
            (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_RANKS, MEMORY_BYTES]; omega)
            (by omega))
    set v := (u.setByte (u.getReg .x5 + signExtend12 0#12) ((u.getReg .x29).extractLsb' 0 8)).setPC (u.pc + 4#64) with hv
    have haddr : u.getReg .x5 + signExtend12 0#12 = ADDR_RANKS + BitVec.ofNat 64 (8 + n) := by
      rw [hu5]; exact BitVec.add_zero _
    have hval : (u.getReg .x29).extractLsb' 0 8 = BitVec.ofNat 8 (x % 40) := by
      rw [hu29]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; simp
    have hvpc : v.pc = base + BitVec.ofNat 64 (4 * 15) := by
      change u.pc + 4#64 = _; rw [hupc, BitVec.add_assoc]; rfl
    have hregsSB : RegsPreserved extractRanksClob u v := fun r hr => by
      rw [hv, MachineState.getReg_setPC]; exact setByte_regsPreserved _ _ _ _ r hr
    have hmemSB : MemEqOutside [(0x1280, 0x1298)] u v := fun a ha => by
      rw [hv, MachineState.getMem_setPC, haddr]
      apply getMem_setByte_ne; intro heq
      have h0 := ha (0x1280, 0x1298) List.mem_cons_self
      have hal : (alignToDword (ADDR_RANKS + BitVec.ofNat 64 (8 + n))).toNat = 0x1288 := by
        rw [alignToDword_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_RANKS]; omega
      have := congrArg BitVec.toNat heq; rw [hal] at this; omega
    have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 15)) erL1B := CodeAt.sub hcode 15 3 (by decide)
    have hstB := symRun_reloc erSymL1B erIndepL1B hsubB v hvpc trivial
    set w := erSymL1B.res.st.toState v (erSymL1B.res.pc.eval v + (base + BitVec.ofNat 64 (4 * 15) - 0x1000#64)) with hw
    have hregsB : RegsPreserved extractRanksClob s w :=
      (hregsA.trans hregsSB (fun _ h => h) (fun _ h => h)).trans (SymState.regsPreserved erPresL1B v _)
        (fun _ h => h) (fun _ h => h)
    have hmemB : ∀ a, w.getMem a = v.getMem a := SymState.memEq_of_nil erMemNilL1B v _
    have hwByte : ∀ a, w.getByte a = v.getByte a := fun a => by simp [MachineState.getByte, hmemB]
    have hdec : BitVec.ofNat 64 (8 + n) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (7 + n) := by
      have : 8 + n = (7 + n) + 1 := by omega
      rw [this]; exact bv_ofNat_add_neg1 (by omega)
    have hv30 : v.getReg .x30 = BitVec.ofNat 64 (8 + n) := by rw [hv, MachineState.getReg_setPC]; exact hu30
    have hv6 : v.getReg .x6 = ADDR_RANKS := by rw [hv, MachineState.getReg_setPC]; exact hu6
    have hv7 : v.getReg .x7 = BitVec.ofNat 64 (x / 40) := by rw [hv, MachineState.getReg_setPC]; exact hu7
    have hv28 : v.getReg .x28 = 40#64 := by rw [hv, MachineState.getReg_setPC]; exact hu28
    have hstep1 : Steps image s 7 13 w := Steps.of_eq ((hstA.trans hsb).trans hstB) (by rfl) (by rfl)
    have hmemSW : MemEqOutside [(0x1280, 0x1298)] s w := fun a ha => (hmemB a).trans ((hmemSB a ha).trans (hmemA a))
    cases n with
    | zero =>
      have hwpc : w.pc = base + BitVec.ofNat 64 (4 * 18) := by
        simp only [hw, SymState.toState_pc, erSymL1B.res, E.eval, CmpOp.eval, BinOp.eval, hv30, hdec]
        have hcmp : (!BitVec.slt (BitVec.ofNat 64 7) 8#64) = false := by decide
        simp only [hcmp, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 15)) (BitVec.ofNat 64 (4 * 3))
      refine ⟨w, Steps.of_eq hstep1 (by rfl) (by rfl), hwpc,
        by simp only [hw, SymState.toState_getReg, erSymL1B.res, RegFile.get, E.eval, hv6],
        by simp only [hw, SymState.toState_getReg, erSymL1B.res, RegFile.get, E.eval, hv28],
        ?_, ?_, hregsB, hmemSW⟩
      · intro j hj; have : j = 0 := by omega
        subst this; rw [hwByte, hv, getByte_setPC, haddr, hval, getByte_setByte_eq]; simp
      · intro a ha; rw [hwByte, hv, getByte_setPC, haddr, getByte_setByte_ne _ _ _ _
          (fun heq => by have := congrArg BitVec.toNat heq; rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this; simp [ADDR_RANKS] at this; omega),
          huByte]
    | succ n' =>
      have hwpc : w.pc = base + BitVec.ofNat 64 (4 * 11) := by
        simp only [hw, SymState.toState_pc, erSymL1B.res, E.eval, CmpOp.eval, BinOp.eval, hv30, hdec]
        have hcmp : (!BitVec.slt (BitVec.ofNat 64 (7 + (n' + 1))) 8#64) = true := by
          have : n' = 0 ∨ n' = 1 ∨ n' = 2 ∨ n' = 3 ∨ n' = 4 ∨ n' = 5 ∨ n' = 6 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        simp only [hcmp, ↓reduceIte]
        simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 15)) 0xfffffffffffffff0#64
      obtain ⟨t, hst2, htpc, ht6, ht28, htBytes, htOther, htRegs, htMem⟩ := ih (by omega) (by omega) (x / 40) (by omega) w hwpc
        (by simp only [hw, SymState.toState_getReg, erSymL1B.res, RegFile.get, E.eval, hv6])
        (by simp only [hw, SymState.toState_getReg, erSymL1B.res, RegFile.get, E.eval, hv7])
        (by simp only [hw, SymState.toState_getReg, erSymL1B.res, RegFile.get, E.eval, hv28])
        (by simp only [hw, SymState.toState_getReg, erSymL1B.res, RegFile.get, E.eval, BinOp.eval, hv30, hdec])
      refine ⟨t, Steps.of_eq (hstep1.trans hst2) (by omega) (by omega), htpc, ht6, ht28, ?_, ?_,
        hregsB.trans htRegs (fun _ h => h) (fun _ h => h),
        fun a ha => (htMem a ha).trans (hmemSW a ha)⟩
      · intro j hj
        by_cases hlast : j = n' + 1
        · subst hlast
          rw [htOther _ (Or.inr (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_RANKS]; omega)),
            hwByte, hv, getByte_setPC, haddr, hval, getByte_setByte_eq]
          simp
        · have hj' : j < n' + 1 := by omega
          rw [htBytes j hj', Nat.div_div_eq_div_mul, ← Nat.pow_succ']
          congr 2; congr 1; congr 1; omega
      · intro a ha
        rw [htOther a (by omega), hwByte, hv, getByte_setPC, haddr, getByte_setByte_ne _ _ _ _
          (fun heq => by have := congrArg BitVec.toNat heq; rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this; simp [ADDR_RANKS] at this; omega),
          huByte]

private theorem er_loop_lo {image : Image} {base : Word}
    (hcode : CodeAt image base extractRanksCode)
    (n : Nat) (hn : 1 ≤ n) (hn8 : n ≤ 8) :
    ∀ (x : Nat) (hx : x < 2 ^ 64) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 22) →
      s.getReg .x6 = ADDR_RANKS →
      s.getReg .x7 = BitVec.ofNat 64 x →
      s.getReg .x28 = 40#64 →
      s.getReg .x30 = BitVec.ofNat 64 (n - 1) →
      ∃ t : MachineState,
        Steps image s (6 * n) (12 * n) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 28) ∧
        (∀ j < n, t.getByte (ADDR_RANKS + BitVec.ofNat 64 j) =
          BitVec.ofNat 8 ((x / 40 ^ (n - 1 - j)) % 40)) ∧
        (∀ a : Word, (a.toNat < 0x1280 ∨ 0x1280 + n ≤ a.toNat) → t.getByte a = s.getByte a) ∧
        RegsPreserved extractRanksClob s t ∧
        MemEqOutside [(0x1280, 0x1298)] s t := by
  induction n with
  | zero => omega
  | succ n ih =>
    intro x hx s hpc h6 h7 h28 h30
    have hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 22)) erL0A := CodeAt.sub hcode 22 3 (by decide)
    have hstA := symRun_reloc erSymL0A erIndepL0A hsubA s hpc trivial
    set u := erSymL0A.res.st.toState s (erSymL0A.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 22) - 0x1000#64)) with hu
    have hupc : u.pc = base + BitVec.ofNat 64 (4 * 25) := by
      simp only [hu, SymState.toState_pc, erSymL0A.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 22)) (BitVec.ofNat 64 (4 * 3))
    have hregsA : RegsPreserved extractRanksClob s u := SymState.regsPreserved erPresL0A s _
    have hmemA : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil erMemNilL0A s _
    have huByte : ∀ a, u.getByte a = s.getByte a := fun a => by simp [MachineState.getByte, hmemA]
    have hu5 : u.getReg .x5 = ADDR_RANKS + BitVec.ofNat 64 n := by
      simp only [hu, SymState.toState_getReg, erSymL0A.res, RegFile.get, E.eval, BinOp.eval, h6, h30]; simp
    have hu6 : u.getReg .x6 = ADDR_RANKS := by simp only [hu, SymState.toState_getReg, erSymL0A.res, RegFile.get, E.eval, h6]
    have hu7 : u.getReg .x7 = BitVec.ofNat 64 (x / 40) := by
      simp only [hu, SymState.toState_getReg, erSymL0A.res, RegFile.get, E.eval, BinOp.eval, h7, h28]
      exact rv64_divu_ofNat' x 40 hx (by decide) (by decide)
    have hu28 : u.getReg .x28 = 40#64 := by simp only [hu, SymState.toState_getReg, erSymL0A.res, RegFile.get, E.eval, h28]
    have hu29 : u.getReg .x29 = BitVec.ofNat 64 (x % 40) := by
      simp only [hu, SymState.toState_getReg, erSymL0A.res, RegFile.get, E.eval, BinOp.eval, h7, h28]
      exact rv64_remu_ofNat' x 40 hx (by decide) (by decide)
    have hu30 : u.getReg .x30 = BitVec.ofNat 64 n := by
      simp only [hu, SymState.toState_getReg, erSymL0A.res, RegFile.get, E.eval, h30]; simp
    have hsb := Steps.of_sb (rs1 := .x5) (rs2 := .x29) (off := 0#12)
      (by rw [CodeAt.fetch_at hcode 25 0x01d28023#32 (by decide) u hupc]; rfl)
      (by rw [hu5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]; exact accessValid_of_nat _ 1
            (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_RANKS, MEMORY_BYTES]; omega)
            (by omega))
    set v := (u.setByte (u.getReg .x5 + signExtend12 0#12) ((u.getReg .x29).extractLsb' 0 8)).setPC (u.pc + 4#64) with hv
    have haddr : u.getReg .x5 + signExtend12 0#12 = ADDR_RANKS + BitVec.ofNat 64 n := by
      rw [hu5]; exact BitVec.add_zero _
    have hval : (u.getReg .x29).extractLsb' 0 8 = BitVec.ofNat 8 (x % 40) := by
      rw [hu29]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; simp
    have hvpc : v.pc = base + BitVec.ofNat 64 (4 * 26) := by
      change u.pc + 4#64 = _; rw [hupc, BitVec.add_assoc]; rfl
    have hregsSB : RegsPreserved extractRanksClob u v := fun r hr => by
      rw [hv, MachineState.getReg_setPC]; exact setByte_regsPreserved _ _ _ _ r hr
    have hmemSB : MemEqOutside [(0x1280, 0x1298)] u v := fun a ha => by
      rw [hv, MachineState.getMem_setPC, haddr]
      apply getMem_setByte_ne; intro heq
      have h0 := ha (0x1280, 0x1298) List.mem_cons_self
      have hal : (alignToDword (ADDR_RANKS + BitVec.ofNat 64 n)).toNat = 0x1280 := by
        rw [alignToDword_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_RANKS]; omega
      have := congrArg BitVec.toNat heq; rw [hal] at this; omega
    have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) erL0B := CodeAt.sub hcode 26 2 (by decide)
    have hstB := symRun_reloc erSymL0B erIndepL0B hsubB v hvpc trivial
    set w := erSymL0B.res.st.toState v (erSymL0B.res.pc.eval v + (base + BitVec.ofNat 64 (4 * 26) - 0x1000#64)) with hw
    have hregsB : RegsPreserved extractRanksClob s w :=
      (hregsA.trans hregsSB (fun _ h => h) (fun _ h => h)).trans (SymState.regsPreserved erPresL0B v _)
        (fun _ h => h) (fun _ h => h)
    have hmemB : ∀ a, w.getMem a = v.getMem a := SymState.memEq_of_nil erMemNilL0B v _
    have hwByte : ∀ a, w.getByte a = v.getByte a := fun a => by simp [MachineState.getByte, hmemB]
    have hv30 : v.getReg .x30 = BitVec.ofNat 64 n := by rw [hv, MachineState.getReg_setPC]; exact hu30
    have hv6 : v.getReg .x6 = ADDR_RANKS := by rw [hv, MachineState.getReg_setPC]; exact hu6
    have hv7 : v.getReg .x7 = BitVec.ofNat 64 (x / 40) := by rw [hv, MachineState.getReg_setPC]; exact hu7
    have hv28 : v.getReg .x28 = 40#64 := by rw [hv, MachineState.getReg_setPC]; exact hu28
    have hstep1 : Steps image s 6 12 w := Steps.of_eq ((hstA.trans hsb).trans hstB) (by rfl) (by rfl)
    have hmemSW : MemEqOutside [(0x1280, 0x1298)] s w := fun a ha => (hmemB a).trans ((hmemSB a ha).trans (hmemA a))
    cases n with
    | zero =>
      have hwpc : w.pc = base + BitVec.ofNat 64 (4 * 28) := by
        simp only [hw, SymState.toState_pc, erSymL0B.res, E.eval, CmpOp.eval, BinOp.eval, hv30]
        have hcmp : (!BitVec.slt (0#64 + 0xffffffffffffffff#64) 0#64) = false := by decide
        simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, hcmp, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 26)) (BitVec.ofNat 64 (4 * 2))
      refine ⟨w, Steps.of_eq hstep1 (by rfl) (by rfl), hwpc, ?_, ?_, hregsB, hmemSW⟩
      · intro j hj; have : j = 0 := by omega
        subst this; rw [hwByte, hv, getByte_setPC, haddr, hval, getByte_setByte_eq]; simp
      · intro a ha; rw [hwByte, hv, getByte_setPC, haddr, getByte_setByte_ne _ _ _ _
          (fun heq => by have := congrArg BitVec.toNat heq; rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this; simp [ADDR_RANKS] at this; omega),
          huByte]
    | succ n' =>
      have hdec : BitVec.ofNat 64 (n' + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 n' := bv_ofNat_add_neg1 (by omega)
      have hwpc : w.pc = base + BitVec.ofNat 64 (4 * 22) := by
        simp only [hw, SymState.toState_pc, erSymL0B.res, E.eval, CmpOp.eval, BinOp.eval, hv30, hdec]
        have hcmp : (!BitVec.slt (BitVec.ofNat 64 n') 0#64) = true := by
          have : n' = 0 ∨ n' = 1 ∨ n' = 2 ∨ n' = 3 ∨ n' = 4 ∨ n' = 5 ∨ n' = 6 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        simp only [hcmp, ↓reduceIte]
        simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 26)) 0xfffffffffffffff0#64
      obtain ⟨t, hst2, htpc, htBytes, htOther, htRegs, htMem⟩ := ih (by omega) (by omega) (x / 40) (by omega) w hwpc
        (by simp only [hw, SymState.toState_getReg, erSymL0B.res, RegFile.get, E.eval, hv6])
        (by simp only [hw, SymState.toState_getReg, erSymL0B.res, RegFile.get, E.eval, hv7])
        (by simp only [hw, SymState.toState_getReg, erSymL0B.res, RegFile.get, E.eval, hv28])
        (by simp only [hw, SymState.toState_getReg, erSymL0B.res, RegFile.get, E.eval, BinOp.eval, hv30, hdec]; simp)
      refine ⟨t, Steps.of_eq (hstep1.trans hst2) (by omega) (by omega), htpc, ?_, ?_,
        hregsB.trans htRegs (fun _ h => h) (fun _ h => h),
        fun a ha => (htMem a ha).trans (hmemSW a ha)⟩
      · intro j hj
        by_cases hlast : j = n' + 1
        · subst hlast
          rw [htOther _ (Or.inr (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_RANKS]; omega)),
            hwByte, hv, getByte_setPC, haddr, hval, getByte_setByte_eq]
          simp
        · have hj' : j < n' + 1 := by omega
          rw [htBytes j hj', Nat.div_div_eq_div_mul, ← Nat.pow_succ']
          congr 2; congr 1; congr 1; omega
      · intro a ha
        rw [htOther a (by omega), hwByte, hv, getByte_setPC, haddr, getByte_setByte_ne _ _ _ _
          (fun heq => by have := congrArg BitVec.toNat heq; rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this; simp [ADDR_RANKS] at this; omega),
          huByte]

theorem extractRanks_spec {image : Image} {base : Word}
    (hcode : CodeAt image base extractRanksCode) (s : MachineState) (hpc : s.pc = base)
    (dig : BitVec 256) (out : HMsgOut) (hdig : DigAt s dig) (hdec : decodeHMsg dig = some out) :
    ∃ t : MachineState,
      Steps image s 120 222 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RanksAt t out ∧
      RegsPreserved extractRanksClob s t ∧
      MemEqOutside [(0x1280, 0x1298)] s t := by
  set w2 := ansWord dig 2
  set w3 := ansWord dig 3
  -- Block 0 (`[0..8)`) + `sb t4, 16(t1)` (`idx 8`) + Block 1 (`[9..11)`)
  have hsub0 : CodeAt image base erBlk0 := by have := CodeAt.sub hcode 0 8 (by decide); simpa [erBlk0] using this
  have hst0 := symRun_reloc erSym0 erIndep0 hsub0 s hpc trivial
  set u0 := erSym0.res.st.toState s (erSym0.res.pc.eval s + (base - 0x1000#64)) with hu0
  have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 8) := by
    simp only [hu0, SymState.toState_pc, erSym0.res, E.eval]
    exact bv_reloc_pc0 base (BitVec.ofNat 64 (4 * 8))
  have hregs0 : RegsPreserved extractRanksClob s u0 := SymState.regsPreserved erPres0 s _
  have hmem0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil erMemNil0 s _
  have hu0_6 : u0.getReg .x6 = ADDR_RANKS := by simp only [hu0, SymState.toState_getReg, erSym0.res, RegFile.get, E.eval, ADDR_RANKS]
  have hu0_7 : u0.getReg .x7 = BitVec.ofNat 64 (w3.toNat / 60) := by
    simp only [hu0, SymState.toState_getReg, erSym0.res, RegFile.get, E.eval, BinOp.eval,
      show (0x1258#64 : Word) = ADDR_DIG + 24#64 from rfl, hdig.2.2.2]
    change rv64_divu w3 60#64 = BitVec.ofNat 64 (w3.toNat / 60)
    conv_lhs => rw [← bv_ofNat_toNat w3]
    exact rv64_divu_ofNat' w3.toNat 60 w3.isLt (by decide) (by decide)
  have hu0_29 : u0.getReg .x29 = BitVec.ofNat 64 (w3.toNat % 60) := by
    simp only [hu0, SymState.toState_getReg, erSym0.res, RegFile.get, E.eval, BinOp.eval,
      show (0x1258#64 : Word) = ADDR_DIG + 24#64 from rfl, hdig.2.2.2]
    change rv64_remu w3 60#64 = BitVec.ofNat 64 (w3.toNat % 60)
    conv_lhs => rw [← bv_ofNat_toNat w3]
    exact rv64_remu_ofNat' w3.toNat 60 w3.isLt (by decide) (by decide)
  have hsb := Steps.of_sb (rs1 := .x6) (rs2 := .x29) (off := 16#12)
    (by rw [CodeAt.fetch_at hcode 8 0x01d30823#32 (by decide) u0 hu0pc]; rfl)
    (by rw [hu0_6, show signExtend12 16#12 = 16#64 from rfl]
        exact accessValid_of_nat _ 1 (by simp [ADDR_RANKS, MEMORY_BYTES]) (by omega))
  set u1 := (u0.setByte (u0.getReg .x6 + signExtend12 16#12) ((u0.getReg .x29).extractLsb' 0 8)).setPC (u0.pc + 4#64) with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 9) := by
    change u0.pc + 4#64 = _; rw [hu0pc, BitVec.add_assoc]; rfl
  have haddr16 : u0.getReg .x6 + signExtend12 16#12 = ADDR_RANKS + 16#64 := by rw [hu0_6]; rfl
  have hval16 : (u0.getReg .x29).extractLsb' 0 8 = BitVec.ofNat 8 (w3.toNat % 60) := by
    rw [hu0_29]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; simp
  have hmemSB : MemEqOutside [(0x1280, 0x1298)] s u1 := fun a ha => by
    rw [hu1, MachineState.getMem_setPC, haddr16]
    have hdisj := ha (0x1280, 0x1298) List.mem_cons_self
    rw [getMem_setByte_ne _ _ _ _ (fun heq => by
      have := congrArg BitVec.toNat heq; rw [show (alignToDword (ADDR_RANKS + 16#64)).toNat = 0x1290 from rfl] at this; omega)]
    exact hmem0 a
  have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 9)) erBlk1 := CodeAt.sub hcode 9 2 (by decide)
  have hst1 := symRun_reloc erSym1 erIndep1 hsub1 u1 hu1pc trivial
  set u2 := erSym1.res.st.toState u1 (erSym1.res.pc.eval u1 + (base + BitVec.ofNat 64 (4 * 9) - 0x1000#64)) with hu2
  have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 11) := by
    simp only [hu2, SymState.toState_pc, erSym1.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 9)) (BitVec.ofNat 64 (4 * 2))
  have hregs02 : RegsPreserved extractRanksClob s u2 :=
    (hregs0.trans (fun r hr => by rw [hu1, MachineState.getReg_setPC]; exact setByte_regsPreserved _ _ _ _ r hr)
      (fun _ h => h) (fun _ h => h)).trans (SymState.regsPreserved erPres1 u1 _) (fun _ h => h) (fun _ h => h)
  have hmem12 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil erMemNil1 u1 _
  -- Loop 1 (`RANKS[8..15]`)
  obtain ⟨u3, hstL1, hu3pc, hu3_6, hu3_28, hu3Hi, hu3Oth, hregsL1, hmemL1⟩ :=
    er_loop_hi hcode 8 (by decide) (le_refl _) (w3.toNat / 60) (by have := w3.isLt; omega) u2 hu2pc
      (by simp only [hu2, SymState.toState_getReg, erSym1.res, RegFile.get, E.eval, hu1, MachineState.getReg_setPC]; exact hu0_6)
      (by simp only [hu2, SymState.toState_getReg, erSym1.res, RegFile.get, E.eval, hu1, MachineState.getReg_setPC]; exact hu0_7)
      (by simp only [hu2, SymState.toState_getReg, erSym1.res, RegFile.get, E.eval])
      (by simp only [hu2, SymState.toState_getReg, erSym1.res, RegFile.get, E.eval])
  -- Block 2 (`[18..22)`) + Loop 0 (`RANKS[0..7]`) + `ret`
  have hsub2 : CodeAt image (base + BitVec.ofNat 64 (4 * 18)) erBlk2 := CodeAt.sub hcode 18 4 (by decide)
  have hst2 := symRun_reloc erSym2 erIndep2 hsub2 u3 hu3pc trivial
  set u4 := erSym2.res.st.toState u3 (erSym2.res.pc.eval u3 + (base + BitVec.ofNat 64 (4 * 18) - 0x1000#64)) with hu4
  have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 22) := by
    simp only [hu4, SymState.toState_pc, erSym2.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 18)) (BitVec.ofNat 64 (4 * 4))
  have hmem34 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil erMemNil2 u3 _
  have hu3W2 : u3.getMem (ADDR_DIG + 16#64) = w2 := by
    have hdisj : ∀ r ∈ [(0x1280, 0x1298)], (ADDR_DIG + 16#64).toNat < r.1 ∨ r.2 ≤ (ADDR_DIG + 16#64).toNat := by
      intro r hr; simp at hr; subst hr; left; decide
    rw [hmemL1 _ hdisj, hmem12, hmemSB _ hdisj]; exact hdig.2.2.1
  obtain ⟨u5, hstL0, hu5pc, hu5Lo, hu5Oth, hregsL0, hmemL0⟩ :=
    er_loop_lo hcode 8 (by decide) (le_refl _) w2.toNat w2.isLt u4 hu4pc
      (by simp only [hu4, SymState.toState_getReg, erSym2.res, RegFile.get, E.eval, hu3_6])
      (by simp only [hu4, SymState.toState_getReg, erSym2.res, RegFile.get, E.eval, Addr.eval,
            show (0x1250#64 : Word) = ADDR_DIG + 16#64 from rfl, hu3W2]
          exact (bv_ofNat_toNat w2).symm)
      (by simp only [hu4, SymState.toState_getReg, erSym2.res, RegFile.get, E.eval, hu3_28])
      (by simp only [hu4, SymState.toState_getReg, erSym2.res, RegFile.get, E.eval])
  have hret := Steps.of_ret hcode 28 rfl u5 hu5pc
  have hregsAll : RegsPreserved extractRanksClob s u5 :=
    ((hregs02.trans hregsL1 (fun _ h => h) (fun _ h => h)).trans (SymState.regsPreserved erPres2 u3 _)
      (fun _ h => h) (fun _ h => h)).trans hregsL0 (fun _ h => h) (fun _ h => h)
  -- Connect `decodeHMsg dig = some out` to `out.midRanks` and `out.termRank`
  unfold decodeHMsg decodeHMsgWords at hdec
  dsimp only at hdec
  split_ifs at hdec with hcond
  injection hdec with hout; subst hout
  refine ⟨u5.setPC (u5.getReg .x1 &&& ~~~1#64),
    Steps.of_eq ((((((hst0.trans hsb).trans hst1).trans hstL1).trans hst2).trans hstL0).trans hret) (by rfl) (by rfl),
    by change u5.getReg .x1 &&& ~~~1#64 = _; rw [hregsAll .x1 (by decide)],
    ⟨?_, ?_⟩,
    fun r hr => by rw [MachineState.getReg_setPC]; exact hregsAll r hr,
    fun a ha => by rw [MachineState.getMem_setPC]; exact (hmemL0 a ha).trans ((hmem34 a).trans ((hmemL1 a ha).trans ((hmem12 a).trans (hmemSB a ha))))⟩
  · intro i
    rw [getByte_setPC]
    by_cases hi : i.val < 8
    · rw [hu5Lo i.val hi]
      simp only [hi, ↓reduceDIte, unpackMid8, R2_HMSG, N_MID]
      exact congrArg (BitVec.ofNat 8) (mod_pow40_digit w2.toNat i.val hi).symm
    · have hi' : i.val - 8 < 8 := by omega
      have ha8 : (ADDR_RANKS + BitVec.ofNat 64 i.val).toNat ≥ 0x1280 + 8 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_RANKS]; omega
      rw [hu5Oth _ (Or.inr ha8), show u4.getByte (ADDR_RANKS + BitVec.ofNat 64 i.val) = u3.getByte (ADDR_RANKS + BitVec.ofNat 64 i.val) from by simp [MachineState.getByte, hmem34]]
      have hidx : i.val = 8 + (i.val - 8) := by omega
      rw [hidx, hu3Hi (i.val - 8) hi']
      simp only [hi, ↓reduceDIte, unpackW3Mid8, unpackMid8]
      exact congrArg (BitVec.ofNat 8) (mod_r3_mid w3.toNat (i.val - 8) hi').symm
  · rw [getByte_setPC]
    rw [hu5Oth _ (Or.inr (by decide)),
      show u4.getByte (ADDR_RANKS + 16#64) = u3.getByte (ADDR_RANKS + 16#64) from by simp [MachineState.getByte, hmem34],
      hu3Oth _ (Or.inr (by decide)),
      show u2.getByte (ADDR_RANKS + 16#64) = u1.getByte (ADDR_RANKS + 16#64) from by simp [MachineState.getByte, hmem12],
      hu1, getByte_setPC, haddr16, hval16, getByte_setByte_eq]
    simp only [unpackW3Term, mod_r3_term]; rfl

end ShrincsGolfCandidate.Cubic3S.Machine.RoDataOps
