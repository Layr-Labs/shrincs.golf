import ShrincsGolfCandidate.Bgs4.Machine.GammaSelectVerify
import ShrincsGolfCandidate.Bgs4.Codebook
import ShrincsGolfCandidate.Bgs4.SchemeCodec
import ShrincsGolfCandidate.Bgs4.Machine.GammaSelect
import ShrincsGolfCandidate.Bgs4.Machine.TableFacts

/-!
# `S = 2,899 B` verified RV64IM specs for the shared codebook subroutines (`CodebookHelpers.lean`)

EXT-7 port of the Wave D `CodebookHelpers.lean` onto the `2,899 B` images. Relocatable RV64IM
specifications shared identically between `signImage` and `verifyImage`:
1. `bgsBuildDp_spec`: `bgs_build_dp` (`41` insns, `≤ 15429` steps = cycles), populates `ADDR_DP`
   (`64`-byte rows, `BgsDpTableAt`) matching `Codebook.bgsDp m rem` for all `m ≤ 7`, `rem ≤ BGS_E = 16`
   (D180 caps `[3,4,5,6,7,7,8]`).
2. `bgsUnrank_spec`: `bgs_unrank` (`31` insns, `≤ 800` cycles), writes `(bgsUnrank rank j).val`
   to `ADDR_DIGITS + j` for `j : Fin 7`.
3. `bgsCheckHMsg_spec`: `bgs_check_hmsg` (`44` insns, `≤ 42` steps = cycles, zero memory writes),
   returns `1` iff `hmsgGateOk ans` (40-bit `gate40 < T_GATE = 15,441,834`, layer-3 leaf `< 416`,
   `W2, W3 < BGS_LIM4`) else `0`; `decodeHMsg_isSome_iff_gateOk` identifies it with `Codebook.decodeHMsg`.
4. `bgsExtractRanks_spec`: `bgs_extract_ranks` extracts eight base-`5352` rank indices and decodes each
   rank from the gamma-gap table at `SEL_BASE`.
5. `decodeWots_spec`: `decode_wots` (`72` insns, `≤ 460` steps / `≤ 546` cycles; SIGN-CAP tightened from `610`), unified table-driven
   WOTS+C decoder for all 4 hypertree layers (`489 / 2^136` hit on the 72-bit `w1'`, `LIMHI = 35 / 24`),
   matching `Codebook.decodeHWots l ans` and `Scheme.step1Idx`.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open scoped BigOperators

set_option maxRecDepth 2000
set_option linter.unusedSimpArgs false

/-! ### 0. Shared Arithmetic, BitVec & Memory Helper Lemmas -/

private theorem bv_ult_eq (a b : Word) : BitVec.ult a b = decide (a.toNat < b.toNat) := by
  simp [BitVec.ult]

private theorem pc_setPC (s : MachineState) (p : Word) : (s.setPC p).pc = p := rfl
private theorem getByte_setPC (s : MachineState) (p a : Word) : (s.setPC p).getByte a = s.getByte a := rfl
private theorem getHalfword_setPC (s : MachineState) (p a : Word) : (s.setPC p).getHalfword a = s.getHalfword a := rfl

private theorem rv64_divu_ofNat (n d : Nat) (hn : n < 2 ^ 64) (hd0 : 0 < d) (hd : d < 2 ^ 64) :
    rv64_divu (BitVec.ofNat 64 n) (BitVec.ofNat 64 d) = BitVec.ofNat 64 (n / d) := by
  unfold rv64_divu
  have hne : (BitVec.ofNat 64 d == 0#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro h
    have h1 := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_of_lt hd] at h1
    simp at h1; omega
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, bv_ofNat_toNat_of_lt hn, bv_ofNat_toNat_of_lt hd,
      bv_ofNat_toNat_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn)]

private theorem rv64_remu_ofNat (n d : Nat) (hn : n < 2 ^ 64) (hd0 : 0 < d) (hd : d < 2 ^ 64) :
    rv64_remu (BitVec.ofNat 64 n) (BitVec.ofNat 64 d) = BitVec.ofNat 64 (n % d) := by
  unfold rv64_remu
  have hne : (BitVec.ofNat 64 d == 0#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro h
    have h1 := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_of_lt hd] at h1
    simp at h1; omega
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, bv_ofNat_toNat_of_lt hn, bv_ofNat_toNat_of_lt hd,
      bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ hd0) hd)]

private theorem accessValid_dp_hw {off : Nat} (hoff : off + 2 ≤ 512) (hal : off % 2 = 0) :
    accessValid (ADDR_DP + BitVec.ofNat 64 off) 2 = true := by
  rw [show ADDR_DP = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add]
  exact accessValid_of_nat _ 2
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)

private theorem accessValid_ccap_byte {j : Nat} (hj : j < 8) :
    accessValid (ADDR_CCAP + BitVec.ofNat 64 j) 1 = true := by
  rw [show ADDR_CCAP = BitVec.ofNat 64 0x1320 by rfl, bv_ofNat_add]
  exact accessValid_of_nat _ 1
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
    (by omega)

private theorem accessValid_digits_byte {n : Nat} (hn : n < 24) :
    accessValid (ADDR_DIGITS + BitVec.ofNat 64 n) 1 = true := by
  rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add]
  exact accessValid_of_nat _ 1
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
    (by omega)

private theorem accessValid_ranks_hw {idx : Nat} (hidx : idx < 8) :
    accessValid (ADDR_RANKS + BitVec.ofNat 64 (2 * idx)) 2 = true := by
  rw [show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add]
  exact accessValid_of_nat _ 2
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)

private theorem digits_addr_ne {a b : Nat} (ha : a < 24) (hb : b < 24) (hne : a ≠ b) :
    ADDR_DIGITS + BitVec.ofNat 64 a ≠ ADDR_DIGITS + BitVec.ofNat 64 b := by
  intro heq
  have h1 := congrArg BitVec.toNat heq
  rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1
  omega

private theorem dp_addr_ne {a b : Nat} (ha : a < 512) (hb : b < 512) (hne : a ≠ b) :
    ADDR_DP + BitVec.ofNat 64 a ≠ ADDR_DP + BitVec.ofNat 64 b := by
  intro heq
  have h1 := congrArg BitVec.toNat heq
  rw [show ADDR_DP = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1
  omega

private theorem ranks_addr_ne {a b : Nat} (ha : a < 8) (hb : b < 8) (hne : a ≠ b) :
    ADDR_RANKS + BitVec.ofNat 64 (2 * a) ≠ ADDR_RANKS + BitVec.ofNat 64 (2 * b) := by
  intro heq
  have h1 := congrArg BitVec.toNat heq
  rw [show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1
  omega

private theorem getHalfword_of_zero_mem {s : MachineState} {a : Word}
    (hz : s.getMem (alignToDword a) = 0#64) :
    s.getHalfword a = 0#16 := by
  unfold MachineState.getHalfword
  rw [hz]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [extractHalfword_getLsbD]

private theorem bgsDp_le_N : ∀ m ≤ 7, ∀ rem ≤ BGS_E, bgsDp m rem ≤ BGS_N := by
  have hfast : ∀ m < 8, ∀ rem < 18, (bgsDpFast m).getD rem 0 ≤ BGS_N := by decide
  intro m hm rem hrem
  rw [bgsDp_eq_fast m rem hrem]
  exact hfast m (by omega) rem (by unfold BGS_E at hrem; omega)

private theorem bv_ofNat_shl5_eq {k : Nat} (_hk : 32 * k < 2 ^ 64) :
    (BitVec.ofNat 64 k <<< ((5#64 : Word).toNat % 64)) = BitVec.ofNat 64 (32 * k) := by
  simpa [show (5#64 : Word).toNat % 64 = 5 by rfl, show 2 ^ 5 = 32 by decide, Nat.mul_comm] using bv_ofNat_shl k 5

private theorem bv_ofNat_shl6_eq {k : Nat} (_hk : 64 * k < 2 ^ 64) :
    (BitVec.ofNat 64 k <<< ((6#64 : Word).toNat % 64)) = BitVec.ofNat 64 (64 * k) := by
  simpa [show (6#64 : Word).toNat % 64 = 6 by rfl, show 2 ^ 6 = 64 by decide, Nat.mul_comm] using bv_ofNat_shl k 6

private theorem bv_ofNat_shl1_eq {k : Nat} (_hk : 2 * k < 2 ^ 64) :
    (BitVec.ofNat 64 k <<< ((1#64 : Word).toNat % 64)) = BitVec.ofNat 64 (2 * k) := by
  simpa [show (1#64 : Word).toNat % 64 = 1 by rfl, show 2 ^ 1 = 2 by decide, Nat.mul_comm] using bv_ofNat_shl k 1

private theorem bv_ofNat_shl7_eq {k : Nat} :
    (BitVec.ofNat 64 k <<< ((7#64 : Word).toNat % 64)) = BitVec.ofNat 64 (128 * k) := by
  simpa [show (7#64 : Word).toNat % 64 = 7 by rfl, show 2 ^ 7 = 128 by decide, Nat.mul_comm] using bv_ofNat_shl k 7

private theorem bgsCap_val_lt_256 (j : Nat) : bgsCap j < 256 := by
  have h := bgsCap_le_nine j; omega

/-! ============================================================================
    SECTION 1: `bgs_build_dp` (`41` insns, shared between `sign` and `verify`)
    ============================================================================ -/

/-- `ADDR_DP + 64*m + 2*rem` holds `bgsDp m rem` as a 16-bit unsigned halfword (`m ≤ 7, rem ≤ 16`). -/
def BgsDpTableAt (s : MachineState) : Prop :=
  ∀ m ≤ 7, ∀ rem ≤ BGS_E,
    (s.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * m + 2 * rem))).toNat = bgsDp m rem

/-- Exact set of registers clobbered by `bgs_build_dp`. -/
def bgsBuildDpClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29, .x30, .x31]

/-- Memory range written by `bgs_build_dp`: `ADDR_DP[0..512)` (`[0x1400, 0x1600)`). -/
def bgsBuildDpMem : List (Nat × Nat) := [(0x1400, 0x1600)]

private def bdpBlkInit      : List (BitVec 32) := (bgsBuildDpCode.drop 0).take 3
private def bdpBlkZeroA     : List (BitVec 32) := (bgsBuildDpCode.drop 3).take 2
private def bdpBlkZeroB     : List (BitVec 32) := (bgsBuildDpCode.drop 6).take 1
private def bdpBlkOneInit   : List (BitVec 32) := (bgsBuildDpCode.drop 7).take 1
private def bdpBlkLoopInit  : List (BitVec 32) := (bgsBuildDpCode.drop 9).take 5
private def bdpBlkMAddr     : List (BitVec 32) := (bgsBuildDpCode.drop 14).take 2
private def bdpBlkSZero     : List (BitVec 32) := (bgsBuildDpCode.drop 17).take 1
private def bdpBlkSInit     : List (BitVec 32) := (bgsBuildDpCode.drop 18).take 2
private def bdpBlkDAddr     : List (BitVec 32) := (bgsBuildDpCode.drop 20).take 6
private def bdpBlkDStep1    : List (BitVec 32) := (bgsBuildDpCode.drop 27).take 3
private def bdpBlkDStep2    : List (BitVec 32) := (bgsBuildDpCode.drop 30).take 1
private def bdpBlkStoreAddr : List (BitVec 32) := (bgsBuildDpCode.drop 31).take 4
private def bdpBlkSNext     : List (BitVec 32) := (bgsBuildDpCode.drop 36).take 2
private def bdpBlkMNext     : List (BitVec 32) := (bgsBuildDpCode.drop 38).take 2

shrincs_block bdpSymInit      := symRun {} bdpBlkInit 0x1000#64 6
shrincs_block bdpSymZeroA     := symRun {} bdpBlkZeroA 0x1000#64 4
shrincs_block bdpSymZeroB     := symRun {} bdpBlkZeroB 0x1000#64 4
shrincs_block bdpSymOneInit   := symRun {} bdpBlkOneInit 0x1000#64 4
shrincs_block bdpSymLoopInit  := symRun {} bdpBlkLoopInit 0x1000#64 8
shrincs_block bdpSymMAddr     := symRun {} bdpBlkMAddr 0x1000#64 4
shrincs_block bdpSymSZero     := symRun {} bdpBlkSZero 0x1000#64 4
shrincs_block bdpSymSInit     := symRun {} bdpBlkSInit 0x1000#64 4
shrincs_block bdpSymDAddr     := symRun {} bdpBlkDAddr 0x1000#64 8
shrincs_block bdpSymDStep1    := symRun {} bdpBlkDStep1 0x1000#64 6
shrincs_block bdpSymDStep2    := symRun {} bdpBlkDStep2 0x1000#64 4
shrincs_block bdpSymStoreAddr := symRun {} bdpBlkStoreAddr 0x1000#64 6
shrincs_block bdpSymSNext     := symRun {} bdpBlkSNext 0x1000#64 4
shrincs_block bdpSymMNext     := symRun {} bdpBlkMNext 0x1000#64 4

private theorem bdpIndepInit      : allPcIndep bdpBlkInit = true := rfl
private theorem bdpIndepZeroA     : allPcIndep bdpBlkZeroA = true := rfl
private theorem bdpIndepZeroB     : allPcIndep bdpBlkZeroB = true := rfl
private theorem bdpIndepOneInit   : allPcIndep bdpBlkOneInit = true := rfl
private theorem bdpIndepLoopInit  : allPcIndep bdpBlkLoopInit = true := rfl
private theorem bdpIndepMAddr     : allPcIndep bdpBlkMAddr = true := rfl
private theorem bdpIndepSZero     : allPcIndep bdpBlkSZero = true := rfl
private theorem bdpIndepSInit     : allPcIndep bdpBlkSInit = true := rfl
private theorem bdpIndepDAddr     : allPcIndep bdpBlkDAddr = true := rfl
private theorem bdpIndepDStep1    : allPcIndep bdpBlkDStep1 = true := rfl
private theorem bdpIndepDStep2    : allPcIndep bdpBlkDStep2 = true := rfl
private theorem bdpIndepStoreAddr : allPcIndep bdpBlkStoreAddr = true := rfl
private theorem bdpIndepSNext     : allPcIndep bdpBlkSNext = true := rfl
private theorem bdpIndepMNext     : allPcIndep bdpBlkMNext = true := rfl

private theorem bdpPresInit      : regFilePreserved [.x5, .x6] bdpSymInit.res.st.regs = true := rfl
private theorem bdpPresZeroA     : regFilePreserved [.x6, .x7] bdpSymZeroA.res.st.regs = true := rfl
private theorem bdpPresZeroB     : regFilePreserved [] bdpSymZeroB.res.st.regs = true := rfl
private theorem bdpPresOneInit   : regFilePreserved [.x6] bdpSymOneInit.res.st.regs = true := rfl
private theorem bdpPresLoopInit  : regFilePreserved [.x6, .x10, .x11, .x13] bdpSymLoopInit.res.st.regs = true := rfl
private theorem bdpPresMAddr     : regFilePreserved [.x7] bdpSymMAddr.res.st.regs = true := rfl
private theorem bdpPresSZero     : regFilePreserved [.x7] bdpSymSZero.res.st.regs = true := rfl
private theorem bdpPresSInit     : regFilePreserved [.x28, .x29] bdpSymSInit.res.st.regs = true := rfl
private theorem bdpPresDAddr     : regFilePreserved [.x30, .x31] bdpSymDAddr.res.st.regs = true := rfl
private theorem bdpPresDStep1    : regFilePreserved [.x28, .x29] bdpSymDStep1.res.st.regs = true := rfl
private theorem bdpPresDStep2    : regFilePreserved [] bdpSymDStep2.res.st.regs = true := rfl
private theorem bdpPresStoreAddr : regFilePreserved [.x30, .x31] bdpSymStoreAddr.res.st.regs = true := rfl
private theorem bdpPresSNext     : regFilePreserved [.x7] bdpSymSNext.res.st.regs = true := rfl
private theorem bdpPresMNext     : regFilePreserved [.x6] bdpSymMNext.res.st.regs = true := rfl

private theorem bdpMemNilInit      : bdpSymInit.res.st.mem = [] := rfl
private theorem bdpMemNilZeroA     : bdpSymZeroA.res.st.mem = [] := rfl
private theorem bdpMemNilZeroB     : bdpSymZeroB.res.st.mem = [] := rfl
private theorem bdpMemNilOneInit   : bdpSymOneInit.res.st.mem = [] := rfl
private theorem bdpMemNilLoopInit  : bdpSymLoopInit.res.st.mem = [] := rfl
private theorem bdpMemNilMAddr     : bdpSymMAddr.res.st.mem = [] := rfl
private theorem bdpMemNilSZero     : bdpSymSZero.res.st.mem = [] := rfl
private theorem bdpMemNilSInit     : bdpSymSInit.res.st.mem = [] := rfl
private theorem bdpMemNilDAddr     : bdpSymDAddr.res.st.mem = [] := rfl
private theorem bdpMemNilDStep1    : bdpSymDStep1.res.st.mem = [] := rfl
private theorem bdpMemNilDStep2    : bdpSymDStep2.res.st.mem = [] := rfl
private theorem bdpMemNilStoreAddr : bdpSymStoreAddr.res.st.mem = [] := rfl
private theorem bdpMemNilSNext     : bdpSymSNext.res.st.mem = [] := rfl
private theorem bdpMemNilMNext     : bdpSymMNext.res.st.mem = [] := rfl

private theorem decode_sd_x7_x0_0    : decodeInstruction 0x0003b023#32 = some (.base (.SD .x7 .x0 0#12)) := rfl
private theorem decode_sh_x5_x6_0    : decodeInstruction 0x00629023#32 = some (.base (.SH .x5 .x6 0#12)) := rfl
private theorem decode_lbu_x12_x7_0  : decodeInstruction 0x0003c603#32 = some (.base (.LBU .x12 .x7 0#12)) := rfl
private theorem decode_lhu_x30_x30_0 : decodeInstruction 0x000f5f03#32 = some (.base (.LHU .x30 .x30 0#12)) := rfl
private theorem decode_sh_x30_x28_0  : decodeInstruction 0x01cf1023#32 = some (.base (.SH .x30 .x28 0#12)) := rfl

private theorem steps_of_sd {image : Image} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.SD rs1 rs2 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 8 = true) :
    Steps image s 1 1 ((s.setMem (s.getReg rs1 + signExtend12 off) (s.getReg rs2)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.SD rs1 rs2 off)) =
      some ((s.setMem (s.getReg rs1 + signExtend12 off) (s.getReg rs2)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

private theorem setHalfword_dp_mem (s : MachineState) {off : Nat} (hoff : off + 2 ≤ 512) (h : BitVec 16) :
    MemEqOutside bgsBuildDpMem s (s.setHalfword (ADDR_DP + BitVec.ofNat 64 off) h) := by
  apply setHalfword_memEqOutside
  intro addr haddr heq
  have h1 := haddr (0x1400, 0x1600) (by simp [bgsBuildDpMem])
  rw [heq, alignToDword_toNat, show ADDR_DP = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega)] at h1
  omega

/-- Zeroing loop `bdp_z`: zeroes `k + 1` 8-byte dwords `[0x1400, 0x1400 + 8*(k+1))`. -/
private theorem bdp_zero_loop {image : Image} {base : Word}
    (hcode : CodeAt image base bgsBuildDpCode)
    (hsubZeroA : CodeAt image (base + BitVec.ofNat 64 (4 * 3)) bdpBlkZeroA)
    (hsubZeroB : CodeAt image (base + BitVec.ofNat 64 (4 * 6)) bdpBlkZeroB)
    (hsd_code  : bgsBuildDpCode[5]? = some 0x0003b023#32) :
    ∀ (k : Nat) (s : MachineState), k < 64 →
      s.pc = base + BitVec.ofNat 64 (4 * 3) →
      s.getReg .x5 = ADDR_DP →
      s.getReg .x6 = BitVec.ofNat 64 (8 * (k + 1)) →
      ∃ t : MachineState,
        Steps image s (4 * (k + 1)) (4 * (k + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 7) ∧
        t.getReg .x5 = ADDR_DP ∧
        (∀ j ≤ k, t.getMem (ADDR_DP + BitVec.ofNat 64 (8 * j)) = 0#64) ∧
        RegsPreserved [.x6, .x7] s t ∧
        (∀ a : Word, (a.toNat < 0x1400 ∨ 0x1400 + 8 * (k + 1) ≤ a.toNat) → t.getMem a = s.getMem a) := by
  intro k
  induction k with
  | zero =>
    intro s _ hpc hx5 hx6
    have hsub8 : BitVec.ofNat 64 (8 * (0 + 1)) + 0xfffffffffffffff8#64 = 0#64 :=
      bv_ofNat_add_neg8 (n := 8) (by decide) (by decide)
    -- 1. bdpBlkZeroA (2 steps): x6 = 0, x7 = ADDR_DP
    have hstA := symRun_reloc bdpSymZeroA bdpIndepZeroA hsubZeroA s hpc trivial
    set s1 := bdpSymZeroA.res.st.toState s
      (bdpSymZeroA.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 3) - 0x1000#64))
    have hregs1 : RegsPreserved [.x6, .x7] s s1 := SymState.regsPreserved bdpPresZeroA s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bdpMemNilZeroA s _
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 5) := by
      simp only [s1, SymState.toState_pc, bdpSymZeroA.res, E.eval, BinOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 3)) 8#64
    have hs1_x6 : s1.getReg .x6 = 0#64 := by
      simp only [s1, SymState.toState_getReg, bdpSymZeroA.res, RegFile.get, E.eval, BinOp.eval, hx6, hsub8]
    have hs1_x7 : s1.getReg .x7 = ADDR_DP := by
      simp only [s1, SymState.toState_getReg, bdpSymZeroA.res, RegFile.get, E.eval, BinOp.eval, hx5, hx6]
      rw [BitVec.add_assoc, hsub8, BitVec.add_zero]
    -- 2. sd x0, 0(x7) (1 step)
    have hfetch_sd : fetch image s1 = some (.base (.SD .x7 .x0 0#12)) := by
      rw [CodeAt.fetch_at hcode 5 0x0003b023#32 hsd_code s1 hs1_pc, decode_sd_x7_x0_0]
    have hvalid_sd : accessValid (s1.getReg .x7 + signExtend12 0#12) 8 = true := by
      rw [hs1_x7, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact accessValid_of_nat _ 8 (by decide) (by decide)
    have hstSd := steps_of_sd hfetch_sd hvalid_sd
    set s2 := (s1.setMem (s1.getReg .x7 + signExtend12 0#12) (s1.getReg .x0)).setPC (s1.pc + 4#64)
    have hregs2 : RegsPreserved [.x6, .x7] s s2 := fun r hr => hregs1 r hr
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 6) := by
      simp only [s2, pc_setPC, hs1_pc]
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
    have hs2_x6 : s2.getReg .x6 = 0#64 := hs1_x6
    have hs2_m0 : s2.getMem (ADDR_DP + BitVec.ofNat 64 0) = 0#64 := by
      simp only [s2, MachineState.getMem_setPC, hs1_x7, show signExtend12 0#12 = 0#64 by rfl,
        show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      rw [MachineState.getMem_setMem_eq]
      simp [MachineState.getReg]
    have hs2_mne : ∀ a : Word, a ≠ ADDR_DP → s2.getMem a = s.getMem a := by
      intro a hne
      simp only [s2, MachineState.getMem_setPC, hs1_x7, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [MachineState.getMem_setMem_ne hne, hmem1]
    -- 3. bdpBlkZeroB (1 step): bnez x6, bdp_z (not taken)
    have hstB := symRun_reloc bdpSymZeroB bdpIndepZeroB hsubZeroB s2 hs2_pc trivial
    set t := bdpSymZeroB.res.st.toState s2
      (bdpSymZeroB.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 6) - 0x1000#64))
    have hregs3 : RegsPreserved [.x6, .x7] s t :=
      hregs2.trans (SymState.regsPreserved bdpPresZeroB s2 _) (fun _ h => h) (by simp)
    have hmem3 : ∀ a, t.getMem a = s2.getMem a := SymState.memEq_of_nil bdpMemNilZeroB s2 _
    have ht_pc : t.pc = base + BitVec.ofNat 64 (4 * 7) := by
      simp only [t, SymState.toState_pc, bdpSymZeroB.res, E.eval, CmpOp.eval, hs2_x6,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 6)) 4#64
    refine ⟨t, Steps.of_eq ((hstA.trans hstSd).trans hstB) rfl rfl, ht_pc,
      (hregs3 .x5 (by decide)).trans hx5,
      fun j hj => by
        have hjeq : j = 0 := by omega
        subst hjeq
        exact (hmem3 _).trans hs2_m0,
      hregs3,
      fun a ha => by
        have hne : a ≠ ADDR_DP := by intro heq; rw [heq] at ha; simp [ADDR_DP] at ha
        exact (hmem3 a).trans (hs2_mne a hne)⟩
  | succ k ih =>
    intro s hk hpc hx5 hx6
    have hsub8 : BitVec.ofNat 64 (8 * (k + 1 + 1)) + 0xfffffffffffffff8#64 =
        BitVec.ofNat 64 (8 * (k + 1)) := by
      simpa [show 8 * (k + 1 + 1) - 8 = 8 * (k + 1) by omega] using
        bv_ofNat_add_neg8 (n := 8 * (k + 1 + 1)) (by omega) (by omega)
    have haddr : ADDR_DP + BitVec.ofNat 64 (8 * (k + 1)) = BitVec.ofNat 64 (0x1400 + 8 * (k + 1)) := by
      rw [show ADDR_DP = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add]
    -- 1. bdpBlkZeroA (2 steps)
    have hstA := symRun_reloc bdpSymZeroA bdpIndepZeroA hsubZeroA s hpc trivial
    set s1 := bdpSymZeroA.res.st.toState s
      (bdpSymZeroA.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 3) - 0x1000#64))
    have hregs1 : RegsPreserved [.x6, .x7] s s1 := SymState.regsPreserved bdpPresZeroA s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bdpMemNilZeroA s _
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 5) := by
      simp only [s1, SymState.toState_pc, bdpSymZeroA.res, E.eval, BinOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 3)) 8#64
    have hs1_x6 : s1.getReg .x6 = BitVec.ofNat 64 (8 * (k + 1)) := by
      simp only [s1, SymState.toState_getReg, bdpSymZeroA.res, RegFile.get, E.eval, BinOp.eval, hx6, hsub8]
    have hs1_x7 : s1.getReg .x7 = ADDR_DP + BitVec.ofNat 64 (8 * (k + 1)) := by
      simp only [s1, SymState.toState_getReg, bdpSymZeroA.res, RegFile.get, E.eval, BinOp.eval, hx5, hx6]
      rw [BitVec.add_assoc, hsub8]
    -- 2. sd x0, 0(x7) (1 step)
    have hfetch_sd : fetch image s1 = some (.base (.SD .x7 .x0 0#12)) := by
      rw [CodeAt.fetch_at hcode 5 0x0003b023#32 hsd_code s1 hs1_pc, decode_sd_x7_x0_0]
    have hvalid_sd : accessValid (s1.getReg .x7 + signExtend12 0#12) 8 = true := by
      rw [hs1_x7, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero, haddr]
      exact accessValid_of_nat _ 8
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    have hstSd := steps_of_sd hfetch_sd hvalid_sd
    set s2 := (s1.setMem (s1.getReg .x7 + signExtend12 0#12) (s1.getReg .x0)).setPC (s1.pc + 4#64)
    have hregs2 : RegsPreserved [.x6, .x7] s s2 := fun r hr => hregs1 r hr
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 6) := by
      simp only [s2, pc_setPC, hs1_pc]
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
    have hs2_x6 : s2.getReg .x6 = BitVec.ofNat 64 (8 * (k + 1)) := hs1_x6
    have hs2_meq : s2.getMem (ADDR_DP + BitVec.ofNat 64 (8 * (k + 1))) = 0#64 := by
      simp only [s2, MachineState.getMem_setPC, hs1_x7, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [MachineState.getMem_setMem_eq]
      simp [MachineState.getReg]
    have hs2_mne : ∀ a : Word, a ≠ ADDR_DP + BitVec.ofNat 64 (8 * (k + 1)) → s2.getMem a = s.getMem a := by
      intro a hne
      simp only [s2, MachineState.getMem_setPC, hs1_x7, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [MachineState.getMem_setMem_ne hne, hmem1]
    -- 3. bdpBlkZeroB (1 step): bnez x6, bdp_z (taken!)
    have hstB := symRun_reloc bdpSymZeroB bdpIndepZeroB hsubZeroB s2 hs2_pc trivial
    set s3 := bdpSymZeroB.res.st.toState s2
      (bdpSymZeroB.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 6) - 0x1000#64))
    have hregs3 : RegsPreserved [.x6, .x7] s s3 :=
      hregs2.trans (SymState.regsPreserved bdpPresZeroB s2 _) (fun _ h => h) (by simp)
    have hmem3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil bdpMemNilZeroB s2 _
    have hne0 : (BitVec.ofNat 64 (8 * (k + 1)) != 0#64) = true := by
      rw [bne_iff_ne]; intro heq
      have h1 := congrArg BitVec.toNat heq
      rw [bv_ofNat_toNat_of_lt (by omega)] at h1
      simp only [BitVec.toNat_ofNat] at h1; omega
    have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 3) := by
      simp only [s3, SymState.toState_pc, bdpSymZeroB.res, E.eval, CmpOp.eval, hs2_x6, hne0, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 6)) 0xfffffffffffffff4#64
    have hs3_x5 : s3.getReg .x5 = ADDR_DP := (hregs3 .x5 (by decide)).trans hx5
    have hs3_x6 : s3.getReg .x6 = BitVec.ofNat 64 (8 * (k + 1)) :=
      (SymState.regsPreserved bdpPresZeroB s2 _ .x6 (by decide)).trans hs2_x6
    obtain ⟨t, hstTail, htpc, htx5, htmem, hrtail, hmout⟩ :=
      ih s3 (by omega) hs3_pc hs3_x5 hs3_x6
    refine ⟨t, Steps.of_eq (((hstA.trans hstSd).trans hstB).trans hstTail) (by simp only [bdpSymZeroA.res, bdpSymZeroB.res]; try omega) (by simp only [bdpSymZeroA.res, bdpSymZeroB.res]; try omega),
      htpc, htx5, ?_,
      hregs3.trans hrtail (fun _ h => h) (fun _ h => h), ?_⟩
    · intro j hj
      by_cases hjk : j ≤ k
      · exact htmem j hjk
      · have hjeq : j = k + 1 := by omega
        subst hjeq
        have hgt : 0x1400 + 8 * (k + 1) ≤ (ADDR_DP + BitVec.ofNat 64 (8 * (k + 1))).toNat := by
          rw [haddr, bv_ofNat_toNat_of_lt (by omega)]
        exact (hmout _ (Or.inr hgt)).trans ((hmem3 _).trans hs2_meq)
    · intro a ha
      have hgt_small : a.toNat < 0x1400 ∨ 0x1400 + 8 * (k + 1) ≤ a.toNat := by omega
      have hne : a ≠ ADDR_DP + BitVec.ofNat 64 (8 * (k + 1)) := by
        intro heq; rw [heq, haddr, bv_ofNat_toNat_of_lt (by omega)] at ha; omega
      exact (hmout a hgt_small).trans ((hmem3 a).trans (hs2_mne a hne))

/-- Inner `d` summation loop `bdp_d` (`words 20..30`, exits at `word 31`). -/
private theorem bdp_d_loop {image : Image} {base : Word}
    (hcode : CodeAt image base bgsBuildDpCode)
    (hsubDAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 20)) bdpBlkDAddr)
    (hsubDStep1 : CodeAt image (base + BitVec.ofNat 64 (4 * 27)) bdpBlkDStep1)
    (hsubDStep2 : CodeAt image (base + BitVec.ofNat 64 (4 * 30)) bdpBlkDStep2)
    (hlhu_code : bgsBuildDpCode[26]? = some 0x000f5f03#32)
    (m sIdx cap : Nat) (hm1 : 1 ≤ m) (hm7 : m ≤ 7) (hsIdx : sIdx ≤ BGS_E) (hcap : cap ≤ 9) :
    ∀ (fuel d acc : Nat) (s : MachineState),
      d + fuel = min cap sIdx + 1 →
      1 ≤ fuel →
      acc + (∑ k ∈ Finset.range fuel, bgsDp (m - 1) (sIdx - (d + k))) < 2 ^ 16 →
      (∀ rem ≤ BGS_E, (s.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * (m - 1) + 2 * rem))).toNat =
        bgsDp (m - 1) rem) →
      s.pc = base + BitVec.ofNat 64 (4 * 20) →
      s.getReg .x5 = ADDR_DP →
      s.getReg .x6 = BitVec.ofNat 64 m →
      s.getReg .x7 = BitVec.ofNat 64 sIdx →
      s.getReg .x12 = BitVec.ofNat 64 cap →
      s.getReg .x28 = BitVec.ofNat 64 acc →
      s.getReg .x29 = BitVec.ofNat 64 d →
      ∃ (k c : Nat) (t : MachineState),
        k ≤ 11 * fuel ∧ c ≤ 11 * fuel ∧
        Steps image s k c t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 31) ∧
        t.getReg .x28 = BitVec.ofNat 64 (acc + ∑ k ∈ Finset.range fuel, bgsDp (m - 1) (sIdx - (d + k))) ∧
        RegsPreserved [.x28, .x29, .x30, .x31] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro fuel
  induction fuel with
  | zero => intro d acc s _ hpos; omega
  | succ fuel ih =>
    intro d acc s hdf _ hlt hrow hpc hx5 hx6 hx7 hx12 hx28 hx29
    have hd_le_cap : d ≤ cap := by omega
    have hd_le_s : d ≤ sIdx := by omega
    have hsd_le : sIdx - d ≤ BGS_E := by omega
    have hoff_lt : 64 * (m - 1) + 2 * (sIdx - d) + 2 ≤ 512 := by unfold BGS_E at hsIdx; omega
    -- 1. bdpBlkDAddr (6 steps): compute x30 = ADDR_DP + 32*(m-1) + 2*(sIdx - d)
    have hstAddr := symRun_reloc bdpSymDAddr bdpIndepDAddr hsubDAddr s hpc trivial
    set s1 := bdpSymDAddr.res.st.toState s
      (bdpSymDAddr.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 20) - 0x1000#64))
    have hregs1 : RegsPreserved [.x30, .x31] s s1 := SymState.regsPreserved bdpPresDAddr s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bdpMemNilDAddr s _
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 26) := by
      simp only [s1, SymState.toState_pc, bdpSymDAddr.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 20)) 0x18#64
    have hm_sub : BitVec.ofNat 64 m + 0xffffffffffffffff#64 = BitVec.ofNat 64 (m - 1) := by
      have := bv_ofNat_add_neg1 (n := m - 1) (by omega)
      rwa [show m - 1 + 1 = m by omega] at this
    have hs_sub : BitVec.ofNat 64 sIdx - BitVec.ofNat 64 d = BitVec.ofNat 64 (sIdx - d) :=
      bv_ofNat_sub hd_le_s (by unfold BGS_E at hsIdx; omega)
    have hs1_x30 : s1.getReg .x30 = ADDR_DP + BitVec.ofNat 64 (64 * (m - 1) + 2 * (sIdx - d)) := by
      simp only [s1, SymState.toState_getReg, bdpSymDAddr.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hx5, hx6, hx7, hx29,
        hm_sub, hs_sub]
      rw [bv_ofNat_shl6_eq (by omega), bv_ofNat_shl1_eq (by unfold BGS_E at hsIdx; omega), bv_ofNat_add]
    -- 2. lhu x30, 0(x30) (1 step)
    have hfetch_lhu : fetch image s1 = some (.base (.LHU .x30 .x30 0#12)) := by
      rw [CodeAt.fetch_at hcode 26 0x000f5f03#32 hlhu_code s1 hs1_pc, decode_lhu_x30_x30_0]
    have hvalid_lhu : accessValid (s1.getReg .x30 + signExtend12 0#12) 2 = true := by
      rw [hs1_x30, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact accessValid_dp_hw hoff_lt (by omega)
    have hstLhu := Steps.of_lhu hfetch_lhu hvalid_lhu
    set s2 := (s1.setReg .x30 ((s1.getHalfword (s1.getReg .x30 + signExtend12 0#12)).zeroExtend 64)).setPC
      (s1.pc + 4#64)
    have hregs2 : RegsPreserved [.x30, .x31] s s2 :=
      hregs1.trans ((setReg_regsPreserved (by decide : .x30 ∈ [.x30, .x31]) s1 _).trans
        (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)) (fun _ h => h) (fun _ h => h)
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => by
      simp only [s2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 27) := by
      simp only [s2, pc_setPC, hs1_pc]
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
    have hs2_x30 : s2.getReg .x30 = BitVec.ofNat 64 (bgsDp (m - 1) (sIdx - d)) := by
      simp only [s2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x30) (by decide),
        hs1_x30, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      apply BitVec.eq_of_toNat_eq
      rw [bv_zeroExtend16_toNat, show s1.getHalfword _ = s.getHalfword _ by
        unfold MachineState.getHalfword; rw [hmem1]]
      rw [hrow (sIdx - d) hsd_le]
      have hdp_le : bgsDp (m - 1) (sIdx - d) ≤ BGS_N := bgsDp_le_N (m - 1) (by omega) (sIdx - d) hsd_le
      rw [bv_ofNat_toNat_of_lt (by unfold BGS_N at hdp_le; omega)]
    -- 3. bdpBlkDStep1 (3 steps): x28 := acc + val, x29 := d + 1, blt x12 x29 bdp_d_end
    have hstStep1 := symRun_reloc bdpSymDStep1 bdpIndepDStep1 hsubDStep1 s2 hs2_pc trivial
    set s3 := bdpSymDStep1.res.st.toState s2
      (bdpSymDStep1.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 27) - 0x1000#64))
    have hregs3 : RegsPreserved [.x28, .x29, .x30, .x31] s s3 :=
      hregs2.trans (SymState.regsPreserved bdpPresDStep1 s2 _) (by decide) (by decide)
    have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil bdpMemNilDStep1 s2 _ a).trans (hmem2 a)
    have hs2_x12 : s2.getReg .x12 = BitVec.ofNat 64 cap := (hregs2 .x12 (by decide)).trans hx12
    have hs2_x28 : s2.getReg .x28 = BitVec.ofNat 64 acc := (hregs2 .x28 (by decide)).trans hx28
    have hs2_x29 : s2.getReg .x29 = BitVec.ofNat 64 d := (hregs2 .x29 (by decide)).trans hx29
    have hacc_add : BitVec.ofNat 64 acc + BitVec.ofNat 64 (bgsDp (m - 1) (sIdx - d)) =
        BitVec.ofNat 64 (acc + bgsDp (m - 1) (sIdx - d)) := bv_ofNat_add _ _
    have hd_add : BitVec.ofNat 64 d + 1#64 = BitVec.ofNat 64 (d + 1) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
    have hs3_x28 : s3.getReg .x28 = BitVec.ofNat 64 (acc + bgsDp (m - 1) (sIdx - d)) := by
      simp only [s3, SymState.toState_getReg, bdpSymDStep1.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs2_x28, hs2_x30, hacc_add]
    have hs3_x29 : s3.getReg .x29 = BitVec.ofNat 64 (d + 1) := by
      simp only [s3, SymState.toState_getReg, bdpSymDStep1.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs2_x29, hd_add]
    have hbr1 : BitVec.slt (BitVec.ofNat 64 cap) (BitVec.ofNat 64 (d + 1)) = decide (cap < d + 1) :=
      bv_ofNat_slt (by omega) (by omega)
    have hsum_split :
        acc + (∑ k ∈ Finset.range (fuel + 1), bgsDp (m - 1) (sIdx - (d + k))) =
        (acc + bgsDp (m - 1) (sIdx - d)) +
          ∑ k ∈ Finset.range fuel, bgsDp (m - 1) (sIdx - (d + 1 + k)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      have hsh : (∑ k ∈ Finset.range fuel, bgsDp (m - 1) (sIdx - (d + (k + 1)))) =
          ∑ k ∈ Finset.range fuel, bgsDp (m - 1) (sIdx - (d + 1 + k)) :=
        Finset.sum_congr rfl fun k _ => by rw [show d + (k + 1) = d + 1 + k by omega]
      rw [hsh]; omega
    by_cases hcap_end : cap < d + 1
    · have hfuel0 : fuel = 0 := by omega
      subst hfuel0
      have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 31) := by
        simp only [s3, SymState.toState_pc, bdpSymDStep1.res, E.eval, BinOp.eval, CmpOp.eval, hs2_x12, hs2_x29, hd_add,
          hbr1, hcap_end, decide_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 27)) 0x10#64
      refine ⟨10, 10, s3, by omega, by omega,
        Steps.of_eq ((hstAddr.trans hstLhu).trans hstStep1) rfl rfl,
        hs3_pc, by rw [hsum_split]; simp [hs3_x28], hregs3, hmem3⟩
    · have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 30) := by
        simp only [s3, SymState.toState_pc, bdpSymDStep1.res, E.eval, BinOp.eval, CmpOp.eval, hs2_x12, hs2_x29, hd_add,
          hbr1, hcap_end, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 27)) 0xc#64
      -- 4. bdpBlkDStep2 (1 step): bge t2, t4, bdp_d
      have hstStep2 := symRun_reloc bdpSymDStep2 bdpIndepDStep2 hsubDStep2 s3 hs3_pc trivial
      set s4 := bdpSymDStep2.res.st.toState s3
        (bdpSymDStep2.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 30) - 0x1000#64))
      have hregs4 : RegsPreserved [.x28, .x29, .x30, .x31] s s4 :=
        hregs3.trans (SymState.regsPreserved bdpPresDStep2 s3 _) (fun _ h => h) (by simp)
      have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a =>
        (SymState.memEq_of_nil bdpMemNilDStep2 s3 _ a).trans (hmem3 a)
      have hs3_x7 : s3.getReg .x7 = BitVec.ofNat 64 sIdx := (hregs3 .x7 (by decide)).trans hx7
      have hbr2 : (!BitVec.slt (BitVec.ofNat 64 sIdx) (BitVec.ofNat 64 (d + 1))) = decide (d + 1 ≤ sIdx) := by
        rw [bv_ofNat_slt (by unfold BGS_E at hsIdx; omega) (by omega)]
        by_cases h : d + 1 ≤ sIdx
        · simp [h, show ¬ (sIdx < d + 1) by omega]
        · simp [h, show sIdx < d + 1 by omega]
      by_cases hs_cont : d + 1 ≤ sIdx
      · have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 20) := by
          simp only [s4, SymState.toState_pc, bdpSymDStep2.res, E.eval, BinOp.eval, CmpOp.eval, hs3_x7, hs3_x29,
            hbr2, hs_cont, decide_true, ↓reduceIte]
          simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 30)) 0xffffffffffffffd8#64
        obtain ⟨kt, ct, t, hkt, hct, hstTail, htpc, htx28, hrtail, htmem⟩ :=
          ih (d + 1) (acc + bgsDp (m - 1) (sIdx - d)) s4 (by omega) (by omega)
            (by omega)
            (fun rem hrem => by unfold MachineState.getHalfword; rw [hmem4]; exact hrow rem hrem)
            hs4_pc ((hregs4 .x5 (by decide)).trans hx5) ((hregs4 .x6 (by decide)).trans hx6)
            ((hregs4 .x7 (by decide)).trans hx7) ((hregs4 .x12 (by decide)).trans hx12)
            ((SymState.regsPreserved bdpPresDStep2 s3 _ .x28 (by decide)).trans hs3_x28)
            ((SymState.regsPreserved bdpPresDStep2 s3 _ .x29 (by decide)).trans hs3_x29)
        refine ⟨11 + kt, 11 + ct, t, by omega, by omega,
          Steps.of_eq (((hstAddr.trans hstLhu).trans hstStep1).trans hstStep2 |>.trans hstTail)
            (by simp only [bdpSymDAddr.res, bdpSymDStep1.res, bdpSymDStep2.res]; try omega) (by simp only [bdpSymDAddr.res, bdpSymDStep1.res, bdpSymDStep2.res]; try omega),
          htpc, by rw [hsum_split]; exact htx28,
          hregs4.trans hrtail (fun _ h => h) (fun _ h => h),
          fun a => (htmem a).trans (hmem4 a)⟩
      · have hfuel0 : fuel = 0 := by omega
        subst hfuel0
        have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 31) := by
          simp only [s4, SymState.toState_pc, bdpSymDStep2.res, E.eval, BinOp.eval, CmpOp.eval, hs3_x7, hs3_x29,
            hbr2, hs_cont, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 30)) 4#64
        refine ⟨11, 11, s4, by omega, by omega,
          Steps.of_eq (((hstAddr.trans hstLhu).trans hstStep1).trans hstStep2) rfl rfl,
          hs4_pc,
          by rw [(SymState.regsPreserved bdpPresDStep2 s3 _ .x28 (by decide)).trans hs3_x28, hsum_split]; simp,
          hregs4, hmem4⟩

private theorem sum_min_eq_bgsDp (m sIdx : Nat) (hm1 : 1 ≤ m) (hm7 : m ≤ 7) :
    (∑ k ∈ Finset.range (min (bgsCap (7 - m)) sIdx + 1), bgsDp (m - 1) (sIdx - k)) =
      bgsDp m sIdx := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel, show 7 - (m' + 1) = 6 - m' by omega, bgsDp, convSpec]
  set cap := bgsCap (6 - m')
  by_cases hle : cap ≤ sIdx
  · rw [min_eq_left hle]
    apply Finset.sum_congr rfl; intro k hk
    have hk' : k ≤ sIdx := by have := Finset.mem_range.mp hk; omega
    simp [hk']
  · rw [min_eq_right (by omega : sIdx ≤ cap)]
    have hsplit : cap + 1 = (sIdx + 1) + (cap - sIdx) := by omega
    conv_rhs => rw [hsplit, Finset.sum_range_add]
    have htail : (∑ x ∈ Finset.range (cap - sIdx),
        if sIdx + 1 + x ≤ sIdx then bgsDp m' (sIdx - (sIdx + 1 + x)) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro x _; simp [show ¬ (sIdx + 1 + x ≤ sIdx) by omega]
    rw [htail, Nat.add_zero]
    apply Finset.sum_congr rfl; intro k hk
    have hk' : k ≤ sIdx := by have := Finset.mem_range.mp hk; omega
    simp [hk']

/-- Middle `s` loop `bdp_s` (`words 18..37`, fills row `m` for columns `sIdx..11`). -/
private theorem bdp_s_loop {image : Image} {base : Word}
    (hcode : CodeAt image base bgsBuildDpCode)
    (hsubSInit : CodeAt image (base + BitVec.ofNat 64 (4 * 18)) bdpBlkSInit)
    (hsubDAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 20)) bdpBlkDAddr)
    (hsubDStep1 : CodeAt image (base + BitVec.ofNat 64 (4 * 27)) bdpBlkDStep1)
    (hsubDStep2 : CodeAt image (base + BitVec.ofNat 64 (4 * 30)) bdpBlkDStep2)
    (hsubStoreAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 31)) bdpBlkStoreAddr)
    (hsubSNext : CodeAt image (base + BitVec.ofNat 64 (4 * 36)) bdpBlkSNext)
    (hlhu_code : bgsBuildDpCode[26]? = some 0x000f5f03#32)
    (hsh_code : bgsBuildDpCode[35]? = some 0x01cf1023#32)
    (m : Nat) (hm1 : 1 ≤ m) (hm7 : m ≤ 7) :
    ∀ (remS sIdx : Nat) (s : MachineState),
      sIdx + remS = 17 → 1 ≤ remS →
      (∀ m' < m, ∀ rem ≤ BGS_E,
        (s.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * m' + 2 * rem))).toNat = bgsDp m' rem) →
      (∀ rem < sIdx,
        (s.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * m + 2 * rem))).toNat = bgsDp m rem) →
      s.pc = base + BitVec.ofNat 64 (4 * 18) →
      s.getReg .x5 = ADDR_DP →
      s.getReg .x6 = BitVec.ofNat 64 m →
      s.getReg .x7 = BitVec.ofNat 64 sIdx →
      s.getReg .x11 = 17#64 →
      s.getReg .x12 = BitVec.ofNat 64 (bgsCap (7 - m)) →
      ∃ (k c : Nat) (t : MachineState),
        k ≤ 120 * remS ∧ c ≤ 120 * remS ∧
        Steps image s k c t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 38) ∧
        (∀ m' ≤ m, ∀ rem ≤ BGS_E,
          (t.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * m' + 2 * rem))).toNat = bgsDp m' rem) ∧
        RegsPreserved [.x7, .x28, .x29, .x30, .x31] s t ∧
        MemEqOutside bgsBuildDpMem s t := by
  intro remS
  induction remS with
  | zero => intro sIdx s _ hpos; omega
  | succ remS ih =>
    intro sIdx s hsr _ hprev hcur hpc hx5 hx6 hx7 hx11 hx12
    have hsIdx_le : sIdx ≤ BGS_E := by unfold BGS_E; omega
    -- 1. bdpBlkSInit (2 steps): x28 = 0, x29 = 0
    have hstSInit := symRun_reloc bdpSymSInit bdpIndepSInit hsubSInit s hpc trivial
    set s1 := bdpSymSInit.res.st.toState s
      (bdpSymSInit.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 18) - 0x1000#64))
    have hregs1 : RegsPreserved [.x28, .x29] s s1 := SymState.regsPreserved bdpPresSInit s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bdpMemNilSInit s _
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 20) := by
      simp only [s1, SymState.toState_pc, bdpSymSInit.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 18)) 8#64
    -- 2. bdp_d_loop (≤ 66 steps): computes x28 = bgsDp m sIdx
    have hsum_eq := sum_min_eq_bgsDp m sIdx hm1 hm7
    have hdp_lt : bgsDp m sIdx < 2 ^ 16 := by
      have hle := bgsDp_le_N m hm7 sIdx hsIdx_le; unfold BGS_N at hle; omega
    have hfuel_le : min (bgsCap (7 - m)) sIdx + 1 ≤ 10 := by
      have hc := bgsCap_le_nine (7 - m); omega
    obtain ⟨kd, cd, s2, hkd, hcd, hstD, hs2_pc, hs2_x28, hregsD, hmemD⟩ :=
      bdp_d_loop hcode hsubDAddr hsubDStep1 hsubDStep2 hlhu_code m sIdx (bgsCap (7 - m))
        hm1 hm7 hsIdx_le (bgsCap_le_nine _) (min (bgsCap (7 - m)) sIdx + 1) 0 0 s1
        (by omega) (by omega)
        (by simpa [hsum_eq] using hdp_lt)
        (fun rem hrem => by
          unfold MachineState.getHalfword; rw [hmem1]; exact hprev (m - 1) (by omega) rem hrem)
        hs1_pc ((hregs1 .x5 (by decide)).trans hx5) ((hregs1 .x6 (by decide)).trans hx6)
        ((hregs1 .x7 (by decide)).trans hx7) ((hregs1 .x12 (by decide)).trans hx12)
        (by simp [s1, bdpSymSInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
        (by simp [s1, bdpSymSInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
    have hs2_x28' : s2.getReg .x28 = BitVec.ofNat 64 (bgsDp m sIdx) := by
      simpa [hsum_eq] using hs2_x28
    have hregs2 : RegsPreserved [.x28, .x29, .x30, .x31] s s2 :=
      hregs1.trans hregsD (by decide) (fun _ h => h)
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => (hmemD a).trans (hmem1 a)
    -- 3. bdpBlkStoreAddr (4 steps): x30 = ADDR_DP + 32*m + 2*sIdx
    have hstAddr := symRun_reloc bdpSymStoreAddr bdpIndepStoreAddr hsubStoreAddr s2 hs2_pc trivial
    set s3 := bdpSymStoreAddr.res.st.toState s2
      (bdpSymStoreAddr.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 31) - 0x1000#64))
    have hregs3 : RegsPreserved [.x28, .x29, .x30, .x31] s s3 :=
      hregs2.trans (SymState.regsPreserved bdpPresStoreAddr s2 _) (fun _ h => h) (by decide)
    have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil bdpMemNilStoreAddr s2 _ a).trans (hmem2 a)
    have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 35) := by
      simp only [s3, SymState.toState_pc, bdpSymStoreAddr.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 31)) 0x10#64
    have hs3_x30 : s3.getReg .x30 = ADDR_DP + BitVec.ofNat 64 (64 * m + 2 * sIdx) := by
      have h2x5 : s2.getReg .x5 = ADDR_DP := (hregs2 .x5 (by decide)).trans hx5
      have h2x6 : s2.getReg .x6 = BitVec.ofNat 64 m := (hregs2 .x6 (by decide)).trans hx6
      have h2x7 : s2.getReg .x7 = BitVec.ofNat 64 sIdx := (hregs2 .x7 (by decide)).trans hx7
      simp only [s3, SymState.toState_getReg, bdpSymStoreAddr.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, h2x5, h2x6, h2x7]
      rw [bv_ofNat_shl6_eq (by omega), bv_ofNat_shl1_eq (by omega), bv_ofNat_add]
    have hs3_x28 : s3.getReg .x28 = BitVec.ofNat 64 (bgsDp m sIdx) :=
      (SymState.regsPreserved bdpPresStoreAddr s2 _ .x28 (by decide)).trans hs2_x28'
    -- 4. sh x28, 0(x30) (1 step)
    have hfetch_sh : fetch image s3 = some (.base (.SH .x30 .x28 0#12)) := by
      rw [CodeAt.fetch_at hcode 35 0x01cf1023#32 hsh_code s3 hs3_pc, decode_sh_x30_x28_0]
    have hvalid_sh : accessValid (s3.getReg .x30 + signExtend12 0#12) 2 = true := by
      rw [hs3_x30, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact accessValid_dp_hw (by omega) (by omega)
    have hstSh := Steps.of_sh hfetch_sh hvalid_sh
    set s4 := (s3.setHalfword (s3.getReg .x30 + signExtend12 0#12) ((s3.getReg .x28).truncate 16)).setPC
      (s3.pc + 4#64)
    have hregs4 : RegsPreserved [.x28, .x29, .x30, .x31] s s4 :=
      hregs3.trans ((setHalfword_regsPreserved [] s3 _ _).trans (setPC_regsPreserved [] _ _)
        (fun _ h => h) (by simp)) (fun _ h => h) (by simp)
    have hmem4_out : MemEqOutside bgsBuildDpMem s s4 := by
      intro a ha
      have h1 := setHalfword_dp_mem s3 (off := 64 * m + 2 * sIdx) (by omega) ((s3.getReg .x28).truncate 16) a ha
      simp only [s4, MachineState.getMem_setPC, hs3_x30, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact h1.trans (hmem3 a)
    have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 36) := by
      simp only [s4, pc_setPC, hs3_pc]
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
    have hs4_hw_eq : (s4.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * m + 2 * sIdx))).toNat = bgsDp m sIdx := by
      simp only [s4, getHalfword_setPC, hs3_x30, hs3_x28,
        show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [getHalfword_setHalfword_eq, bv_truncate16_ofNat_toNat hdp_lt]
    have hs4_hw_ne : ∀ off < 512, off % 2 = 0 → off ≠ 64 * m + 2 * sIdx →
        s4.getHalfword (ADDR_DP + BitVec.ofNat 64 off) = s.getHalfword (ADDR_DP + BitVec.ofNat 64 off) := by
      intro off hoff hal hne
      simp only [s4, getHalfword_setPC, hs3_x30,
        show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [getHalfword_setHalfword_ne _ _ _ _
        (by rw [show ADDR_DP = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
        (by rw [show ADDR_DP = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
        (dp_addr_ne (by omega) (by omega) hne)]
      unfold MachineState.getHalfword; rw [hmem3]
    -- 5. bdpBlkSNext (2 steps): x7 := sIdx + 1, blt x7, 12, bdp_s
    have hstNext := symRun_reloc bdpSymSNext bdpIndepSNext hsubSNext s4 hs4_pc trivial
    set s5 := bdpSymSNext.res.st.toState s4
      (bdpSymSNext.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 36) - 0x1000#64))
    have hregs5 : RegsPreserved [.x7, .x28, .x29, .x30, .x31] s s5 :=
      hregs4.trans (SymState.regsPreserved bdpPresSNext s4 _) (by decide) (by decide)
    have hmem5_eq : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil bdpMemNilSNext s4 _
    have hmem5_out : MemEqOutside bgsBuildDpMem s s5 :=
      fun a ha => (hmem5_eq a).trans (hmem4_out a ha)
    have hs4_x7 : s4.getReg .x7 = BitVec.ofNat 64 sIdx := (hregs4 .x7 (by decide)).trans hx7
    have hs4_x11 : s4.getReg .x11 = 17#64 := (hregs4 .x11 (by decide)).trans hx11
    have hs_add : BitVec.ofNat 64 sIdx + 1#64 = BitVec.ofNat 64 (sIdx + 1) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
    have hbrS : BitVec.slt (BitVec.ofNat 64 (sIdx + 1)) 17#64 = decide (sIdx + 1 < 17) := by
      rw [show (17#64 : Word) = BitVec.ofNat 64 17 by rfl]
      exact bv_ofNat_slt (by omega) (by decide)
    have hprev5 : ∀ m' < m, ∀ rem ≤ BGS_E,
        (s5.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * m' + 2 * rem))).toNat = bgsDp m' rem := by
      intro m' hm' rem hrem
      have : s5.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * m' + 2 * rem)) =
          s4.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * m' + 2 * rem)) := by
        unfold MachineState.getHalfword; rw [hmem5_eq]
      rw [this, hs4_hw_ne _ (by unfold BGS_E at hrem; omega) (by omega) (by unfold BGS_E at hrem; omega)]
      exact hprev m' hm' rem hrem
    have hcur5 : ∀ rem < sIdx + 1,
        (s5.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * m + 2 * rem))).toNat = bgsDp m rem := by
      intro rem hrem
      have : s5.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * m + 2 * rem)) =
          s4.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * m + 2 * rem)) := by
        unfold MachineState.getHalfword; rw [hmem5_eq]
      rw [this]
      by_cases hlt : rem < sIdx
      · rw [hs4_hw_ne _ (by omega) (by omega) (by omega)]; exact hcur rem hlt
      · have heq : rem = sIdx := by omega
        subst heq; exact hs4_hw_eq
    cases remS with
    | zero =>
      have hsIdx11 : sIdx = 16 := by omega
      have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 38) := by
        simp only [s5, SymState.toState_pc, bdpSymSNext.res, E.eval, BinOp.eval, CmpOp.eval, hs4_x7, hs4_x11, hs_add, hbrS,
          show ¬ (sIdx + 1 < 17) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 36)) 8#64
      refine ⟨2 + kd + 4 + 1 + 2, 2 + cd + 4 + 1 + 2, s5, by omega, by omega,
        Steps.of_eq ((((hstSInit.trans hstD).trans hstAddr).trans hstSh).trans hstNext)
          (by simp only [bdpSymSInit.res, bdpSymStoreAddr.res, bdpSymSNext.res]; try omega) (by simp only [bdpSymSInit.res, bdpSymStoreAddr.res, bdpSymSNext.res]; try omega),
        hs5_pc, ?_, hregs5, hmem5_out⟩
      intro m' hm' rem hrem
      by_cases hlt : m' < m
      · exact hprev5 m' hlt rem hrem
      · have heq : m' = m := by omega
        subst heq; exact hcur5 rem (by unfold BGS_E at hrem; omega)
    | succ remS' =>
      have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 18) := by
        simp only [s5, SymState.toState_pc, bdpSymSNext.res, E.eval, BinOp.eval, CmpOp.eval, hs4_x7, hs4_x11, hs_add, hbrS,
          show sIdx + 1 < 17 by omega, decide_true, ↓reduceIte]
        simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 36)) 0xffffffffffffffb8#64
      have hs5_x7 : s5.getReg .x7 = BitVec.ofNat 64 (sIdx + 1) := by
        simp only [s5, SymState.toState_getReg, bdpSymSNext.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs4_x7, hs_add]
      obtain ⟨kt, ct, t, hkt, hct, hstTail, htpc, htrow, hrtail, hmtail⟩ :=
        ih (sIdx + 1) s5 (by omega) (by omega) hprev5 hcur5 hs5_pc
          ((hregs5 .x5 (by decide)).trans hx5) ((hregs5 .x6 (by decide)).trans hx6)
          hs5_x7 ((hregs5 .x11 (by decide)).trans hx11) ((hregs5 .x12 (by decide)).trans hx12)
      refine ⟨2 + kd + 4 + 1 + 2 + kt, 2 + cd + 4 + 1 + 2 + ct, t, by omega, by omega,
        Steps.of_eq (((((hstSInit.trans hstD).trans hstAddr).trans hstSh).trans hstNext).trans hstTail)
          (by simp only [bdpSymSInit.res, bdpSymStoreAddr.res, bdpSymSNext.res]; try omega) (by simp only [bdpSymSInit.res, bdpSymStoreAddr.res, bdpSymSNext.res]; try omega),
        htpc, htrow,
        hregs5.trans hrtail (fun _ h => h) (fun _ h => h),
        hmem5_out.trans hmtail⟩

/-- Outer `m` loop `bdp_m` (`words 14..39`, fills rows `m..7`). -/
private theorem bdp_m_loop {image : Image} {base : Word}
    (hcode : CodeAt image base bgsBuildDpCode)
    (hsubMAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) bdpBlkMAddr)
    (hsubSZero : CodeAt image (base + BitVec.ofNat 64 (4 * 17)) bdpBlkSZero)
    (hsubSInit : CodeAt image (base + BitVec.ofNat 64 (4 * 18)) bdpBlkSInit)
    (hsubDAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 20)) bdpBlkDAddr)
    (hsubDStep1 : CodeAt image (base + BitVec.ofNat 64 (4 * 27)) bdpBlkDStep1)
    (hsubDStep2 : CodeAt image (base + BitVec.ofNat 64 (4 * 30)) bdpBlkDStep2)
    (hsubStoreAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 31)) bdpBlkStoreAddr)
    (hsubSNext : CodeAt image (base + BitVec.ofNat 64 (4 * 36)) bdpBlkSNext)
    (hsubMNext : CodeAt image (base + BitVec.ofNat 64 (4 * 38)) bdpBlkMNext)
    (hlbu_code : bgsBuildDpCode[16]? = some 0x0003c603#32)
    (hlhu_code : bgsBuildDpCode[26]? = some 0x000f5f03#32)
    (hsh_code : bgsBuildDpCode[35]? = some 0x01cf1023#32) :
    ∀ (remM m : Nat) (s : MachineState),
      1 ≤ m → m + remM = 8 → 1 ≤ remM →
      CCapTableAt s →
      (∀ m' < m, ∀ rem ≤ BGS_E,
        (s.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * m' + 2 * rem))).toNat = bgsDp m' rem) →
      s.pc = base + BitVec.ofNat 64 (4 * 14) →
      s.getReg .x5 = ADDR_DP →
      s.getReg .x6 = BitVec.ofNat 64 m →
      s.getReg .x10 = 7#64 →
      s.getReg .x11 = 17#64 →
      s.getReg .x13 = ADDR_CCAP →
      ∃ (k c : Nat) (t : MachineState),
        k ≤ 2166 * remM ∧ c ≤ 2166 * remM ∧
        Steps image s k c t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 40) ∧
        BgsDpTableAt t ∧
        RegsPreserved [.x6, .x7, .x12, .x28, .x29, .x30, .x31] s t ∧
        MemEqOutside bgsBuildDpMem s t := by
  intro remM
  induction remM with
  | zero => intro m s _ _ hpos; omega
  | succ remM ih =>
    intro m s hm1 hmr _ hccap hprev hpc hx5 hx6 hx10 hx11 hx13
    have hm7 : m ≤ 7 := by omega
    -- 1. bdpBlkMAddr (2 steps): x7 = ADDR_CCAP + (7 - m)
    have hstMAddr := symRun_reloc bdpSymMAddr bdpIndepMAddr hsubMAddr s hpc trivial
    set s1 := bdpSymMAddr.res.st.toState s
      (bdpSymMAddr.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 14) - 0x1000#64))
    have hregs1 : RegsPreserved [.x7] s s1 := SymState.regsPreserved bdpPresMAddr s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bdpMemNilMAddr s _
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 16) := by
      simp only [s1, SymState.toState_pc, bdpSymMAddr.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 14)) 8#64
    have h7m_sub : 7#64 - BitVec.ofNat 64 m = BitVec.ofNat 64 (7 - m) := by
      rw [show (7#64 : Word) = BitVec.ofNat 64 7 by rfl]
      exact bv_ofNat_sub hm7 (by decide)
    have hs1_x7 : s1.getReg .x7 = ADDR_CCAP + BitVec.ofNat 64 (7 - m) := by
      simp only [s1, SymState.toState_getReg, bdpSymMAddr.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hx10, hx6, hx13, h7m_sub]
    -- 2. lbu x12, 0(x7) (1 step)
    have hfetch_lbu : fetch image s1 = some (.base (.LBU .x12 .x7 0#12)) := by
      rw [CodeAt.fetch_at hcode 16 0x0003c603#32 hlbu_code s1 hs1_pc, decode_lbu_x12_x7_0]
    have hvalid_lbu : accessValid (s1.getReg .x7 + signExtend12 0#12) 1 = true := by
      rw [hs1_x7, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact accessValid_ccap_byte (by omega)
    have hstLbu := Steps.of_lbu hfetch_lbu hvalid_lbu
    set s2 := (s1.setReg .x12 ((s1.getByte (s1.getReg .x7 + signExtend12 0#12)).zeroExtend 64)).setPC
      (s1.pc + 4#64)
    have hregs2 : RegsPreserved [.x7, .x12] s s2 :=
      hregs1.trans ((setReg_regsPreserved (by decide : .x12 ∈ [.x7, .x12]) s1 _).trans
        (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)) (by decide) (fun _ h => h)
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => by
      simp only [s2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 17) := by
      simp only [s2, pc_setPC, hs1_pc]
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
    have hs2_x12 : s2.getReg .x12 = BitVec.ofNat 64 (bgsCap (7 - m)) := by
      simp only [s2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x12) (by decide),
        hs1_x7, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      have hb : s1.getByte (ADDR_CCAP + BitVec.ofNat 64 (7 - m)) = BitVec.ofNat 8 (bgsCap (7 - m)) := by
        unfold MachineState.getByte; rw [hmem1]; exact hccap (7 - m) (by omega)
      rw [hb]
      apply BitVec.eq_of_toNat_eq
      rw [bv_zeroExtend8_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bgsCap_val_lt_256 _),
          bv_ofNat_toNat_of_lt (lt_trans (bgsCap_val_lt_256 _) (by decide))]
    -- 3. bdpBlkSZero (1 step): x7 = 0
    have hstSZ := symRun_reloc bdpSymSZero bdpIndepSZero hsubSZero s2 hs2_pc trivial
    set s3 := bdpSymSZero.res.st.toState s2
      (bdpSymSZero.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 17) - 0x1000#64))
    have hregs3 : RegsPreserved [.x7, .x12] s s3 :=
      hregs2.trans (SymState.regsPreserved bdpPresSZero s2 _) (fun _ h => h) (by decide)
    have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil bdpMemNilSZero s2 _ a).trans (hmem2 a)
    have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 18) := by
      simp only [s3, SymState.toState_pc, bdpSymSZero.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 17)) 4#64
    -- 4. bdp_s_loop (≤ 900 steps)
    obtain ⟨ks, cs, s4, hks, hcs, hstS, hs4_pc, hrow4, hregsS, hmem4⟩ :=
      bdp_s_loop hcode hsubSInit hsubDAddr hsubDStep1 hsubDStep2 hsubStoreAddr hsubSNext
        hlhu_code hsh_code m hm1 hm7 17 0 s3 rfl (by decide)
        (fun m' hm' rem hrem => by
          unfold MachineState.getHalfword; rw [hmem3]; exact hprev m' hm' rem hrem)
        (fun rem hrem => by omega)
        hs3_pc ((hregs3 .x5 (by decide)).trans hx5) ((hregs3 .x6 (by decide)).trans hx6)
        (by simp [s3, bdpSymSZero.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
        ((hregs3 .x11 (by decide)).trans hx11)
        ((SymState.regsPreserved bdpPresSZero s2 _ .x12 (by decide)).trans hs2_x12)
    have hregs4 : RegsPreserved [.x7, .x12, .x28, .x29, .x30, .x31] s s4 :=
      hregs3.trans hregsS (by decide) (by decide)
    have hmem4' : MemEqOutside bgsBuildDpMem s s4 :=
      fun a ha => (hmem4 a ha).trans (hmem3 a)
    -- 5. bdpBlkMNext (2 steps): x6 := m + 1, bge x10, x6, bdp_m
    have hstNext := symRun_reloc bdpSymMNext bdpIndepMNext hsubMNext s4 hs4_pc trivial
    set s5 := bdpSymMNext.res.st.toState s4
      (bdpSymMNext.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 38) - 0x1000#64))
    have hregs5 : RegsPreserved [.x6, .x7, .x12, .x28, .x29, .x30, .x31] s s5 :=
      hregs4.trans (SymState.regsPreserved bdpPresMNext s4 _) (by decide) (by decide)
    have hmem5_eq : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil bdpMemNilMNext s4 _
    have hmem5 : MemEqOutside bgsBuildDpMem s s5 := fun a ha => (hmem5_eq a).trans (hmem4' a ha)
    have hs4_x6 : s4.getReg .x6 = BitVec.ofNat 64 m := (hregs4 .x6 (by decide)).trans hx6
    have hs4_x10 : s4.getReg .x10 = 7#64 := (hregs4 .x10 (by decide)).trans hx10
    have hm_add : BitVec.ofNat 64 m + 1#64 = BitVec.ofNat 64 (m + 1) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
    have hbrM : (!BitVec.slt 7#64 (BitVec.ofNat 64 (m + 1))) = decide (m + 1 ≤ 7) := by
      rw [show (7#64 : Word) = BitVec.ofNat 64 7 by rfl, bv_ofNat_slt (by decide) (by omega)]
      by_cases h : m + 1 ≤ 7
      · simp [h, show ¬ (7 < m + 1) by omega]
      · simp [h, show 7 < m + 1 by omega]
    have hrow5 : ∀ m' ≤ m, ∀ rem ≤ BGS_E,
        (s5.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * m' + 2 * rem))).toNat = bgsDp m' rem := by
      intro m' hm' rem hrem
      unfold MachineState.getHalfword; rw [hmem5_eq]; exact hrow4 m' hm' rem hrem
    cases remM with
    | zero =>
      have hm_eq : m = 7 := by omega
      subst hm_eq
      have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 40) := by
        simp only [s5, SymState.toState_pc, bdpSymMNext.res, E.eval, BinOp.eval, CmpOp.eval, hs4_x6, hs4_x10, hm_add, hbrM]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 38)) 8#64
      refine ⟨2 + 1 + 1 + ks + 2, 2 + 1 + 1 + cs + 2, s5, by omega, by omega,
        Steps.of_eq ((((hstMAddr.trans hstLbu).trans hstSZ).trans hstS).trans hstNext)
          (by simp only [bdpSymMAddr.res, bdpSymSZero.res, bdpSymMNext.res]; try omega) (by simp only [bdpSymMAddr.res, bdpSymSZero.res, bdpSymMNext.res]; try omega),
        hs5_pc, hrow5, hregs5, hmem5⟩
    | succ remM' =>
      have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 14) := by
        simp only [s5, SymState.toState_pc, bdpSymMNext.res, E.eval, BinOp.eval, CmpOp.eval, hs4_x6, hs4_x10, hm_add, hbrM,
          show m + 1 ≤ 7 by omega, decide_true, ↓reduceIte]
        simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 38)) 0xffffffffffffffa0#64
      have hs5_x6 : s5.getReg .x6 = BitVec.ofNat 64 (m + 1) := by
        simp only [s5, SymState.toState_getReg, bdpSymMNext.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs4_x6, hm_add]
      have hccap5 : CCapTableAt s5 := by
        intro j hj
        rw [hmem5.getByte (by decide) (ADDR_CCAP + BitVec.ofNat 64 j) (by
          intro r hr; simp only [bgsBuildDpMem, List.mem_singleton] at hr; subst hr
          rw [show ADDR_CCAP = BitVec.ofNat 64 0x1320 by rfl, bv_ofNat_add,
              bv_ofNat_toNat_of_lt (by omega)]
          left; omega)]
        exact hccap j hj
      obtain ⟨kt, ct, t, hkt, hct, hstTail, htpc, htDp, hrtail, hmtail⟩ :=
        ih (m + 1) s5 (by omega) (by omega) (by omega) hccap5
          (fun m' hm' rem hrem => hrow5 m' (by omega) rem hrem)
          hs5_pc ((hregs5 .x5 (by decide)).trans hx5) hs5_x6
          ((hregs5 .x10 (by decide)).trans hx10) ((hregs5 .x11 (by decide)).trans hx11)
          ((hregs5 .x13 (by decide)).trans hx13)
      refine ⟨2 + 1 + 1 + ks + 2 + kt, 2 + 1 + 1 + cs + 2 + ct, t, by omega, by omega,
        Steps.of_eq (((((hstMAddr.trans hstLbu).trans hstSZ).trans hstS).trans hstNext).trans hstTail)
          (by simp only [bdpSymMAddr.res, bdpSymSZero.res, bdpSymMNext.res]; try omega) (by simp only [bdpSymMAddr.res, bdpSymSZero.res, bdpSymMNext.res]; try omega),
        htpc, htDp,
        hregs5.trans hrtail (fun _ h => h) (fun _ h => h),
        hmem5.trans hmtail⟩

/-- Verified relocatable RV64IM specification for `bgs_build_dp` (`41` insns, `≤ 15429` cycles). -/
theorem bgsBuildDp_spec {image : Image} {base : Word}
    (hcode : CodeAt image base bgsBuildDpCode)
    (s : MachineState) (hpc : s.pc = base) (hccap : CCapTableAt s) :
    ∃ (k c : Nat) (t : MachineState),
      k ≤ 15429 ∧ c ≤ 15429 ∧
      Steps image s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      BgsDpTableAt t ∧
      RegsPreserved bgsBuildDpClob s t ∧
      MemEqOutside bgsBuildDpMem s t := by
  have hsd_code   : bgsBuildDpCode[5]?  = some 0x0003b023#32 := rfl
  have hsh0_code  : bgsBuildDpCode[8]?  = some 0x00629023#32 := rfl
  have hlbu_code  : bgsBuildDpCode[16]? = some 0x0003c603#32 := rfl
  have hlhu_code  : bgsBuildDpCode[26]? = some 0x000f5f03#32 := rfl
  have hsh_code   : bgsBuildDpCode[35]? = some 0x01cf1023#32 := rfl
  have hret_code  : bgsBuildDpCode[40]? = some 0x00008067#32 := rfl
  have hsubInit      : CodeAt image base bdpBlkInit := by simpa [bdpBlkInit] using CodeAt.sub hcode 0 3 (by decide)
  have hsubZeroA     : CodeAt image (base + BitVec.ofNat 64 (4 * 3)) bdpBlkZeroA := CodeAt.sub hcode 3 2 (by decide)
  have hsubZeroB     : CodeAt image (base + BitVec.ofNat 64 (4 * 6)) bdpBlkZeroB := CodeAt.sub hcode 6 1 (by decide)
  have hsubOneInit   : CodeAt image (base + BitVec.ofNat 64 (4 * 7)) bdpBlkOneInit := CodeAt.sub hcode 7 1 (by decide)
  have hsubLoopInit  : CodeAt image (base + BitVec.ofNat 64 (4 * 9)) bdpBlkLoopInit := CodeAt.sub hcode 9 5 (by decide)
  have hsubMAddr     : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) bdpBlkMAddr := CodeAt.sub hcode 14 2 (by decide)
  have hsubSZero     : CodeAt image (base + BitVec.ofNat 64 (4 * 17)) bdpBlkSZero := CodeAt.sub hcode 17 1 (by decide)
  have hsubSInit     : CodeAt image (base + BitVec.ofNat 64 (4 * 18)) bdpBlkSInit := CodeAt.sub hcode 18 2 (by decide)
  have hsubDAddr     : CodeAt image (base + BitVec.ofNat 64 (4 * 20)) bdpBlkDAddr := CodeAt.sub hcode 20 6 (by decide)
  have hsubDStep1    : CodeAt image (base + BitVec.ofNat 64 (4 * 27)) bdpBlkDStep1 := CodeAt.sub hcode 27 3 (by decide)
  have hsubDStep2    : CodeAt image (base + BitVec.ofNat 64 (4 * 30)) bdpBlkDStep2 := CodeAt.sub hcode 30 1 (by decide)
  have hsubStoreAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 31)) bdpBlkStoreAddr := CodeAt.sub hcode 31 4 (by decide)
  have hsubSNext     : CodeAt image (base + BitVec.ofNat 64 (4 * 36)) bdpBlkSNext := CodeAt.sub hcode 36 2 (by decide)
  have hsubMNext     : CodeAt image (base + BitVec.ofNat 64 (4 * 38)) bdpBlkMNext := CodeAt.sub hcode 38 2 (by decide)
  -- 1. Init (3 steps)
  have hstInit := symRun_reloc bdpSymInit bdpIndepInit hsubInit s hpc trivial
  set s1 := bdpSymInit.res.st.toState s (bdpSymInit.res.pc.eval s + (base - 0x1000#64))
  have hregs1 : RegsPreserved [.x5, .x6] s s1 := SymState.regsPreserved bdpPresInit s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bdpMemNilInit s _
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 3) := by
    simp only [s1, SymState.toState_pc, bdpSymInit.res, E.eval, BinOp.eval, CmpOp.eval]; exact bv_reloc_pc0 base 0xc#64
  have hs1_x5 : s1.getReg .x5 = ADDR_DP := by simp [s1, bdpSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, ADDR_DP]
  have hs1_x6 : s1.getReg .x6 = BitVec.ofNat 64 (8 * (63 + 1)) := by
    simp [s1, bdpSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval]
  -- 2. Zero loop (128 steps)
  obtain ⟨s2, hstZ, hs2_pc, hs2_x5, hz2, hregsZ, hmoutZ⟩ :=
    bdp_zero_loop hcode hsubZeroA hsubZeroB hsd_code 63 s1 (by decide) hs1_pc hs1_x5 hs1_x6
  have hregs2 : RegsPreserved [.x5, .x6, .x7] s s2 :=
    hregs1.trans hregsZ (by decide) (by decide)
  have hmem2 : MemEqOutside bgsBuildDpMem s s2 := fun a ha => by
    have h1 := ha (0x1400, 0x1600) (by simp [bgsBuildDpMem])
    exact (hmoutZ a (by omega)).trans (hmem1 a)
  -- 3. OneInit (1 step): x6 = 1
  have hstOne := symRun_reloc bdpSymOneInit bdpIndepOneInit hsubOneInit s2 hs2_pc trivial
  set s3 := bdpSymOneInit.res.st.toState s2
    (bdpSymOneInit.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 7) - 0x1000#64))
  have hregs3 : RegsPreserved [.x5, .x6, .x7] s s3 :=
    hregs2.trans (SymState.regsPreserved bdpPresOneInit s2 _) (fun _ h => h) (by decide)
  have hmem3_eq : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil bdpMemNilOneInit s2 _
  have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 8) := by
    simp only [s3, SymState.toState_pc, bdpSymOneInit.res, E.eval, BinOp.eval, CmpOp.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 7)) 4#64
  have hs3_x5 : s3.getReg .x5 = ADDR_DP := (SymState.regsPreserved bdpPresOneInit s2 _ .x5 (by decide)).trans hs2_x5
  have hs3_x6 : s3.getReg .x6 = 1#64 := by simp [s3, bdpSymOneInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval]
  -- 4. sh x6, 0(x5) (1 step): DP[0][0] = 1
  have hfetch_sh0 : fetch image s3 = some (.base (.SH .x5 .x6 0#12)) := by
    rw [CodeAt.fetch_at hcode 8 0x00629023#32 hsh0_code s3 hs3_pc, decode_sh_x5_x6_0]
  have hvalid_sh0 : accessValid (s3.getReg .x5 + signExtend12 0#12) 2 = true := by
    rw [hs3_x5, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
    exact accessValid_dp_hw (off := 0) (by decide) (by decide)
  have hstSh0 := Steps.of_sh hfetch_sh0 hvalid_sh0
  set s4 := (s3.setHalfword (s3.getReg .x5 + signExtend12 0#12) ((s3.getReg .x6).truncate 16)).setPC
    (s3.pc + 4#64)
  have hregs4 : RegsPreserved [.x5, .x6, .x7] s s4 :=
    hregs3.trans ((setHalfword_regsPreserved [] s3 _ _).trans (setPC_regsPreserved [] _ _)
      (fun _ h => h) (by simp)) (fun _ h => h) (by simp)
  have hmem4 : MemEqOutside bgsBuildDpMem s s4 := fun a ha => by
    have h1 := setHalfword_dp_mem s3 (off := 0) (by decide) ((s3.getReg .x6).truncate 16) a ha
    simp only [s4, MachineState.getMem_setPC, hs3_x5, show signExtend12 0#12 = 0#64 by rfl]
    rw [show ADDR_DP + 0#64 = ADDR_DP + BitVec.ofNat 64 0 from rfl]
    exact h1.trans ((hmem3_eq a).trans (hmem2 a ha))
  have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 9) := by
    simp only [s4, pc_setPC, hs3_pc]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
  -- 5. LoopInit (5 steps)
  have hstLI := symRun_reloc bdpSymLoopInit bdpIndepLoopInit hsubLoopInit s4 hs4_pc trivial
  set s5 := bdpSymLoopInit.res.st.toState s4
    (bdpSymLoopInit.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 9) - 0x1000#64))
  have hregs5 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x13] s s5 :=
    hregs4.trans (SymState.regsPreserved bdpPresLoopInit s4 _) (by decide) (by decide)
  have hmem5_eq : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil bdpMemNilLoopInit s4 _
  have hmem5 : MemEqOutside bgsBuildDpMem s s5 := fun a ha => (hmem5_eq a).trans (hmem4 a ha)
  have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 14) := by
    simp only [s5, SymState.toState_pc, bdpSymLoopInit.res, E.eval, BinOp.eval, CmpOp.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 9)) 0x14#64
  have hrow0 : ∀ m' < 1, ∀ rem ≤ BGS_E,
      (s5.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * m' + 2 * rem))).toNat = bgsDp m' rem := by
    intro m' hm' rem hrem
    have hm0 : m' = 0 := by omega
    subst hm0
    have hsame : s5.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * 0 + 2 * rem)) =
        s4.getHalfword (ADDR_DP + BitVec.ofNat 64 (2 * rem)) := by
      unfold MachineState.getHalfword; rw [hmem5_eq]; simp
    rw [hsame]
    cases rem with
    | zero =>
      simp only [s4, getHalfword_setPC, hs3_x5, hs3_x6,
        show signExtend12 0#12 = 0#64 by rfl, Nat.mul_zero]
      rw [getHalfword_setHalfword_eq]; rfl
    | succ rem' =>
      simp only [s4, getHalfword_setPC, hs3_x5,
        show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [getHalfword_setHalfword_ne _ _ _ _
        (by decide)
        (by rw [show ADDR_DP = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add,
                bv_ofNat_toNat_of_lt (by unfold BGS_E at hrem; omega)]; omega)
        (by intro heq
            have := congrArg BitVec.toNat heq
            rw [show ADDR_DP = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add,
                bv_ofNat_toNat_of_lt (by unfold BGS_E at hrem; omega)] at this
            simp only [BitVec.toNat_ofNat] at this; omega)]
      have hz_al : s3.getMem (alignToDword (ADDR_DP + BitVec.ofNat 64 (2 * (rem' + 1)))) = 0#64 := by
        rw [hmem3_eq]
        have ha : alignToDword (ADDR_DP + BitVec.ofNat 64 (2 * (rem' + 1))) =
            ADDR_DP + BitVec.ofNat 64 (8 * ((2 * (rem' + 1)) / 8)) := by
          apply BitVec.eq_of_toNat_eq
          rw [alignToDword_toNat, show ADDR_DP = BitVec.ofNat 64 0x1400 by rfl,
              bv_ofNat_add, bv_ofNat_add, bv_ofNat_toNat_of_lt (by unfold BGS_E at hrem; omega),
              bv_ofNat_toNat_of_lt (by unfold BGS_E at hrem; omega)]
          omega
        rw [ha]
        exact hz2 ((2 * (rem' + 1)) / 8) (by unfold BGS_E at hrem; omega)
      rw [getHalfword_of_zero_mem hz_al]; rfl
  have hccap5 : CCapTableAt s5 := fun j hj => by
    rw [hmem5.getByte (by decide) (ADDR_CCAP + BitVec.ofNat 64 j) (by
      intro r hr; simp only [bgsBuildDpMem, List.mem_singleton] at hr; subst hr
      rw [show ADDR_CCAP = BitVec.ofNat 64 0x1320 by rfl, bv_ofNat_add,
          bv_ofNat_toNat_of_lt (by omega)]
      left; omega)]
    exact hccap j hj
  -- 6. Outer m loop (≤ 15162 steps)
  obtain ⟨km, cm, s6, hkm, hcm, hstM, hs6_pc, hdp6, hregsM, hmemM⟩ :=
    bdp_m_loop hcode hsubMAddr hsubSZero hsubSInit hsubDAddr hsubDStep1 hsubDStep2
      hsubStoreAddr hsubSNext hsubMNext hlbu_code hlhu_code hsh_code
      7 1 s5 le_rfl rfl (by decide) hccap5 hrow0 hs5_pc
      ((SymState.regsPreserved bdpPresLoopInit s4 _ .x5 (by decide)).trans
        ((setHalfword_regsPreserved [] s3 _ _ |>.trans (setPC_regsPreserved [] _ _)
          (fun _ h => h) (by simp)) .x5 (by decide) |>.trans hs3_x5))
      (by simp [s5, bdpSymLoopInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
      (by simp [s5, bdpSymLoopInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
      (by simp [s5, bdpSymLoopInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
      (by simp [s5, bdpSymLoopInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, ADDR_CCAP])
  have hregs6 : RegsPreserved bgsBuildDpClob s s6 :=
    hregs5.trans hregsM (by decide) (by decide)
  have hmem6 : MemEqOutside bgsBuildDpMem s s6 := hmem5.trans hmemM
  -- 7. ret (1 step)
  have hstRet := Steps.of_ret hcode 40 hret_code s6 hs6_pc
  set t := s6.setPC (s6.getReg .x1 &&& ~~~1#64)
  refine ⟨3 + 256 + 1 + 1 + 5 + km + 1, 3 + 256 + 1 + 1 + 5 + cm + 1, t,
    by omega, by omega,
    Steps.of_eq ((((((hstInit.trans hstZ).trans hstOne).trans hstSh0).trans hstLI).trans hstM).trans hstRet)
      (by simp only [bdpSymInit.res, bdpSymOneInit.res, bdpSymLoopInit.res]; try omega) (by simp only [bdpSymInit.res, bdpSymOneInit.res, bdpSymLoopInit.res]; try omega),
    by change s6.getReg .x1 &&& ~~~1#64 = _; rw [hregs6 .x1 (by decide)],
    fun m hm rem hrem => by
      simp only [t, getHalfword_setPC]; exact hdp6 m hm rem hrem,
    hregs6.trans (setPC_regsPreserved [] s6 _) (fun _ h => h) (by simp),
    hmem6.trans (setPC_memEqOutside bgsBuildDpMem s6 _)⟩

namespace VerifyDpLoop

/-- The recurrence uses the same instruction offsets in both DP implementations. -/
private def DpLoopAt (image : Image) (base : Word) : Prop :=
  CodeAt image (base + BitVec.ofNat 64 (4 * 14)) (bgsBuildDpCode.drop 14)

private theorem dpLoopFetch {image : Image} {base : Word}
    (hcode : DpLoopAt image base) (i : Nat) (hi : 14 ≤ i) (w : BitVec 32)
    (hw : bgsBuildDpCode[i]? = some w) (s : MachineState) (pc : s.pc = base + BitVec.ofNat 64 (4 * i)) :
    fetch image s = decodeInstruction w := by
  apply CodeAt.fetch_at hcode (i - 14) w
  · rw [List.getElem?_drop, show 14 + (i - 14) = i by omega]
    exact hw
  · rw [show base + BitVec.ofNat 64 (4 * 14) = GammaSelect.offset base 14 from rfl, GammaSelect.offset_add,
      show 14 + (i - 14) = i by omega]
    exact pc

private theorem dpLoopSub {image : Image} {base : Word}
    (hcode : DpLoopAt image base) (i n : Nat) (hi : 14 ≤ i) (hlen : i + n ≤ bgsBuildDpCode.length) :
    CodeAt image (base + BitVec.ofNat 64 (4 * i)) ((bgsBuildDpCode.drop i).take n) := by
  have hs := CodeAt.sub hcode (i - 14) n (by rw [List.length_drop]; omega)
  change CodeAt image (GammaSelect.offset base 14 + BitVec.ofNat 64 (4 * (i - 14)))
    (((bgsBuildDpCode.drop 14).drop (i - 14)).take n) at hs
  rw [GammaSelect.offset_add, List.drop_drop, show 14 + (i - 14) = i by omega] at hs
  exact hs

/-- Inner `d` summation loop `bdp_d` (`words 20..30`, exits at `word 31`). -/
private theorem bdp_d_loop {image : Image} {base : Word}
    (hcode : DpLoopAt image base)
    (hsubDAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 20)) bdpBlkDAddr)
    (hsubDStep1 : CodeAt image (base + BitVec.ofNat 64 (4 * 27)) bdpBlkDStep1)
    (hsubDStep2 : CodeAt image (base + BitVec.ofNat 64 (4 * 30)) bdpBlkDStep2)
    (hlhu_code : bgsBuildDpCode[26]? = some 0x000f5f03#32)
    (m sIdx cap : Nat) (hm1 : 1 ≤ m) (hm7 : m ≤ 7) (hsIdx : sIdx ≤ BGS_E) (hcap : cap ≤ 9) :
    ∀ (fuel d acc : Nat) (s : MachineState),
      d + fuel = min cap sIdx + 1 →
      1 ≤ fuel →
      acc + (∑ k ∈ Finset.range fuel, bgsDp (m - 1) (sIdx - (d + k))) < 2 ^ 16 →
      (∀ rem ≤ BGS_E, (s.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * (m - 1) + 2 * rem))).toNat =
        bgsDp (m - 1) rem) →
      s.pc = base + BitVec.ofNat 64 (4 * 20) →
      s.getReg .x5 = ADDR_DP →
      s.getReg .x6 = BitVec.ofNat 64 m →
      s.getReg .x7 = BitVec.ofNat 64 sIdx →
      s.getReg .x12 = BitVec.ofNat 64 cap →
      s.getReg .x28 = BitVec.ofNat 64 acc →
      s.getReg .x29 = BitVec.ofNat 64 d →
      ∃ (k c : Nat) (t : MachineState),
        k ≤ 11 * fuel ∧ c ≤ 11 * fuel ∧
        Steps image s k c t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 31) ∧
        t.getReg .x28 = BitVec.ofNat 64 (acc + ∑ k ∈ Finset.range fuel, bgsDp (m - 1) (sIdx - (d + k))) ∧
        RegsPreserved [.x28, .x29, .x30, .x31] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro fuel
  induction fuel with
  | zero => intro d acc s _ hpos; omega
  | succ fuel ih =>
    intro d acc s hdf _ hlt hrow hpc hx5 hx6 hx7 hx12 hx28 hx29
    have hd_le_cap : d ≤ cap := by omega
    have hd_le_s : d ≤ sIdx := by omega
    have hsd_le : sIdx - d ≤ BGS_E := by omega
    have hoff_lt : 64 * (m - 1) + 2 * (sIdx - d) + 2 ≤ 512 := by unfold BGS_E at hsIdx; omega
    -- 1. bdpBlkDAddr (6 steps): compute x30 = ADDR_DP + 32*(m-1) + 2*(sIdx - d)
    have hstAddr := symRun_reloc bdpSymDAddr bdpIndepDAddr hsubDAddr s hpc trivial
    set s1 := bdpSymDAddr.res.st.toState s
      (bdpSymDAddr.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 20) - 0x1000#64))
    have hregs1 : RegsPreserved [.x30, .x31] s s1 := SymState.regsPreserved bdpPresDAddr s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bdpMemNilDAddr s _
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 26) := by
      simp only [s1, SymState.toState_pc, bdpSymDAddr.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 20)) 0x18#64
    have hm_sub : BitVec.ofNat 64 m + 0xffffffffffffffff#64 = BitVec.ofNat 64 (m - 1) := by
      have := bv_ofNat_add_neg1 (n := m - 1) (by omega)
      rwa [show m - 1 + 1 = m by omega] at this
    have hs_sub : BitVec.ofNat 64 sIdx - BitVec.ofNat 64 d = BitVec.ofNat 64 (sIdx - d) :=
      bv_ofNat_sub hd_le_s (by unfold BGS_E at hsIdx; omega)
    have hs1_x30 : s1.getReg .x30 = ADDR_DP + BitVec.ofNat 64 (64 * (m - 1) + 2 * (sIdx - d)) := by
      simp only [s1, SymState.toState_getReg, bdpSymDAddr.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hx5, hx6, hx7, hx29,
        hm_sub, hs_sub]
      rw [bv_ofNat_shl6_eq (by omega), bv_ofNat_shl1_eq (by unfold BGS_E at hsIdx; omega), bv_ofNat_add]
    -- 2. lhu x30, 0(x30) (1 step)
    have hfetch_lhu : fetch image s1 = some (.base (.LHU .x30 .x30 0#12)) := by
      rw [dpLoopFetch hcode 26 (by decide) 0x000f5f03#32 hlhu_code s1 hs1_pc, decode_lhu_x30_x30_0]
    have hvalid_lhu : accessValid (s1.getReg .x30 + signExtend12 0#12) 2 = true := by
      rw [hs1_x30, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact accessValid_dp_hw hoff_lt (by omega)
    have hstLhu := Steps.of_lhu hfetch_lhu hvalid_lhu
    set s2 := (s1.setReg .x30 ((s1.getHalfword (s1.getReg .x30 + signExtend12 0#12)).zeroExtend 64)).setPC
      (s1.pc + 4#64)
    have hregs2 : RegsPreserved [.x30, .x31] s s2 :=
      hregs1.trans ((setReg_regsPreserved (by decide : .x30 ∈ [.x30, .x31]) s1 _).trans
        (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)) (fun _ h => h) (fun _ h => h)
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => by
      simp only [s2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 27) := by
      simp only [s2, pc_setPC, hs1_pc]
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
    have hs2_x30 : s2.getReg .x30 = BitVec.ofNat 64 (bgsDp (m - 1) (sIdx - d)) := by
      simp only [s2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x30) (by decide),
        hs1_x30, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      apply BitVec.eq_of_toNat_eq
      rw [bv_zeroExtend16_toNat, show s1.getHalfword _ = s.getHalfword _ by
        unfold MachineState.getHalfword; rw [hmem1]]
      rw [hrow (sIdx - d) hsd_le]
      have hdp_le : bgsDp (m - 1) (sIdx - d) ≤ BGS_N := bgsDp_le_N (m - 1) (by omega) (sIdx - d) hsd_le
      rw [bv_ofNat_toNat_of_lt (by unfold BGS_N at hdp_le; omega)]
    -- 3. bdpBlkDStep1 (3 steps): x28 := acc + val, x29 := d + 1, blt x12 x29 bdp_d_end
    have hstStep1 := symRun_reloc bdpSymDStep1 bdpIndepDStep1 hsubDStep1 s2 hs2_pc trivial
    set s3 := bdpSymDStep1.res.st.toState s2
      (bdpSymDStep1.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 27) - 0x1000#64))
    have hregs3 : RegsPreserved [.x28, .x29, .x30, .x31] s s3 :=
      hregs2.trans (SymState.regsPreserved bdpPresDStep1 s2 _) (by decide) (by decide)
    have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil bdpMemNilDStep1 s2 _ a).trans (hmem2 a)
    have hs2_x12 : s2.getReg .x12 = BitVec.ofNat 64 cap := (hregs2 .x12 (by decide)).trans hx12
    have hs2_x28 : s2.getReg .x28 = BitVec.ofNat 64 acc := (hregs2 .x28 (by decide)).trans hx28
    have hs2_x29 : s2.getReg .x29 = BitVec.ofNat 64 d := (hregs2 .x29 (by decide)).trans hx29
    have hacc_add : BitVec.ofNat 64 acc + BitVec.ofNat 64 (bgsDp (m - 1) (sIdx - d)) =
        BitVec.ofNat 64 (acc + bgsDp (m - 1) (sIdx - d)) := bv_ofNat_add _ _
    have hd_add : BitVec.ofNat 64 d + 1#64 = BitVec.ofNat 64 (d + 1) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
    have hs3_x28 : s3.getReg .x28 = BitVec.ofNat 64 (acc + bgsDp (m - 1) (sIdx - d)) := by
      simp only [s3, SymState.toState_getReg, bdpSymDStep1.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs2_x28, hs2_x30, hacc_add]
    have hs3_x29 : s3.getReg .x29 = BitVec.ofNat 64 (d + 1) := by
      simp only [s3, SymState.toState_getReg, bdpSymDStep1.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs2_x29, hd_add]
    have hbr1 : BitVec.slt (BitVec.ofNat 64 cap) (BitVec.ofNat 64 (d + 1)) = decide (cap < d + 1) :=
      bv_ofNat_slt (by omega) (by omega)
    have hsum_split :
        acc + (∑ k ∈ Finset.range (fuel + 1), bgsDp (m - 1) (sIdx - (d + k))) =
        (acc + bgsDp (m - 1) (sIdx - d)) +
          ∑ k ∈ Finset.range fuel, bgsDp (m - 1) (sIdx - (d + 1 + k)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      have hsh : (∑ k ∈ Finset.range fuel, bgsDp (m - 1) (sIdx - (d + (k + 1)))) =
          ∑ k ∈ Finset.range fuel, bgsDp (m - 1) (sIdx - (d + 1 + k)) :=
        Finset.sum_congr rfl fun k _ => by rw [show d + (k + 1) = d + 1 + k by omega]
      rw [hsh]; omega
    by_cases hcap_end : cap < d + 1
    · have hfuel0 : fuel = 0 := by omega
      subst hfuel0
      have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 31) := by
        simp only [s3, SymState.toState_pc, bdpSymDStep1.res, E.eval, BinOp.eval, CmpOp.eval, hs2_x12, hs2_x29, hd_add,
          hbr1, hcap_end, decide_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 27)) 0x10#64
      refine ⟨10, 10, s3, by omega, by omega,
        Steps.of_eq ((hstAddr.trans hstLhu).trans hstStep1) rfl rfl,
        hs3_pc, by rw [hsum_split]; simp [hs3_x28], hregs3, hmem3⟩
    · have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 30) := by
        simp only [s3, SymState.toState_pc, bdpSymDStep1.res, E.eval, BinOp.eval, CmpOp.eval, hs2_x12, hs2_x29, hd_add,
          hbr1, hcap_end, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 27)) 0xc#64
      -- 4. bdpBlkDStep2 (1 step): bge t2, t4, bdp_d
      have hstStep2 := symRun_reloc bdpSymDStep2 bdpIndepDStep2 hsubDStep2 s3 hs3_pc trivial
      set s4 := bdpSymDStep2.res.st.toState s3
        (bdpSymDStep2.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 30) - 0x1000#64))
      have hregs4 : RegsPreserved [.x28, .x29, .x30, .x31] s s4 :=
        hregs3.trans (SymState.regsPreserved bdpPresDStep2 s3 _) (fun _ h => h) (by simp)
      have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a =>
        (SymState.memEq_of_nil bdpMemNilDStep2 s3 _ a).trans (hmem3 a)
      have hs3_x7 : s3.getReg .x7 = BitVec.ofNat 64 sIdx := (hregs3 .x7 (by decide)).trans hx7
      have hbr2 : (!BitVec.slt (BitVec.ofNat 64 sIdx) (BitVec.ofNat 64 (d + 1))) = decide (d + 1 ≤ sIdx) := by
        rw [bv_ofNat_slt (by unfold BGS_E at hsIdx; omega) (by omega)]
        by_cases h : d + 1 ≤ sIdx
        · simp [h, show ¬ (sIdx < d + 1) by omega]
        · simp [h, show sIdx < d + 1 by omega]
      by_cases hs_cont : d + 1 ≤ sIdx
      · have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 20) := by
          simp only [s4, SymState.toState_pc, bdpSymDStep2.res, E.eval, BinOp.eval, CmpOp.eval, hs3_x7, hs3_x29,
            hbr2, hs_cont, decide_true, ↓reduceIte]
          simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 30)) 0xffffffffffffffd8#64
        obtain ⟨kt, ct, t, hkt, hct, hstTail, htpc, htx28, hrtail, htmem⟩ :=
          ih (d + 1) (acc + bgsDp (m - 1) (sIdx - d)) s4 (by omega) (by omega)
            (by omega)
            (fun rem hrem => by unfold MachineState.getHalfword; rw [hmem4]; exact hrow rem hrem)
            hs4_pc ((hregs4 .x5 (by decide)).trans hx5) ((hregs4 .x6 (by decide)).trans hx6)
            ((hregs4 .x7 (by decide)).trans hx7) ((hregs4 .x12 (by decide)).trans hx12)
            ((SymState.regsPreserved bdpPresDStep2 s3 _ .x28 (by decide)).trans hs3_x28)
            ((SymState.regsPreserved bdpPresDStep2 s3 _ .x29 (by decide)).trans hs3_x29)
        refine ⟨11 + kt, 11 + ct, t, by omega, by omega,
          Steps.of_eq (((hstAddr.trans hstLhu).trans hstStep1).trans hstStep2 |>.trans hstTail)
            (by simp only [bdpSymDAddr.res, bdpSymDStep1.res, bdpSymDStep2.res]; try omega) (by simp only [bdpSymDAddr.res, bdpSymDStep1.res, bdpSymDStep2.res]; try omega),
          htpc, by rw [hsum_split]; exact htx28,
          hregs4.trans hrtail (fun _ h => h) (fun _ h => h),
          fun a => (htmem a).trans (hmem4 a)⟩
      · have hfuel0 : fuel = 0 := by omega
        subst hfuel0
        have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 31) := by
          simp only [s4, SymState.toState_pc, bdpSymDStep2.res, E.eval, BinOp.eval, CmpOp.eval, hs3_x7, hs3_x29,
            hbr2, hs_cont, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 30)) 4#64
        refine ⟨11, 11, s4, by omega, by omega,
          Steps.of_eq (((hstAddr.trans hstLhu).trans hstStep1).trans hstStep2) rfl rfl,
          hs4_pc,
          by rw [(SymState.regsPreserved bdpPresDStep2 s3 _ .x28 (by decide)).trans hs3_x28, hsum_split]; simp,
          hregs4, hmem4⟩

private theorem sum_min_eq_bgsDp (m sIdx : Nat) (hm1 : 1 ≤ m) (hm7 : m ≤ 7) :
    (∑ k ∈ Finset.range (min (bgsCap (7 - m)) sIdx + 1), bgsDp (m - 1) (sIdx - k)) =
      bgsDp m sIdx := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel, show 7 - (m' + 1) = 6 - m' by omega, bgsDp, convSpec]
  set cap := bgsCap (6 - m')
  by_cases hle : cap ≤ sIdx
  · rw [min_eq_left hle]
    apply Finset.sum_congr rfl; intro k hk
    have hk' : k ≤ sIdx := by have := Finset.mem_range.mp hk; omega
    simp [hk']
  · rw [min_eq_right (by omega : sIdx ≤ cap)]
    have hsplit : cap + 1 = (sIdx + 1) + (cap - sIdx) := by omega
    conv_rhs => rw [hsplit, Finset.sum_range_add]
    have htail : (∑ x ∈ Finset.range (cap - sIdx),
        if sIdx + 1 + x ≤ sIdx then bgsDp m' (sIdx - (sIdx + 1 + x)) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro x _; simp [show ¬ (sIdx + 1 + x ≤ sIdx) by omega]
    rw [htail, Nat.add_zero]
    apply Finset.sum_congr rfl; intro k hk
    have hk' : k ≤ sIdx := by have := Finset.mem_range.mp hk; omega
    simp [hk']

/-- Each column visits exactly `min cap column + 1` entries. -/
private def columnBudget (cap column : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => 9 + 11 * (min cap column + 1) + columnBudget cap (column + 1) n

/-- Middle `s` loop `bdp_s` (`words 18..37`, fills row `m` for columns `sIdx..11`). -/
private theorem bdp_s_loop {image : Image} {base : Word}
    (hcode : DpLoopAt image base)
    (hsubSInit : CodeAt image (base + BitVec.ofNat 64 (4 * 18)) bdpBlkSInit)
    (hsubDAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 20)) bdpBlkDAddr)
    (hsubDStep1 : CodeAt image (base + BitVec.ofNat 64 (4 * 27)) bdpBlkDStep1)
    (hsubDStep2 : CodeAt image (base + BitVec.ofNat 64 (4 * 30)) bdpBlkDStep2)
    (hsubStoreAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 31)) bdpBlkStoreAddr)
    (hsubSNext : CodeAt image (base + BitVec.ofNat 64 (4 * 36)) bdpBlkSNext)
    (hlhu_code : bgsBuildDpCode[26]? = some 0x000f5f03#32)
    (hsh_code : bgsBuildDpCode[35]? = some 0x01cf1023#32)
    (m : Nat) (hm1 : 1 ≤ m) (hm7 : m ≤ 7) :
    ∀ (remS sIdx : Nat) (s : MachineState),
      sIdx + remS = 17 → 1 ≤ remS →
      (∀ m' < m, ∀ rem ≤ BGS_E,
        (s.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * m' + 2 * rem))).toNat = bgsDp m' rem) →
      (∀ rem < sIdx,
        (s.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * m + 2 * rem))).toNat = bgsDp m rem) →
      s.pc = base + BitVec.ofNat 64 (4 * 18) →
      s.getReg .x5 = ADDR_DP →
      s.getReg .x6 = BitVec.ofNat 64 m →
      s.getReg .x7 = BitVec.ofNat 64 sIdx →
      s.getReg .x11 = 17#64 →
      s.getReg .x12 = BitVec.ofNat 64 (bgsCap (7 - m)) →
      ∃ (k c : Nat) (t : MachineState),
        k ≤ columnBudget (bgsCap (7 - m)) sIdx remS ∧ c ≤ columnBudget (bgsCap (7 - m)) sIdx remS ∧
        Steps image s k c t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 38) ∧
        (∀ m' ≤ m, ∀ rem ≤ BGS_E,
          (t.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * m' + 2 * rem))).toNat = bgsDp m' rem) ∧
        RegsPreserved [.x7, .x28, .x29, .x30, .x31] s t ∧
        MemEqOutside bgsBuildDpMem s t := by
  intro remS
  induction remS with
  | zero => intro sIdx s _ hpos; omega
  | succ remS ih =>
    intro sIdx s hsr _ hprev hcur hpc hx5 hx6 hx7 hx11 hx12
    have hsIdx_le : sIdx ≤ BGS_E := by unfold BGS_E; omega
    -- 1. bdpBlkSInit (2 steps): x28 = 0, x29 = 0
    have hstSInit := symRun_reloc bdpSymSInit bdpIndepSInit hsubSInit s hpc trivial
    set s1 := bdpSymSInit.res.st.toState s
      (bdpSymSInit.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 18) - 0x1000#64))
    have hregs1 : RegsPreserved [.x28, .x29] s s1 := SymState.regsPreserved bdpPresSInit s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bdpMemNilSInit s _
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 20) := by
      simp only [s1, SymState.toState_pc, bdpSymSInit.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 18)) 8#64
    -- 2. bdp_d_loop (≤ 66 steps): computes x28 = bgsDp m sIdx
    have hsum_eq := sum_min_eq_bgsDp m sIdx hm1 hm7
    have hdp_lt : bgsDp m sIdx < 2 ^ 16 := by
      have hle := bgsDp_le_N m hm7 sIdx hsIdx_le; unfold BGS_N at hle; omega
    have hfuel_le : min (bgsCap (7 - m)) sIdx + 1 ≤ 10 := by
      have hc := bgsCap_le_nine (7 - m); omega
    obtain ⟨kd, cd, s2, hkd, hcd, hstD, hs2_pc, hs2_x28, hregsD, hmemD⟩ :=
      bdp_d_loop hcode hsubDAddr hsubDStep1 hsubDStep2 hlhu_code m sIdx (bgsCap (7 - m))
        hm1 hm7 hsIdx_le (bgsCap_le_nine _) (min (bgsCap (7 - m)) sIdx + 1) 0 0 s1
        (by omega) (by omega)
        (by simpa [hsum_eq] using hdp_lt)
        (fun rem hrem => by
          unfold MachineState.getHalfword; rw [hmem1]; exact hprev (m - 1) (by omega) rem hrem)
        hs1_pc ((hregs1 .x5 (by decide)).trans hx5) ((hregs1 .x6 (by decide)).trans hx6)
        ((hregs1 .x7 (by decide)).trans hx7) ((hregs1 .x12 (by decide)).trans hx12)
        (by simp [s1, bdpSymSInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
        (by simp [s1, bdpSymSInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
    have hs2_x28' : s2.getReg .x28 = BitVec.ofNat 64 (bgsDp m sIdx) := by
      simpa [hsum_eq] using hs2_x28
    have hregs2 : RegsPreserved [.x28, .x29, .x30, .x31] s s2 :=
      hregs1.trans hregsD (by decide) (fun _ h => h)
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => (hmemD a).trans (hmem1 a)
    -- 3. bdpBlkStoreAddr (4 steps): x30 = ADDR_DP + 32*m + 2*sIdx
    have hstAddr := symRun_reloc bdpSymStoreAddr bdpIndepStoreAddr hsubStoreAddr s2 hs2_pc trivial
    set s3 := bdpSymStoreAddr.res.st.toState s2
      (bdpSymStoreAddr.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 31) - 0x1000#64))
    have hregs3 : RegsPreserved [.x28, .x29, .x30, .x31] s s3 :=
      hregs2.trans (SymState.regsPreserved bdpPresStoreAddr s2 _) (fun _ h => h) (by decide)
    have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil bdpMemNilStoreAddr s2 _ a).trans (hmem2 a)
    have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 35) := by
      simp only [s3, SymState.toState_pc, bdpSymStoreAddr.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 31)) 0x10#64
    have hs3_x30 : s3.getReg .x30 = ADDR_DP + BitVec.ofNat 64 (64 * m + 2 * sIdx) := by
      have h2x5 : s2.getReg .x5 = ADDR_DP := (hregs2 .x5 (by decide)).trans hx5
      have h2x6 : s2.getReg .x6 = BitVec.ofNat 64 m := (hregs2 .x6 (by decide)).trans hx6
      have h2x7 : s2.getReg .x7 = BitVec.ofNat 64 sIdx := (hregs2 .x7 (by decide)).trans hx7
      simp only [s3, SymState.toState_getReg, bdpSymStoreAddr.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, h2x5, h2x6, h2x7]
      rw [bv_ofNat_shl6_eq (by omega), bv_ofNat_shl1_eq (by omega), bv_ofNat_add]
    have hs3_x28 : s3.getReg .x28 = BitVec.ofNat 64 (bgsDp m sIdx) :=
      (SymState.regsPreserved bdpPresStoreAddr s2 _ .x28 (by decide)).trans hs2_x28'
    -- 4. sh x28, 0(x30) (1 step)
    have hfetch_sh : fetch image s3 = some (.base (.SH .x30 .x28 0#12)) := by
      rw [dpLoopFetch hcode 35 (by decide) 0x01cf1023#32 hsh_code s3 hs3_pc, decode_sh_x30_x28_0]
    have hvalid_sh : accessValid (s3.getReg .x30 + signExtend12 0#12) 2 = true := by
      rw [hs3_x30, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact accessValid_dp_hw (by omega) (by omega)
    have hstSh := Steps.of_sh hfetch_sh hvalid_sh
    set s4 := (s3.setHalfword (s3.getReg .x30 + signExtend12 0#12) ((s3.getReg .x28).truncate 16)).setPC
      (s3.pc + 4#64)
    have hregs4 : RegsPreserved [.x28, .x29, .x30, .x31] s s4 :=
      hregs3.trans ((setHalfword_regsPreserved [] s3 _ _).trans (setPC_regsPreserved [] _ _)
        (fun _ h => h) (by simp)) (fun _ h => h) (by simp)
    have hmem4_out : MemEqOutside bgsBuildDpMem s s4 := by
      intro a ha
      have h1 := setHalfword_dp_mem s3 (off := 64 * m + 2 * sIdx) (by omega) ((s3.getReg .x28).truncate 16) a ha
      simp only [s4, MachineState.getMem_setPC, hs3_x30, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact h1.trans (hmem3 a)
    have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 36) := by
      simp only [s4, pc_setPC, hs3_pc]
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
    have hs4_hw_eq : (s4.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * m + 2 * sIdx))).toNat = bgsDp m sIdx := by
      simp only [s4, getHalfword_setPC, hs3_x30, hs3_x28,
        show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [getHalfword_setHalfword_eq, bv_truncate16_ofNat_toNat hdp_lt]
    have hs4_hw_ne : ∀ off < 512, off % 2 = 0 → off ≠ 64 * m + 2 * sIdx →
        s4.getHalfword (ADDR_DP + BitVec.ofNat 64 off) = s.getHalfword (ADDR_DP + BitVec.ofNat 64 off) := by
      intro off hoff hal hne
      simp only [s4, getHalfword_setPC, hs3_x30,
        show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [getHalfword_setHalfword_ne _ _ _ _
        (by rw [show ADDR_DP = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
        (by rw [show ADDR_DP = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
        (dp_addr_ne (by omega) (by omega) hne)]
      unfold MachineState.getHalfword; rw [hmem3]
    -- 5. bdpBlkSNext (2 steps): x7 := sIdx + 1, blt x7, 12, bdp_s
    have hstNext := symRun_reloc bdpSymSNext bdpIndepSNext hsubSNext s4 hs4_pc trivial
    set s5 := bdpSymSNext.res.st.toState s4
      (bdpSymSNext.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 36) - 0x1000#64))
    have hregs5 : RegsPreserved [.x7, .x28, .x29, .x30, .x31] s s5 :=
      hregs4.trans (SymState.regsPreserved bdpPresSNext s4 _) (by decide) (by decide)
    have hmem5_eq : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil bdpMemNilSNext s4 _
    have hmem5_out : MemEqOutside bgsBuildDpMem s s5 :=
      fun a ha => (hmem5_eq a).trans (hmem4_out a ha)
    have hs4_x7 : s4.getReg .x7 = BitVec.ofNat 64 sIdx := (hregs4 .x7 (by decide)).trans hx7
    have hs4_x11 : s4.getReg .x11 = 17#64 := (hregs4 .x11 (by decide)).trans hx11
    have hs_add : BitVec.ofNat 64 sIdx + 1#64 = BitVec.ofNat 64 (sIdx + 1) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
    have hbrS : BitVec.slt (BitVec.ofNat 64 (sIdx + 1)) 17#64 = decide (sIdx + 1 < 17) := by
      rw [show (17#64 : Word) = BitVec.ofNat 64 17 by rfl]
      exact bv_ofNat_slt (by omega) (by decide)
    have hprev5 : ∀ m' < m, ∀ rem ≤ BGS_E,
        (s5.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * m' + 2 * rem))).toNat = bgsDp m' rem := by
      intro m' hm' rem hrem
      have : s5.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * m' + 2 * rem)) =
          s4.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * m' + 2 * rem)) := by
        unfold MachineState.getHalfword; rw [hmem5_eq]
      rw [this, hs4_hw_ne _ (by unfold BGS_E at hrem; omega) (by omega) (by unfold BGS_E at hrem; omega)]
      exact hprev m' hm' rem hrem
    have hcur5 : ∀ rem < sIdx + 1,
        (s5.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * m + 2 * rem))).toNat = bgsDp m rem := by
      intro rem hrem
      have : s5.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * m + 2 * rem)) =
          s4.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * m + 2 * rem)) := by
        unfold MachineState.getHalfword; rw [hmem5_eq]
      rw [this]
      by_cases hlt : rem < sIdx
      · rw [hs4_hw_ne _ (by omega) (by omega) (by omega)]; exact hcur rem hlt
      · have heq : rem = sIdx := by omega
        subst heq; exact hs4_hw_eq
    cases remS with
    | zero =>
      have hsIdx11 : sIdx = 16 := by omega
      have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 38) := by
        simp only [s5, SymState.toState_pc, bdpSymSNext.res, E.eval, BinOp.eval, CmpOp.eval, hs4_x7, hs4_x11, hs_add, hbrS,
          show ¬ (sIdx + 1 < 17) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 36)) 8#64
      refine ⟨2 + kd + 4 + 1 + 2, 2 + cd + 4 + 1 + 2, s5, by simp only [columnBudget]; omega, by simp only [columnBudget]; omega,
        Steps.of_eq ((((hstSInit.trans hstD).trans hstAddr).trans hstSh).trans hstNext)
          (by simp only [bdpSymSInit.res, bdpSymStoreAddr.res, bdpSymSNext.res]; try omega) (by simp only [bdpSymSInit.res, bdpSymStoreAddr.res, bdpSymSNext.res]; try omega),
        hs5_pc, ?_, hregs5, hmem5_out⟩
      intro m' hm' rem hrem
      by_cases hlt : m' < m
      · exact hprev5 m' hlt rem hrem
      · have heq : m' = m := by omega
        subst heq; exact hcur5 rem (by unfold BGS_E at hrem; omega)
    | succ remS' =>
      have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 18) := by
        simp only [s5, SymState.toState_pc, bdpSymSNext.res, E.eval, BinOp.eval, CmpOp.eval, hs4_x7, hs4_x11, hs_add, hbrS,
          show sIdx + 1 < 17 by omega, decide_true, ↓reduceIte]
        simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 36)) 0xffffffffffffffb8#64
      have hs5_x7 : s5.getReg .x7 = BitVec.ofNat 64 (sIdx + 1) := by
        simp only [s5, SymState.toState_getReg, bdpSymSNext.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs4_x7, hs_add]
      obtain ⟨kt, ct, t, hkt, hct, hstTail, htpc, htrow, hrtail, hmtail⟩ :=
        ih (sIdx + 1) s5 (by omega) (by omega) hprev5 hcur5 hs5_pc
          ((hregs5 .x5 (by decide)).trans hx5) ((hregs5 .x6 (by decide)).trans hx6)
          hs5_x7 ((hregs5 .x11 (by decide)).trans hx11) ((hregs5 .x12 (by decide)).trans hx12)
      refine ⟨2 + kd + 4 + 1 + 2 + kt, 2 + cd + 4 + 1 + 2 + ct, t, by rw [columnBudget]; omega, by rw [columnBudget]; omega,
        Steps.of_eq (((((hstSInit.trans hstD).trans hstAddr).trans hstSh).trans hstNext).trans hstTail)
          (by simp only [bdpSymSInit.res, bdpSymStoreAddr.res, bdpSymSNext.res]; try omega) (by simp only [bdpSymSInit.res, bdpSymStoreAddr.res, bdpSymSNext.res]; try omega),
        htpc, htrow,
        hregs5.trans hrtail (fun _ h => h) (fun _ h => h),
        hmem5_out.trans hmtail⟩

def rowsBudget (m : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => 6 + columnBudget (bgsCap (7 - m)) 0 17 + rowsBudget (m + 1) n

/-- Outer `m` loop `bdp_m` (`words 14..39`, fills rows `m..7`). -/
private theorem bdp_m_loop {image : Image} {base : Word}
    (hcode : DpLoopAt image base)
    (hsubMAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) bdpBlkMAddr)
    (hsubSZero : CodeAt image (base + BitVec.ofNat 64 (4 * 17)) bdpBlkSZero)
    (hsubSInit : CodeAt image (base + BitVec.ofNat 64 (4 * 18)) bdpBlkSInit)
    (hsubDAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 20)) bdpBlkDAddr)
    (hsubDStep1 : CodeAt image (base + BitVec.ofNat 64 (4 * 27)) bdpBlkDStep1)
    (hsubDStep2 : CodeAt image (base + BitVec.ofNat 64 (4 * 30)) bdpBlkDStep2)
    (hsubStoreAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 31)) bdpBlkStoreAddr)
    (hsubSNext : CodeAt image (base + BitVec.ofNat 64 (4 * 36)) bdpBlkSNext)
    (hsubMNext : CodeAt image (base + BitVec.ofNat 64 (4 * 38)) bdpBlkMNext)
    (hlbu_code : bgsBuildDpCode[16]? = some 0x0003c603#32)
    (hlhu_code : bgsBuildDpCode[26]? = some 0x000f5f03#32)
    (hsh_code : bgsBuildDpCode[35]? = some 0x01cf1023#32) :
    ∀ (remM m : Nat) (s : MachineState),
      1 ≤ m → m + remM = 8 → 1 ≤ remM →
      CCapTableAt s →
      (∀ m' < m, ∀ rem ≤ BGS_E,
        (s.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * m' + 2 * rem))).toNat = bgsDp m' rem) →
      s.pc = base + BitVec.ofNat 64 (4 * 14) →
      s.getReg .x5 = ADDR_DP →
      s.getReg .x6 = BitVec.ofNat 64 m →
      s.getReg .x10 = 7#64 →
      s.getReg .x11 = 17#64 →
      s.getReg .x13 = ADDR_CCAP →
      ∃ (k c : Nat) (t : MachineState),
        k ≤ rowsBudget m remM ∧ c ≤ rowsBudget m remM ∧
        Steps image s k c t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 40) ∧
        BgsDpTableAt t ∧
        RegsPreserved [.x6, .x7, .x12, .x28, .x29, .x30, .x31] s t ∧
        MemEqOutside bgsBuildDpMem s t := by
  intro remM
  induction remM with
  | zero => intro m s _ _ hpos; omega
  | succ remM ih =>
    intro m s hm1 hmr _ hccap hprev hpc hx5 hx6 hx10 hx11 hx13
    have hm7 : m ≤ 7 := by omega
    -- 1. bdpBlkMAddr (2 steps): x7 = ADDR_CCAP + (7 - m)
    have hstMAddr := symRun_reloc bdpSymMAddr bdpIndepMAddr hsubMAddr s hpc trivial
    set s1 := bdpSymMAddr.res.st.toState s
      (bdpSymMAddr.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 14) - 0x1000#64))
    have hregs1 : RegsPreserved [.x7] s s1 := SymState.regsPreserved bdpPresMAddr s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bdpMemNilMAddr s _
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 16) := by
      simp only [s1, SymState.toState_pc, bdpSymMAddr.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 14)) 8#64
    have h7m_sub : 7#64 - BitVec.ofNat 64 m = BitVec.ofNat 64 (7 - m) := by
      rw [show (7#64 : Word) = BitVec.ofNat 64 7 by rfl]
      exact bv_ofNat_sub hm7 (by decide)
    have hs1_x7 : s1.getReg .x7 = ADDR_CCAP + BitVec.ofNat 64 (7 - m) := by
      simp only [s1, SymState.toState_getReg, bdpSymMAddr.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hx10, hx6, hx13, h7m_sub]
    -- 2. lbu x12, 0(x7) (1 step)
    have hfetch_lbu : fetch image s1 = some (.base (.LBU .x12 .x7 0#12)) := by
      rw [dpLoopFetch hcode 16 (by decide) 0x0003c603#32 hlbu_code s1 hs1_pc, decode_lbu_x12_x7_0]
    have hvalid_lbu : accessValid (s1.getReg .x7 + signExtend12 0#12) 1 = true := by
      rw [hs1_x7, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact accessValid_ccap_byte (by omega)
    have hstLbu := Steps.of_lbu hfetch_lbu hvalid_lbu
    set s2 := (s1.setReg .x12 ((s1.getByte (s1.getReg .x7 + signExtend12 0#12)).zeroExtend 64)).setPC
      (s1.pc + 4#64)
    have hregs2 : RegsPreserved [.x7, .x12] s s2 :=
      hregs1.trans ((setReg_regsPreserved (by decide : .x12 ∈ [.x7, .x12]) s1 _).trans
        (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)) (by decide) (fun _ h => h)
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => by
      simp only [s2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 17) := by
      simp only [s2, pc_setPC, hs1_pc]
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
    have hs2_x12 : s2.getReg .x12 = BitVec.ofNat 64 (bgsCap (7 - m)) := by
      simp only [s2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x12) (by decide),
        hs1_x7, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      have hb : s1.getByte (ADDR_CCAP + BitVec.ofNat 64 (7 - m)) = BitVec.ofNat 8 (bgsCap (7 - m)) := by
        unfold MachineState.getByte; rw [hmem1]; exact hccap (7 - m) (by omega)
      rw [hb]
      apply BitVec.eq_of_toNat_eq
      rw [bv_zeroExtend8_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bgsCap_val_lt_256 _),
          bv_ofNat_toNat_of_lt (lt_trans (bgsCap_val_lt_256 _) (by decide))]
    -- 3. bdpBlkSZero (1 step): x7 = 0
    have hstSZ := symRun_reloc bdpSymSZero bdpIndepSZero hsubSZero s2 hs2_pc trivial
    set s3 := bdpSymSZero.res.st.toState s2
      (bdpSymSZero.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 17) - 0x1000#64))
    have hregs3 : RegsPreserved [.x7, .x12] s s3 :=
      hregs2.trans (SymState.regsPreserved bdpPresSZero s2 _) (fun _ h => h) (by decide)
    have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil bdpMemNilSZero s2 _ a).trans (hmem2 a)
    have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 18) := by
      simp only [s3, SymState.toState_pc, bdpSymSZero.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 17)) 4#64
    -- 4. bdp_s_loop (≤ 900 steps)
    obtain ⟨ks, cs, s4, hks, hcs, hstS, hs4_pc, hrow4, hregsS, hmem4⟩ :=
      bdp_s_loop hcode hsubSInit hsubDAddr hsubDStep1 hsubDStep2 hsubStoreAddr hsubSNext
        hlhu_code hsh_code m hm1 hm7 17 0 s3 rfl (by decide)
        (fun m' hm' rem hrem => by
          unfold MachineState.getHalfword; rw [hmem3]; exact hprev m' hm' rem hrem)
        (fun rem hrem => by omega)
        hs3_pc ((hregs3 .x5 (by decide)).trans hx5) ((hregs3 .x6 (by decide)).trans hx6)
        (by simp [s3, bdpSymSZero.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
        ((hregs3 .x11 (by decide)).trans hx11)
        ((SymState.regsPreserved bdpPresSZero s2 _ .x12 (by decide)).trans hs2_x12)
    have hregs4 : RegsPreserved [.x7, .x12, .x28, .x29, .x30, .x31] s s4 :=
      hregs3.trans hregsS (by decide) (by decide)
    have hmem4' : MemEqOutside bgsBuildDpMem s s4 :=
      fun a ha => (hmem4 a ha).trans (hmem3 a)
    -- 5. bdpBlkMNext (2 steps): x6 := m + 1, bge x10, x6, bdp_m
    have hstNext := symRun_reloc bdpSymMNext bdpIndepMNext hsubMNext s4 hs4_pc trivial
    set s5 := bdpSymMNext.res.st.toState s4
      (bdpSymMNext.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 38) - 0x1000#64))
    have hregs5 : RegsPreserved [.x6, .x7, .x12, .x28, .x29, .x30, .x31] s s5 :=
      hregs4.trans (SymState.regsPreserved bdpPresMNext s4 _) (by decide) (by decide)
    have hmem5_eq : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil bdpMemNilMNext s4 _
    have hmem5 : MemEqOutside bgsBuildDpMem s s5 := fun a ha => (hmem5_eq a).trans (hmem4' a ha)
    have hs4_x6 : s4.getReg .x6 = BitVec.ofNat 64 m := (hregs4 .x6 (by decide)).trans hx6
    have hs4_x10 : s4.getReg .x10 = 7#64 := (hregs4 .x10 (by decide)).trans hx10
    have hm_add : BitVec.ofNat 64 m + 1#64 = BitVec.ofNat 64 (m + 1) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
    have hbrM : (!BitVec.slt 7#64 (BitVec.ofNat 64 (m + 1))) = decide (m + 1 ≤ 7) := by
      rw [show (7#64 : Word) = BitVec.ofNat 64 7 by rfl, bv_ofNat_slt (by decide) (by omega)]
      by_cases h : m + 1 ≤ 7
      · simp [h, show ¬ (7 < m + 1) by omega]
      · simp [h, show 7 < m + 1 by omega]
    have hrow5 : ∀ m' ≤ m, ∀ rem ≤ BGS_E,
        (s5.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * m' + 2 * rem))).toNat = bgsDp m' rem := by
      intro m' hm' rem hrem
      unfold MachineState.getHalfword; rw [hmem5_eq]; exact hrow4 m' hm' rem hrem
    cases remM with
    | zero =>
      have hm_eq : m = 7 := by omega
      subst hm_eq
      have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 40) := by
        simp only [s5, SymState.toState_pc, bdpSymMNext.res, E.eval, BinOp.eval, CmpOp.eval, hs4_x6, hs4_x10, hm_add, hbrM]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 38)) 8#64
      refine ⟨2 + 1 + 1 + ks + 2, 2 + 1 + 1 + cs + 2, s5, by simp only [rowsBudget]; omega, by simp only [rowsBudget]; omega,
        Steps.of_eq ((((hstMAddr.trans hstLbu).trans hstSZ).trans hstS).trans hstNext)
          (by simp only [bdpSymMAddr.res, bdpSymSZero.res, bdpSymMNext.res]; try omega) (by simp only [bdpSymMAddr.res, bdpSymSZero.res, bdpSymMNext.res]; try omega),
        hs5_pc, hrow5, hregs5, hmem5⟩
    | succ remM' =>
      have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 14) := by
        simp only [s5, SymState.toState_pc, bdpSymMNext.res, E.eval, BinOp.eval, CmpOp.eval, hs4_x6, hs4_x10, hm_add, hbrM,
          show m + 1 ≤ 7 by omega, decide_true, ↓reduceIte]
        simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 38)) 0xffffffffffffffa0#64
      have hs5_x6 : s5.getReg .x6 = BitVec.ofNat 64 (m + 1) := by
        simp only [s5, SymState.toState_getReg, bdpSymMNext.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs4_x6, hm_add]
      have hccap5 : CCapTableAt s5 := by
        intro j hj
        rw [hmem5.getByte (by decide) (ADDR_CCAP + BitVec.ofNat 64 j) (by
          intro r hr; simp only [bgsBuildDpMem, List.mem_singleton] at hr; subst hr
          rw [show ADDR_CCAP = BitVec.ofNat 64 0x1320 by rfl, bv_ofNat_add,
              bv_ofNat_toNat_of_lt (by omega)]
          left; omega)]
        exact hccap j hj
      obtain ⟨kt, ct, t, hkt, hct, hstTail, htpc, htDp, hrtail, hmtail⟩ :=
        ih (m + 1) s5 (by omega) (by omega) (by omega) hccap5
          (fun m' hm' rem hrem => hrow5 m' (by omega) rem hrem)
          hs5_pc ((hregs5 .x5 (by decide)).trans hx5) hs5_x6
          ((hregs5 .x10 (by decide)).trans hx10) ((hregs5 .x11 (by decide)).trans hx11)
          ((hregs5 .x13 (by decide)).trans hx13)
      refine ⟨2 + 1 + 1 + ks + 2 + kt, 2 + 1 + 1 + cs + 2 + ct, t, by rw [rowsBudget]; omega, by rw [rowsBudget]; omega,
        Steps.of_eq (((((hstMAddr.trans hstLbu).trans hstSZ).trans hstS).trans hstNext).trans hstTail)
          (by simp only [bdpSymMAddr.res, bdpSymSZero.res, bdpSymMNext.res]; try omega) (by simp only [bdpSymMAddr.res, bdpSymSZero.res, bdpSymMNext.res]; try omega),
        htpc, htDp,
        hregs5.trans hrtail (fun _ h => h) (fun _ h => h),
        hmem5.trans hmtail⟩

end VerifyDpLoop

/-- The only row read before the DP routine writes it is row zero. -/
def DpRowZero (s : MachineState) : Prop :=
  ∀ k < 5, s.getMem (ADDR_DP + BitVec.ofNat 64 (8 * k)) = 0#64

theorem dpRowZero_addr (k : Nat) (hk : k < 5) :
    (ADDR_DP + BitVec.ofNat 64 (8 * k)).toNat = 0x1400 + 8 * k := by
  rw [show ADDR_DP = BitVec.ofNat 64 0x1400 from rfl, bv_ofNat_add,
    bv_ofNat_toNat_of_lt (by omega)]

private def compactDpPrefix := compactBgsBuildDpCode.take 8
shrincs_block compactDpInit := symRun {} compactDpPrefix 0x1000#64 9

set_option maxHeartbeats 600000 in
theorem compactBgsBuildDp_spec {image : Image} {base : Word}
    (hcode : CodeAt image base compactBgsBuildDpCode)
    (s : MachineState) (pc : s.pc = base) (caps : CCapTableAt s) (zero : DpRowZero s) :
    ∃ (k c : Nat) (t : MachineState),
      k ≤ 8327 ∧ c ≤ 8327 ∧
      Steps image s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      BgsDpTableAt t ∧
      RegsPreserved bgsBuildDpClob s t ∧
      MemEqOutside bgsBuildDpMem s t := by
  have hpre : CodeAt image base compactDpPrefix := by
    simpa [compactDpPrefix] using CodeAt.sub hcode 0 8 (by decide)
  have st := symRun_reloc compactDpInit rfl hpre s pc trivial
  set u := compactDpInit.res.st.toState s (compactDpInit.res.pc.eval s + (base - 0x1000#64))
  have upc : u.pc = base + BitVec.ofNat 64 (4 * 8) := bv_reloc_pc0 base 32#64
  have reg : RegsPreserved [.x5, .x6, .x10, .x11, .x13] s u :=
    SymState.regsPreserved (st := compactDpInit.res.st) rfl s _
  have mem : ∀ a, u.getMem a = if a = ADDR_DP then 1#64 else s.getMem a := by
    intro a
    have hz : s.getMem ADDR_DP = 0#64 := by simpa using zero 0 (by decide)
    simp only [u, SymState.toState_getMem, compactDpInit.res, memEval, Addr.eval, E.eval, BinOp.eval]
    rw [show (0x1400#64 : Word) = ADDR_DP from rfl, hz] <;> rfl
  have frame : MemEqOutside bgsBuildDpMem s u := by
    intro a ha
    rw [mem, if_neg]
    intro he
    have h := ha (0x1400, 0x1600) (by simp [bgsBuildDpMem])
    rw [he] at h
    revert h
    decide
  have capsU : CCapTableAt u := by
    intro j hj
    rw [frame.getByte (by decide) _ (by
      intro r hr
      simp only [bgsBuildDpMem, List.mem_singleton] at hr
      subst r
      left
      rw [show ADDR_CCAP = BitVec.ofNat 64 0x1320 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
      omega)]
    exact caps j hj
  have rowU : ∀ m < 1, ∀ rem ≤ BGS_E,
      (u.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * m + 2 * rem))).toNat = bgsDp m rem := by
    intro m hm rem hrem
    have h0 : m = 0 := by omega
    subst m
    unfold BGS_E at hrem
    have addrEq : alignToDword (ADDR_DP + BitVec.ofNat 64 (2 * rem)) =
        ADDR_DP + BitVec.ofNat 64 (8 * (rem / 4)) := by
      apply BitVec.eq_of_toNat_eq
      rw [alignToDword_toNat, dpRowZero_addr (rem / 4) (by omega),
        show ADDR_DP = BitVec.ofNat 64 0x1400 from rfl, bv_ofNat_add,
        bv_ofNat_toNat_of_lt (by omega)]
      omega
    unfold MachineState.getHalfword
    simp only [Nat.mul_zero, Nat.zero_add]
    rw [addrEq, mem]
    by_cases hr : rem / 4 = 0
    · have hsmall : rem < 4 := by omega
      rw [hr, if_pos (by decide : ADDR_DP + BitVec.ofNat 64 (8 * 0) = ADDR_DP)]
      interval_cases rem <;> decide
    · have hneq : ADDR_DP + BitVec.ofNat 64 (8 * (rem / 4)) ≠ ADDR_DP := by
        intro he
        have h := congrArg BitVec.toNat he
        rw [dpRowZero_addr _ (by omega), show ADDR_DP.toNat = 0x1400 from rfl] at h
        omega
      rw [if_neg hneq, zero _ (by omega)]
      cases rem with
      | zero => omega
      | succ r => simp [extractHalfword, bgsDp]
  -- The outer loop still has the original body. Its virtual base accounts for the shorter prefix.
  let loopBase := base - 24#64
  have rebase (i : Nat) (hi : 6 ≤ i) (hsmall : i ≤ 40) :
      loopBase + BitVec.ofNat 64 (4 * i) = base + BitVec.ofNat 64 (4 * (i - 6)) := by
    change (base - 24#64) + BitVec.ofNat 64 (4 * i) = _
    rw [BitVec.sub_eq_add_neg, show -(24#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 24) by decide, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (2 ^ 64 - 24)),
      bv_ofNat_add_neg_nat (a := 4 * i) (k := 24) (by omega) (by omega)]
    congr 2
    omega
  have loop : VerifyDpLoop.DpLoopAt image loopBase := by
    unfold VerifyDpLoop.DpLoopAt
    rw [rebase 14 (by decide) (by decide)]
    exact CodeAt.sub hcode 8 27 (by decide)
  obtain ⟨km, cm, v, hk, hc, run, vpc, dp, vr, vm⟩ :=
    VerifyDpLoop.bdp_m_loop loop
      (VerifyDpLoop.dpLoopSub loop 14 2 (by decide) (by decide))
      (VerifyDpLoop.dpLoopSub loop 17 1 (by decide) (by decide))
      (VerifyDpLoop.dpLoopSub loop 18 2 (by decide) (by decide))
      (VerifyDpLoop.dpLoopSub loop 20 6 (by decide) (by decide))
      (VerifyDpLoop.dpLoopSub loop 27 3 (by decide) (by decide))
      (VerifyDpLoop.dpLoopSub loop 30 1 (by decide) (by decide))
      (VerifyDpLoop.dpLoopSub loop 31 4 (by decide) (by decide))
      (VerifyDpLoop.dpLoopSub loop 36 2 (by decide) (by decide))
      (VerifyDpLoop.dpLoopSub loop 38 2 (by decide) (by decide))
      rfl rfl rfl 7 1 u le_rfl rfl (by decide) capsU rowU
      (by rw [rebase 14 (by decide) (by decide)]; exact upc) rfl rfl rfl rfl rfl
  change km ≤ 8318 at hk
  change cm ≤ 8318 at hc
  have ret := Steps.of_ret hcode 34 rfl v (by rw [vpc, rebase 40 (by decide) (by decide)])
  have regs : RegsPreserved bgsBuildDpClob s v := reg.trans vr (by decide) (by decide)
  refine ⟨8 + km + 1, 8 + cm + 1, v.setPC (v.getReg .x1 &&& ~~~1#64), by omega, by omega,
    (st.trans run).trans ret, ?_, ?_,
    regs.trans (setPC_regsPreserved [] _ _) (fun _ x => x) (by simp),
    (frame.trans vm).trans (setPC_memEqOutside bgsBuildDpMem _ _)⟩
  · change v.getReg .x1 &&& ~~~1#64 = _
    rw [regs .x1 (by decide)]
  · intro m hm r hr
    rw [getHalfword_setPC]
    exact dp m hm r hr


/-! ============================================================================
    SECTION 2: `bgs_unrank` (`31` insns, shared between `sign` and `verify`)
    ============================================================================ -/

/-- Exact set of registers clobbered by `bgs_unrank`. -/
def bgsUnrankClob : List Reg := bgsBuildDpClob

/-- Memory range written by `bgs_unrank`: `ADDR_DIGITS[0..7)` inside `[0x1300, 0x1308)`. -/
def bgsUnrankMem : List (Nat × Nat) := [(0x1300, 0x1308)]

private def buBlkInit      : List (BitVec 32) := (bgsUnrankCode.drop 0).take 9
private def buBlkJAddr     : List (BitVec 32) := (bgsUnrankCode.drop 9).take 1
private def buBlkDZero     : List (BitVec 32) := (bgsUnrankCode.drop 11).take 1
private def buBlkDAddr     : List (BitVec 32) := (bgsUnrankCode.drop 12).take 7
private def buBlkDBr       : List (BitVec 32) := (bgsUnrankCode.drop 20).take 1
private def buBlkDStep     : List (BitVec 32) := (bgsUnrankCode.drop 21).take 3
private def buBlkFoundAddr : List (BitVec 32) := (bgsUnrankCode.drop 24).take 1
private def buBlkJNext     : List (BitVec 32) := (bgsUnrankCode.drop 26).take 3

shrincs_block buSymInit      := symRun {} buBlkInit 0x1000#64 12
shrincs_block buSymJAddr     := symRun {} buBlkJAddr 0x1000#64 4
shrincs_block buSymDZero     := symRun {} buBlkDZero 0x1000#64 4
shrincs_block buSymDAddr     := symRun {} buBlkDAddr 0x1000#64 10
shrincs_block buSymDBr       := symRun {} buBlkDBr 0x1000#64 4
shrincs_block buSymDStep     := symRun {} buBlkDStep 0x1000#64 6
shrincs_block buSymFoundAddr := symRun {} buBlkFoundAddr 0x1000#64 4
shrincs_block buSymJNext     := symRun {} buBlkJNext 0x1000#64 6

private theorem buIndepInit      : allPcIndep buBlkInit = true := rfl
private theorem buIndepJAddr     : allPcIndep buBlkJAddr = true := rfl
private theorem buIndepDZero     : allPcIndep buBlkDZero = true := rfl
private theorem buIndepDAddr     : allPcIndep buBlkDAddr = true := rfl
private theorem buIndepDBr       : allPcIndep buBlkDBr = true := rfl
private theorem buIndepDStep     : allPcIndep buBlkDStep = true := rfl
private theorem buIndepFoundAddr : allPcIndep buBlkFoundAddr = true := rfl
private theorem buIndepJNext     : allPcIndep buBlkJNext = true := rfl

private theorem buPresInit      : regFilePreserved [.x5, .x6, .x7, .x11, .x13, .x28] buSymInit.res.st.regs = true := rfl
private theorem buPresJAddr     : regFilePreserved [.x29] buSymJAddr.res.st.regs = true := rfl
private theorem buPresDZero     : regFilePreserved [.x29] buSymDZero.res.st.regs = true := rfl
private theorem buPresDAddr     : regFilePreserved [.x30, .x31] buSymDAddr.res.st.regs = true := rfl
private theorem buPresDBr       : regFilePreserved [] buSymDBr.res.st.regs = true := rfl
private theorem buPresDStep     : regFilePreserved [.x10, .x29] buSymDStep.res.st.regs = true := rfl
private theorem buPresFoundAddr : regFilePreserved [.x30] buSymFoundAddr.res.st.regs = true := rfl
private theorem buPresJNext     : regFilePreserved [.x7, .x28] buSymJNext.res.st.regs = true := rfl

private theorem buMemNilInit      : buSymInit.res.st.mem = [] := rfl
private theorem buMemNilJAddr     : buSymJAddr.res.st.mem = [] := rfl
private theorem buMemNilDZero     : buSymDZero.res.st.mem = [] := rfl
private theorem buMemNilDAddr     : buSymDAddr.res.st.mem = [] := rfl
private theorem buMemNilDBr       : buSymDBr.res.st.mem = [] := rfl
private theorem buMemNilDStep     : buSymDStep.res.st.mem = [] := rfl
private theorem buMemNilFoundAddr : buSymFoundAddr.res.st.mem = [] := rfl
private theorem buMemNilJNext     : buSymJNext.res.st.mem = [] := rfl

private theorem decode_lbu_x12_x29_0 : decodeInstruction 0x000ec603#32 = some (.base (.LBU .x12 .x29 0#12)) := rfl
private theorem decode_sb_x30_x29_0  : decodeInstruction 0x01df0023#32 = some (.base (.SB .x30 .x29 0#12)) := rfl
private theorem decode_sb_x6_x7_6    : decodeInstruction 0x00730323#32 = some (.base (.SB .x6 .x7 6#12)) := rfl

private theorem setByte_digits_unrankMem (s : MachineState) {n : Nat} (hn : n < 8) (b : BitVec 8) :
    MemEqOutside bgsUnrankMem s (s.setByte (ADDR_DIGITS + BitVec.ofNat 64 n) b) := by
  apply setByte_memEqOutside
  intro addr haddr heq
  have h1 := haddr (0x1300, 0x1308) (by simp [bgsUnrankMem])
  rw [heq, alignToDword_toNat, show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega)] at h1
  omega

private theorem bgsUnrankStep_bounds (m rem cap : Nat) :
    ∀ (fuel d r : Nat), d + fuel = cap + 1 →
      r < (∑ k ∈ Finset.range fuel, if d + k ≤ rem then bgsDp m (rem - (d + k)) else 0) →
      let p := bgsUnrankStep m rem r d fuel
      d ≤ p.1 ∧ p.1 ≤ cap ∧ p.1 ≤ rem ∧ p.2 < bgsDp m (rem - p.1) := by
  intro fuel
  induction fuel with
  | zero => intro d r _ hr; simp at hr
  | succ fuel ih =>
    intro d r hdf hr
    rw [Finset.sum_range_succ'] at hr
    simp only [Nat.add_zero] at hr
    unfold bgsUnrankStep
    by_cases hlt : r < (if d ≤ rem then bgsDp m (rem - d) else 0)
    · simp only [hlt, ↓reduceIte]
      have hdrem : d ≤ rem := by by_contra h; simp [h] at hlt
      simp only [hdrem, ↓reduceIte] at hlt
      exact ⟨le_rfl, by omega, hdrem, hlt⟩
    · simp only [hlt, ↓reduceIte]
      set c := if d ≤ rem then bgsDp m (rem - d) else 0
      have hrc : r - c < ∑ k ∈ Finset.range fuel,
          if d + 1 + k ≤ rem then bgsDp m (rem - (d + 1 + k)) else 0 := by
        have hsum : (∑ k ∈ Finset.range fuel, if d + (k + 1) ≤ rem then bgsDp m (rem - (d + (k + 1))) else 0) =
            ∑ k ∈ Finset.range fuel, if d + 1 + k ≤ rem then bgsDp m (rem - (d + 1 + k)) else 0 :=
          Finset.sum_congr rfl fun k _ => by rw [show d + (k + 1) = d + 1 + k by omega]
        omega
      obtain ⟨h1, h2, h3, h4⟩ := ih (d + 1) (r - c) (by omega) hrc
      exact ⟨by omega, h2, h3, h4⟩

/-- Inner search loop `bu_d` (`words 12..23`, exits at `word 24`), exact match to `bgsUnrankStep`. -/
private theorem compactBu_d_loop {image : Image} {base : Word}
    (hsubDAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 12)) buBlkDAddr)
    (hsubDBr : CodeAt image (base + BitVec.ofNat 64 (4 * 20)) buBlkDBr)
    (hsubDStep : CodeAt image (base + BitVec.ofNat 64 (4 * 21)) buBlkDStep)
    {off : BitVec 12}
    (load : ∀ s : MachineState, s.pc = base + BitVec.ofNat 64 (4 * 19) → fetch image s = some (.base (.LHU .x30 .x30 off)))
    (anchor : Word) (anchor_dp : anchor + signExtend12 off = ADDR_DP)
    (j rem : Nat) (hj : j < 6) (hrem : rem ≤ BGS_E) :
    ∀ (fuel d r : Nat) (s : MachineState),
      d + fuel = bgsCap j + 1 →
      r < (∑ k ∈ Finset.range fuel, if d + k ≤ rem then bgsDp (6 - j) (rem - (d + k)) else 0) →
      BgsDpTableAt s →
      s.pc = base + BitVec.ofNat 64 (4 * 12) →
      s.getReg .x5 = anchor →
      s.getReg .x7 = BitVec.ofNat 64 rem →
      s.getReg .x10 = BitVec.ofNat 64 r →
      s.getReg .x28 = BitVec.ofNat 64 j →
      s.getReg .x29 = BitVec.ofNat 64 d →
      let p := bgsUnrankStep (6 - j) rem r d fuel
      ∃ (k c : Nat) (t : MachineState),
        k ≤ 12 * fuel ∧ c ≤ 12 * fuel ∧
        Steps image s k c t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 24) ∧
        t.getReg .x10 = BitVec.ofNat 64 p.2 ∧
        t.getReg .x29 = BitVec.ofNat 64 p.1 ∧
        RegsPreserved [.x10, .x29, .x30, .x31] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro fuel
  induction fuel with
  | zero => intro d r s _ hr; simp at hr
  | succ fuel ih =>
    intro d r s hdf hr hdp hpc hx5 hx7 hx10 hx28 hx29
    have hd_le_rem : d ≤ rem := by
      by_contra hgt
      have hz : (∑ k ∈ Finset.range (fuel + 1),
          if d + k ≤ rem then bgsDp (6 - j) (rem - (d + k)) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro k _
        simp [show ¬ (d + k ≤ rem) by omega]
      omega
    have hcap5 : bgsCap j ≤ 9 := bgsCap_le_nine j
    have hd_le5 : d ≤ 9 := by omega
    have hrem_d : rem - d ≤ BGS_E := by omega
    -- 1. buBlkDAddr (7 steps): x30 = ADDR_DP + 32*(6-j) + 2*(rem-d)
    have hstAddr := symRun_reloc buSymDAddr buIndepDAddr hsubDAddr s hpc trivial
    set s1 := buSymDAddr.res.st.toState s
      (buSymDAddr.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 12) - 0x1000#64))
    have hregs1 : RegsPreserved [.x30, .x31] s s1 := SymState.regsPreserved buPresDAddr s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil buMemNilDAddr s _
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 19) := by
      simp only [s1, SymState.toState_pc, buSymDAddr.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 12)) 0x1c#64
    have h6j_sub : 6#64 - BitVec.ofNat 64 j = BitVec.ofNat 64 (6 - j) := by
      rw [show (6#64 : Word) = BitVec.ofNat 64 6 by rfl]
      exact bv_ofNat_sub (by omega) (by decide)
    have hrem_sub : BitVec.ofNat 64 rem - BitVec.ofNat 64 d = BitVec.ofNat 64 (rem - d) :=
      bv_ofNat_sub hd_le_rem (by unfold BGS_E at hrem; omega)
    have hs1_x30 : s1.getReg .x30 = anchor + BitVec.ofNat 64 (64 * (6 - j) + 2 * (rem - d)) := by
      simp only [s1, SymState.toState_getReg, buSymDAddr.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hx5, hx7, hx28, hx29,
        h6j_sub, hrem_sub]
      rw [bv_ofNat_shl6_eq (by omega), bv_ofNat_shl1_eq (by unfold BGS_E at hrem; omega), bv_ofNat_add]
    -- The immediate completes the address regardless of which anchor the caller loaded.
    have hs1_addr : s1.getReg .x30 + signExtend12 off =
        ADDR_DP + BitVec.ofNat 64 (64 * (6 - j) + 2 * (rem - d)) := by
      rw [hs1_x30, BitVec.add_assoc,
        BitVec.add_comm (BitVec.ofNat 64 (64 * (6 - j) + 2 * (rem - d))),
        ← BitVec.add_assoc, anchor_dp]
    have hvalid_lhu : accessValid (s1.getReg .x30 + signExtend12 off) 2 = true := by
      rw [hs1_addr]
      exact accessValid_dp_hw (by unfold BGS_E at hrem; omega) (by omega)
    have hstLhu := Steps.of_lhu (load s1 hs1_pc) hvalid_lhu
    set s2 := (s1.setReg .x30 ((s1.getHalfword (s1.getReg .x30 + signExtend12 off)).zeroExtend 64)).setPC
      (s1.pc + 4#64)
    have hregs2 : RegsPreserved [.x30, .x31] s s2 :=
      hregs1.trans ((setReg_regsPreserved (by decide : .x30 ∈ [.x30, .x31]) s1 _).trans
        (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)) (fun _ h => h) (fun _ h => h)
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => by
      simp only [s2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 20) := by
      simp only [s2, pc_setPC, hs1_pc]
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
    set cVal := bgsDp (6 - j) (rem - d)
    have hc_le : cVal ≤ BGS_N := bgsDp_le_N (6 - j) (by omega) (rem - d) hrem_d
    have hr_lt64 : r < 2 ^ 64 := by
      have hsum_le : (∑ k ∈ Finset.range (fuel + 1),
          if d + k ≤ rem then bgsDp (6 - j) (rem - (d + k)) else 0) ≤ (fuel + 1) * BGS_N := by
        calc (∑ k ∈ Finset.range (fuel + 1), if d + k ≤ rem then bgsDp (6 - j) (rem - (d + k)) else 0)
            ≤ ∑ _k ∈ Finset.range (fuel + 1), BGS_N := by
              apply Finset.sum_le_sum; intro k _
              split_ifs with hle
              · exact bgsDp_le_N (6 - j) (by omega) (rem - (d + k)) (by omega)
              · exact Nat.zero_le _
          _ = (fuel + 1) * BGS_N := by simp
      unfold BGS_N at hsum_le; omega
    have hs2_x30 : s2.getReg .x30 = BitVec.ofNat 64 cVal := by
      simp only [s2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x30) (by decide),
        hs1_addr]
      apply BitVec.eq_of_toNat_eq
      rw [bv_zeroExtend16_toNat, show s1.getHalfword _ = s.getHalfword _ by
        unfold MachineState.getHalfword; rw [hmem1]]
      rw [hdp (6 - j) (by omega) (rem - d) hrem_d, bv_ofNat_toNat_of_lt (by unfold BGS_N at hc_le; omega)]
    have hs2_x10 : s2.getReg .x10 = BitVec.ofNat 64 r := (hregs2 .x10 (by decide)).trans hx10
    -- 3. buBlkDBr (1 step): bltu x10, x30, bu_found
    have hstBr := symRun_reloc buSymDBr buIndepDBr hsubDBr s2 hs2_pc trivial
    set s3 := buSymDBr.res.st.toState s2
      (buSymDBr.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 20) - 0x1000#64))
    have hregs3 : RegsPreserved [.x30, .x31] s s3 :=
      hregs2.trans (SymState.regsPreserved buPresDBr s2 _) (fun _ h => h) (by simp)
    have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil buMemNilDBr s2 _ a).trans (hmem2 a)
    have hult : BitVec.ult (BitVec.ofNat 64 r) (BitVec.ofNat 64 cVal) = decide (r < cVal) := by
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt hr_lt64,
          bv_ofNat_toNat_of_lt (by unfold BGS_N at hc_le; omega)]
    by_cases hlt : r < cVal
    · have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 24) := by
        simp only [s3, SymState.toState_pc, buSymDBr.res, E.eval, BinOp.eval, CmpOp.eval, hs2_x10, hs2_x30,
          hult, hlt, decide_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 20)) 0x10#64
      have hstep_eq : bgsUnrankStep (6 - j) rem r d (fuel + 1) = (d, r) := by
        simp [bgsUnrankStep, hd_le_rem, cVal, hlt]
      refine ⟨9, 9, s3, by omega, by omega,
        Steps.of_eq ((hstAddr.trans hstLhu).trans hstBr) rfl rfl,
        hs3_pc,
        by rw [hstep_eq]; exact (hregs3 .x10 (by decide)).trans hx10,
        by rw [hstep_eq]; exact (hregs3 .x29 (by decide)).trans hx29,
        hregs3.mono (by decide), hmem3⟩
    · have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 21) := by
        simp only [s3, SymState.toState_pc, buSymDBr.res, E.eval, BinOp.eval, CmpOp.eval, hs2_x10, hs2_x30,
          hult, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 20)) 4#64
      -- 4. buBlkDStep (3 steps): x10 := r - cVal, x29 := d + 1, j bu_d
      have hstStep := symRun_reloc buSymDStep buIndepDStep hsubDStep s3 hs3_pc trivial
      set s4 := buSymDStep.res.st.toState s3
        (buSymDStep.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 21) - 0x1000#64))
      have hregs4 : RegsPreserved [.x10, .x29, .x30, .x31] s s4 :=
        hregs3.trans (SymState.regsPreserved buPresDStep s3 _) (by decide) (by decide)
      have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a =>
        (SymState.memEq_of_nil buMemNilDStep s3 _ a).trans (hmem3 a)
      have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 12) := by
        simp only [s4, SymState.toState_pc, buSymDStep.res, E.eval, BinOp.eval, CmpOp.eval]
        simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 21)) 0xffffffffffffffdc#64
      have hs3_x10 : s3.getReg .x10 = BitVec.ofNat 64 r := (hregs3 .x10 (by decide)).trans hx10
      have hs3_x30 : s3.getReg .x30 = BitVec.ofNat 64 cVal :=
        (SymState.regsPreserved buPresDBr s2 _ .x30 (by decide)).trans hs2_x30
      have hs3_x29 : s3.getReg .x29 = BitVec.ofNat 64 d := (hregs3 .x29 (by decide)).trans hx29
      have hs4_x10 : s4.getReg .x10 = BitVec.ofNat 64 (r - cVal) := by
        simp only [s4, SymState.toState_getReg, buSymDStep.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs3_x10, hs3_x30]
        exact bv_ofNat_sub (by omega) hr_lt64
      have hs4_x29 : s4.getReg .x29 = BitVec.ofNat 64 (d + 1) := by
        simp only [s4, SymState.toState_getReg, buSymDStep.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs3_x29,
          show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
      have hrc : r - cVal < ∑ k ∈ Finset.range fuel,
          if d + 1 + k ≤ rem then bgsDp (6 - j) (rem - (d + 1 + k)) else 0 := by
        rw [Finset.sum_range_succ'] at hr
        simp only [Nat.add_zero, hd_le_rem, ↓reduceIte] at hr
        have hsh : (∑ k ∈ Finset.range fuel, if d + (k + 1) ≤ rem then bgsDp (6 - j) (rem - (d + (k + 1))) else 0) =
            ∑ k ∈ Finset.range fuel, if d + 1 + k ≤ rem then bgsDp (6 - j) (rem - (d + 1 + k)) else 0 :=
          Finset.sum_congr rfl fun k _ => by rw [show d + (k + 1) = d + 1 + k by omega]
        rw [hsh] at hr; omega
      have hdp4 : BgsDpTableAt s4 := fun m' hm' rem' hrem' => by
        unfold MachineState.getHalfword; rw [hmem4]; exact hdp m' hm' rem' hrem'
      obtain ⟨kt, ct, t, hkt, hct, hstTail, htpc, htx10, htx29, hrtail, htmem⟩ :=
        ih (d + 1) (r - cVal) s4 (by omega) hrc hdp4 hs4_pc
          ((hregs4 .x5 (by decide)).trans hx5) ((hregs4 .x7 (by decide)).trans hx7)
          hs4_x10 ((hregs4 .x28 (by decide)).trans hx28) hs4_x29
      have hstep_eq : bgsUnrankStep (6 - j) rem r d (fuel + 1) =
          bgsUnrankStep (6 - j) rem (r - cVal) (d + 1) fuel := by
        simp [bgsUnrankStep, hd_le_rem, cVal, hlt]
      refine ⟨12 + kt, 12 + ct, t, by omega, by omega,
        Steps.of_eq (((hstAddr.trans hstLhu).trans hstBr).trans hstStep |>.trans hstTail)
          (by simp only [buSymDAddr.res, buSymDBr.res, buSymDStep.res]; try omega) (by simp only [buSymDAddr.res, buSymDBr.res, buSymDStep.res]; try omega),
        htpc, by rw [hstep_eq]; exact htx10, by rw [hstep_eq]; exact htx29,
        hregs4.trans hrtail (fun _ h => h) (fun _ h => h),
        fun a => (htmem a).trans (hmem4 a)⟩

private theorem bu_d_loop {image : Image} {base : Word}
    (hcode : CodeAt image base bgsUnrankCode)
    (hsubDAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 12)) buBlkDAddr)
    (hsubDBr : CodeAt image (base + BitVec.ofNat 64 (4 * 20)) buBlkDBr)
    (hsubDStep : CodeAt image (base + BitVec.ofNat 64 (4 * 21)) buBlkDStep)
    (hlhu_code : bgsUnrankCode[19]? = some 0x000f5f03#32)
    (j rem : Nat) (hj : j < 6) (hrem : rem ≤ BGS_E) :
    ∀ (fuel d r : Nat) (s : MachineState),
      d + fuel = bgsCap j + 1 →
      r < (∑ k ∈ Finset.range fuel, if d + k ≤ rem then bgsDp (6 - j) (rem - (d + k)) else 0) →
      BgsDpTableAt s →
      s.pc = base + BitVec.ofNat 64 (4 * 12) →
      s.getReg .x5 = ADDR_DP →
      s.getReg .x7 = BitVec.ofNat 64 rem →
      s.getReg .x10 = BitVec.ofNat 64 r →
      s.getReg .x28 = BitVec.ofNat 64 j →
      s.getReg .x29 = BitVec.ofNat 64 d →
      let p := bgsUnrankStep (6 - j) rem r d fuel
      ∃ (k c : Nat) (t : MachineState),
        k ≤ 12 * fuel ∧ c ≤ 12 * fuel ∧
        Steps image s k c t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 24) ∧
        t.getReg .x10 = BitVec.ofNat 64 p.2 ∧
        t.getReg .x29 = BitVec.ofNat 64 p.1 ∧
        RegsPreserved [.x10, .x29, .x30, .x31] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro fuel
  induction fuel with
  | zero => intro d r s _ hr; simp at hr
  | succ fuel ih =>
    intro d r s hdf hr hdp hpc hx5 hx7 hx10 hx28 hx29
    have hd_le_rem : d ≤ rem := by
      by_contra hgt
      have hz : (∑ k ∈ Finset.range (fuel + 1),
          if d + k ≤ rem then bgsDp (6 - j) (rem - (d + k)) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro k _
        simp [show ¬ (d + k ≤ rem) by omega]
      omega
    have hcap5 : bgsCap j ≤ 9 := bgsCap_le_nine j
    have hd_le5 : d ≤ 9 := by omega
    have hrem_d : rem - d ≤ BGS_E := by omega
    -- 1. buBlkDAddr (7 steps): x30 = ADDR_DP + 32*(6-j) + 2*(rem-d)
    have hstAddr := symRun_reloc buSymDAddr buIndepDAddr hsubDAddr s hpc trivial
    set s1 := buSymDAddr.res.st.toState s
      (buSymDAddr.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 12) - 0x1000#64))
    have hregs1 : RegsPreserved [.x30, .x31] s s1 := SymState.regsPreserved buPresDAddr s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil buMemNilDAddr s _
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 19) := by
      simp only [s1, SymState.toState_pc, buSymDAddr.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 12)) 0x1c#64
    have h6j_sub : 6#64 - BitVec.ofNat 64 j = BitVec.ofNat 64 (6 - j) := by
      rw [show (6#64 : Word) = BitVec.ofNat 64 6 by rfl]
      exact bv_ofNat_sub (by omega) (by decide)
    have hrem_sub : BitVec.ofNat 64 rem - BitVec.ofNat 64 d = BitVec.ofNat 64 (rem - d) :=
      bv_ofNat_sub hd_le_rem (by unfold BGS_E at hrem; omega)
    have hs1_x30 : s1.getReg .x30 = ADDR_DP + BitVec.ofNat 64 (64 * (6 - j) + 2 * (rem - d)) := by
      simp only [s1, SymState.toState_getReg, buSymDAddr.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hx5, hx7, hx28, hx29,
        h6j_sub, hrem_sub]
      rw [bv_ofNat_shl6_eq (by omega), bv_ofNat_shl1_eq (by unfold BGS_E at hrem; omega), bv_ofNat_add]
    -- 2. lhu x30, 0(x30) (1 step)
    have hfetch_lhu : fetch image s1 = some (.base (.LHU .x30 .x30 0#12)) := by
      rw [CodeAt.fetch_at hcode 19 0x000f5f03#32 hlhu_code s1 hs1_pc, decode_lhu_x30_x30_0]
    have hvalid_lhu : accessValid (s1.getReg .x30 + signExtend12 0#12) 2 = true := by
      rw [hs1_x30, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact accessValid_dp_hw (by unfold BGS_E at hrem; omega) (by omega)
    have hstLhu := Steps.of_lhu hfetch_lhu hvalid_lhu
    set s2 := (s1.setReg .x30 ((s1.getHalfword (s1.getReg .x30 + signExtend12 0#12)).zeroExtend 64)).setPC
      (s1.pc + 4#64)
    have hregs2 : RegsPreserved [.x30, .x31] s s2 :=
      hregs1.trans ((setReg_regsPreserved (by decide : .x30 ∈ [.x30, .x31]) s1 _).trans
        (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)) (fun _ h => h) (fun _ h => h)
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => by
      simp only [s2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 20) := by
      simp only [s2, pc_setPC, hs1_pc]
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
    set cVal := bgsDp (6 - j) (rem - d)
    have hc_le : cVal ≤ BGS_N := bgsDp_le_N (6 - j) (by omega) (rem - d) hrem_d
    have hr_lt64 : r < 2 ^ 64 := by
      have hsum_le : (∑ k ∈ Finset.range (fuel + 1),
          if d + k ≤ rem then bgsDp (6 - j) (rem - (d + k)) else 0) ≤ (fuel + 1) * BGS_N := by
        calc (∑ k ∈ Finset.range (fuel + 1), if d + k ≤ rem then bgsDp (6 - j) (rem - (d + k)) else 0)
            ≤ ∑ _k ∈ Finset.range (fuel + 1), BGS_N := by
              apply Finset.sum_le_sum; intro k _
              split_ifs with hle
              · exact bgsDp_le_N (6 - j) (by omega) (rem - (d + k)) (by omega)
              · exact Nat.zero_le _
          _ = (fuel + 1) * BGS_N := by simp
      unfold BGS_N at hsum_le; omega
    have hs2_x30 : s2.getReg .x30 = BitVec.ofNat 64 cVal := by
      simp only [s2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x30) (by decide),
        hs1_x30, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      apply BitVec.eq_of_toNat_eq
      rw [bv_zeroExtend16_toNat, show s1.getHalfword _ = s.getHalfword _ by
        unfold MachineState.getHalfword; rw [hmem1]]
      rw [hdp (6 - j) (by omega) (rem - d) hrem_d, bv_ofNat_toNat_of_lt (by unfold BGS_N at hc_le; omega)]
    have hs2_x10 : s2.getReg .x10 = BitVec.ofNat 64 r := (hregs2 .x10 (by decide)).trans hx10
    -- 3. buBlkDBr (1 step): bltu x10, x30, bu_found
    have hstBr := symRun_reloc buSymDBr buIndepDBr hsubDBr s2 hs2_pc trivial
    set s3 := buSymDBr.res.st.toState s2
      (buSymDBr.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 20) - 0x1000#64))
    have hregs3 : RegsPreserved [.x30, .x31] s s3 :=
      hregs2.trans (SymState.regsPreserved buPresDBr s2 _) (fun _ h => h) (by simp)
    have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil buMemNilDBr s2 _ a).trans (hmem2 a)
    have hult : BitVec.ult (BitVec.ofNat 64 r) (BitVec.ofNat 64 cVal) = decide (r < cVal) := by
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt hr_lt64,
          bv_ofNat_toNat_of_lt (by unfold BGS_N at hc_le; omega)]
    by_cases hlt : r < cVal
    · have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 24) := by
        simp only [s3, SymState.toState_pc, buSymDBr.res, E.eval, BinOp.eval, CmpOp.eval, hs2_x10, hs2_x30,
          hult, hlt, decide_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 20)) 0x10#64
      have hstep_eq : bgsUnrankStep (6 - j) rem r d (fuel + 1) = (d, r) := by
        simp [bgsUnrankStep, hd_le_rem, cVal, hlt]
      refine ⟨9, 9, s3, by omega, by omega,
        Steps.of_eq ((hstAddr.trans hstLhu).trans hstBr) rfl rfl,
        hs3_pc,
        by rw [hstep_eq]; exact (hregs3 .x10 (by decide)).trans hx10,
        by rw [hstep_eq]; exact (hregs3 .x29 (by decide)).trans hx29,
        hregs3.mono (by decide), hmem3⟩
    · have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 21) := by
        simp only [s3, SymState.toState_pc, buSymDBr.res, E.eval, BinOp.eval, CmpOp.eval, hs2_x10, hs2_x30,
          hult, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 20)) 4#64
      -- 4. buBlkDStep (3 steps): x10 := r - cVal, x29 := d + 1, j bu_d
      have hstStep := symRun_reloc buSymDStep buIndepDStep hsubDStep s3 hs3_pc trivial
      set s4 := buSymDStep.res.st.toState s3
        (buSymDStep.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 21) - 0x1000#64))
      have hregs4 : RegsPreserved [.x10, .x29, .x30, .x31] s s4 :=
        hregs3.trans (SymState.regsPreserved buPresDStep s3 _) (by decide) (by decide)
      have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a =>
        (SymState.memEq_of_nil buMemNilDStep s3 _ a).trans (hmem3 a)
      have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 12) := by
        simp only [s4, SymState.toState_pc, buSymDStep.res, E.eval, BinOp.eval, CmpOp.eval]
        simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 21)) 0xffffffffffffffdc#64
      have hs3_x10 : s3.getReg .x10 = BitVec.ofNat 64 r := (hregs3 .x10 (by decide)).trans hx10
      have hs3_x30 : s3.getReg .x30 = BitVec.ofNat 64 cVal :=
        (SymState.regsPreserved buPresDBr s2 _ .x30 (by decide)).trans hs2_x30
      have hs3_x29 : s3.getReg .x29 = BitVec.ofNat 64 d := (hregs3 .x29 (by decide)).trans hx29
      have hs4_x10 : s4.getReg .x10 = BitVec.ofNat 64 (r - cVal) := by
        simp only [s4, SymState.toState_getReg, buSymDStep.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs3_x10, hs3_x30]
        exact bv_ofNat_sub (by omega) hr_lt64
      have hs4_x29 : s4.getReg .x29 = BitVec.ofNat 64 (d + 1) := by
        simp only [s4, SymState.toState_getReg, buSymDStep.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs3_x29,
          show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
      have hrc : r - cVal < ∑ k ∈ Finset.range fuel,
          if d + 1 + k ≤ rem then bgsDp (6 - j) (rem - (d + 1 + k)) else 0 := by
        rw [Finset.sum_range_succ'] at hr
        simp only [Nat.add_zero, hd_le_rem, ↓reduceIte] at hr
        have hsh : (∑ k ∈ Finset.range fuel, if d + (k + 1) ≤ rem then bgsDp (6 - j) (rem - (d + (k + 1))) else 0) =
            ∑ k ∈ Finset.range fuel, if d + 1 + k ≤ rem then bgsDp (6 - j) (rem - (d + 1 + k)) else 0 :=
          Finset.sum_congr rfl fun k _ => by rw [show d + (k + 1) = d + 1 + k by omega]
        rw [hsh] at hr; omega
      have hdp4 : BgsDpTableAt s4 := fun m' hm' rem' hrem' => by
        unfold MachineState.getHalfword; rw [hmem4]; exact hdp m' hm' rem' hrem'
      obtain ⟨kt, ct, t, hkt, hct, hstTail, htpc, htx10, htx29, hrtail, htmem⟩ :=
        ih (d + 1) (r - cVal) s4 (by omega) hrc hdp4 hs4_pc
          ((hregs4 .x5 (by decide)).trans hx5) ((hregs4 .x7 (by decide)).trans hx7)
          hs4_x10 ((hregs4 .x28 (by decide)).trans hx28) hs4_x29
      have hstep_eq : bgsUnrankStep (6 - j) rem r d (fuel + 1) =
          bgsUnrankStep (6 - j) rem (r - cVal) (d + 1) fuel := by
        simp [bgsUnrankStep, hd_le_rem, cVal, hlt]
      refine ⟨12 + kt, 12 + ct, t, by omega, by omega,
        Steps.of_eq (((hstAddr.trans hstLhu).trans hstBr).trans hstStep |>.trans hstTail)
          (by simp only [buSymDAddr.res, buSymDBr.res, buSymDStep.res]; try omega) (by simp only [buSymDAddr.res, buSymDBr.res, buSymDStep.res]; try omega),
        htpc, by rw [hstep_eq]; exact htx10, by rw [hstep_eq]; exact htx29,
        hregs4.trans hrtail (fun _ h => h) (fun _ h => h),
        fun a => (htmem a).trans (hmem4 a)⟩

/-- Outer coordinate loop `bu_j` (`words 9..28`, exits at `word 29`) + exact match to `bgsUnrankRec`. -/
private theorem bu_j_loop {image : Image} {base : Word}
    (hcode : CodeAt image base bgsUnrankCode)
    (hsubJAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 9)) buBlkJAddr)
    (hsubDZero : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) buBlkDZero)
    (hsubDAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 12)) buBlkDAddr)
    (hsubDBr : CodeAt image (base + BitVec.ofNat 64 (4 * 20)) buBlkDBr)
    (hsubDStep : CodeAt image (base + BitVec.ofNat 64 (4 * 21)) buBlkDStep)
    (hsubFoundAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 24)) buBlkFoundAddr)
    (hsubJNext : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) buBlkJNext)
    (hlbu_code : bgsUnrankCode[10]? = some 0x000ec603#32)
    (hlhu_code : bgsUnrankCode[19]? = some 0x000f5f03#32)
    (hsb_code  : bgsUnrankCode[25]? = some 0x01df0023#32) :
    ∀ (remJ j rem r : Nat) (s : MachineState),
      j + remJ = 6 → 1 ≤ remJ → rem ≤ BGS_E → r < bgsDp (remJ + 1) rem →
      BgsDpTableAt s →
      s.pc = base + BitVec.ofNat 64 (4 * 9) →
      s.getReg .x5 = ADDR_DP →
      s.getReg .x6 = ADDR_DIGITS →
      s.getReg .x7 = BitVec.ofNat 64 rem →
      s.getReg .x10 = BitVec.ofNat 64 r →
      s.getReg .x11 = 6#64 →
      s.getReg .x13 = ADDR_CCAP →
      s.getReg .x28 = BitVec.ofNat 64 j →
      ∃ (k c : Nat) (t : MachineState),
        k ≤ 128 * remJ ∧ c ≤ 128 * remJ ∧
        Steps image s k c t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 29) ∧
        t.getReg .x6 = ADDR_DIGITS ∧
        t.getReg .x7 = BitVec.ofNat 64 (bgsUnrankRec (remJ + 1) rem r ⟨remJ, by omega⟩) ∧
        (∀ i : Fin (remJ + 1), i.val < remJ →
          (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 (j + i.val))).toNat =
            bgsUnrankRec (remJ + 1) rem r i) ∧
        (∀ idx < j, t.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) =
          s.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx)) ∧
        RegsPreserved [.x7, .x10, .x12, .x28, .x29, .x30, .x31] s t ∧
        MemEqOutside bgsUnrankMem s t := by
  intro remJ
  induction remJ with
  | zero => intro j rem r s _ hpos; omega
  | succ remJ ih =>
    intro j rem r s hjr _ hrem hr hdp hpc hx5 hx6 hx7 hx10 hx11 hx13 hx28
    have hj6 : j < 6 := by omega
    have h6j : 6 - j = remJ + 1 := by omega
    -- 1. buBlkJAddr (1 step): x29 = ADDR_CCAP + j
    have hstJAddr := symRun_reloc buSymJAddr buIndepJAddr hsubJAddr s hpc trivial
    set s1 := buSymJAddr.res.st.toState s
      (buSymJAddr.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 9) - 0x1000#64))
    have hregs1 : RegsPreserved [.x29] s s1 := SymState.regsPreserved buPresJAddr s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil buMemNilJAddr s _
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 10) := by
      simp only [s1, SymState.toState_pc, buSymJAddr.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 9)) 4#64
    have hs1_x29 : s1.getReg .x29 = ADDR_CCAP + BitVec.ofNat 64 j := by
      simp only [s1, SymState.toState_getReg, buSymJAddr.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hx13, hx28]
    -- 2. lbu x12, 0(x29) (1 step)
    have hfetch_lbu : fetch image s1 = some (.base (.LBU .x12 .x29 0#12)) := by
      rw [CodeAt.fetch_at hcode 10 0x000ec603#32 hlbu_code s1 hs1_pc, decode_lbu_x12_x29_0]
    have hvalid_lbu : accessValid (s1.getReg .x29 + signExtend12 0#12) 1 = true := by
      rw [hs1_x29, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact accessValid_ccap_byte (by omega)
    have hstLbu := Steps.of_lbu hfetch_lbu hvalid_lbu
    set s2 := (s1.setReg .x12 ((s1.getByte (s1.getReg .x29 + signExtend12 0#12)).zeroExtend 64)).setPC
      (s1.pc + 4#64)
    have hregs2 : RegsPreserved [.x12, .x29] s s2 :=
      hregs1.trans ((setReg_regsPreserved (by decide : .x12 ∈ [.x12, .x29]) s1 _).trans
        (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)) (by decide) (fun _ h => h)
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => by
      simp only [s2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 11) := by
      simp only [s2, pc_setPC, hs1_pc]
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
    -- 3. buBlkDZero (1 step): x29 = 0
    have hstDZ := symRun_reloc buSymDZero buIndepDZero hsubDZero s2 hs2_pc trivial
    set s3 := buSymDZero.res.st.toState s2
      (buSymDZero.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 11) - 0x1000#64))
    have hregs3 : RegsPreserved [.x12, .x29] s s3 :=
      hregs2.trans (SymState.regsPreserved buPresDZero s2 _) (fun _ h => h) (by decide)
    have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil buMemNilDZero s2 _ a).trans (hmem2 a)
    have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 12) := by
      simp only [s3, SymState.toState_pc, buSymDZero.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 11)) 4#64
    -- 4. bu_d_loop (≤ 12*(bgsCap j + 1) ≤ 120 steps)
    have hr_sum : r < ∑ k ∈ Finset.range (bgsCap j + 1),
        if 0 + k ≤ rem then bgsDp (6 - j) (rem - (0 + k)) else 0 := by
      simpa [bgsDp, convSpec, show 6 - (remJ + 1) = j by omega, h6j] using hr
    have hdp3 : BgsDpTableAt s3 := fun m' hm' rem' hrem' => by
      unfold MachineState.getHalfword; rw [hmem3]; exact hdp m' hm' rem' hrem'
    obtain ⟨kd, cd, s4, hkd, hcd, hstD, hs4_pc, hs4_x10, hs4_x29, hregsD, hmemD⟩ :=
      bu_d_loop hcode hsubDAddr hsubDBr hsubDStep hlhu_code j rem hj6 hrem
        (bgsCap j + 1) 0 r s3 (Nat.zero_add _) hr_sum hdp3 hs3_pc
        ((hregs3 .x5 (by decide)).trans hx5) ((hregs3 .x7 (by decide)).trans hx7)
        ((hregs3 .x10 (by decide)).trans hx10) ((hregs3 .x28 (by decide)).trans hx28)
        (by simp [s3, buSymDZero.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
    have hregs4 : RegsPreserved [.x10, .x12, .x29, .x30, .x31] s s4 :=
      hregs3.trans hregsD (by decide) (by decide)
    have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a => (hmemD a).trans (hmem3 a)
    set p := bgsUnrankStep (6 - j) rem r 0 (bgsCap j + 1)
    have hp_bnds := bgsUnrankStep_bounds (6 - j) rem (bgsCap j) (bgsCap j + 1) 0 r (Nat.zero_add _) hr_sum
    have hp1_le5 : p.1 ≤ 9 := le_trans hp_bnds.2.1 (bgsCap_le_nine j)
    have hp1_le_rem : p.1 ≤ rem := hp_bnds.2.2.1
    have hp2_lt : p.2 < bgsDp (remJ + 1) (rem - p.1) := by simpa [p, h6j] using hp_bnds.2.2.2
    have hcap_le5 : bgsCap j ≤ 9 := bgsCap_le_nine j
    -- 5. buBlkFoundAddr (1 step): x30 = ADDR_DIGITS + j
    have hstFA := symRun_reloc buSymFoundAddr buIndepFoundAddr hsubFoundAddr s4 hs4_pc trivial
    set s5 := buSymFoundAddr.res.st.toState s4
      (buSymFoundAddr.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 24) - 0x1000#64))
    have hregs5 : RegsPreserved [.x10, .x12, .x29, .x30, .x31] s s5 :=
      hregs4.trans (SymState.regsPreserved buPresFoundAddr s4 _) (fun _ h => h) (by decide)
    have hmem5 : ∀ a, s5.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil buMemNilFoundAddr s4 _ a).trans (hmem4 a)
    have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 25) := by
      simp only [s5, SymState.toState_pc, buSymFoundAddr.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 24)) 4#64
    have hs5_x30 : s5.getReg .x30 = ADDR_DIGITS + BitVec.ofNat 64 j := by
      have h4x6 : s4.getReg .x6 = ADDR_DIGITS := (hregs4 .x6 (by decide)).trans hx6
      have h4x28 : s4.getReg .x28 = BitVec.ofNat 64 j := (hregs4 .x28 (by decide)).trans hx28
      simp only [s5, SymState.toState_getReg, buSymFoundAddr.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, h4x6, h4x28]
    have hs5_x29 : s5.getReg .x29 = BitVec.ofNat 64 p.1 :=
      (SymState.regsPreserved buPresFoundAddr s4 _ .x29 (by decide)).trans hs4_x29
    -- 6. sb x29, 0(x30) (1 step)
    have hfetch_sb : fetch image s5 = some (.base (.SB .x30 .x29 0#12)) := by
      rw [CodeAt.fetch_at hcode 25 0x01df0023#32 hsb_code s5 hs5_pc, decode_sb_x30_x29_0]
    have hvalid_sb : accessValid (s5.getReg .x30 + signExtend12 0#12) 1 = true := by
      rw [hs5_x30, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact accessValid_digits_byte (by omega)
    have hstSb := Steps.of_sb hfetch_sb hvalid_sb
    set s6 := (s5.setByte (s5.getReg .x30 + signExtend12 0#12) ((s5.getReg .x29).truncate 8)).setPC
      (s5.pc + 4#64)
    have hregs6 : RegsPreserved [.x10, .x12, .x29, .x30, .x31] s s6 :=
      hregs5.trans ((setByte_regsPreserved [] s5 _ _).trans (setPC_regsPreserved [] _ _)
        (fun _ h => h) (by simp)) (fun _ h => h) (by simp)
    have hmem6_out : MemEqOutside bgsUnrankMem s s6 := fun a ha => by
      have h1 := setByte_digits_unrankMem s5 (n := j) (by omega) ((s5.getReg .x29).truncate 8) a ha
      simp only [s6, MachineState.getMem_setPC, hs5_x30, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact h1.trans (hmem5 a)
    have hs6_pc : s6.pc = base + BitVec.ofNat 64 (4 * 26) := by
      simp only [s6, pc_setPC, hs5_pc]
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
    have hs6_byte_eq : (s6.getByte (ADDR_DIGITS + BitVec.ofNat 64 j)).toNat = p.1 := by
      simp only [s6, getByte_setPC, hs5_x30, hs5_x29,
        show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [getByte_setByte_eq, bv_truncate8_ofNat_toNat (by omega)]
    have hs6_byte_ne : ∀ idx < 24, idx ≠ j →
        s6.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) := by
      intro idx hidx hne
      simp only [s6, getByte_setPC, hs5_x30, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [getByte_setByte_ne _ _ _ _ (digits_addr_ne hidx (by omega) hne)]
      unfold MachineState.getByte; rw [hmem5]
    -- 7. buBlkJNext (3 steps): x7 := rem - p.1, x28 := j + 1, blt x28, 6, bu_j
    have hstNext := symRun_reloc buSymJNext buIndepJNext hsubJNext s6 hs6_pc trivial
    set s7 := buSymJNext.res.st.toState s6
      (buSymJNext.res.pc.eval s6 + (base + BitVec.ofNat 64 (4 * 26) - 0x1000#64))
    have hregs7 : RegsPreserved [.x7, .x10, .x12, .x28, .x29, .x30, .x31] s s7 :=
      hregs6.trans (SymState.regsPreserved buPresJNext s6 _) (by decide) (by decide)
    have hmem7_eq : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil buMemNilJNext s6 _
    have hmem7_out : MemEqOutside bgsUnrankMem s s7 := fun a ha => (hmem7_eq a).trans (hmem6_out a ha)
    have hs6_x7 : s6.getReg .x7 = BitVec.ofNat 64 rem := (hregs6 .x7 (by decide)).trans hx7
    have hs6_x11 : s6.getReg .x11 = 6#64 := (hregs6 .x11 (by decide)).trans hx11
    have hs6_x28 : s6.getReg .x28 = BitVec.ofNat 64 j := (hregs6 .x28 (by decide)).trans hx28
    have hs6_x29 : s6.getReg .x29 = BitVec.ofNat 64 p.1 :=
      ((setByte_regsPreserved [] s5 _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
        .x29 (by decide)).trans hs5_x29
    have hs7_x7 : s7.getReg .x7 = BitVec.ofNat 64 (rem - p.1) := by
      simp only [s7, SymState.toState_getReg, buSymJNext.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs6_x7, hs6_x29]
      exact bv_ofNat_sub hp1_le_rem (by unfold BGS_E at hrem; omega)
    have hj_add : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
    have hs7_x28 : s7.getReg .x28 = BitVec.ofNat 64 (j + 1) := by
      simp only [s7, SymState.toState_getReg, buSymJNext.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs6_x28, hj_add]
    have hbrJ : BitVec.slt (BitVec.ofNat 64 (j + 1)) 6#64 = decide (j + 1 < 6) := by
      rw [show (6#64 : Word) = BitVec.ofNat 64 6 by rfl]
      exact bv_ofNat_slt (by omega) (by decide)
    -- Relate bgsUnrankRec (remJ + 2) rem r to p
    have hcap_match : bgsCap (6 - (remJ + 1)) = bgsCap j := by rw [show 6 - (remJ + 1) = j by omega]
    have hp_match : bgsUnrankStep (remJ + 1) rem r 0 (bgsCap (6 - (remJ + 1)) + 1) = p := by
      simp only [p, h6j, hcap_match]
    have hrec0 : bgsUnrankRec (remJ + 2) rem r ⟨0, by omega⟩ = p.1 := by
      simp only [bgsUnrankRec, hp_match]; cases p; rfl
    have hrecS : ∀ i : Fin (remJ + 2), 0 < i.val →
        bgsUnrankRec (remJ + 2) rem r i =
          bgsUnrankRec (remJ + 1) (rem - p.1) p.2 ⟨i.val - 1, by omega⟩ := by
      intro i hi
      simp only [bgsUnrankRec, hp_match, show ¬ (i.val = 0) by omega, ↓reduceDIte]
    cases remJ with
    | zero =>
      have hj5 : j = 5 := by omega
      have hs7_pc : s7.pc = base + BitVec.ofNat 64 (4 * 29) := by
        simp only [s7, SymState.toState_pc, buSymJNext.res, E.eval, BinOp.eval, CmpOp.eval, hs6_x28, hs6_x11, hj_add, hbrJ,
          show ¬ (j + 1 < 6) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 26)) 0xc#64
      have hrec1 : bgsUnrankRec 2 rem r ⟨1, by omega⟩ = rem - p.1 := by
        rw [hrecS ⟨1, by omega⟩ Nat.zero_lt_one]; rfl
      refine ⟨1 + 1 + 1 + kd + 1 + 1 + 3, 1 + 1 + 1 + cd + 1 + 1 + 3, s7, by omega, by omega,
        Steps.of_eq ((((((hstJAddr.trans hstLbu).trans hstDZ).trans hstD).trans hstFA).trans hstSb).trans hstNext)
          (by simp only [buSymJAddr.res, buSymDZero.res, buSymFoundAddr.res, buSymJNext.res]; try omega) (by simp only [buSymJAddr.res, buSymDZero.res, buSymFoundAddr.res, buSymJNext.res]; try omega),
        hs7_pc, (hregs7 .x6 (by decide)).trans hx6, by rw [hrec1]; exact hs7_x7, ?_, ?_, hregs7, hmem7_out⟩
      · intro i hi
        have hi0 : i = ⟨0, by decide⟩ := Fin.ext (show i.val = 0 by omega)
        rw [hi0]
        simp only [Fin.val_zero, Nat.add_zero, hrec0]
        unfold MachineState.getByte; rw [hmem7_eq]; exact hs6_byte_eq
      · intro idx hidx
        unfold MachineState.getByte; rw [hmem7_eq]
        exact hs6_byte_ne idx (by omega) (by omega)
    | succ remJ' =>
      have hs7_pc : s7.pc = base + BitVec.ofNat 64 (4 * 9) := by
        simp only [s7, SymState.toState_pc, buSymJNext.res, E.eval, BinOp.eval, CmpOp.eval, hs6_x28, hs6_x11, hj_add, hbrJ,
          show j + 1 < 6 by omega, decide_true, ↓reduceIte]
        simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 26)) 0xffffffffffffffbc#64
      have hdp7 : BgsDpTableAt s7 := fun m' hm' rem' hrem' => by
        rw [hmem7_out.getHalfword (by decide) (ADDR_DP + BitVec.ofNat 64 (64 * m' + 2 * rem')) (by
          intro rng hrng; simp only [bgsUnrankMem, List.mem_singleton] at hrng; subst hrng
          rw [show ADDR_DP = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add,
              bv_ofNat_toNat_of_lt (by unfold BGS_E at hrem'; omega)]
          right; omega)]
        exact hdp m' hm' rem' hrem'
      have hs7_x10 : s7.getReg .x10 = BitVec.ofNat 64 p.2 :=
        (SymState.regsPreserved buPresJNext s6 _ .x10 (by decide)).trans
          (((setByte_regsPreserved [] s5 _ _).trans (setPC_regsPreserved [] _ _)
              (fun _ h => h) (by simp) .x10 (by decide)).trans
            ((SymState.regsPreserved buPresFoundAddr s4 _ .x10 (by decide)).trans hs4_x10))
      obtain ⟨kt, ct, t, hkt, hct, hstTail, htpc, htx6, htx7, htbytes, htprev, hrtail, hmtail⟩ :=
        ih (j + 1) (rem - p.1) p.2 s7 (by omega) (by omega) (by omega) hp2_lt hdp7 hs7_pc
          ((hregs7 .x5 (by decide)).trans hx5) ((hregs7 .x6 (by decide)).trans hx6)
          hs7_x7 hs7_x10 ((hregs7 .x11 (by decide)).trans hx11) ((hregs7 .x13 (by decide)).trans hx13)
          hs7_x28
      refine ⟨1 + 1 + 1 + kd + 1 + 1 + 3 + kt, 1 + 1 + 1 + cd + 1 + 1 + 3 + ct, t,
        by omega, by omega,
        Steps.of_eq (((((((hstJAddr.trans hstLbu).trans hstDZ).trans hstD).trans hstFA).trans hstSb).trans hstNext).trans hstTail)
          (by simp only [buSymJAddr.res, buSymDZero.res, buSymFoundAddr.res, buSymJNext.res]; try omega) (by simp only [buSymJAddr.res, buSymDZero.res, buSymFoundAddr.res, buSymJNext.res]; try omega),
        htpc, htx6, ?_, ?_, ?_,
        hregs7.trans hrtail (fun _ h => h) (fun _ h => h),
        hmem7_out.trans hmtail⟩
      · rw [hrecS ⟨remJ' + 2, by omega⟩ (Nat.zero_lt_succ _)]; exact htx7
      · intro i hi
        by_cases hi0 : i.val = 0
        · have heq : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hi0
          rw [heq]
          simp only [Fin.val_zero, Nat.add_zero, hrec0]
          rw [htprev j (by omega)]
          unfold MachineState.getByte; rw [hmem7_eq]; exact hs6_byte_eq
        · rw [hrecS i (by omega)]
          have h1 := htbytes ⟨i.val - 1, by omega⟩ (by dsimp; omega)
          rwa [show j + 1 + (i.val - 1) = j + i.val by omega] at h1
      · intro idx hidx
        rw [htprev idx (by omega)]
        unfold MachineState.getByte; rw [hmem7_eq]
        exact hs6_byte_ne idx (by omega) (by omega)

/-- Verified relocatable RV64IM specification for `bgs_unrank` (`31` insns, `≤ 800` cycles). -/
theorem bgsUnrank_spec {image : Image} {base : Word}
    (hcode : CodeAt image base bgsUnrankCode)
    (rank : Fin BGS_N) (s : MachineState) (hpc : s.pc = base)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 rank.val)
    (hdp : BgsDpTableAt s) :
    ∃ (k c : Nat) (t : MachineState),
      k ≤ 800 ∧ c ≤ 800 ∧
      Steps image s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ j : Fin 7, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 j.val)).toNat = (bgsUnrank rank j).val) ∧
      RegsPreserved bgsUnrankClob s t ∧
      MemEqOutside bgsUnrankMem s t := by
  have hlbu_code : bgsUnrankCode[10]? = some 0x000ec603#32 := rfl
  have hlhu_code : bgsUnrankCode[19]? = some 0x000f5f03#32 := rfl
  have hsb_code  : bgsUnrankCode[25]? = some 0x01df0023#32 := rfl
  have hsb6_code : bgsUnrankCode[29]? = some 0x00730323#32 := rfl
  have hret_code : bgsUnrankCode[30]? = some 0x00008067#32 := rfl
  have hsubInit      : CodeAt image base buBlkInit := by simpa [buBlkInit] using CodeAt.sub hcode 0 9 (by decide)
  have hsubJAddr     : CodeAt image (base + BitVec.ofNat 64 (4 * 9)) buBlkJAddr := CodeAt.sub hcode 9 1 (by decide)
  have hsubDZero     : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) buBlkDZero := CodeAt.sub hcode 11 1 (by decide)
  have hsubDAddr     : CodeAt image (base + BitVec.ofNat 64 (4 * 12)) buBlkDAddr := CodeAt.sub hcode 12 7 (by decide)
  have hsubDBr       : CodeAt image (base + BitVec.ofNat 64 (4 * 20)) buBlkDBr := CodeAt.sub hcode 20 1 (by decide)
  have hsubDStep     : CodeAt image (base + BitVec.ofNat 64 (4 * 21)) buBlkDStep := CodeAt.sub hcode 21 3 (by decide)
  have hsubFoundAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 24)) buBlkFoundAddr := CodeAt.sub hcode 24 1 (by decide)
  have hsubJNext     : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) buBlkJNext := CodeAt.sub hcode 26 3 (by decide)
  -- 1. Init (9 steps)
  have hstInit := symRun_reloc buSymInit buIndepInit hsubInit s hpc trivial
  set s1 := buSymInit.res.st.toState s (buSymInit.res.pc.eval s + (base - 0x1000#64))
  have hregs1 : RegsPreserved [.x5, .x6, .x7, .x11, .x13, .x28] s s1 := SymState.regsPreserved buPresInit s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil buMemNilInit s _
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 9) := by
    simp only [s1, SymState.toState_pc, buSymInit.res, E.eval, BinOp.eval, CmpOp.eval]; exact bv_reloc_pc0 base 0x24#64
  have hdp1 : BgsDpTableAt s1 := fun m' hm' rem' hrem' => by
    unfold MachineState.getHalfword; rw [hmem1]; exact hdp m' hm' rem' hrem'
  -- 2. Outer loop bu_j (≤ 768 steps)
  have hr_lt : rank.val < bgsDp 7 BGS_E := by rw [bgsDp_7_E]; exact rank.isLt
  obtain ⟨kj, cj, s2, hkj, hcj, hstJ, hs2_pc, hs2_x6, hs2_x7, hbytes2, _, hregsJ, hmemJ⟩ :=
    bu_j_loop hcode hsubJAddr hsubDZero hsubDAddr hsubDBr hsubDStep hsubFoundAddr hsubJNext
      hlbu_code hlhu_code hsb_code 6 0 BGS_E rank.val s1 rfl (by decide) le_rfl hr_lt hdp1 hs1_pc
      (by simp [s1, buSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, ADDR_DP])
      (by simp [s1, buSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, ADDR_DIGITS])
      (by simp [s1, buSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, BGS_E])
      ((hregs1 .x10 (by decide)).trans hx10)
      (by simp [s1, buSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
      (by simp [s1, buSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, ADDR_CCAP])
      (by simp [s1, buSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
  have hregs2 : RegsPreserved bgsUnrankClob s s2 :=
    hregs1.trans hregsJ (by decide) (by decide)
  have hmem2 : MemEqOutside bgsUnrankMem s s2 := fun a ha => (hmemJ a ha).trans (hmem1 a)
  -- 3. sb x7, 6(x6) (1 step): DIGITS[6] = rem
  have hfetch_sb6 : fetch image s2 = some (.base (.SB .x6 .x7 6#12)) := by
    rw [CodeAt.fetch_at hcode 29 0x00730323#32 hsb6_code s2 hs2_pc, decode_sb_x6_x7_6]
  have hvalid_sb6 : accessValid (s2.getReg .x6 + signExtend12 6#12) 1 = true := by
    rw [hs2_x6, show signExtend12 6#12 = BitVec.ofNat 64 6 by rfl]
    exact accessValid_digits_byte (by decide)
  have hstSb6 := Steps.of_sb hfetch_sb6 hvalid_sb6
  set s3 := (s2.setByte (s2.getReg .x6 + signExtend12 6#12) ((s2.getReg .x7).truncate 8)).setPC
    (s2.pc + 4#64)
  have hregs3 : RegsPreserved bgsUnrankClob s s3 :=
    hregs2.trans ((setByte_regsPreserved [] s2 _ _).trans (setPC_regsPreserved [] _ _)
      (fun _ h => h) (by simp)) (fun _ h => h) (by simp)
  have hmem3 : MemEqOutside bgsUnrankMem s s3 := fun a ha => by
    have h1 := setByte_digits_unrankMem s2 (n := 6) (by decide) ((s2.getReg .x7).truncate 8) a ha
    simp only [s3, MachineState.getMem_setPC, hs2_x6, show signExtend12 6#12 = BitVec.ofNat 64 6 by rfl]
    exact h1.trans (hmem2 a ha)
  have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 30) := by
    simp only [s3, pc_setPC, hs2_pc]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
  -- 4. ret (1 step)
  have hstRet := Steps.of_ret hcode 30 hret_code s3 hs3_pc
  set t := s3.setPC (s3.getReg .x1 &&& ~~~1#64)
  refine ⟨9 + kj + 1 + 1, 9 + cj + 1 + 1, t, by omega, by omega,
    Steps.of_eq (((hstInit.trans hstJ).trans hstSb6).trans hstRet) (by simp only [buSymInit.res]; try omega) (by simp only [buSymInit.res]; try omega),
    by change s3.getReg .x1 &&& ~~~1#64 = _; rw [hregs3 .x1 (by decide)],
    ?_,
    hregs3.trans (setPC_regsPreserved [] s3 _) (fun _ h => h) (by simp),
    hmem3.trans (setPC_memEqOutside bgsUnrankMem s3 _)⟩
  intro j
  have hval_lt : (bgsUnrank rank j).val < 256 := lt_trans (bgsUnrank rank j).isLt (by decide)
  simp only [t, getByte_setPC]
  by_cases hj6 : j.val < 6
  · simp only [s3, getByte_setPC, hs2_x6, show signExtend12 6#12 = BitVec.ofNat 64 6 by rfl]
    rw [getByte_setByte_ne _ _ _ _ (digits_addr_ne (by omega) (by decide) (by omega))]
    simpa [bgsUnrank] using hbytes2 j hj6
  · have hj_lt : j.val < 7 := j.isLt
    have hj_eq : j = ⟨6, by decide⟩ := Fin.ext (show j.val = 6 by omega)
    subst hj_eq
    simp only [s3, getByte_setPC, hs2_x6, hs2_x7,
      show signExtend12 6#12 = BitVec.ofNat 64 6 by rfl]
    rw [getByte_setByte_eq, bv_truncate8_ofNat_toNat (by simpa [bgsUnrank] using hval_lt)]
    rfl

/-! The sign-specific unrank loop uses one address base and skips the unused capacity load. -/

private abbrev signUnrankCode := AutoLayout.SG_CODE_bgs_unrank_compact

private def buSignBlkInit      : List (BitVec 32) := (signUnrankCode.drop 0).take 4
private def buSignBlkDZero     : List (BitVec 32) := (signUnrankCode.drop 4).take 1
private def buSignBlkDAddr     : List (BitVec 32) := (signUnrankCode.drop 5).take 7
private def buSignBlkDBr       : List (BitVec 32) := (signUnrankCode.drop 13).take 1
private def buSignBlkDStep     : List (BitVec 32) := (signUnrankCode.drop 14).take 3
private def buSignBlkFoundAddr : List (BitVec 32) := (signUnrankCode.drop 17).take 1
private def buSignBlkJNext     : List (BitVec 32) := (signUnrankCode.drop 19).take 3

shrincs_block buSignSymInit      := symRun {} buSignBlkInit 0x1000#64 12
shrincs_block buSignSymDZero     := symRun {} buSignBlkDZero 0x1000#64 4
shrincs_block buSignSymDAddr     := symRun {} buSignBlkDAddr 0x1000#64 10
shrincs_block buSignSymDBr       := symRun {} buSignBlkDBr 0x1000#64 4
shrincs_block buSignSymDStep     := symRun {} buSignBlkDStep 0x1000#64 6
shrincs_block buSignSymFoundAddr := symRun {} buSignBlkFoundAddr 0x1000#64 4
shrincs_block buSignSymJNext     := symRun {} buSignBlkJNext 0x1000#64 6

private theorem buSignIndepInit      : allPcIndep buSignBlkInit = true := rfl
private theorem buSignIndepDZero     : allPcIndep buSignBlkDZero = true := rfl
private theorem buSignIndepDAddr     : allPcIndep buSignBlkDAddr = true := rfl
private theorem buSignIndepDBr       : allPcIndep buSignBlkDBr = true := rfl
private theorem buSignIndepDStep     : allPcIndep buSignBlkDStep = true := rfl
private theorem buSignIndepFoundAddr : allPcIndep buSignBlkFoundAddr = true := rfl
private theorem buSignIndepJNext     : allPcIndep buSignBlkJNext = true := rfl

private theorem buSignPresInit      : regFilePreserved [.x5, .x6, .x7, .x11, .x13, .x28] buSignSymInit.res.st.regs = true := rfl
private theorem buSignPresDZero     : regFilePreserved [.x29] buSignSymDZero.res.st.regs = true := rfl
private theorem buSignPresDAddr     : regFilePreserved [.x30, .x31] buSignSymDAddr.res.st.regs = true := rfl
private theorem buSignPresDBr       : regFilePreserved [] buSignSymDBr.res.st.regs = true := rfl
private theorem buSignPresDStep     : regFilePreserved [.x10, .x29] buSignSymDStep.res.st.regs = true := rfl
private theorem buSignPresFoundAddr : regFilePreserved [.x30] buSignSymFoundAddr.res.st.regs = true := rfl
private theorem buSignPresJNext     : regFilePreserved [.x7, .x28] buSignSymJNext.res.st.regs = true := rfl

private theorem buSignMemNilInit      : buSignSymInit.res.st.mem = [] := rfl
private theorem buSignMemNilDZero     : buSignSymDZero.res.st.mem = [] := rfl
private theorem buSignMemNilDAddr     : buSignSymDAddr.res.st.mem = [] := rfl
private theorem buSignMemNilDBr       : buSignSymDBr.res.st.mem = [] := rfl
private theorem buSignMemNilDStep     : buSignSymDStep.res.st.mem = [] := rfl
private theorem buSignMemNilFoundAddr : buSignSymFoundAddr.res.st.mem = [] := rfl
private theorem buSignMemNilJNext     : buSignSymJNext.res.st.mem = [] := rfl


/-! The digit search performs the same DP lookup through `lhu` with a fixed displacement. -/
private theorem buSign_d_loop {image : Image} {base : Word}
    (hcode : CodeAt image base signUnrankCode)
    (hsubDAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 5)) buSignBlkDAddr)
    (hsubDBr : CodeAt image (base + BitVec.ofNat 64 (4 * 13)) buSignBlkDBr)
    (hsubDStep : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) buSignBlkDStep)
    (hlhu_code : signUnrankCode[12]? = some 0x400f5f03#32)
    (j rem : Nat) (hj : j < 6) (hrem : rem ≤ BGS_E) :
    ∀ (fuel d r : Nat) (s : MachineState),
      d + fuel = bgsCap j + 1 →
      r < (∑ k ∈ Finset.range fuel, if d + k ≤ rem then bgsDp (6 - j) (rem - (d + k)) else 0) →
      BgsDpTableAt s →
      s.pc = base + BitVec.ofNat 64 (4 * 5) →
      s.getReg .x5 = ADDR_HBUF →
      s.getReg .x7 = BitVec.ofNat 64 rem →
      s.getReg .x10 = BitVec.ofNat 64 r →
      s.getReg .x28 = BitVec.ofNat 64 j →
      s.getReg .x29 = BitVec.ofNat 64 d →
      let p := bgsUnrankStep (6 - j) rem r d fuel
      ∃ (k c : Nat) (t : MachineState),
        k ≤ 12 * fuel ∧ c ≤ 12 * fuel ∧
        Steps image s k c t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 17) ∧
        t.getReg .x10 = BitVec.ofNat 64 p.2 ∧
        t.getReg .x29 = BitVec.ofNat 64 p.1 ∧
        RegsPreserved [.x10, .x29, .x30, .x31] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro fuel
  induction fuel with
  | zero => intro d r s _ hr; simp at hr
  | succ fuel ih =>
    intro d r s hdf hr hdp hpc hx5 hx7 hx10 hx28 hx29
    have hd_le_rem : d ≤ rem := by
      by_contra hgt
      have hz : (∑ k ∈ Finset.range (fuel + 1),
          if d + k ≤ rem then bgsDp (6 - j) (rem - (d + k)) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro k _
        simp [show ¬ (d + k ≤ rem) by omega]
      omega
    have hcap5 : bgsCap j ≤ 9 := bgsCap_le_nine j
    have hd_le5 : d ≤ 9 := by omega
    have hrem_d : rem - d ≤ BGS_E := by omega
    -- 1. buSignBlkDAddr (7 steps): x30 = ADDR_DP + 32*(6-j) + 2*(rem-d)
    have hstAddr := symRun_reloc buSignSymDAddr buSignIndepDAddr hsubDAddr s hpc trivial
    set s1 := buSignSymDAddr.res.st.toState s
      (buSignSymDAddr.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 5) - 0x1000#64))
    have hregs1 : RegsPreserved [.x30, .x31] s s1 := SymState.regsPreserved buSignPresDAddr s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil buSignMemNilDAddr s _
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 12) := by
      simp only [s1, SymState.toState_pc, buSignSymDAddr.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 5)) 0x1c#64
    have h6j_sub : 6#64 - BitVec.ofNat 64 j = BitVec.ofNat 64 (6 - j) := by
      rw [show (6#64 : Word) = BitVec.ofNat 64 6 by rfl]
      exact bv_ofNat_sub (by omega) (by decide)
    have hrem_sub : BitVec.ofNat 64 rem - BitVec.ofNat 64 d = BitVec.ofNat 64 (rem - d) :=
      bv_ofNat_sub hd_le_rem (by unfold BGS_E at hrem; omega)
    have hs1_x30 : s1.getReg .x30 + signExtend12 1024#12 = ADDR_DP + BitVec.ofNat 64 (64 * (6 - j) + 2 * (rem - d)) := by
      simp only [s1, SymState.toState_getReg, buSignSymDAddr.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hx5, hx7, hx28, hx29,
        h6j_sub, hrem_sub]
      rw [bv_ofNat_shl6_eq (by omega), bv_ofNat_shl1_eq (by unfold BGS_E at hrem; omega), bv_ofNat_add]
      rw [BitVec.add_comm ADDR_HBUF, BitVec.add_assoc,
        show ADDR_HBUF + signExtend12 1024#12 = ADDR_DP from rfl, BitVec.add_comm]
    -- 2. lhu x30, 0(x30) (1 step)
    have hfetch_lhu : fetch image s1 = some (.base (.LHU .x30 .x30 1024#12)) := by
      rw [CodeAt.fetch_at hcode 12 0x400f5f03#32 hlhu_code s1 hs1_pc ] <;> rfl
    have hvalid_lhu : accessValid (s1.getReg .x30 + signExtend12 1024#12) 2 = true := by
      rw [hs1_x30]
      exact accessValid_dp_hw (by unfold BGS_E at hrem; omega) (by omega)
    have hstLhu := Steps.of_lhu hfetch_lhu hvalid_lhu
    set s2 := (s1.setReg .x30 ((s1.getHalfword (s1.getReg .x30 + signExtend12 1024#12)).zeroExtend 64)).setPC
      (s1.pc + 4#64)
    have hregs2 : RegsPreserved [.x30, .x31] s s2 :=
      hregs1.trans ((setReg_regsPreserved (by decide : .x30 ∈ [.x30, .x31]) s1 _).trans
        (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)) (fun _ h => h) (fun _ h => h)
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => by
      simp only [s2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 13) := by
      simp only [s2, pc_setPC, hs1_pc]
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
    set cVal := bgsDp (6 - j) (rem - d)
    have hc_le : cVal ≤ BGS_N := bgsDp_le_N (6 - j) (by omega) (rem - d) hrem_d
    have hr_lt64 : r < 2 ^ 64 := by
      have hsum_le : (∑ k ∈ Finset.range (fuel + 1),
          if d + k ≤ rem then bgsDp (6 - j) (rem - (d + k)) else 0) ≤ (fuel + 1) * BGS_N := by
        calc (∑ k ∈ Finset.range (fuel + 1), if d + k ≤ rem then bgsDp (6 - j) (rem - (d + k)) else 0)
            ≤ ∑ _k ∈ Finset.range (fuel + 1), BGS_N := by
              apply Finset.sum_le_sum; intro k _
              split_ifs with hle
              · exact bgsDp_le_N (6 - j) (by omega) (rem - (d + k)) (by omega)
              · exact Nat.zero_le _
          _ = (fuel + 1) * BGS_N := by simp
      unfold BGS_N at hsum_le; omega
    have hs2_x30 : s2.getReg .x30 = BitVec.ofNat 64 cVal := by
      simp only [s2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x30) (by decide),
        hs1_x30]
      apply BitVec.eq_of_toNat_eq
      rw [bv_zeroExtend16_toNat, show s1.getHalfword _ = s.getHalfword _ by
        unfold MachineState.getHalfword; rw [hmem1]]
      rw [hdp (6 - j) (by omega) (rem - d) hrem_d, bv_ofNat_toNat_of_lt (by unfold BGS_N at hc_le; omega)]
    have hs2_x10 : s2.getReg .x10 = BitVec.ofNat 64 r := (hregs2 .x10 (by decide)).trans hx10
    -- 3. buSignBlkDBr (1 step): bltu x10, x30, bu_found
    have hstBr := symRun_reloc buSignSymDBr buSignIndepDBr hsubDBr s2 hs2_pc trivial
    set s3 := buSignSymDBr.res.st.toState s2
      (buSignSymDBr.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 13) - 0x1000#64))
    have hregs3 : RegsPreserved [.x30, .x31] s s3 :=
      hregs2.trans (SymState.regsPreserved buSignPresDBr s2 _) (fun _ h => h) (by simp)
    have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil buSignMemNilDBr s2 _ a).trans (hmem2 a)
    have hult : BitVec.ult (BitVec.ofNat 64 r) (BitVec.ofNat 64 cVal) = decide (r < cVal) := by
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt hr_lt64,
          bv_ofNat_toNat_of_lt (by unfold BGS_N at hc_le; omega)]
    by_cases hlt : r < cVal
    · have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 17) := by
        simp only [s3, SymState.toState_pc, buSignSymDBr.res, E.eval, BinOp.eval, CmpOp.eval, hs2_x10, hs2_x30,
          hult, hlt, decide_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 13)) 0x10#64
      have hstep_eq : bgsUnrankStep (6 - j) rem r d (fuel + 1) = (d, r) := by
        simp [bgsUnrankStep, hd_le_rem, cVal, hlt]
      refine ⟨9, 9, s3, by omega, by omega,
        Steps.of_eq ((hstAddr.trans hstLhu).trans hstBr) rfl rfl,
        hs3_pc,
        by rw [hstep_eq]; exact (hregs3 .x10 (by decide)).trans hx10,
        by rw [hstep_eq]; exact (hregs3 .x29 (by decide)).trans hx29,
        hregs3.mono (by decide), hmem3⟩
    · have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 14) := by
        simp only [s3, SymState.toState_pc, buSignSymDBr.res, E.eval, BinOp.eval, CmpOp.eval, hs2_x10, hs2_x30,
          hult, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 13)) 4#64
      -- 4. buSignBlkDStep (3 steps): x10 := r - cVal, x29 := d + 1, j bu_d
      have hstStep := symRun_reloc buSignSymDStep buSignIndepDStep hsubDStep s3 hs3_pc trivial
      set s4 := buSignSymDStep.res.st.toState s3
        (buSignSymDStep.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 14) - 0x1000#64))
      have hregs4 : RegsPreserved [.x10, .x29, .x30, .x31] s s4 :=
        hregs3.trans (SymState.regsPreserved buSignPresDStep s3 _) (by decide) (by decide)
      have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a =>
        (SymState.memEq_of_nil buSignMemNilDStep s3 _ a).trans (hmem3 a)
      have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 5) := by
        simp only [s4, SymState.toState_pc, buSignSymDStep.res, E.eval, BinOp.eval, CmpOp.eval]
        simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 14)) 0xffffffffffffffdc#64
      have hs3_x10 : s3.getReg .x10 = BitVec.ofNat 64 r := (hregs3 .x10 (by decide)).trans hx10
      have hs3_x30 : s3.getReg .x30 = BitVec.ofNat 64 cVal :=
        (SymState.regsPreserved buSignPresDBr s2 _ .x30 (by decide)).trans hs2_x30
      have hs3_x29 : s3.getReg .x29 = BitVec.ofNat 64 d := (hregs3 .x29 (by decide)).trans hx29
      have hs4_x10 : s4.getReg .x10 = BitVec.ofNat 64 (r - cVal) := by
        simp only [s4, SymState.toState_getReg, buSignSymDStep.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs3_x10, hs3_x30]
        exact bv_ofNat_sub (by omega) hr_lt64
      have hs4_x29 : s4.getReg .x29 = BitVec.ofNat 64 (d + 1) := by
        simp only [s4, SymState.toState_getReg, buSignSymDStep.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs3_x29,
          show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
      have hrc : r - cVal < ∑ k ∈ Finset.range fuel,
          if d + 1 + k ≤ rem then bgsDp (6 - j) (rem - (d + 1 + k)) else 0 := by
        rw [Finset.sum_range_succ'] at hr
        simp only [Nat.add_zero, hd_le_rem, ↓reduceIte] at hr
        have hsh : (∑ k ∈ Finset.range fuel, if d + (k + 1) ≤ rem then bgsDp (6 - j) (rem - (d + (k + 1))) else 0) =
            ∑ k ∈ Finset.range fuel, if d + 1 + k ≤ rem then bgsDp (6 - j) (rem - (d + 1 + k)) else 0 :=
          Finset.sum_congr rfl fun k _ => by rw [show d + (k + 1) = d + 1 + k by omega]
        rw [hsh] at hr; omega
      have hdp4 : BgsDpTableAt s4 := fun m' hm' rem' hrem' => by
        unfold MachineState.getHalfword; rw [hmem4]; exact hdp m' hm' rem' hrem'
      obtain ⟨kt, ct, t, hkt, hct, hstTail, htpc, htx10, htx29, hrtail, htmem⟩ :=
        ih (d + 1) (r - cVal) s4 (by omega) hrc hdp4 hs4_pc
          ((hregs4 .x5 (by decide)).trans hx5) ((hregs4 .x7 (by decide)).trans hx7)
          hs4_x10 ((hregs4 .x28 (by decide)).trans hx28) hs4_x29
      have hstep_eq : bgsUnrankStep (6 - j) rem r d (fuel + 1) =
          bgsUnrankStep (6 - j) rem (r - cVal) (d + 1) fuel := by
        simp [bgsUnrankStep, hd_le_rem, cVal, hlt]
      refine ⟨12 + kt, 12 + ct, t, by omega, by omega,
        Steps.of_eq (((hstAddr.trans hstLhu).trans hstBr).trans hstStep |>.trans hstTail)
          (by simp only [buSignSymDAddr.res, buSignSymDBr.res, buSignSymDStep.res]; try omega) (by simp only [buSignSymDAddr.res, buSignSymDBr.res, buSignSymDStep.res]; try omega),
        htpc, by rw [hstep_eq]; exact htx10, by rw [hstep_eq]; exact htx29,
        hregs4.trans hrtail (fun _ h => h) (fun _ h => h),
        fun a => (htmem a).trans (hmem4 a)⟩

/-! The outer loop stores each selected digit directly at its slot. -/
private theorem buSign_j_loop {image : Image} {base : Word}
    (hcode : CodeAt image base signUnrankCode)
    (hsubDZero : CodeAt image (base + BitVec.ofNat 64 (4 * 4)) buSignBlkDZero)
    (hsubDAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 5)) buSignBlkDAddr)
    (hsubDBr : CodeAt image (base + BitVec.ofNat 64 (4 * 13)) buSignBlkDBr)
    (hsubDStep : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) buSignBlkDStep)
    (hsubFoundAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 17)) buSignBlkFoundAddr)
    (hsubJNext : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) buSignBlkJNext)
    (hlhu_code : signUnrankCode[12]? = some 0x400f5f03#32)
    (hsb_code  : signUnrankCode[18]? = some 0x31df0023#32) :
    ∀ (remJ j rem r : Nat) (s : MachineState),
      j + remJ = 6 → 1 ≤ remJ → rem ≤ BGS_E → r < bgsDp (remJ + 1) rem →
      BgsDpTableAt s →
      s.pc = base + BitVec.ofNat 64 (4 * 4) →
      s.getReg .x5 = ADDR_HBUF →
      s.getReg .x7 = BitVec.ofNat 64 rem →
      s.getReg .x10 = BitVec.ofNat 64 r →
      s.getReg .x11 = 6#64 →
      s.getReg .x28 = BitVec.ofNat 64 j →
      ∃ (k c : Nat) (t : MachineState),
        k ≤ 128 * remJ ∧ c ≤ 128 * remJ ∧
        Steps image s k c t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 22) ∧
        t.getReg .x7 = BitVec.ofNat 64 (bgsUnrankRec (remJ + 1) rem r ⟨remJ, by omega⟩) ∧
        (∀ i : Fin (remJ + 1), i.val < remJ →
          (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 (j + i.val))).toNat =
            bgsUnrankRec (remJ + 1) rem r i) ∧
        (∀ idx < j, t.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) =
          s.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx)) ∧
        RegsPreserved [.x7, .x10, .x12, .x28, .x29, .x30, .x31] s t ∧
        MemEqOutside bgsUnrankMem s t := by
  intro remJ
  induction remJ with
  | zero => intro j rem r s _ hpos; omega
  | succ remJ ih =>
    intro j rem r s hjr _ hrem hr hdp hpc hx5 hx7 hx10 hx11 hx28
    have hj6 : j < 6 := by omega
    have h6j : 6 - j = remJ + 1 := by omega
    have hstDZ := symRun_reloc buSignSymDZero buSignIndepDZero hsubDZero s hpc trivial
    set s3 := buSignSymDZero.res.st.toState s
      (buSignSymDZero.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 4) - 0x1000#64))
    have hregs3 : RegsPreserved [.x12, .x29] s s3 :=
      (SymState.regsPreserved buSignPresDZero s _).mono (by decide)
    have hmem3 : ∀ a, s3.getMem a = s.getMem a := SymState.memEq_of_nil buSignMemNilDZero s _
    have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 5) := by
      simp only [s3, SymState.toState_pc, buSignSymDZero.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 4)) 4#64
    -- 4. buSign_d_loop (≤ 12*(bgsCap j + 1) ≤ 120 steps)
    have hr_sum : r < ∑ k ∈ Finset.range (bgsCap j + 1),
        if 0 + k ≤ rem then bgsDp (6 - j) (rem - (0 + k)) else 0 := by
      simpa [bgsDp, convSpec, show 6 - (remJ + 1) = j by omega, h6j] using hr
    have hdp3 : BgsDpTableAt s3 := fun m' hm' rem' hrem' => by
      unfold MachineState.getHalfword; rw [hmem3]; exact hdp m' hm' rem' hrem'
    obtain ⟨kd, cd, s4, hkd, hcd, hstD, hs4_pc, hs4_x10, hs4_x29, hregsD, hmemD⟩ :=
      buSign_d_loop hcode hsubDAddr hsubDBr hsubDStep hlhu_code j rem hj6 hrem
        (bgsCap j + 1) 0 r s3 (Nat.zero_add _) hr_sum hdp3 hs3_pc
        ((hregs3 .x5 (by decide)).trans hx5) ((hregs3 .x7 (by decide)).trans hx7)
        ((hregs3 .x10 (by decide)).trans hx10) ((hregs3 .x28 (by decide)).trans hx28)
        (by simp [s3, buSignSymDZero.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
    have hregs4 : RegsPreserved [.x10, .x12, .x29, .x30, .x31] s s4 :=
      hregs3.trans hregsD (by decide) (by decide)
    have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a => (hmemD a).trans (hmem3 a)
    set p := bgsUnrankStep (6 - j) rem r 0 (bgsCap j + 1)
    have hp_bnds := bgsUnrankStep_bounds (6 - j) rem (bgsCap j) (bgsCap j + 1) 0 r (Nat.zero_add _) hr_sum
    have hp1_le5 : p.1 ≤ 9 := le_trans hp_bnds.2.1 (bgsCap_le_nine j)
    have hp1_le_rem : p.1 ≤ rem := hp_bnds.2.2.1
    have hp2_lt : p.2 < bgsDp (remJ + 1) (rem - p.1) := by simpa [p, h6j] using hp_bnds.2.2.2
    have hcap_le5 : bgsCap j ≤ 9 := bgsCap_le_nine j
    -- 5. buSignBlkFoundAddr (1 step): x30 = ADDR_DIGITS + j
    have hstFA := symRun_reloc buSignSymFoundAddr buSignIndepFoundAddr hsubFoundAddr s4 hs4_pc trivial
    set s5 := buSignSymFoundAddr.res.st.toState s4
      (buSignSymFoundAddr.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 17) - 0x1000#64))
    have hregs5 : RegsPreserved [.x10, .x12, .x29, .x30, .x31] s s5 :=
      hregs4.trans (SymState.regsPreserved buSignPresFoundAddr s4 _) (fun _ h => h) (by decide)
    have hmem5 : ∀ a, s5.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil buSignMemNilFoundAddr s4 _ a).trans (hmem4 a)
    have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 18) := by
      simp only [s5, SymState.toState_pc, buSignSymFoundAddr.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 17)) 4#64
    have hs5_x30 : s5.getReg .x30 + signExtend12 768#12 = ADDR_DIGITS + BitVec.ofNat 64 j := by
      have h4x5 : s4.getReg .x5 = ADDR_HBUF := (hregs4 .x5 (by decide)).trans hx5
      have h4x28 : s4.getReg .x28 = BitVec.ofNat 64 j := (hregs4 .x28 (by decide)).trans hx28
      simp only [s5, SymState.toState_getReg, buSignSymFoundAddr.res, RegFile.get, E.eval, BinOp.eval, h4x5, h4x28]
      rw [BitVec.add_comm ADDR_HBUF, BitVec.add_assoc,
        show ADDR_HBUF + signExtend12 768#12 = ADDR_DIGITS from rfl, BitVec.add_comm]
    have hs5_x29 : s5.getReg .x29 = BitVec.ofNat 64 p.1 :=
      (SymState.regsPreserved buSignPresFoundAddr s4 _ .x29 (by decide)).trans hs4_x29
    -- 6. sb x29, 0(x30) (1 step)
    have hfetch_sb : fetch image s5 = some (.base (.SB .x30 .x29 768#12)) := by
      rw [CodeAt.fetch_at hcode 18 0x31df0023#32 hsb_code s5 hs5_pc] <;> rfl
    have hvalid_sb : accessValid (s5.getReg .x30 + signExtend12 768#12) 1 = true := by
      rw [hs5_x30]
      exact accessValid_digits_byte (by omega)
    have hstSb := Steps.of_sb hfetch_sb hvalid_sb
    set s6 := (s5.setByte (s5.getReg .x30 + signExtend12 768#12) ((s5.getReg .x29).truncate 8)).setPC
      (s5.pc + 4#64)
    have hregs6 : RegsPreserved [.x10, .x12, .x29, .x30, .x31] s s6 :=
      hregs5.trans ((setByte_regsPreserved [] s5 _ _).trans (setPC_regsPreserved [] _ _)
        (fun _ h => h) (by simp)) (fun _ h => h) (by simp)
    have hmem6_out : MemEqOutside bgsUnrankMem s s6 := fun a ha => by
      have h1 := setByte_digits_unrankMem s5 (n := j) (by omega) ((s5.getReg .x29).truncate 8) a ha
      simp only [s6, MachineState.getMem_setPC, hs5_x30]
      exact h1.trans (hmem5 a)
    have hs6_pc : s6.pc = base + BitVec.ofNat 64 (4 * 19) := by
      simp only [s6, pc_setPC, hs5_pc]
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
    have hs6_byte_eq : (s6.getByte (ADDR_DIGITS + BitVec.ofNat 64 j)).toNat = p.1 := by
      simp only [s6, getByte_setPC, hs5_x30, hs5_x29]
      rw [getByte_setByte_eq, bv_truncate8_ofNat_toNat (by omega)]
    have hs6_byte_ne : ∀ idx < 24, idx ≠ j →
        s6.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) := by
      intro idx hidx hne
      simp only [s6, getByte_setPC, hs5_x30]
      rw [getByte_setByte_ne _ _ _ _ (digits_addr_ne hidx (by omega) hne)]
      unfold MachineState.getByte; rw [hmem5]
    -- 7. buSignBlkJNext (3 steps): x7 := rem - p.1, x28 := j + 1, blt x28, 6, bu_j
    have hstNext := symRun_reloc buSignSymJNext buSignIndepJNext hsubJNext s6 hs6_pc trivial
    set s7 := buSignSymJNext.res.st.toState s6
      (buSignSymJNext.res.pc.eval s6 + (base + BitVec.ofNat 64 (4 * 19) - 0x1000#64))
    have hregs7 : RegsPreserved [.x7, .x10, .x12, .x28, .x29, .x30, .x31] s s7 :=
      hregs6.trans (SymState.regsPreserved buSignPresJNext s6 _) (by decide) (by decide)
    have hmem7_eq : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil buSignMemNilJNext s6 _
    have hmem7_out : MemEqOutside bgsUnrankMem s s7 := fun a ha => (hmem7_eq a).trans (hmem6_out a ha)
    have hs6_x7 : s6.getReg .x7 = BitVec.ofNat 64 rem := (hregs6 .x7 (by decide)).trans hx7
    have hs6_x11 : s6.getReg .x11 = 6#64 := (hregs6 .x11 (by decide)).trans hx11
    have hs6_x28 : s6.getReg .x28 = BitVec.ofNat 64 j := (hregs6 .x28 (by decide)).trans hx28
    have hs6_x29 : s6.getReg .x29 = BitVec.ofNat 64 p.1 :=
      ((setByte_regsPreserved [] s5 _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
        .x29 (by decide)).trans hs5_x29
    have hs7_x7 : s7.getReg .x7 = BitVec.ofNat 64 (rem - p.1) := by
      simp only [s7, SymState.toState_getReg, buSignSymJNext.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs6_x7, hs6_x29]
      exact bv_ofNat_sub hp1_le_rem (by unfold BGS_E at hrem; omega)
    have hj_add : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
    have hs7_x28 : s7.getReg .x28 = BitVec.ofNat 64 (j + 1) := by
      simp only [s7, SymState.toState_getReg, buSignSymJNext.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs6_x28, hj_add]
    have hbrJ : BitVec.slt (BitVec.ofNat 64 (j + 1)) 6#64 = decide (j + 1 < 6) := by
      rw [show (6#64 : Word) = BitVec.ofNat 64 6 by rfl]
      exact bv_ofNat_slt (by omega) (by decide)
    -- Relate bgsUnrankRec (remJ + 2) rem r to p
    have hcap_match : bgsCap (6 - (remJ + 1)) = bgsCap j := by rw [show 6 - (remJ + 1) = j by omega]
    have hp_match : bgsUnrankStep (remJ + 1) rem r 0 (bgsCap (6 - (remJ + 1)) + 1) = p := by
      simp only [p, h6j, hcap_match]
    have hrec0 : bgsUnrankRec (remJ + 2) rem r ⟨0, by omega⟩ = p.1 := by
      simp only [bgsUnrankRec, hp_match]; cases p; rfl
    have hrecS : ∀ i : Fin (remJ + 2), 0 < i.val →
        bgsUnrankRec (remJ + 2) rem r i =
          bgsUnrankRec (remJ + 1) (rem - p.1) p.2 ⟨i.val - 1, by omega⟩ := by
      intro i hi
      simp only [bgsUnrankRec, hp_match, show ¬ (i.val = 0) by omega, ↓reduceDIte]
    cases remJ with
    | zero =>
      have hj5 : j = 5 := by omega
      have hs7_pc : s7.pc = base + BitVec.ofNat 64 (4 * 22) := by
        simp only [s7, SymState.toState_pc, buSignSymJNext.res, E.eval, BinOp.eval, CmpOp.eval, hs6_x28, hs6_x11, hj_add, hbrJ,
          show ¬ (j + 1 < 6) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 19)) 0xc#64
      have hrec1 : bgsUnrankRec 2 rem r ⟨1, by omega⟩ = rem - p.1 := by
        rw [hrecS ⟨1, by omega⟩ Nat.zero_lt_one]; rfl
      refine ⟨1 + kd + 1 + 1 + 3, 1 + cd + 1 + 1 + 3, s7, by omega, by omega,
        Steps.of_eq ((((hstDZ.trans hstD).trans hstFA).trans hstSb).trans hstNext)
          (by simp only [buSignSymDZero.res, buSignSymFoundAddr.res, buSignSymJNext.res]; try omega) (by simp only [buSignSymDZero.res, buSignSymFoundAddr.res, buSignSymJNext.res]; try omega),
        hs7_pc, by rw [hrec1]; exact hs7_x7, ?_, ?_, hregs7, hmem7_out⟩
      · intro i hi
        have hi0 : i = ⟨0, by decide⟩ := Fin.ext (show i.val = 0 by omega)
        rw [hi0]
        simp only [Fin.val_zero, Nat.add_zero, hrec0]
        unfold MachineState.getByte; rw [hmem7_eq]; exact hs6_byte_eq
      · intro idx hidx
        unfold MachineState.getByte; rw [hmem7_eq]
        exact hs6_byte_ne idx (by omega) (by omega)
    | succ remJ' =>
      have hs7_pc : s7.pc = base + BitVec.ofNat 64 (4 * 4) := by
        simp only [s7, SymState.toState_pc, buSignSymJNext.res, E.eval, BinOp.eval, CmpOp.eval, hs6_x28, hs6_x11, hj_add, hbrJ,
          show j + 1 < 6 by omega, decide_true, ↓reduceIte]
        simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 19)) 0xffffffffffffffc4#64
      have hdp7 : BgsDpTableAt s7 := fun m' hm' rem' hrem' => by
        rw [hmem7_out.getHalfword (by decide) (ADDR_DP + BitVec.ofNat 64 (64 * m' + 2 * rem')) (by
          intro rng hrng; simp only [bgsUnrankMem, List.mem_singleton] at hrng; subst hrng
          rw [show ADDR_DP = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add,
              bv_ofNat_toNat_of_lt (by unfold BGS_E at hrem'; omega)]
          right; omega)]
        exact hdp m' hm' rem' hrem'
      have hs7_x10 : s7.getReg .x10 = BitVec.ofNat 64 p.2 :=
        (SymState.regsPreserved buSignPresJNext s6 _ .x10 (by decide)).trans
          (((setByte_regsPreserved [] s5 _ _).trans (setPC_regsPreserved [] _ _)
              (fun _ h => h) (by simp) .x10 (by decide)).trans
            ((SymState.regsPreserved buSignPresFoundAddr s4 _ .x10 (by decide)).trans hs4_x10))
      obtain ⟨kt, ct, t, hkt, hct, hstTail, htpc, htx7, htbytes, htprev, hrtail, hmtail⟩ :=
        ih (j + 1) (rem - p.1) p.2 s7 (by omega) (by omega) (by omega) hp2_lt hdp7 hs7_pc
          ((hregs7 .x5 (by decide)).trans hx5)
          hs7_x7 hs7_x10 ((hregs7 .x11 (by decide)).trans hx11)
          hs7_x28
      refine ⟨1 + kd + 1 + 1 + 3 + kt, 1 + cd + 1 + 1 + 3 + ct, t,
        by omega, by omega,
        Steps.of_eq (((((hstDZ.trans hstD).trans hstFA).trans hstSb).trans hstNext).trans hstTail)
          (by simp only [buSignSymDZero.res, buSignSymFoundAddr.res, buSignSymJNext.res]; try omega) (by simp only [buSignSymDZero.res, buSignSymFoundAddr.res, buSignSymJNext.res]; try omega),
        htpc, ?_, ?_, ?_,
        hregs7.trans hrtail (fun _ h => h) (fun _ h => h),
        hmem7_out.trans hmtail⟩
      · rw [hrecS ⟨remJ' + 2, by omega⟩ (Nat.zero_lt_succ _)]; exact htx7
      · intro i hi
        by_cases hi0 : i.val = 0
        · have heq : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hi0
          rw [heq]
          simp only [Fin.val_zero, Nat.add_zero, hrec0]
          rw [htprev j (by omega)]
          unfold MachineState.getByte; rw [hmem7_eq]; exact hs6_byte_eq
        · rw [hrecS i (by omega)]
          have h1 := htbytes ⟨i.val - 1, by omega⟩ (by dsimp; omega)
          rwa [show j + 1 + (i.val - 1) = j + i.val by omega] at h1
      · intro idx hidx
        rw [htprev idx (by omega)]
        unfold MachineState.getByte; rw [hmem7_eq]
        exact hs6_byte_ne idx (by omega) (by omega)


/-- The signer un-ranks into the same seven digit slots using only the HBUF base register. -/
theorem bgsUnrankSign_spec {image : Image} {base : Word}
    (hcode : CodeAt image base signUnrankCode)
    (rank : Fin BGS_N) (s : MachineState) (hpc : s.pc = base)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 rank.val)
    (hdp : BgsDpTableAt s) :
    ∃ (k c : Nat) (t : MachineState),
      k ≤ 800 ∧ c ≤ 800 ∧
      Steps image s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ j : Fin 7, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 j.val)).toNat = (bgsUnrank rank j).val) ∧
      RegsPreserved bgsUnrankClob s t ∧
      MemEqOutside bgsUnrankMem s t := by
  have hlhu_code : signUnrankCode[12]? = some 0x400f5f03#32 := rfl
  have hsb_code  : signUnrankCode[18]? = some 0x31df0023#32 := rfl
  have hsb6_code : signUnrankCode[22]? = some 0x30728323#32 := rfl
  have hret_code : signUnrankCode[23]? = some 0x00008067#32 := rfl
  have hsubInit      : CodeAt image base buSignBlkInit := by simpa [buSignBlkInit] using CodeAt.sub hcode 0 4 (by decide)
  have hsubDZero     : CodeAt image (base + BitVec.ofNat 64 (4 * 4)) buSignBlkDZero := CodeAt.sub hcode 4 1 (by decide)
  have hsubDAddr     : CodeAt image (base + BitVec.ofNat 64 (4 * 5)) buSignBlkDAddr := CodeAt.sub hcode 5 7 (by decide)
  have hsubDBr       : CodeAt image (base + BitVec.ofNat 64 (4 * 13)) buSignBlkDBr := CodeAt.sub hcode 13 1 (by decide)
  have hsubDStep     : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) buSignBlkDStep := CodeAt.sub hcode 14 3 (by decide)
  have hsubFoundAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 17)) buSignBlkFoundAddr := CodeAt.sub hcode 17 1 (by decide)
  have hsubJNext     : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) buSignBlkJNext := CodeAt.sub hcode 19 3 (by decide)
  -- 1. Init (9 steps)
  have hstInit := symRun_reloc buSignSymInit buSignIndepInit hsubInit s hpc trivial
  set s1 := buSignSymInit.res.st.toState s (buSignSymInit.res.pc.eval s + (base - 0x1000#64))
  have hregs1 : RegsPreserved [.x5, .x6, .x7, .x11, .x13, .x28] s s1 := SymState.regsPreserved buSignPresInit s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil buSignMemNilInit s _
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 4) := by
    simp only [s1, SymState.toState_pc, buSignSymInit.res, E.eval, BinOp.eval, CmpOp.eval]; exact bv_reloc_pc0 base 0x10#64
  have hdp1 : BgsDpTableAt s1 := fun m' hm' rem' hrem' => by
    unfold MachineState.getHalfword; rw [hmem1]; exact hdp m' hm' rem' hrem'
  -- 2. Outer loop bu_j (≤ 768 steps)
  have hr_lt : rank.val < bgsDp 7 BGS_E := by rw [bgsDp_7_E]; exact rank.isLt
  obtain ⟨kj, cj, s2, hkj, hcj, hstJ, hs2_pc, hs2_x7, hbytes2, _, hregsJ, hmemJ⟩ :=
    buSign_j_loop hcode hsubDZero hsubDAddr hsubDBr hsubDStep hsubFoundAddr hsubJNext
      hlhu_code hsb_code 6 0 BGS_E rank.val s1 rfl (by decide) le_rfl hr_lt hdp1 hs1_pc
      (by simp [s1, buSignSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, ADDR_HBUF])
      (by simp [s1, buSignSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, BGS_E])
      ((hregs1 .x10 (by decide)).trans hx10)
      (by simp [s1, buSignSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
      (by simp [s1, buSignSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
  have hregs2 : RegsPreserved bgsUnrankClob s s2 :=
    hregs1.trans hregsJ (by decide) (by decide)
  have hmem2 : MemEqOutside bgsUnrankMem s s2 := fun a ha => (hmemJ a ha).trans (hmem1 a)
  have hs2_x5 : s2.getReg .x5 = ADDR_HBUF :=
    (hregsJ .x5 (by decide)).trans (by rfl)
  have hslot6 : s2.getReg .x5 + signExtend12 774#12 = ADDR_DIGITS + BitVec.ofNat 64 6 := by
    rw [hs2_x5] <;> rfl
  -- 3. sb x7, 6(x6) (1 step): DIGITS[6] = rem
  have hfetch_sb6 : fetch image s2 = some (.base (.SB .x5 .x7 774#12)) := by
    rw [CodeAt.fetch_at hcode 22 0x30728323#32 hsb6_code s2 hs2_pc] <;> rfl
  have hvalid_sb6 : accessValid (s2.getReg .x5 + signExtend12 774#12) 1 = true := by
    rw [hslot6]
    exact accessValid_digits_byte (by decide)
  have hstSb6 := Steps.of_sb hfetch_sb6 hvalid_sb6
  set s3 := (s2.setByte (s2.getReg .x5 + signExtend12 774#12) ((s2.getReg .x7).truncate 8)).setPC
    (s2.pc + 4#64)
  have hregs3 : RegsPreserved bgsUnrankClob s s3 :=
    hregs2.trans ((setByte_regsPreserved [] s2 _ _).trans (setPC_regsPreserved [] _ _)
      (fun _ h => h) (by simp)) (fun _ h => h) (by simp)
  have hmem3 : MemEqOutside bgsUnrankMem s s3 := fun a ha => by
    have h1 := setByte_digits_unrankMem s2 (n := 6) (by decide) ((s2.getReg .x7).truncate 8) a ha
    simp only [s3, MachineState.getMem_setPC, hslot6]
    exact h1.trans (hmem2 a ha)
  have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 23) := by
    simp only [s3, pc_setPC, hs2_pc]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
  -- 4. ret (1 step)
  have hstRet := Steps.of_ret hcode 23 hret_code s3 hs3_pc
  set t := s3.setPC (s3.getReg .x1 &&& ~~~1#64)
  refine ⟨4 + kj + 1 + 1, 4 + cj + 1 + 1, t, by omega, by omega,
    Steps.of_eq (((hstInit.trans hstJ).trans hstSb6).trans hstRet) (by simp only [buSignSymInit.res]; try omega) (by simp only [buSignSymInit.res]; try omega),
    by change s3.getReg .x1 &&& ~~~1#64 = _; rw [hregs3 .x1 (by decide)],
    ?_,
    hregs3.trans (setPC_regsPreserved [] s3 _) (fun _ h => h) (by simp),
    hmem3.trans (setPC_memEqOutside bgsUnrankMem s3 _)⟩
  intro j
  have hval_lt : (bgsUnrank rank j).val < 256 := lt_trans (bgsUnrank rank j).isLt (by decide)
  simp only [t, getByte_setPC]
  by_cases hj6 : j.val < 6
  · simp only [s3, getByte_setPC, hslot6]
    rw [getByte_setByte_ne _ _ _ _ (digits_addr_ne (by omega) (by decide) (by omega))]
    simpa [bgsUnrank] using hbytes2 j hj6
  · have hj_lt : j.val < 7 := j.isLt
    have hj_eq : j = ⟨6, by decide⟩ := Fin.ext (show j.val = 6 by omega)
    subst hj_eq
    simp only [s3, getByte_setPC, hslot6, hs2_x7]
    rw [getByte_setByte_eq, bv_truncate8_ofNat_toNat (by simpa [bgsUnrank] using hval_lt)]
    rfl


def compactUnrankCode : List (BitVec 32) := AutoLayout.VR_CODE_bgs_unrank

private def compactBuBlkInit : List (BitVec 32) := (compactUnrankCode.drop 0).take 4
shrincs_block compactBuSymInit := symRun {} compactBuBlkInit 0x1000#64 8
private theorem compactBuIndepInit : allPcIndep compactBuBlkInit = true := rfl
private theorem compactBuPresInit : regFilePreserved [.x5, .x6, .x7, .x11, .x13, .x28] compactBuSymInit.res.st.regs = true := rfl
private theorem compactBuMemNilInit : compactBuSymInit.res.st.mem = [] := rfl

private def compactBuBlkFoundAddr : List (BitVec 32) := (compactUnrankCode.drop 17).take 1
shrincs_block compactBuSymFoundAddr := symRun {} compactBuBlkFoundAddr 0x1000#64 4
private theorem compactBuIndepFoundAddr : allPcIndep compactBuBlkFoundAddr = true := rfl
private theorem compactBuPresFoundAddr : regFilePreserved [.x30] compactBuSymFoundAddr.res.st.regs = true := rfl
private theorem compactBuMemNilFoundAddr : compactBuSymFoundAddr.res.st.mem = [] := rfl

private def compactBuBlkJNext : List (BitVec 32) := (compactUnrankCode.drop 19).take 3
shrincs_block compactBuSymJNext := symRun {} compactBuBlkJNext 0x1000#64 6
private theorem compactBuIndepJNext : allPcIndep compactBuBlkJNext = true := rfl
private theorem compactBuPresJNext : regFilePreserved [.x7, .x28] compactBuSymJNext.res.st.regs = true := rfl
private theorem compactBuMemNilJNext : compactBuSymJNext.res.st.mem = [] := rfl

private theorem compactBu_j_loop {image : Image} {base : Word}
    (hcode : CodeAt image base compactUnrankCode)
    (hsubDZero : CodeAt image (base + BitVec.ofNat 64 (4 * 4)) buBlkDZero)
    (hsubDAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 5)) buBlkDAddr)
    (hsubDBr : CodeAt image (base + BitVec.ofNat 64 (4 * 13)) buBlkDBr)
    (hsubDStep : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) buBlkDStep)
    (hsubFoundAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 17)) compactBuBlkFoundAddr)
    (hsubJNext : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) compactBuBlkJNext)
    (hsb_code  : compactUnrankCode[18]? = some 0x31df0023#32) :
    ∀ (remJ j rem r : Nat) (s : MachineState),
      j + remJ = 6 → 1 ≤ remJ → rem ≤ BGS_E → r < bgsDp (remJ + 1) rem →
      BgsDpTableAt s →
      s.pc = base + BitVec.ofNat 64 (4 * 4) →
      s.getReg .x5 = 0x1000#64 →
      s.getReg .x7 = BitVec.ofNat 64 rem →
      s.getReg .x10 = BitVec.ofNat 64 r →
      s.getReg .x11 = 6#64 →
      s.getReg .x28 = BitVec.ofNat 64 j →
      ∃ (k c : Nat) (t : MachineState),
        k ≤ 126 * remJ ∧ c ≤ 126 * remJ ∧
        Steps image s k c t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 22) ∧
        t.getReg .x5 = 0x1000#64 ∧
        t.getReg .x7 = BitVec.ofNat 64 (bgsUnrankRec (remJ + 1) rem r ⟨remJ, by omega⟩) ∧
        (∀ i : Fin (remJ + 1), i.val < remJ →
          (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 (j + i.val))).toNat =
            bgsUnrankRec (remJ + 1) rem r i) ∧
        (∀ idx < j, t.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) =
          s.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx)) ∧
        RegsPreserved [.x7, .x10, .x12, .x28, .x29, .x30, .x31] s t ∧
        MemEqOutside bgsUnrankMem s t := by
  intro remJ
  induction remJ with
  | zero => intro j rem r s _ hpos; omega
  | succ remJ ih =>
    intro j rem r s hjr _ hrem hr hdp hpc hx5 hx7 hx10 hx11 hx28
    have hj6 : j < 6 := by omega
    have h6j : 6 - j = remJ + 1 := by omega
    have hstDZ := symRun_reloc buSymDZero buIndepDZero hsubDZero s hpc trivial
    set s3 := buSymDZero.res.st.toState s
      (buSymDZero.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 4) - 0x1000#64))
    have hregs3 : RegsPreserved [.x12, .x29] s s3 :=
      (SymState.regsPreserved buPresDZero s _).mono (by decide)
    have hmem3 : ∀ a, s3.getMem a = s.getMem a := SymState.memEq_of_nil buMemNilDZero s _
    have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 5) := by
      simp only [s3, SymState.toState_pc, buSymDZero.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 4)) 4#64
    -- 4. bu_d_loop (≤ 12*(bgsCap j + 1) ≤ 120 steps)
    have hr_sum : r < ∑ k ∈ Finset.range (bgsCap j + 1),
        if 0 + k ≤ rem then bgsDp (6 - j) (rem - (0 + k)) else 0 := by
      simpa [bgsDp, convSpec, show 6 - (remJ + 1) = j by omega, h6j] using hr
    have hdp3 : BgsDpTableAt s3 := fun m' hm' rem' hrem' => by
      unfold MachineState.getHalfword; rw [hmem3]; exact hdp m' hm' rem' hrem'
    have relocate (old new : Nat) (he : (-28#64 : Word) + BitVec.ofNat 64 (4 * old) =
        BitVec.ofNat 64 (4 * new)) : base - 28#64 + BitVec.ofNat 64 (4 * old) =
        base + BitVec.ofNat 64 (4 * new) := by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, he]
    have hload : ∀ u : MachineState, u.pc = base - 28#64 + BitVec.ofNat 64 (4 * 19) →
        fetch image u = some (.base (.LHU .x30 .x30 1024#12)) := by
      intro u hu
      rw [relocate 19 12 rfl] at hu
      rw [CodeAt.fetch_at hcode 12 _ (by rfl) u hu]
      rfl
    obtain ⟨kd, cd, s4, hkd, hcd, hstD, hs4_pc, hs4_x10, hs4_x29, hregsD, hmemD⟩ :=
      compactBu_d_loop (base := base - 28#64)
        (by rwa [relocate 12 5 rfl]) (by rwa [relocate 20 13 rfl]) (by rwa [relocate 21 14 rfl])
        hload 0x1000#64 (by decide) j rem hj6 hrem
        (bgsCap j + 1) 0 r s3 (Nat.zero_add _) hr_sum hdp3 (by rwa [relocate 12 5 rfl])
        ((hregs3 .x5 (by decide)).trans hx5) ((hregs3 .x7 (by decide)).trans hx7)
        ((hregs3 .x10 (by decide)).trans hx10) ((hregs3 .x28 (by decide)).trans hx28)
        (by simp [s3, buSymDZero.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
    rw [relocate 24 17 rfl] at hs4_pc
    have hregs4 : RegsPreserved [.x10, .x12, .x29, .x30, .x31] s s4 :=
      hregs3.trans hregsD (by decide) (by decide)
    have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a => (hmemD a).trans (hmem3 a)
    set p := bgsUnrankStep (6 - j) rem r 0 (bgsCap j + 1)
    have hp_bnds := bgsUnrankStep_bounds (6 - j) rem (bgsCap j) (bgsCap j + 1) 0 r (Nat.zero_add _) hr_sum
    have hp1_le5 : p.1 ≤ 9 := le_trans hp_bnds.2.1 (bgsCap_le_nine j)
    have hp1_le_rem : p.1 ≤ rem := hp_bnds.2.2.1
    have hp2_lt : p.2 < bgsDp (remJ + 1) (rem - p.1) := by simpa [p, h6j] using hp_bnds.2.2.2
    have hcap_le5 : bgsCap j ≤ 9 := bgsCap_le_nine j
    -- 5. compactBuBlkFoundAddr (1 step): x30 = ADDR_DIGITS + j
    have hstFA := symRun_reloc compactBuSymFoundAddr compactBuIndepFoundAddr hsubFoundAddr s4 hs4_pc trivial
    set s5 := compactBuSymFoundAddr.res.st.toState s4
      (compactBuSymFoundAddr.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 17) - 0x1000#64))
    have hregs5 : RegsPreserved [.x10, .x12, .x29, .x30, .x31] s s5 :=
      hregs4.trans (SymState.regsPreserved compactBuPresFoundAddr s4 _) (fun _ h => h) (by decide)
    have hmem5 : ∀ a, s5.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil compactBuMemNilFoundAddr s4 _ a).trans (hmem4 a)
    have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 18) := by
      simp only [s5, SymState.toState_pc, compactBuSymFoundAddr.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 17)) 4#64
    have hs5_addr : s5.getReg .x30 + signExtend12 768#12 = ADDR_DIGITS + BitVec.ofNat 64 j := by
      have h4x5 : s4.getReg .x5 = 0x1000#64 := (hregs4 .x5 (by decide)).trans hx5
      have h4x28 : s4.getReg .x28 = BitVec.ofNat 64 j := (hregs4 .x28 (by decide)).trans hx28
      simp only [s5, SymState.toState_getReg, compactBuSymFoundAddr.res, RegFile.get, E.eval, BinOp.eval, h4x5, h4x28]
      rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 j), ← BitVec.add_assoc]
      rfl
    have hs5_x29 : s5.getReg .x29 = BitVec.ofNat 64 p.1 :=
      (SymState.regsPreserved compactBuPresFoundAddr s4 _ .x29 (by decide)).trans hs4_x29
    -- 6. sb x29, 0(x30) (1 step)
    have hfetch_sb : fetch image s5 = some (.base (.SB .x30 .x29 768#12)) := by
      rw [CodeAt.fetch_at hcode 18 0x31df0023#32 hsb_code s5 hs5_pc]; rfl
    have hvalid_sb : accessValid (s5.getReg .x30 + signExtend12 768#12) 1 = true := by
      rw [hs5_addr]
      exact accessValid_digits_byte (by omega)
    have hstSb := Steps.of_sb hfetch_sb hvalid_sb
    set s6 := (s5.setByte (s5.getReg .x30 + signExtend12 768#12) ((s5.getReg .x29).truncate 8)).setPC
      (s5.pc + 4#64)
    have hregs6 : RegsPreserved [.x10, .x12, .x29, .x30, .x31] s s6 :=
      hregs5.trans ((setByte_regsPreserved [] s5 _ _).trans (setPC_regsPreserved [] _ _)
        (fun _ h => h) (by simp)) (fun _ h => h) (by simp)
    have hmem6_out : MemEqOutside bgsUnrankMem s s6 := fun a ha => by
      have h1 := setByte_digits_unrankMem s5 (n := j) (by omega) ((s5.getReg .x29).truncate 8) a ha
      simp only [s6, MachineState.getMem_setPC, hs5_addr]
      exact h1.trans (hmem5 a)
    have hs6_pc : s6.pc = base + BitVec.ofNat 64 (4 * 19) := by
      simp only [s6, pc_setPC, hs5_pc]
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
    have hs6_byte_eq : (s6.getByte (ADDR_DIGITS + BitVec.ofNat 64 j)).toNat = p.1 := by
      simp only [s6, getByte_setPC, hs5_addr, hs5_x29]
      rw [getByte_setByte_eq, bv_truncate8_ofNat_toNat (by omega)]
    have hs6_byte_ne : ∀ idx < 24, idx ≠ j →
        s6.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) := by
      intro idx hidx hne
      simp only [s6, getByte_setPC, hs5_addr]
      rw [getByte_setByte_ne _ _ _ _ (digits_addr_ne hidx (by omega) hne)]
      unfold MachineState.getByte; rw [hmem5]
    -- 7. compactBuBlkJNext (3 steps): x7 := rem - p.1, x28 := j + 1, blt x28, 6, bu_j
    have hstNext := symRun_reloc compactBuSymJNext compactBuIndepJNext hsubJNext s6 hs6_pc trivial
    set s7 := compactBuSymJNext.res.st.toState s6
      (compactBuSymJNext.res.pc.eval s6 + (base + BitVec.ofNat 64 (4 * 19) - 0x1000#64))
    have hregs7 : RegsPreserved [.x7, .x10, .x12, .x28, .x29, .x30, .x31] s s7 :=
      hregs6.trans (SymState.regsPreserved compactBuPresJNext s6 _) (by decide) (by decide)
    have hmem7_eq : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil compactBuMemNilJNext s6 _
    have hmem7_out : MemEqOutside bgsUnrankMem s s7 := fun a ha => (hmem7_eq a).trans (hmem6_out a ha)
    have hs6_x7 : s6.getReg .x7 = BitVec.ofNat 64 rem := (hregs6 .x7 (by decide)).trans hx7
    have hs6_x11 : s6.getReg .x11 = 6#64 := (hregs6 .x11 (by decide)).trans hx11
    have hs6_x28 : s6.getReg .x28 = BitVec.ofNat 64 j := (hregs6 .x28 (by decide)).trans hx28
    have hs6_x29 : s6.getReg .x29 = BitVec.ofNat 64 p.1 :=
      ((setByte_regsPreserved [] s5 _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
        .x29 (by decide)).trans hs5_x29
    have hs7_x7 : s7.getReg .x7 = BitVec.ofNat 64 (rem - p.1) := by
      simp only [s7, SymState.toState_getReg, compactBuSymJNext.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs6_x7, hs6_x29]
      exact bv_ofNat_sub hp1_le_rem (by unfold BGS_E at hrem; omega)
    have hj_add : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
    have hs7_x28 : s7.getReg .x28 = BitVec.ofNat 64 (j + 1) := by
      simp only [s7, SymState.toState_getReg, compactBuSymJNext.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs6_x28, hj_add]
    have hbrJ : BitVec.slt (BitVec.ofNat 64 (j + 1)) 6#64 = decide (j + 1 < 6) := by
      rw [show (6#64 : Word) = BitVec.ofNat 64 6 by rfl]
      exact bv_ofNat_slt (by omega) (by decide)
    -- Relate bgsUnrankRec (remJ + 2) rem r to p
    have hcap_match : bgsCap (6 - (remJ + 1)) = bgsCap j := by rw [show 6 - (remJ + 1) = j by omega]
    have hp_match : bgsUnrankStep (remJ + 1) rem r 0 (bgsCap (6 - (remJ + 1)) + 1) = p := by
      simp only [p, h6j, hcap_match]
    have hrec0 : bgsUnrankRec (remJ + 2) rem r ⟨0, by omega⟩ = p.1 := by
      simp only [bgsUnrankRec, hp_match]; cases p; rfl
    have hrecS : ∀ i : Fin (remJ + 2), 0 < i.val →
        bgsUnrankRec (remJ + 2) rem r i =
          bgsUnrankRec (remJ + 1) (rem - p.1) p.2 ⟨i.val - 1, by omega⟩ := by
      intro i hi
      simp only [bgsUnrankRec, hp_match, show ¬ (i.val = 0) by omega, ↓reduceDIte]
    cases remJ with
    | zero =>
      have hj5 : j = 5 := by omega
      have hs7_pc : s7.pc = base + BitVec.ofNat 64 (4 * 22) := by
        simp only [s7, SymState.toState_pc, compactBuSymJNext.res, E.eval, BinOp.eval, CmpOp.eval, hs6_x28, hs6_x11, hj_add, hbrJ,
          show ¬ (j + 1 < 6) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 19)) 0xc#64
      have hrec1 : bgsUnrankRec 2 rem r ⟨1, by omega⟩ = rem - p.1 := by
        rw [hrecS ⟨1, by omega⟩ Nat.zero_lt_one]; rfl
      refine ⟨1 + kd + 1 + 1 + 3, 1 + cd + 1 + 1 + 3, s7, by omega, by omega,
        Steps.of_eq (((((hstDZ).trans hstD).trans hstFA).trans hstSb).trans hstNext)
          (by simp only [buSymDZero.res, compactBuSymFoundAddr.res, compactBuSymJNext.res]; try omega) (by simp only [buSymDZero.res, compactBuSymFoundAddr.res, compactBuSymJNext.res]; try omega),
        hs7_pc, (hregs7 .x5 (by decide)).trans hx5, by rw [hrec1]; exact hs7_x7, ?_, ?_, hregs7, hmem7_out⟩
      · intro i hi
        have hi0 : i = ⟨0, by decide⟩ := Fin.ext (show i.val = 0 by omega)
        rw [hi0]
        simp only [Fin.val_zero, Nat.add_zero, hrec0]
        unfold MachineState.getByte; rw [hmem7_eq]; exact hs6_byte_eq
      · intro idx hidx
        unfold MachineState.getByte; rw [hmem7_eq]
        exact hs6_byte_ne idx (by omega) (by omega)
    | succ remJ' =>
      have hs7_pc : s7.pc = base + BitVec.ofNat 64 (4 * 4) := by
        simp only [s7, SymState.toState_pc, compactBuSymJNext.res, E.eval, BinOp.eval, CmpOp.eval, hs6_x28, hs6_x11, hj_add, hbrJ,
          show j + 1 < 6 by omega, decide_true, ↓reduceIte]
        simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 19)) 0xffffffffffffffc4#64
      have hdp7 : BgsDpTableAt s7 := fun m' hm' rem' hrem' => by
        rw [hmem7_out.getHalfword (by decide) (ADDR_DP + BitVec.ofNat 64 (64 * m' + 2 * rem')) (by
          intro rng hrng; simp only [bgsUnrankMem, List.mem_singleton] at hrng; subst hrng
          rw [show ADDR_DP = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add,
              bv_ofNat_toNat_of_lt (by unfold BGS_E at hrem'; omega)]
          right; omega)]
        exact hdp m' hm' rem' hrem'
      have hs7_x10 : s7.getReg .x10 = BitVec.ofNat 64 p.2 :=
        (SymState.regsPreserved compactBuPresJNext s6 _ .x10 (by decide)).trans
          (((setByte_regsPreserved [] s5 _ _).trans (setPC_regsPreserved [] _ _)
              (fun _ h => h) (by simp) .x10 (by decide)).trans
            ((SymState.regsPreserved compactBuPresFoundAddr s4 _ .x10 (by decide)).trans hs4_x10))
      obtain ⟨kt, ct, t, hkt, hct, hstTail, htpc, htx6, htx7, htbytes, htprev, hrtail, hmtail⟩ :=
        ih (j + 1) (rem - p.1) p.2 s7 (by omega) (by omega) (by omega) hp2_lt hdp7 hs7_pc
          ((hregs7 .x5 (by decide)).trans hx5)
          hs7_x7 hs7_x10 ((hregs7 .x11 (by decide)).trans hx11)
          hs7_x28
      refine ⟨1 + kd + 1 + 1 + 3 + kt, 1 + cd + 1 + 1 + 3 + ct, t,
        by omega, by omega,
        Steps.of_eq ((((((hstDZ).trans hstD).trans hstFA).trans hstSb).trans hstNext).trans hstTail)
          (by simp only [buSymDZero.res, compactBuSymFoundAddr.res, compactBuSymJNext.res]; try omega) (by simp only [buSymDZero.res, compactBuSymFoundAddr.res, compactBuSymJNext.res]; try omega),
        htpc, htx6, ?_, ?_, ?_,
        hregs7.trans hrtail (fun _ h => h) (fun _ h => h),
        hmem7_out.trans hmtail⟩
      · rw [hrecS ⟨remJ' + 2, by omega⟩ (Nat.zero_lt_succ _)]; exact htx7
      · intro i hi
        by_cases hi0 : i.val = 0
        · have heq : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hi0
          rw [heq]
          simp only [Fin.val_zero, Nat.add_zero, hrec0]
          rw [htprev j (by omega)]
          unfold MachineState.getByte; rw [hmem7_eq]; exact hs6_byte_eq
        · rw [hrecS i (by omega)]
          have h1 := htbytes ⟨i.val - 1, by omega⟩ (by dsimp; omega)
          rwa [show j + 1 + (i.val - 1) = j + i.val by omega] at h1
      · intro idx hidx
        rw [htprev idx (by omega)]
        unfold MachineState.getByte; rw [hmem7_eq]
        exact hs6_byte_ne idx (by omega) (by omega)

/-- Verified relocatable RV64IM specification for `bgs_unrank` (`24` insns, `≤ 783` cycles). -/
theorem compactBgsUnrank_spec {image : Image} {base : Word}
    (hcode : CodeAt image base compactUnrankCode)
    (rank : Fin BGS_N) (s : MachineState) (hpc : s.pc = base)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 rank.val)
    (hdp : BgsDpTableAt s) :
    ∃ (k c : Nat) (t : MachineState),
      k ≤ 783 ∧ c ≤ 783 ∧
      Steps image s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ j : Fin 7, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 j.val)).toNat = (bgsUnrank rank j).val) ∧
      RegsPreserved bgsUnrankClob s t ∧
      MemEqOutside bgsUnrankMem s t := by
  have hsb_code  : compactUnrankCode[18]? = some 0x31df0023#32 := rfl
  have hsb6_code : compactUnrankCode[22]? = some 0x30728323#32 := rfl
  have hret_code : compactUnrankCode[23]? = some 0x00008067#32 := rfl
  have hsubInit      : CodeAt image base compactBuBlkInit := by simpa [compactBuBlkInit] using CodeAt.sub hcode 0 4 (by decide)
  have hsubDZero     : CodeAt image (base + BitVec.ofNat 64 (4 * 4)) buBlkDZero := CodeAt.sub hcode 4 1 (by decide)
  have hsubDAddr     : CodeAt image (base + BitVec.ofNat 64 (4 * 5)) buBlkDAddr := CodeAt.sub hcode 5 7 (by decide)
  have hsubDBr       : CodeAt image (base + BitVec.ofNat 64 (4 * 13)) buBlkDBr := CodeAt.sub hcode 13 1 (by decide)
  have hsubDStep     : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) buBlkDStep := CodeAt.sub hcode 14 3 (by decide)
  have hsubFoundAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 17)) compactBuBlkFoundAddr := CodeAt.sub hcode 17 1 (by decide)
  have hsubJNext     : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) compactBuBlkJNext := CodeAt.sub hcode 19 3 (by decide)
  -- 1. Init (9 steps)
  have hstInit := symRun_reloc compactBuSymInit compactBuIndepInit hsubInit s hpc trivial
  set s1 := compactBuSymInit.res.st.toState s (compactBuSymInit.res.pc.eval s + (base - 0x1000#64))
  have hregs1 : RegsPreserved [.x5, .x6, .x7, .x11, .x13, .x28] s s1 := SymState.regsPreserved compactBuPresInit s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil compactBuMemNilInit s _
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 4) := by
    simp only [s1, SymState.toState_pc, compactBuSymInit.res, E.eval, BinOp.eval, CmpOp.eval]; exact bv_reloc_pc0 base 0x10#64
  have hdp1 : BgsDpTableAt s1 := fun m' hm' rem' hrem' => by
    unfold MachineState.getHalfword; rw [hmem1]; exact hdp m' hm' rem' hrem'
  -- 2. Outer loop bu_j (≤ 768 steps)
  have hr_lt : rank.val < bgsDp 7 BGS_E := by rw [bgsDp_7_E]; exact rank.isLt
  obtain ⟨kj, cj, s2, hkj, hcj, hstJ, hs2_pc, hs2_x5, hs2_x7, hbytes2, _, hregsJ, hmemJ⟩ :=
    compactBu_j_loop hcode hsubDZero hsubDAddr hsubDBr hsubDStep hsubFoundAddr hsubJNext
      hsb_code 6 0 BGS_E rank.val s1 rfl (by decide) le_rfl hr_lt hdp1 hs1_pc
      (by simp [s1, compactBuSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
      (by simp [s1, compactBuSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, BGS_E])
      ((hregs1 .x10 (by decide)).trans hx10)
      (by simp [s1, compactBuSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
      (by simp [s1, compactBuSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
  have hregs2 : RegsPreserved bgsUnrankClob s s2 :=
    hregs1.trans hregsJ (by decide) (by decide)
  have hmem2 : MemEqOutside bgsUnrankMem s s2 := fun a ha => (hmemJ a ha).trans (hmem1 a)
  -- 3. sb x7, 6(x6) (1 step): DIGITS[6] = rem
  have last_addr : s2.getReg .x5 + signExtend12 774#12 = ADDR_DIGITS + BitVec.ofNat 64 6 := by
    rw [hs2_x5]; rfl
  have hfetch_sb6 : fetch image s2 = some (.base (.SB .x5 .x7 774#12)) := by
    rw [CodeAt.fetch_at hcode 22 0x30728323#32 hsb6_code s2 hs2_pc]; rfl
  have hvalid_sb6 : accessValid (s2.getReg .x5 + signExtend12 774#12) 1 = true := by
    rw [last_addr]
    exact accessValid_digits_byte (by decide)
  have hstSb6 := Steps.of_sb hfetch_sb6 hvalid_sb6
  set s3 := (s2.setByte (s2.getReg .x5 + signExtend12 774#12) ((s2.getReg .x7).truncate 8)).setPC
    (s2.pc + 4#64)
  have hregs3 : RegsPreserved bgsUnrankClob s s3 :=
    hregs2.trans ((setByte_regsPreserved [] s2 _ _).trans (setPC_regsPreserved [] _ _)
      (fun _ h => h) (by simp)) (fun _ h => h) (by simp)
  have hmem3 : MemEqOutside bgsUnrankMem s s3 := fun a ha => by
    have h1 := setByte_digits_unrankMem s2 (n := 6) (by decide) ((s2.getReg .x7).truncate 8) a ha
    simp only [s3, MachineState.getMem_setPC, last_addr]
    exact h1.trans (hmem2 a ha)
  have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 23) := by
    simp only [s3, pc_setPC, hs2_pc]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
  -- 4. ret (1 step)
  have hstRet := Steps.of_ret hcode 23 hret_code s3 hs3_pc
  set t := s3.setPC (s3.getReg .x1 &&& ~~~1#64)
  refine ⟨4 + kj + 1 + 1, 4 + cj + 1 + 1, t, by omega, by omega,
    Steps.of_eq (((hstInit.trans hstJ).trans hstSb6).trans hstRet) (by simp only [compactBuSymInit.res]; try omega) (by simp only [compactBuSymInit.res]; try omega),
    by change s3.getReg .x1 &&& ~~~1#64 = _; rw [hregs3 .x1 (by decide)],
    ?_,
    hregs3.trans (setPC_regsPreserved [] s3 _) (fun _ h => h) (by simp),
    hmem3.trans (setPC_memEqOutside bgsUnrankMem s3 _)⟩
  intro j
  have hval_lt : (bgsUnrank rank j).val < 256 := lt_trans (bgsUnrank rank j).isLt (by decide)
  simp only [t, getByte_setPC]
  by_cases hj6 : j.val < 6
  · simp only [s3, getByte_setPC, last_addr]
    rw [getByte_setByte_ne _ _ _ _ (digits_addr_ne (by omega) (by decide) (by omega))]
    simpa [bgsUnrank] using hbytes2 j hj6
  · have hj_lt : j.val < 7 := j.isLt
    have hj_eq : j = ⟨6, by decide⟩ := Fin.ext (show j.val = 6 by omega)
    subst hj_eq
    simp only [s3, getByte_setPC, last_addr, hs2_x7]
    rw [getByte_setByte_eq, bv_truncate8_ofNat_toNat (by simpa [bgsUnrank] using hval_lt)]
    rfl

/-! ============================================================================
    SECTION 3: `bgs_check_hmsg` (`44` insns, `≤ 42` steps = cycles, zero memory writes)
    ============================================================================ -/

/-- Exact set of registers clobbered by `bgs_check_hmsg`. -/
def bgsCheckHMsgClob : List Reg := [.x5, .x6, .x7, .x10]

private def bchBlk0    : List (BitVec 32) := (bgsCheckHMsgCode.drop 0).take 12
private def bchBlk1    : List (BitVec 32) := (bgsCheckHMsgCode.drop 12).take 4
private def bchBlk2    : List (BitVec 32) := (bgsCheckHMsgCode.drop 16).take 12
private def bchBlk3    : List (BitVec 32) := (bgsCheckHMsgCode.drop 28).take 12
private def bchBlkOk   : List (BitVec 32) := (bgsCheckHMsgCode.drop 40).take 1
private def bchBlkFail : List (BitVec 32) := (bgsCheckHMsgCode.drop 42).take 1

shrincs_block bchSym0    := symRun {} bchBlk0 0x1000#64 16
shrincs_block bchSym1    := symRun {} bchBlk1 0x1000#64 8
shrincs_block bchSym2    := symRun {} bchBlk2 0x1000#64 16
shrincs_block bchSym3    := symRun {} bchBlk3 0x1000#64 16
shrincs_block bchSymOk   := symRun {} bchBlkOk 0x1000#64 4
shrincs_block bchSymFail := symRun {} bchBlkFail 0x1000#64 4

private theorem bchIndep0    : allPcIndep bchBlk0 = true := rfl
private theorem bchIndep1    : allPcIndep bchBlk1 = true := rfl
private theorem bchIndep2    : allPcIndep bchBlk2 = true := rfl
private theorem bchIndep3    : allPcIndep bchBlk3 = true := rfl
private theorem bchIndepOk   : allPcIndep bchBlkOk = true := rfl
private theorem bchIndepFail : allPcIndep bchBlkFail = true := rfl

private theorem bchPres0    : regFilePreserved [.x5, .x6, .x7] bchSym0.res.st.regs = true := rfl
private theorem bchPres1    : regFilePreserved [.x6, .x7] bchSym1.res.st.regs = true := rfl
private theorem bchPres2    : regFilePreserved [.x6, .x7] bchSym2.res.st.regs = true := rfl
private theorem bchPres3    : regFilePreserved [.x6, .x7] bchSym3.res.st.regs = true := rfl
private theorem bchPresOk   : regFilePreserved [.x10] bchSymOk.res.st.regs = true := rfl
private theorem bchPresFail : regFilePreserved [.x10] bchSymFail.res.st.regs = true := rfl

private theorem bchMemNil0    : bchSym0.res.st.mem = [] := rfl
private theorem bchMemNil1    : bchSym1.res.st.mem = [] := rfl
private theorem bchMemNil2    : bchSym2.res.st.mem = [] := rfl
private theorem bchMemNil3    : bchSym3.res.st.mem = [] := rfl
private theorem bchMemNilOk   : bchSymOk.res.st.mem = [] := rfl
private theorem bchMemNilFail : bchSymFail.res.st.mem = [] := rfl

private theorem hmsg_gate40_word (ans : BitVec 256) :
    ((((hMsgW0 ans) <<< ((37#64 : Word).toNat % 64)) >>> ((37#64 : Word).toNat % 64)) |||
      (((hMsgW1 ans) >>> ((51#64 : Word).toNat % 64)) <<< ((27#64 : Word).toNat % 64))).toNat =
      gate40 ans := by
  have hlo := (ans.extractLsb' 0 27).isLt
  have hhi := (ans.extractLsb' 115 13).isLt
  have hg : gate40 ans < 2 ^ 64 := by unfold gate40 extractGateHi; omega
  suffices h : ((((hMsgW0 ans) <<< 37) >>> 37) ||| (((hMsgW1 ans) >>> 51) <<< 27)) =
      BitVec.ofNat 64 (gate40 ans) by
    change ((((hMsgW0 ans) <<< 37) >>> 37) ||| (((hMsgW1 ans) >>> 51) <<< 27)).toNat = _
    rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hg]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_ofNat]
  unfold gate40 extractGateHi
  rw [Nat.mul_comm, testBit_add_mul_two_pow hlo]
  simp only [hMsgW0, hMsgW1, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_extractLsb', BitVec.testBit_toNat, hi, decide_true, Bool.true_and, Nat.zero_add]
  by_cases h27 : i < 27
  · simp [h27, hi, show 37 + i < 64 by omega, show ¬ (37 + i < 37) by omega, show 37 + i - 37 = i by omega,
      show ¬ (27 ≤ i) by omega]
  · by_cases h40 : i < 40
    · simp [h27, h40, hi, show ¬ (37 + i < 64) by omega, show 27 ≤ i by omega, show i - 27 < 64 by omega,
        show 51 + (i - 27) < 64 by omega, show i - 27 < 13 by omega,
        show 64 + (51 + (i - 27)) = 115 + (i - 27) by omega]
    · simp [h27, h40, show ¬ (37 + i < 64) by omega, show 27 ≤ i by omega, show ¬ (51 + (i - 27) < 64) by omega,
        show ¬ (i - 27 < 13) by omega]

/-- The layer-3 leaf test `w0 >> 55 < 416` is the position test `pos < 416·2^28` of `decodeHMsg`. -/
private theorem hmsg_pos_word (ans : BitVec 256) :
    ((hMsgW0 ans >>> ((55#64 : Word).toNat % 64)).toNat < 416) ↔ (extractPos ans).toNat < POS_LIMIT := by
  change (hMsgW0 ans >>> 55).toNat < 416 ↔ _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  unfold hMsgW0 extractPos POS_LIMIT HT_INST
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
  have hA := ans.isLt
  generalize ans.toNat = A at *
  omega

private theorem bgs_tgate_word : (15441834#64 : Word).toNat = T_GATE := by decide
private theorem bgs_lim4_word : (0xffffd7b576743000#64 : Word).toNat = BGS_LIM4 := by decide

/-- `bgs_check_hmsg`'s acceptance test, in `decodeHMsg`'s order: `gate40 < T_GATE`, `W2, W3 < BGS_LIM4`
    and `pos < 416·2^28` (the machine checks gate, position, `W2`, `W3`). There is no rank rejection:
    the ranks are unranked through the D180 select table. -/
def hmsgGateOk (ans : BitVec 256) : Prop :=
  gate40 ans < T_GATE ∧ (hMsgW2 ans).toNat < BGS_LIM4 ∧ (hMsgW3 ans).toNat < BGS_LIM4 ∧
    (extractPos ans).toNat < POS_LIMIT

instance (ans : BitVec 256) : Decidable (hmsgGateOk ans) := by unfold hmsgGateOk; infer_instance

/-- `decodeHMsg` accepts iff `bgs_check_hmsg`'s test passes. -/
theorem decodeHMsg_isSome_iff_gateOk (ans : BitVec 256) :
    (decodeHMsg ans).isSome = true ↔ hmsgGateOk ans := by
  unfold decodeHMsg hmsgGateOk
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun hc => (by cases hc), fun h' => absurd h' h⟩

private theorem bch_fail_finish {image : Image} {base : Word}
    (hcode : CodeAt image base bgsCheckHMsgCode)
    (hsubFail : CodeAt image (base + BitVec.ofNat 64 (4 * 42)) bchBlkFail)
    (hretFail_code : bgsCheckHMsgCode[43]? = some 0x00008067#32)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 42)) :
    ∃ t : MachineState,
      Steps image s 2 2 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = 0#64 ∧
      RegsPreserved [.x10] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hstFail := symRun_reloc bchSymFail bchIndepFail hsubFail s hpc trivial
  set s2 := bchSymFail.res.st.toState s
    (bchSymFail.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 42) - 0x1000#64))
  have hregs2 : RegsPreserved [.x10] s s2 := SymState.regsPreserved bchPresFail s _
  have hmem2 : ∀ a, s2.getMem a = s.getMem a := SymState.memEq_of_nil bchMemNilFail s _
  have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 43) := by
    simp only [s2, SymState.toState_pc, bchSymFail.res, E.eval, BinOp.eval, CmpOp.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 42)) 4#64
  have hstRet := Steps.of_ret hcode 43 hretFail_code s2 hpc2
  set t := s2.setPC (s2.getReg .x1 &&& ~~~1#64)
  refine ⟨t, Steps.of_eq (hstFail.trans hstRet) rfl rfl,
    by change s2.getReg .x1 &&& ~~~1#64 = _; rw [hregs2 .x1 (by decide)],
    by dsimp only [t]; rw [MachineState.getReg_setPC]; simp [s2, bchSymFail.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval],
    hregs2.trans (setPC_regsPreserved [] s2 _) (fun _ h => h) (by simp),
    fun a => by dsimp only [t]; rw [MachineState.getMem_setPC, hmem2]⟩

/-- Verified relocatable RV64IM specification for `bgs_check_hmsg` (`44` insns, `≤ 42` steps = cycles,
    0 writes): `a0 = 1` iff `hmsgGateOk ans` (40-bit gate `< T_GATE`, layer-3 leaf `< 416`,
    `W2, W3 < BGS_LIM4`), i.e. iff `decodeHMsg ans` accepts (`decodeHMsg_isSome_iff_gateOk`). -/
theorem bgsCheckHMsg_spec {image : Image} {base : Word}
    (hcode : CodeAt image base bgsCheckHMsgCode)
    (ans : BitVec 256) (s : MachineState) (hpc : s.pc = base)
    (hm0 : s.getMem ADDR_DIG = hMsgW0 ans)
    (hm1 : s.getMem (ADDR_DIG + 8#64) = hMsgW1 ans)
    (hm2 : s.getMem (ADDR_DIG + 16#64) = hMsgW2 ans)
    (hm3 : s.getMem (ADDR_DIG + 24#64) = hMsgW3 ans) :
    ∃ (k c : Nat) (t : MachineState),
      k ≤ 42 ∧ c ≤ 42 ∧
      Steps image s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (if hmsgGateOk ans then 1#64 else 0#64) ∧
      RegsPreserved bgsCheckHMsgClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hretOk_code   : bgsCheckHMsgCode[41]? = some 0x00008067#32 := rfl
  have hretFail_code : bgsCheckHMsgCode[43]? = some 0x00008067#32 := rfl
  have hsub0    : CodeAt image base bchBlk0 := by simpa [bchBlk0] using CodeAt.sub hcode 0 12 (by decide)
  have hsub1    : CodeAt image (base + BitVec.ofNat 64 (4 * 12)) bchBlk1 := CodeAt.sub hcode 12 4 (by decide)
  have hsub2    : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) bchBlk2 := CodeAt.sub hcode 16 12 (by decide)
  have hsub3    : CodeAt image (base + BitVec.ofNat 64 (4 * 28)) bchBlk3 := CodeAt.sub hcode 28 12 (by decide)
  have hsubOk   : CodeAt image (base + BitVec.ofNat 64 (4 * 40)) bchBlkOk := CodeAt.sub hcode 40 1 (by decide)
  have hsubFail : CodeAt image (base + BitVec.ofNat 64 (4 * 42)) bchBlkFail := CodeAt.sub hcode 42 1 (by decide)
  have hm0' : s.getMem 0x1240#64 = hMsgW0 ans := hm0
  have hm1' : s.getMem 0x1248#64 = hMsgW1 ans := hm1
  have hm2' : s.getMem 0x1250#64 = hMsgW2 ans := hm2
  have hm3' : s.getMem 0x1258#64 = hMsgW3 ans := hm3
  -- 1. bchBlk0 (12 steps): check gate40 < T_GATE
  have hobl0 : bchSym0.res.obligs s := by simp [Result.obligs, bchSym0.res, Oblig.all]
  have hst0 := symRun_reloc bchSym0 bchIndep0 hsub0 s hpc hobl0
  set s1 := bchSym0.res.st.toState s (bchSym0.res.pc.eval s + (base - 0x1000#64))
  have hregs1 : RegsPreserved [.x5, .x6, .x7] s s1 := SymState.regsPreserved bchPres0 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bchMemNil0 s _
  have hult0 : BitVec.ult ((((hMsgW0 ans) <<< ((37#64 : Word).toNat % 64)) >>> ((37#64 : Word).toNat % 64)) |||
      (((hMsgW1 ans) >>> ((51#64 : Word).toNat % 64)) <<< ((27#64 : Word).toNat % 64))) 15441834#64 =
      decide (gate40 ans < T_GATE) := by
    rw [bv_ult_eq, hmsg_gate40_word, bgs_tgate_word]
  have hs1_x5 : s1.getReg .x5 = 0x1240#64 := by simp [s1, bchSym0.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval]
  by_cases hg : gate40 ans < T_GATE
  · have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 12) := by
      simp only [s1, SymState.toState_pc, bchSym0.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hm0', hm1', hult0,
        hg, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc0 base 0x30#64
    -- 2. bchBlk1 (4 steps): check the layer-3 leaf `w0 >> 55 < 416`
    have hobl1 : bchSym1.res.obligs s1 := by
      simp only [Result.obligs, bchSym1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, CmpOp.eval, hs1_x5]
      decide
    have hst1 := symRun_reloc bchSym1 bchIndep1 hsub1 s1 hs1_pc hobl1
    set s2 := bchSym1.res.st.toState s1
      (bchSym1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 12) - 0x1000#64))
    have hregs2 : RegsPreserved [.x5, .x6, .x7] s s2 :=
      hregs1.trans (SymState.regsPreserved bchPres1 s1 _) (fun _ h => h) (by decide)
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil bchMemNil1 s1 _ a).trans (hmem1 a)
    have hs1_m0 : s1.getMem 0x1240#64 = hMsgW0 ans := (hmem1 _).trans hm0'
    have hultP : BitVec.ult (hMsgW0 ans >>> ((55#64 : Word).toNat % 64)) 416#64 =
        decide ((extractPos ans).toNat < POS_LIMIT) := by
      rw [bv_ult_eq, show (416#64 : Word).toNat = 416 from rfl]
      exact decide_eq_decide.mpr (hmsg_pos_word ans)
    by_cases hp : (extractPos ans).toNat < POS_LIMIT
    · have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 16) := by
        simp only [s2, SymState.toState_pc, bchSym1.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hs1_x5, hs1_m0,
          hultP, hp, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 12)) 0x10#64
      have hs2_x5 : s2.getReg .x5 = 0x1240#64 :=
        (SymState.regsPreserved bchPres1 s1 _ .x5 (by decide)).trans hs1_x5
      -- 3. bchBlk2 (12 steps): check W2 < BGS_LIM4
      have hobl2 : bchSym2.res.obligs s2 := by
        simp only [Result.obligs, bchSym2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, CmpOp.eval, hs2_x5]
        decide
      have hst2 := symRun_reloc bchSym2 bchIndep2 hsub2 s2 hs2_pc hobl2
      set s3 := bchSym2.res.st.toState s2
        (bchSym2.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 16) - 0x1000#64))
      have hregs3 : RegsPreserved [.x5, .x6, .x7] s s3 :=
        hregs2.trans (SymState.regsPreserved bchPres2 s2 _) (fun _ h => h) (by decide)
      have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a =>
        (SymState.memEq_of_nil bchMemNil2 s2 _ a).trans (hmem2 a)
      have hult2 : BitVec.ult (hMsgW2 ans) 0xffffd7b576743000#64 =
          decide ((hMsgW2 ans).toNat < BGS_LIM4) := by
        rw [bv_ult_eq, bgs_lim4_word]
      have hs2_m2 : s2.getMem (0x1240#64 + 16#64) = hMsgW2 ans := (hmem2 _).trans hm2'
      by_cases hw2 : (hMsgW2 ans).toNat < BGS_LIM4
      · have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 28) := by
          simp only [s3, SymState.toState_pc, bchSym2.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hs2_x5, hs2_m2,
            hult2, hw2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 16)) 0x30#64
        have hs3_x5 : s3.getReg .x5 = 0x1240#64 :=
          (SymState.regsPreserved bchPres2 s2 _ .x5 (by decide)).trans hs2_x5
        -- 4. bchBlk3 (12 steps): check W3 < BGS_LIM4
        have hobl3 : bchSym3.res.obligs s3 := by
          simp only [Result.obligs, bchSym3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, CmpOp.eval,
            hs3_x5]
          decide
        have hst3 := symRun_reloc bchSym3 bchIndep3 hsub3 s3 hs3_pc hobl3
        set s4 := bchSym3.res.st.toState s3
          (bchSym3.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 28) - 0x1000#64))
        have hregs4 : RegsPreserved [.x5, .x6, .x7] s s4 :=
          hregs3.trans (SymState.regsPreserved bchPres3 s3 _) (fun _ h => h) (by decide)
        have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a =>
          (SymState.memEq_of_nil bchMemNil3 s3 _ a).trans (hmem3 a)
        have hult3 : BitVec.ult (hMsgW3 ans) 0xffffd7b576743000#64 =
            decide ((hMsgW3 ans).toNat < BGS_LIM4) := by
          rw [bv_ult_eq, bgs_lim4_word]
        have hs3_m3 : s3.getMem (0x1240#64 + 24#64) = hMsgW3 ans := (hmem3 _).trans hm3'
        by_cases hw3 : (hMsgW3 ans).toNat < BGS_LIM4
        · have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 40) := by
            simp only [s4, SymState.toState_pc, bchSym3.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hs3_x5,
              hs3_m3, hult3, hw3, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 28)) 0x30#64
          have hstOk := symRun_reloc bchSymOk bchIndepOk hsubOk s4 hs4_pc trivial
          set s5 := bchSymOk.res.st.toState s4
            (bchSymOk.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 40) - 0x1000#64))
          have hregs5 : RegsPreserved bgsCheckHMsgClob s s5 :=
            hregs4.trans (SymState.regsPreserved bchPresOk s4 _) (by decide) (by decide)
          have hmem5 : ∀ a, s5.getMem a = s.getMem a := fun a =>
            (SymState.memEq_of_nil bchMemNilOk s4 _ a).trans (hmem4 a)
          have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 41) := by
            simp only [s5, SymState.toState_pc, bchSymOk.res, E.eval, BinOp.eval, CmpOp.eval]
            exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 40)) 4#64
          have hstRet := Steps.of_ret hcode 41 hretOk_code s5 hs5_pc
          set t := s5.setPC (s5.getReg .x1 &&& ~~~1#64)
          have his : hmsgGateOk ans := ⟨hg, hw2, hw3, hp⟩
          refine ⟨42, 42, t, le_rfl, le_rfl,
            Steps.of_eq (((((hst0.trans hst1).trans hst2).trans hst3).trans hstOk).trans hstRet) rfl rfl,
            by change s5.getReg .x1 &&& ~~~1#64 = _; rw [hregs5 .x1 (by decide)],
            by simp [t, s5, bchSymOk.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, his],
            hregs5.trans (setPC_regsPreserved [] s5 _) (fun _ h => h) (by simp),
            fun a => by dsimp only [t]; rw [MachineState.getMem_setPC, hmem5]⟩
        · have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 42) := by
            simp only [s4, SymState.toState_pc, bchSym3.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hs3_x5,
              hs3_m3, hult3, hw3, decide_false, Bool.not_false, ↓reduceIte]
            exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 28)) 0x38#64
          obtain ⟨t, hstF, htpc, htx10, hrf, hmf⟩ := bch_fail_finish hcode hsubFail hretFail_code s4 hs4_pc
          have his : ¬ hmsgGateOk ans := fun h => hw3 h.2.2.1
          refine ⟨42, 42, t, le_rfl, le_rfl,
            Steps.of_eq ((((hst0.trans hst1).trans hst2).trans hst3).trans hstF) rfl rfl,
            htpc.trans (congrArg (· &&& ~~~1#64) (hregs4 .x1 (by decide))),
            by simp [htx10, his],
            hregs4.trans hrf (by decide) (by decide),
            fun a => (hmf a).trans (hmem4 a)⟩
      · have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 42) := by
          simp only [s3, SymState.toState_pc, bchSym2.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hs2_x5, hs2_m2,
            hult2, hw2, decide_false, Bool.not_false, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 16)) 0x68#64
        obtain ⟨t, hstF, htpc, htx10, hrf, hmf⟩ := bch_fail_finish hcode hsubFail hretFail_code s3 hs3_pc
        have his : ¬ hmsgGateOk ans := fun h => hw2 h.2.1
        refine ⟨30, 30, t, by decide, by decide,
          Steps.of_eq (((hst0.trans hst1).trans hst2).trans hstF) rfl rfl,
          htpc.trans (congrArg (· &&& ~~~1#64) (hregs3 .x1 (by decide))),
          by simp [htx10, his],
          hregs3.trans hrf (by decide) (by decide),
          fun a => (hmf a).trans (hmem3 a)⟩
    · have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 42) := by
        simp only [s2, SymState.toState_pc, bchSym1.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hs1_x5, hs1_m0,
          hultP, hp, decide_false, Bool.not_false, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 12)) 0x78#64
      obtain ⟨t, hstF, htpc, htx10, hrf, hmf⟩ := bch_fail_finish hcode hsubFail hretFail_code s2 hs2_pc
      have his : ¬ hmsgGateOk ans := fun h => hp h.2.2.2
      refine ⟨18, 18, t, by decide, by decide,
        Steps.of_eq ((hst0.trans hst1).trans hstF) rfl rfl,
        htpc.trans (congrArg (· &&& ~~~1#64) (hregs2 .x1 (by decide))),
        by simp [htx10, his],
        hregs2.trans hrf (by decide) (by decide),
        fun a => (hmf a).trans (hmem2 a)⟩
  · have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 42) := by
      simp only [s1, SymState.toState_pc, bchSym0.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hm0', hm1', hult0,
        hg, decide_false, Bool.not_false, ↓reduceIte]
      exact bv_reloc_pc0 base 0xa8#64
    obtain ⟨t, hstF, htpc, htx10, hrf, hmf⟩ := bch_fail_finish hcode hsubFail hretFail_code s1 hs1_pc
    have his : ¬ hmsgGateOk ans := fun h => hg h.1
    refine ⟨14, 14, t, by decide, by decide,
      Steps.of_eq (hst0.trans hstF) rfl rfl,
      htpc.trans (congrArg (· &&& ~~~1#64) (hregs1 .x1 (by decide))),
      by simp [htx10, his],
      hregs1.trans hrf (by decide) (by decide),
      fun a => (hmf a).trans (hmem1 a)⟩

private def compactBchBlk0 : List (BitVec 32) := (compactBgsCheckHMsgCode.drop 0).take 5
shrincs_block compactBchSym0 := symRun {} compactBchBlk0 0x1000#64 6
private theorem compactBchIndep0 : allPcIndep compactBchBlk0 = true := rfl
private theorem compactBchPres0 : regFilePreserved [.x7, .x28] compactBchSym0.res.st.regs = true := rfl
private theorem compactBchMemNil0 : compactBchSym0.res.st.mem = [] := rfl

private def compactBchBlk1 : List (BitVec 32) := (compactBgsCheckHMsgCode.drop 5).take 3
shrincs_block compactBchSym1 := symRun {} compactBchBlk1 0x1000#64 4
private theorem compactBchIndep1 : allPcIndep compactBchBlk1 = true := rfl
private theorem compactBchPres1 : regFilePreserved [.x6, .x7] compactBchSym1.res.st.regs = true := rfl
private theorem compactBchMemNil1 : compactBchSym1.res.st.mem = [] := rfl

private def compactBchBlk2 : List (BitVec 32) := (compactBgsCheckHMsgCode.drop 8).take 7
shrincs_block compactBchSym2 := symRun {} compactBchBlk2 0x1000#64 8
private theorem compactBchIndep2 : allPcIndep compactBchBlk2 = true := rfl
private theorem compactBchPres2 : regFilePreserved [.x6, .x7, .x28] compactBchSym2.res.st.regs = true := rfl
private theorem compactBchMemNil2 : compactBchSym2.res.st.mem = [] := rfl

private def compactBchBlk3 : List (BitVec 32) := (compactBgsCheckHMsgCode.drop 15).take 2
shrincs_block compactBchSym3 := symRun {} compactBchBlk3 0x1000#64 3
private theorem compactBchIndep3 : allPcIndep compactBchBlk3 = true := rfl
private theorem compactBchPres3 : regFilePreserved [.x6, .x7] compactBchSym3.res.st.regs = true := rfl
private theorem compactBchMemNil3 : compactBchSym3.res.st.mem = [] := rfl

def compactBgsCheckHMsgClob : List Reg := .x28 :: bgsCheckHMsgClob

private theorem compactBch_fail_finish {image : Image} {base : Word} {code : List (BitVec 32)} {i : Nat}
    (hcode : CodeAt image base code)
    (hsubFail : CodeAt image (base + BitVec.ofNat 64 (4 * i)) bchBlkFail)
    (hretFail_code : code[i + 1]? = some 0x00008067#32)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * i)) :
    ∃ t : MachineState,
      Steps image s 2 2 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = 0#64 ∧
      RegsPreserved [.x10] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hstFail := symRun_reloc bchSymFail bchIndepFail hsubFail s hpc trivial
  set s2 := bchSymFail.res.st.toState s
    (bchSymFail.res.pc.eval s + (base + BitVec.ofNat 64 (4 * i) - 0x1000#64))
  have hregs2 : RegsPreserved [.x10] s s2 := SymState.regsPreserved bchPresFail s _
  have hmem2 : ∀ a, s2.getMem a = s.getMem a := SymState.memEq_of_nil bchMemNilFail s _
  have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * (i + 1)) := by
    simp only [s2, SymState.toState_pc, bchSymFail.res, E.eval, BinOp.eval, CmpOp.eval]
    exact (bv_reloc_pc base (BitVec.ofNat 64 (4 * i)) 4#64).trans
      ((BitVec.add_assoc base (BitVec.ofNat 64 (4 * i)) 4#64).symm.trans (GammaSelect.offset_add base i 1))
  have hstRet := Steps.of_ret hcode (i + 1) hretFail_code s2 hpc2
  set t := s2.setPC (s2.getReg .x1 &&& ~~~1#64)
  refine ⟨t, Steps.of_eq (hstFail.trans hstRet) rfl rfl,
    by change s2.getReg .x1 &&& ~~~1#64 = _; rw [hregs2 .x1 (by decide)],
    by dsimp only [t]; rw [MachineState.getReg_setPC]; simp [s2, bchSymFail.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval],
    hregs2.trans (setPC_regsPreserved [] s2 _) (fun _ h => h) (by simp),
    fun a => by dsimp only [t]; rw [MachineState.getMem_setPC, hmem2]⟩

/-- The verifier checks the low gate bits and reads the remaining digest fields unchanged. -/
def verifyGateOk (ans : BitVec 256) : Prop :=
  gate40 ans % 2 ^ 24 < T_GATE ∧ (hMsgW2 ans).toNat < BGS_LIM4 ∧
    (hMsgW3 ans).toNat < BGS_LIM4 ∧ (extractPos ans).toNat < POS_LIMIT

instance (ans : BitVec 256) : Decidable (verifyGateOk ans) := by unfold verifyGateOk; infer_instance

theorem decodeHMsgLo_isSome_iff_gateOk (ans : BitVec 256) :
    (decodeHMsgLo ans).isSome = true ↔ verifyGateOk ans := by
  rw [← decodeHMsg_gateXor_gateC16, decodeHMsg_isSome_iff_gateOk]
  simp only [hmsgGateOk, verifyGateOk, gate40_lo_lt_iff, hMsgW2_gateXor, hMsgW3_gateXor, extractPos_gateXor]

set_option maxHeartbeats 1200000 in
/-- The verifier checks the low gate bits, reusing the digest word from the carry splice. -/
theorem compactBgsCheckHMsg_spec {image : Image} {base : Word}
    (hcode : CodeAt image base compactBgsCheckHMsgCode)
    (ans : BitVec 256) (s : MachineState) (hpc : s.pc = base)
    (hbase : s.getReg .x12 = ADDR_DIG)
    (hword0 : s.getReg .x6 = hMsgW0 ans)
    (hm2 : s.getMem (ADDR_DIG + 16#64) = hMsgW2 ans)
    (hm3 : s.getMem (ADDR_DIG + 24#64) = hMsgW3 ans) :
    ∃ (k c : Nat) (t : MachineState),
      k ≤ 19 ∧ c ≤ 19 ∧
      Steps image s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (if verifyGateOk ans then 1#64 else 0#64) ∧
      RegsPreserved compactBgsCheckHMsgClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hretOk_code   : compactBgsCheckHMsgCode[18]? = some 0x00008067#32 := rfl
  have hretFail_code : compactBgsCheckHMsgCode[20]? = some 0x00008067#32 := rfl
  have hsub0    : CodeAt image base compactBchBlk0 := by simpa [compactBchBlk0] using CodeAt.sub hcode 0 5 (by decide)
  have hsub1    : CodeAt image (base + BitVec.ofNat 64 (4 * 5)) compactBchBlk1 := CodeAt.sub hcode 5 3 (by decide)
  have hsub2    : CodeAt image (base + BitVec.ofNat 64 (4 * 8)) compactBchBlk2 := CodeAt.sub hcode 8 7 (by decide)
  have hsub3    : CodeAt image (base + BitVec.ofNat 64 (4 * 15)) compactBchBlk3 := CodeAt.sub hcode 15 2 (by decide)
  have hsubOk   : CodeAt image (base + BitVec.ofNat 64 (4 * 17)) bchBlkOk := CodeAt.sub hcode 17 1 (by decide)
  have hsubFail : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) bchBlkFail := CodeAt.sub hcode 19 1 (by decide)
  have hm2' : s.getMem 0x1250#64 = hMsgW2 ans := hm2
  have hm3' : s.getMem 0x1258#64 = hMsgW3 ans := hm3
  -- 1. compactBchBlk0 (5 steps): check gate40 < T_GATE
  have hobl0 : compactBchSym0.res.obligs s := by simp [Result.obligs, compactBchSym0.res, Oblig.all]
  have hst0 := symRun_reloc compactBchSym0 compactBchIndep0 hsub0 s hpc hobl0
  set s1 := compactBchSym0.res.st.toState s (compactBchSym0.res.pc.eval s + (base - 0x1000#64))
  have hregs1 : RegsPreserved [.x7, .x28] s s1 := SymState.regsPreserved compactBchPres0 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil compactBchMemNil0 s _
  have hult0 : BitVec.ult ((hMsgW0 ans <<< ((40#64 : Word).toNat % 64)) >>> ((40#64 : Word).toNat % 64)) 15441834#64 =
      decide (gate40 ans % 2 ^ 24 < T_GATE) := by
    rw [show (40#64 : Word).toNat % 64 = 40 from rfl, bv_ult_eq, bv_shl_shr_toNat _ _ (by decide), bgs_tgate_word]
    congr 2
    unfold gate40 hMsgW0
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    omega
  have hw1 : s1.getReg .x6 = hMsgW0 ans := (hregs1 .x6 (by decide)).trans hword0
  by_cases hg : gate40 ans % 2 ^ 24 < T_GATE
  · have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 5) := by
      simp only [s1, SymState.toState_pc, compactBchSym0.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hword0, hult0,
        hg, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc0 base 0x14#64
    -- 2. compactBchBlk1 (3 steps): check the layer-3 leaf `w0 >> 55 < 416`
    have hobl1 : compactBchSym1.res.obligs s1 := by
      simp only [Result.obligs, compactBchSym1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, CmpOp.eval]
    have hst1 := symRun_reloc compactBchSym1 compactBchIndep1 hsub1 s1 hs1_pc hobl1
    set s2 := compactBchSym1.res.st.toState s1
      (compactBchSym1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 5) - 0x1000#64))
    have hregs2 : RegsPreserved [.x6, .x7, .x28] s s2 :=
      hregs1.trans (SymState.regsPreserved compactBchPres1 s1 _) (by decide) (by decide)
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil compactBchMemNil1 s1 _ a).trans (hmem1 a)
    have hultP : BitVec.ult (hMsgW0 ans >>> ((55#64 : Word).toNat % 64)) 416#64 =
        decide ((extractPos ans).toNat < POS_LIMIT) := by
      rw [bv_ult_eq, show (416#64 : Word).toNat = 416 from rfl]
      exact decide_eq_decide.mpr (hmsg_pos_word ans)
    by_cases hp : (extractPos ans).toNat < POS_LIMIT
    · have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 8) := by
        simp only [s2, SymState.toState_pc, compactBchSym1.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hw1,
          hultP, hp, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 5)) 0xc#64
        rwa [show BitVec.ofNat 64 (4 * 5) + 0xc#64 = BitVec.ofNat 64 (4 * 8) by decide] at hrel
      have hs2_base : s2.getReg .x12 = 0x1240#64 := (hregs2 .x12 (by decide)).trans hbase
      -- 3. compactBchBlk2 (7 steps): check W2 < BGS_LIM4
      have hobl2 : compactBchSym2.res.obligs s2 := by
        simp only [Result.obligs, compactBchSym2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, CmpOp.eval, hs2_base]
        decide
      have hst2 := symRun_reloc compactBchSym2 compactBchIndep2 hsub2 s2 hs2_pc hobl2
      set s3 := compactBchSym2.res.st.toState s2
        (compactBchSym2.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 8) - 0x1000#64))
      have hregs3 : RegsPreserved [.x5, .x6, .x7, .x28] s s3 :=
        hregs2.trans (SymState.regsPreserved compactBchPres2 s2 _) (by decide) (by decide)
      have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a =>
        (SymState.memEq_of_nil compactBchMemNil2 s2 _ a).trans (hmem2 a)
      have hult2 : BitVec.ult (hMsgW2 ans) 0xffffd7b576743000#64 =
          decide ((hMsgW2 ans).toNat < BGS_LIM4) := by
        rw [bv_ult_eq, bgs_lim4_word]
      have hs2_m2 : s2.getMem (0x1240#64 + 16#64) = hMsgW2 ans := (hmem2 _).trans hm2'
      by_cases hw2 : (hMsgW2 ans).toNat < BGS_LIM4
      · have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 15) := by
          simp only [s3, SymState.toState_pc, compactBchSym2.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hs2_base, hs2_m2,
            hult2, hw2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 8)) 0x1c#64
          rwa [show BitVec.ofNat 64 (4 * 8) + 0x1c#64 = BitVec.ofNat 64 (4 * 15) by decide] at hrel
        have hs3_base : s3.getReg .x12 = 0x1240#64 := (hregs3 .x12 (by decide)).trans hbase
        have hs3_x7 : s3.getReg .x7 = 0xffffd7b576743000#64 := rfl
        -- 4. compactBchBlk3 (2 steps): check W3 < BGS_LIM4
        have hobl3 : compactBchSym3.res.obligs s3 := by
          simp only [Result.obligs, compactBchSym3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, CmpOp.eval,
            hs3_base]
          decide
        have hst3 := symRun_reloc compactBchSym3 compactBchIndep3 hsub3 s3 hs3_pc hobl3
        set s4 := compactBchSym3.res.st.toState s3
          (compactBchSym3.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 15) - 0x1000#64))
        have hregs4 : RegsPreserved [.x5, .x6, .x7, .x28] s s4 :=
          hregs3.trans (SymState.regsPreserved compactBchPres3 s3 _) (fun _ h => h) (by decide)
        have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a =>
          (SymState.memEq_of_nil compactBchMemNil3 s3 _ a).trans (hmem3 a)
        have hult3 : BitVec.ult (hMsgW3 ans) 0xffffd7b576743000#64 =
            decide ((hMsgW3 ans).toNat < BGS_LIM4) := by
          rw [bv_ult_eq, bgs_lim4_word]
        have hs3_m3 : s3.getMem (0x1240#64 + 24#64) = hMsgW3 ans := (hmem3 _).trans hm3'
        by_cases hw3 : (hMsgW3 ans).toNat < BGS_LIM4
        · have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 17) := by
            simp only [s4, SymState.toState_pc, compactBchSym3.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hs3_base,
              hs3_m3, hs3_x7, hult3, hw3, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 15)) 0x8#64
            rwa [show BitVec.ofNat 64 (4 * 15) + 0x8#64 = BitVec.ofNat 64 (4 * 17) by decide] at hrel
          have hstOk := symRun_reloc bchSymOk bchIndepOk hsubOk s4 hs4_pc trivial
          set s5 := bchSymOk.res.st.toState s4
            (bchSymOk.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 17) - 0x1000#64))
          have hregs5 : RegsPreserved compactBgsCheckHMsgClob s s5 :=
            hregs4.trans (SymState.regsPreserved bchPresOk s4 _) (by decide) (by decide)
          have hmem5 : ∀ a, s5.getMem a = s.getMem a := fun a =>
            (SymState.memEq_of_nil bchMemNilOk s4 _ a).trans (hmem4 a)
          have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 18) := by
            simp only [s5, SymState.toState_pc, bchSymOk.res, E.eval, BinOp.eval, CmpOp.eval]
            exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 17)) 4#64
          have hstRet := Steps.of_ret hcode 18 hretOk_code s5 hs5_pc
          set t := s5.setPC (s5.getReg .x1 &&& ~~~1#64)
          have his : verifyGateOk ans := ⟨hg, hw2, hw3, hp⟩
          refine ⟨19, 19, t, le_rfl, le_rfl,
            Steps.of_eq (((((hst0.trans hst1).trans hst2).trans hst3).trans hstOk).trans hstRet) rfl rfl,
            by change s5.getReg .x1 &&& ~~~1#64 = _; rw [hregs5 .x1 (by decide)],
            by simp [t, s5, bchSymOk.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, his],
            hregs5.trans (setPC_regsPreserved [] s5 _) (fun _ h => h) (by simp),
            fun a => by dsimp only [t]; rw [MachineState.getMem_setPC, hmem5]⟩
        · have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 19) := by
            simp only [s4, SymState.toState_pc, compactBchSym3.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hs3_base,
              hs3_m3, hs3_x7, hult3, hw3, decide_false, Bool.not_false, ↓reduceIte]
            have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 15)) 0x10#64
            rwa [show BitVec.ofNat 64 (4 * 15) + 0x10#64 = BitVec.ofNat 64 (4 * 19) by decide] at hrel
          obtain ⟨t, hstF, htpc, htx10, hrf, hmf⟩ := compactBch_fail_finish hcode hsubFail hretFail_code s4 hs4_pc
          have his : ¬ verifyGateOk ans := fun h => hw3 h.2.2.1
          refine ⟨19, 19, t, le_rfl, le_rfl,
            Steps.of_eq ((((hst0.trans hst1).trans hst2).trans hst3).trans hstF) rfl rfl,
            htpc.trans (congrArg (· &&& ~~~1#64) (hregs4 .x1 (by decide))),
            by simp [htx10, his],
            hregs4.trans hrf (by decide) (by decide),
            fun a => (hmf a).trans (hmem4 a)⟩
      · have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 19) := by
          simp only [s3, SymState.toState_pc, compactBchSym2.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hs2_base, hs2_m2,
            hult2, hw2, decide_false, Bool.not_false, ↓reduceIte]
          have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 8)) 0x2c#64
          rwa [show BitVec.ofNat 64 (4 * 8) + 0x2c#64 = BitVec.ofNat 64 (4 * 19) by decide] at hrel
        obtain ⟨t, hstF, htpc, htx10, hrf, hmf⟩ := compactBch_fail_finish hcode hsubFail hretFail_code s3 hs3_pc
        have his : ¬ verifyGateOk ans := fun h => hw2 h.2.1
        refine ⟨17, 17, t, by decide, by decide,
          Steps.of_eq (((hst0.trans hst1).trans hst2).trans hstF) rfl rfl,
          htpc.trans (congrArg (· &&& ~~~1#64) (hregs3 .x1 (by decide))),
          by simp [htx10, his],
          hregs3.trans hrf (by decide) (by decide),
          fun a => (hmf a).trans (hmem3 a)⟩
    · have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 19) := by
        simp only [s2, SymState.toState_pc, compactBchSym1.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hw1,
          hultP, hp, decide_false, Bool.not_false, ↓reduceIte]
        have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 5)) 0x38#64
        rwa [show BitVec.ofNat 64 (4 * 5) + 0x38#64 = BitVec.ofNat 64 (4 * 19) by decide] at hrel
      obtain ⟨t, hstF, htpc, htx10, hrf, hmf⟩ := compactBch_fail_finish hcode hsubFail hretFail_code s2 hs2_pc
      have his : ¬ verifyGateOk ans := fun h => hp h.2.2.2
      refine ⟨10, 10, t, by decide, by decide,
        Steps.of_eq ((hst0.trans hst1).trans hstF) rfl rfl,
        htpc.trans (congrArg (· &&& ~~~1#64) (hregs2 .x1 (by decide))),
        by simp [htx10, his],
        hregs2.trans hrf (by decide) (by decide),
        fun a => (hmf a).trans (hmem2 a)⟩
  · have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 19) := by
      simp only [s1, SymState.toState_pc, compactBchSym0.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hword0, hult0,
        hg, decide_false, Bool.not_false, ↓reduceIte]
      exact bv_reloc_pc0 base 0x4c#64
    obtain ⟨t, hstF, htpc, htx10, hrf, hmf⟩ := compactBch_fail_finish hcode hsubFail hretFail_code s1 hs1_pc
    have his : ¬ verifyGateOk ans := fun h => hg h.1
    refine ⟨7, 7, t, by decide, by decide,
      Steps.of_eq (hst0.trans hstF) rfl rfl,
      htpc.trans (congrArg (· &&& ~~~1#64) (hregs1 .x1 (by decide))),
      by simp [htx10, his],
      hregs1.trans hrf (by decide) (by decide),
      fun a => (hmf a).trans (hmem1 a)⟩

/-! ============================================================================
    SECTION 4: `bgs_extract_ranks` and the D180 gamma-table lookup
    ============================================================================ -/

/-- Exact set of registers clobbered by `bgs_extract_ranks`. -/
def bgsExtractRanksClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x28, .x29, .x30, .x31]

/-- Memory range written by `bgs_extract_ranks`: `ADDR_RANKS[0..16)` (`[0x1330, 0x1340)`). -/
def bgsExtractRanksMem : List (Nat × Nat) := [(0x1330, 0x1340)]

private def berBlkInit0 : List (BitVec 32) := (bgsExtractRanksCode.drop 0).take 18
private def berBlkL0A   : List (BitVec 32) := (bgsExtractRanksCode.drop 18).take 3
private def berBlkL0B   : List (BitVec 32) := (bgsExtractRanksCode.drop 22).take 3
private def berBlkMid   : List (BitVec 32) := (bgsExtractRanksCode.drop 25).take 11
private def berBlkL1A   : List (BitVec 32) := (bgsExtractRanksCode.drop 36).take 3
private def berBlkL1B   : List (BitVec 32) := (bgsExtractRanksCode.drop 40).take 3

shrincs_block berSymInit0 := symRun {} berBlkInit0 0x1000#64 20
shrincs_block berSymL0A   := symRun {} berBlkL0A 0x1000#64 6
shrincs_block berSymL0B   := symRun {} berBlkL0B 0x1000#64 6
shrincs_block berSymMid   := symRun {} berBlkMid 0x1000#64 14
shrincs_block berSymL1A   := symRun {} berBlkL1A 0x1000#64 6
shrincs_block berSymL1B   := symRun {} berBlkL1B 0x1000#64 6

private theorem berIndepInit0 : allPcIndep berBlkInit0 = true := rfl
private theorem berIndepL0A   : allPcIndep berBlkL0A = true := rfl
private theorem berIndepL0B   : allPcIndep berBlkL0B = true := rfl
private theorem berIndepMid   : allPcIndep berBlkMid = true := rfl
private theorem berIndepL1A   : allPcIndep berBlkL1A = true := rfl
private theorem berIndepL1B   : allPcIndep berBlkL1B = true := rfl

private theorem berPresInit0 : regFilePreserved [.x5, .x6, .x7, .x10, .x28, .x29, .x30] berSymInit0.res.st.regs = true := rfl
private theorem berPresL0A   : regFilePreserved [.x11, .x31] berSymL0A.res.st.regs = true := rfl
private theorem berPresL0B   : regFilePreserved [.x7, .x29] berSymL0B.res.st.regs = true := rfl
private theorem berPresMid   : regFilePreserved [.x7, .x28, .x30] berSymMid.res.st.regs = true := rfl
private theorem berPresL1A   : regFilePreserved [.x11, .x31] berSymL1A.res.st.regs = true := rfl
private theorem berPresL1B   : regFilePreserved [.x7, .x29] berSymL1B.res.st.regs = true := rfl

private theorem berMemNilInit0 : berSymInit0.res.st.mem = [] := rfl
private theorem berMemNilL0A   : berSymL0A.res.st.mem = [] := rfl
private theorem berMemNilL0B   : berSymL0B.res.st.mem = [] := rfl
private theorem berMemNilMid   : berSymMid.res.st.mem = [] := rfl
private theorem berMemNilL1A   : berSymL1A.res.st.mem = [] := rfl
private theorem berMemNilL1B   : berSymL1B.res.st.mem = [] := rfl

private theorem decode_sh_x11_x31_0 : decodeInstruction 0x01f59023#32 = some (.base (.SH .x11 .x31 0#12)) := rfl

private theorem setHalfword_ranks_mem (s : MachineState) {idx : Nat} (hidx : idx < 8) (h : BitVec 16) :
    MemEqOutside bgsExtractRanksMem s (s.setHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx)) h) := by
  apply setHalfword_memEqOutside
  intro addr haddr heq
  have h1 := haddr (0x1330, 0x1340) (by simp [bgsExtractRanksMem])
  rw [heq, alignToDword_toNat, show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega)] at h1
  omega

private theorem bgs_n4_word : (820473236361216#64 : Word) = BitVec.ofNat 64 BGS_N4 := by decide
private theorem bgs_np_word : (5352#64 : Word) = BitVec.ofNat 64 BGS_NP := by decide

/-- Generic 4-iteration base-`BGS_NP` rank extraction loop (used identically for loops 0 and 1). -/
private theorem ber_radix_loop {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code)
    (loopOff : Nat) (hloop : loopOff < 100) (hsh_code : code[loopOff + 3]? = some 0x01f59023#32)
    (hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * loopOff)) berBlkL0A)
    (hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * (loopOff + 4))) berBlkL0B)
    (idxBase v : Nat) (hv : v < BGS_N4) (hidxBase : idxBase + 4 ≤ 8) :
    ∀ (rem k : Nat) (s : MachineState),
      k + rem = 4 → 1 ≤ rem →
      s.pc = base + BitVec.ofNat 64 (4 * loopOff) →
      s.getReg .x6 = ADDR_RANKS →
      s.getReg .x7 = BitVec.ofNat 64 (v / BGS_NP ^ k) →
      s.getReg .x10 = BitVec.ofNat 64 BGS_NP →
      s.getReg .x29 = BitVec.ofNat 64 (idxBase + k) →
      s.getReg .x30 = BitVec.ofNat 64 (idxBase + 4) →
      ∃ t : MachineState,
        Steps image s (7 * rem) (13 * rem) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * (loopOff + 7)) ∧
        t.getReg .x29 = BitVec.ofNat 64 (idxBase + 4) ∧
        (∀ j < rem,
          (t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * (idxBase + k + j)))).toNat =
            (v / BGS_NP ^ (k + j)) % BGS_NP) ∧
        (∀ idx < idxBase + k,
          t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx)) =
            s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx))) ∧
        RegsPreserved [.x7, .x11, .x29, .x31] s t ∧
        MemEqOutside bgsExtractRanksMem s t := by
  intro rem
  induction rem with
  | zero => intro k s _ hpos; omega
  | succ rem ih =>
    intro k s hkr _ hpc hx6 hx7 hx10 hx29 hx30
    have hv64 : v < 2 ^ 64 := lt_trans hv (by decide)
    have hvk64 : v / BGS_NP ^ k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hv64
    -- 1. berBlkL0A (3 steps, 6 cyc): x31 = (v / NP^k) % NP, x11 = ADDR_RANKS + 2*(idxBase+k)
    have hstA := symRun_reloc berSymL0A berIndepL0A hsubA s hpc trivial
    set s1 := berSymL0A.res.st.toState s
      (berSymL0A.res.pc.eval s + (base + BitVec.ofNat 64 (4 * loopOff) - 0x1000#64))
    have hregs1 : RegsPreserved [.x11, .x31] s s1 := SymState.regsPreserved berPresL0A s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil berMemNilL0A s _
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * (loopOff + 3)) := by
      simp only [s1, SymState.toState_pc, berSymL0A.res, E.eval, BinOp.eval, CmpOp.eval]
      have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * loopOff)) 0xc#64
      have hadd : BitVec.ofNat 64 (4 * loopOff) + 0xc#64 = BitVec.ofNat 64 (4 * (loopOff + 3)) := by
        rw [show (0xc#64 : Word) = BitVec.ofNat 64 12 by rfl, bv_ofNat_add,
            show 4 * loopOff + 12 = 4 * (loopOff + 3) by omega]
      rwa [hadd] at hrel
    have hs1_x31 : s1.getReg .x31 = BitVec.ofNat 64 ((v / BGS_NP ^ k) % BGS_NP) := by
      simp only [s1, SymState.toState_getReg, berSymL0A.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hx7, hx10]
      exact rv64_remu_ofNat _ _ hvk64 bgsNP_pos (by decide)
    have hs1_x11 : s1.getReg .x11 = ADDR_RANKS + BitVec.ofNat 64 (2 * (idxBase + k)) := by
      simp only [s1, SymState.toState_getReg, berSymL0A.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hx6, hx29]
      rw [bv_ofNat_shl1_eq (by omega)]
    -- 2. sh x31, 0(x11) (1 step, 1 cyc)
    have hfetch_sh : fetch image s1 = some (.base (.SH .x11 .x31 0#12)) := by
      rw [CodeAt.fetch_at hcode (loopOff + 3) 0x01f59023#32 hsh_code s1 hs1_pc, decode_sh_x11_x31_0]
    have hvalid_sh : accessValid (s1.getReg .x11 + signExtend12 0#12) 2 = true := by
      rw [hs1_x11, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact accessValid_ranks_hw (by omega)
    have hstSh := Steps.of_sh hfetch_sh hvalid_sh
    set s2 := (s1.setHalfword (s1.getReg .x11 + signExtend12 0#12) ((s1.getReg .x31).truncate 16)).setPC
      (s1.pc + 4#64)
    have hregs2 : RegsPreserved [.x11, .x31] s s2 :=
      hregs1.trans ((setHalfword_regsPreserved [] s1 _ _).trans (setPC_regsPreserved [] _ _)
        (fun _ h => h) (by simp)) (fun _ h => h) (by simp)
    have hmem2_out : MemEqOutside bgsExtractRanksMem s s2 := fun a ha => by
      have h1 := setHalfword_ranks_mem s1 (idx := idxBase + k) (by omega) ((s1.getReg .x31).truncate 16) a ha
      simp only [s2, MachineState.getMem_setPC, hs1_x11, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact h1.trans (hmem1 a)
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * (loopOff + 4)) := by
      simp only [s2, pc_setPC, hs1_pc]
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add,
          show 4 * (loopOff + 3) + 4 = 4 * (loopOff + 4) by omega]
    have hs2_hw_eq : (s2.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * (idxBase + k)))).toNat =
        (v / BGS_NP ^ k) % BGS_NP := by
      simp only [s2, getHalfword_setPC, hs1_x11, hs1_x31,
        show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [getHalfword_setHalfword_eq, bv_truncate16_ofNat_toNat
        (lt_trans (Nat.mod_lt _ bgsNP_pos) (by decide))]
    have hs2_hw_ne : ∀ idx < 8, idx ≠ idxBase + k →
        s2.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx)) =
          s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx)) := by
      intro idx hidx hne
      simp only [s2, getHalfword_setPC, hs1_x11, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [getHalfword_setHalfword_ne _ _ _ _
        (by rw [show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
        (by rw [show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
        (ranks_addr_ne hidx (by omega) hne)]
      unfold MachineState.getHalfword; rw [hmem1]
    -- 3. berBlkL0B (3 steps, 6 cyc): x7 := x7 / NP, x29 := x29 + 1, blt x29, x30, loop
    have hstB := symRun_reloc berSymL0B berIndepL0B hsubB s2 hs2_pc trivial
    set s3 := berSymL0B.res.st.toState s2
      (berSymL0B.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * (loopOff + 4)) - 0x1000#64))
    have hregs3 : RegsPreserved [.x7, .x11, .x29, .x31] s s3 :=
      hregs2.trans (SymState.regsPreserved berPresL0B s2 _) (by decide) (by decide)
    have hmem3_eq : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil berMemNilL0B s2 _
    have hmem3_out : MemEqOutside bgsExtractRanksMem s s3 := fun a ha => (hmem3_eq a).trans (hmem2_out a ha)
    have hs2_x7 : s2.getReg .x7 = BitVec.ofNat 64 (v / BGS_NP ^ k) := (hregs2 .x7 (by decide)).trans hx7
    have hs2_x10 : s2.getReg .x10 = BitVec.ofNat 64 BGS_NP := (hregs2 .x10 (by decide)).trans hx10
    have hs2_x29 : s2.getReg .x29 = BitVec.ofNat 64 (idxBase + k) := (hregs2 .x29 (by decide)).trans hx29
    have hs2_x30 : s2.getReg .x30 = BitVec.ofNat 64 (idxBase + 4) := (hregs2 .x30 (by decide)).trans hx30
    have hs3_x7 : s3.getReg .x7 = BitVec.ofNat 64 (v / BGS_NP ^ (k + 1)) := by
      simp only [s3, SymState.toState_getReg, berSymL0B.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs2_x7, hs2_x10]
      rw [rv64_divu_ofNat _ _ hvk64 bgsNP_pos (by decide), Nat.div_div_eq_div_mul, ← pow_succ]
    have hk_add : BitVec.ofNat 64 (idxBase + k) + 1#64 = BitVec.ofNat 64 (idxBase + (k + 1)) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add, show idxBase + k + 1 = idxBase + (k + 1) by omega]
    have hs3_x29 : s3.getReg .x29 = BitVec.ofNat 64 (idxBase + (k + 1)) := by
      simp only [s3, SymState.toState_getReg, berSymL0B.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs2_x29, hk_add]
    have hbr : BitVec.slt (BitVec.ofNat 64 (idxBase + (k + 1))) (BitVec.ofNat 64 (idxBase + 4)) =
        decide (idxBase + (k + 1) < idxBase + 4) := bv_ofNat_slt (by omega) (by omega)
    cases rem with
    | zero =>
      have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * (loopOff + 7)) := by
        simp only [s3, SymState.toState_pc, berSymL0B.res, E.eval, BinOp.eval, CmpOp.eval, hs2_x29, hs2_x30, hk_add, hbr,
          show ¬ (idxBase + (k + 1) < idxBase + 4) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * (loopOff + 4))) 0xc#64
        have hadd : BitVec.ofNat 64 (4 * (loopOff + 4)) + 0xc#64 = BitVec.ofNat 64 (4 * (loopOff + 7)) := by
          rw [show (0xc#64 : Word) = BitVec.ofNat 64 12 by rfl, bv_ofNat_add,
              show 4 * (loopOff + 4) + 12 = 4 * (loopOff + 7) by omega]
        rwa [hadd] at hrel
      refine ⟨s3, Steps.of_eq ((hstA.trans hstSh).trans hstB) rfl rfl, hs3_pc,
        by simpa [show idxBase + (k + 1) = idxBase + 4 by omega] using hs3_x29, ?_, ?_, hregs3, hmem3_out⟩
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0; simp only [Nat.add_zero]
        unfold MachineState.getHalfword; rw [hmem3_eq]; exact hs2_hw_eq
      · intro idx hidx
        unfold MachineState.getHalfword; rw [hmem3_eq]
        exact hs2_hw_ne idx (by omega) (by omega)
    | succ rem' =>
      have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * loopOff) := by
        simp only [s3, SymState.toState_pc, berSymL0B.res, E.eval, BinOp.eval, CmpOp.eval, hs2_x29, hs2_x30, hk_add, hbr,
          show idxBase + (k + 1) < idxBase + 4 by omega, decide_true, ↓reduceIte]
        have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * (loopOff + 4))) 0xfffffffffffffff0#64
        have hback : BitVec.ofNat 64 (4 * (loopOff + 4)) + 0xfffffffffffffff0#64 =
            BitVec.ofNat 64 (4 * loopOff) := by
          rw [show (0xfffffffffffffff0#64 : Word) = -BitVec.ofNat 64 16 by rfl, ← BitVec.sub_eq_add_neg]
          simpa [show 4 * (loopOff + 4) - 16 = 4 * loopOff by omega] using
            bv_ofNat_sub (a := 4 * (loopOff + 4)) (b := 16) (by omega) (by omega)
        simpa [hback] using hrel
      obtain ⟨t, hstTail, htpc, htx29, hthw, htprev, hrtail, hmtail⟩ :=
        ih (k + 1) s3 (by omega) (by omega) hs3_pc ((hregs3 .x6 (by decide)).trans hx6)
          hs3_x7 ((hregs3 .x10 (by decide)).trans hx10) hs3_x29 ((hregs3 .x30 (by decide)).trans hx30)
      refine ⟨t, Steps.of_eq (((hstA.trans hstSh).trans hstB).trans hstTail) (by simp only [berSymL0A.res, berSymL0B.res]; try omega) (by simp only [berSymL0A.res, berSymL0B.res]; try omega),
        htpc, htx29, ?_, ?_, hregs3.trans hrtail (fun _ h => h) (fun _ h => h), hmem3_out.trans hmtail⟩
      · intro j hj
        cases j with
        | zero =>
          simp only [Nat.add_zero]
          rw [htprev (idxBase + k) (by omega)]
          unfold MachineState.getHalfword; rw [hmem3_eq]; exact hs2_hw_eq
        | succ j' =>
          have h1 := hthw j' (by omega)
          rwa [show idxBase + (k + 1) + j' = idxBase + k + (j' + 1) by omega,
               show k + 1 + j' = k + (j' + 1) by omega] at h1
      · intro idx hidx
        rw [htprev idx (by omega)]
        unfold MachineState.getHalfword; rw [hmem3_eq]
        exact hs2_hw_ne idx (by omega) (by omega)

/-! ### D180 select-table lookup loop `ber_m` (words `45..53`): `RANKS[i] ← d180Sel RANKS[i]`, `i = 7 .. 0` -/

private theorem d180Sel_lt (k : Nat) : d180Sel k < 2 ^ 16 := by
  unfold d180Sel
  have h1 := (d180SelData.getD (2 * k) 0#8).isLt
  have h2 := (d180SelData.getD (2 * k + 1) 0#8).isLt
  omega

private def berBlkM1 : List (BitVec 32) := (bgsExtractRanksCode.drop 43).take 3
private def berBlkM2 : List (BitVec 32) := (bgsExtractRanksCode.drop 47).take 2
private def berBlkM3 : List (BitVec 32) := (bgsExtractRanksCode.drop 53).take 1
shrincs_block berSymM1 := symRun {} berBlkM1 0x1000#64 4
shrincs_block berSymM2 := symRun {} berBlkM2 0x1000#64 4
shrincs_block berSymM3 := symRun {} berBlkM3 0x1000#64 4

private theorem berIndepM1 : allPcIndep berBlkM1 = true := rfl
private theorem berIndepM2 : allPcIndep berBlkM2 = true := rfl
private theorem berIndepM3 : allPcIndep berBlkM3 = true := rfl
private theorem berPresM1 : regFilePreserved [.x11, .x29] berSymM1.res.st.regs = true := rfl
private theorem berPresM2 : regFilePreserved [.x7] berSymM2.res.st.regs = true := rfl
private theorem berPresM3 : regFilePreserved [] berSymM3.res.st.regs = true := rfl
private theorem berMemNilM1 : berSymM1.res.st.mem = [] := rfl
private theorem berMemNilM2 : berSymM2.res.st.mem = [] := rfl
private theorem berMemNilM3 : berSymM3.res.st.mem = [] := rfl

private theorem decode_lhu_x31_x11_0 : decodeInstruction 0x0005df83#32 = some (.base (.LHU .x31 .x11 0#12)) := rfl
private theorem decode_sh_x11_x7_0 : decodeInstruction 0x00759023#32 = some (.base (.SH .x11 .x7 0#12)) := rfl

private theorem jal_x5 {image : Image} {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x5 off))) :
    Steps image s 1 1 ((s.setReg .x5 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
  refine Steps.step hf ?_ (Steps.refl _)
  simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]

private abbrev selectLookupClob : List Reg := [.x5, .x11, .x29] ++ GammaSelect.Clob

def RANK_LOOKUP_MAX : Nat := 15 + gammaMaxGapCycles

def EXTRACT_STEPS : Nat := 86 + 8 * RANK_LOOKUP_MAX

def EXTRACT_CYCLES : Nat := 140 + 8 * RANK_LOOKUP_MAX

private theorem alignedReturn (base : Word) (hal : base.toNat % 4 = 0) :
    (base + 208#64) &&& ~~~1#64 = base + 208#64 := by
  let x := base + 208#64
  have ha : x.toNat % 2 = 0 := by
    change ((base + 208#64).toNat) % 2 = 0
    rw [BitVec.toNat_add]
    change ((base.toNat + 208) % 2 ^ 64) % 2 = 0
    omega
  have hb : x &&& 1#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    exact (Nat.and_two_pow_sub_one_eq_mod x.toNat 1).trans ha
  change x &&& ~~~1#64 = x
  calc
    x &&& ~~~1#64 = (x &&& ~~~1#64) ||| (x &&& 1#64) := by rw [hb, BitVec.or_zero]
    _ = x := by rw [← BitVec.and_or_distrib_left, BitVec.not_or_self, BitVec.and_allOnes]

private theorem gammaBlockOffset (k : Nat) (hk : k < 5352) :
    (BitVec.ofNat 64 k >>> 7) <<< 2 = BitVec.ofNat 64 (4 * (k / 128)) := by
  have shift : BitVec.ofNat 64 k >>> 7 = BitVec.ofNat 64 (k / 128) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      bv_ofNat_toNat_of_lt (by omega : k < 2 ^ 64),
      bv_ofNat_toNat_of_lt (by omega : k / 128 < 2 ^ 64)]
  rw [shift, bv_ofNat_shl]
  congr 1
  omega

private theorem rankSlotAddress {image : Image} {base : Word}
    (hsubM1 : CodeAt image (base + BitVec.ofNat 64 (4 * 43)) berBlkM1)
    (n : Nat) (s : MachineState) (hn : n < 8)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 43))
    (hx6 : s.getReg .x6 = ADDR_RANKS) (hx29 : s.getReg .x29 = BitVec.ofNat 64 (n + 1)) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = base + BitVec.ofNat 64 (4 * 46) ∧
      t.getReg .x11 = ADDR_RANKS + BitVec.ofNat 64 (2 * n) ∧
      t.getReg .x29 = BitVec.ofNat 64 n ∧ RegsPreserved [.x11, .x29] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  -- 1. M1 (3 steps): x29 := n, x11 := ADDR_RANKS + 2n
  have hst1 := symRun_reloc berSymM1 berIndepM1 hsubM1 s hpc trivial
  set s1 := berSymM1.res.st.toState s (berSymM1.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 43) - 0x1000#64))
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil berMemNilM1 s s1.pc
  have hregs1 : RegsPreserved [.x11, .x29] s s1 := SymState.regsPreserved berPresM1 s s1.pc
  have hdec : BitVec.ofNat 64 (n + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 n := bv_ofNat_add_neg1 (by omega)
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 46) := by
    simp only [s1, SymState.toState_pc, berSymM1.res, E.eval]
    have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 43)) 0xc#64
    rwa [show BitVec.ofNat 64 (4 * 43) + 0xc#64 = BitVec.ofNat 64 (4 * 46) by decide] at hrel
  have hs1_x29 : s1.getReg .x29 = BitVec.ofNat 64 n := by
    simp only [s1, SymState.toState_getReg, berSymM1.res, RegFile.get, E.eval, BinOp.eval, hx29, hdec]
  have hs1_x11 : s1.getReg .x11 = ADDR_RANKS + BitVec.ofNat 64 (2 * n) := by
    simp only [s1, SymState.toState_getReg, berSymM1.res, RegFile.get, E.eval, BinOp.eval, hx6, hx29, hdec]
    rw [show (1#64 : Word).toNat % 64 = 1 from rfl, bv_ofNat_shl n 1]
    congr 2; omega
  have hs : Steps image s 3 3 s1 := hst1
  exact ⟨s1, hs, hs1_pc, hs1_x11, hs1_x29, hregs1, hmem1⟩

private theorem rankSlotLoad {image : Image} {base : Word} {call : BitVec 32}
    (hcode : CodeAt image base (bgsExtractRanksCodeFor call))
    (n k : Nat) (s1 : MachineState) (hn : n < 8) (hk : k < 5352)
    (hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 46))
    (hs1_x11 : s1.getReg .x11 = ADDR_RANKS + BitVec.ofNat 64 (2 * n))
    (hw : (s1.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * n))).toNat = k) :
    ∃ t, Steps image s1 1 1 t ∧ t.pc = base + BitVec.ofNat 64 (4 * 47) ∧
      t.getReg .x31 = BitVec.ofNat 64 k ∧ RegsPreserved [.x31] s1 t ∧
      (∀ a, t.getMem a = s1.getMem a) := by
  have hlhu1_code : (bgsExtractRanksCodeFor call)[46]? = some 0x0005df83#32 := rfl
  -- 2. lhu x31, 0(x11) (1 step): x31 := k
  have hf_lhu : fetch image s1 = some (.base (.LHU .x31 .x11 0#12)) := by
    rw [CodeAt.fetch_at hcode 46 _ hlhu1_code s1 hs1_pc, decode_lhu_x31_x11_0]
  have haddr1 : s1.getReg .x11 + signExtend12 0#12 = ADDR_RANKS + BitVec.ofNat 64 (2 * n) := by
    rw [hs1_x11, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
  have hst2 := Steps.of_lhu hf_lhu (by rw [haddr1]; exact accessValid_ranks_hw (by omega))
  set s2 := (s1.setReg .x31 ((s1.getHalfword (s1.getReg .x11 + signExtend12 0#12)).zeroExtend 64)).setPC (s1.pc + 4#64)
  have hmem2 : ∀ a, s2.getMem a = s1.getMem a := fun _ => rfl
  have hregs2 : RegsPreserved [.x31] s1 s2 := by
    intro r hr
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x31 r _
        (Ne.symm (by simpa using hr))]
  have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 47) := by
    change s1.pc + 4#64 = _; rw [hs1_pc, BitVec.add_assoc]; rfl
  have hs2_x31 : s2.getReg .x31 = BitVec.ofNat 64 (k) := by
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr1]
    apply BitVec.eq_of_toNat_eq
    rw [bv_zeroExtend16_toNat, bv_ofNat_toNat_of_lt (by omega)]
    exact hw
  exact ⟨s2, hst2, hs2_pc, hs2_x31, hregs2, hmem2⟩

private theorem rankSlotShift {image : Image} {base : Word}
    (hsubM2 : CodeAt image (base + BitVec.ofNat 64 (4 * 47)) berBlkM2)
    (k : Nat) (s2 : MachineState) (hk : k < 5352)
    (hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 47))
    (hs2_x31 : s2.getReg .x31 = BitVec.ofNat 64 k) :
    ∃ t, Steps image s2 2 2 t ∧ t.pc = base + BitVec.ofNat 64 (4 * 49) ∧
      t.getReg .x7 = BitVec.ofNat 64 (4 * (k / 128)) ∧ RegsPreserved [.x7] s2 t ∧
      (∀ a, t.getMem a = s2.getMem a) := by
  -- 3. M2 computes the byte offset of the anchor.
  have hst3 := symRun_reloc berSymM2 berIndepM2 hsubM2 s2 hs2_pc trivial
  set s3 := berSymM2.res.st.toState s2 (berSymM2.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 47) - 0x1000#64))
  have hmem3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil berMemNilM2 s2 s3.pc
  have hshiftRegs : RegsPreserved [.x7] s2 s3 := SymState.regsPreserved berPresM2 s2 s3.pc
  have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 49) := by
    simp only [s3, SymState.toState_pc, berSymM2.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 47)) 0x8#64
  have hs3_x7 : s3.getReg .x7 = BitVec.ofNat 64 (4 * (k / 128)) := by
    simp only [s3, SymState.toState_getReg, berSymM2.res, RegFile.get, E.eval, BinOp.eval, hs2_x31]
    exact gammaBlockOffset k hk
  have hs : Steps image s2 2 2 s3 := hst3
  exact ⟨s3, hs, hs3_pc, hs3_x7, hshiftRegs, hmem3⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private theorem loadRankIndex {image : Image} {base : Word} {call : BitVec 32}
    (hcode : CodeAt image base (bgsExtractRanksCodeFor call))
    (hsubM1 : CodeAt image (base + BitVec.ofNat 64 (4 * 43)) berBlkM1)
    (hsubM2 : CodeAt image (base + BitVec.ofNat 64 (4 * 47)) berBlkM2)
    (n k : Nat) (s : MachineState) (hn : n < 8) (hk : k < 5352)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 43))
    (hx6 : s.getReg .x6 = ADDR_RANKS) (hx29 : s.getReg .x29 = BitVec.ofNat 64 (n + 1))
    (hw : (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * n))).toNat = k) :
    ∃ t, Steps image s 6 6 t ∧ t.pc = base + BitVec.ofNat 64 (4 * 49) ∧
      t.getReg .x7 = BitVec.ofNat 64 (4 * (k / 128)) ∧ t.getReg .x31 = BitVec.ofNat 64 k ∧
      t.getReg .x11 = ADDR_RANKS + BitVec.ofNat 64 (2 * n) ∧
      t.getReg .x29 = BitVec.ofNat 64 n ∧ RegsPreserved selectLookupClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨u, run1, pc1, hu11, hu29, hregs1, hmem1⟩ := rankSlotAddress hsubM1 n s hn hpc hx6 hx29
  have hu : (u.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * n))).toNat = k := by
    unfold MachineState.getHalfword at hw ⊢
    rw [hmem1]
    exact hw
  obtain ⟨v, run2, pc2, hv31, hregs2, hmem2⟩ := rankSlotLoad hcode n k u hn hk pc1 hu11 hu
  obtain ⟨t, run3, pc3, ht7, hregs3, hmem3⟩ := rankSlotShift hsubM2 k v hk pc2 hv31
  have hregs12 : RegsPreserved [.x11, .x29, .x31] s v := hregs1.trans hregs2 (by decide) (by decide)
  have ht11 := (hregs3 .x11 (by decide)).trans ((hregs2 .x11 (by decide)).trans hu11)
  have ht29 := (hregs3 .x29 (by decide)).trans ((hregs2 .x29 (by decide)).trans hu29)
  have ht31 := (hregs3 .x31 (by decide)).trans hv31
  exact ⟨t, (run1.trans run2).trans run3, pc3, ht7, ht31, ht11, ht29,
    hregs12.trans hregs3 (by decide) (by decide), fun a => (hmem3 a).trans ((hmem2 a).trans (hmem1 a))⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private theorem callSelect {image : Image} {base gammaBase : Word} {call : BitVec 32} {off : BitVec 21}
    (hcode : CodeAt image base (bgsExtractRanksCodeFor call))
    (hcall : decodeInstruction call = some (.base (.JAL .x5 off)))
    (hdest : base + BitVec.ofNat 64 (4 * 51) + signExtend21 off = GammaSelect.offset gammaBase 2)
    (hgamma : CodeAt image (GammaSelect.offset gammaBase 2) (gammaSelectCode.drop 2))
    (hsubAnchor : CodeAt image (base + BitVec.ofNat 64 (4 * 49)) (gammaSelectCode.take 2))
    (k : Nat) (s3 : MachineState) (hk : k < 5352)
    (hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 49))
    (hs3_x7 : s3.getReg .x7 = BitVec.ofNat 64 (4 * (k / 128)))
    (hs3_x31 : s3.getReg .x31 = BitVec.ofNat 64 k)
    (hsp : s3.getReg .x2 = SEL_BASE) (hsel : SelTableAt s3) :
    ∃ (s4 : MachineState) (cost : Nat), Steps image s3 (3 + cost) (3 + cost) s4 ∧
      cost ≤ 4 + gammaMaxGapCycles ∧ s4.pc = base + BitVec.ofNat 64 (4 * 52) ∧
      s4.getReg .x7 = BitVec.ofNat 64 (d180Sel k) ∧ s4.getReg .x11 = s3.getReg .x11 ∧
      s4.getReg .x29 = s3.getReg .x29 ∧ RegsPreserved selectLookupClob s3 s4 ∧
      (∀ a, s4.getMem a = s3.getMem a) := by
  have hcall_code : (bgsExtractRanksCodeFor call)[51]? = some call := rfl
  obtain ⟨sa, hstA, hpcA', hblockA, hposA, hregsA, hmemA⟩ :=
    GammaSelect.prepareAnchor hsubAnchor k hk hs3_pc hs3_x7 hsp hsel
  have hpcA : sa.pc = base + BitVec.ofNat 64 (4 * 51) := by
    rw [hpcA']
    exact GammaSelect.offset_add base 49 2
  have hf_call : fetch image sa = some (.base (.JAL .x5 off)) := by
    rw [CodeAt.fetch_at hcode 51 _ hcall_code sa hpcA, hcall]
  have hstJ := jal_x5 hf_call
  set sj := (sa.setReg .x5 (sa.pc + 4#64)).setPC (sa.pc + signExtend21 off)
  have hpcJ : sj.pc = GammaSelect.offset gammaBase 2 := by
    change sa.pc + signExtend21 off = _
    rw [hpcA, hdest]
  have hregsJ' : RegsPreserved selectLookupClob sa sj :=
    (setReg_regsPreserved (clob := selectLookupClob) (by decide) sa _).trans
      (setPC_regsPreserved [] _ _) (fun _ x => x) (by simp)
  have hregsJ : RegsPreserved selectLookupClob s3 sj :=
    hregsA.trans hregsJ' (by decide) (fun _ x => x)
  have hmemJ : ∀ a, sj.getMem a = s3.getMem a := hmemA
  have hselJ := hsel.of_getMem_eq fun a _ => hmemJ a
  obtain ⟨s4, cost, hst4, hcost4, hpc4, hrank4, hregs4', hmem4'⟩ :=
    GammaSelect.selectRun hgamma k hk hpcJ
      ((show sj.getReg .x7 = sa.getReg .x7 from rfl).trans hblockA)
      ((show sj.getReg .x28 = sa.getReg .x28 from rfl).trans hposA)
      ((show sj.getReg .x31 = sa.getReg .x31 from rfl).trans ((hregsA .x31 (by decide)).trans hs3_x31))
      ((hregsJ .x2 (by decide)).trans hsp) hselJ
  have hregs4 : RegsPreserved selectLookupClob s3 s4 :=
    hregsJ.trans hregs4' (fun _ x => x) (by decide)
  have hmem4 : ∀ a, s4.getMem a = s3.getMem a := fun a => (hmem4' a).trans (hmemJ a)
  have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 52) := by
    rw [hpc4]
    have hlink : sj.getReg .x5 = sa.pc + 4#64 := rfl
    rw [hlink, hpcA, BitVec.add_assoc]
    exact alignedReturn base hcode.2.1
  have hs4_x7 : s4.getReg .x7 = BitVec.ofNat 64 (d180Sel k) := by
    apply BitVec.eq_of_toNat_eq
    rw [hrank4, bv_ofNat_toNat_of_lt (lt_trans (d180Sel_lt _) (by decide))]
  have hs : Steps image s3 (3 + cost) (3 + cost) s4 := (hstA.trans hstJ).trans hst4
  have hi : s4.getReg .x11 = s3.getReg .x11 :=
    (hregs4' .x11 (by decide)).trans
      ((show sj.getReg .x11 = sa.getReg .x11 from rfl).trans (hregsA .x11 (by decide)))
  have hn : s4.getReg .x29 = s3.getReg .x29 :=
    (hregs4' .x29 (by decide)).trans
      ((show sj.getReg .x29 = sa.getReg .x29 from rfl).trans (hregsA .x29 (by decide)))
  exact ⟨s4, cost, hs, hcost4, hs4_pc, hs4_x7, hi, hn, hregs4, hmem4⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private theorem storeSelectedRank {image : Image} {base : Word} {call : BitVec 32}
    (hcode : CodeAt image base (bgsExtractRanksCodeFor call))
    (hsubM3 : CodeAt image (base + BitVec.ofNat 64 (4 * 53)) berBlkM3)
    (n k : Nat) (s4 : MachineState) (hn : n < 8)
    (hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 52))
    (hs4_x7 : s4.getReg .x7 = BitVec.ofNat 64 (d180Sel k))
    (hs4_x11 : s4.getReg .x11 = ADDR_RANKS + BitVec.ofNat 64 (2 * n))
    (hs4_x29 : s4.getReg .x29 = BitVec.ofNat 64 n) :
    ∃ t, Steps image s4 2 2 t ∧
      t.pc = (if n = 0 then base + BitVec.ofNat 64 (4 * 54) else base + BitVec.ofNat 64 (4 * 43)) ∧
      t.getReg .x29 = BitVec.ofNat 64 n ∧
      (∀ i < 8, (t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat =
        if i = n then d180Sel k else (s4.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat) ∧
      RegsPreserved [] s4 t ∧ MemEqOutside bgsExtractRanksMem s4 t := by
  have hsh_code : (bgsExtractRanksCodeFor call)[52]? = some 0x00759023#32 := rfl
  -- 5. Store the selected rank in its original slot.
  have hf_sh : fetch image s4 = some (.base (.SH .x11 .x7 0#12)) := by
    rw [CodeAt.fetch_at hcode 52 _ hsh_code s4 hs4_pc, decode_sh_x11_x7_0]
  have haddr4 : s4.getReg .x11 + signExtend12 0#12 = ADDR_RANKS + BitVec.ofNat 64 (2 * n) := by
    rw [hs4_x11, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
  have hst5 := Steps.of_sh hf_sh (by rw [haddr4]; exact accessValid_ranks_hw (by omega))
  set s5 := (s4.setHalfword (s4.getReg .x11 + signExtend12 0#12) ((s4.getReg .x7).truncate 16)).setPC
    (s4.pc + 4#64)
  have hregs5 : RegsPreserved [] s4 s5 :=
    (setHalfword_regsPreserved [] s4 (s4.getReg .x11 + signExtend12 0#12)
      ((s4.getReg .x7).truncate 16)).trans (setPC_regsPreserved [] _ _) (by simp) (by simp)
  have hmem5 : MemEqOutside bgsExtractRanksMem s4 s5 := fun a ha => by
    simp only [s5, MachineState.getMem_setPC, haddr4]
    exact setHalfword_ranks_mem s4 (idx := n) hn ((s4.getReg .x7).truncate 16) a ha
  have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 53) := by
    change s4.pc + 4#64 = _; rw [hs4_pc, BitVec.add_assoc]; rfl
  have hs5_hw : ∀ i < 8, (s5.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat =
      if i = n then d180Sel k else (s4.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat := by
    intro i hi
    simp only [s5, getHalfword_setPC, haddr4]
    by_cases hin : i = n
    · subst hin
      rw [if_pos rfl, getHalfword_setHalfword_eq, hs4_x7, bv_truncate16_ofNat_toNat (d180Sel_lt _)]
    · rw [if_neg hin, getHalfword_setHalfword_ne _ _ _ _
        (by rw [show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
        (by rw [show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
        (ranks_addr_ne hi (by omega) hin)]
  have hs5_x29 : s5.getReg .x29 = BitVec.ofNat 64 n := by
    have := (setHalfword_regsPreserved [] s4 (s4.getReg .x11 + signExtend12 0#12)
      ((s4.getReg .x7).truncate 16)) .x29 (by simp)
    simp only [s5, MachineState.getReg_setPC]; rw [this, hs4_x29]
  -- 6. M3 (1 step): bnez x29, ber_m
  have hst6 : Steps image s5 1 1 _ := symRun_reloc berSymM3 berIndepM3 hsubM3 s5 hs5_pc trivial
  set s6 := berSymM3.res.st.toState s5 (berSymM3.res.pc.eval s5 + (base + BitVec.ofNat 64 (4 * 53) - 0x1000#64))
  have hmem6_eq : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil berMemNilM3 s5 _
  have hbranchRegs : RegsPreserved [] s5 s6 := SymState.regsPreserved berPresM3 s5 _
  have hregs6 : RegsPreserved [] s4 s6 :=
    hregs5.trans hbranchRegs (fun _ h => h) (by simp)
  have hmem6 : MemEqOutside bgsExtractRanksMem s4 s6 := fun a ha => (hmem6_eq a).trans (hmem5 a ha)
  have hs6_hw : ∀ i < 8, (s6.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat =
      if i = n then d180Sel k else (s4.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat := by
    intro i hi; unfold MachineState.getHalfword; rw [hmem6_eq]; exact hs5_hw i hi
  have hs6_x29 : s6.getReg .x29 = BitVec.ofNat 64 n :=
    (hbranchRegs .x29 (by simp)).trans hs5_x29
  have hpc6 : s6.pc = (if n = 0 then base + BitVec.ofNat 64 (4 * 54) else base + BitVec.ofNat 64 (4 * 43)) := by
    by_cases hz : n = 0
    · have hzero : (BitVec.ofNat 64 n != 0#64) = false := by rw [hz] <;> decide
      simp only [s6, SymState.toState_pc, berSymM3.res, E.eval, BinOp.eval, CmpOp.eval, hs5_x29, hzero, hz, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 53)) 0x4#64
    · have hne0 : (BitVec.ofNat 64 n != 0#64) = true := by
        rw [bne_iff_ne]; intro h
        have hh := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega)] at hh
        exact hz hh
      simp only [s6, SymState.toState_pc, berSymM3.res, E.eval, BinOp.eval, CmpOp.eval, hs5_x29, hz, hne0, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 53)) 0xffffffffffffffd8#64
  have hstep6 : Steps image s5 1 1 s6 := hst6
  have hrun : Steps image s4 2 2 s6 := hst5.trans hstep6
  exact ⟨s6, hrun, hpc6, hs6_x29, hs6_hw, hregs6, hmem6⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private theorem ber_m_one {image : Image} {base gammaBase : Word} {call : BitVec 32} {off : BitVec 21}
    (hcode : CodeAt image base (bgsExtractRanksCodeFor call))
    (hcall : decodeInstruction call = some (.base (.JAL .x5 off)))
    (hdest : base + BitVec.ofNat 64 (4 * 51) + signExtend21 off = GammaSelect.offset gammaBase 2)
    (hgamma : CodeAt image (GammaSelect.offset gammaBase 2) (gammaSelectCode.drop 2))
    (hsubM1 : CodeAt image (base + BitVec.ofNat 64 (4 * 43)) berBlkM1)
    (hsubM2 : CodeAt image (base + BitVec.ofNat 64 (4 * 47)) berBlkM2)
    (hsubAnchor : CodeAt image (base + BitVec.ofNat 64 (4 * 49)) (gammaSelectCode.take 2))
    (hsubM3 : CodeAt image (base + BitVec.ofNat 64 (4 * 53)) berBlkM3)
    (rk : Nat → Nat) (hrk : ∀ i < 8, rk i < BGS_NP)
    (n : Nat) (s : MachineState) (hn : n < 8)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 43))
    (hx6 : s.getReg .x6 = ADDR_RANKS) (hsp : s.getReg .x2 = SEL_BASE)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (n + 1))
    (hlo : ∀ i < n + 1, (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat = rk i)
    (hsel : SelTableAt s) :
    ∃ (t : MachineState) (cost : Nat),
      Steps image s cost cost t ∧ cost ≤ RANK_LOOKUP_MAX ∧
      t.pc = (if n = 0 then base + BitVec.ofNat 64 (4 * 54) else base + BitVec.ofNat 64 (4 * 43)) ∧
      t.getReg .x29 = BitVec.ofNat 64 n ∧
      (∀ i < 8, (t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat =
        if i = n then d180Sel (rk n) else (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat) ∧
      RegsPreserved selectLookupClob s t ∧ MemEqOutside bgsExtractRanksMem s t := by
  have hk : rk n < 5352 := hrk n hn
  obtain ⟨u, hstart, hpcu, hu7, hu31, hu11, hu29, hureg, humem⟩ :=
    loadRankIndex hcode hsubM1 hsubM2 n (rk n) s hn hk hpc hx6 hx29 (hlo n (by omega))
  obtain ⟨v, cost, hmiddle, hcost, hpcv, hv7, hv11, hv29, hvreg, hvmem⟩ :=
    callSelect hcode hcall hdest hgamma hsubAnchor (rk n) u hk hpcu hu7 hu31
      ((hureg .x2 (by decide)).trans hsp) (hsel.of_getMem_eq fun a _ => humem a)
  obtain ⟨t, hfinish, hpc', hcnt, hslots, htreg, htmem⟩ :=
    storeSelectedRank hcode hsubM3 n (rk n) v hn hpcv hv7 (hv11.trans hu11) (hv29.trans hu29)
  have hm : ∀ a, v.getMem a = s.getMem a := fun a => (hvmem a).trans (humem a)
  have hr : RegsPreserved selectLookupClob s t :=
    (hureg.trans hvreg (fun _ h => h) (fun _ h => h)).trans htreg (fun _ h => h) (by simp)
  refine ⟨t, 6 + (3 + cost) + 2, (hstart.trans hmiddle).trans hfinish,
    by unfold RANK_LOOKUP_MAX; omega, hpc', hcnt, ?_, hr, fun a ha => (htmem a ha).trans (hm a)⟩
  intro i hi
  rw [hslots i hi]
  unfold MachineState.getHalfword
  rw [hm]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private theorem ber_m_loop {image : Image} {base gammaBase : Word} {call : BitVec 32} {off : BitVec 21}
    (hcode : CodeAt image base (bgsExtractRanksCodeFor call))
    (hcall : decodeInstruction call = some (.base (.JAL .x5 off)))
    (hdest : base + BitVec.ofNat 64 (4 * 51) + signExtend21 off = GammaSelect.offset gammaBase 2)
    (hgamma : CodeAt image (GammaSelect.offset gammaBase 2) (gammaSelectCode.drop 2))
    (hsubM1 : CodeAt image (base + BitVec.ofNat 64 (4 * 43)) berBlkM1)
    (hsubM2 : CodeAt image (base + BitVec.ofNat 64 (4 * 47)) berBlkM2)
    (hsubAnchor : CodeAt image (base + BitVec.ofNat 64 (4 * 49)) (gammaSelectCode.take 2))
    (hsubM3 : CodeAt image (base + BitVec.ofNat 64 (4 * 53)) berBlkM3)
    (rk : Nat → Nat) (hrk : ∀ i < 8, rk i < BGS_NP) :
    ∀ (n : Nat) (s : MachineState), 1 ≤ n → n ≤ 8 →
      s.pc = base + BitVec.ofNat 64 (4 * 43) →
      s.getReg .x6 = ADDR_RANKS →
      s.getReg .x2 = SEL_BASE →
      s.getReg .x29 = BitVec.ofNat 64 n →
      (∀ i < n, (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat = rk i) →
      (∀ i, n ≤ i → i < 8 → (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat = d180Sel (rk i)) →
      SelTableAt s →
      ∃ (t : MachineState) (cost : Nat),
        Steps image s cost cost t ∧ cost ≤ n * RANK_LOOKUP_MAX ∧
        t.pc = base + BitVec.ofNat 64 (4 * 54) ∧
        (∀ i < 8, (t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat = d180Sel (rk i)) ∧
        RegsPreserved selectLookupClob s t ∧
        MemEqOutside bgsExtractRanksMem s t := by
  intro n
  induction n with
  | zero => intro s h1 _; omega
  | succ n ih =>
    intro s _ hn8 hpc hx6 hsp hx29 hlo hhi hsel
    obtain ⟨u, cost, hs, hc, hpcu, hcnt, hslots, hregs, hmem⟩ :=
      ber_m_one hcode hcall hdest hgamma hsubM1 hsubM2 hsubAnchor hsubM3 rk hrk n s
        (by omega) hpc hx6 hsp hx29 hlo hsel
    by_cases hz : n = 0
    · subst n
      refine ⟨u, cost, hs, by simpa only [Nat.zero_add, Nat.one_mul] using hc,
        by simpa using hpcu, ?_, hregs, hmem⟩
      intro i hi
      rw [hslots i hi]
      split_ifs with h
      · subst i; rfl
      · exact hhi i (by omega) hi
    · obtain ⟨t, tail, hst, htail, htpc, htw, hregs', hmem'⟩ :=
        ih u (by omega) (by omega) (by simpa only [hz, if_false] using hpcu)
          ((hregs .x6 (by decide)).trans hx6) ((hregs .x2 (by decide)).trans hsp) hcnt
          (fun i hi => by rw [hslots i (by omega), if_neg (by omega)]; exact hlo i (by omega))
          (fun i hi1 hi2 => by
            rw [hslots i hi2]
            split_ifs with hin
            · subst hin; rfl
            · exact hhi i (by omega) hi2)
          (hsel.of_memEqOutside hmem (by
            intro rng hrng; simp only [bgsExtractRanksMem, List.mem_singleton] at hrng; subst hrng
            unfold SEL_LO; decide))
      exact ⟨t, cost + tail, hs.trans hst, by rw [Nat.succ_mul]; omega, htpc, htw,
        hregs.trans hregs' (fun _ h => h) (fun _ h => h), hmem.trans hmem'⟩

/-- `rk` view of the `8` extracted rank indices (`0` past index `7`). -/
def extractRankNat (ans : BitVec 256) (i : Nat) : Nat :=
  if h : i < BGS_R then (extractRank ans ⟨i, h⟩).val else 0

/-- Extract eight radix digits and decode their ranks from the gamma table. -/
theorem bgsExtractRanks_spec {image : Image} {base gammaBase : Word} {call : BitVec 32} {off : BitVec 21}
    (hcode : CodeAt image base (bgsExtractRanksCodeFor call))
    (hcall : decodeInstruction call = some (.base (.JAL .x5 off)))
    (hdest : base + BitVec.ofNat 64 (4 * 51) + signExtend21 off = GammaSelect.offset gammaBase 2)
    (hgamma : CodeAt image (GammaSelect.offset gammaBase 2) (gammaSelectCode.drop 2))
    (ans : BitVec 256) (s : MachineState) (hpc : s.pc = base)
    (hm2 : s.getMem (ADDR_DIG + 16#64) = hMsgW2 ans)
    (hm3 : s.getMem (ADDR_DIG + 24#64) = hMsgW3 ans)
    (hsel : SelTableAt s) (hsp : s.getReg .x2 = SEL_BASE) :
    ∃ (t : MachineState) (cost : Nat),
      Steps image s (86 + cost) (140 + cost) t ∧ cost ≤ 8 * RANK_LOOKUP_MAX ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ idx : Fin BGS_R,
        (t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx.val))).toNat = (d180SelFin (extractRank ans idx)).val) ∧
      RegsPreserved bgsExtractRanksClob s t ∧
      MemEqOutside bgsExtractRanksMem s t := by
  have hlen : (bgsExtractRanksCodeFor call).length = 55 := rfl
  have hsh0_code : (bgsExtractRanksCodeFor call)[21]? = some 0x01f59023#32 := rfl
  have hsh1_code : (bgsExtractRanksCodeFor call)[39]? = some 0x01f59023#32 := rfl
  have hret_code : (bgsExtractRanksCodeFor call)[54]? = some 0x00008067#32 := rfl
  have hsubInit0 : CodeAt image base berBlkInit0 := by
    have piece := CodeAt.sub hcode 0 18 (by rw [hlen]; decide)
    rw [show BitVec.ofNat 64 (4 * 0) = 0#64 from rfl, BitVec.add_zero] at piece
    exact piece
  have hsubL0A   : CodeAt image (base + BitVec.ofNat 64 (4 * 18)) berBlkL0A := CodeAt.sub hcode 18 3 (by rw [hlen]; decide)
  have hsubL0B   : CodeAt image (base + BitVec.ofNat 64 (4 * 22)) berBlkL0B := CodeAt.sub hcode 22 3 (by rw [hlen]; decide)
  have hsubMid   : CodeAt image (base + BitVec.ofNat 64 (4 * 25)) berBlkMid := CodeAt.sub hcode 25 11 (by rw [hlen]; decide)
  have hsubL1A   : CodeAt image (base + BitVec.ofNat 64 (4 * 36)) berBlkL0A := by
    rw [show berBlkL0A = berBlkL1A from rfl]; exact CodeAt.sub hcode 36 3 (by rw [hlen]; decide)
  have hsubL1B   : CodeAt image (base + BitVec.ofNat 64 (4 * 40)) berBlkL0B := by
    rw [show berBlkL0B = berBlkL1B from rfl]; exact CodeAt.sub hcode 40 3 (by rw [hlen]; decide)
  have hsubM1    : CodeAt image (base + BitVec.ofNat 64 (4 * 43)) berBlkM1 := CodeAt.sub hcode 43 3 (by rw [hlen]; decide)
  have hsubM2    : CodeAt image (base + BitVec.ofNat 64 (4 * 47)) berBlkM2 := CodeAt.sub hcode 47 2 (by rw [hlen]; decide)
  have hsubAnchor : CodeAt image (base + BitVec.ofNat 64 (4 * 49)) (gammaSelectCode.take 2) :=
    CodeAt.sub hcode 49 2 (by rw [hlen]; decide)
  have hsubM3    : CodeAt image (base + BitVec.ofNat 64 (4 * 53)) berBlkM3 := CodeAt.sub hcode 53 1 (by rw [hlen]; decide)
  have hm2' : s.getMem 0x1250#64 = hMsgW2 ans := hm2
  have hm3' : s.getMem 0x1258#64 = hMsgW3 ans := hm3
  -- 1. berBlkInit0 (18 steps, 21 cyc)
  have hobl0 : berSymInit0.res.obligs s := by simp [Result.obligs, berSymInit0.res, Oblig.all]
  have hstInit0 := symRun_reloc berSymInit0 berIndepInit0 hsubInit0 s hpc hobl0
  set s1 := berSymInit0.res.st.toState s (berSymInit0.res.pc.eval s + (base - 0x1000#64))
  have hregs1 : RegsPreserved [.x5, .x6, .x7, .x10, .x28, .x29, .x30] s s1 :=
    SymState.regsPreserved berPresInit0 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil berMemNilInit0 s _
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 18) := by
    simp only [s1, SymState.toState_pc, berSymInit0.res, E.eval, BinOp.eval, CmpOp.eval]; exact bv_reloc_pc0 base 0x48#64
  have hs1_x7 : s1.getReg .x7 = BitVec.ofNat 64 (((hMsgW2 ans).toNat % BGS_N4) / BGS_NP ^ 0) := by
    simp only [s1, SymState.toState_getReg, berSymInit0.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hm2',
      pow_zero, Nat.div_one]
    conv_lhs => rw [show hMsgW2 ans = BitVec.ofNat 64 (hMsgW2 ans).toNat by simp, bgs_n4_word]
    exact rv64_remu_ofNat _ _ (hMsgW2 ans).isLt bgsN4_pos (by decide)
  -- 2. Loop 0 (28 steps, 52 cyc)
  obtain ⟨s2, hstL0, hs2_pc, hs2_x29, hhw0, _, hregsL0, hmemL0⟩ :=
    ber_radix_loop hcode 18 (by decide) hsh0_code hsubL0A hsubL0B 0 ((hMsgW2 ans).toNat % BGS_N4)
      (Nat.mod_lt _ bgsN4_pos) (by decide) 4 0 s1 rfl (by decide) hs1_pc
      (by simp [s1, berSymInit0.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, ADDR_RANKS])
      hs1_x7
      (by simp [s1, berSymInit0.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, bgs_np_word])
      (by simp [s1, berSymInit0.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
      (by simp [s1, berSymInit0.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
  have hregs2 : RegsPreserved bgsExtractRanksClob s s2 :=
    hregs1.trans hregsL0 (by decide) (by decide)
  have hmem2 : MemEqOutside bgsExtractRanksMem s s2 := fun a ha => (hmemL0 a ha).trans (hmem1 a)
  have hs2_x5 : s2.getReg .x5 = 0x1240#64 :=
    (hregsL0 .x5 (by decide)).trans (by simp [s1, berSymInit0.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
  have hs2_m3 : s2.getMem (0x1240#64 + 24#64) = hMsgW3 ans := by
    rw [hmem2 (0x1240#64 + 24#64) (by
      intro r hr; simp only [bgsExtractRanksMem, List.mem_singleton] at hr; subst hr
      left; decide)]
    exact hm3'
  -- 3. berBlkMid (11 steps, 14 cyc)
  have hoblMid : berSymMid.res.obligs s2 := by
    simp only [Result.obligs, berSymMid.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, CmpOp.eval, hs2_x5]
    decide
  have hstMid := symRun_reloc berSymMid berIndepMid hsubMid s2 hs2_pc hoblMid
  set s3 := berSymMid.res.st.toState s2
    (berSymMid.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 25) - 0x1000#64))
  have hregs3 : RegsPreserved bgsExtractRanksClob s s3 :=
    hregs2.trans (SymState.regsPreserved berPresMid s2 _) (fun _ h => h) (by decide)
  have hmem3_eq : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil berMemNilMid s2 _
  have hmem3 : MemEqOutside bgsExtractRanksMem s s3 := fun a ha => (hmem3_eq a).trans (hmem2 a ha)
  have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 36) := by
    simp only [s3, SymState.toState_pc, berSymMid.res, E.eval, BinOp.eval, CmpOp.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 25)) 0x2c#64
  have hs3_x7 : s3.getReg .x7 = BitVec.ofNat 64 (((hMsgW3 ans).toNat % BGS_N4) / BGS_NP ^ 0) := by
    simp only [s3, SymState.toState_getReg, berSymMid.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hs2_x5, hs2_m3,
      pow_zero, Nat.div_one]
    conv_lhs => rw [show hMsgW3 ans = BitVec.ofNat 64 (hMsgW3 ans).toNat by simp, bgs_n4_word]
    exact rv64_remu_ofNat _ _ (hMsgW3 ans).isLt bgsN4_pos (by decide)
  have hs3_x6 : s3.getReg .x6 = ADDR_RANKS :=
    (SymState.regsPreserved berPresMid s2 _ .x6 (by decide)).trans
      ((hregsL0 .x6 (by decide)).trans (by simp [s1, berSymInit0.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, ADDR_RANKS]))
  -- 4. Loop 1 (28 steps, 52 cyc)
  obtain ⟨s4, hstL1, hs4_pc, hs4_x29, hhw1, hprev1, hregsL1, hmemL1⟩ :=
    ber_radix_loop hcode 36 (by decide) hsh1_code hsubL1A hsubL1B 4 ((hMsgW3 ans).toNat % BGS_N4)
      (Nat.mod_lt _ bgsN4_pos) (by decide) 4 0 s3 rfl (by decide) hs3_pc hs3_x6
      hs3_x7
      ((SymState.regsPreserved berPresMid s2 _ .x10 (by decide)).trans
        ((hregsL0 .x10 (by decide)).trans (by simp [s1, berSymInit0.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, bgs_np_word])))
      ((SymState.regsPreserved berPresMid s2 _ .x29 (by decide)).trans hs2_x29)
      (by simp [s3, berSymMid.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
  have hregs4 : RegsPreserved bgsExtractRanksClob s s4 :=
    hregs3.trans hregsL1 (fun _ h => h) (by decide)
  have hmem4 : MemEqOutside bgsExtractRanksMem s s4 := hmem3.trans hmemL1
  have hranks4 : ∀ idx : Fin BGS_R,
      (s4.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx.val))).toNat = (extractRank ans idx).val := by
    intro idx
    have hidx8 : idx.val < 8 := idx.isLt
    unfold extractRank
    by_cases h4 : idx.val < 4
    · simp only [h4, ↓reduceIte]
      rw [hprev1 idx.val (by omega)]
      have hget3 : s3.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx.val)) =
          s2.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx.val)) := by
        unfold MachineState.getHalfword; rw [hmem3_eq]
      rw [hget3]
      simpa [Nat.zero_add] using hhw0 idx.val h4
    · simp only [h4, ↓reduceIte]
      have h1 := hhw1 (idx.val - 4) (by omega)
      simpa [show 4 + 0 + (idx.val - 4) = idx.val by omega] using h1
  have hrk : ∀ i < 8, extractRankNat ans i < BGS_NP := fun i hi => by
    unfold extractRankNat; rw [dif_pos (by unfold BGS_R; omega)]; exact (extractRank ans _).isLt
  have hhw4 : ∀ i < 8, (s4.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat = extractRankNat ans i := by
    intro i hi
    unfold extractRankNat; rw [dif_pos (by unfold BGS_R; omega)]
    exact hranks4 ⟨i, by unfold BGS_R; omega⟩
  have hsel4 : SelTableAt s4 := hsel.of_memEqOutside hmem4 (by
    intro rng hrng; simp only [bgsExtractRanksMem, List.mem_singleton] at hrng; subst hrng; unfold SEL_LO; decide)
  -- 6. Select-table lookup loop
  obtain ⟨t6, cost, hstM, hcostM, ht6pc, ht6hw, hregsM, hmemM⟩ :=
    ber_m_loop hcode hcall hdest hgamma hsubM1 hsubM2 hsubAnchor hsubM3 (extractRankNat ans) hrk 8 s4
      (by decide) le_rfl hs4_pc (hregsL1 .x6 (by decide) |>.trans hs3_x6)
      (hregs4 .x2 (by decide) |>.trans hsp) hs4_x29 hhw4 (fun i h1 h2 => by omega) hsel4
  -- 7. ret
  have hstRet := Steps.of_ret hcode 54 hret_code t6 ht6pc
  refine ⟨t6.setPC (t6.getReg .x1 &&& ~~~1#64), cost,
    Steps.of_eq (((((hstInit0.trans hstL0).trans hstMid).trans hstL1).trans hstM).trans hstRet)
      (by simp only [berSymInit0.res, berSymMid.res]; omega)
      (by simp only [berSymInit0.res, berSymMid.res]; omega), hcostM,
    by change t6.getReg .x1 &&& ~~~1#64 = _; rw [hregsM .x1 (by decide), hregs4 .x1 (by decide)], ?_,
    (hregs4.trans hregsM (fun _ h => h) (by intro r; cases r <;> decide)).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp),
    fun a ha => by rw [MachineState.getMem_setPC]; exact (hmemM a ha).trans (hmem4 a ha)⟩
  intro idx
  rw [getHalfword_setPC, ht6hw idx.val idx.isLt]
  unfold extractRankNat; rw [dif_pos idx.isLt]
  exact d180SelByte_d180SelFin _




/-! ### Compact verifier rank extraction -/

namespace VerifyRanks

def VERIFY_RANK_LOOKUP_MAX : Nat := 15 + VerifyGamma.gammaMaxGapCycles

private def berBlkM2 : List (BitVec 32) := ((verifyRanksCodeFor 0#32).drop 47).take 2
shrincs_block berSymM2 := symRun {} berBlkM2 0x1000#64 4
private theorem berIndepM2 : allPcIndep berBlkM2 = true := rfl
private theorem berPresM2 : regFilePreserved [.x7] berSymM2.res.st.regs = true := rfl
private theorem berMemNilM2 : berSymM2.res.st.mem = [] := rfl

private theorem gammaBlockOffset (k : Nat) (hk : k < 5352) :
    (BitVec.ofNat 64 k >>> 8) <<< 2 = BitVec.ofNat 64 (4 * (k / 256)) := by
  have shift : BitVec.ofNat 64 k >>> 8 = BitVec.ofNat 64 (k / 256) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      bv_ofNat_toNat_of_lt (by omega : k < 2 ^ 64),
      bv_ofNat_toNat_of_lt (by omega : k / 256 < 2 ^ 64)]
  rw [shift, bv_ofNat_shl]
  congr 1
  omega

private theorem rankSlotShift {image : Image} {base : Word}
    (hsubM2 : CodeAt image (base + BitVec.ofNat 64 (4 * 47)) berBlkM2)
    (k : Nat) (s2 : MachineState) (hk : k < 5352)
    (hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 47))
    (hs2_x31 : s2.getReg .x31 = BitVec.ofNat 64 k) :
    ∃ t, Steps image s2 2 2 t ∧ t.pc = base + BitVec.ofNat 64 (4 * 49) ∧
      t.getReg .x7 = BitVec.ofNat 64 (4 * (k / 256)) ∧ RegsPreserved [.x7] s2 t ∧
      (∀ a, t.getMem a = s2.getMem a) := by
  -- 3. M2 computes the byte offset of the anchor.
  have hst3 := symRun_reloc berSymM2 berIndepM2 hsubM2 s2 hs2_pc trivial
  set s3 := berSymM2.res.st.toState s2 (berSymM2.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 47) - 0x1000#64))
  have hmem3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil berMemNilM2 s2 s3.pc
  have hshiftRegs : RegsPreserved [.x7] s2 s3 := SymState.regsPreserved berPresM2 s2 s3.pc
  have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 49) := by
    simp only [s3, SymState.toState_pc, berSymM2.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 47)) 0x8#64
  have hs3_x7 : s3.getReg .x7 = BitVec.ofNat 64 (4 * (k / 256)) := by
    simp only [s3, SymState.toState_getReg, berSymM2.res, RegFile.get, E.eval, BinOp.eval, hs2_x31]
    exact gammaBlockOffset k hk
  have hs : Steps image s2 2 2 s3 := hst3
  exact ⟨s3, hs, hs3_pc, hs3_x7, hshiftRegs, hmem3⟩


private theorem ber_radix_loop {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code)
    (loopOff : Nat) (hloop : loopOff < 100) (hsh_code : code[loopOff + 3]? = some 0x01f59023#32)
    (hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * loopOff)) berBlkL0A)
    (hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * (loopOff + 4))) berBlkL0B)
    (idxBase v : Nat) (hv64 : v < 2 ^ 64) (hidxBase : idxBase + 4 ≤ 8) :
    ∀ (rem k : Nat) (s : MachineState),
      k + rem = 4 → 1 ≤ rem →
      s.pc = base + BitVec.ofNat 64 (4 * loopOff) →
      s.getReg .x6 = ADDR_RANKS →
      s.getReg .x7 = BitVec.ofNat 64 (v / BGS_NP ^ k) →
      s.getReg .x10 = BitVec.ofNat 64 BGS_NP →
      s.getReg .x29 = BitVec.ofNat 64 (idxBase + k) →
      s.getReg .x30 = BitVec.ofNat 64 (idxBase + 4) →
      ∃ t : MachineState,
        Steps image s (7 * rem) (13 * rem) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * (loopOff + 7)) ∧
        t.getReg .x29 = BitVec.ofNat 64 (idxBase + 4) ∧
        (∀ j < rem,
          (t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * (idxBase + k + j)))).toNat =
            (v / BGS_NP ^ (k + j)) % BGS_NP) ∧
        (∀ idx < idxBase + k,
          t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx)) =
            s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx))) ∧
        RegsPreserved [.x7, .x11, .x29, .x31] s t ∧
        MemEqOutside bgsExtractRanksMem s t := by
  intro rem
  induction rem with
  | zero => intro k s _ hpos; omega
  | succ rem ih =>
    intro k s hkr _ hpc hx6 hx7 hx10 hx29 hx30
    have hvk64 : v / BGS_NP ^ k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hv64
    -- 1. berBlkL0A (3 steps, 6 cyc): x31 = (v / NP^k) % NP, x11 = ADDR_RANKS + 2*(idxBase+k)
    have hstA := symRun_reloc berSymL0A berIndepL0A hsubA s hpc trivial
    set s1 := berSymL0A.res.st.toState s
      (berSymL0A.res.pc.eval s + (base + BitVec.ofNat 64 (4 * loopOff) - 0x1000#64))
    have hregs1 : RegsPreserved [.x11, .x31] s s1 := SymState.regsPreserved berPresL0A s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil berMemNilL0A s _
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * (loopOff + 3)) := by
      simp only [s1, SymState.toState_pc, berSymL0A.res, E.eval, BinOp.eval, CmpOp.eval]
      have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * loopOff)) 0xc#64
      have hadd : BitVec.ofNat 64 (4 * loopOff) + 0xc#64 = BitVec.ofNat 64 (4 * (loopOff + 3)) := by
        rw [show (0xc#64 : Word) = BitVec.ofNat 64 12 by rfl, bv_ofNat_add,
            show 4 * loopOff + 12 = 4 * (loopOff + 3) by omega]
      rwa [hadd] at hrel
    have hs1_x31 : s1.getReg .x31 = BitVec.ofNat 64 ((v / BGS_NP ^ k) % BGS_NP) := by
      simp only [s1, SymState.toState_getReg, berSymL0A.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hx7, hx10]
      exact rv64_remu_ofNat _ _ hvk64 bgsNP_pos (by decide)
    have hs1_x11 : s1.getReg .x11 = ADDR_RANKS + BitVec.ofNat 64 (2 * (idxBase + k)) := by
      simp only [s1, SymState.toState_getReg, berSymL0A.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hx6, hx29]
      rw [bv_ofNat_shl1_eq (by omega)]
    -- 2. sh x31, 0(x11) (1 step, 1 cyc)
    have hfetch_sh : fetch image s1 = some (.base (.SH .x11 .x31 0#12)) := by
      rw [CodeAt.fetch_at hcode (loopOff + 3) 0x01f59023#32 hsh_code s1 hs1_pc, decode_sh_x11_x31_0]
    have hvalid_sh : accessValid (s1.getReg .x11 + signExtend12 0#12) 2 = true := by
      rw [hs1_x11, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact accessValid_ranks_hw (by omega)
    have hstSh := Steps.of_sh hfetch_sh hvalid_sh
    set s2 := (s1.setHalfword (s1.getReg .x11 + signExtend12 0#12) ((s1.getReg .x31).truncate 16)).setPC
      (s1.pc + 4#64)
    have hregs2 : RegsPreserved [.x11, .x31] s s2 :=
      hregs1.trans ((setHalfword_regsPreserved [] s1 _ _).trans (setPC_regsPreserved [] _ _)
        (fun _ h => h) (by simp)) (fun _ h => h) (by simp)
    have hmem2_out : MemEqOutside bgsExtractRanksMem s s2 := fun a ha => by
      have h1 := setHalfword_ranks_mem s1 (idx := idxBase + k) (by omega) ((s1.getReg .x31).truncate 16) a ha
      simp only [s2, MachineState.getMem_setPC, hs1_x11, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact h1.trans (hmem1 a)
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * (loopOff + 4)) := by
      simp only [s2, pc_setPC, hs1_pc]
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add,
          show 4 * (loopOff + 3) + 4 = 4 * (loopOff + 4) by omega]
    have hs2_hw_eq : (s2.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * (idxBase + k)))).toNat =
        (v / BGS_NP ^ k) % BGS_NP := by
      simp only [s2, getHalfword_setPC, hs1_x11, hs1_x31,
        show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [getHalfword_setHalfword_eq, bv_truncate16_ofNat_toNat
        (lt_trans (Nat.mod_lt _ bgsNP_pos) (by decide))]
    have hs2_hw_ne : ∀ idx < 8, idx ≠ idxBase + k →
        s2.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx)) =
          s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx)) := by
      intro idx hidx hne
      simp only [s2, getHalfword_setPC, hs1_x11, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [getHalfword_setHalfword_ne _ _ _ _
        (by rw [show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
        (by rw [show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
        (ranks_addr_ne hidx (by omega) hne)]
      unfold MachineState.getHalfword; rw [hmem1]
    -- 3. berBlkL0B (3 steps, 6 cyc): x7 := x7 / NP, x29 := x29 + 1, blt x29, x30, loop
    have hstB := symRun_reloc berSymL0B berIndepL0B hsubB s2 hs2_pc trivial
    set s3 := berSymL0B.res.st.toState s2
      (berSymL0B.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * (loopOff + 4)) - 0x1000#64))
    have hregs3 : RegsPreserved [.x7, .x11, .x29, .x31] s s3 :=
      hregs2.trans (SymState.regsPreserved berPresL0B s2 _) (by decide) (by decide)
    have hmem3_eq : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil berMemNilL0B s2 _
    have hmem3_out : MemEqOutside bgsExtractRanksMem s s3 := fun a ha => (hmem3_eq a).trans (hmem2_out a ha)
    have hs2_x7 : s2.getReg .x7 = BitVec.ofNat 64 (v / BGS_NP ^ k) := (hregs2 .x7 (by decide)).trans hx7
    have hs2_x10 : s2.getReg .x10 = BitVec.ofNat 64 BGS_NP := (hregs2 .x10 (by decide)).trans hx10
    have hs2_x29 : s2.getReg .x29 = BitVec.ofNat 64 (idxBase + k) := (hregs2 .x29 (by decide)).trans hx29
    have hs2_x30 : s2.getReg .x30 = BitVec.ofNat 64 (idxBase + 4) := (hregs2 .x30 (by decide)).trans hx30
    have hs3_x7 : s3.getReg .x7 = BitVec.ofNat 64 (v / BGS_NP ^ (k + 1)) := by
      simp only [s3, SymState.toState_getReg, berSymL0B.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs2_x7, hs2_x10]
      rw [rv64_divu_ofNat _ _ hvk64 bgsNP_pos (by decide), Nat.div_div_eq_div_mul, ← pow_succ]
    have hk_add : BitVec.ofNat 64 (idxBase + k) + 1#64 = BitVec.ofNat 64 (idxBase + (k + 1)) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add, show idxBase + k + 1 = idxBase + (k + 1) by omega]
    have hs3_x29 : s3.getReg .x29 = BitVec.ofNat 64 (idxBase + (k + 1)) := by
      simp only [s3, SymState.toState_getReg, berSymL0B.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs2_x29, hk_add]
    have hbr : BitVec.slt (BitVec.ofNat 64 (idxBase + (k + 1))) (BitVec.ofNat 64 (idxBase + 4)) =
        decide (idxBase + (k + 1) < idxBase + 4) := bv_ofNat_slt (by omega) (by omega)
    cases rem with
    | zero =>
      have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * (loopOff + 7)) := by
        simp only [s3, SymState.toState_pc, berSymL0B.res, E.eval, BinOp.eval, CmpOp.eval, hs2_x29, hs2_x30, hk_add, hbr,
          show ¬ (idxBase + (k + 1) < idxBase + 4) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * (loopOff + 4))) 0xc#64
        have hadd : BitVec.ofNat 64 (4 * (loopOff + 4)) + 0xc#64 = BitVec.ofNat 64 (4 * (loopOff + 7)) := by
          rw [show (0xc#64 : Word) = BitVec.ofNat 64 12 by rfl, bv_ofNat_add,
              show 4 * (loopOff + 4) + 12 = 4 * (loopOff + 7) by omega]
        rwa [hadd] at hrel
      refine ⟨s3, Steps.of_eq ((hstA.trans hstSh).trans hstB) rfl rfl, hs3_pc,
        by simpa [show idxBase + (k + 1) = idxBase + 4 by omega] using hs3_x29, ?_, ?_, hregs3, hmem3_out⟩
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0; simp only [Nat.add_zero]
        unfold MachineState.getHalfword; rw [hmem3_eq]; exact hs2_hw_eq
      · intro idx hidx
        unfold MachineState.getHalfword; rw [hmem3_eq]
        exact hs2_hw_ne idx (by omega) (by omega)
    | succ rem' =>
      have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * loopOff) := by
        simp only [s3, SymState.toState_pc, berSymL0B.res, E.eval, BinOp.eval, CmpOp.eval, hs2_x29, hs2_x30, hk_add, hbr,
          show idxBase + (k + 1) < idxBase + 4 by omega, decide_true, ↓reduceIte]
        have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * (loopOff + 4))) 0xfffffffffffffff0#64
        have hback : BitVec.ofNat 64 (4 * (loopOff + 4)) + 0xfffffffffffffff0#64 =
            BitVec.ofNat 64 (4 * loopOff) := by
          rw [show (0xfffffffffffffff0#64 : Word) = -BitVec.ofNat 64 16 by rfl, ← BitVec.sub_eq_add_neg]
          simpa [show 4 * (loopOff + 4) - 16 = 4 * loopOff by omega] using
            bv_ofNat_sub (a := 4 * (loopOff + 4)) (b := 16) (by omega) (by omega)
        simpa [hback] using hrel
      obtain ⟨t, hstTail, htpc, htx29, hthw, htprev, hrtail, hmtail⟩ :=
        ih (k + 1) s3 (by omega) (by omega) hs3_pc ((hregs3 .x6 (by decide)).trans hx6)
          hs3_x7 ((hregs3 .x10 (by decide)).trans hx10) hs3_x29 ((hregs3 .x30 (by decide)).trans hx30)
      refine ⟨t, Steps.of_eq (((hstA.trans hstSh).trans hstB).trans hstTail) (by simp only [berSymL0A.res, berSymL0B.res]; try omega) (by simp only [berSymL0A.res, berSymL0B.res]; try omega),
        htpc, htx29, ?_, ?_, hregs3.trans hrtail (fun _ h => h) (fun _ h => h), hmem3_out.trans hmtail⟩
      · intro j hj
        cases j with
        | zero =>
          simp only [Nat.add_zero]
          rw [htprev (idxBase + k) (by omega)]
          unfold MachineState.getHalfword; rw [hmem3_eq]; exact hs2_hw_eq
        | succ j' =>
          have h1 := hthw j' (by omega)
          rwa [show idxBase + (k + 1) + j' = idxBase + k + (j' + 1) by omega,
               show k + 1 + j' = k + (j' + 1) by omega] at h1
      · intro idx hidx
        rw [htprev idx (by omega)]
        unfold MachineState.getHalfword; rw [hmem3_eq]
        exact hs2_hw_ne idx (by omega) (by omega)

/-- The suffix uses the original instruction offsets relative to the rank extraction routine. -/
private def RankSuffix (image : Image) (base : Word) (code : List (BitVec 32)) : Prop :=
  CodeAt image (base + BitVec.ofNat 64 (4 * 43)) (code.drop 43)

private theorem rankSuffixFetch {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : RankSuffix image base code) (i : Nat) (hi : 43 ≤ i) (w : BitVec 32)
    (hw : code[i]? = some w) (s : MachineState) (pc : s.pc = base + BitVec.ofNat 64 (4 * i)) :
    fetch image s = decodeInstruction w := by
  apply CodeAt.fetch_at hcode (i - 43) w
  · rw [List.getElem?_drop, show 43 + (i - 43) = i by omega]
    exact hw
  · rw [show base + BitVec.ofNat 64 (4 * 43) = GammaSelect.offset base 43 from rfl, GammaSelect.offset_add,
      show 43 + (i - 43) = i by omega]
    exact pc

private theorem rankSuffixAligned {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : RankSuffix image base code) : base.toNat % 4 = 0 := by
  have ha := hcode.2.1
  change (base + 172#64).toNat % 4 = 0 at ha
  rw [BitVec.toNat_add] at ha
  change ((base.toNat + 172) % 2 ^ 64) % 4 = 0 at ha
  omega

private theorem rankSuffixSub {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : RankSuffix image base code) (i n : Nat) (hi : 43 ≤ i) (hlen : i + n ≤ code.length) :
    CodeAt image (base + BitVec.ofNat 64 (4 * i)) ((code.drop i).take n) := by
  have hs := CodeAt.sub hcode (i - 43) n (by rw [List.length_drop]; omega)
  change CodeAt image (GammaSelect.offset base 43 + BitVec.ofNat 64 (4 * (i - 43)))
    ((((code.drop 43).drop (i - 43)).take n)) at hs
  rw [GammaSelect.offset_add, List.drop_drop, show 43 + (i - 43) = i by omega] at hs
  exact hs

private theorem rankSlotLoad {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : RankSuffix image base code)
    (hlhu1_code : code[46]? = some 0x0005df83#32)
    (n k : Nat) (s1 : MachineState) (hn : n < 8) (hk : k < 5352)
    (hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 46))
    (hs1_x11 : s1.getReg .x11 = ADDR_RANKS + BitVec.ofNat 64 (2 * n))
    (hw : (s1.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * n))).toNat = k) :
    ∃ t, Steps image s1 1 1 t ∧ t.pc = base + BitVec.ofNat 64 (4 * 47) ∧
      t.getReg .x31 = BitVec.ofNat 64 k ∧ RegsPreserved [.x31] s1 t ∧
      (∀ a, t.getMem a = s1.getMem a) := by
  -- 2. lhu x31, 0(x11) (1 step): x31 := k
  have hf_lhu : fetch image s1 = some (.base (.LHU .x31 .x11 0#12)) := by
    rw [rankSuffixFetch hcode 46 (by decide) _ hlhu1_code s1 hs1_pc, decode_lhu_x31_x11_0]
  have haddr1 : s1.getReg .x11 + signExtend12 0#12 = ADDR_RANKS + BitVec.ofNat 64 (2 * n) := by
    rw [hs1_x11, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
  have hst2 := Steps.of_lhu hf_lhu (by rw [haddr1]; exact accessValid_ranks_hw (by omega))
  set s2 := (s1.setReg .x31 ((s1.getHalfword (s1.getReg .x11 + signExtend12 0#12)).zeroExtend 64)).setPC (s1.pc + 4#64)
  have hmem2 : ∀ a, s2.getMem a = s1.getMem a := fun _ => rfl
  have hregs2 : RegsPreserved [.x31] s1 s2 := by
    intro r hr
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x31 r _
        (Ne.symm (by simpa using hr))]
  have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 47) := by
    change s1.pc + 4#64 = _; rw [hs1_pc, BitVec.add_assoc]; rfl
  have hs2_x31 : s2.getReg .x31 = BitVec.ofNat 64 (k) := by
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr1]
    apply BitVec.eq_of_toNat_eq
    rw [bv_zeroExtend16_toNat, bv_ofNat_toNat_of_lt (by omega)]
    exact hw
  exact ⟨s2, hst2, hs2_pc, hs2_x31, hregs2, hmem2⟩

private theorem loadRankIndex {image : Image} {base : Word} {call : BitVec 32}
    (hcode : RankSuffix image base (verifyRanksCodeFor call))
    (hsubM1 : CodeAt image (base + BitVec.ofNat 64 (4 * 43)) berBlkM1)
    (hsubM2 : CodeAt image (base + BitVec.ofNat 64 (4 * 47)) berBlkM2)
    (n k : Nat) (s : MachineState) (hn : n < 8) (hk : k < 5352)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 43))
    (hx6 : s.getReg .x6 = ADDR_RANKS) (hx29 : s.getReg .x29 = BitVec.ofNat 64 (n + 1))
    (hw : (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * n))).toNat = k) :
    ∃ t, Steps image s 6 6 t ∧ t.pc = base + BitVec.ofNat 64 (4 * 49) ∧
      t.getReg .x7 = BitVec.ofNat 64 (4 * (k / 256)) ∧ t.getReg .x31 = BitVec.ofNat 64 k ∧
      t.getReg .x11 = ADDR_RANKS + BitVec.ofNat 64 (2 * n) ∧
      t.getReg .x29 = BitVec.ofNat 64 n ∧ RegsPreserved selectLookupClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨u, run1, pc1, hu11, hu29, hregs1, hmem1⟩ := rankSlotAddress hsubM1 n s hn hpc hx6 hx29
  have hu : (u.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * n))).toNat = k := by
    unfold MachineState.getHalfword at hw ⊢
    rw [hmem1]
    exact hw
  obtain ⟨v, run2, pc2, hv31, hregs2, hmem2⟩ := rankSlotLoad hcode rfl n k u hn hk pc1 hu11 hu
  obtain ⟨t, run3, pc3, ht7, hregs3, hmem3⟩ := rankSlotShift hsubM2 k v hk pc2 hv31
  have hregs12 : RegsPreserved [.x11, .x29, .x31] s v := hregs1.trans hregs2 (by decide) (by decide)
  have ht11 := (hregs3 .x11 (by decide)).trans ((hregs2 .x11 (by decide)).trans hu11)
  have ht29 := (hregs3 .x29 (by decide)).trans ((hregs2 .x29 (by decide)).trans hu29)
  have ht31 := (hregs3 .x31 (by decide)).trans hv31
  exact ⟨t, (run1.trans run2).trans run3, pc3, ht7, ht31, ht11, ht29,
    hregs12.trans hregs3 (by decide) (by decide), fun a => (hmem3 a).trans ((hmem2 a).trans (hmem1 a))⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private theorem callSelect {image : Image} {base gammaBase : Word} {call : BitVec 32} {off : BitVec 21}
    (hcode : RankSuffix image base (verifyRanksCodeFor call))
    (hcall : decodeInstruction call = some (.base (.JAL .x5 off)))
    (hdest : base + BitVec.ofNat 64 (4 * 51) + signExtend21 off = GammaSelect.offset gammaBase 2)
    (hgamma : CodeAt image (GammaSelect.offset gammaBase 2) (gammaSelectVerifyCode.drop 2))
    (hsubAnchor : CodeAt image (base + BitVec.ofNat 64 (4 * 49)) (gammaSelectVerifyCode.take 2))
    (k : Nat) (s3 : MachineState) (hk : k < 5352)
    (hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 49))
    (hs3_x7 : s3.getReg .x7 = BitVec.ofNat 64 (4 * (k / 256)))
    (hs3_x31 : s3.getReg .x31 = BitVec.ofNat 64 k)
    (hsp : s3.getReg .x2 = VERIFY_SEL_BASE) (hsel : VerifySelTableAt s3) :
    ∃ (s4 : MachineState) (cost : Nat), Steps image s3 (3 + cost) (3 + cost) s4 ∧
      cost ≤ 4 + VerifyGamma.gammaMaxGapCycles ∧ s4.pc = base + BitVec.ofNat 64 (4 * 52) ∧
      s4.getReg .x7 = BitVec.ofNat 64 (d180Sel k) ∧ s4.getReg .x11 = s3.getReg .x11 ∧
      s4.getReg .x29 = s3.getReg .x29 ∧ RegsPreserved selectLookupClob s3 s4 ∧
      (∀ a, s4.getMem a = s3.getMem a) := by
  have hcall_code : (verifyRanksCodeFor call)[51]? = some call := rfl
  obtain ⟨sa, hstA, hpcA', hblockA, hposA, hregsA, hmemA⟩ :=
    GammaSelectVerify.prepareAnchor hsubAnchor k hk hs3_pc hs3_x7 hsp hsel
  have hpcA : sa.pc = base + BitVec.ofNat 64 (4 * 51) := by
    rw [hpcA']
    exact GammaSelect.offset_add base 49 2
  have hf_call : fetch image sa = some (.base (.JAL .x5 off)) := by
    rw [rankSuffixFetch hcode 51 (by decide) _ hcall_code sa hpcA, hcall]
  have hstJ := jal_x5 hf_call
  set sj := (sa.setReg .x5 (sa.pc + 4#64)).setPC (sa.pc + signExtend21 off)
  have hpcJ : sj.pc = GammaSelect.offset gammaBase 2 := by
    change sa.pc + signExtend21 off = _
    rw [hpcA, hdest]
  have hregsJ' : RegsPreserved selectLookupClob sa sj :=
    (setReg_regsPreserved (clob := selectLookupClob) (by decide) sa _).trans
      (setPC_regsPreserved [] _ _) (fun _ x => x) (by simp)
  have hregsJ : RegsPreserved selectLookupClob s3 sj :=
    hregsA.trans hregsJ' (by decide) (fun _ x => x)
  have hmemJ : ∀ a, sj.getMem a = s3.getMem a := hmemA
  have hselJ := hsel.of_getMem_eq fun a _ => hmemJ a
  obtain ⟨s4, cost, hst4, hcost4, hpc4, hrank4, hregs4', hmem4'⟩ :=
    GammaSelectVerify.selectRun hgamma k hk hpcJ
      ((show sj.getReg .x7 = sa.getReg .x7 from rfl).trans hblockA)
      ((show sj.getReg .x28 = sa.getReg .x28 from rfl).trans hposA)
      ((show sj.getReg .x31 = sa.getReg .x31 from rfl).trans ((hregsA .x31 (by decide)).trans hs3_x31))
      ((hregsJ .x2 (by decide)).trans hsp) hselJ
  have hregs4 : RegsPreserved selectLookupClob s3 s4 :=
    hregsJ.trans hregs4' (fun _ x => x) (by decide)
  have hmem4 : ∀ a, s4.getMem a = s3.getMem a := fun a => (hmem4' a).trans (hmemJ a)
  have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 52) := by
    rw [hpc4]
    have hlink : sj.getReg .x5 = sa.pc + 4#64 := rfl
    rw [hlink, hpcA, BitVec.add_assoc]
    exact alignedReturn base (rankSuffixAligned hcode)
  have hs4_x7 : s4.getReg .x7 = BitVec.ofNat 64 (d180Sel k) := by
    apply BitVec.eq_of_toNat_eq
    rw [hrank4, bv_ofNat_toNat_of_lt (lt_trans (d180Sel_lt _) (by decide))]
  have hs : Steps image s3 (3 + cost) (3 + cost) s4 := (hstA.trans hstJ).trans hst4
  have hi : s4.getReg .x11 = s3.getReg .x11 :=
    (hregs4' .x11 (by decide)).trans
      ((show sj.getReg .x11 = sa.getReg .x11 from rfl).trans (hregsA .x11 (by decide)))
  have hn : s4.getReg .x29 = s3.getReg .x29 :=
    (hregs4' .x29 (by decide)).trans
      ((show sj.getReg .x29 = sa.getReg .x29 from rfl).trans (hregsA .x29 (by decide)))
  exact ⟨s4, cost, hs, hcost4, hs4_pc, hs4_x7, hi, hn, hregs4, hmem4⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private theorem storeSelectedRank {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : RankSuffix image base code)
    (hsh_code : code[52]? = some 0x00759023#32)
    (hsubM3 : CodeAt image (base + BitVec.ofNat 64 (4 * 53)) berBlkM3)
    (n k : Nat) (s4 : MachineState) (hn : n < 8)
    (hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 52))
    (hs4_x7 : s4.getReg .x7 = BitVec.ofNat 64 (d180Sel k))
    (hs4_x11 : s4.getReg .x11 = ADDR_RANKS + BitVec.ofNat 64 (2 * n))
    (hs4_x29 : s4.getReg .x29 = BitVec.ofNat 64 n) :
    ∃ t, Steps image s4 2 2 t ∧
      t.pc = (if n = 0 then base + BitVec.ofNat 64 (4 * 54) else base + BitVec.ofNat 64 (4 * 43)) ∧
      t.getReg .x29 = BitVec.ofNat 64 n ∧
      (∀ i < 8, (t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat =
        if i = n then d180Sel k else (s4.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat) ∧
      RegsPreserved [] s4 t ∧ MemEqOutside bgsExtractRanksMem s4 t := by
  -- 5. Store the selected rank in its original slot.
  have hf_sh : fetch image s4 = some (.base (.SH .x11 .x7 0#12)) := by
    rw [rankSuffixFetch hcode 52 (by decide) _ hsh_code s4 hs4_pc, decode_sh_x11_x7_0]
  have haddr4 : s4.getReg .x11 + signExtend12 0#12 = ADDR_RANKS + BitVec.ofNat 64 (2 * n) := by
    rw [hs4_x11, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
  have hst5 := Steps.of_sh hf_sh (by rw [haddr4]; exact accessValid_ranks_hw (by omega))
  set s5 := (s4.setHalfword (s4.getReg .x11 + signExtend12 0#12) ((s4.getReg .x7).truncate 16)).setPC
    (s4.pc + 4#64)
  have hregs5 : RegsPreserved [] s4 s5 :=
    (setHalfword_regsPreserved [] s4 (s4.getReg .x11 + signExtend12 0#12)
      ((s4.getReg .x7).truncate 16)).trans (setPC_regsPreserved [] _ _) (by simp) (by simp)
  have hmem5 : MemEqOutside bgsExtractRanksMem s4 s5 := fun a ha => by
    simp only [s5, MachineState.getMem_setPC, haddr4]
    exact setHalfword_ranks_mem s4 (idx := n) hn ((s4.getReg .x7).truncate 16) a ha
  have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 53) := by
    change s4.pc + 4#64 = _; rw [hs4_pc, BitVec.add_assoc]; rfl
  have hs5_hw : ∀ i < 8, (s5.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat =
      if i = n then d180Sel k else (s4.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat := by
    intro i hi
    simp only [s5, getHalfword_setPC, haddr4]
    by_cases hin : i = n
    · subst hin
      rw [if_pos rfl, getHalfword_setHalfword_eq, hs4_x7, bv_truncate16_ofNat_toNat (d180Sel_lt _)]
    · rw [if_neg hin, getHalfword_setHalfword_ne _ _ _ _
        (by rw [show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
        (by rw [show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
        (ranks_addr_ne hi (by omega) hin)]
  have hs5_x29 : s5.getReg .x29 = BitVec.ofNat 64 n := by
    have := (setHalfword_regsPreserved [] s4 (s4.getReg .x11 + signExtend12 0#12)
      ((s4.getReg .x7).truncate 16)) .x29 (by simp)
    simp only [s5, MachineState.getReg_setPC]; rw [this, hs4_x29]
  -- 6. M3 (1 step): bnez x29, ber_m
  have hst6 : Steps image s5 1 1 _ := symRun_reloc berSymM3 berIndepM3 hsubM3 s5 hs5_pc trivial
  set s6 := berSymM3.res.st.toState s5 (berSymM3.res.pc.eval s5 + (base + BitVec.ofNat 64 (4 * 53) - 0x1000#64))
  have hmem6_eq : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil berMemNilM3 s5 _
  have hbranchRegs : RegsPreserved [] s5 s6 := SymState.regsPreserved berPresM3 s5 _
  have hregs6 : RegsPreserved [] s4 s6 :=
    hregs5.trans hbranchRegs (fun _ h => h) (by simp)
  have hmem6 : MemEqOutside bgsExtractRanksMem s4 s6 := fun a ha => (hmem6_eq a).trans (hmem5 a ha)
  have hs6_hw : ∀ i < 8, (s6.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat =
      if i = n then d180Sel k else (s4.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat := by
    intro i hi; unfold MachineState.getHalfword; rw [hmem6_eq]; exact hs5_hw i hi
  have hs6_x29 : s6.getReg .x29 = BitVec.ofNat 64 n :=
    (hbranchRegs .x29 (by simp)).trans hs5_x29
  have hpc6 : s6.pc = (if n = 0 then base + BitVec.ofNat 64 (4 * 54) else base + BitVec.ofNat 64 (4 * 43)) := by
    by_cases hz : n = 0
    · have hzero : (BitVec.ofNat 64 n != 0#64) = false := by rw [hz] <;> decide
      simp only [s6, SymState.toState_pc, berSymM3.res, E.eval, BinOp.eval, CmpOp.eval, hs5_x29, hzero, hz, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 53)) 0x4#64
    · have hne0 : (BitVec.ofNat 64 n != 0#64) = true := by
        rw [bne_iff_ne]; intro h
        have hh := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega)] at hh
        exact hz hh
      simp only [s6, SymState.toState_pc, berSymM3.res, E.eval, BinOp.eval, CmpOp.eval, hs5_x29, hz, hne0, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 53)) 0xffffffffffffffd8#64
  have hstep6 : Steps image s5 1 1 s6 := hst6
  have hrun : Steps image s4 2 2 s6 := hst5.trans hstep6
  exact ⟨s6, hrun, hpc6, hs6_x29, hs6_hw, hregs6, hmem6⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private theorem ber_m_one {image : Image} {base gammaBase : Word} {call : BitVec 32} {off : BitVec 21}
    (hcode : RankSuffix image base (verifyRanksCodeFor call))
    (hcall : decodeInstruction call = some (.base (.JAL .x5 off)))
    (hdest : base + BitVec.ofNat 64 (4 * 51) + signExtend21 off = GammaSelect.offset gammaBase 2)
    (hgamma : CodeAt image (GammaSelect.offset gammaBase 2) (gammaSelectVerifyCode.drop 2))
    (hsubM1 : CodeAt image (base + BitVec.ofNat 64 (4 * 43)) berBlkM1)
    (hsubM2 : CodeAt image (base + BitVec.ofNat 64 (4 * 47)) berBlkM2)
    (hsubAnchor : CodeAt image (base + BitVec.ofNat 64 (4 * 49)) (gammaSelectVerifyCode.take 2))
    (hsubM3 : CodeAt image (base + BitVec.ofNat 64 (4 * 53)) berBlkM3)
    (rk : Nat → Nat) (hrk : ∀ i < 8, rk i < BGS_NP)
    (n : Nat) (s : MachineState) (hn : n < 8)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 43))
    (hx6 : s.getReg .x6 = ADDR_RANKS) (hsp : s.getReg .x2 = VERIFY_SEL_BASE)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (n + 1))
    (hlo : ∀ i < n + 1, (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat = rk i)
    (hsel : VerifySelTableAt s) :
    ∃ (t : MachineState) (cost : Nat),
      Steps image s cost cost t ∧ cost ≤ VERIFY_RANK_LOOKUP_MAX ∧
      t.pc = (if n = 0 then base + BitVec.ofNat 64 (4 * 54) else base + BitVec.ofNat 64 (4 * 43)) ∧
      t.getReg .x29 = BitVec.ofNat 64 n ∧
      (∀ i < 8, (t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat =
        if i = n then d180Sel (rk n) else (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat) ∧
      RegsPreserved selectLookupClob s t ∧ MemEqOutside bgsExtractRanksMem s t := by
  have hk : rk n < 5352 := hrk n hn
  obtain ⟨u, hstart, hpcu, hu7, hu31, hu11, hu29, hureg, humem⟩ :=
    loadRankIndex hcode hsubM1 hsubM2 n (rk n) s hn hk hpc hx6 hx29 (hlo n (by omega))
  obtain ⟨v, cost, hmiddle, hcost, hpcv, hv7, hv11, hv29, hvreg, hvmem⟩ :=
    callSelect hcode hcall hdest hgamma hsubAnchor (rk n) u hk hpcu hu7 hu31
      ((hureg .x2 (by decide)).trans hsp) (hsel.of_getMem_eq fun a _ => humem a)
  obtain ⟨t, hfinish, hpc', hcnt, hslots, htreg, htmem⟩ :=
    storeSelectedRank hcode rfl hsubM3 n (rk n) v hn hpcv hv7 (hv11.trans hu11) (hv29.trans hu29)
  have hm : ∀ a, v.getMem a = s.getMem a := fun a => (hvmem a).trans (humem a)
  have hr : RegsPreserved selectLookupClob s t :=
    (hureg.trans hvreg (fun _ h => h) (fun _ h => h)).trans htreg (fun _ h => h) (by simp)
  refine ⟨t, 6 + (3 + cost) + 2, (hstart.trans hmiddle).trans hfinish,
    by unfold VERIFY_RANK_LOOKUP_MAX; omega, hpc', hcnt, ?_, hr, fun a ha => (htmem a ha).trans (hm a)⟩
  intro i hi
  rw [hslots i hi]
  unfold MachineState.getHalfword
  rw [hm]

private def RankIteration (image : Image) (base stack : Word) (Table : MachineState → Prop) (lookupMax : Nat)
    (rk : Nat → Nat) : Prop :=
  ∀ (n : Nat) (s : MachineState), n < 8 →
    s.pc = base + BitVec.ofNat 64 (4 * 43) →
    s.getReg .x6 = ADDR_RANKS → s.getReg .x2 = stack →
    s.getReg .x29 = BitVec.ofNat 64 (n + 1) →
    (∀ i < n + 1, (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat = rk i) →
    Table s →
    ∃ (t : MachineState) (cost : Nat),
      Steps image s cost cost t ∧ cost ≤ lookupMax ∧
      t.pc = (if n = 0 then base + BitVec.ofNat 64 (4 * 54) else base + BitVec.ofNat 64 (4 * 43)) ∧
      t.getReg .x29 = BitVec.ofNat 64 n ∧
      (∀ i < 8, (t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat =
        if i = n then d180Sel (rk n) else (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat) ∧
      RegsPreserved selectLookupClob s t ∧ MemEqOutside bgsExtractRanksMem s t

private def RankLoop (image : Image) (base stack : Word) (Table : MachineState → Prop) (lookupMax : Nat)
    (rk : Nat → Nat) : Prop :=
    ∀ (n : Nat) (s : MachineState), 1 ≤ n → n ≤ 8 →
      s.pc = base + BitVec.ofNat 64 (4 * 43) →
      s.getReg .x6 = ADDR_RANKS →
      s.getReg .x2 = stack →
      s.getReg .x29 = BitVec.ofNat 64 n →
      (∀ i < n, (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat = rk i) →
      (∀ i, n ≤ i → i < 8 → (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat = d180Sel (rk i)) →
      Table s →
      ∃ (t : MachineState) (cost : Nat),
        Steps image s cost cost t ∧ cost ≤ n * lookupMax ∧
        t.pc = base + BitVec.ofNat 64 (4 * 54) ∧
        (∀ i < 8, (t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat = d180Sel (rk i)) ∧
        RegsPreserved selectLookupClob s t ∧
        MemEqOutside bgsExtractRanksMem s t

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private theorem ber_m_loop {image : Image} {base stack : Word} {Table : MachineState → Prop}
    {lookupMax : Nat} {rk : Nat → Nat}
    (one : RankIteration image base stack Table lookupMax rk)
    (tableFrame : ∀ {s t}, Table s → MemEqOutside bgsExtractRanksMem s t → Table t) :
    RankLoop image base stack Table lookupMax rk := by
  intro n
  induction n with
  | zero => intro s h1 _; omega
  | succ n ih =>
    intro s _ hn8 hpc hx6 hsp hx29 hlo hhi hsel
    obtain ⟨u, cost, hs, hc, hpcu, hcnt, hslots, hregs, hmem⟩ :=
      one n s (by omega) hpc hx6 hsp hx29 hlo hsel
    by_cases hz : n = 0
    · subst n
      refine ⟨u, cost, hs, by simpa only [Nat.zero_add, Nat.one_mul] using hc,
        by simpa using hpcu, ?_, hregs, hmem⟩
      intro i hi
      rw [hslots i hi]
      split_ifs with h
      · subst i; rfl
      · exact hhi i (by omega) hi
    · obtain ⟨t, tail, hst, htail, htpc, htw, hregs', hmem'⟩ :=
        ih u (by omega) (by omega) (by simpa only [hz, if_false] using hpcu)
          ((hregs .x6 (by decide)).trans hx6) ((hregs .x2 (by decide)).trans hsp) hcnt
          (fun i hi => by rw [hslots i (by omega), if_neg (by omega)]; exact hlo i (by omega))
          (fun i hi1 hi2 => by
            rw [hslots i hi2]
            split_ifs with hin
            · subst hin; rfl
            · exact hhi i (by omega) hi2)
          (tableFrame hsel hmem)
      exact ⟨t, cost + tail, hs.trans hst, by rw [Nat.succ_mul]; omega, htpc, htw,
        hregs.trans hregs' (fun _ h => h) (fun _ h => h), hmem.trans hmem'⟩


private theorem selFrame {s t : MachineState} (tab : VerifySelTableAt s)
    (mem : MemEqOutside bgsExtractRanksMem s t) : VerifySelTableAt t :=
  tab.of_memEqOutside mem (by
    intro rng hrng
    simp only [bgsExtractRanksMem, List.mem_singleton] at hrng
    subst rng
    decide)

/-- Removal of the initial reduction preserves each of the four radix digits. -/
private theorem extract_digit_mod (v j : Nat) (hj : j < 4) :
    (v % BGS_N4 / BGS_NP ^ j) % BGS_NP = (v / BGS_NP ^ j) % BGS_NP := by
  have poweq : BGS_N4 = BGS_NP ^ j * BGS_NP ^ (4 - j) := by
    rw [← Nat.pow_add, show j + (4 - j) = 4 by omega]
    rfl
  rw [poweq, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))

private def compactExtractPrefix := compactBgsExtractRanksCode.take 16
private def compactExtractInit := compactExtractPrefix.take 6
private def compactExtractMiddle := (compactExtractPrefix.drop 13).take 3

shrincs_block compactExtractInitRun := symRun {} compactExtractInit 0x1000#64 7
shrincs_block compactExtractMiddleRun := symRun {} compactExtractMiddle 0x1000#64 4

private theorem compactExtractRadix_spec {image : Image} {base : Word}
    (hcode : CodeAt image base compactExtractPrefix)
    (ans : BitVec 256) (s : MachineState) (pc : s.pc = base)
    (hm2 : s.getMem (ADDR_DIG + 16#64) = hMsgW2 ans)
    (hm3 : s.getMem (ADDR_DIG + 24#64) = hMsgW3 ans) :
    ∃ t, Steps image s 68 116 t ∧ t.pc = base + BitVec.ofNat 64 (4 * 16) ∧
      t.getReg .x6 = ADDR_RANKS ∧ t.getReg .x29 = BitVec.ofNat 64 8 ∧
      (∀ i < 8, (t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat = extractRankNat ans i) ∧
      RegsPreserved bgsExtractRanksClob s t ∧ MemEqOutside bgsExtractRanksMem s t := by
  have hsI : CodeAt image base compactExtractInit := by
    simpa [compactExtractInit] using CodeAt.sub hcode 0 6 (by decide)
  have hsM : CodeAt image (base + BitVec.ofNat 64 (4 * 13)) compactExtractMiddle :=
    CodeAt.sub hcode 13 3 (by decide)
  have hm2' : s.getMem 0x1250#64 = hMsgW2 ans := hm2
  have hm3' : s.getMem 0x1258#64 = hMsgW3 ans := hm3
  have runI := symRun_reloc compactExtractInitRun rfl hsI s pc trivial
  set s1 := compactExtractInitRun.res.st.toState s (compactExtractInitRun.res.pc.eval s + (base - 0x1000#64))
  have p1 : s1.pc = base + BitVec.ofNat 64 (4 * 6) := bv_reloc_pc0 base 24#64
  have r1 : RegsPreserved [.x5, .x6, .x7, .x10, .x29, .x30] s s1 :=
    SymState.regsPreserved (st := compactExtractInitRun.res.st) rfl s _
  have m1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil (st := compactExtractInitRun.res.st) rfl s _
  have val1 : s1.getReg .x7 = BitVec.ofNat 64 ((hMsgW2 ans).toNat / BGS_NP ^ 0) := by
    simp [s1, compactExtractInitRun.res, RegFile.get, E.eval, Addr.eval, hm2']
  have addr1 : s1.getReg .x6 = ADDR_RANKS := rfl
  obtain ⟨s2, run2, p2, n2, slots2, _, r2, m2⟩ :=
    ber_radix_loop hcode 6 (by decide) rfl
      (CodeAt.sub hcode 6 3 (by decide)) (CodeAt.sub hcode 10 3 (by decide))
      0 (hMsgW2 ans).toNat (hMsgW2 ans).isLt (by decide) 4 0 s1 rfl (by decide)
      p1 addr1 val1 rfl rfl rfl
  have addr2 : s2.getReg .x5 = 0x1000#64 := (r2 .x5 (by decide)).trans rfl
  have hm32 : s2.getMem 0x1258#64 = hMsgW3 ans := by
    rw [m2 _ (by
      intro rng hr
      simp only [bgsExtractRanksMem, List.mem_singleton] at hr
      subst rng
      left
      decide), m1, hm3']
  have oblM : compactExtractMiddleRun.res.obligs s2 := by
    simp only [Result.obligs, compactExtractMiddleRun.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, addr2]
    decide
  have runM := symRun_reloc compactExtractMiddleRun rfl hsM s2 p2 oblM
  set s3 := compactExtractMiddleRun.res.st.toState s2
    (compactExtractMiddleRun.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 13) - 0x1000#64))
  have p3 : s3.pc = base + BitVec.ofNat 64 (4 * 6) := by
    simp only [s3, SymState.toState_pc, compactExtractMiddleRun.res, E.eval, CmpOp.eval, n2]
    simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 13)) (0xffffffffffffffe4#64 : Word)
  have r3 : RegsPreserved [.x7, .x30] s2 s3 := SymState.regsPreserved (st := compactExtractMiddleRun.res.st) rfl s2 _
  have m3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil (st := compactExtractMiddleRun.res.st) rfl s2 _
  have val3 : s3.getReg .x7 = BitVec.ofNat 64 ((hMsgW3 ans).toNat / BGS_NP ^ 0) := by
    simp only [s3, SymState.toState_getReg, compactExtractMiddleRun.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
      addr2, show 0x1000#64 + 600#64 = 0x1258#64 by decide, hm32, pow_zero, Nat.div_one]
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have addr3 : s3.getReg .x6 = ADDR_RANKS := (r3 .x6 (by decide)).trans ((r2 .x6 (by decide)).trans addr1)
  obtain ⟨s4, run4, p4, n4, slots4, prev4, r4, m4⟩ :=
    ber_radix_loop hcode 6 (by decide) rfl
      (CodeAt.sub hcode 6 3 (by decide)) (CodeAt.sub hcode 10 3 (by decide))
      4 (hMsgW3 ans).toNat (hMsgW3 ans).isLt (by decide) 4 0 s3 rfl (by decide)
      p3 addr3 val3 ((r3 .x10 (by decide)).trans ((r2 .x10 (by decide)).trans rfl))
      ((r3 .x29 (by decide)).trans n2) rfl
  have addr4 : s4.getReg .x5 = 0x1000#64 :=
    (r4 .x5 (by decide)).trans ((r3 .x5 (by decide)).trans addr2)
  have oblF : compactExtractMiddleRun.res.obligs s4 := by
    simp only [Result.obligs, compactExtractMiddleRun.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, addr4]
    decide
  have runF := symRun_reloc compactExtractMiddleRun rfl hsM s4 p4 oblF
  set t := compactExtractMiddleRun.res.st.toState s4
    (compactExtractMiddleRun.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 13) - 0x1000#64))
  have pF : t.pc = base + BitVec.ofNat 64 (4 * 16) := by
    simp only [t, SymState.toState_pc, compactExtractMiddleRun.res, E.eval, CmpOp.eval, n4]
    simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 13)) 12#64
  have rF : RegsPreserved [.x7, .x30] s4 t :=
    SymState.regsPreserved (st := compactExtractMiddleRun.res.st) rfl s4 _
  have mF : ∀ a, t.getMem a = s4.getMem a :=
    SymState.memEq_of_nil (st := compactExtractMiddleRun.res.st) rfl s4 _
  have regs1 : RegsPreserved bgsExtractRanksClob s s1 := r1.mono (by decide)
  have regs : RegsPreserved bgsExtractRanksClob s s4 :=
    ((regs1.trans r2 (fun _ x => x) (by decide)).trans r3 (fun _ x => x) (by decide)).trans
      r4 (fun _ x => x) (by decide)
  refine ⟨t, Steps.of_eq ((((runI.trans run2).trans runM).trans run4).trans runF) rfl rfl,
    pF, (rF .x6 (by decide)).trans ((r4 .x6 (by decide)).trans addr3),
    (rF .x29 (by decide)).trans n4, ?_, regs.trans rF (fun _ x => x) (by decide),
    fun a ha => (mF a).trans ((m4 a ha).trans ((m3 a).trans ((m2 a ha).trans (m1 a))))⟩
  intro i hi
  rw [show t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i)) =
      s4.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i)) by unfold MachineState.getHalfword; rw [mF]]
  rw [extractRankNat, dif_pos (show i < BGS_R from hi)]
  unfold extractRank
  by_cases h4 : i < 4
  · simp only [h4, ↓reduceIte]
    rw [prev4 i (by omega)]
    unfold MachineState.getHalfword at slots2 ⊢
    rw [m3]
    rw [extract_digit_mod _ _ h4]
    simpa only [Nat.zero_add] using slots2 i h4
  · simp only [h4, ↓reduceIte]
    rw [extract_digit_mod _ _ (by omega : i - 4 < 4)]
    have hs := slots4 (i - 4) (by omega)
    simpa only [Nat.zero_add, show 4 + 0 + (i - 4) = i by omega] using hs


/-- For four digits per word, the shorter extractor can start with the whole word. -/
theorem compactBgsExtractRanks_spec {image : Image} {base gammaBase : Word} {call : BitVec 32} {off : BitVec 21}
    (hcode : CodeAt image base compactBgsExtractRanksCode)
    (hcall : decodeInstruction call = some (.base (.JAL .x5 off)))
    (hdest : base + BitVec.ofNat 64 (4 * 24) + signExtend21 off = GammaSelect.offset gammaBase 2)
    (hwords : (compactBgsExtractRanksCode.drop 16) = (verifyRanksCodeFor call).drop 43)
    (hgamma : CodeAt image (GammaSelect.offset gammaBase 2) (gammaSelectVerifyCode.drop 2))
    (ans : BitVec 256) (s : MachineState) (hpc : s.pc = base)
    (hm2 : s.getMem (ADDR_DIG + 16#64) = hMsgW2 ans)
    (hm3 : s.getMem (ADDR_DIG + 24#64) = hMsgW3 ans)
    (hsel : VerifySelTableAt s) (hsp : s.getReg .x2 = VERIFY_SEL_BASE) :
    ∃ (t : MachineState) (cost : Nat),
      Steps image s (69 + cost) (117 + cost) t ∧ cost ≤ 8 * VERIFY_RANK_LOOKUP_MAX ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ idx : Fin BGS_R,
        (t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx.val))).toNat = (d180SelFin (extractRank ans idx)).val) ∧
      RegsPreserved bgsExtractRanksClob s t ∧
      MemEqOutside bgsExtractRanksMem s t := by
  have pre : CodeAt image base compactExtractPrefix := by
    simpa [compactExtractPrefix] using CodeAt.sub hcode 0 16 (by decide)
  obtain ⟨mid, step, midpc, addr, count, slots, regs, mem⟩ :=
    compactExtractRadix_spec pre ans s hpc hm2 hm3
  -- Subtract the removed prefix length so that the original lookup offsets still apply.
  let lookupBase := base - 108#64
  have rebase (i : Nat) (hi : 27 ≤ i) (hsmall : i ≤ 54) :
      lookupBase + BitVec.ofNat 64 (4 * i) = base + BitVec.ofNat 64 (4 * (i - 27)) := by
    change (base - 108#64) + BitVec.ofNat 64 (4 * i) = _
    rw [BitVec.sub_eq_add_neg, show -(108#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 108) by decide, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (2 ^ 64 - 108)),
      bv_ofNat_add_neg_nat (a := 4 * i) (k := 108) (by omega) (by omega)]
    congr 2
    omega
  have suffix : RankSuffix image lookupBase (verifyRanksCodeFor call) := by
    unfold RankSuffix
    rw [rebase 43 (by decide) (by decide), ← hwords]
    exact CodeAt.sub hcode 16 12 (by decide)
  have oldlen : (verifyRanksCodeFor call).length = 55 := rfl
  have one : RankIteration image lookupBase VERIFY_SEL_BASE VerifySelTableAt VERIFY_RANK_LOOKUP_MAX (extractRankNat ans) := by
    refine ber_m_one suffix hcall ?_ hgamma
      (rankSuffixSub suffix 43 3 (by decide) (by rw [oldlen]; decide))
      (rankSuffixSub suffix 47 2 (by decide) (by rw [oldlen]; decide))
      (rankSuffixSub suffix 49 2 (by decide) (by rw [oldlen]; decide))
      (rankSuffixSub suffix 53 1 (by decide) (by rw [oldlen]; decide)) _ ?_
    · rwa [rebase 51 (by decide) (by decide)]
    · intro i hi
      unfold extractRankNat
      rw [dif_pos (show i < BGS_R from hi)]
      exact (extractRank ans _).isLt
  obtain ⟨u, cost, walk, hcost, upc, ranks, r, m⟩ :=
    ber_m_loop one selFrame 8 mid (by decide) le_rfl (by rw [rebase 43 (by decide) (by decide)]; exact midpc)
      addr ((regs .x2 (by decide)).trans hsp) count slots (fun i h1 h2 => by omega) (selFrame hsel mem)
  have ret := Steps.of_ret hcode 27 (by rfl) u (by rw [upc, rebase 54 (by decide) (by decide)])
  refine ⟨u.setPC (u.getReg .x1 &&& ~~~1#64), cost,
    Steps.of_eq ((step.trans walk).trans ret) (by omega) (by omega), hcost,
    by change u.getReg .x1 &&& ~~~1#64 = _; rw [r .x1 (by decide), regs .x1 (by decide)], ?_,
    (regs.trans r (fun _ x => x) (by decide)).trans (setPC_regsPreserved [] _ _) (fun _ x => x) (by simp),
    fun a ha => by rw [MachineState.getMem_setPC]; exact (m a ha).trans (mem a ha)⟩
  intro idx
  rw [getHalfword_setPC, ranks idx.val idx.isLt, extractRankNat, dif_pos idx.isLt]
  exact d180SelByte_d180SelFin _

end VerifyRanks

/-! ============================================================================
    SECTION 5: `decode_wots` (`72` insns, `decodeHWots`, `489 / 2^136` hit on a 72-bit `w1'`, `≤ 1` step-1 digit)
    ============================================================================ -/

/-! ### 5.1 Pure bookkeeping: digit sums, step-1 counts and the last step-1 index -/

/-- Number of `n` first digits `g j` equal to `t`. -/
def cntHitF (g : Nat → Nat) (t : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => cntHitF g t n + (if g n = t then 1 else 0)

/-- Global index of the last of the first `n` digits `g j` equal to `t` (`off + j`), or `init`. -/
def lastHitOff (g : Nat → Nat) (t off init : Nat) : Nat → Nat
  | 0 => init
  | n + 1 => if g n = t then off + n else lastHitOff g t off init n

/-- Sum of the first `n` digits. -/
def sumDigF (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumDigF g n + g n

theorem cntHitF_eq_sum (g : Nat → Nat) (t : Nat) : ∀ n,
    cntHitF g t n = ∑ i ∈ Finset.range n, (if g i = t then 1 else 0) := by
  intro n; induction n with
  | zero => rfl
  | succ n ih => rw [cntHitF, ih, Finset.sum_range_succ]

theorem sumDigF_eq_sum (g : Nat → Nat) : ∀ n, sumDigF g n = ∑ i ∈ Finset.range n, g i := by
  intro n; induction n with
  | zero => rfl
  | succ n ih => rw [sumDigF, ih, Finset.sum_range_succ]

theorem cntHitF_congr {g g' : Nat → Nat} (t : Nat) : ∀ n, (∀ i < n, g i = g' i) → cntHitF g t n = cntHitF g' t n := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih => intro h; rw [cntHitF, cntHitF, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumDigF_congr {g g' : Nat → Nat} : ∀ n, (∀ i < n, g i = g' i) → sumDigF g n = sumDigF g' n := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih => intro h; rw [sumDigF, sumDigF, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem lastHitOff_congr {g g' : Nat → Nat} (t off init : Nat) : ∀ n, (∀ i < n, g i = g' i) →
    lastHitOff g t off init n = lastHitOff g' t off init n := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih => intro h; rw [lastHitOff, lastHitOff, ih (fun i hi => h i (by omega)), h n (by omega)]

/-- Concatenating two halves (`g0` on `[0, L0)`, `g1` on `[L0, L0 + L1)`). -/
def catDig (L0 : Nat) (g0 g1 : Nat → Nat) (i : Nat) : Nat := if i < L0 then g0 i else g1 (i - L0)

theorem cntHitF_cat (L0 : Nat) (g0 g1 : Nat → Nat) (t : Nat) : ∀ L1,
    cntHitF (catDig L0 g0 g1) t (L0 + L1) = cntHitF g0 t L0 + cntHitF g1 t L1 := by
  intro L1; induction L1 with
  | zero =>
    simp only [Nat.add_zero, cntHitF]
    exact cntHitF_congr t L0 (fun i hi => by simp [catDig, hi])
  | succ n ih =>
    rw [show L0 + (n + 1) = (L0 + n) + 1 by omega, cntHitF, ih, cntHitF]
    simp [catDig, show ¬ (L0 + n < L0) by omega, show L0 + n - L0 = n by omega, Nat.add_assoc]

theorem sumDigF_cat (L0 : Nat) (g0 g1 : Nat → Nat) : ∀ L1,
    sumDigF (catDig L0 g0 g1) (L0 + L1) = sumDigF g0 L0 + sumDigF g1 L1 := by
  intro L1; induction L1 with
  | zero =>
    simp only [Nat.add_zero, sumDigF]
    exact sumDigF_congr L0 (fun i hi => by simp [catDig, hi])
  | succ n ih =>
    rw [show L0 + (n + 1) = (L0 + n) + 1 by omega, sumDigF, ih, sumDigF]
    simp [catDig, show ¬ (L0 + n < L0) by omega, show L0 + n - L0 = n by omega, Nat.add_assoc]

theorem lastHitOff_cat (L0 : Nat) (g0 g1 : Nat → Nat) (t : Nat) : ∀ L1,
    lastHitOff (catDig L0 g0 g1) t 0 0 (L0 + L1) = lastHitOff g1 t L0 (lastHitOff g0 t 0 0 L0) L1 := by
  intro L1; induction L1 with
  | zero =>
    simp only [Nat.add_zero, lastHitOff]
    exact lastHitOff_congr t 0 0 L0 (fun i hi => by simp [catDig, hi])
  | succ n ih =>
    rw [show L0 + (n + 1) = (L0 + n) + 1 by omega, lastHitOff, ih, lastHitOff]
    simp [catDig, show ¬ (L0 + n < L0) by omega, show L0 + n - L0 = n by omega]

theorem cntHitF_zero_imp {g : Nat → Nat} {t : Nat} : ∀ n, cntHitF g t n = 0 → ∀ i < n, g i ≠ t := by
  intro n; induction n with
  | zero => intro _ i hi; omega
  | succ n ih =>
    intro h i hi
    rw [cntHitF] at h
    have h1 : cntHitF g t n = 0 := by omega
    have h2 : g n ≠ t := by intro he; rw [if_pos he] at h; omega
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact ih h1 i hlt
    · subst heq; exact h2

theorem find_range_none {g : Nat → Nat} {t : Nat} (n : Nat) (h : ∀ i < n, g i ≠ t) :
    (List.range n).find? (fun i => g i == t) = none := by
  rw [List.find?_eq_none]
  intro i hi
  simp [h i (List.mem_range.mp hi)]

/-- With at most one hit, the last hit (default `0`) is the first hit (default `0`). -/
theorem lastHitOff_eq_find (g : Nat → Nat) (t : Nat) : ∀ n, cntHitF g t n ≤ 1 →
    lastHitOff g t 0 0 n = ((List.range n).find? (fun i => g i == t)).getD 0 := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    rw [cntHitF] at h
    rw [lastHitOff, List.range_succ, List.find?_append]
    by_cases hn : g n = t
    · rw [if_pos hn] at h
      have h0 : cntHitF g t n = 0 := by omega
      rw [if_pos hn, find_range_none n (cntHitF_zero_imp n h0)]
      simp [hn]
    · rw [if_neg hn] at h
      rw [if_neg hn, ih (by omega)]
      cases hf : (List.range n).find? (fun i => g i == t) with
      | some c => rfl
      | none => simp [hn]

/-! ### 5.2 Bridging the B1 digest-carry unranked digits to `Codebook` / `SchemeCodec` -/

/-- First `L - 1` digits of `wotsDigitOf l x0 x1 dLast` equal `catDig (htL0 l) g0 g1`. -/
theorem wotsDigitOf_cat (l x0 x1 dLast : Nat) (i : Nat) (hi : i < htL l - 1) :
    wotsDigitOf l x0 x1 dLast i = catDig (htL0 l) (fun j => (x0 / htW l ^ j) % htW l)
      (fun j => (x1 / htW l ^ j) % htW l) i := by
  unfold wotsDigitOf catDig
  split_ifs <;> first | rfl | omega

private theorem sum_fin24_range (L : Nat) (hL : L ≤ 24) (f : Nat → Nat) (h0 : ∀ k, L ≤ k → f k = 0) :
    (∑ i : Fin 24, f i.val) = ∑ i ∈ Finset.range L, f i := by
  rw [Fin.sum_univ_eq_sum_range f 24, show (24 : Nat) = L + (24 - L) by omega, Finset.sum_range_add]
  have : (∑ x ∈ Finset.range (24 - L), f (L + x)) = 0 := Finset.sum_eq_zero fun x _ => h0 _ (by omega)
  rw [this, Nat.add_zero]

theorem wotsPrefSum_eq_sumDigF (l x0 x1 : Nat) :
    wotsPrefSum l x0 x1 = sumDigF (fun j => (x0 / htW l ^ j) % htW l) (htL0 l) +
      sumDigF (fun j => (x1 / htW l ^ j) % htW l) (htL1 l) := by
  have hL := htL_eq_l0_add_l1_add_one l
  have hLm1 : htL l - 1 = htL0 l + htL1 l := by omega
  unfold wotsPrefSum
  rw [← sumDigF_eq_sum, hLm1, ← sumDigF_cat]
  exact sumDigF_congr _ (fun i hi => wotsDigitOf_cat l x0 x1 0 i (by omega))

private theorem wotsStep1Count_eq_range (l : Nat) (v : WotsDigits) (g : Nat → Nat)
    (hv : ∀ i : Fin 24, (v i).val = g i.val) :
    wotsStep1Count l v = ∑ i ∈ Finset.range (htL l), (if g i = htW l - 2 then 1 else 0) := by
  have hL24 := htL_le_24 l
  unfold wotsStep1Count
  have h1 : (∑ i : Fin 24, if i.val < htL l ∧ (v i).val = htW l - 2 then 1 else 0) =
      ∑ i : Fin 24, if i.val < htL l ∧ g i.val = htW l - 2 then 1 else 0 :=
    Finset.sum_congr rfl fun i _ => by rw [hv i]
  rw [h1, Fin.sum_univ_eq_sum_range (fun i => if i < htL l ∧ g i = htW l - 2 then 1 else 0) 24]
  rw [show (24 : Nat) = htL l + (24 - htL l) by omega, Finset.sum_range_add]
  have h0 : (∑ x ∈ Finset.range (24 - htL l), if htL l + x < htL l ∧ g (htL l + x) = htW l - 2 then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => by rw [if_neg (by omega)]
  rw [h0, Nat.add_zero]
  exact Finset.sum_congr rfl fun i hi => by
    have hi' := Finset.mem_range.mp hi
    simp [hi']

theorem wotsStep1Count_unrankCarry {l x0 x1 : Nat} {v : WotsDigits}
    (hv : unrankWotsCarry l x0 x1 = some v) :
    wotsStep1Count l v =
      cntHitF (fun j => (x0 / htW l ^ j) % htW l) (htW l - 2) (htL0 l) +
      cntHitF (fun j => (x1 / htW l ^ j) % htW l) (htW l - 2) (htL1 l) +
      (if htV l - wotsPrefSum l x0 x1 = htW l - 2 then 1 else 0) := by
  have hv_val : ∀ i : Fin 24, (v i).val = wotsDigitOf l x0 x1 (htV l - wotsPrefSum l x0 x1) i.val := by
    unfold unrankWotsCarry at hv; dsimp only at hv
    by_cases hok : wotsPrefSum l x0 x1 ≤ htV l ∧ htV l - wotsPrefSum l x0 x1 < htW l
    · rw [dif_pos hok] at hv; injection hv with hv'; intro i; rw [← hv']
    · rw [dif_neg hok] at hv; cases hv
  have hL := htL_eq_l0_add_l1_add_one l
  have hLm1 : htL l - 1 = htL0 l + htL1 l := by omega
  rw [wotsStep1Count_eq_range l v (wotsDigitOf l x0 x1 (htV l - wotsPrefSum l x0 x1)) hv_val]
  have hsplit : ∑ i ∈ Finset.range (htL l),
      (if wotsDigitOf l x0 x1 (htV l - wotsPrefSum l x0 x1) i = htW l - 2 then 1 else 0) =
      (∑ i ∈ Finset.range (htL l - 1),
        (if wotsDigitOf l x0 x1 (htV l - wotsPrefSum l x0 x1) i = htW l - 2 then 1 else 0)) +
      (if wotsDigitOf l x0 x1 (htV l - wotsPrefSum l x0 x1) (htL l - 1) = htW l - 2 then 1 else 0) := by
    conv_lhs => rw [show htL l = (htL l - 1) + 1 by omega]
    exact Finset.sum_range_succ _ (htL l - 1)
  rw [hsplit]
  have hdg : wotsDigitOf l x0 x1 (htV l - wotsPrefSum l x0 x1) (htL l - 1) = htV l - wotsPrefSum l x0 x1 := by
    unfold wotsDigitOf; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
  rw [hdg]; congr 1
  rw [← cntHitF_cat, ← hLm1, cntHitF_eq_sum]
  apply Finset.sum_congr rfl; intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [wotsDigitOf_cat l x0 x1 _ i hi']

theorem step1Idx_unrankCarry {l x0 x1 : Nat} {v : WotsDigits}
    (hv : unrankWotsCarry l x0 x1 = some v) (hcnt : wotsStep1Count l v ≤ 1) :
    Scheme.step1Idx l v =
      if htV l - wotsPrefSum l x0 x1 = htW l - 2 then htL l - 1
      else lastHitOff (fun j => (x1 / htW l ^ j) % htW l) (htW l - 2) (htL0 l)
        (lastHitOff (fun j => (x0 / htW l ^ j) % htW l) (htW l - 2) 0 0 (htL0 l)) (htL1 l) := by
  have hv_val : ∀ i : Fin 24, (v i).val = wotsDigitOf l x0 x1 (htV l - wotsPrefSum l x0 x1) i.val := by
    have hv' := hv; unfold unrankWotsCarry at hv'; dsimp only at hv'
    by_cases hok : wotsPrefSum l x0 x1 ≤ htV l ∧ htV l - wotsPrefSum l x0 x1 < htW l
    · rw [dif_pos hok] at hv'; injection hv' with hv''; intro i; rw [← hv'']
    · rw [dif_neg hok] at hv'; cases hv'
  have hL := htL_eq_l0_add_l1_add_one l
  have hLm1 : htL l - 1 = htL0 l + htL1 l := by omega
  have hL24 := htL_le_24 l
  set dLast := htV l - wotsPrefSum l x0 x1
  set G : Nat → Nat := fun i => wotsDigitOf l x0 x1 dLast i
  have hGcat : ∀ i < htL l - 1, G i = catDig (htL0 l) (fun j => (x0 / htW l ^ j) % htW l)
      (fun j => (x1 / htW l ^ j) % htW l) i := fun i hi => wotsDigitOf_cat l x0 x1 dLast i hi
  have hGlast : G (htL l - 1) = dLast := by
    unfold G wotsDigitOf; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hcntG : cntHitF G (htW l - 2) (htL l) ≤ 1 := by
    rw [show htL l = (htL l - 1) + 1 by omega, cntHitF, hGlast,
        cntHitF_congr (htW l - 2) (htL l - 1) hGcat, hLm1, cntHitF_cat]
    have := wotsStep1Count_unrankCarry hv
    dsimp only [dLast]; omega
  have hstep : Scheme.step1Idx l v =
      ((List.range (htL l)).find? (fun i => G i == htW l - 2)).getD 0 := by
    unfold Scheme.step1Idx
    congr 1
    apply List.find?_congr
    intro i hi
    have hi' := List.mem_range.mp hi
    simp only [Scheme.htVf, show i < 24 by omega, ↓reduceDIte]
    rw [hv_val ⟨i, by omega⟩]
  rw [hstep, ← lastHitOff_eq_find G (htW l - 2) (htL l) hcntG]
  rw [show htL l = (htL l - 1) + 1 by omega, lastHitOff, Nat.zero_add, hGlast]
  split_ifs with heq
  · rfl
  · rw [lastHitOff_congr (htW l - 2) 0 0 (htL l - 1) hGcat, hLm1, lastHitOff_cat]

/-! ### 5.3 Machine: blocks, frame, and the two digit loops -/

/-- Exact set of registers clobbered by `decode_wots` (`t0..t6`, `a0..a7`). -/
def decodeWotsClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

/-- Memory range written by `decode_wots`: `ADDR_DIGITS[0..24)` inside `[0x1300, 0x1318)`. -/
def decodeWotsMem : List (Nat × Nat) := [(0x1300, 0x1318)]

private theorem decode_sb_x14_x31_0 : decodeInstruction 0x01f70023#32 = some (.base (.SB .x14 .x31 0#12)) := rfl

private theorem setByte_digits_wotsMem (s : MachineState) {n : Nat} (hn : n < 24) (b : BitVec 8) :
    MemEqOutside decodeWotsMem s (s.setByte (ADDR_DIGITS + BitVec.ofNat 64 n) b) := by
  apply setByte_memEqOutside
  intro addr haddr heq
  have h1 := haddr (0x1300, 0x1318) (by simp [decodeWotsMem])
  rw [heq, alignToDword_toNat, show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega)] at h1
  omega

private def dwBlkA0 : List (BitVec 32) := (decodeWotsCode.drop 59).take 3
private def dwBlkB0 : List (BitVec 32) := (decodeWotsCode.drop 63).take 1
private def dwBlkC0 : List (BitVec 32) := (decodeWotsCode.drop 64).take 2
private def dwBlkD0 : List (BitVec 32) := (decodeWotsCode.drop 66).take 3
shrincs_block dwSymA0 := symRun {} dwBlkA0 0x1000#64 6
shrincs_block dwSymB0 := symRun {} dwBlkB0 0x1000#64 4
shrincs_block dwSymC0 := symRun {} dwBlkC0 0x1000#64 4
shrincs_block dwSymD0 := symRun {} dwBlkD0 0x1000#64 6
private theorem dwIndepA0 : allPcIndep dwBlkA0 = true := rfl
private theorem dwIndepB0 : allPcIndep dwBlkB0 = true := rfl
private theorem dwIndepC0 : allPcIndep dwBlkC0 = true := rfl
private theorem dwIndepD0 : allPcIndep dwBlkD0 = true := rfl
private theorem dwPresA0 : regFilePreserved [.x14, .x29, .x31] dwSymA0.res.st.regs = true := rfl
private theorem dwPresB0 : regFilePreserved [] dwSymB0.res.st.regs = true := rfl
private theorem dwPresC0 : regFilePreserved [.x16, .x17] dwSymC0.res.st.regs = true := rfl
private theorem dwPresD0 : regFilePreserved [.x7, .x30] dwSymD0.res.st.regs = true := rfl
private theorem dwMemA0 : dwSymA0.res.st.mem = [] := rfl
private theorem dwMemB0 : dwSymB0.res.st.mem = [] := rfl
private theorem dwMemC0 : dwSymC0.res.st.mem = [] := rfl
private theorem dwMemD0 : dwSymD0.res.st.mem = [] := rfl

/-- Digit loop 0 of `decode_wots` (`words 59..68`, exits at `word 69`). -/
private theorem dw_loop0_spec {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWotsCode)
    (w Lp off x : Nat) (hw2 : 2 ≤ w) (hw80 : w ≤ 80) (hoff : off + Lp ≤ 24) (hx : x < 2 ^ 64)
    (acc0 cnt0 init : Nat) :
    ∀ (rem k : Nat) (s : MachineState),
      k + rem = Lp → 1 ≤ rem →
      s.pc = base + BitVec.ofNat 64 (4 * 59) →
      s.getReg .x6 = ADDR_DIGITS + BitVec.ofNat 64 off →
      s.getReg .x7 = BitVec.ofNat 64 (x / w ^ k) →
      s.getReg .x10 = BitVec.ofNat 64 w →
      s.getReg .x11 = BitVec.ofNat 64 Lp →
      s.getReg .x15 = BitVec.ofNat 64 (w - 2) →
      s.getReg .x29 = BitVec.ofNat 64 (acc0 + sumDigF (fun j => (x / w ^ j) % w) k) →
      s.getReg .x16 = BitVec.ofNat 64 (cnt0 + cntHitF (fun j => (x / w ^ j) % w) (w - 2) k) →
      s.getReg .x17 = ADDR_DIGITS + BitVec.ofNat 64 (lastHitOff (fun j => (x / w ^ j) % w) (w - 2) off init k) →
      s.getReg .x30 = BitVec.ofNat 64 k →
      ∃ (t : MachineState) (n : Nat),
        Steps image s n (n + 6 * rem) t ∧ 8 * rem ≤ n ∧ n ≤ 10 * rem ∧
        t.pc = base + BitVec.ofNat 64 (4 * 69) ∧
        t.getReg .x29 = BitVec.ofNat 64 (acc0 + sumDigF (fun j => (x / w ^ j) % w) Lp) ∧
        t.getReg .x16 = BitVec.ofNat 64 (cnt0 + cntHitF (fun j => (x / w ^ j) % w) (w - 2) Lp) ∧
        t.getReg .x17 = ADDR_DIGITS + BitVec.ofNat 64 (lastHitOff (fun j => (x / w ^ j) % w) (w - 2) off init Lp) ∧
        t.getReg .x30 = BitVec.ofNat 64 Lp ∧
        (∀ j, k ≤ j → j < Lp → (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 (off + j))).toNat = (x / w ^ j) % w) ∧
        (∀ idx < off + k, t.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) =
          s.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx)) ∧
        RegsPreserved [.x7, .x14, .x16, .x17, .x29, .x30, .x31] s t ∧
        MemEqOutside decodeWotsMem s t := by
  have hw0 : 0 < w := by omega
  have hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 59)) dwBlkA0 := CodeAt.sub hcode 59 3 (by decide)
  have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 63)) dwBlkB0 := CodeAt.sub hcode 63 1 (by decide)
  have hsubC : CodeAt image (base + BitVec.ofNat 64 (4 * 64)) dwBlkC0 := CodeAt.sub hcode 64 2 (by decide)
  have hsubD : CodeAt image (base + BitVec.ofNat 64 (4 * 66)) dwBlkD0 := CodeAt.sub hcode 66 3 (by decide)
  have hsb_code : decodeWotsCode[62]? = some 0x01f70023#32 := rfl
  intro rem
  induction rem with
  | zero => intro k s _ hpos; omega
  | succ rem ih =>
    intro k s hkr _ hpc hx6 hxr hx10 hxb hx15 hx29 hx16 hx17 hx30
    set g : Nat → Nat := fun j => (x / w ^ j) % w with hg
    have hwk64 : x / w ^ k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
    set d := (x / w ^ k) % w with hd
    have hd_lt : d < w := Nat.mod_lt _ hw0
    have hgk : g k = d := rfl
    -- A: remu t6; add t4; add a4
    have hstA := symRun_reloc dwSymA0 dwIndepA0 hsubA s hpc trivial
    set s1 := dwSymA0.res.st.toState s
      (dwSymA0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 59) - 0x1000#64)) with hs1
    have hregs1 : RegsPreserved [.x14, .x29, .x31] s s1 := SymState.regsPreserved dwPresA0 s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil dwMemA0 s _
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 62) := by
      simp only [hs1, SymState.toState_pc, dwSymA0.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 59)) 0xc#64
    have hrem_bv : rv64_remu (BitVec.ofNat 64 (x / w ^ k)) (BitVec.ofNat 64 w) = BitVec.ofNat 64 d :=
      rv64_remu_ofNat _ _ hwk64 hw0 (by omega)
    have hs1_x31 : s1.getReg .x31 = BitVec.ofNat 64 d := by
      simp only [hs1, SymState.toState_getReg, dwSymA0.res, RegFile.get, E.eval, BinOp.eval, hxr, hx10, hrem_bv]
    have hsum1 : acc0 + sumDigF g (k + 1) = (acc0 + sumDigF g k) + d := by
      simp only [sumDigF, hgk]; omega
    have hs1_x29 : s1.getReg .x29 = BitVec.ofNat 64 (acc0 + sumDigF g (k + 1)) := by
      simp only [hs1, SymState.toState_getReg, dwSymA0.res, RegFile.get, E.eval, BinOp.eval, hxr, hx10, hx29,
        hrem_bv, bv_ofNat_add, hsum1]
    have hs1_x14 : s1.getReg .x14 = ADDR_DIGITS + BitVec.ofNat 64 (off + k) := by
      simp only [hs1, SymState.toState_getReg, dwSymA0.res, RegFile.get, E.eval, BinOp.eval, hx6, hx30]
      rw [BitVec.add_assoc, bv_ofNat_add]
    -- sb t6, 0(a4)
    have hfetch_sb : fetch image s1 = some (.base (.SB .x14 .x31 0#12)) := by
      rw [CodeAt.fetch_at hcode 62 0x01f70023#32 hsb_code s1 hs1_pc, decode_sb_x14_x31_0]
    have hvalid_sb : accessValid (s1.getReg .x14 + signExtend12 0#12) 1 = true := by
      rw [hs1_x14, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact accessValid_digits_byte (by omega)
    have hstSb := Steps.of_sb hfetch_sb hvalid_sb
    set s2 := (s1.setByte (s1.getReg .x14 + signExtend12 0#12) ((s1.getReg .x31).truncate 8)).setPC
      (s1.pc + 4#64) with hs2
    have hregs2 : RegsPreserved [.x14, .x29, .x31] s s2 :=
      hregs1.trans ((setByte_regsPreserved [] s1 _ _).trans (setPC_regsPreserved [] _ _)
        (fun _ h => h) (by simp)) (fun _ h => h) (by simp)
    have hmem2_out : MemEqOutside decodeWotsMem s s2 := fun a ha => by
      have h1 := setByte_digits_wotsMem s1 (n := off + k) (by omega) ((s1.getReg .x31).truncate 8) a ha
      simp only [hs2, MachineState.getMem_setPC, hs1_x14, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact h1.trans (hmem1 a)
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 63) := by
      simp only [hs2, pc_setPC, hs1_pc]
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
    have hs2_byte_eq : (s2.getByte (ADDR_DIGITS + BitVec.ofNat 64 (off + k))).toNat = d := by
      simp only [hs2, getByte_setPC, hs1_x14, hs1_x31, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [getByte_setByte_eq, bv_truncate8_ofNat_toNat (by omega)]
    have hs2_byte_ne : ∀ idx < 24, idx ≠ off + k →
        s2.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) := by
      intro idx hidx hne
      simp only [hs2, getByte_setPC, hs1_x14, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [getByte_setByte_ne _ _ _ _ (digits_addr_ne hidx (by omega) hne)]
      unfold MachineState.getByte; rw [hmem1]
    have hs2_x31 : s2.getReg .x31 = BitVec.ofNat 64 d := by
      rw [show s2.getReg .x31 = s1.getReg .x31 from rfl, hs1_x31]
    have hs2_x14 : s2.getReg .x14 = ADDR_DIGITS + BitVec.ofNat 64 (off + k) := by
      rw [show s2.getReg .x14 = s1.getReg .x14 from rfl, hs1_x14]
    have hs2_x15 : s2.getReg .x15 = BitVec.ofNat 64 (w - 2) := (hregs2 .x15 (by decide)).trans hx15
    have hs2_x16 : s2.getReg .x16 = BitVec.ofNat 64 (cnt0 + cntHitF g (w - 2) k) := (hregs2 .x16 (by decide)).trans hx16
    have hs2_x17 : s2.getReg .x17 = ADDR_DIGITS + BitVec.ofNat 64 (lastHitOff g (w - 2) off init k) :=
      (hregs2 .x17 (by decide)).trans hx17
    -- B (+ C): step-1 bookkeeping
    have hmid : ∃ (u : MachineState) (nBC : Nat), Steps image s2 nBC nBC u ∧ (nBC = 1 ∨ nBC = 3) ∧
        u.pc = base + BitVec.ofNat 64 (4 * 66) ∧
        u.getReg .x16 = BitVec.ofNat 64 (cnt0 + cntHitF g (w - 2) (k + 1)) ∧
        u.getReg .x17 = ADDR_DIGITS + BitVec.ofNat 64 (lastHitOff g (w - 2) off init (k + 1)) ∧
        RegsPreserved [.x16, .x17] s2 u ∧ (∀ a, u.getMem a = s2.getMem a) := by
      have hstB := symRun_reloc dwSymB0 dwIndepB0 hsubB s2 hs2_pc trivial
      set u1 := dwSymB0.res.st.toState s2
        (dwSymB0.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 63) - 0x1000#64)) with hu1
      have hregsB : RegsPreserved [] s2 u1 := SymState.regsPreserved dwPresB0 s2 _
      have hmemB : ∀ a, u1.getMem a = s2.getMem a := SymState.memEq_of_nil dwMemB0 s2 _
      by_cases hhit : d = w - 2
      · have hcmp : (BitVec.ofNat 64 d != BitVec.ofNat 64 (w - 2)) = false := by rw [hhit]; simp
        have hu1_pc : u1.pc = base + BitVec.ofNat 64 (4 * 64) := by
          simp only [hu1, SymState.toState_pc, dwSymB0.res, E.eval, CmpOp.eval, hs2_x31, hs2_x15, hcmp,
            Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 63)) 4#64
        have hstC := symRun_reloc dwSymC0 dwIndepC0 hsubC u1 hu1_pc trivial
        set u2 := dwSymC0.res.st.toState u1
          (dwSymC0.res.pc.eval u1 + (base + BitVec.ofNat 64 (4 * 64) - 0x1000#64)) with hu2
        refine ⟨u2, 3, Steps.of_eq (hstB.trans hstC) rfl rfl, Or.inr rfl, ?_, ?_, ?_,
          hregsB.trans (SymState.regsPreserved dwPresC0 u1 _) (by simp) (fun _ h => h),
          fun a => (SymState.memEq_of_nil dwMemC0 u1 _ a).trans (hmemB a)⟩
        · simp only [hu2, SymState.toState_pc, dwSymC0.res, E.eval]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 64)) 8#64
        · have h16 : u1.getReg .x16 = BitVec.ofNat 64 (cnt0 + cntHitF g (w - 2) k) :=
            (hregsB .x16 (by simp)).trans hs2_x16
          simp only [hu2, SymState.toState_getReg, dwSymC0.res, RegFile.get, E.eval, BinOp.eval, h16]
          rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
          congr 1; simp only [cntHitF, hgk, hhit, ↓reduceIte]; omega
        · have h14 : u1.getReg .x14 = ADDR_DIGITS + BitVec.ofNat 64 (off + k) :=
            (hregsB .x14 (by simp)).trans hs2_x14
          simp only [hu2, SymState.toState_getReg, dwSymC0.res, RegFile.get, E.eval, BinOp.eval, h14]
          simp only [lastHitOff, hgk, hhit, ↓reduceIte]
      · have hne64 : BitVec.ofNat 64 d ≠ BitVec.ofNat 64 (w - 2) := by
          intro h; apply hhit
          have := congrArg BitVec.toNat h
          rwa [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
        have hcmp : (BitVec.ofNat 64 d != BitVec.ofNat 64 (w - 2)) = true := bne_iff_ne.mpr hne64
        refine ⟨u1, 1, hstB, Or.inl rfl, ?_, ?_, ?_, hregsB.mono (by simp), hmemB⟩
        · simp only [hu1, SymState.toState_pc, dwSymB0.res, E.eval, CmpOp.eval, hs2_x31, hs2_x15, hcmp,
            ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 63)) 0xc#64
        · rw [hregsB .x16 (by simp), hs2_x16]; congr 2; simp only [cntHitF, hgk, hhit, ↓reduceIte]; omega
        · rw [hregsB .x17 (by simp), hs2_x17]; simp only [lastHitOff, hgk, hhit, ↓reduceIte]
    obtain ⟨u, nBC, hstBC, hnBC, hu_pc, hu_x16, hu_x17, hregsBC, hmemBC⟩ := hmid
    -- D: divu; addi t5; blt
    have hstD := symRun_reloc dwSymD0 dwIndepD0 hsubD u hu_pc trivial
    set s3 := dwSymD0.res.st.toState u
      (dwSymD0.res.pc.eval u + (base + BitVec.ofNat 64 (4 * 66) - 0x1000#64)) with hs3
    have hregsU : RegsPreserved [.x14, .x16, .x17, .x29, .x31] s u :=
      hregs2.trans hregsBC (by decide) (by decide)
    have hregs3 : RegsPreserved [.x7, .x14, .x16, .x17, .x29, .x30, .x31] s s3 :=
      hregsU.trans (SymState.regsPreserved dwPresD0 u _) (by decide) (by decide)
    have hmem3_eq : ∀ a, s3.getMem a = s2.getMem a := fun a =>
      (SymState.memEq_of_nil dwMemD0 u _ a).trans (hmemBC a)
    have hmem3_out : MemEqOutside decodeWotsMem s s3 := fun a ha => (hmem3_eq a).trans (hmem2_out a ha)
    have hu_xr : u.getReg .x7 = BitVec.ofNat 64 (x / w ^ k) := (hregsU .x7 (by decide)).trans hxr
    have hu_x10 : u.getReg .x10 = BitVec.ofNat 64 w := (hregsU .x10 (by decide)).trans hx10
    have hu_xb : u.getReg .x11 = BitVec.ofNat 64 Lp := (hregsU .x11 (by decide)).trans hxb
    have hu_x30 : u.getReg .x30 = BitVec.ofNat 64 k := (hregsU .x30 (by decide)).trans hx30
    have hs3_xr : s3.getReg .x7 = BitVec.ofNat 64 (x / w ^ (k + 1)) := by
      simp only [hs3, SymState.toState_getReg, dwSymD0.res, RegFile.get, E.eval, BinOp.eval, hu_xr, hu_x10]
      rw [rv64_divu_ofNat _ _ hwk64 hw0 (by omega), Nat.div_div_eq_div_mul, ← pow_succ]
    have hk_add : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
    have hs3_x30 : s3.getReg .x30 = BitVec.ofNat 64 (k + 1) := by
      simp only [hs3, SymState.toState_getReg, dwSymD0.res, RegFile.get, E.eval, BinOp.eval, hu_x30, hk_add]
    have hpD : RegsPreserved [.x7, .x30] u s3 := SymState.regsPreserved dwPresD0 u _
    have hs3_x29 : s3.getReg .x29 = BitVec.ofNat 64 (acc0 + sumDigF g (k + 1)) := by
      rw [hpD .x29 (by decide), hregsBC .x29 (by decide)]; exact hs1_x29
    have hs3_x16 : s3.getReg .x16 = BitVec.ofNat 64 (cnt0 + cntHitF g (w - 2) (k + 1)) := by
      rw [hpD .x16 (by decide)]; exact hu_x16
    have hs3_x17 : s3.getReg .x17 = ADDR_DIGITS + BitVec.ofNat 64 (lastHitOff g (w - 2) off init (k + 1)) := by
      rw [hpD .x17 (by decide)]; exact hu_x17
    have hbr : BitVec.slt (BitVec.ofNat 64 (k + 1)) (BitVec.ofNat 64 Lp) = decide (k + 1 < Lp) :=
      bv_ofNat_slt (by omega) (by omega)
    have hst_iter : Steps image s (7 + nBC) (7 + nBC + 6) s3 :=
      Steps.of_eq (((hstA.trans hstSb).trans hstBC).trans hstD) (by simp only [dwSymA0.res, dwSymD0.res] <;> omega)
        (by simp only [dwSymA0.res, dwSymD0.res] <;> omega)
    have hbyte_k : (s3.getByte (ADDR_DIGITS + BitVec.ofNat 64 (off + k))).toNat = d := by
      unfold MachineState.getByte; rw [hmem3_eq]; exact hs2_byte_eq
    have hbyte_ne : ∀ idx < 24, idx ≠ off + k →
        s3.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) := by
      intro idx hidx hne
      unfold MachineState.getByte; rw [hmem3_eq]; exact hs2_byte_ne idx hidx hne
    cases rem with
    | zero =>
      have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 69) := by
        simp only [hs3, SymState.toState_pc, dwSymD0.res, E.eval, BinOp.eval, CmpOp.eval, hu_x30, hu_xb, hk_add,
          hbr, show ¬ (k + 1 < Lp) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 66)) 0xc#64
      have hkL : k + 1 = Lp := by omega
      refine ⟨s3, 7 + nBC, by simpa using hst_iter, by omega, by omega, hs3_pc,
        by rw [hs3_x29, hkL], by rw [hs3_x16, hkL], by rw [hs3_x17, hkL], by rw [hs3_x30, hkL], ?_, ?_, hregs3, hmem3_out⟩
      · intro j hj1 hj2
        have hjk : j = k := by omega
        subst hjk; exact hbyte_k
      · intro idx hidx; exact hbyte_ne idx (by omega) (by omega)
    | succ rem' =>
      have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 59) := by
        simp only [hs3, SymState.toState_pc, dwSymD0.res, E.eval, BinOp.eval, CmpOp.eval, hu_x30, hu_xb, hk_add,
          hbr, show k + 1 < Lp by omega, decide_true, ↓reduceIte]
        simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 66)) 0xffffffffffffffe4#64
      obtain ⟨t, n', hstTail, hn1, hn2, htpc, htx29, htx16, htx17, htx30, htbytes, htprev, hrtail, hmtail⟩ :=
        ih (k + 1) s3 (by omega) (by omega) hs3_pc
          ((hregs3 .x6 (by decide)).trans hx6) hs3_xr
          ((hregs3 .x10 (by decide)).trans hx10) ((hregs3 .x11 (by decide)).trans hxb)
          ((hregs3 .x15 (by decide)).trans hx15) hs3_x29 hs3_x16 hs3_x17 hs3_x30
      refine ⟨t, (7 + nBC) + n', Steps.of_eq (hst_iter.trans hstTail) rfl (by omega), by omega, by omega,
        htpc, htx29, htx16, htx17, htx30, ?_, ?_, hregs3.trans hrtail (fun _ h => h) (fun _ h => h), hmem3_out.trans hmtail⟩
      · intro j hj1 hj2
        rcases Nat.eq_or_lt_of_le hj1 with hjk | hjk
        · subst hjk
          rw [htprev (off + k) (by omega)]; exact hbyte_k
        · exact htbytes j (by omega) hj2
      · intro idx hidx
        rw [htprev idx (by omega)]
        exact hbyte_ne idx (by omega) (by omega)

private def dwBlkA1 : List (BitVec 32) := (decodeWotsCode.drop 69).take 3
private def dwBlkB1 : List (BitVec 32) := (decodeWotsCode.drop 73).take 1
private def dwBlkC1 : List (BitVec 32) := (decodeWotsCode.drop 74).take 2
private def dwBlkD1 : List (BitVec 32) := (decodeWotsCode.drop 76).take 3
shrincs_block dwSymA1 := symRun {} dwBlkA1 0x1000#64 6
shrincs_block dwSymB1 := symRun {} dwBlkB1 0x1000#64 4
shrincs_block dwSymC1 := symRun {} dwBlkC1 0x1000#64 4
shrincs_block dwSymD1 := symRun {} dwBlkD1 0x1000#64 6
private theorem dwIndepA1 : allPcIndep dwBlkA1 = true := rfl
private theorem dwIndepB1 : allPcIndep dwBlkB1 = true := rfl
private theorem dwIndepC1 : allPcIndep dwBlkC1 = true := rfl
private theorem dwIndepD1 : allPcIndep dwBlkD1 = true := rfl
private theorem dwPresA1 : regFilePreserved [.x14, .x29, .x31] dwSymA1.res.st.regs = true := rfl
private theorem dwPresB1 : regFilePreserved [] dwSymB1.res.st.regs = true := rfl
private theorem dwPresC1 : regFilePreserved [.x16, .x17] dwSymC1.res.st.regs = true := rfl
private theorem dwPresD1 : regFilePreserved [.x28, .x30] dwSymD1.res.st.regs = true := rfl
private theorem dwMemA1 : dwSymA1.res.st.mem = [] := rfl
private theorem dwMemB1 : dwSymB1.res.st.mem = [] := rfl
private theorem dwMemC1 : dwSymC1.res.st.mem = [] := rfl
private theorem dwMemD1 : dwSymD1.res.st.mem = [] := rfl

/-- Digit loop 1 of `decode_wots` (`words 50..59`, exits at `word 60`): digit `j` of `x` (base `w`) is
    stored at `DIGITS[off + j]`, summed into `t4`, counted into `a6` when `= w - 2`, whose address goes to `a7`. -/
private theorem dw_loop1_spec {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWotsCode)
    (w Lp off x : Nat) (hw2 : 2 ≤ w) (hw80 : w ≤ 80) (hoff : off + Lp ≤ 24) (hx : x < 2 ^ 64)
    (acc0 cnt0 init : Nat) :
    ∀ (rem k : Nat) (s : MachineState),
      k + rem = Lp → 1 ≤ rem →
      s.pc = base + BitVec.ofNat 64 (4 * 69) →
      s.getReg .x6 = ADDR_DIGITS →
      s.getReg .x28 = BitVec.ofNat 64 (x / w ^ k) →
      s.getReg .x10 = BitVec.ofNat 64 w →
      s.getReg .x12 = BitVec.ofNat 64 (off + Lp) →
      s.getReg .x15 = BitVec.ofNat 64 (w - 2) →
      s.getReg .x29 = BitVec.ofNat 64 (acc0 + sumDigF (fun j => (x / w ^ j) % w) k) →
      s.getReg .x16 = BitVec.ofNat 64 (cnt0 + cntHitF (fun j => (x / w ^ j) % w) (w - 2) k) →
      s.getReg .x17 = ADDR_DIGITS + BitVec.ofNat 64 (lastHitOff (fun j => (x / w ^ j) % w) (w - 2) off init k) →
      s.getReg .x30 = BitVec.ofNat 64 (off + k) →
      ∃ (t : MachineState) (n : Nat),
        Steps image s n (n + 6 * rem) t ∧ 8 * rem ≤ n ∧ n ≤ 10 * rem ∧
        t.pc = base + BitVec.ofNat 64 (4 * 79) ∧
        t.getReg .x29 = BitVec.ofNat 64 (acc0 + sumDigF (fun j => (x / w ^ j) % w) Lp) ∧
        t.getReg .x16 = BitVec.ofNat 64 (cnt0 + cntHitF (fun j => (x / w ^ j) % w) (w - 2) Lp) ∧
        t.getReg .x17 = ADDR_DIGITS + BitVec.ofNat 64 (lastHitOff (fun j => (x / w ^ j) % w) (w - 2) off init Lp) ∧
        (∀ j, k ≤ j → j < Lp → (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 (off + j))).toNat = (x / w ^ j) % w) ∧
        (∀ idx < off + k, t.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) =
          s.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx)) ∧
        RegsPreserved [.x28, .x14, .x16, .x17, .x29, .x30, .x31] s t ∧
        MemEqOutside decodeWotsMem s t := by
  have hw0 : 0 < w := by omega
  have hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 69)) dwBlkA1 := CodeAt.sub hcode 69 3 (by decide)
  have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 73)) dwBlkB1 := CodeAt.sub hcode 73 1 (by decide)
  have hsubC : CodeAt image (base + BitVec.ofNat 64 (4 * 74)) dwBlkC1 := CodeAt.sub hcode 74 2 (by decide)
  have hsubD : CodeAt image (base + BitVec.ofNat 64 (4 * 76)) dwBlkD1 := CodeAt.sub hcode 76 3 (by decide)
  have hsb_code : decodeWotsCode[72]? = some 0x01f70023#32 := rfl
  intro rem
  induction rem with
  | zero => intro k s _ hpos; omega
  | succ rem ih =>
    intro k s hkr _ hpc hx6 hxr hx10 hxb hx15 hx29 hx16 hx17 hx30
    set g : Nat → Nat := fun j => (x / w ^ j) % w with hg
    have hwk64 : x / w ^ k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
    set d := (x / w ^ k) % w with hd
    have hd_lt : d < w := Nat.mod_lt _ hw0
    have hgk : g k = d := rfl
    -- A: remu t6; add t4; add a4
    have hstA := symRun_reloc dwSymA1 dwIndepA1 hsubA s hpc trivial
    set s1 := dwSymA1.res.st.toState s
      (dwSymA1.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 69) - 0x1000#64)) with hs1
    have hregs1 : RegsPreserved [.x14, .x29, .x31] s s1 := SymState.regsPreserved dwPresA1 s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil dwMemA1 s _
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 72) := by
      simp only [hs1, SymState.toState_pc, dwSymA1.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 69)) 0xc#64
    have hrem_bv : rv64_remu (BitVec.ofNat 64 (x / w ^ k)) (BitVec.ofNat 64 w) = BitVec.ofNat 64 d :=
      rv64_remu_ofNat _ _ hwk64 hw0 (by omega)
    have hs1_x31 : s1.getReg .x31 = BitVec.ofNat 64 d := by
      simp only [hs1, SymState.toState_getReg, dwSymA1.res, RegFile.get, E.eval, BinOp.eval, hxr, hx10, hrem_bv]
    have hsum1 : acc0 + sumDigF g (k + 1) = (acc0 + sumDigF g k) + d := by
      simp only [sumDigF, hgk]; omega
    have hs1_x29 : s1.getReg .x29 = BitVec.ofNat 64 (acc0 + sumDigF g (k + 1)) := by
      simp only [hs1, SymState.toState_getReg, dwSymA1.res, RegFile.get, E.eval, BinOp.eval, hxr, hx10, hx29,
        hrem_bv, bv_ofNat_add, hsum1]
    have hs1_x14 : s1.getReg .x14 = ADDR_DIGITS + BitVec.ofNat 64 (off + k) := by
      simp only [hs1, SymState.toState_getReg, dwSymA1.res, RegFile.get, E.eval, BinOp.eval, hx6, hx30]
    -- sb t6, 0(a4)
    have hfetch_sb : fetch image s1 = some (.base (.SB .x14 .x31 0#12)) := by
      rw [CodeAt.fetch_at hcode 72 0x01f70023#32 hsb_code s1 hs1_pc, decode_sb_x14_x31_0]
    have hvalid_sb : accessValid (s1.getReg .x14 + signExtend12 0#12) 1 = true := by
      rw [hs1_x14, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact accessValid_digits_byte (by omega)
    have hstSb := Steps.of_sb hfetch_sb hvalid_sb
    set s2 := (s1.setByte (s1.getReg .x14 + signExtend12 0#12) ((s1.getReg .x31).truncate 8)).setPC
      (s1.pc + 4#64) with hs2
    have hregs2 : RegsPreserved [.x14, .x29, .x31] s s2 :=
      hregs1.trans ((setByte_regsPreserved [] s1 _ _).trans (setPC_regsPreserved [] _ _)
        (fun _ h => h) (by simp)) (fun _ h => h) (by simp)
    have hmem2_out : MemEqOutside decodeWotsMem s s2 := fun a ha => by
      have h1 := setByte_digits_wotsMem s1 (n := off + k) (by omega) ((s1.getReg .x31).truncate 8) a ha
      simp only [hs2, MachineState.getMem_setPC, hs1_x14, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact h1.trans (hmem1 a)
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 73) := by
      simp only [hs2, pc_setPC, hs1_pc]
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
    have hs2_byte_eq : (s2.getByte (ADDR_DIGITS + BitVec.ofNat 64 (off + k))).toNat = d := by
      simp only [hs2, getByte_setPC, hs1_x14, hs1_x31, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [getByte_setByte_eq, bv_truncate8_ofNat_toNat (by omega)]
    have hs2_byte_ne : ∀ idx < 24, idx ≠ off + k →
        s2.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) := by
      intro idx hidx hne
      simp only [hs2, getByte_setPC, hs1_x14, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [getByte_setByte_ne _ _ _ _ (digits_addr_ne hidx (by omega) hne)]
      unfold MachineState.getByte; rw [hmem1]
    have hs2_x31 : s2.getReg .x31 = BitVec.ofNat 64 d := by
      rw [show s2.getReg .x31 = s1.getReg .x31 from rfl, hs1_x31]
    have hs2_x14 : s2.getReg .x14 = ADDR_DIGITS + BitVec.ofNat 64 (off + k) := by
      rw [show s2.getReg .x14 = s1.getReg .x14 from rfl, hs1_x14]
    have hs2_x15 : s2.getReg .x15 = BitVec.ofNat 64 (w - 2) := (hregs2 .x15 (by decide)).trans hx15
    have hs2_x16 : s2.getReg .x16 = BitVec.ofNat 64 (cnt0 + cntHitF g (w - 2) k) := (hregs2 .x16 (by decide)).trans hx16
    have hs2_x17 : s2.getReg .x17 = ADDR_DIGITS + BitVec.ofNat 64 (lastHitOff g (w - 2) off init k) :=
      (hregs2 .x17 (by decide)).trans hx17
    -- B (+ C): step-1 bookkeeping
    have hmid : ∃ (u : MachineState) (nBC : Nat), Steps image s2 nBC nBC u ∧ (nBC = 1 ∨ nBC = 3) ∧
        u.pc = base + BitVec.ofNat 64 (4 * 76) ∧
        u.getReg .x16 = BitVec.ofNat 64 (cnt0 + cntHitF g (w - 2) (k + 1)) ∧
        u.getReg .x17 = ADDR_DIGITS + BitVec.ofNat 64 (lastHitOff g (w - 2) off init (k + 1)) ∧
        RegsPreserved [.x16, .x17] s2 u ∧ (∀ a, u.getMem a = s2.getMem a) := by
      have hstB := symRun_reloc dwSymB1 dwIndepB1 hsubB s2 hs2_pc trivial
      set u1 := dwSymB1.res.st.toState s2
        (dwSymB1.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 73) - 0x1000#64)) with hu1
      have hregsB : RegsPreserved [] s2 u1 := SymState.regsPreserved dwPresB1 s2 _
      have hmemB : ∀ a, u1.getMem a = s2.getMem a := SymState.memEq_of_nil dwMemB1 s2 _
      by_cases hhit : d = w - 2
      · have hcmp : (BitVec.ofNat 64 d != BitVec.ofNat 64 (w - 2)) = false := by rw [hhit]; simp
        have hu1_pc : u1.pc = base + BitVec.ofNat 64 (4 * 74) := by
          simp only [hu1, SymState.toState_pc, dwSymB1.res, E.eval, CmpOp.eval, hs2_x31, hs2_x15, hcmp,
            Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 73)) 4#64
        have hstC := symRun_reloc dwSymC1 dwIndepC1 hsubC u1 hu1_pc trivial
        set u2 := dwSymC1.res.st.toState u1
          (dwSymC1.res.pc.eval u1 + (base + BitVec.ofNat 64 (4 * 74) - 0x1000#64)) with hu2
        refine ⟨u2, 3, Steps.of_eq (hstB.trans hstC) rfl rfl, Or.inr rfl, ?_, ?_, ?_,
          hregsB.trans (SymState.regsPreserved dwPresC1 u1 _) (by simp) (fun _ h => h),
          fun a => (SymState.memEq_of_nil dwMemC1 u1 _ a).trans (hmemB a)⟩
        · simp only [hu2, SymState.toState_pc, dwSymC1.res, E.eval]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 74)) 8#64
        · have h16 : u1.getReg .x16 = BitVec.ofNat 64 (cnt0 + cntHitF g (w - 2) k) :=
            (hregsB .x16 (by simp)).trans hs2_x16
          simp only [hu2, SymState.toState_getReg, dwSymC1.res, RegFile.get, E.eval, BinOp.eval, h16]
          rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
          congr 1; simp only [cntHitF, hgk, hhit, ↓reduceIte]; omega
        · have h14 : u1.getReg .x14 = ADDR_DIGITS + BitVec.ofNat 64 (off + k) :=
            (hregsB .x14 (by simp)).trans hs2_x14
          simp only [hu2, SymState.toState_getReg, dwSymC1.res, RegFile.get, E.eval, BinOp.eval, h14]
          simp only [lastHitOff, hgk, hhit, ↓reduceIte]
      · have hne64 : BitVec.ofNat 64 d ≠ BitVec.ofNat 64 (w - 2) := by
          intro h; apply hhit
          have := congrArg BitVec.toNat h
          rwa [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
        have hcmp : (BitVec.ofNat 64 d != BitVec.ofNat 64 (w - 2)) = true := bne_iff_ne.mpr hne64
        refine ⟨u1, 1, hstB, Or.inl rfl, ?_, ?_, ?_, hregsB.mono (by simp), hmemB⟩
        · simp only [hu1, SymState.toState_pc, dwSymB1.res, E.eval, CmpOp.eval, hs2_x31, hs2_x15, hcmp,
            ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 73)) 0xc#64
        · rw [hregsB .x16 (by simp), hs2_x16]; congr 2; simp only [cntHitF, hgk, hhit, ↓reduceIte]; omega
        · rw [hregsB .x17 (by simp), hs2_x17]; simp only [lastHitOff, hgk, hhit, ↓reduceIte]
    obtain ⟨u, nBC, hstBC, hnBC, hu_pc, hu_x16, hu_x17, hregsBC, hmemBC⟩ := hmid
    -- D: divu; addi t5; blt
    have hstD := symRun_reloc dwSymD1 dwIndepD1 hsubD u hu_pc trivial
    set s3 := dwSymD1.res.st.toState u
      (dwSymD1.res.pc.eval u + (base + BitVec.ofNat 64 (4 * 76) - 0x1000#64)) with hs3
    have hregsU : RegsPreserved [.x14, .x16, .x17, .x29, .x31] s u :=
      hregs2.trans hregsBC (by decide) (by decide)
    have hregs3 : RegsPreserved [.x28, .x14, .x16, .x17, .x29, .x30, .x31] s s3 :=
      hregsU.trans (SymState.regsPreserved dwPresD1 u _) (by decide) (by decide)
    have hmem3_eq : ∀ a, s3.getMem a = s2.getMem a := fun a =>
      (SymState.memEq_of_nil dwMemD1 u _ a).trans (hmemBC a)
    have hmem3_out : MemEqOutside decodeWotsMem s s3 := fun a ha => (hmem3_eq a).trans (hmem2_out a ha)
    have hu_xr : u.getReg .x28 = BitVec.ofNat 64 (x / w ^ k) := (hregsU .x28 (by decide)).trans hxr
    have hu_x10 : u.getReg .x10 = BitVec.ofNat 64 w := (hregsU .x10 (by decide)).trans hx10
    have hu_xb : u.getReg .x12 = BitVec.ofNat 64 (off + Lp) := (hregsU .x12 (by decide)).trans hxb
    have hu_x30 : u.getReg .x30 = BitVec.ofNat 64 (off + k) := (hregsU .x30 (by decide)).trans hx30
    have hs3_xr : s3.getReg .x28 = BitVec.ofNat 64 (x / w ^ (k + 1)) := by
      simp only [hs3, SymState.toState_getReg, dwSymD1.res, RegFile.get, E.eval, BinOp.eval, hu_xr, hu_x10]
      rw [rv64_divu_ofNat _ _ hwk64 hw0 (by omega), Nat.div_div_eq_div_mul, ← pow_succ]
    have hk_add : BitVec.ofNat 64 (off + k) + 1#64 = BitVec.ofNat 64 (off + (k + 1)) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add, Nat.add_assoc]
    have hs3_x30 : s3.getReg .x30 = BitVec.ofNat 64 (off + (k + 1)) := by
      simp only [hs3, SymState.toState_getReg, dwSymD1.res, RegFile.get, E.eval, BinOp.eval, hu_x30, hk_add]
    have hpD : RegsPreserved [.x28, .x30] u s3 := SymState.regsPreserved dwPresD1 u _
    have hs3_x29 : s3.getReg .x29 = BitVec.ofNat 64 (acc0 + sumDigF g (k + 1)) := by
      rw [hpD .x29 (by decide), hregsBC .x29 (by decide)]; exact hs1_x29
    have hs3_x16 : s3.getReg .x16 = BitVec.ofNat 64 (cnt0 + cntHitF g (w - 2) (k + 1)) := by
      rw [hpD .x16 (by decide)]; exact hu_x16
    have hs3_x17 : s3.getReg .x17 = ADDR_DIGITS + BitVec.ofNat 64 (lastHitOff g (w - 2) off init (k + 1)) := by
      rw [hpD .x17 (by decide)]; exact hu_x17
    have hbr : BitVec.slt (BitVec.ofNat 64 (off + (k + 1))) (BitVec.ofNat 64 (off + Lp)) = decide (off + (k + 1) < off + Lp) :=
      bv_ofNat_slt (by omega) (by omega)
    have hst_iter : Steps image s (7 + nBC) (7 + nBC + 6) s3 :=
      Steps.of_eq (((hstA.trans hstSb).trans hstBC).trans hstD) (by simp only [dwSymA1.res, dwSymD1.res] <;> omega)
        (by simp only [dwSymA1.res, dwSymD1.res] <;> omega)
    have hbyte_k : (s3.getByte (ADDR_DIGITS + BitVec.ofNat 64 (off + k))).toNat = d := by
      unfold MachineState.getByte; rw [hmem3_eq]; exact hs2_byte_eq
    have hbyte_ne : ∀ idx < 24, idx ≠ off + k →
        s3.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) := by
      intro idx hidx hne
      unfold MachineState.getByte; rw [hmem3_eq]; exact hs2_byte_ne idx hidx hne
    cases rem with
    | zero =>
      have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 79) := by
        simp only [hs3, SymState.toState_pc, dwSymD1.res, E.eval, BinOp.eval, CmpOp.eval, hu_x30, hu_xb, hk_add,
          hbr, show ¬ (off + (k + 1) < off + Lp) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 76)) 0xc#64
      have hkL : k + 1 = Lp := by omega
      refine ⟨s3, 7 + nBC, by simpa using hst_iter, by omega, by omega, hs3_pc,
        by rw [hs3_x29, hkL], by rw [hs3_x16, hkL], by rw [hs3_x17, hkL], ?_, ?_, hregs3, hmem3_out⟩
      · intro j hj1 hj2
        have hjk : j = k := by omega
        subst hjk; exact hbyte_k
      · intro idx hidx; exact hbyte_ne idx (by omega) (by omega)
    | succ rem' =>
      have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 69) := by
        simp only [hs3, SymState.toState_pc, dwSymD1.res, E.eval, BinOp.eval, CmpOp.eval, hu_x30, hu_xb, hk_add,
          hbr, show off + (k + 1) < off + Lp by omega, decide_true, ↓reduceIte]
        simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 76)) 0xffffffffffffffe4#64
      obtain ⟨t, n', hstTail, hn1, hn2, htpc, htx29, htx16, htx17, htbytes, htprev, hrtail, hmtail⟩ :=
        ih (k + 1) s3 (by omega) (by omega) hs3_pc
          ((hregs3 .x6 (by decide)).trans hx6) hs3_xr
          ((hregs3 .x10 (by decide)).trans hx10) ((hregs3 .x12 (by decide)).trans hxb)
          ((hregs3 .x15 (by decide)).trans hx15) hs3_x29 hs3_x16 hs3_x17 hs3_x30
      refine ⟨t, (7 + nBC) + n', Steps.of_eq (hst_iter.trans hstTail) rfl (by omega), by omega, by omega,
        htpc, htx29, htx16, htx17, ?_, ?_, hregs3.trans hrtail (fun _ h => h) (fun _ h => h), hmem3_out.trans hmtail⟩
      · intro j hj1 hj2
        rcases Nat.eq_or_lt_of_le hj1 with hjk | hjk
        · subst hjk
          rw [htprev (off + k) (by omega)]; exact hbyte_k
        · exact htbytes j (by omega) hj2
      · intro idx hidx
        rw [htprev idx (by omega)]
        exact hbyte_ne idx (by omega) (by omega)


/-! ### 5.4 Head, tail and the top-level `decodeWots_spec` -/

private theorem decode_lbu_x30_x6_16 : decodeInstruction 0x01034f03#32 = some (.base (.LBU .x30 .x6 16#12)) := rfl

private def dwBlkT0 : List (BitVec 32) := (decodeWotsCode.drop 0).take 11
private def dwBlkT1a : List (BitVec 32) := (decodeWotsCode.drop 11).take 3
private def dwBlkT1b : List (BitVec 32) := (decodeWotsCode.drop 15).take 2
private def dwBlkT2 : List (BitVec 32) := (decodeWotsCode.drop 17).take 1
private def dwBlkT3 : List (BitVec 32) := (decodeWotsCode.drop 18).take 2
private def dwBlkT4 : List (BitVec 32) := (decodeWotsCode.drop 20).take 9
private def dwBlkRedA : List (BitVec 32) := (decodeWotsCode.drop 29).take 8
private def dwBlkRedB : List (BitVec 32) := (decodeWotsCode.drop 37).take 6
private def dwBlkT5 : List (BitVec 32) := (decodeWotsCode.drop 43).take 16
private def dwBlkK0 : List (BitVec 32) := (decodeWotsCode.drop 79).take 1
private def dwBlkK1 : List (BitVec 32) := (decodeWotsCode.drop 80).take 2
private def dwBlkK2 : List (BitVec 32) := (decodeWotsCode.drop 82).take 1
private def dwBlkK3 : List (BitVec 32) := (decodeWotsCode.drop 84).take 1
private def dwBlkK4 : List (BitVec 32) := (decodeWotsCode.drop 85).take 2
private def dwBlkK5 : List (BitVec 32) := (decodeWotsCode.drop 87).take 3
private def dwBlkOk : List (BitVec 32) := (decodeWotsCode.drop 90).take 2
private def dwBlkFail : List (BitVec 32) := (decodeWotsCode.drop 93).take 1
shrincs_block dwSymT0 := symRun {} dwBlkT0 0x1000#64 14
shrincs_block dwSymT1a := symRun {} dwBlkT1a 0x1000#64 6
shrincs_block dwSymT1b := symRun {} dwBlkT1b 0x1000#64 4
shrincs_block dwSymT2 := symRun {} dwBlkT2 0x1000#64 4
shrincs_block dwSymT3 := symRun {} dwBlkT3 0x1000#64 4
shrincs_block dwSymT4 := symRun {} dwBlkT4 0x1000#64 14
shrincs_block dwSymRedA := symRun {} dwBlkRedA 0x1000#64 12
shrincs_block dwSymRedB := symRun {} dwBlkRedB 0x1000#64 10
shrincs_block dwSymT5 := symRun {} dwBlkT5 0x1000#64 20
shrincs_block dwSymK0 := symRun {} dwBlkK0 0x1000#64 4
shrincs_block dwSymK1 := symRun {} dwBlkK1 0x1000#64 4
shrincs_block dwSymK2 := symRun {} dwBlkK2 0x1000#64 4
shrincs_block dwSymK3 := symRun {} dwBlkK3 0x1000#64 4
shrincs_block dwSymK4 := symRun {} dwBlkK4 0x1000#64 4
shrincs_block dwSymK5 := symRun {} dwBlkK5 0x1000#64 6
shrincs_block dwSymOk := symRun {} dwBlkOk 0x1000#64 4
shrincs_block dwSymFail := symRun {} dwBlkFail 0x1000#64 4
private theorem dwIndepT0 : allPcIndep dwBlkT0 = true := rfl
private theorem dwIndepT1a : allPcIndep dwBlkT1a = true := rfl
private theorem dwIndepT1b : allPcIndep dwBlkT1b = true := rfl
private theorem dwIndepT2 : allPcIndep dwBlkT2 = true := rfl
private theorem dwIndepT3 : allPcIndep dwBlkT3 = true := rfl
private theorem dwIndepT4 : allPcIndep dwBlkT4 = true := rfl
private theorem dwIndepRedA : allPcIndep dwBlkRedA = true := rfl
private theorem dwIndepRedB : allPcIndep dwBlkRedB = true := rfl
private theorem dwIndepT5 : allPcIndep dwBlkT5 = true := rfl
private theorem dwIndepK0 : allPcIndep dwBlkK0 = true := rfl
private theorem dwIndepK1 : allPcIndep dwBlkK1 = true := rfl
private theorem dwIndepK2 : allPcIndep dwBlkK2 = true := rfl
private theorem dwIndepK3 : allPcIndep dwBlkK3 = true := rfl
private theorem dwIndepK4 : allPcIndep dwBlkK4 = true := rfl
private theorem dwIndepK5 : allPcIndep dwBlkK5 = true := rfl
private theorem dwIndepOk : allPcIndep dwBlkOk = true := rfl
private theorem dwIndepFail : allPcIndep dwBlkFail = true := rfl
private theorem dwPresT0 : regFilePreserved [.x5, .x6, .x7, .x14, .x29, .x31] dwSymT0.res.st.regs = true := rfl
private theorem dwPresT1a : regFilePreserved [.x7, .x17, .x28] dwSymT1a.res.st.regs = true := rfl
private theorem dwPresT1b : regFilePreserved [.x31] dwSymT1b.res.st.regs = true := rfl
private theorem dwPresT2 : regFilePreserved [] dwSymT2.res.st.regs = true := rfl
private theorem dwPresT3 : regFilePreserved [.x31] dwSymT3.res.st.regs = true := rfl
private theorem dwPresT4 : regFilePreserved [.x12, .x13, .x28, .x29, .x31] dwSymT4.res.st.regs = true := rfl
private theorem dwPresRedA : regFilePreserved [.x12, .x13, .x28, .x30] dwSymRedA.res.st.regs = true := rfl
private theorem dwPresRedB : regFilePreserved [.x12, .x13, .x31] dwSymRedB.res.st.regs = true := rfl
private theorem dwPresT5 : regFilePreserved [.x5, .x6, .x10, .x11, .x12, .x13, .x15, .x16, .x17, .x29, .x30] dwSymT5.res.st.regs = true := rfl
private theorem dwPresK0 : regFilePreserved [] dwSymK0.res.st.regs = true := rfl
private theorem dwPresK1 : regFilePreserved [.x31] dwSymK1.res.st.regs = true := rfl
private theorem dwPresK2 : regFilePreserved [.x14] dwSymK2.res.st.regs = true := rfl
private theorem dwPresK3 : regFilePreserved [] dwSymK3.res.st.regs = true := rfl
private theorem dwPresK4 : regFilePreserved [.x16, .x17] dwSymK4.res.st.regs = true := rfl
private theorem dwPresK5 : regFilePreserved [.x5, .x12] dwSymK5.res.st.regs = true := rfl
private theorem dwPresOk : regFilePreserved [.x10, .x11] dwSymOk.res.st.regs = true := rfl
private theorem dwPresFail : regFilePreserved [.x10] dwSymFail.res.st.regs = true := rfl
private theorem dwMemT0 : dwSymT0.res.st.mem = [] := rfl
private theorem dwMemT1a : dwSymT1a.res.st.mem = [] := rfl
private theorem dwMemT1b : dwSymT1b.res.st.mem = [] := rfl
private theorem dwMemT2 : dwSymT2.res.st.mem = [] := rfl
private theorem dwMemT3 : dwSymT3.res.st.mem = [] := rfl
private theorem dwMemT4 : dwSymT4.res.st.mem = [] := rfl
private theorem dwMemRedA : dwSymRedA.res.st.mem = [] := rfl
private theorem dwMemRedB : dwSymRedB.res.st.mem = [] := rfl
private theorem dwMemT5 : dwSymT5.res.st.mem = [] := rfl
private theorem dwMemK0 : dwSymK0.res.st.mem = [] := rfl
private theorem dwMemK1 : dwSymK1.res.st.mem = [] := rfl
private theorem dwMemK2 : dwSymK2.res.st.mem = [] := rfl
private theorem dwMemK3 : dwSymK3.res.st.mem = [] := rfl
private theorem dwMemK4 : dwSymK4.res.st.mem = [] := rfl
private theorem dwMemK5 : dwSymK5.res.st.mem = [] := rfl
private theorem dwMemOk : dwSymOk.res.st.mem = [] := rfl
private theorem dwMemFail : dwSymFail.res.st.mem = [] := rfl

private theorem dw_layer_facts (l : Nat) (hl : l < 4) :
    2 ≤ htW l ∧ htW l ≤ 80 ∧ htL l = htL0 l + htL1 l + 1 ∧ htL0 l = 10 ∧ htL1 l = htL l - 11 ∧
    1 ≤ htL1 l ∧ htL1 l ≤ 11 ∧ 0 < htW0 l ∧ 0 < htW1 l ∧ htW1 l < 2 ^ 62 ∧
    htCarryT0 l * htW0 l < 2 ^ 64 ∧ 0 < htCarryT0 l ∧ htCarryT0 l < 2 ^ 16 ∧
    0 < htCarryT1 l ∧ htCarryT1 l < 2 ^ 16 ∧
    489 * htCarryT1 l * htW1 l / 2 ^ 64 ≤ 255 ∧ 489 * htCarryT1 l * htW1 l < 2 ^ 72 ∧
    htV l < 2 ^ 64 ∧ htL l ≤ 24 := by
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp only [htW, htL, htL0, htL1, htW0, htW1, htV, htCarryT0, htCarryT1] <;> decide

private theorem htp_addr (l k : Nat) (hl : l < 4) (hk : k < 128) :
    (BitVec.ofNat 64 l <<< 7) + BitVec.ofNat 64 (11264 + k) = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    show ADDR_HT_PARAMS.toNat = 11264 from rfl]
  omega

private theorem htp_addr' (l k : Nat) (hl : l < 4) (hk : k < 128) :
    (BitVec.ofNat 64 l <<< 7) + 11264#64 + BitVec.ofNat 64 k = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 k := by
  rw [BitVec.add_assoc, bv_ofNat_add]; exact htp_addr l k hl hk

private theorem htp_valid (l k : Nat) (hl : l < 4) (hk : k < 128) (hk8 : k % 8 = 0) :
    accessValid ((BitVec.ofNat 64 l <<< 7) + BitVec.ofNat 64 (11264 + k)) 8 = true := by
  have h : ((BitVec.ofNat 64 l <<< 7) + BitVec.ofNat 64 (11264 + k)).toNat = 11264 + 128 * l + k := by
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  exact accessValid_of_nat _ 8 (by rw [h]; unfold MEMORY_BYTES; omega) (by rw [h]; omega)

private theorem dw_hit_iff (M lo hi : Nat) (hlo : lo < 2 ^ 64) :
    (hi < M / 2 ^ 64 ∨ (hi = M / 2 ^ 64 ∧ lo < M % 2 ^ 64)) ↔ lo + 2 ^ 64 * hi < M := by omega

private theorem hWotsW1_toNat (ans : BitVec 256) :
    (hWotsW1 ans).toNat = (ans.extractLsb' 64 64).toNat + 2 ^ 64 * ((ans.extractLsb' 128 64).toNat % 256) := by
  simp only [hWotsW1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  rw [show ans.toNat / 2 ^ 128 = ans.toNat / 2 ^ 64 / 2 ^ 64 by rw [Nat.div_div_eq_div_mul]; norm_num]
  generalize ans.toNat / 2 ^ 64 = X
  omega


private theorem dw_fail_tail {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWotsCode) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 93)) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = 0#64 ∧
      RegsPreserved [.x10] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hsubF : CodeAt image (base + BitVec.ofNat 64 (4 * 93)) dwBlkFail := CodeAt.sub hcode 93 1 (by decide)
  have hst := symRun_reloc dwSymFail dwIndepFail hsubF s hpc trivial
  set s1 := dwSymFail.res.st.toState s (dwSymFail.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 93) - 0x1000#64)) with hs1
  have hregs1 : RegsPreserved [.x10] s s1 := SymState.regsPreserved dwPresFail s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil dwMemFail s _
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 94) := by
    simp only [hs1, SymState.toState_pc, dwSymFail.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 93)) 4#64
  have hret := Steps.of_ret hcode 94 rfl s1 hs1_pc
  refine ⟨s1.setPC (s1.getReg .x1 &&& ~~~1#64), Steps.of_eq (hst.trans hret) rfl rfl,
    by change s1.getReg .x1 &&& ~~~1#64 = _; rw [hregs1 .x1 (by decide)],
    by simp only [MachineState.getReg_setPC, hs1, SymState.toState_getReg, dwSymFail.res, RegFile.get, E.eval],
    hregs1.trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp),
    fun a => by rw [MachineState.getMem_setPC]; exact hmem1 a⟩

private theorem dw_bv_and15 (n : Nat) (hn : n < 256) :
    BitVec.ofNat 64 n &&& 15#64 = BitVec.ofNat 64 (n % 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega), show (15#64 : Word).toNat = 2 ^ 4 - 1 from rfl,
      bv_ofNat_toNat_of_lt (by omega)]
  exact Nat.and_two_pow_sub_one_eq_mod n 4

private theorem dw_bv_srl4 (n : Nat) (hn : n < 256) :
    BitVec.ofNat 64 n >>> ((4#64 : Word).toNat % 64) = BitVec.ofNat 64 (n / 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [show ((4#64 : Word).toNat % 64) = 4 from rfl, BitVec.toNat_ushiftRight,
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
  simp [Nat.shiftRight_eq_div_pow]

private theorem dw_bv_sll4 (n : Nat) (hn : 16 * n < 2 ^ 64) :
    BitVec.ofNat 64 n <<< ((4#64 : Word).toNat % 64) = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [show ((4#64 : Word).toNat % 64) = 4 from rfl, BitVec.toNat_shiftLeft,
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt hn, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mul_comm]

/-- One radix-16 nibble step `dwBlkRedA` (`words 29..36`): folds `nib = rem % 16` copies of `R`
    into `(a2, t3)` and shifts `t5` right by 4. Exits to `word 43` if `rem / 16 = 0`, else `word 37`. -/
private theorem dw_red_half {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWotsCode) (W1 R : Nat) (hW1 : 0 < W1) (h16 : 16 * W1 < 2 ^ 64) (hRlt : R < W1)
    (rem acc q : Nat) (s : MachineState) (hrem : rem < 256) (hacc : acc < W1)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 29))
    (h28 : s.getReg .x28 = BitVec.ofNat 64 acc)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 q)
    (h29 : s.getReg .x29 = BitVec.ofNat 64 W1)
    (h31 : s.getReg .x31 = BitVec.ofNat 64 R)
    (h30 : s.getReg .x30 = BitVec.ofNat 64 rem) :
    ∃ t, Steps image s dwSymRedA.res.steps dwSymRedA.res.cycles t ∧
      t.pc = (if rem / 16 = 0 then base + BitVec.ofNat 64 (4 * 43) else base + BitVec.ofNat 64 (4 * 37)) ∧
      t.getReg .x28 = BitVec.ofNat 64 ((acc + (rem % 16) * R) % W1) ∧
      t.getReg .x12 = BitVec.ofNat 64 (q + (acc + (rem % 16) * R) / W1) ∧
      t.getReg .x30 = BitVec.ofNat 64 (rem / 16) ∧
      RegsPreserved [.x12, .x13, .x28, .x30] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 29)) dwBlkRedA := CodeAt.sub hcode 29 8 (by decide)
  have hst := symRun_reloc dwSymRedA dwIndepRedA hsubA s hpc trivial
  set t := dwSymRedA.res.st.toState s (dwSymRedA.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 29) - 0x1000#64)) with ht
  have hnib : rem % 16 < 16 := Nat.mod_lt _ (by omega)
  have hsum_lt : acc + (rem % 16) * R < 2 ^ 64 := by
    have : (rem % 16) * R ≤ 15 * W1 := Nat.mul_le_mul (by omega) (le_of_lt hRlt)
    omega
  have hmul : BitVec.ofNat 64 (rem % 16) * BitVec.ofNat 64 R = BitVec.ofNat 64 ((rem % 16) * R) :=
    (BitVec.ofNat_mul _ _).symm
  have hadd : BitVec.ofNat 64 acc + BitVec.ofNat 64 ((rem % 16) * R) = BitVec.ofNat 64 (acc + (rem % 16) * R) :=
    bv_ofNat_add _ _
  have hdiv : rv64_divu (BitVec.ofNat 64 (acc + (rem % 16) * R)) (BitVec.ofNat 64 W1) =
      BitVec.ofNat 64 ((acc + (rem % 16) * R) / W1) := rv64_divu_ofNat _ _ hsum_lt hW1 (by omega)
  have hremu : rv64_remu (BitVec.ofNat 64 (acc + (rem % 16) * R)) (BitVec.ofNat 64 W1) =
      BitVec.ofNat 64 ((acc + (rem % 16) * R) % W1) := rv64_remu_ofNat _ _ hsum_lt hW1 (by omega)
  have hshr : (BitVec.ofNat 64 rem >>> ((4#64 : Word).toNat % 64)) = BitVec.ofNat 64 (rem / 16) :=
    dw_bv_srl4 rem hrem
  have hEq : (BitVec.ofNat 64 (rem / 16) == 0#64) = decide (rem / 16 = 0) := by
    by_cases h0 : rem / 16 = 0
    · simp [h0]
    · have hne : BitVec.ofNat 64 (rem / 16) ≠ 0#64 := by
        intro he; apply h0; have := congrArg BitVec.toNat he
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; simpa using this
      simp [hne, h0]
  refine ⟨t, hst, ?_, ?_, ?_, ?_,
    SymState.regsPreserved dwPresRedA s _, SymState.memEq_of_nil dwMemRedA s _⟩
  · simp only [ht, SymState.toState_pc, dwSymRedA.res, E.eval, CmpOp.eval, BinOp.eval, h30, hshr, hEq]
    by_cases h0 : rem / 16 = 0
    · simp only [h0, decide_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 29)) 0x38#64
    · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 29)) 0x20#64
  · simp only [ht, SymState.toState_getReg, dwSymRedA.res, RegFile.get, E.eval, BinOp.eval,
      h28, h29, h30, h31, dw_bv_and15 rem hrem, hmul, hadd, hremu]
  · simp only [ht, SymState.toState_getReg, dwSymRedA.res, RegFile.get, E.eval, BinOp.eval,
      h12, h28, h29, h30, h31, dw_bv_and15 rem hrem, hmul, hadd, hdiv, bv_ofNat_add]
  · simp only [ht, SymState.toState_getReg, dwSymRedA.res, RegFile.get, E.eval, BinOp.eval, h30, hshr]

/-- Exact 2-iteration radix-16 reduction `dw_red` (`words 29..42`, exits at `word 43`):
    for `hi < 256` and `16 * W1 < 2^64`, completes in `≤ 22` steps and `≤ 50` cycles! -/
private theorem dw_red_radix16 {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWotsCode) (W1 R : Nat) (hW1 : 0 < W1) (h16 : 16 * W1 < 2 ^ 64) (hRlt : R < W1)
    (hi acc q : Nat) (s : MachineState) (hhi : hi < 256) (hacc : acc < W1)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 29))
    (h28 : s.getReg .x28 = BitVec.ofNat 64 acc)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 q)
    (h29 : s.getReg .x29 = BitVec.ofNat 64 W1)
    (h31 : s.getReg .x31 = BitVec.ofNat 64 R)
    (h30 : s.getReg .x30 = BitVec.ofNat 64 hi) :
    ∃ (t : MachineState) (n c : Nat), Steps image s n c t ∧ n ≤ 22 ∧ c ≤ 50 ∧
      t.pc = base + BitVec.ofNat 64 (4 * 43) ∧
      t.getReg .x28 = BitVec.ofNat 64 ((acc + hi * R) % W1) ∧
      t.getReg .x12 = BitVec.ofNat 64 (q + (acc + hi * R) / W1) ∧
      RegsPreserved [.x12, .x13, .x28, .x30, .x31] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨u1, hs1, hu1pc, hu1_28, hu1_12, hu1_30, hr1, hm1⟩ :=
    dw_red_half hcode W1 R hW1 h16 hRlt hi acc q s hhi hacc hpc h28 h12 h29 h31 h30
  by_cases hhi0 : hi / 16 = 0
  · rw [if_pos hhi0] at hu1pc
    have hhi_eq : hi % 16 = hi := Nat.mod_eq_of_lt (by omega)
    rw [hhi_eq] at hu1_28 hu1_12
    exact ⟨u1, _, _, hs1, by simp only [dwSymRedA.res]; omega, by simp only [dwSymRedA.res]; omega,
      hu1pc, hu1_28, hu1_12, hr1.mono (by decide), hm1⟩
  · rw [if_neg hhi0] at hu1pc
    have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 37)) dwBlkRedB := CodeAt.sub hcode 37 6 (by decide)
    have hs2 := symRun_reloc dwSymRedB dwIndepRedB hsubB u1 hu1pc trivial
    set u2 := dwSymRedB.res.st.toState u1 (dwSymRedB.res.pc.eval u1 + (base + BitVec.ofNat 64 (4 * 37) - 0x1000#64)) with hu2
    have hr2 : RegsPreserved [.x12, .x13, .x31] u1 u2 := SymState.regsPreserved dwPresRedB u1 _
    have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil dwMemRedB u1 _
    have hu1_29 : u1.getReg .x29 = BitVec.ofNat 64 W1 := (hr1 .x29 (by decide)).trans h29
    have hu1_31 : u1.getReg .x31 = BitVec.ofNat 64 R := (hr1 .x31 (by decide)).trans h31
    have h16R_lt : 16 * R < 2 ^ 64 := by nlinarith
    have hsll : (BitVec.ofNat 64 R <<< ((4#64 : Word).toNat % 64)) = BitVec.ofNat 64 (16 * R) :=
      dw_bv_sll4 R h16R_lt
    have hdiv16 : rv64_divu (BitVec.ofNat 64 (16 * R)) (BitVec.ofNat 64 W1) = BitVec.ofNat 64 (16 * R / W1) :=
      rv64_divu_ofNat _ _ h16R_lt hW1 (by omega)
    have hrem16 : rv64_remu (BitVec.ofNat 64 (16 * R)) (BitVec.ofNat 64 W1) = BitVec.ofNat 64 (16 * R % W1) :=
      rv64_remu_ofNat _ _ h16R_lt hW1 (by omega)
    have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 29) := by
      simp only [hu2, SymState.toState_pc, dwSymRedB.res, E.eval]
      simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 37)) 0xffffffffffffffe0#64
    have hu2_31 : u2.getReg .x31 = BitVec.ofNat 64 (16 * R % W1) := by
      simp only [hu2, SymState.toState_getReg, dwSymRedB.res, RegFile.get, E.eval, BinOp.eval,
        hu1_31, hu1_29, hsll, hrem16]
    have hu2_12 : u2.getReg .x12 = BitVec.ofNat 64 (q + (acc + (hi % 16) * R) / W1 + (16 * R / W1) * (hi / 16)) := by
      simp only [hu2, SymState.toState_getReg, dwSymRedB.res, RegFile.get, E.eval, BinOp.eval,
        hu1_12, hu1_31, hu1_29, hu1_30, hsll, hdiv16]
      rw [← BitVec.ofNat_mul, bv_ofNat_add]
    obtain ⟨u3, hs3, hu3pc, hu3_28, hu3_12, _, hr3, hm3⟩ :=
      dw_red_half hcode W1 (16 * R % W1) hW1 h16 (Nat.mod_lt _ hW1)
        (hi / 16) ((acc + (hi % 16) * R) % W1) (q + (acc + (hi % 16) * R) / W1 + (16 * R / W1) * (hi / 16))
        u2 (by omega) (Nat.mod_lt _ hW1) hu2pc
        ((hr2 .x28 (by decide)).trans hu1_28) hu2_12
        ((hr2 .x29 (by decide)).trans hu1_29) hu2_31
        ((hr2 .x30 (by decide)).trans hu1_30)
    have hhi2_zero : (hi / 16) / 16 = 0 := by omega
    rw [if_pos hhi2_zero] at hu3pc
    have hhi2_mod : (hi / 16) % 16 = hi / 16 := Nat.mod_eq_of_lt (by omega)
    rw [hhi2_mod] at hu3_28 hu3_12
    set A1 := acc + (hi % 16) * R with hA1
    set B2 := A1 % W1 + (hi / 16) * (16 * R % W1) with hB2
    have hsplit : acc + hi * R = (A1 / W1 + (16 * R / W1) * (hi / 16)) * W1 + B2 := by
      have h1 := Nat.div_add_mod hi 16
      have h2 := Nat.div_add_mod A1 W1
      have h3 := Nat.div_add_mod (16 * R) W1
      calc acc + hi * R
          = acc + (16 * (hi / 16) + hi % 16) * R := by rw [h1]
        _ = (acc + hi % 16 * R) + (hi / 16) * (16 * R) := by ring
        _ = (W1 * (A1 / W1) + A1 % W1) + (hi / 16) * (W1 * (16 * R / W1) + 16 * R % W1) := by conv_lhs => rw [← hA1, ← h2, ← h3]
        _ = (A1 / W1 + (16 * R / W1) * (hi / 16)) * W1 + B2 := by rw [hB2]; ring
    have hmod_eq : B2 % W1 = (acc + hi * R) % W1 := by
      conv_rhs => rw [hsplit, Nat.mul_add_mod_self_right]
    have hdiv_eq : (A1 / W1 + (16 * R / W1) * (hi / 16)) + B2 / W1 = (acc + hi * R) / W1 := by
      conv_rhs => rw [hsplit, Nat.mul_comm _ W1, Nat.mul_add_div hW1]
    refine ⟨u3, _, _, (hs1.trans hs2).trans hs3,
      by simp only [dwSymRedA.res, dwSymRedB.res]; omega,
      by simp only [dwSymRedA.res, dwSymRedB.res]; omega,
      hu3pc, ?_, ?_,
      (hr1.trans hr2 (by decide) (by decide)).trans hr3 (fun _ h => h) (by decide),
      fun a => (hm3 a).trans ((hm2 a).trans (hm1 a))⟩
    · rw [hu3_28, hmod_eq]
    · rw [hu3_12, ← hdiv_eq]; congr 1; omega

/-- Exact quotient and remainder identity for the `dw_red` folding of `lo + 2^64 * hi` by `W1`. -/
private theorem dw_fold_div_mod (W1 lo hi : Nat) (hW1 : 0 < W1) (hW1lt : W1 < 2 ^ 64) :
    let Q := (2 ^ 64 - W1) / W1 + 1
    let R := (2 ^ 64 - W1) % W1
    (lo % W1 + hi * R) % W1 = (lo + 2 ^ 64 * hi) % W1 ∧
    (Q * hi + lo / W1) + (lo % W1 + hi * R) / W1 = (lo + 2 ^ 64 * hi) / W1 := by
  dsimp only
  have hQ : (2 ^ 64 - W1) / W1 + 1 = 2 ^ 64 / W1 := by
    conv_rhs => rw [show 2 ^ 64 = (2 ^ 64 - W1) + W1 by omega]
    rw [Nat.add_div_right _ hW1]
  have hR : (2 ^ 64 - W1) % W1 = 2 ^ 64 % W1 := by
    conv_rhs => rw [show 2 ^ 64 = (2 ^ 64 - W1) + W1 by omega]
    rw [Nat.add_mod_right]
  rw [hQ, hR]
  have hdecomp : lo + 2 ^ 64 * hi = (2 ^ 64 / W1 * hi + lo / W1) * W1 + (lo % W1 + hi * (2 ^ 64 % W1)) := by
    have h1 := Nat.div_add_mod (2 ^ 64) W1
    have h2 := Nat.div_add_mod lo W1
    nlinarith
  constructor
  · conv_rhs => rw [hdecomp, Nat.mul_add_mod_self_right]
  · conv_rhs => rw [hdecomp, Nat.mul_comm _ W1, Nat.mul_add_div hW1]

/-- Post-condition of `decode_wots` (B1 digest carry): returns `a0 = 1`, `a1 = step1Idx l v`, `a2 = carry`,
    and stores `v`'s `htL l` digits in `ADDR_DIGITS` iff `decodeHWotsCarry l ans = some (v, carry)`. -/
def DwPost (l : Nat) (ans : BitVec 256) (s t : MachineState) : Prop :=
  t.pc = s.getReg .x1 &&& ~~~1#64 ∧
  (∀ v c, decodeHWotsCarry l ans = some (v, c) →
    t.getReg .x10 = 1#64 ∧
    t.getReg .x11 = BitVec.ofNat 64 (Scheme.step1Idx l v) ∧
    t.getReg .x12 = BitVec.ofNat 64 c ∧
    ∀ i < htL l, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = wotsNat v i) ∧
  (decodeHWotsCarry l ans = none → t.getReg .x10 = 0#64) ∧
  RegsPreserved decodeWotsClob s t ∧ MemEqOutside decodeWotsMem s t

private theorem dw_fail_path {image : Image} {base : Word} (hcode : CodeAt image base decodeWotsCode)
    (l : Nat) (ans : BitVec 256) (s u : MachineState) (n c : Nat) (hst : Steps image s n c u)
    (hupc : u.pc = base + BitVec.ofNat 64 (4 * 93)) (hregs : RegsPreserved decodeWotsClob s u)
    (hmem : MemEqOutside decodeWotsMem s u) (hnone : decodeHWotsCarry l ans = none) :
    ∃ t, Steps image s (n + 2) (c + 2) t ∧ DwPost l ans s t := by
  obtain ⟨t, hst2, htpc, htx10, hr2, hm2⟩ := dw_fail_tail hcode u hupc
  refine ⟨t, hst.trans hst2, ?_⟩
  unfold DwPost
  refine ⟨by rw [htpc, hregs .x1 (by decide)], (fun v cv hv => by rw [hnone] at hv; cases hv), fun _ => htx10,
    hregs.trans hr2 (fun _ h => h) (by decide), fun a ha => (hm2 a).trans (hmem a ha)⟩

set_option maxHeartbeats 4000000 in
/-- **`decode_wots` spec** (`95` insns, B1 digest carry + `htx` step-1 filter, radix-16 `dw_red`):
    for layer `l < 4`, with `HT_PARAMS` initialised and the `H_wots` answer `ans` at `HOUT`, returns
    `a0 = 1`, `a1 = step1Idx l v`, `a2 = carry`, and the `htL l` digits of `v` at `DIGITS` iff
    `decodeHWotsCarry l ans = some (v, carry)`, else `a0 = 0`. `≤ 320` steps, `≤ 500` cycles. -/
theorem decodeWots_spec {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWotsCode)
    (l : Nat) (hl : l < 4) (ans : BitVec 256) (s : MachineState) (hpc : s.pc = base)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (htab : TablesAndCtrs.HtParamsTableAt s)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ (t : MachineState) (n c : Nat), Steps image s n c t ∧ n ≤ 320 ∧ c ≤ 500 ∧ DwPost l ans s t := by
  obtain ⟨hw2, hw80, hL, hL0eq, hL1eq, hL1p, hL1le, hW0p, hW1p, hW1lt, hT0W0lt, hT0p, hT0lt,
          hT1p, hT1lt, hLH, hW1b, hV, hL24⟩ := dw_layer_facts l hl
  have hW0lt : htW0 l < 2 ^ 64 := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hT0p) hT0W0lt
  have h16W1 : 16 * htW1 l < 2 ^ 64 := by
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;>
      simp only [htW1, htW, htL1] <;> decide
  have htabl := htab l hl
  simp only at htabl
  obtain ⟨_, tL, tW, tV, tLL, tLH, tW0, tW1, _, _, _, tT0, tT1, _, _, _⟩ := htabl
  set w := htW l with hwdef
  set W0 := htW0 l with hW0def
  set W1 := htW1 l with hW1def
  set T0 := htCarryT0 l with hT0def
  set T1 := htCarryT1 l with hT1def
  set LIM1 := 489 * T1 * W1 with hLIM1def
  set w0 := (ans.extractLsb' 0 64).toNat with hw0def
  set lo := (ans.extractLsb' 64 64).toNat with hlodef
  set hi := (ans.extractLsb' 128 64).toNat % 256 with hidef
  have hw0lt : w0 < 2 ^ 64 := (ans.extractLsb' 0 64).isLt
  have hlolt : lo < 2 ^ 64 := (ans.extractLsb' 64 64).isLt
  have hhilt : hi < 256 := Nat.mod_lt _ (by decide)
  have hW0toNat : (hWotsW0 ans).toNat = w0 := rfl
  have hW1toNat : (hWotsW1 ans).toNat = lo + 2 ^ 64 * hi := hWotsW1_toNat ans
  set X5 := (BitVec.ofNat 64 l <<< 7) + 11264#64 with hX5
  have mW0 : s.getMem ((BitVec.ofNat 64 l <<< 7) + 11312#64) = BitVec.ofNat 64 W0 := by
    rw [show (11312#64 : Word) = BitVec.ofNat 64 (11264 + 48) from rfl, htp_addr l 48 hl (by decide)]; exact tW0
  have mT0_0 : s.getMem ((BitVec.ofNat 64 l <<< 7) + 11352#64) = BitVec.ofNat 64 T0 := by
    rw [show (11352#64 : Word) = BitVec.ofNat 64 (11264 + 88) from rfl, htp_addr l 88 hl (by decide)]; exact tT0
  have mT0 : s.getMem (X5 + 88#64) = BitVec.ofNat 64 T0 := by rw [hX5, htp_addr' l 88 hl (by decide)]; exact tT0
  have mT1 : s.getMem (X5 + 96#64) = BitVec.ofNat 64 T1 := by rw [hX5, htp_addr' l 96 hl (by decide)]; exact tT1
  have mW1 : s.getMem (X5 + 56#64) = BitVec.ofNat 64 W1 := by rw [hX5, htp_addr' l 56 hl (by decide)]; exact tW1
  have mLL : s.getMem (X5 + 32#64) = BitVec.ofNat 64 (LIM1 % 2 ^ 64) := by
    rw [hX5, htp_addr' l 32 hl (by decide), tLL]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, WOTS_HIT_K, Nat.mod_mod]; rfl
  have mLH : s.getMem (X5 + 40#64) = BitVec.ofNat 64 (LIM1 / 2 ^ 64) := by
    rw [hX5, htp_addr' l 40 hl (by decide), tLH]; rfl
  have mL : s.getMem (X5 + 8#64) = BitVec.ofNat 64 (htL l) := by rw [hX5, htp_addr' l 8 hl (by decide)]; exact tL
  have mW : s.getMem (X5 + 16#64) = BitVec.ofNat 64 w := by rw [hX5, htp_addr' l 16 hl (by decide)]; exact tW
  have mV : s.getMem (X5 + 24#64) = BitVec.ofNat 64 (htV l) := by rw [hX5, htp_addr' l 24 hl (by decide)]; exact tV
  have vX5 : ∀ k, k < 128 → k % 8 = 0 → accessValid (X5 + BitVec.ofNat 64 k) 8 = true := fun k hk hk8 => by
    rw [hX5, BitVec.add_assoc, bv_ofNat_add]; exact htp_valid l k hl hk hk8
  have hm0' : s.getMem 4608#64 = BitVec.ofNat 64 w0 := by
    rw [show (4608#64 : Word) = ADDR_HOUT from rfl, hm0, hw0def, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hm8' : s.getMem (4608#64 + 8#64) = BitVec.ofNat 64 lo := by
    rw [show (4608#64 : Word) + 8#64 = ADDR_HOUT + 8#64 from rfl, hm8, hlodef, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hbyte16 : (s.getByte (4608#64 + 16#64)).zeroExtend 64 = BitVec.ofNat 64 hi := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.setWidth 64 (s.getByte (4608#64 + 16#64))).toNat = _
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans (BitVec.isLt _) (by norm_num)),
        bv_ofNat_toNat_of_lt (by omega)]
    unfold MachineState.getByte
    have hal : alignToDword (4608#64 + 16#64) = ADDR_HOUT + 16#64 := by decide
    have hbo : byteOffset (4608#64 + 16#64) = 0 := by decide
    rw [hal, hbo, hm16, hidef]
    simp [extractByte, BitVec.truncate]
  -- T0 (words 0..10): t0=X5, t1=HOUT, t2=w0, t4=W0, a4=T0, t6=T0*W0; bgeu t2, t6, dw_fail (w93)
  have hsubT0 : CodeAt image base dwBlkT0 := by
    have := CodeAt.sub hcode 0 11 (by decide); simpa [dwBlkT0] using this
  have h7sh : (7#64 : Word).toNat % 64 = 7 := rfl
  have hoblT0 : dwSymT0.res.obligs s := by
    simp only [Result.obligs, dwSymT0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, ha0, h7sh]
    refine ⟨?_, ?_⟩
    · rw [show (11352#64 : Word) = BitVec.ofNat 64 (11264 + 88) from rfl]; exact htp_valid l 88 hl (by decide) (by decide)
    · rw [show (11312#64 : Word) = BitVec.ofNat 64 (11264 + 48) from rfl]; exact htp_valid l 48 hl (by decide) (by decide)
  have hst0 := symRun_reloc dwSymT0 dwIndepT0 hsubT0 s hpc hoblT0
  set s1 := dwSymT0.res.st.toState s (dwSymT0.res.pc.eval s + (base - 0x1000#64)) with hs1
  have hr1 : RegsPreserved [.x5, .x6, .x7, .x14, .x29, .x31] s s1 := SymState.regsPreserved dwPresT0 s _
  have hm1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil dwMemT0 s _
  have hmulT0W0 : BitVec.ofNat 64 T0 * BitVec.ofNat 64 W0 = BitVec.ofNat 64 (T0 * W0) := (BitVec.ofNat_mul _ _).symm
  have hw0_ge : (!BitVec.ult (BitVec.ofNat 64 w0) (BitVec.ofNat 64 (T0 * W0))) = decide (¬ w0 < T0 * W0) := by
    rw [BitVec.ult, bv_ofNat_toNat_of_lt hw0lt, bv_ofNat_toNat_of_lt hT0W0lt, decide_not]
  by_cases hA : w0 < T0 * W0
  swap
  · have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 93) := by
      simp only [hs1, SymState.toState_pc, dwSymT0.res, E.eval, CmpOp.eval, BinOp.eval, ha0, h7sh, hm0', mW0, mT0_0,
        hmulT0W0, hw0_ge, hA, not_false_eq_true, decide_true, ↓reduceIte]
      exact bv_reloc_pc0 base 0x174#64
    have hnone : decodeHWotsCarry l ans = none := by
      unfold decodeHWotsCarry; dsimp only; rw [hW0toNat, if_neg (fun h => hA h.1)]
    obtain ⟨t, hst, hpost⟩ := dw_fail_path hcode l ans s s1 _ _ hst0 hs1_pc (hr1.mono (by decide))
      (fun a _ => hm1 a) hnone
    exact ⟨t, _, _, hst, by simp only [dwSymT0.res]; omega, by simp only [dwSymT0.res]; omega, hpost⟩
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 11) := by
    simp only [hs1, SymState.toState_pc, dwSymT0.res, E.eval, CmpOp.eval, BinOp.eval, ha0, h7sh, hm0', mW0, mT0_0,
      hmulT0W0, hw0_ge, hA, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_pc0 base 0x2c#64
  have hs1_x5 : s1.getReg .x5 = X5 := by
    simp only [hs1, SymState.toState_getReg, dwSymT0.res, RegFile.get, E.eval, BinOp.eval, ha0, h7sh, hX5]
  have hs1_x6 : s1.getReg .x6 = 4608#64 := by
    simp only [hs1, SymState.toState_getReg, dwSymT0.res, RegFile.get, E.eval, BinOp.eval]
  have hs1_x7 : s1.getReg .x7 = BitVec.ofNat 64 w0 := by
    simp only [hs1, SymState.toState_getReg, dwSymT0.res, RegFile.get, E.eval, BinOp.eval, hm0']
  have hs1_x14 : s1.getReg .x14 = BitVec.ofNat 64 T0 := by
    simp only [hs1, SymState.toState_getReg, dwSymT0.res, RegFile.get, E.eval, BinOp.eval, ha0, h7sh, mT0_0]
  have hs1_x29 : s1.getReg .x29 = BitVec.ofNat 64 W0 := by
    simp only [hs1, SymState.toState_getReg, dwSymT0.res, RegFile.get, E.eval, BinOp.eval, ha0, h7sh, mW0]
  -- T1a (words 11..13): q0, r0, load w1_lo
  have hsubT1a : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) dwBlkT1a := CodeAt.sub hcode 11 3 (by decide)
  have hoblT1a : dwSymT1a.res.obligs s1 := by
    simp only [Result.obligs, dwSymT1a.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs1_x6]; decide
  have hst1a := symRun_reloc dwSymT1a dwIndepT1a hsubT1a s1 hs1_pc hoblT1a
  set s1b := dwSymT1a.res.st.toState s1 (dwSymT1a.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 11) - 0x1000#64)) with hs1b
  have hr1a : RegsPreserved [.x7, .x17, .x28] s1 s1b := SymState.regsPreserved dwPresT1a s1 _
  have hm1a : ∀ a, s1b.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil dwMemT1a s1 _ a).trans (hm1 a)
  have hs1b_pc : s1b.pc = base + BitVec.ofNat 64 (4 * 14) := by
    simp only [hs1b, SymState.toState_pc, dwSymT1a.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 11)) 0xc#64
  set q0 := w0 / W0 with hq0def
  set x0 := w0 % W0 with hx0def
  have hq0lt : q0 < T0 := (Nat.div_lt_iff_lt_mul hW0p).mpr hA
  have hx0lt : x0 < W0 := Nat.mod_lt _ hW0p
  have hdiv0 : rv64_divu (BitVec.ofNat 64 w0) (BitVec.ofNat 64 W0) = BitVec.ofNat 64 q0 :=
    rv64_divu_ofNat w0 W0 hw0lt hW0p hW0lt
  have hrem0 : rv64_remu (BitVec.ofNat 64 w0) (BitVec.ofNat 64 W0) = BitVec.ofNat 64 x0 :=
    rv64_remu_ofNat w0 W0 hw0lt hW0p hW0lt
  have hs1b_x5 : s1b.getReg .x5 = X5 := (hr1a .x5 (by decide)).trans hs1_x5
  have hs1b_x6 : s1b.getReg .x6 = 4608#64 := (hr1a .x6 (by decide)).trans hs1_x6
  have hs1b_x14 : s1b.getReg .x14 = BitVec.ofNat 64 T0 := (hr1a .x14 (by decide)).trans hs1_x14
  have hs1b_x17 : s1b.getReg .x17 = BitVec.ofNat 64 q0 := by
    simp only [hs1b, SymState.toState_getReg, dwSymT1a.res, RegFile.get, E.eval, BinOp.eval, hs1_x7, hs1_x29, hdiv0]
  have hs1b_x7 : s1b.getReg .x7 = BitVec.ofNat 64 x0 := by
    simp only [hs1b, SymState.toState_getReg, dwSymT1a.res, RegFile.get, E.eval, BinOp.eval, hs1_x7, hs1_x29, hrem0]
  have hs1b_x28 : s1b.getReg .x28 = BitVec.ofNat 64 lo := by
    simp only [hs1b, SymState.toState_getReg, dwSymT1a.res, RegFile.get, E.eval, BinOp.eval, hs1_x6, hm1, hm8']
  -- Word 14: lbu t5, 16(t1)
  have hlbu_code : decodeWotsCode[14]? = some 0x01034f03#32 := rfl
  have hfetch_lbu : fetch image s1b = some (.base (.LBU .x30 .x6 16#12)) := by
    rw [CodeAt.fetch_at hcode 14 0x01034f03#32 hlbu_code s1b hs1b_pc, decode_lbu_x30_x6_16]
  have hvalid_lbu : accessValid (s1b.getReg .x6 + signExtend12 16#12) 1 = true := by
    rw [hs1b_x6]; decide
  have hstLbu := Steps.of_lbu hfetch_lbu hvalid_lbu
  set s1c := (s1b.setReg .x30 ((s1b.getByte (s1b.getReg .x6 + signExtend12 16#12)).zeroExtend 64)).setPC (s1b.pc + 4#64) with hs1c
  have hrLbu : RegsPreserved [.x30] s1b s1c :=
    (setReg_regsPreserved (clob := [.x30]) (rd := .x30) (by simp) s1b _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hm1c : ∀ a, s1c.getMem a = s.getMem a := fun a => by
    simp only [hs1c, MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hm1a a
  have hs1c_pc : s1c.pc = base + BitVec.ofNat 64 (4 * 15) := by
    simp only [hs1c, pc_setPC, hs1b_pc]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
  have hs1c_x30 : s1c.getReg .x30 = BitVec.ofNat 64 hi := by
    simp only [hs1c, MachineState.getReg_setPC, hs1b_x6, show signExtend12 16#12 = 16#64 by rfl]
    rw [MachineState.getReg_setReg_eq (by decide)]
    have hgb : s1b.getByte (4608#64 + 16#64) = s.getByte (4608#64 + 16#64) := by
      unfold MachineState.getByte; rw [hm1a]
    rw [hgb]; exact hbyte16
  have hs1c_x5 : s1c.getReg .x5 = X5 := (hrLbu .x5 (by decide)).trans hs1b_x5
  -- T1b (words 15..16): load LIMHI, bltu t5, t6, dw_lim_ok (20)
  have hsubT1b : CodeAt image (base + BitVec.ofNat 64 (4 * 15)) dwBlkT1b := CodeAt.sub hcode 15 2 (by decide)
  have hoblT1b : dwSymT1b.res.obligs s1c := by
    simp only [Result.obligs, dwSymT1b.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs1c_x5]
    exact vX5 40 (by decide) (by decide)
  have hst1b := symRun_reloc dwSymT1b dwIndepT1b hsubT1b s1c hs1c_pc hoblT1b
  set s2 := dwSymT1b.res.st.toState s1c (dwSymT1b.res.pc.eval s1c + (base + BitVec.ofNat 64 (4 * 15) - 0x1000#64)) with hs2
  have hr1b : RegsPreserved [.x31] s1c s2 := SymState.regsPreserved dwPresT1b s1c _
  have hr12 : RegsPreserved decodeWotsClob s s2 :=
    (((hr1.mono (by decide)).trans (hr1a.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hrLbu.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans (hr1b.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hm2 : ∀ a, s2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil dwMemT1b s1c _ a).trans (hm1c a)
  have hs2_x5 : s2.getReg .x5 = X5 := (hr1b .x5 (by decide)).trans hs1c_x5
  have hs2_x6 : s2.getReg .x6 = 4608#64 := (hr1b .x6 (by decide)).trans ((hrLbu .x6 (by decide)).trans hs1b_x6)
  have hs2_x7 : s2.getReg .x7 = BitVec.ofNat 64 x0 := (hr1b .x7 (by decide)).trans ((hrLbu .x7 (by decide)).trans hs1b_x7)
  have hs2_x14 : s2.getReg .x14 = BitVec.ofNat 64 T0 := (hr1b .x14 (by decide)).trans ((hrLbu .x14 (by decide)).trans hs1b_x14)
  have hs2_x17 : s2.getReg .x17 = BitVec.ofNat 64 q0 := (hr1b .x17 (by decide)).trans ((hrLbu .x17 (by decide)).trans hs1b_x17)
  have hs2_x28 : s2.getReg .x28 = BitVec.ofNat 64 lo := (hr1b .x28 (by decide)).trans ((hrLbu .x28 (by decide)).trans hs1b_x28)
  have hs2_x30 : s2.getReg .x30 = BitVec.ofNat 64 hi := (hr1b .x30 (by decide)).trans hs1c_x30
  have hs2_x31 : s2.getReg .x31 = BitVec.ofNat 64 (LIM1 / 2 ^ 64) := by
    simp only [hs2, SymState.toState_getReg, dwSymT1b.res, RegFile.get, E.eval, BinOp.eval, hs1c_x5, hm1c, mLH]
  have hhi_lt : (BitVec.ofNat 64 hi).ult (BitVec.ofNat 64 (LIM1 / 2 ^ 64)) = decide (hi < LIM1 / 2 ^ 64) := by
    rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
  have hst02 := ((hst0.trans hst1a).trans hstLbu).trans hst1b
  -- 72-bit limit test w1' < 489*T1*W1
  have hlim_step : ∃ (s3 : MachineState) (n3 : Nat),
      Steps image s2 n3 n3 s3 ∧ n3 ≤ 3 ∧
      (lo + 2 ^ 64 * hi < LIM1 → s3.pc = base + BitVec.ofNat 64 (4 * 20)) ∧
      (¬ lo + 2 ^ 64 * hi < LIM1 → s3.pc = base + BitVec.ofNat 64 (4 * 93)) ∧
      RegsPreserved [.x31] s2 s3 ∧ (∀ a, s3.getMem a = s2.getMem a) := by
    by_cases h1 : hi < LIM1 / 2 ^ 64
    · have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 20) := by
        simp only [hs2, SymState.toState_pc, dwSymT1b.res, E.eval, CmpOp.eval, BinOp.eval, hs1c_x5, hs1c_x30, hm1c,
          mLH, hhi_lt, h1, decide_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 15)) 0x14#64
      have hlt72 : lo + 2 ^ 64 * hi < LIM1 := (dw_hit_iff LIM1 lo hi hlolt).mp (Or.inl h1)
      exact ⟨s2, 0, Steps.refl _, by omega, fun _ => hs2_pc, fun hn => absurd hlt72 hn,
        RegsPreserved.refl _ _, fun _ => rfl⟩
    · have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 17) := by
        simp only [hs2, SymState.toState_pc, dwSymT1b.res, E.eval, CmpOp.eval, BinOp.eval, hs1c_x5, hs1c_x30, hm1c,
          mLH, hhi_lt, h1, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 15)) 0x8#64
      have hsubT2 : CodeAt image (base + BitVec.ofNat 64 (4 * 17)) dwBlkT2 := CodeAt.sub hcode 17 1 (by decide)
      have hst2 := symRun_reloc dwSymT2 dwIndepT2 hsubT2 s2 hs2_pc trivial
      set s2b := dwSymT2.res.st.toState s2 (dwSymT2.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 17) - 0x1000#64)) with hs2b
      have hr2b : RegsPreserved [] s2 s2b := SymState.regsPreserved dwPresT2 s2 _
      have hm2b : ∀ a, s2b.getMem a = s2.getMem a := SymState.memEq_of_nil dwMemT2 s2 _
      have hne_hi : (BitVec.ofNat 64 hi != BitVec.ofNat 64 (LIM1 / 2 ^ 64)) = decide (hi ≠ LIM1 / 2 ^ 64) := by
        by_cases he : hi = LIM1 / 2 ^ 64
        · simp [he]
        · have hne : BitVec.ofNat 64 hi ≠ BitVec.ofNat 64 (LIM1 / 2 ^ 64) := by
            intro h; apply he; have := congrArg BitVec.toNat h
            rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact this
          rw [bne_iff_ne.mpr hne, decide_eq_true_eq.mpr he]
      by_cases h2 : hi = LIM1 / 2 ^ 64
      · have hs2b_pc : s2b.pc = base + BitVec.ofNat 64 (4 * 18) := by
          simp only [hs2b, SymState.toState_pc, dwSymT2.res, E.eval, CmpOp.eval, hs2_x30, hs2_x31, hne_hi]
          simp only [h2, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 17)) 0x4#64
        have hsubT3 : CodeAt image (base + BitVec.ofNat 64 (4 * 18)) dwBlkT3 := CodeAt.sub hcode 18 2 (by decide)
        have hoblT3 : dwSymT3.res.obligs s2b := by
          simp only [Result.obligs, dwSymT3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            hr2b .x5 (by decide), hs2_x5]
          exact vX5 32 (by decide) (by decide)
        have hst3 := symRun_reloc dwSymT3 dwIndepT3 hsubT3 s2b hs2b_pc hoblT3
        set s3 := dwSymT3.res.st.toState s2b (dwSymT3.res.pc.eval s2b + (base + BitVec.ofNat 64 (4 * 18) - 0x1000#64)) with hs3
        have hr3 : RegsPreserved [.x31] s2b s3 := SymState.regsPreserved dwPresT3 s2b _
        have hm3 : ∀ a, s3.getMem a = s2.getMem a := fun a => (SymState.memEq_of_nil dwMemT3 s2b _ a).trans (hm2b a)
        have hlo_ge : (!BitVec.ult (BitVec.ofNat 64 lo) (BitVec.ofNat 64 (LIM1 % 2 ^ 64))) = decide (¬ lo < LIM1 % 2 ^ 64) := by
          rw [BitVec.ult, bv_ofNat_toNat_of_lt hlolt, bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide)), decide_not]
        have hiff := dw_hit_iff LIM1 lo hi hlolt
        refine ⟨s3, 3, Steps.of_eq (hst2.trans hst3) rfl rfl, le_rfl, ?_, ?_,
          hr2b.trans hr3 (by decide) (fun _ h => h), hm3⟩
        · intro hlt
          have h3 : lo < LIM1 % 2 ^ 64 := (hiff.mpr hlt).elim (fun ha => absurd ha h1) (fun hb => hb.2)
          simp only [hs3, SymState.toState_pc, dwSymT3.res, E.eval, CmpOp.eval, BinOp.eval,
            hr2b .x5 (by decide), hs2_x5, hr2b .x28 (by decide), hs2_x28, hm2b, hm2, mLL, hlo_ge,
            h3, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 18)) 0x8#64
        · intro hge
          have h3 : ¬ lo < LIM1 % 2 ^ 64 := fun hc => hge (hiff.mp (Or.inr ⟨h2, hc⟩))
          simp only [hs3, SymState.toState_pc, dwSymT3.res, E.eval, CmpOp.eval, BinOp.eval,
            hr2b .x5 (by decide), hs2_x5, hr2b .x28 (by decide), hs2_x28, hm2b, hm2, mLL, hlo_ge,
            h3, not_false_eq_true, decide_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 18)) 0x12c#64
      · have hs2b_pc : s2b.pc = base + BitVec.ofNat 64 (4 * 93) := by
          simp only [hs2b, SymState.toState_pc, dwSymT2.res, E.eval, CmpOp.eval, hs2_x30, hs2_x31, hne_hi,
            h2, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 17)) 0x130#64
        have hge : ¬ lo + 2 ^ 64 * hi < LIM1 := fun hc => by
          rcases (dw_hit_iff LIM1 lo hi hlolt).mpr hc with ha | hb
          · exact h1 ha
          · exact h2 hb.1
        exact ⟨s2b, 1, hst2, by omega, fun hc => absurd hc hge, fun _ => hs2b_pc, hr2b.mono (by decide), hm2b⟩
  obtain ⟨s3, n3, hst3, hn3, hs3_ok, hs3_fail, hr3, hm3⟩ := hlim_step
  by_cases hB : lo + 2 ^ 64 * hi < LIM1
  swap
  · have hnone : decodeHWotsCarry l ans = none := by
      unfold decodeHWotsCarry; dsimp only; rw [hW0toNat, hW1toNat, if_neg (fun h => hB h.2)]
    obtain ⟨t, hst, hpost⟩ := dw_fail_path hcode l ans s s3 _ _ (hst02.trans hst3) (hs3_fail hB)
      (hr12.trans (hr3.mono (by decide)) (fun _ h => h) (fun _ h => h)) (fun a _ => (hm3 a).trans (hm2 a)) hnone
    exact ⟨t, _, _, hst, by simp only [dwSymT0.res, dwSymT1a.res, dwSymT1b.res]; omega,
      by simp only [dwSymT0.res, dwSymT1a.res, dwSymT1b.res]; omega, hpost⟩
  have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 20) := hs3_ok hB
  set Q := (2 ^ 64 - W1) / W1 + 1 with hQdef
  set R := (2 ^ 64 - W1) % W1 with hRdef
  have hRlt : R < W1 := Nat.mod_lt _ hW1p
  set x1 := (lo + 2 ^ 64 * hi) % W1 with hx1def
  set q1_full := (lo + 2 ^ 64 * hi) / W1 with hq1fdef
  have hx1lt : x1 < W1 := Nat.mod_lt _ hW1p
  have hq1flt : q1_full < 489 * T1 := (Nat.div_lt_iff_lt_mul hW1p).mpr (by rw [hLIM1def] at hB; exact hB)
  have hrA : RegsPreserved decodeWotsClob s s3 := hr12.trans (hr3.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hmA : ∀ a, s3.getMem a = s.getMem a := fun a => (hm3 a).trans (hm2 a)
  have hs3_x5 : s3.getReg .x5 = X5 := (hr3 .x5 (by decide)).trans hs2_x5
  have hs3_x6 : s3.getReg .x6 = 4608#64 := (hr3 .x6 (by decide)).trans hs2_x6
  have hs3_x7 : s3.getReg .x7 = BitVec.ofNat 64 x0 := (hr3 .x7 (by decide)).trans hs2_x7
  have hs3_x14 : s3.getReg .x14 = BitVec.ofNat 64 T0 := (hr3 .x14 (by decide)).trans hs2_x14
  have hs3_x17 : s3.getReg .x17 = BitVec.ofNat 64 q0 := (hr3 .x17 (by decide)).trans hs2_x17
  have hs3_x28 : s3.getReg .x28 = BitVec.ofNat 64 lo := (hr3 .x28 (by decide)).trans hs2_x28
  have hs3_x30 : s3.getReg .x30 = BitVec.ofNat 64 hi := (hr3 .x30 (by decide)).trans hs2_x30
  -- T4 (words 20..28 -> word 29)
  have hsubT4 : CodeAt image (base + BitVec.ofNat 64 (4 * 20)) dwBlkT4 := CodeAt.sub hcode 20 9 (by decide)
  have hoblT4 : dwSymT4.res.obligs s3 := by
    simp only [Result.obligs, dwSymT4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs3_x5]
    exact vX5 56 (by decide) (by decide)
  have hst4 := symRun_reloc dwSymT4 dwIndepT4 hsubT4 s3 hs3_pc hoblT4
  set s4a := dwSymT4.res.st.toState s3 (dwSymT4.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 20) - 0x1000#64)) with hs4a
  have hr4a : RegsPreserved [.x12, .x13, .x28, .x29, .x31] s3 s4a := SymState.regsPreserved dwPresT4 s3 _
  have hm4a : ∀ a, s4a.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil dwMemT4 s3 _ a).trans (hmA a)
  have hnegW1 : 0#64 - BitVec.ofNat 64 W1 = BitVec.ofNat 64 (2 ^ 64 - W1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_zero, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    omega
  have hdivQ : rv64_divu (BitVec.ofNat 64 (2 ^ 64 - W1)) (BitVec.ofNat 64 W1) = BitVec.ofNat 64 ((2 ^ 64 - W1) / W1) :=
    rv64_divu_ofNat _ _ (by omega) hW1p (by omega)
  have hdivLo : rv64_divu (BitVec.ofNat 64 lo) (BitVec.ofNat 64 W1) = BitVec.ofNat 64 (lo / W1) :=
    rv64_divu_ofNat _ _ hlolt hW1p (by omega)
  have hremR : rv64_remu (BitVec.ofNat 64 (2 ^ 64 - W1)) (BitVec.ofNat 64 W1) = BitVec.ofNat 64 R :=
    rv64_remu_ofNat _ _ (by omega) hW1p (by omega)
  have hremLo : rv64_remu (BitVec.ofNat 64 lo) (BitVec.ofNat 64 W1) = BitVec.ofNat 64 (lo % W1) :=
    rv64_remu_ofNat _ _ hlolt hW1p (by omega)
  have hs4a_pc : s4a.pc = base + BitVec.ofNat 64 (4 * 29) := by
    simp only [hs4a, SymState.toState_pc, dwSymT4.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 20)) 0x24#64
  have hs4a_12 : s4a.getReg .x12 = BitVec.ofNat 64 (Q * hi + lo / W1) := by
    simp only [hs4a, SymState.toState_getReg, dwSymT4.res, RegFile.get, E.eval, BinOp.eval,
      hs3_x5, hs3_x28, hs3_x30, hmA, mW1, hnegW1, hdivQ, hdivLo]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add, ← hQdef, ← BitVec.ofNat_mul, bv_ofNat_add]
  have hs4a_28 : s4a.getReg .x28 = BitVec.ofNat 64 (lo % W1) := by
    simp only [hs4a, SymState.toState_getReg, dwSymT4.res, RegFile.get, E.eval, BinOp.eval, hs3_x5, hs3_x28, hmA, mW1, hremLo]
  have hs4a_29 : s4a.getReg .x29 = BitVec.ofNat 64 W1 := by
    simp only [hs4a, SymState.toState_getReg, dwSymT4.res, RegFile.get, E.eval, BinOp.eval, hs3_x5, hmA, mW1]
  have hs4a_31 : s4a.getReg .x31 = BitVec.ofNat 64 R := by
    simp only [hs4a, SymState.toState_getReg, dwSymT4.res, RegFile.get, E.eval, BinOp.eval, hs3_x5, hmA, mW1, hnegW1, hremR]
  have hs4a_30 : s4a.getReg .x30 = BitVec.ofNat 64 hi := (hr4a .x30 (by decide)).trans hs3_x30
  -- Radix-16 dw_red (words 29..42 -> word 43, <= 22 steps / <= 50 cycles!)
  have hfold := dw_fold_div_mod W1 lo hi hW1p (by omega)
  obtain ⟨s4b, nR, cR, hstR, hnR, hcR, hs4b_pc, hs4b_28', hs4b_12', hrR, hmR⟩ :=
    dw_red_radix16 hcode W1 R hW1p h16W1 hRlt hi (lo % W1) (Q * hi + lo / W1) s4a hhilt (Nat.mod_lt _ hW1p)
      hs4a_pc hs4a_28 hs4a_12 hs4a_29 hs4a_31 hs4a_30
  have hs4b_28 : s4b.getReg .x28 = BitVec.ofNat 64 x1 := by rw [hs4b_28', hfold.1]
  have hs4b_12 : s4b.getReg .x12 = BitVec.ofNat 64 q1_full := by rw [hs4b_12', hfold.2]
  have hr4b : RegsPreserved decodeWotsClob s s4b :=
    (hrA.trans (hr4a.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans (hrR.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hm4b : ∀ a, s4b.getMem a = s.getMem a := fun a => (hmR a).trans (hm4a a)
  have hs4b_x5 : s4b.getReg .x5 = X5 := (hrR .x5 (by decide)).trans ((hr4a .x5 (by decide)).trans hs3_x5)
  have hs4b_x6 : s4b.getReg .x6 = 4608#64 := (hrR .x6 (by decide)).trans ((hr4a .x6 (by decide)).trans hs3_x6)
  have hs4b_x7 : s4b.getReg .x7 = BitVec.ofNat 64 x0 := (hrR .x7 (by decide)).trans ((hr4a .x7 (by decide)).trans hs3_x7)
  have hs4b_x14 : s4b.getReg .x14 = BitVec.ofNat 64 T0 := (hrR .x14 (by decide)).trans ((hr4a .x14 (by decide)).trans hs3_x14)
  have hs4b_x17 : s4b.getReg .x17 = BitVec.ofNat 64 q0 := (hrR .x17 (by decide)).trans ((hr4a .x17 (by decide)).trans hs3_x17)
  -- T5 (words 43..58 -> word 59): carry = q0 + T0 * (q1_full % T1), load params, init loop0
  have hsubT5 : CodeAt image (base + BitVec.ofNat 64 (4 * 43)) dwBlkT5 := CodeAt.sub hcode 43 16 (by decide)
  have hoblT5 : dwSymT5.res.obligs s4b := by
    simp only [Result.obligs, dwSymT5.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs4b_x5]
    exact ⟨vX5 24 (by decide) (by decide), vX5 8 (by decide) (by decide),
           vX5 16 (by decide) (by decide), vX5 96 (by decide) (by decide)⟩
  have hst5 := symRun_reloc dwSymT5 dwIndepT5 hsubT5 s4b hs4b_pc hoblT5
  set s4 := dwSymT5.res.st.toState s4b (dwSymT5.res.pc.eval s4b + (base + BitVec.ofNat 64 (4 * 43) - 0x1000#64)) with hs4
  have hr5 : RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x13, .x15, .x16, .x17, .x29, .x30] s4b s4 :=
    SymState.regsPreserved dwPresT5 s4b _
  have hm5 : ∀ a, s4.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil dwMemT5 s4b _ a).trans (hm4b a)
  set carry := q0 + T0 * (q1_full % T1) with hcarrydef
  have hremT1 : rv64_remu (BitVec.ofNat 64 q1_full) (BitVec.ofNat 64 T1) = BitVec.ofNat 64 (q1_full % T1) :=
    rv64_remu_ofNat q1_full T1 (by omega) hT1p (by omega)
  have hcarry_bv : BitVec.ofNat 64 q0 + BitVec.ofNat 64 (q1_full % T1) * BitVec.ofNat 64 T0 = BitVec.ofNat 64 carry := by
    rw [← BitVec.ofNat_mul, bv_ofNat_add, Nat.mul_comm, ← hcarrydef]
  have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 59) := by
    simp only [hs4, SymState.toState_pc, dwSymT5.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 43)) 0x40#64
  have hs4_x5 : s4.getReg .x5 = BitVec.ofNat 64 carry := by
    simp only [hs4, SymState.toState_getReg, dwSymT5.res, RegFile.get, E.eval, BinOp.eval,
      hs4b_x5, hs4b_12, hs4b_x14, hs4b_x17, hm4b, mT1, hremT1, BitVec.add_zero]
    exact hcarry_bv
  have hs4_x6 : s4.getReg .x6 = ADDR_DIGITS := by
    simp only [hs4, SymState.toState_getReg, dwSymT5.res, RegFile.get, E.eval, BinOp.eval, hs4b_x6]
    decide
  have hs4_x7 : s4.getReg .x7 = BitVec.ofNat 64 x0 := (hr5 .x7 (by decide)).trans hs4b_x7
  have hs4_x28 : s4.getReg .x28 = BitVec.ofNat 64 x1 := (hr5 .x28 (by decide)).trans hs4b_28
  have hs4_x10 : s4.getReg .x10 = BitVec.ofNat 64 w := by
    simp only [hs4, SymState.toState_getReg, dwSymT5.res, RegFile.get, E.eval, BinOp.eval, hs4b_x5, hm4b, mW]
  have hs4_x11 : s4.getReg .x11 = BitVec.ofNat 64 (htL0 l) := by
    simp only [hs4, SymState.toState_getReg, dwSymT5.res, RegFile.get, E.eval, BinOp.eval, hL0eq]
  have hs4_x12 : s4.getReg .x12 = BitVec.ofNat 64 (htL0 l + htL1 l) := by
    simp only [hs4, SymState.toState_getReg, dwSymT5.res, RegFile.get, E.eval, BinOp.eval, hs4b_x5, hm4b, mL]
    have hneg1 : (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) := by decide
    rw [hneg1, bv_ofNat_add_neg_nat (by omega) (by omega), show htL l - 1 = htL0 l + htL1 l by omega]
  have hs4_x13 : s4.getReg .x13 = BitVec.ofNat 64 (htV l) := by
    simp only [hs4, SymState.toState_getReg, dwSymT5.res, RegFile.get, E.eval, BinOp.eval, hs4b_x5, hm4b, mV]
  have hs4_x15 : s4.getReg .x15 = BitVec.ofNat 64 (w - 2) := by
    simp only [hs4, SymState.toState_getReg, dwSymT5.res, RegFile.get, E.eval, BinOp.eval, hs4b_x5, hm4b, mW]
    have hneg2 : (18446744073709551614#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 2) := by decide
    rw [hneg2, bv_ofNat_add_neg_nat (by omega) (by omega)]
  have hs4_x16 : s4.getReg .x16 = BitVec.ofNat 64 0 := by
    simp only [hs4, SymState.toState_getReg, dwSymT5.res, RegFile.get, E.eval, BinOp.eval]
  have hs4_x17 : s4.getReg .x17 = ADDR_DIGITS + BitVec.ofNat 64 0 := by
    simp only [hs4, SymState.toState_getReg, dwSymT5.res, RegFile.get, E.eval, BinOp.eval, hs4b_x6]
    decide
  have hs4_x29 : s4.getReg .x29 = BitVec.ofNat 64 0 := by
    simp only [hs4, SymState.toState_getReg, dwSymT5.res, RegFile.get, E.eval, BinOp.eval]
  have hs4_x30 : s4.getReg .x30 = BitVec.ofNat 64 0 := by
    simp only [hs4, SymState.toState_getReg, dwSymT5.res, RegFile.get, E.eval, BinOp.eval]
  -- Loop 0 (words 59..68 -> word 69)
  set g0 : Nat → Nat := fun j => (x0 / w ^ j) % w
  set g1 : Nat → Nat := fun j => (x1 / w ^ j) % w
  obtain ⟨u0, n0, hstL0, _, hn0, hu0_pc, hu0_29, hu0_16, hu0_17, hu0_30, hu0_bytes, _, hru0, hmu0⟩ :=
    dw_loop0_spec hcode w (htL0 l) 0 x0 hw2 hw80 (by omega) (lt_trans hx0lt hW0lt) 0 0 0 (htL0 l) 0 s4
      (by omega) (by omega) hs4_pc (by simpa [BitVec.add_zero] using hs4_x6) (by simpa using hs4_x7) hs4_x10 hs4_x11 hs4_x15
      (by simpa [sumDigF] using hs4_x29) (by simpa [cntHitF] using hs4_x16)
      (by simpa [lastHitOff] using hs4_x17) hs4_x30
  -- Loop 1 (words 69..78 -> word 79, t1 = ADDR_DIGITS, t5 starts at htL0 l = 10, a2 = htL0 l + htL1 l)
  obtain ⟨u2, n1, hstL1, _, hn1, hu2_pc, hu2_29, hu2_16, hu2_17, hu2_bytes, hu2_prev, hru2, hmu2⟩ :=
    dw_loop1_spec hcode w (htL1 l) (htL0 l) x1 hw2 hw80 (by omega) (by omega)
      (sumDigF g0 (htL0 l)) (cntHitF g0 (w - 2) (htL0 l)) (lastHitOff g0 (w - 2) 0 0 (htL0 l)) (htL1 l) 0 u0
      (by omega) hL1p hu0_pc ((hru0 .x6 (by decide)).trans hs4_x6)
      (by simpa using (hru0 .x28 (by decide)).trans hs4_x28)
      ((hru0 .x10 (by decide)).trans hs4_x10)
      ((hru0 .x12 (by decide)).trans hs4_x12)
      ((hru0 .x15 (by decide)).trans hs4_x15)
      (by rw [hu0_29]; simp [sumDigF, g0])
      (by rw [hu0_16]; simp [cntHitF, g0])
      (by rw [hu0_17]; simp [lastHitOff, g0])
      (by simpa [Nat.add_zero] using hu0_30)
  -- Combined prefix up to u2 (word 79)
  have hstB := (((((hst02.trans hst3).trans hst4).trans hstR).trans hst5).trans hstL0).trans hstL1
  have hrB : RegsPreserved decodeWotsClob s u2 :=
    ((hr4b.trans (hr5.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans (hru0.mono (by decide))
      (fun _ h => h) (fun _ h => h)).trans (hru2.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hmB : MemEqOutside decodeWotsMem s u2 := fun a ha =>
    (hmu2 a ha).trans ((hmu0 a ha).trans (hm5 a))
  have hu2_5 : u2.getReg .x5 = BitVec.ofNat 64 carry :=
    (hru2 .x5 (by decide)).trans ((hru0 .x5 (by decide)).trans hs4_x5)
  have hu2_6 : u2.getReg .x6 = ADDR_DIGITS :=
    (hru2 .x6 (by decide)).trans ((hru0 .x6 (by decide)).trans hs4_x6)
  have hu2_10 : u2.getReg .x10 = BitVec.ofNat 64 w :=
    (hru2 .x10 (by decide)).trans ((hru0 .x10 (by decide)).trans hs4_x10)
  have hu2_12 : u2.getReg .x12 = BitVec.ofNat 64 (htL l - 1) := by
    rw [hru2 .x12 (by decide), hru0 .x12 (by decide), hs4_x12, show htL0 l + htL1 l = htL l - 1 by omega]
  have hu2_13 : u2.getReg .x13 = BitVec.ofNat 64 (htV l) :=
    (hru2 .x13 (by decide)).trans ((hru0 .x13 (by decide)).trans hs4_x13)
  have hu2_15 : u2.getReg .x15 = BitVec.ofNat 64 (w - 2) :=
    (hru2 .x15 (by decide)).trans ((hru0 .x15 (by decide)).trans hs4_x15)
  set pref := wotsPrefSum l x0 x1 with hprefdef
  have hpref_eq : sumDigF g0 (htL0 l) + sumDigF g1 (htL1 l) = pref := (wotsPrefSum_eq_sumDigF l x0 x1).symm
  have hpref_lt : pref < 2 ^ 64 := by
    have hle : ∀ (g : Nat → Nat) (n : Nat), (∀ i < n, g i < w) → sumDigF g n ≤ n * w := by
      intro g n; induction n with
      | zero => intro _; simp [sumDigF]
      | succ n ih => intro hg; rw [sumDigF, Nat.succ_mul]; have := ih (fun i hi => hg i (by omega)); have := hg n (by omega); omega
    have h1 := hle g0 (htL0 l) (fun i _ => Nat.mod_lt _ (by omega))
    have h2 := hle g1 (htL1 l) (fun i _ => Nat.mod_lt _ (by omega))
    nlinarith
  have hu2_29' : u2.getReg .x29 = BitVec.ofNat 64 pref := by rw [hu2_29, hpref_eq]
  have hdec_core : decodeHWotsCarry l ans =
      match unrankWotsCarry l x0 x1 with
      | none => none
      | some v => if wotsStep1Count l v ≤ 1 then some (v, carry) else none := by
    unfold decodeHWotsCarry; dsimp only
    rw [hW0toNat, hW1toNat, show WOTS_HIT_K * htCarryT1 l * htW1 l = LIM1 from rfl, if_pos ⟨hA, hB⟩]; cases unrankWotsCarry l x0 x1 <;> rfl
  -- K0 (word 79): bltu a3, t4, dw_fail (check pref <= V)
  have hsubK0 : CodeAt image (base + BitVec.ofNat 64 (4 * 79)) dwBlkK0 := CodeAt.sub hcode 79 1 (by decide)
  have hstK0 := symRun_reloc dwSymK0 dwIndepK0 hsubK0 u2 hu2_pc trivial
  set u3 := dwSymK0.res.st.toState u2 (dwSymK0.res.pc.eval u2 + (base + BitVec.ofNat 64 (4 * 79) - 0x1000#64)) with hu3
  have hrK0 : RegsPreserved [] u2 u3 := SymState.regsPreserved dwPresK0 u2 _
  have hmK0 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil dwMemK0 u2 _
  have hV_lt_pref : (BitVec.ofNat 64 (htV l)).ult (BitVec.ofNat 64 pref) = decide (htV l < pref) := by
    rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt hpref_lt]
  by_cases hP : pref ≤ htV l
  swap
  · have hu3_pc : u3.pc = base + BitVec.ofNat 64 (4 * 93) := by
      simp only [hu3, SymState.toState_pc, dwSymK0.res, E.eval, CmpOp.eval, hu2_13, hu2_29', hV_lt_pref,
        show htV l < pref by omega, decide_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 79)) 0x38#64
    have hnone : decodeHWotsCarry l ans = none := by
      rw [hdec_core]; unfold unrankWotsCarry; dsimp only; rw [dif_neg (fun h => hP h.1)]
    obtain ⟨t, hst, hpost⟩ := dw_fail_path hcode l ans s u3 _ _ (hstB.trans hstK0) hu3_pc
      (hrB.trans hrK0 (fun _ h => h) (by simp)) (fun a ha => (hmK0 a).trans (hmB a ha)) hnone
    exact ⟨t, _, _, hst, by simp only [dwSymT0.res, dwSymT1a.res, dwSymT1b.res, dwSymT4.res, dwSymT5.res, dwSymK0.res]; omega,
      by simp only [dwSymT0.res, dwSymT1a.res, dwSymT1b.res, dwSymT4.res, dwSymT5.res, dwSymK0.res]; omega, hpost⟩
  have hu3_pc : u3.pc = base + BitVec.ofNat 64 (4 * 80) := by
    simp only [hu3, SymState.toState_pc, dwSymK0.res, E.eval, CmpOp.eval, hu2_13, hu2_29', hV_lt_pref,
      show ¬ htV l < pref by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 79)) 4#64
  -- K1 (words 80..81): dLast = V - pref; bgeu dLast, w, dw_fail
  set dLast := htV l - pref with hdLastdef
  have hsubK1 : CodeAt image (base + BitVec.ofNat 64 (4 * 80)) dwBlkK1 := CodeAt.sub hcode 80 2 (by decide)
  have hstK1 := symRun_reloc dwSymK1 dwIndepK1 hsubK1 u3 hu3_pc trivial
  set u4 := dwSymK1.res.st.toState u3 (dwSymK1.res.pc.eval u3 + (base + BitVec.ofNat 64 (4 * 80) - 0x1000#64)) with hu4
  have hrK1 : RegsPreserved [.x31] u3 u4 := SymState.regsPreserved dwPresK1 u3 _
  have hmK1 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil dwMemK1 u3 _
  have hdLast_sub : BitVec.ofNat 64 (htV l) - BitVec.ofNat 64 pref = BitVec.ofNat 64 dLast :=
    bv_ofNat_sub hP hV
  have hdLast_ge : (!BitVec.ult (BitVec.ofNat 64 dLast) (BitVec.ofNat 64 w)) = decide (¬ dLast < w) := by
    rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), decide_not]
  by_cases hD : dLast < w
  swap
  · have hu4_pc : u4.pc = base + BitVec.ofNat 64 (4 * 93) := by
      simp only [hu4, SymState.toState_pc, dwSymK1.res, E.eval, CmpOp.eval, BinOp.eval,
        hrK0 .x13 (by decide), hu2_13, hrK0 .x29 (by decide), hu2_29', hrK0 .x10 (by decide), hu2_10,
        hdLast_sub, hdLast_ge, hD, not_false_eq_true, decide_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 80)) 0x34#64
    have hnone : decodeHWotsCarry l ans = none := by
      rw [hdec_core]; unfold unrankWotsCarry; dsimp only; rw [dif_neg (fun h => hD h.2)]
    obtain ⟨t, hst, hpost⟩ := dw_fail_path hcode l ans s u4 _ _ ((hstB.trans hstK0).trans hstK1) hu4_pc
      ((hrB.trans hrK0 (fun _ h => h) (by simp)).trans hrK1 (fun _ h => h) (by decide))
      (fun a ha => (hmK1 a).trans ((hmK0 a).trans (hmB a ha))) hnone
    exact ⟨t, _, _, hst, by simp only [dwSymT0.res, dwSymT1a.res, dwSymT1b.res, dwSymT4.res, dwSymT5.res, dwSymK0.res, dwSymK1.res]; omega,
      by simp only [dwSymT0.res, dwSymT1a.res, dwSymT1b.res, dwSymT4.res, dwSymT5.res, dwSymK0.res, dwSymK1.res]; omega, hpost⟩
  have hu4_pc : u4.pc = base + BitVec.ofNat 64 (4 * 82) := by
    simp only [hu4, SymState.toState_pc, dwSymK1.res, E.eval, CmpOp.eval, BinOp.eval,
      hrK0 .x13 (by decide), hu2_13, hrK0 .x29 (by decide), hu2_29', hrK0 .x10 (by decide), hu2_10,
      hdLast_sub, hdLast_ge, hD, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 80)) 8#64
  have hu4_31 : u4.getReg .x31 = BitVec.ofNat 64 dLast := by
    simp only [hu4, SymState.toState_getReg, dwSymK1.res, RegFile.get, E.eval, BinOp.eval,
      hrK0 .x13 (by decide), hu2_13, hrK0 .x29 (by decide), hu2_29', hdLast_sub]
  -- unrankWotsCarry l x0 x1 = some v
  obtain ⟨v, hv_eq⟩ : ∃ v, unrankWotsCarry l x0 x1 = some v := by
    unfold unrankWotsCarry; exact ⟨_, dif_pos ⟨hP, hD⟩⟩
  have hv_dig : ∀ i < htL l, wotsNat v i = wotsDigitOf l x0 x1 dLast i := by
    have hv' := hv_eq; unfold unrankWotsCarry at hv'; rw [dif_pos ⟨hP, hD⟩] at hv'
    injection hv' with hv''; subst hv''
    intro i hi; unfold wotsNat; rw [dif_pos (by omega)]
  -- K2 (word 82): a4 = t1 + a2 = ADDR_DIGITS + (L - 1)
  have hsubK2 : CodeAt image (base + BitVec.ofNat 64 (4 * 82)) dwBlkK2 := CodeAt.sub hcode 82 1 (by decide)
  have hstK2 := symRun_reloc dwSymK2 dwIndepK2 hsubK2 u4 hu4_pc trivial
  set u5 := dwSymK2.res.st.toState u4 (dwSymK2.res.pc.eval u4 + (base + BitVec.ofNat 64 (4 * 82) - 0x1000#64)) with hu5
  have hrK2 : RegsPreserved [.x14] u4 u5 := SymState.regsPreserved dwPresK2 u4 _
  have hmK2 : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil dwMemK2 u4 _
  have hu5_pc : u5.pc = base + BitVec.ofNat 64 (4 * 83) := by
    simp only [hu5, SymState.toState_pc, dwSymK2.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 82)) 4#64
  have hu5_14 : u5.getReg .x14 = ADDR_DIGITS + BitVec.ofNat 64 (htL l - 1) := by
    simp only [hu5, SymState.toState_getReg, dwSymK2.res, RegFile.get, E.eval, BinOp.eval,
      hrK1 .x6 (by decide), hrK0 .x6 (by decide), hu2_6,
      hrK1 .x12 (by decide), hrK0 .x12 (by decide), hu2_12]
  have hu5_31 : u5.getReg .x31 = BitVec.ofNat 64 dLast := (hrK2 .x31 (by decide)).trans hu4_31
  -- sb t6, 0(a4) at word 83
  have hsb_code83 : decodeWotsCode[83]? = some 0x01f70023#32 := rfl
  have hok_sb83 : htL l - 1 < 24 := by omega
  have hfetch_sb83 : fetch image u5 = some (.base (.SB .x14 .x31 0#12)) := by
    rw [CodeAt.fetch_at hcode 83 0x01f70023#32 hsb_code83 u5 hu5_pc, decode_sb_x14_x31_0]
  have hvalid_sb83 : accessValid (u5.getReg .x14 + signExtend12 0#12) 1 = true := by
    rw [hu5_14, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
    exact accessValid_digits_byte hok_sb83
  have hstSb83 := Steps.of_sb hfetch_sb83 hvalid_sb83
  set u6 := (u5.setByte (u5.getReg .x14 + signExtend12 0#12) ((u5.getReg .x31).truncate 8)).setPC (u5.pc + 4#64) with hu6
  have hrK_sb : RegsPreserved [] u5 u6 :=
    (setByte_regsPreserved [] u5 _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hrK_u6 : RegsPreserved decodeWotsClob s u6 :=
    ((((hrB.trans hrK0 (fun _ h => h) (by simp)).trans hrK1 (fun _ h => h) (by decide)).trans
      hrK2 (fun _ h => h) (by decide)).trans hrK_sb (fun _ h => h) (by simp))
  have hm_u6 : MemEqOutside decodeWotsMem s u6 := fun a ha => by
    have h1 := setByte_digits_wotsMem u5 (n := htL l - 1) hok_sb83 ((u5.getReg .x31).truncate 8) a ha
    simp only [hu6, MachineState.getMem_setPC, hu5_14, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
    exact h1.trans ((hmK2 a).trans ((hmK1 a).trans ((hmK0 a).trans (hmB a ha))))
  have hu6_pc : u6.pc = base + BitVec.ofNat 64 (4 * 84) := by
    simp only [hu6, pc_setPC, hu5_pc]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
  have hu6_31 : u6.getReg .x31 = BitVec.ofNat 64 dLast := (hrK_sb .x31 (by simp)).trans hu5_31
  have hu6_14 : u6.getReg .x14 = ADDR_DIGITS + BitVec.ofNat 64 (htL l - 1) := (hrK_sb .x14 (by simp)).trans hu5_14
  have hu6_15 : u6.getReg .x15 = BitVec.ofNat 64 (w - 2) :=
    (hrK_sb .x15 (by simp)).trans ((hrK2 .x15 (by decide)).trans ((hrK1 .x15 (by decide)).trans ((hrK0 .x15 (by decide)).trans hu2_15)))
  have hu6_16 : u6.getReg .x16 = BitVec.ofNat 64 (cntHitF g0 (w - 2) (htL0 l) + cntHitF g1 (w - 2) (htL1 l)) :=
    (hrK_sb .x16 (by simp)).trans ((hrK2 .x16 (by decide)).trans ((hrK1 .x16 (by decide)).trans ((hrK0 .x16 (by decide)).trans hu2_16)))
  have hu6_17 : u6.getReg .x17 = ADDR_DIGITS + BitVec.ofNat 64 (lastHitOff g1 (w - 2) (htL0 l) (lastHitOff g0 (w - 2) 0 0 (htL0 l)) (htL1 l)) :=
    (hrK_sb .x17 (by simp)).trans ((hrK2 .x17 (by decide)).trans ((hrK1 .x17 (by decide)).trans ((hrK0 .x17 (by decide)).trans hu2_17)))
  have hu6_5 : u6.getReg .x5 = BitVec.ofNat 64 carry :=
    (hrK_sb .x5 (by simp)).trans ((hrK2 .x5 (by decide)).trans ((hrK1 .x5 (by decide)).trans ((hrK0 .x5 (by decide)).trans hu2_5)))
  have hu6_6 : u6.getReg .x6 = ADDR_DIGITS :=
    (hrK_sb .x6 (by simp)).trans ((hrK2 .x6 (by decide)).trans ((hrK1 .x6 (by decide)).trans ((hrK0 .x6 (by decide)).trans hu2_6)))
  -- K3/K4 (words 84..86 -> word 87)
  have hsubK3 : CodeAt image (base + BitVec.ofNat 64 (4 * 84)) dwBlkK3 := CodeAt.sub hcode 84 1 (by decide)
  have hsubK4 : CodeAt image (base + BitVec.ofNat 64 (4 * 85)) dwBlkK4 := CodeAt.sub hcode 85 2 (by decide)
  have hstK3 := symRun_reloc dwSymK3 dwIndepK3 hsubK3 u6 hu6_pc trivial
  set u6b := dwSymK3.res.st.toState u6 (dwSymK3.res.pc.eval u6 + (base + BitVec.ofNat 64 (4 * 84) - 0x1000#64)) with hu6b
  have hrK3 : RegsPreserved [] u6 u6b := SymState.regsPreserved dwPresK3 u6 _
  have hmK3 : ∀ a, u6b.getMem a = u6.getMem a := SymState.memEq_of_nil dwMemK3 u6 _
  have hne_last : (BitVec.ofNat 64 dLast != BitVec.ofNat 64 (w - 2)) = decide (dLast ≠ w - 2) := by
    by_cases h : dLast = w - 2
    · simp [h]
    · have hne : BitVec.ofNat 64 dLast ≠ BitVec.ofNat 64 (w - 2) := by
        intro he; apply h; have := congrArg BitVec.toNat he
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact this
      rw [bne_iff_ne.mpr hne, decide_eq_true_eq.mpr h]
  have hcnt_eq : cntHitF g0 (w - 2) (htL0 l) + cntHitF g1 (w - 2) (htL1 l) + (if dLast = w - 2 then 1 else 0) = wotsStep1Count l v :=
    (wotsStep1Count_unrankCarry hv_eq).symm
  have hlast_step : ∃ (u7 : MachineState) (nL : Nat), Steps image u6 nL nL u7 ∧ nL ≤ 3 ∧
      u7.pc = base + BitVec.ofNat 64 (4 * 87) ∧
      u7.getReg .x16 = BitVec.ofNat 64 (wotsStep1Count l v) ∧
      u7.getReg .x17 = ADDR_DIGITS + BitVec.ofNat 64 (if dLast = w - 2 then htL l - 1
        else lastHitOff g1 (w - 2) (htL0 l) (lastHitOff g0 (w - 2) 0 0 (htL0 l)) (htL1 l)) ∧
      RegsPreserved [.x16, .x17] u6 u7 ∧ (∀ a, u7.getMem a = u6.getMem a) := by
    by_cases hdl : dLast = w - 2
    · have hu6b_pc : u6b.pc = base + BitVec.ofNat 64 (4 * 85) := by
        simp only [hu6b, SymState.toState_pc, dwSymK3.res, E.eval, CmpOp.eval, hu6_31, hu6_15, hne_last]
        simp only [hdl, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 84)) 4#64
      have hstK4 := symRun_reloc dwSymK4 dwIndepK4 hsubK4 u6b hu6b_pc trivial
      set u7 := dwSymK4.res.st.toState u6b (dwSymK4.res.pc.eval u6b + (base + BitVec.ofNat 64 (4 * 85) - 0x1000#64)) with hu7
      have hrK4 : RegsPreserved [.x16, .x17] u6b u7 := SymState.regsPreserved dwPresK4 u6b _
      have hmK4 : ∀ a, u7.getMem a = u6.getMem a := fun a => (SymState.memEq_of_nil dwMemK4 u6b _ a).trans (hmK3 a)
      refine ⟨u7, 3, Steps.of_eq (hstK3.trans hstK4) rfl rfl, le_rfl, ?_, ?_, ?_,
        hrK3.trans hrK4 (by decide) (fun _ h => h), hmK4⟩
      · simp only [hu7, SymState.toState_pc, dwSymK4.res, E.eval]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 85)) 8#64
      · simp only [hu7, SymState.toState_getReg, dwSymK4.res, RegFile.get, E.eval, BinOp.eval,
          hrK3 .x16 (by decide), hu6_16, bv_ofNat_add]
        rw [← hcnt_eq, if_pos hdl]
      · simp only [hu7, SymState.toState_getReg, dwSymK4.res, RegFile.get, E.eval, BinOp.eval,
          hrK3 .x14 (by decide), hu6_14, BitVec.add_zero, if_pos hdl]
    · have hu6b_pc : u6b.pc = base + BitVec.ofNat 64 (4 * 87) := by
        simp only [hu6b, SymState.toState_pc, dwSymK3.res, E.eval, CmpOp.eval, hu6_31, hu6_15, hne_last,
          hdl, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 84)) 0xc#64
      refine ⟨u6b, 1, hstK3, by omega, hu6b_pc, ?_, ?_, hrK3.mono (by decide), hmK3⟩
      · rw [hrK3 .x16 (by decide), hu6_16, ← hcnt_eq, if_neg hdl, Nat.add_zero]
      · rw [hrK3 .x17 (by decide), hu6_17, if_neg hdl]
  obtain ⟨u7, nL, hstL, hnL, hu7_pc, hu7_16, hu7_17, hrL, hmL⟩ := hlast_step
  have hstU7 := ((((hstB.trans hstK0).trans hstK1).trans hstK2).trans hstSb83).trans hstL
  have hrU7 : RegsPreserved decodeWotsClob s u7 := hrK_u6.trans (hrL.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hmU7 : MemEqOutside decodeWotsMem s u7 := fun a ha => (hmL a).trans (hm_u6 a ha)
  have hu7_5 : u7.getReg .x5 = BitVec.ofNat 64 carry := (hrL .x5 (by decide)).trans hu6_5
  have hu7_6 : u7.getReg .x6 = ADDR_DIGITS := (hrL .x6 (by decide)).trans hu6_6
  -- K5 (words 87..89): a2 = carry, t0 = 2, bgeu a6, t0, dw_fail
  have hsubK5 : CodeAt image (base + BitVec.ofNat 64 (4 * 87)) dwBlkK5 := CodeAt.sub hcode 87 3 (by decide)
  have hstK5 := symRun_reloc dwSymK5 dwIndepK5 hsubK5 u7 hu7_pc trivial
  set u8 := dwSymK5.res.st.toState u7 (dwSymK5.res.pc.eval u7 + (base + BitVec.ofNat 64 (4 * 87) - 0x1000#64)) with hu8
  have hrK5 : RegsPreserved [.x5, .x12] u7 u8 := SymState.regsPreserved dwPresK5 u7 _
  have hmK5 : ∀ a, u8.getMem a = u7.getMem a := SymState.memEq_of_nil dwMemK5 u7 _
  have hcntlt : wotsStep1Count l v < 2 ^ 64 := by
    have : wotsStep1Count l v ≤ 24 := by
      unfold wotsStep1Count
      calc (∑ i : Fin 24, if i.val < htL l ∧ (v i).val = htW l - 2 then 1 else 0)
          ≤ ∑ _i : Fin 24, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
        _ = 24 := by simp
    omega
  have hcnt_bv : (!(BitVec.ofNat 64 (wotsStep1Count l v)).ult (2#64)) = decide (¬ wotsStep1Count l v < 2) := by
    rw [BitVec.ult, bv_ofNat_toNat_of_lt hcntlt, show (2#64 : Word).toNat = 2 from rfl, decide_not]
  by_cases hC : wotsStep1Count l v < 2
  swap
  · have hu8_pc : u8.pc = base + BitVec.ofNat 64 (4 * 93) := by
      simp only [hu8, SymState.toState_pc, dwSymK5.res, E.eval, CmpOp.eval, hu7_16, hcnt_bv, hC,
        not_false_eq_true, decide_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 87)) 0x18#64
    have hnone : decodeHWotsCarry l ans = none := by
      rw [hdec_core, hv_eq]; simp [show ¬ wotsStep1Count l v ≤ 1 by omega]
    obtain ⟨t, hst, hpost⟩ := dw_fail_path hcode l ans s u8 _ _ (hstU7.trans hstK5) hu8_pc
      (hrU7.trans (hrK5.mono (by decide)) (fun _ h => h) (fun _ h => h))
      (fun a ha => (hmK5 a).trans (hmU7 a ha)) hnone
    exact ⟨t, _, _, hst,
      by simp only [dwSymT0.res, dwSymT1a.res, dwSymT1b.res, dwSymT4.res, dwSymT5.res, dwSymK0.res, dwSymK1.res, dwSymK2.res, dwSymK5.res]; omega,
      by simp only [dwSymT0.res, dwSymT1a.res, dwSymT1b.res, dwSymT4.res, dwSymT5.res, dwSymK0.res, dwSymK1.res, dwSymK2.res, dwSymK5.res]; omega, hpost⟩
  have hu8_pc : u8.pc = base + BitVec.ofNat 64 (4 * 90) := by
    simp only [hu8, SymState.toState_pc, dwSymK5.res, E.eval, CmpOp.eval, hu7_16, hcnt_bv, hC,
      not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 87)) 0xc#64
  have hu8_12 : u8.getReg .x12 = BitVec.ofNat 64 carry := by
    simp only [hu8, SymState.toState_getReg, dwSymK5.res, RegFile.get, E.eval, BinOp.eval, hu7_5, BitVec.add_zero]
  have hu8_6 : u8.getReg .x6 = ADDR_DIGITS := (hrK5 .x6 (by decide)).trans hu7_6
  -- Ok (words 90..91) + ret (word 92)
  have hsubOk : CodeAt image (base + BitVec.ofNat 64 (4 * 90)) dwBlkOk := CodeAt.sub hcode 90 2 (by decide)
  have hstOk := symRun_reloc dwSymOk dwIndepOk hsubOk u8 hu8_pc trivial
  set u9 := dwSymOk.res.st.toState u8 (dwSymOk.res.pc.eval u8 + (base + BitVec.ofNat 64 (4 * 90) - 0x1000#64)) with hu9
  have hrOk : RegsPreserved [.x10, .x11] u8 u9 := SymState.regsPreserved dwPresOk u8 _
  have hmOk : ∀ a, u9.getMem a = u8.getMem a := SymState.memEq_of_nil dwMemOk u8 _
  have hu9_pc : u9.pc = base + BitVec.ofNat 64 (4 * 92) := by
    simp only [hu9, SymState.toState_pc, dwSymOk.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 90)) 8#64
  have hu9_10 : u9.getReg .x10 = 1#64 := by
    simp only [hu9, SymState.toState_getReg, dwSymOk.res, RegFile.get, E.eval]
  have hu9_12 : u9.getReg .x12 = BitVec.ofNat 64 carry := (hrOk .x12 (by decide)).trans hu8_12
  have hret := Steps.of_ret hcode 92 rfl u9 hu9_pc
  set t := u9.setPC (u9.getReg .x1 &&& ~~~1#64) with ht
  have hrC : RegsPreserved decodeWotsClob s u9 :=
    (hrU7.trans (hrK5.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans (hrOk.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hdecv : decodeHWotsCarry l ans = some (v, carry) := by
    rw [hdec_core, hv_eq]; dsimp only; rw [if_pos (by omega)]
  have hlast : (if dLast = w - 2 then htL l - 1
      else lastHitOff g1 (w - 2) (htL0 l) (lastHitOff g0 (w - 2) 0 0 (htL0 l)) (htL1 l)) = Scheme.step1Idx l v :=
    (step1Idx_unrankCarry hv_eq (by omega)).symm
  have hu8_17 : u8.getReg .x17 = ADDR_DIGITS + BitVec.ofNat 64 (Scheme.step1Idx l v) := by
    rw [hrK5 .x17 (by decide), hu7_17, hlast]
  have hu9_11 : u9.getReg .x11 = BitVec.ofNat 64 (Scheme.step1Idx l v) := by
    simp only [hu9, SymState.toState_getReg, dwSymOk.res, RegFile.get, E.eval, BinOp.eval, hu8_17, hu8_6]
    generalize ADDR_DIGITS = a; generalize BitVec.ofNat 64 (Scheme.step1Idx l v) = x
    first
      | exact BitVec.add_sub_cancel_left a x
      | (rw [BitVec.add_comm]; exact BitVec.add_sub_cancel x a)
      | (rw [BitVec.sub_eq_add_neg, BitVec.add_comm a x, BitVec.add_assoc, BitVec.add_neg_eq_sub, BitVec.sub_self, BitVec.add_zero])
  have hbytes : ∀ i < htL l, (u9.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = wotsNat v i := by
    intro i hi
    have hbyte : u9.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) = u6.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) := by
      unfold MachineState.getByte; rw [hmOk, hmK5, hmL]
    rw [hbyte, hv_dig i hi]
    by_cases hlasti : i = htL l - 1
    · subst hlasti
      simp only [hu6, getByte_setPC, hu5_14, hu5_31, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [getByte_setByte_eq, bv_truncate8_ofNat_toNat (by omega)]
      unfold wotsDigitOf; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
    · have hne_sb : u6.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) = u2.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) := by
        simp only [hu6, getByte_setPC, hu5_14, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
        rw [getByte_setByte_ne _ _ _ _ (digits_addr_ne (by omega) hok_sb83 hlasti)]
        unfold MachineState.getByte; rw [hmK2, hmK1, hmK0]
      rw [hne_sb]
      by_cases hi0 : i < htL0 l
      · rw [hu2_prev i (by omega)]
        have := hu0_bytes i (by omega) hi0
        simp only [Nat.zero_add] at this
        rw [this]
        unfold wotsDigitOf; rw [if_pos hi0]
      · have := hu2_bytes (i - htL0 l) (by omega) (by omega)
        rw [show htL0 l + (i - htL0 l) = i by omega] at this
        rw [this]
        unfold wotsDigitOf; rw [if_neg hi0, if_pos (by omega)]
  refine ⟨t, _, _, Steps.of_eq (((hstU7.trans hstK5).trans hstOk).trans hret) rfl rfl,
    by simp only [dwSymT0.res, dwSymT1a.res, dwSymT1b.res, dwSymT4.res, dwSymT5.res, dwSymK0.res, dwSymK1.res, dwSymK2.res, dwSymK5.res, dwSymOk.res]; omega,
    by simp only [dwSymT0.res, dwSymT1a.res, dwSymT1b.res, dwSymT4.res, dwSymT5.res, dwSymK0.res, dwSymK1.res, dwSymK2.res, dwSymK5.res, dwSymOk.res]; omega, ?_⟩
  unfold DwPost
  refine ⟨by change u9.getReg .x1 &&& ~~~1#64 = _; rw [hrC .x1 (by decide)],
    fun v' c' hv' => ?_, (fun hn => by rw [hdecv] at hn; cases hn),
    fun r hr => by rw [ht, MachineState.getReg_setPC]; exact hrC r hr,
    fun a ha => by rw [ht, MachineState.getMem_setPC, hmOk, hmK5]; exact hmU7 a ha⟩
  rw [hdecv] at hv'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hv').symm
  exact ⟨by rw [ht, MachineState.getReg_setPC, hu9_10],
         by rw [ht, MachineState.getReg_setPC, hu9_11],
         by rw [ht, MachineState.getReg_setPC, hu9_12],
         fun i hi => by rw [ht, getByte_setPC]; exact hbytes i hi⟩


/-! ### Verifier WOTS decoder using the live parameter pointer -/

namespace VerifyWots

private def dwBlkA0 : List (BitVec 32) := (decodeWotsVerifyCode.drop 56).take 3
private def dwBlkB0 : List (BitVec 32) := (decodeWotsVerifyCode.drop 60).take 1
private def dwBlkC0 : List (BitVec 32) := (decodeWotsVerifyCode.drop 61).take 2
private def dwBlkD0 : List (BitVec 32) := (decodeWotsVerifyCode.drop 63).take 3
shrincs_block dwSymA0 := symRun {} dwBlkA0 0x1000#64 6
shrincs_block dwSymB0 := symRun {} dwBlkB0 0x1000#64 4
shrincs_block dwSymC0 := symRun {} dwBlkC0 0x1000#64 4
shrincs_block dwSymD0 := symRun {} dwBlkD0 0x1000#64 6
private theorem dwIndepA0 : allPcIndep dwBlkA0 = true := rfl
private theorem dwIndepB0 : allPcIndep dwBlkB0 = true := rfl
private theorem dwIndepC0 : allPcIndep dwBlkC0 = true := rfl
private theorem dwIndepD0 : allPcIndep dwBlkD0 = true := rfl
private theorem dwPresA0 : regFilePreserved [.x14, .x29, .x31] dwSymA0.res.st.regs = true := rfl
private theorem dwPresB0 : regFilePreserved [] dwSymB0.res.st.regs = true := rfl
private theorem dwPresC0 : regFilePreserved [.x16, .x17] dwSymC0.res.st.regs = true := rfl
private theorem dwPresD0 : regFilePreserved [.x7, .x30] dwSymD0.res.st.regs = true := rfl
private theorem dwMemA0 : dwSymA0.res.st.mem = [] := rfl
private theorem dwMemB0 : dwSymB0.res.st.mem = [] := rfl
private theorem dwMemC0 : dwSymC0.res.st.mem = [] := rfl
private theorem dwMemD0 : dwSymD0.res.st.mem = [] := rfl

/-- Digit loop 0 of `decode_wots` (`words 59..68`, exits at `word 69`). -/
private theorem dw_loop0_spec {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWotsVerifyCode)
    (w Lp off x : Nat) (hw2 : 2 ≤ w) (hw80 : w ≤ 80) (hoff : off + Lp ≤ 24) (hx : x < 2 ^ 64)
    (acc0 cnt0 init : Nat) :
    ∀ (rem k : Nat) (s : MachineState),
      k + rem = Lp → 1 ≤ rem →
      s.pc = base + BitVec.ofNat 64 (4 * 56) →
      s.getReg .x6 = ADDR_DIGITS + BitVec.ofNat 64 off →
      s.getReg .x7 = BitVec.ofNat 64 (x / w ^ k) →
      s.getReg .x10 = BitVec.ofNat 64 w →
      s.getReg .x11 = BitVec.ofNat 64 Lp →
      s.getReg .x15 = BitVec.ofNat 64 (w - 2) →
      s.getReg .x29 = BitVec.ofNat 64 (acc0 + sumDigF (fun j => (x / w ^ j) % w) k) →
      s.getReg .x16 = BitVec.ofNat 64 (cnt0 + cntHitF (fun j => (x / w ^ j) % w) (w - 2) k) →
      s.getReg .x17 = ADDR_DIGITS + BitVec.ofNat 64 (lastHitOff (fun j => (x / w ^ j) % w) (w - 2) off init k) →
      s.getReg .x30 = BitVec.ofNat 64 k →
      ∃ (t : MachineState) (n : Nat),
        Steps image s n (n + 6 * rem) t ∧ 8 * rem ≤ n ∧ n ≤ 10 * rem ∧
        t.pc = base + BitVec.ofNat 64 (4 * 66) ∧
        t.getReg .x29 = BitVec.ofNat 64 (acc0 + sumDigF (fun j => (x / w ^ j) % w) Lp) ∧
        t.getReg .x16 = BitVec.ofNat 64 (cnt0 + cntHitF (fun j => (x / w ^ j) % w) (w - 2) Lp) ∧
        t.getReg .x17 = ADDR_DIGITS + BitVec.ofNat 64 (lastHitOff (fun j => (x / w ^ j) % w) (w - 2) off init Lp) ∧
        t.getReg .x30 = BitVec.ofNat 64 Lp ∧
        (∀ j, k ≤ j → j < Lp → (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 (off + j))).toNat = (x / w ^ j) % w) ∧
        (∀ idx < off + k, t.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) =
          s.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx)) ∧
        RegsPreserved [.x7, .x14, .x16, .x17, .x29, .x30, .x31] s t ∧
        MemEqOutside decodeWotsMem s t := by
  have hw0 : 0 < w := by omega
  have hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 56)) dwBlkA0 := CodeAt.sub hcode 56 3 (by decide)
  have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 60)) dwBlkB0 := CodeAt.sub hcode 60 1 (by decide)
  have hsubC : CodeAt image (base + BitVec.ofNat 64 (4 * 61)) dwBlkC0 := CodeAt.sub hcode 61 2 (by decide)
  have hsubD : CodeAt image (base + BitVec.ofNat 64 (4 * 63)) dwBlkD0 := CodeAt.sub hcode 63 3 (by decide)
  have hsb_code : decodeWotsVerifyCode[59]? = some 0x01f70023#32 := rfl
  intro rem
  induction rem with
  | zero => intro k s _ hpos; omega
  | succ rem ih =>
    intro k s hkr _ hpc hx6 hxr hx10 hxb hx15 hx29 hx16 hx17 hx30
    set g : Nat → Nat := fun j => (x / w ^ j) % w with hg
    have hwk64 : x / w ^ k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
    set d := (x / w ^ k) % w with hd
    have hd_lt : d < w := Nat.mod_lt _ hw0
    have hgk : g k = d := rfl
    -- A: remu t6; add t4; add a4
    have hstA := symRun_reloc dwSymA0 dwIndepA0 hsubA s hpc trivial
    set s1 := dwSymA0.res.st.toState s
      (dwSymA0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 56) - 0x1000#64)) with hs1
    have hregs1 : RegsPreserved [.x14, .x29, .x31] s s1 := SymState.regsPreserved dwPresA0 s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil dwMemA0 s _
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 59) := by
      simp only [hs1, SymState.toState_pc, dwSymA0.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 56)) 0xc#64
    have hrem_bv : rv64_remu (BitVec.ofNat 64 (x / w ^ k)) (BitVec.ofNat 64 w) = BitVec.ofNat 64 d :=
      rv64_remu_ofNat _ _ hwk64 hw0 (by omega)
    have hs1_x31 : s1.getReg .x31 = BitVec.ofNat 64 d := by
      simp only [hs1, SymState.toState_getReg, dwSymA0.res, RegFile.get, E.eval, BinOp.eval, hxr, hx10, hrem_bv]
    have hsum1 : acc0 + sumDigF g (k + 1) = (acc0 + sumDigF g k) + d := by
      simp only [sumDigF, hgk]; omega
    have hs1_x29 : s1.getReg .x29 = BitVec.ofNat 64 (acc0 + sumDigF g (k + 1)) := by
      simp only [hs1, SymState.toState_getReg, dwSymA0.res, RegFile.get, E.eval, BinOp.eval, hxr, hx10, hx29,
        hrem_bv, bv_ofNat_add, hsum1]
    have hs1_x14 : s1.getReg .x14 = ADDR_DIGITS + BitVec.ofNat 64 (off + k) := by
      simp only [hs1, SymState.toState_getReg, dwSymA0.res, RegFile.get, E.eval, BinOp.eval, hx6, hx30]
      rw [BitVec.add_assoc, bv_ofNat_add]
    -- sb t6, 0(a4)
    have hfetch_sb : fetch image s1 = some (.base (.SB .x14 .x31 0#12)) := by
      rw [CodeAt.fetch_at hcode 59 0x01f70023#32 hsb_code s1 hs1_pc, decode_sb_x14_x31_0]
    have hvalid_sb : accessValid (s1.getReg .x14 + signExtend12 0#12) 1 = true := by
      rw [hs1_x14, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact accessValid_digits_byte (by omega)
    have hstSb := Steps.of_sb hfetch_sb hvalid_sb
    set s2 := (s1.setByte (s1.getReg .x14 + signExtend12 0#12) ((s1.getReg .x31).truncate 8)).setPC
      (s1.pc + 4#64) with hs2
    have hregs2 : RegsPreserved [.x14, .x29, .x31] s s2 :=
      hregs1.trans ((setByte_regsPreserved [] s1 _ _).trans (setPC_regsPreserved [] _ _)
        (fun _ h => h) (by simp)) (fun _ h => h) (by simp)
    have hmem2_out : MemEqOutside decodeWotsMem s s2 := fun a ha => by
      have h1 := setByte_digits_wotsMem s1 (n := off + k) (by omega) ((s1.getReg .x31).truncate 8) a ha
      simp only [hs2, MachineState.getMem_setPC, hs1_x14, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact h1.trans (hmem1 a)
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 60) := by
      simp only [hs2, pc_setPC, hs1_pc]
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
    have hs2_byte_eq : (s2.getByte (ADDR_DIGITS + BitVec.ofNat 64 (off + k))).toNat = d := by
      simp only [hs2, getByte_setPC, hs1_x14, hs1_x31, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [getByte_setByte_eq, bv_truncate8_ofNat_toNat (by omega)]
    have hs2_byte_ne : ∀ idx < 24, idx ≠ off + k →
        s2.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) := by
      intro idx hidx hne
      simp only [hs2, getByte_setPC, hs1_x14, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [getByte_setByte_ne _ _ _ _ (digits_addr_ne hidx (by omega) hne)]
      unfold MachineState.getByte; rw [hmem1]
    have hs2_x31 : s2.getReg .x31 = BitVec.ofNat 64 d := by
      rw [show s2.getReg .x31 = s1.getReg .x31 from rfl, hs1_x31]
    have hs2_x14 : s2.getReg .x14 = ADDR_DIGITS + BitVec.ofNat 64 (off + k) := by
      rw [show s2.getReg .x14 = s1.getReg .x14 from rfl, hs1_x14]
    have hs2_x15 : s2.getReg .x15 = BitVec.ofNat 64 (w - 2) := (hregs2 .x15 (by decide)).trans hx15
    have hs2_x16 : s2.getReg .x16 = BitVec.ofNat 64 (cnt0 + cntHitF g (w - 2) k) := (hregs2 .x16 (by decide)).trans hx16
    have hs2_x17 : s2.getReg .x17 = ADDR_DIGITS + BitVec.ofNat 64 (lastHitOff g (w - 2) off init k) :=
      (hregs2 .x17 (by decide)).trans hx17
    -- B (+ C): step-1 bookkeeping
    have hmid : ∃ (u : MachineState) (nBC : Nat), Steps image s2 nBC nBC u ∧ (nBC = 1 ∨ nBC = 3) ∧
        u.pc = base + BitVec.ofNat 64 (4 * 63) ∧
        u.getReg .x16 = BitVec.ofNat 64 (cnt0 + cntHitF g (w - 2) (k + 1)) ∧
        u.getReg .x17 = ADDR_DIGITS + BitVec.ofNat 64 (lastHitOff g (w - 2) off init (k + 1)) ∧
        RegsPreserved [.x16, .x17] s2 u ∧ (∀ a, u.getMem a = s2.getMem a) := by
      have hstB := symRun_reloc dwSymB0 dwIndepB0 hsubB s2 hs2_pc trivial
      set u1 := dwSymB0.res.st.toState s2
        (dwSymB0.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 60) - 0x1000#64)) with hu1
      have hregsB : RegsPreserved [] s2 u1 := SymState.regsPreserved dwPresB0 s2 _
      have hmemB : ∀ a, u1.getMem a = s2.getMem a := SymState.memEq_of_nil dwMemB0 s2 _
      by_cases hhit : d = w - 2
      · have hcmp : (BitVec.ofNat 64 d != BitVec.ofNat 64 (w - 2)) = false := by rw [hhit]; simp
        have hu1_pc : u1.pc = base + BitVec.ofNat 64 (4 * 61) := by
          simp only [hu1, SymState.toState_pc, dwSymB0.res, E.eval, CmpOp.eval, hs2_x31, hs2_x15, hcmp,
            Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 60)) 4#64
        have hstC := symRun_reloc dwSymC0 dwIndepC0 hsubC u1 hu1_pc trivial
        set u2 := dwSymC0.res.st.toState u1
          (dwSymC0.res.pc.eval u1 + (base + BitVec.ofNat 64 (4 * 61) - 0x1000#64)) with hu2
        refine ⟨u2, 3, Steps.of_eq (hstB.trans hstC) rfl rfl, Or.inr rfl, ?_, ?_, ?_,
          hregsB.trans (SymState.regsPreserved dwPresC0 u1 _) (by simp) (fun _ h => h),
          fun a => (SymState.memEq_of_nil dwMemC0 u1 _ a).trans (hmemB a)⟩
        · simp only [hu2, SymState.toState_pc, dwSymC0.res, E.eval]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 61)) 8#64
        · have h16 : u1.getReg .x16 = BitVec.ofNat 64 (cnt0 + cntHitF g (w - 2) k) :=
            (hregsB .x16 (by simp)).trans hs2_x16
          simp only [hu2, SymState.toState_getReg, dwSymC0.res, RegFile.get, E.eval, BinOp.eval, h16]
          rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
          congr 1; simp only [cntHitF, hgk, hhit, ↓reduceIte]; omega
        · have h14 : u1.getReg .x14 = ADDR_DIGITS + BitVec.ofNat 64 (off + k) :=
            (hregsB .x14 (by simp)).trans hs2_x14
          simp only [hu2, SymState.toState_getReg, dwSymC0.res, RegFile.get, E.eval, BinOp.eval, h14]
          simp only [lastHitOff, hgk, hhit, ↓reduceIte]
      · have hne64 : BitVec.ofNat 64 d ≠ BitVec.ofNat 64 (w - 2) := by
          intro h; apply hhit
          have := congrArg BitVec.toNat h
          rwa [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
        have hcmp : (BitVec.ofNat 64 d != BitVec.ofNat 64 (w - 2)) = true := bne_iff_ne.mpr hne64
        refine ⟨u1, 1, hstB, Or.inl rfl, ?_, ?_, ?_, hregsB.mono (by simp), hmemB⟩
        · simp only [hu1, SymState.toState_pc, dwSymB0.res, E.eval, CmpOp.eval, hs2_x31, hs2_x15, hcmp,
            ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 60)) 0xc#64
        · rw [hregsB .x16 (by simp), hs2_x16]; congr 2; simp only [cntHitF, hgk, hhit, ↓reduceIte]; omega
        · rw [hregsB .x17 (by simp), hs2_x17]; simp only [lastHitOff, hgk, hhit, ↓reduceIte]
    obtain ⟨u, nBC, hstBC, hnBC, hu_pc, hu_x16, hu_x17, hregsBC, hmemBC⟩ := hmid
    -- D: divu; addi t5; blt
    have hstD := symRun_reloc dwSymD0 dwIndepD0 hsubD u hu_pc trivial
    set s3 := dwSymD0.res.st.toState u
      (dwSymD0.res.pc.eval u + (base + BitVec.ofNat 64 (4 * 63) - 0x1000#64)) with hs3
    have hregsU : RegsPreserved [.x14, .x16, .x17, .x29, .x31] s u :=
      hregs2.trans hregsBC (by decide) (by decide)
    have hregs3 : RegsPreserved [.x7, .x14, .x16, .x17, .x29, .x30, .x31] s s3 :=
      hregsU.trans (SymState.regsPreserved dwPresD0 u _) (by decide) (by decide)
    have hmem3_eq : ∀ a, s3.getMem a = s2.getMem a := fun a =>
      (SymState.memEq_of_nil dwMemD0 u _ a).trans (hmemBC a)
    have hmem3_out : MemEqOutside decodeWotsMem s s3 := fun a ha => (hmem3_eq a).trans (hmem2_out a ha)
    have hu_xr : u.getReg .x7 = BitVec.ofNat 64 (x / w ^ k) := (hregsU .x7 (by decide)).trans hxr
    have hu_x10 : u.getReg .x10 = BitVec.ofNat 64 w := (hregsU .x10 (by decide)).trans hx10
    have hu_xb : u.getReg .x11 = BitVec.ofNat 64 Lp := (hregsU .x11 (by decide)).trans hxb
    have hu_x30 : u.getReg .x30 = BitVec.ofNat 64 k := (hregsU .x30 (by decide)).trans hx30
    have hs3_xr : s3.getReg .x7 = BitVec.ofNat 64 (x / w ^ (k + 1)) := by
      simp only [hs3, SymState.toState_getReg, dwSymD0.res, RegFile.get, E.eval, BinOp.eval, hu_xr, hu_x10]
      rw [rv64_divu_ofNat _ _ hwk64 hw0 (by omega), Nat.div_div_eq_div_mul, ← pow_succ]
    have hk_add : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
    have hs3_x30 : s3.getReg .x30 = BitVec.ofNat 64 (k + 1) := by
      simp only [hs3, SymState.toState_getReg, dwSymD0.res, RegFile.get, E.eval, BinOp.eval, hu_x30, hk_add]
    have hpD : RegsPreserved [.x7, .x30] u s3 := SymState.regsPreserved dwPresD0 u _
    have hs3_x29 : s3.getReg .x29 = BitVec.ofNat 64 (acc0 + sumDigF g (k + 1)) := by
      rw [hpD .x29 (by decide), hregsBC .x29 (by decide)]; exact hs1_x29
    have hs3_x16 : s3.getReg .x16 = BitVec.ofNat 64 (cnt0 + cntHitF g (w - 2) (k + 1)) := by
      rw [hpD .x16 (by decide)]; exact hu_x16
    have hs3_x17 : s3.getReg .x17 = ADDR_DIGITS + BitVec.ofNat 64 (lastHitOff g (w - 2) off init (k + 1)) := by
      rw [hpD .x17 (by decide)]; exact hu_x17
    have hbr : BitVec.slt (BitVec.ofNat 64 (k + 1)) (BitVec.ofNat 64 Lp) = decide (k + 1 < Lp) :=
      bv_ofNat_slt (by omega) (by omega)
    have hst_iter : Steps image s (7 + nBC) (7 + nBC + 6) s3 :=
      Steps.of_eq (((hstA.trans hstSb).trans hstBC).trans hstD) (by simp only [dwSymA0.res, dwSymD0.res] <;> omega)
        (by simp only [dwSymA0.res, dwSymD0.res] <;> omega)
    have hbyte_k : (s3.getByte (ADDR_DIGITS + BitVec.ofNat 64 (off + k))).toNat = d := by
      unfold MachineState.getByte; rw [hmem3_eq]; exact hs2_byte_eq
    have hbyte_ne : ∀ idx < 24, idx ≠ off + k →
        s3.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) := by
      intro idx hidx hne
      unfold MachineState.getByte; rw [hmem3_eq]; exact hs2_byte_ne idx hidx hne
    cases rem with
    | zero =>
      have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 66) := by
        simp only [hs3, SymState.toState_pc, dwSymD0.res, E.eval, BinOp.eval, CmpOp.eval, hu_x30, hu_xb, hk_add,
          hbr, show ¬ (k + 1 < Lp) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 63)) 0xc#64
      have hkL : k + 1 = Lp := by omega
      refine ⟨s3, 7 + nBC, by simpa using hst_iter, by omega, by omega, hs3_pc,
        by rw [hs3_x29, hkL], by rw [hs3_x16, hkL], by rw [hs3_x17, hkL], by rw [hs3_x30, hkL], ?_, ?_, hregs3, hmem3_out⟩
      · intro j hj1 hj2
        have hjk : j = k := by omega
        subst hjk; exact hbyte_k
      · intro idx hidx; exact hbyte_ne idx (by omega) (by omega)
    | succ rem' =>
      have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 56) := by
        simp only [hs3, SymState.toState_pc, dwSymD0.res, E.eval, BinOp.eval, CmpOp.eval, hu_x30, hu_xb, hk_add,
          hbr, show k + 1 < Lp by omega, decide_true, ↓reduceIte]
        simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 63)) 0xffffffffffffffe4#64
      obtain ⟨t, n', hstTail, hn1, hn2, htpc, htx29, htx16, htx17, htx30, htbytes, htprev, hrtail, hmtail⟩ :=
        ih (k + 1) s3 (by omega) (by omega) hs3_pc
          ((hregs3 .x6 (by decide)).trans hx6) hs3_xr
          ((hregs3 .x10 (by decide)).trans hx10) ((hregs3 .x11 (by decide)).trans hxb)
          ((hregs3 .x15 (by decide)).trans hx15) hs3_x29 hs3_x16 hs3_x17 hs3_x30
      refine ⟨t, (7 + nBC) + n', Steps.of_eq (hst_iter.trans hstTail) rfl (by omega), by omega, by omega,
        htpc, htx29, htx16, htx17, htx30, ?_, ?_, hregs3.trans hrtail (fun _ h => h) (fun _ h => h), hmem3_out.trans hmtail⟩
      · intro j hj1 hj2
        rcases Nat.eq_or_lt_of_le hj1 with hjk | hjk
        · subst hjk
          rw [htprev (off + k) (by omega)]; exact hbyte_k
        · exact htbytes j (by omega) hj2
      · intro idx hidx
        rw [htprev idx (by omega)]
        exact hbyte_ne idx (by omega) (by omega)

private def dwBlkA1 : List (BitVec 32) := (decodeWotsVerifyCode.drop 66).take 3
private def dwBlkB1 : List (BitVec 32) := (decodeWotsVerifyCode.drop 70).take 1
private def dwBlkC1 : List (BitVec 32) := (decodeWotsVerifyCode.drop 71).take 2
private def dwBlkD1 : List (BitVec 32) := (decodeWotsVerifyCode.drop 73).take 3
shrincs_block dwSymA1 := symRun {} dwBlkA1 0x1000#64 6
shrincs_block dwSymB1 := symRun {} dwBlkB1 0x1000#64 4
shrincs_block dwSymC1 := symRun {} dwBlkC1 0x1000#64 4
shrincs_block dwSymD1 := symRun {} dwBlkD1 0x1000#64 6
private theorem dwIndepA1 : allPcIndep dwBlkA1 = true := rfl
private theorem dwIndepB1 : allPcIndep dwBlkB1 = true := rfl
private theorem dwIndepC1 : allPcIndep dwBlkC1 = true := rfl
private theorem dwIndepD1 : allPcIndep dwBlkD1 = true := rfl
private theorem dwPresA1 : regFilePreserved [.x14, .x29, .x31] dwSymA1.res.st.regs = true := rfl
private theorem dwPresB1 : regFilePreserved [] dwSymB1.res.st.regs = true := rfl
private theorem dwPresC1 : regFilePreserved [.x16, .x17] dwSymC1.res.st.regs = true := rfl
private theorem dwPresD1 : regFilePreserved [.x28, .x30] dwSymD1.res.st.regs = true := rfl
private theorem dwMemA1 : dwSymA1.res.st.mem = [] := rfl
private theorem dwMemB1 : dwSymB1.res.st.mem = [] := rfl
private theorem dwMemC1 : dwSymC1.res.st.mem = [] := rfl
private theorem dwMemD1 : dwSymD1.res.st.mem = [] := rfl

/-- Digit loop 1 of `decode_wots` (`words 50..59`, exits at `word 60`): digit `j` of `x` (base `w`) is
    stored at `DIGITS[off + j]`, summed into `t4`, counted into `a6` when `= w - 2`, whose address goes to `a7`. -/
private theorem dw_loop1_spec {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWotsVerifyCode)
    (w Lp off x : Nat) (hw2 : 2 ≤ w) (hw80 : w ≤ 80) (hoff : off + Lp ≤ 24) (hx : x < 2 ^ 64)
    (acc0 cnt0 init : Nat) :
    ∀ (rem k : Nat) (s : MachineState),
      k + rem = Lp → 1 ≤ rem →
      s.pc = base + BitVec.ofNat 64 (4 * 66) →
      s.getReg .x6 = ADDR_DIGITS →
      s.getReg .x28 = BitVec.ofNat 64 (x / w ^ k) →
      s.getReg .x10 = BitVec.ofNat 64 w →
      s.getReg .x12 = BitVec.ofNat 64 (off + Lp) →
      s.getReg .x15 = BitVec.ofNat 64 (w - 2) →
      s.getReg .x29 = BitVec.ofNat 64 (acc0 + sumDigF (fun j => (x / w ^ j) % w) k) →
      s.getReg .x16 = BitVec.ofNat 64 (cnt0 + cntHitF (fun j => (x / w ^ j) % w) (w - 2) k) →
      s.getReg .x17 = ADDR_DIGITS + BitVec.ofNat 64 (lastHitOff (fun j => (x / w ^ j) % w) (w - 2) off init k) →
      s.getReg .x30 = BitVec.ofNat 64 (off + k) →
      ∃ (t : MachineState) (n : Nat),
        Steps image s n (n + 6 * rem) t ∧ 8 * rem ≤ n ∧ n ≤ 10 * rem ∧
        t.pc = base + BitVec.ofNat 64 (4 * 76) ∧
        t.getReg .x29 = BitVec.ofNat 64 (acc0 + sumDigF (fun j => (x / w ^ j) % w) Lp) ∧
        t.getReg .x16 = BitVec.ofNat 64 (cnt0 + cntHitF (fun j => (x / w ^ j) % w) (w - 2) Lp) ∧
        t.getReg .x17 = ADDR_DIGITS + BitVec.ofNat 64 (lastHitOff (fun j => (x / w ^ j) % w) (w - 2) off init Lp) ∧
        (∀ j, k ≤ j → j < Lp → (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 (off + j))).toNat = (x / w ^ j) % w) ∧
        (∀ idx < off + k, t.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) =
          s.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx)) ∧
        RegsPreserved [.x28, .x14, .x16, .x17, .x29, .x30, .x31] s t ∧
        MemEqOutside decodeWotsMem s t := by
  have hw0 : 0 < w := by omega
  have hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 66)) dwBlkA1 := CodeAt.sub hcode 66 3 (by decide)
  have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 70)) dwBlkB1 := CodeAt.sub hcode 70 1 (by decide)
  have hsubC : CodeAt image (base + BitVec.ofNat 64 (4 * 71)) dwBlkC1 := CodeAt.sub hcode 71 2 (by decide)
  have hsubD : CodeAt image (base + BitVec.ofNat 64 (4 * 73)) dwBlkD1 := CodeAt.sub hcode 73 3 (by decide)
  have hsb_code : decodeWotsVerifyCode[69]? = some 0x01f70023#32 := rfl
  intro rem
  induction rem with
  | zero => intro k s _ hpos; omega
  | succ rem ih =>
    intro k s hkr _ hpc hx6 hxr hx10 hxb hx15 hx29 hx16 hx17 hx30
    set g : Nat → Nat := fun j => (x / w ^ j) % w with hg
    have hwk64 : x / w ^ k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
    set d := (x / w ^ k) % w with hd
    have hd_lt : d < w := Nat.mod_lt _ hw0
    have hgk : g k = d := rfl
    -- A: remu t6; add t4; add a4
    have hstA := symRun_reloc dwSymA1 dwIndepA1 hsubA s hpc trivial
    set s1 := dwSymA1.res.st.toState s
      (dwSymA1.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 66) - 0x1000#64)) with hs1
    have hregs1 : RegsPreserved [.x14, .x29, .x31] s s1 := SymState.regsPreserved dwPresA1 s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil dwMemA1 s _
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 69) := by
      simp only [hs1, SymState.toState_pc, dwSymA1.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 66)) 0xc#64
    have hrem_bv : rv64_remu (BitVec.ofNat 64 (x / w ^ k)) (BitVec.ofNat 64 w) = BitVec.ofNat 64 d :=
      rv64_remu_ofNat _ _ hwk64 hw0 (by omega)
    have hs1_x31 : s1.getReg .x31 = BitVec.ofNat 64 d := by
      simp only [hs1, SymState.toState_getReg, dwSymA1.res, RegFile.get, E.eval, BinOp.eval, hxr, hx10, hrem_bv]
    have hsum1 : acc0 + sumDigF g (k + 1) = (acc0 + sumDigF g k) + d := by
      simp only [sumDigF, hgk]; omega
    have hs1_x29 : s1.getReg .x29 = BitVec.ofNat 64 (acc0 + sumDigF g (k + 1)) := by
      simp only [hs1, SymState.toState_getReg, dwSymA1.res, RegFile.get, E.eval, BinOp.eval, hxr, hx10, hx29,
        hrem_bv, bv_ofNat_add, hsum1]
    have hs1_x14 : s1.getReg .x14 = ADDR_DIGITS + BitVec.ofNat 64 (off + k) := by
      simp only [hs1, SymState.toState_getReg, dwSymA1.res, RegFile.get, E.eval, BinOp.eval, hx6, hx30]
    -- sb t6, 0(a4)
    have hfetch_sb : fetch image s1 = some (.base (.SB .x14 .x31 0#12)) := by
      rw [CodeAt.fetch_at hcode 69 0x01f70023#32 hsb_code s1 hs1_pc, decode_sb_x14_x31_0]
    have hvalid_sb : accessValid (s1.getReg .x14 + signExtend12 0#12) 1 = true := by
      rw [hs1_x14, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact accessValid_digits_byte (by omega)
    have hstSb := Steps.of_sb hfetch_sb hvalid_sb
    set s2 := (s1.setByte (s1.getReg .x14 + signExtend12 0#12) ((s1.getReg .x31).truncate 8)).setPC
      (s1.pc + 4#64) with hs2
    have hregs2 : RegsPreserved [.x14, .x29, .x31] s s2 :=
      hregs1.trans ((setByte_regsPreserved [] s1 _ _).trans (setPC_regsPreserved [] _ _)
        (fun _ h => h) (by simp)) (fun _ h => h) (by simp)
    have hmem2_out : MemEqOutside decodeWotsMem s s2 := fun a ha => by
      have h1 := setByte_digits_wotsMem s1 (n := off + k) (by omega) ((s1.getReg .x31).truncate 8) a ha
      simp only [hs2, MachineState.getMem_setPC, hs1_x14, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact h1.trans (hmem1 a)
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 70) := by
      simp only [hs2, pc_setPC, hs1_pc]
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
    have hs2_byte_eq : (s2.getByte (ADDR_DIGITS + BitVec.ofNat 64 (off + k))).toNat = d := by
      simp only [hs2, getByte_setPC, hs1_x14, hs1_x31, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [getByte_setByte_eq, bv_truncate8_ofNat_toNat (by omega)]
    have hs2_byte_ne : ∀ idx < 24, idx ≠ off + k →
        s2.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) := by
      intro idx hidx hne
      simp only [hs2, getByte_setPC, hs1_x14, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [getByte_setByte_ne _ _ _ _ (digits_addr_ne hidx (by omega) hne)]
      unfold MachineState.getByte; rw [hmem1]
    have hs2_x31 : s2.getReg .x31 = BitVec.ofNat 64 d := by
      rw [show s2.getReg .x31 = s1.getReg .x31 from rfl, hs1_x31]
    have hs2_x14 : s2.getReg .x14 = ADDR_DIGITS + BitVec.ofNat 64 (off + k) := by
      rw [show s2.getReg .x14 = s1.getReg .x14 from rfl, hs1_x14]
    have hs2_x15 : s2.getReg .x15 = BitVec.ofNat 64 (w - 2) := (hregs2 .x15 (by decide)).trans hx15
    have hs2_x16 : s2.getReg .x16 = BitVec.ofNat 64 (cnt0 + cntHitF g (w - 2) k) := (hregs2 .x16 (by decide)).trans hx16
    have hs2_x17 : s2.getReg .x17 = ADDR_DIGITS + BitVec.ofNat 64 (lastHitOff g (w - 2) off init k) :=
      (hregs2 .x17 (by decide)).trans hx17
    -- B (+ C): step-1 bookkeeping
    have hmid : ∃ (u : MachineState) (nBC : Nat), Steps image s2 nBC nBC u ∧ (nBC = 1 ∨ nBC = 3) ∧
        u.pc = base + BitVec.ofNat 64 (4 * 73) ∧
        u.getReg .x16 = BitVec.ofNat 64 (cnt0 + cntHitF g (w - 2) (k + 1)) ∧
        u.getReg .x17 = ADDR_DIGITS + BitVec.ofNat 64 (lastHitOff g (w - 2) off init (k + 1)) ∧
        RegsPreserved [.x16, .x17] s2 u ∧ (∀ a, u.getMem a = s2.getMem a) := by
      have hstB := symRun_reloc dwSymB1 dwIndepB1 hsubB s2 hs2_pc trivial
      set u1 := dwSymB1.res.st.toState s2
        (dwSymB1.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 70) - 0x1000#64)) with hu1
      have hregsB : RegsPreserved [] s2 u1 := SymState.regsPreserved dwPresB1 s2 _
      have hmemB : ∀ a, u1.getMem a = s2.getMem a := SymState.memEq_of_nil dwMemB1 s2 _
      by_cases hhit : d = w - 2
      · have hcmp : (BitVec.ofNat 64 d != BitVec.ofNat 64 (w - 2)) = false := by rw [hhit]; simp
        have hu1_pc : u1.pc = base + BitVec.ofNat 64 (4 * 71) := by
          simp only [hu1, SymState.toState_pc, dwSymB1.res, E.eval, CmpOp.eval, hs2_x31, hs2_x15, hcmp,
            Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 70)) 4#64
        have hstC := symRun_reloc dwSymC1 dwIndepC1 hsubC u1 hu1_pc trivial
        set u2 := dwSymC1.res.st.toState u1
          (dwSymC1.res.pc.eval u1 + (base + BitVec.ofNat 64 (4 * 71) - 0x1000#64)) with hu2
        refine ⟨u2, 3, Steps.of_eq (hstB.trans hstC) rfl rfl, Or.inr rfl, ?_, ?_, ?_,
          hregsB.trans (SymState.regsPreserved dwPresC1 u1 _) (by simp) (fun _ h => h),
          fun a => (SymState.memEq_of_nil dwMemC1 u1 _ a).trans (hmemB a)⟩
        · simp only [hu2, SymState.toState_pc, dwSymC1.res, E.eval]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 71)) 8#64
        · have h16 : u1.getReg .x16 = BitVec.ofNat 64 (cnt0 + cntHitF g (w - 2) k) :=
            (hregsB .x16 (by simp)).trans hs2_x16
          simp only [hu2, SymState.toState_getReg, dwSymC1.res, RegFile.get, E.eval, BinOp.eval, h16]
          rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
          congr 1; simp only [cntHitF, hgk, hhit, ↓reduceIte]; omega
        · have h14 : u1.getReg .x14 = ADDR_DIGITS + BitVec.ofNat 64 (off + k) :=
            (hregsB .x14 (by simp)).trans hs2_x14
          simp only [hu2, SymState.toState_getReg, dwSymC1.res, RegFile.get, E.eval, BinOp.eval, h14]
          simp only [lastHitOff, hgk, hhit, ↓reduceIte]
      · have hne64 : BitVec.ofNat 64 d ≠ BitVec.ofNat 64 (w - 2) := by
          intro h; apply hhit
          have := congrArg BitVec.toNat h
          rwa [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
        have hcmp : (BitVec.ofNat 64 d != BitVec.ofNat 64 (w - 2)) = true := bne_iff_ne.mpr hne64
        refine ⟨u1, 1, hstB, Or.inl rfl, ?_, ?_, ?_, hregsB.mono (by simp), hmemB⟩
        · simp only [hu1, SymState.toState_pc, dwSymB1.res, E.eval, CmpOp.eval, hs2_x31, hs2_x15, hcmp,
            ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 70)) 0xc#64
        · rw [hregsB .x16 (by simp), hs2_x16]; congr 2; simp only [cntHitF, hgk, hhit, ↓reduceIte]; omega
        · rw [hregsB .x17 (by simp), hs2_x17]; simp only [lastHitOff, hgk, hhit, ↓reduceIte]
    obtain ⟨u, nBC, hstBC, hnBC, hu_pc, hu_x16, hu_x17, hregsBC, hmemBC⟩ := hmid
    -- D: divu; addi t5; blt
    have hstD := symRun_reloc dwSymD1 dwIndepD1 hsubD u hu_pc trivial
    set s3 := dwSymD1.res.st.toState u
      (dwSymD1.res.pc.eval u + (base + BitVec.ofNat 64 (4 * 73) - 0x1000#64)) with hs3
    have hregsU : RegsPreserved [.x14, .x16, .x17, .x29, .x31] s u :=
      hregs2.trans hregsBC (by decide) (by decide)
    have hregs3 : RegsPreserved [.x28, .x14, .x16, .x17, .x29, .x30, .x31] s s3 :=
      hregsU.trans (SymState.regsPreserved dwPresD1 u _) (by decide) (by decide)
    have hmem3_eq : ∀ a, s3.getMem a = s2.getMem a := fun a =>
      (SymState.memEq_of_nil dwMemD1 u _ a).trans (hmemBC a)
    have hmem3_out : MemEqOutside decodeWotsMem s s3 := fun a ha => (hmem3_eq a).trans (hmem2_out a ha)
    have hu_xr : u.getReg .x28 = BitVec.ofNat 64 (x / w ^ k) := (hregsU .x28 (by decide)).trans hxr
    have hu_x10 : u.getReg .x10 = BitVec.ofNat 64 w := (hregsU .x10 (by decide)).trans hx10
    have hu_xb : u.getReg .x12 = BitVec.ofNat 64 (off + Lp) := (hregsU .x12 (by decide)).trans hxb
    have hu_x30 : u.getReg .x30 = BitVec.ofNat 64 (off + k) := (hregsU .x30 (by decide)).trans hx30
    have hs3_xr : s3.getReg .x28 = BitVec.ofNat 64 (x / w ^ (k + 1)) := by
      simp only [hs3, SymState.toState_getReg, dwSymD1.res, RegFile.get, E.eval, BinOp.eval, hu_xr, hu_x10]
      rw [rv64_divu_ofNat _ _ hwk64 hw0 (by omega), Nat.div_div_eq_div_mul, ← pow_succ]
    have hk_add : BitVec.ofNat 64 (off + k) + 1#64 = BitVec.ofNat 64 (off + (k + 1)) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add, Nat.add_assoc]
    have hs3_x30 : s3.getReg .x30 = BitVec.ofNat 64 (off + (k + 1)) := by
      simp only [hs3, SymState.toState_getReg, dwSymD1.res, RegFile.get, E.eval, BinOp.eval, hu_x30, hk_add]
    have hpD : RegsPreserved [.x28, .x30] u s3 := SymState.regsPreserved dwPresD1 u _
    have hs3_x29 : s3.getReg .x29 = BitVec.ofNat 64 (acc0 + sumDigF g (k + 1)) := by
      rw [hpD .x29 (by decide), hregsBC .x29 (by decide)]; exact hs1_x29
    have hs3_x16 : s3.getReg .x16 = BitVec.ofNat 64 (cnt0 + cntHitF g (w - 2) (k + 1)) := by
      rw [hpD .x16 (by decide)]; exact hu_x16
    have hs3_x17 : s3.getReg .x17 = ADDR_DIGITS + BitVec.ofNat 64 (lastHitOff g (w - 2) off init (k + 1)) := by
      rw [hpD .x17 (by decide)]; exact hu_x17
    have hbr : BitVec.slt (BitVec.ofNat 64 (off + (k + 1))) (BitVec.ofNat 64 (off + Lp)) = decide (off + (k + 1) < off + Lp) :=
      bv_ofNat_slt (by omega) (by omega)
    have hst_iter : Steps image s (7 + nBC) (7 + nBC + 6) s3 :=
      Steps.of_eq (((hstA.trans hstSb).trans hstBC).trans hstD) (by simp only [dwSymA1.res, dwSymD1.res] <;> omega)
        (by simp only [dwSymA1.res, dwSymD1.res] <;> omega)
    have hbyte_k : (s3.getByte (ADDR_DIGITS + BitVec.ofNat 64 (off + k))).toNat = d := by
      unfold MachineState.getByte; rw [hmem3_eq]; exact hs2_byte_eq
    have hbyte_ne : ∀ idx < 24, idx ≠ off + k →
        s3.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) := by
      intro idx hidx hne
      unfold MachineState.getByte; rw [hmem3_eq]; exact hs2_byte_ne idx hidx hne
    cases rem with
    | zero =>
      have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 76) := by
        simp only [hs3, SymState.toState_pc, dwSymD1.res, E.eval, BinOp.eval, CmpOp.eval, hu_x30, hu_xb, hk_add,
          hbr, show ¬ (off + (k + 1) < off + Lp) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 73)) 0xc#64
      have hkL : k + 1 = Lp := by omega
      refine ⟨s3, 7 + nBC, by simpa using hst_iter, by omega, by omega, hs3_pc,
        by rw [hs3_x29, hkL], by rw [hs3_x16, hkL], by rw [hs3_x17, hkL], ?_, ?_, hregs3, hmem3_out⟩
      · intro j hj1 hj2
        have hjk : j = k := by omega
        subst hjk; exact hbyte_k
      · intro idx hidx; exact hbyte_ne idx (by omega) (by omega)
    | succ rem' =>
      have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 66) := by
        simp only [hs3, SymState.toState_pc, dwSymD1.res, E.eval, BinOp.eval, CmpOp.eval, hu_x30, hu_xb, hk_add,
          hbr, show off + (k + 1) < off + Lp by omega, decide_true, ↓reduceIte]
        simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 73)) 0xffffffffffffffe4#64
      obtain ⟨t, n', hstTail, hn1, hn2, htpc, htx29, htx16, htx17, htbytes, htprev, hrtail, hmtail⟩ :=
        ih (k + 1) s3 (by omega) (by omega) hs3_pc
          ((hregs3 .x6 (by decide)).trans hx6) hs3_xr
          ((hregs3 .x10 (by decide)).trans hx10) ((hregs3 .x12 (by decide)).trans hxb)
          ((hregs3 .x15 (by decide)).trans hx15) hs3_x29 hs3_x16 hs3_x17 hs3_x30
      refine ⟨t, (7 + nBC) + n', Steps.of_eq (hst_iter.trans hstTail) rfl (by omega), by omega, by omega,
        htpc, htx29, htx16, htx17, ?_, ?_, hregs3.trans hrtail (fun _ h => h) (fun _ h => h), hmem3_out.trans hmtail⟩
      · intro j hj1 hj2
        rcases Nat.eq_or_lt_of_le hj1 with hjk | hjk
        · subst hjk
          rw [htprev (off + k) (by omega)]; exact hbyte_k
        · exact htbytes j (by omega) hj2
      · intro idx hidx
        rw [htprev idx (by omega)]
        exact hbyte_ne idx (by omega) (by omega)


/-! ### 5.4 Head, tail and the top-level `decodeWots_spec` -/

private theorem decode_lbu_x30_x6_16 : decodeInstruction 0x01034f03#32 = some (.base (.LBU .x30 .x6 16#12)) := rfl

private def dwBlkT0 : List (BitVec 32) := (decodeWotsVerifyCode.drop 0).take 8
private def dwBlkT1a : List (BitVec 32) := (decodeWotsVerifyCode.drop 8).take 3
private def dwBlkT1b : List (BitVec 32) := (decodeWotsVerifyCode.drop 12).take 2
private def dwBlkT2 : List (BitVec 32) := (decodeWotsVerifyCode.drop 14).take 1
private def dwBlkT3 : List (BitVec 32) := (decodeWotsVerifyCode.drop 15).take 2
private def dwBlkT4 : List (BitVec 32) := (decodeWotsVerifyCode.drop 17).take 9
private def dwBlkRedA : List (BitVec 32) := (decodeWotsVerifyCode.drop 26).take 8
private def dwBlkRedB : List (BitVec 32) := (decodeWotsVerifyCode.drop 34).take 6
private def dwBlkT5 : List (BitVec 32) := (decodeWotsVerifyCode.drop 40).take 16
private def dwBlkK0 : List (BitVec 32) := (decodeWotsVerifyCode.drop 76).take 1
private def dwBlkK1 : List (BitVec 32) := (decodeWotsVerifyCode.drop 77).take 2
private def dwBlkK2 : List (BitVec 32) := (decodeWotsVerifyCode.drop 79).take 1
private def dwBlkK3 : List (BitVec 32) := (decodeWotsVerifyCode.drop 81).take 1
private def dwBlkK4 : List (BitVec 32) := (decodeWotsVerifyCode.drop 82).take 2
private def dwBlkK5 : List (BitVec 32) := (decodeWotsVerifyCode.drop 84).take 3
private def dwBlkOk : List (BitVec 32) := (decodeWotsVerifyCode.drop 87).take 2
private def dwBlkFail : List (BitVec 32) := (decodeWotsVerifyCode.drop 90).take 1
shrincs_block dwSymT0 := symRun {} dwBlkT0 0x1000#64 14
shrincs_block dwSymT1a := symRun {} dwBlkT1a 0x1000#64 6
shrincs_block dwSymT1b := symRun {} dwBlkT1b 0x1000#64 4
shrincs_block dwSymT2 := symRun {} dwBlkT2 0x1000#64 4
shrincs_block dwSymT3 := symRun {} dwBlkT3 0x1000#64 4
shrincs_block dwSymT4 := symRun {} dwBlkT4 0x1000#64 14
shrincs_block dwSymRedA := symRun {} dwBlkRedA 0x1000#64 12
shrincs_block dwSymRedB := symRun {} dwBlkRedB 0x1000#64 10
shrincs_block dwSymT5 := symRun {} dwBlkT5 0x1000#64 20
shrincs_block dwSymK0 := symRun {} dwBlkK0 0x1000#64 4
shrincs_block dwSymK1 := symRun {} dwBlkK1 0x1000#64 4
shrincs_block dwSymK2 := symRun {} dwBlkK2 0x1000#64 4
shrincs_block dwSymK3 := symRun {} dwBlkK3 0x1000#64 4
shrincs_block dwSymK4 := symRun {} dwBlkK4 0x1000#64 4
shrincs_block dwSymK5 := symRun {} dwBlkK5 0x1000#64 6
shrincs_block dwSymOk := symRun {} dwBlkOk 0x1000#64 4
shrincs_block dwSymFail := symRun {} dwBlkFail 0x1000#64 4
private theorem dwIndepT0 : allPcIndep dwBlkT0 = true := rfl
private theorem dwIndepT1a : allPcIndep dwBlkT1a = true := rfl
private theorem dwIndepT1b : allPcIndep dwBlkT1b = true := rfl
private theorem dwIndepT2 : allPcIndep dwBlkT2 = true := rfl
private theorem dwIndepT3 : allPcIndep dwBlkT3 = true := rfl
private theorem dwIndepT4 : allPcIndep dwBlkT4 = true := rfl
private theorem dwIndepRedA : allPcIndep dwBlkRedA = true := rfl
private theorem dwIndepRedB : allPcIndep dwBlkRedB = true := rfl
private theorem dwIndepT5 : allPcIndep dwBlkT5 = true := rfl
private theorem dwIndepK0 : allPcIndep dwBlkK0 = true := rfl
private theorem dwIndepK1 : allPcIndep dwBlkK1 = true := rfl
private theorem dwIndepK2 : allPcIndep dwBlkK2 = true := rfl
private theorem dwIndepK3 : allPcIndep dwBlkK3 = true := rfl
private theorem dwIndepK4 : allPcIndep dwBlkK4 = true := rfl
private theorem dwIndepK5 : allPcIndep dwBlkK5 = true := rfl
private theorem dwIndepOk : allPcIndep dwBlkOk = true := rfl
private theorem dwIndepFail : allPcIndep dwBlkFail = true := rfl
private theorem dwPresT0 : regFilePreserved [.x5, .x6, .x7, .x14, .x29, .x31] dwSymT0.res.st.regs = true := rfl
private theorem dwPresT1a : regFilePreserved [.x7, .x17, .x28] dwSymT1a.res.st.regs = true := rfl
private theorem dwPresT1b : regFilePreserved [.x31] dwSymT1b.res.st.regs = true := rfl
private theorem dwPresT2 : regFilePreserved [] dwSymT2.res.st.regs = true := rfl
private theorem dwPresT3 : regFilePreserved [.x31] dwSymT3.res.st.regs = true := rfl
private theorem dwPresT4 : regFilePreserved [.x12, .x13, .x28, .x29, .x31] dwSymT4.res.st.regs = true := rfl
private theorem dwPresRedA : regFilePreserved [.x12, .x13, .x28, .x30] dwSymRedA.res.st.regs = true := rfl
private theorem dwPresRedB : regFilePreserved [.x12, .x13, .x31] dwSymRedB.res.st.regs = true := rfl
private theorem dwPresT5 : regFilePreserved [.x5, .x6, .x10, .x11, .x12, .x13, .x15, .x16, .x17, .x29, .x30] dwSymT5.res.st.regs = true := rfl
private theorem dwPresK0 : regFilePreserved [] dwSymK0.res.st.regs = true := rfl
private theorem dwPresK1 : regFilePreserved [.x31] dwSymK1.res.st.regs = true := rfl
private theorem dwPresK2 : regFilePreserved [.x14] dwSymK2.res.st.regs = true := rfl
private theorem dwPresK3 : regFilePreserved [] dwSymK3.res.st.regs = true := rfl
private theorem dwPresK4 : regFilePreserved [.x16, .x17] dwSymK4.res.st.regs = true := rfl
private theorem dwPresK5 : regFilePreserved [.x5, .x12] dwSymK5.res.st.regs = true := rfl
private theorem dwPresOk : regFilePreserved [.x10, .x11] dwSymOk.res.st.regs = true := rfl
private theorem dwPresFail : regFilePreserved [.x10] dwSymFail.res.st.regs = true := rfl
private theorem dwMemT0 : dwSymT0.res.st.mem = [] := rfl
private theorem dwMemT1a : dwSymT1a.res.st.mem = [] := rfl
private theorem dwMemT1b : dwSymT1b.res.st.mem = [] := rfl
private theorem dwMemT2 : dwSymT2.res.st.mem = [] := rfl
private theorem dwMemT3 : dwSymT3.res.st.mem = [] := rfl
private theorem dwMemT4 : dwSymT4.res.st.mem = [] := rfl
private theorem dwMemRedA : dwSymRedA.res.st.mem = [] := rfl
private theorem dwMemRedB : dwSymRedB.res.st.mem = [] := rfl
private theorem dwMemT5 : dwSymT5.res.st.mem = [] := rfl
private theorem dwMemK0 : dwSymK0.res.st.mem = [] := rfl
private theorem dwMemK1 : dwSymK1.res.st.mem = [] := rfl
private theorem dwMemK2 : dwSymK2.res.st.mem = [] := rfl
private theorem dwMemK3 : dwSymK3.res.st.mem = [] := rfl
private theorem dwMemK4 : dwSymK4.res.st.mem = [] := rfl
private theorem dwMemK5 : dwSymK5.res.st.mem = [] := rfl
private theorem dwMemOk : dwSymOk.res.st.mem = [] := rfl
private theorem dwMemFail : dwSymFail.res.st.mem = [] := rfl

private theorem dw_fail_tail {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWotsVerifyCode) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 90)) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = 0#64 ∧
      RegsPreserved [.x10] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hsubF : CodeAt image (base + BitVec.ofNat 64 (4 * 90)) dwBlkFail := CodeAt.sub hcode 90 1 (by decide)
  have hst := symRun_reloc dwSymFail dwIndepFail hsubF s hpc trivial
  set s1 := dwSymFail.res.st.toState s (dwSymFail.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 90) - 0x1000#64)) with hs1
  have hregs1 : RegsPreserved [.x10] s s1 := SymState.regsPreserved dwPresFail s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil dwMemFail s _
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 91) := by
    simp only [hs1, SymState.toState_pc, dwSymFail.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 90)) 4#64
  have hret := Steps.of_ret hcode 91 rfl s1 hs1_pc
  refine ⟨s1.setPC (s1.getReg .x1 &&& ~~~1#64), Steps.of_eq (hst.trans hret) rfl rfl,
    by change s1.getReg .x1 &&& ~~~1#64 = _; rw [hregs1 .x1 (by decide)],
    by simp only [MachineState.getReg_setPC, hs1, SymState.toState_getReg, dwSymFail.res, RegFile.get, E.eval],
    hregs1.trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp),
    fun a => by rw [MachineState.getMem_setPC]; exact hmem1 a⟩

private theorem dw_red_half {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWotsVerifyCode) (W1 R : Nat) (hW1 : 0 < W1) (h16 : 16 * W1 < 2 ^ 64) (hRlt : R < W1)
    (rem acc q : Nat) (s : MachineState) (hrem : rem < 256) (hacc : acc < W1)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 26))
    (h28 : s.getReg .x28 = BitVec.ofNat 64 acc)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 q)
    (h29 : s.getReg .x29 = BitVec.ofNat 64 W1)
    (h31 : s.getReg .x31 = BitVec.ofNat 64 R)
    (h30 : s.getReg .x30 = BitVec.ofNat 64 rem) :
    ∃ t, Steps image s dwSymRedA.res.steps dwSymRedA.res.cycles t ∧
      t.pc = (if rem / 16 = 0 then base + BitVec.ofNat 64 (4 * 40) else base + BitVec.ofNat 64 (4 * 34)) ∧
      t.getReg .x28 = BitVec.ofNat 64 ((acc + (rem % 16) * R) % W1) ∧
      t.getReg .x12 = BitVec.ofNat 64 (q + (acc + (rem % 16) * R) / W1) ∧
      t.getReg .x30 = BitVec.ofNat 64 (rem / 16) ∧
      RegsPreserved [.x12, .x13, .x28, .x30] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) dwBlkRedA := CodeAt.sub hcode 26 8 (by decide)
  have hst := symRun_reloc dwSymRedA dwIndepRedA hsubA s hpc trivial
  set t := dwSymRedA.res.st.toState s (dwSymRedA.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 26) - 0x1000#64)) with ht
  have hnib : rem % 16 < 16 := Nat.mod_lt _ (by omega)
  have hsum_lt : acc + (rem % 16) * R < 2 ^ 64 := by
    have : (rem % 16) * R ≤ 15 * W1 := Nat.mul_le_mul (by omega) (le_of_lt hRlt)
    omega
  have hmul : BitVec.ofNat 64 (rem % 16) * BitVec.ofNat 64 R = BitVec.ofNat 64 ((rem % 16) * R) :=
    (BitVec.ofNat_mul _ _).symm
  have hadd : BitVec.ofNat 64 acc + BitVec.ofNat 64 ((rem % 16) * R) = BitVec.ofNat 64 (acc + (rem % 16) * R) :=
    bv_ofNat_add _ _
  have hdiv : rv64_divu (BitVec.ofNat 64 (acc + (rem % 16) * R)) (BitVec.ofNat 64 W1) =
      BitVec.ofNat 64 ((acc + (rem % 16) * R) / W1) := rv64_divu_ofNat _ _ hsum_lt hW1 (by omega)
  have hremu : rv64_remu (BitVec.ofNat 64 (acc + (rem % 16) * R)) (BitVec.ofNat 64 W1) =
      BitVec.ofNat 64 ((acc + (rem % 16) * R) % W1) := rv64_remu_ofNat _ _ hsum_lt hW1 (by omega)
  have hshr : (BitVec.ofNat 64 rem >>> ((4#64 : Word).toNat % 64)) = BitVec.ofNat 64 (rem / 16) :=
    dw_bv_srl4 rem hrem
  have hEq : (BitVec.ofNat 64 (rem / 16) == 0#64) = decide (rem / 16 = 0) := by
    by_cases h0 : rem / 16 = 0
    · simp [h0]
    · have hne : BitVec.ofNat 64 (rem / 16) ≠ 0#64 := by
        intro he; apply h0; have := congrArg BitVec.toNat he
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; simpa using this
      simp [hne, h0]
  refine ⟨t, hst, ?_, ?_, ?_, ?_,
    SymState.regsPreserved dwPresRedA s _, SymState.memEq_of_nil dwMemRedA s _⟩
  · simp only [ht, SymState.toState_pc, dwSymRedA.res, E.eval, CmpOp.eval, BinOp.eval, h30, hshr, hEq]
    by_cases h0 : rem / 16 = 0
    · simp only [h0, decide_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 26)) 0x38#64
    · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 26)) 0x20#64
  · simp only [ht, SymState.toState_getReg, dwSymRedA.res, RegFile.get, E.eval, BinOp.eval,
      h28, h29, h30, h31, dw_bv_and15 rem hrem, hmul, hadd, hremu]
  · simp only [ht, SymState.toState_getReg, dwSymRedA.res, RegFile.get, E.eval, BinOp.eval,
      h12, h28, h29, h30, h31, dw_bv_and15 rem hrem, hmul, hadd, hdiv, bv_ofNat_add]
  · simp only [ht, SymState.toState_getReg, dwSymRedA.res, RegFile.get, E.eval, BinOp.eval, h30, hshr]

/-- Exact 2-iteration radix-16 reduction `dw_red` (`words 29..42`, exits at `word 43`):
    for `hi < 256` and `16 * W1 < 2^64`, completes in `≤ 22` steps and `≤ 50` cycles! -/
private theorem dw_red_radix16 {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWotsVerifyCode) (W1 R : Nat) (hW1 : 0 < W1) (h16 : 16 * W1 < 2 ^ 64) (hRlt : R < W1)
    (hi acc q : Nat) (s : MachineState) (hhi : hi < 256) (hacc : acc < W1)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 26))
    (h28 : s.getReg .x28 = BitVec.ofNat 64 acc)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 q)
    (h29 : s.getReg .x29 = BitVec.ofNat 64 W1)
    (h31 : s.getReg .x31 = BitVec.ofNat 64 R)
    (h30 : s.getReg .x30 = BitVec.ofNat 64 hi) :
    ∃ (t : MachineState) (n c : Nat), Steps image s n c t ∧ n ≤ 22 ∧ c ≤ 50 ∧
      t.pc = base + BitVec.ofNat 64 (4 * 40) ∧
      t.getReg .x28 = BitVec.ofNat 64 ((acc + hi * R) % W1) ∧
      t.getReg .x12 = BitVec.ofNat 64 (q + (acc + hi * R) / W1) ∧
      RegsPreserved [.x12, .x13, .x28, .x30, .x31] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨u1, hs1, hu1pc, hu1_28, hu1_12, hu1_30, hr1, hm1⟩ :=
    dw_red_half hcode W1 R hW1 h16 hRlt hi acc q s hhi hacc hpc h28 h12 h29 h31 h30
  by_cases hhi0 : hi / 16 = 0
  · rw [if_pos hhi0] at hu1pc
    have hhi_eq : hi % 16 = hi := Nat.mod_eq_of_lt (by omega)
    rw [hhi_eq] at hu1_28 hu1_12
    exact ⟨u1, _, _, hs1, by simp only [dwSymRedA.res]; omega, by simp only [dwSymRedA.res]; omega,
      hu1pc, hu1_28, hu1_12, hr1.mono (by decide), hm1⟩
  · rw [if_neg hhi0] at hu1pc
    have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 34)) dwBlkRedB := CodeAt.sub hcode 34 6 (by decide)
    have hs2 := symRun_reloc dwSymRedB dwIndepRedB hsubB u1 hu1pc trivial
    set u2 := dwSymRedB.res.st.toState u1 (dwSymRedB.res.pc.eval u1 + (base + BitVec.ofNat 64 (4 * 34) - 0x1000#64)) with hu2
    have hr2 : RegsPreserved [.x12, .x13, .x31] u1 u2 := SymState.regsPreserved dwPresRedB u1 _
    have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil dwMemRedB u1 _
    have hu1_29 : u1.getReg .x29 = BitVec.ofNat 64 W1 := (hr1 .x29 (by decide)).trans h29
    have hu1_31 : u1.getReg .x31 = BitVec.ofNat 64 R := (hr1 .x31 (by decide)).trans h31
    have h16R_lt : 16 * R < 2 ^ 64 := by nlinarith
    have hsll : (BitVec.ofNat 64 R <<< ((4#64 : Word).toNat % 64)) = BitVec.ofNat 64 (16 * R) :=
      dw_bv_sll4 R h16R_lt
    have hdiv16 : rv64_divu (BitVec.ofNat 64 (16 * R)) (BitVec.ofNat 64 W1) = BitVec.ofNat 64 (16 * R / W1) :=
      rv64_divu_ofNat _ _ h16R_lt hW1 (by omega)
    have hrem16 : rv64_remu (BitVec.ofNat 64 (16 * R)) (BitVec.ofNat 64 W1) = BitVec.ofNat 64 (16 * R % W1) :=
      rv64_remu_ofNat _ _ h16R_lt hW1 (by omega)
    have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 26) := by
      simp only [hu2, SymState.toState_pc, dwSymRedB.res, E.eval]
      simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 34)) 0xffffffffffffffe0#64
    have hu2_31 : u2.getReg .x31 = BitVec.ofNat 64 (16 * R % W1) := by
      simp only [hu2, SymState.toState_getReg, dwSymRedB.res, RegFile.get, E.eval, BinOp.eval,
        hu1_31, hu1_29, hsll, hrem16]
    have hu2_12 : u2.getReg .x12 = BitVec.ofNat 64 (q + (acc + (hi % 16) * R) / W1 + (16 * R / W1) * (hi / 16)) := by
      simp only [hu2, SymState.toState_getReg, dwSymRedB.res, RegFile.get, E.eval, BinOp.eval,
        hu1_12, hu1_31, hu1_29, hu1_30, hsll, hdiv16]
      rw [← BitVec.ofNat_mul, bv_ofNat_add]
    obtain ⟨u3, hs3, hu3pc, hu3_28, hu3_12, _, hr3, hm3⟩ :=
      dw_red_half hcode W1 (16 * R % W1) hW1 h16 (Nat.mod_lt _ hW1)
        (hi / 16) ((acc + (hi % 16) * R) % W1) (q + (acc + (hi % 16) * R) / W1 + (16 * R / W1) * (hi / 16))
        u2 (by omega) (Nat.mod_lt _ hW1) hu2pc
        ((hr2 .x28 (by decide)).trans hu1_28) hu2_12
        ((hr2 .x29 (by decide)).trans hu1_29) hu2_31
        ((hr2 .x30 (by decide)).trans hu1_30)
    have hhi2_zero : (hi / 16) / 16 = 0 := by omega
    rw [if_pos hhi2_zero] at hu3pc
    have hhi2_mod : (hi / 16) % 16 = hi / 16 := Nat.mod_eq_of_lt (by omega)
    rw [hhi2_mod] at hu3_28 hu3_12
    set A1 := acc + (hi % 16) * R with hA1
    set B2 := A1 % W1 + (hi / 16) * (16 * R % W1) with hB2
    have hsplit : acc + hi * R = (A1 / W1 + (16 * R / W1) * (hi / 16)) * W1 + B2 := by
      have h1 := Nat.div_add_mod hi 16
      have h2 := Nat.div_add_mod A1 W1
      have h3 := Nat.div_add_mod (16 * R) W1
      calc acc + hi * R
          = acc + (16 * (hi / 16) + hi % 16) * R := by rw [h1]
        _ = (acc + hi % 16 * R) + (hi / 16) * (16 * R) := by ring
        _ = (W1 * (A1 / W1) + A1 % W1) + (hi / 16) * (W1 * (16 * R / W1) + 16 * R % W1) := by conv_lhs => rw [← hA1, ← h2, ← h3]
        _ = (A1 / W1 + (16 * R / W1) * (hi / 16)) * W1 + B2 := by rw [hB2]; ring
    have hmod_eq : B2 % W1 = (acc + hi * R) % W1 := by
      conv_rhs => rw [hsplit, Nat.mul_add_mod_self_right]
    have hdiv_eq : (A1 / W1 + (16 * R / W1) * (hi / 16)) + B2 / W1 = (acc + hi * R) / W1 := by
      conv_rhs => rw [hsplit, Nat.mul_comm _ W1, Nat.mul_add_div hW1]
    refine ⟨u3, _, _, (hs1.trans hs2).trans hs3,
      by simp only [dwSymRedA.res, dwSymRedB.res]; omega,
      by simp only [dwSymRedA.res, dwSymRedB.res]; omega,
      hu3pc, ?_, ?_,
      (hr1.trans hr2 (by decide) (by decide)).trans hr3 (fun _ h => h) (by decide),
      fun a => (hm3 a).trans ((hm2 a).trans (hm1 a))⟩
    · rw [hu3_28, hmod_eq]
    · rw [hu3_12, ← hdiv_eq]; congr 1; omega

/-- Exact quotient and remainder identity for the `dw_red` folding of `lo + 2^64 * hi` by `W1`. -/
private theorem dw_fail_path {image : Image} {base : Word} (hcode : CodeAt image base decodeWotsVerifyCode)
    (l : Nat) (ans : BitVec 256) (s u : MachineState) (n c : Nat) (hst : Steps image s n c u)
    (hupc : u.pc = base + BitVec.ofNat 64 (4 * 90)) (hregs : RegsPreserved decodeWotsClob s u)
    (hmem : MemEqOutside decodeWotsMem s u) (hnone : decodeHWotsCarry l ans = none) :
    ∃ t, Steps image s (n + 2) (c + 2) t ∧ DwPost l ans s t := by
  obtain ⟨t, hst2, htpc, htx10, hr2, hm2⟩ := dw_fail_tail hcode u hupc
  refine ⟨t, hst.trans hst2, ?_⟩
  unfold DwPost
  refine ⟨by rw [htpc, hregs .x1 (by decide)], (fun v cv hv => by rw [hnone] at hv; cases hv), fun _ => htx10,
    hregs.trans hr2 (fun _ h => h) (by decide), fun a ha => (hm2 a).trans (hmem a ha)⟩

set_option maxHeartbeats 4000000 in
/-- **`decode_wots` spec** (`92` insns, B1 digest carry + `htx` step-1 filter, radix-16 `dw_red`):
    for layer `l < 4`, with `HT_PARAMS` initialised and the `H_wots` answer `ans` at `HOUT`, returns
    `a0 = 1`, `a1 = step1Idx l v`, `a2 = carry`, and the `htL l` digits of `v` at `DIGITS` iff
    `decodeHWotsCarry l ans = some (v, carry)`, else `a0 = 0`. `≤ 317` steps, `≤ 497` cycles. -/
theorem decodeWots_spec {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWotsVerifyCode)
    (l : Nat) (hl : l < 4) (ans : BitVec 256) (s : MachineState) (hpc : s.pc = base)
    (hParam : s.getReg .x26 = (BitVec.ofNat 64 l <<< 7) + 12288#64) (htab : TablesAndCtrs.HtParamsTableAt s)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ (t : MachineState) (n c : Nat), Steps image s n c t ∧ n ≤ 317 ∧ c ≤ 497 ∧ DwPost l ans s t := by
  obtain ⟨hw2, hw80, hL, hL0eq, hL1eq, hL1p, hL1le, hW0p, hW1p, hW1lt, hT0W0lt, hT0p, hT0lt,
          hT1p, hT1lt, hLH, hW1b, hV, hL24⟩ := dw_layer_facts l hl
  have hW0lt : htW0 l < 2 ^ 64 := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hT0p) hT0W0lt
  have h16W1 : 16 * htW1 l < 2 ^ 64 := by
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;>
      simp only [htW1, htW, htL1] <;> decide
  have htabl := htab l hl
  simp only at htabl
  obtain ⟨_, tL, tW, tV, tLL, tLH, tW0, tW1, _, _, _, tT0, tT1, _, _, _⟩ := htabl
  set w := htW l with hwdef
  set W0 := htW0 l with hW0def
  set W1 := htW1 l with hW1def
  set T0 := htCarryT0 l with hT0def
  set T1 := htCarryT1 l with hT1def
  set LIM1 := 489 * T1 * W1 with hLIM1def
  set w0 := (ans.extractLsb' 0 64).toNat with hw0def
  set lo := (ans.extractLsb' 64 64).toNat with hlodef
  set hi := (ans.extractLsb' 128 64).toNat % 256 with hidef
  have hw0lt : w0 < 2 ^ 64 := (ans.extractLsb' 0 64).isLt
  have hlolt : lo < 2 ^ 64 := (ans.extractLsb' 64 64).isLt
  have hhilt : hi < 256 := Nat.mod_lt _ (by decide)
  have hW0toNat : (hWotsW0 ans).toNat = w0 := rfl
  have hW1toNat : (hWotsW1 ans).toNat = lo + 2 ^ 64 * hi := hWotsW1_toNat ans
  set X5 := (BitVec.ofNat 64 l <<< 7) + 11264#64 with hX5
  have mW0 : s.getMem ((BitVec.ofNat 64 l <<< 7) + 11312#64) = BitVec.ofNat 64 W0 := by
    rw [show (11312#64 : Word) = BitVec.ofNat 64 (11264 + 48) from rfl, htp_addr l 48 hl (by decide)]; exact tW0
  have mT0_0 : s.getMem ((BitVec.ofNat 64 l <<< 7) + 11352#64) = BitVec.ofNat 64 T0 := by
    rw [show (11352#64 : Word) = BitVec.ofNat 64 (11264 + 88) from rfl, htp_addr l 88 hl (by decide)]; exact tT0
  have mT0 : s.getMem (X5 + 88#64) = BitVec.ofNat 64 T0 := by rw [hX5, htp_addr' l 88 hl (by decide)]; exact tT0
  have mT1 : s.getMem (X5 + 96#64) = BitVec.ofNat 64 T1 := by rw [hX5, htp_addr' l 96 hl (by decide)]; exact tT1
  have mW1 : s.getMem (X5 + 56#64) = BitVec.ofNat 64 W1 := by rw [hX5, htp_addr' l 56 hl (by decide)]; exact tW1
  have mLL : s.getMem (X5 + 32#64) = BitVec.ofNat 64 (LIM1 % 2 ^ 64) := by
    rw [hX5, htp_addr' l 32 hl (by decide), tLL]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, WOTS_HIT_K, Nat.mod_mod]; rfl
  have mLH : s.getMem (X5 + 40#64) = BitVec.ofNat 64 (LIM1 / 2 ^ 64) := by
    rw [hX5, htp_addr' l 40 hl (by decide), tLH]; rfl
  have mL : s.getMem (X5 + 8#64) = BitVec.ofNat 64 (htL l) := by rw [hX5, htp_addr' l 8 hl (by decide)]; exact tL
  have mW : s.getMem (X5 + 16#64) = BitVec.ofNat 64 w := by rw [hX5, htp_addr' l 16 hl (by decide)]; exact tW
  have mV : s.getMem (X5 + 24#64) = BitVec.ofNat 64 (htV l) := by rw [hX5, htp_addr' l 24 hl (by decide)]; exact tV
  have vX5 : ∀ k, k < 128 → k % 8 = 0 → accessValid (X5 + BitVec.ofNat 64 k) 8 = true := fun k hk hk8 => by
    rw [hX5, BitVec.add_assoc, bv_ofNat_add]; exact htp_valid l k hl hk hk8
  have hm0' : s.getMem 4608#64 = BitVec.ofNat 64 w0 := by
    rw [show (4608#64 : Word) = ADDR_HOUT from rfl, hm0, hw0def, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hm8' : s.getMem (4608#64 + 8#64) = BitVec.ofNat 64 lo := by
    rw [show (4608#64 : Word) + 8#64 = ADDR_HOUT + 8#64 from rfl, hm8, hlodef, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hbyte16 : (s.getByte (4608#64 + 16#64)).zeroExtend 64 = BitVec.ofNat 64 hi := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.setWidth 64 (s.getByte (4608#64 + 16#64))).toNat = _
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans (BitVec.isLt _) (by norm_num)),
        bv_ofNat_toNat_of_lt (by omega)]
    unfold MachineState.getByte
    have hal : alignToDword (4608#64 + 16#64) = ADDR_HOUT + 16#64 := by decide
    have hbo : byteOffset (4608#64 + 16#64) = 0 := by decide
    rw [hal, hbo, hm16, hidef]
    simp [extractByte, BitVec.truncate]
  -- T0 (words 0..10): t0=X5, t1=HOUT, t2=w0, t4=W0, a4=T0, t6=T0*W0; bgeu t2, t6, dw_fail (w93)
  have hsubT0 : CodeAt image base dwBlkT0 := by
    have := CodeAt.sub hcode 0 8 (by decide); simpa [dwBlkT0] using this
  have paramBase : s.getReg .x26 + 18446744073709550592#64 = X5 := by
    rw [hParam, BitVec.add_assoc]; rfl
  have paramW0 : s.getReg .x26 + 18446744073709550640#64 = (BitVec.ofNat 64 l <<< 7) + 11312#64 := by
    rw [hParam, BitVec.add_assoc]; rfl
  have paramT0 : s.getReg .x26 + 18446744073709550680#64 = (BitVec.ofNat 64 l <<< 7) + 11352#64 := by
    rw [hParam, BitVec.add_assoc]; rfl
  have hoblT0 : dwSymT0.res.obligs s := by
    simp only [Result.obligs, dwSymT0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, paramBase, paramW0, paramT0, hX5, BitVec.add_assoc, BitVec.reduceAdd]
    refine ⟨?_, ?_⟩
    · rw [show (11352#64 : Word) = BitVec.ofNat 64 (11264 + 88) from rfl]; exact htp_valid l 88 hl (by decide) (by decide)
    · rw [show (11312#64 : Word) = BitVec.ofNat 64 (11264 + 48) from rfl]; exact htp_valid l 48 hl (by decide) (by decide)
  have hst0 := symRun_reloc dwSymT0 dwIndepT0 hsubT0 s hpc hoblT0
  set s1 := dwSymT0.res.st.toState s (dwSymT0.res.pc.eval s + (base - 0x1000#64)) with hs1
  have hr1 : RegsPreserved [.x5, .x6, .x7, .x14, .x29, .x31] s s1 := SymState.regsPreserved dwPresT0 s _
  have hm1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil dwMemT0 s _
  have hmulT0W0 : BitVec.ofNat 64 T0 * BitVec.ofNat 64 W0 = BitVec.ofNat 64 (T0 * W0) := (BitVec.ofNat_mul _ _).symm
  have hw0_ge : (!BitVec.ult (BitVec.ofNat 64 w0) (BitVec.ofNat 64 (T0 * W0))) = decide (¬ w0 < T0 * W0) := by
    rw [BitVec.ult, bv_ofNat_toNat_of_lt hw0lt, bv_ofNat_toNat_of_lt hT0W0lt, decide_not]
  by_cases hA : w0 < T0 * W0
  swap
  · have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 90) := by
      simp only [hs1, SymState.toState_pc, dwSymT0.res, E.eval, CmpOp.eval, BinOp.eval, paramBase, paramW0, paramT0, hX5, BitVec.add_assoc, BitVec.reduceAdd, hm0', mW0, mT0_0,
        hmulT0W0, hw0_ge, hA, not_false_eq_true, decide_true, ↓reduceIte]
      exact bv_reloc_pc0 base 0x168#64
    have hnone : decodeHWotsCarry l ans = none := by
      unfold decodeHWotsCarry; dsimp only; rw [hW0toNat, if_neg (fun h => hA h.1)]
    obtain ⟨t, hst, hpost⟩ := dw_fail_path hcode l ans s s1 _ _ hst0 hs1_pc (hr1.mono (by decide))
      (fun a _ => hm1 a) hnone
    exact ⟨t, _, _, hst, by simp only [dwSymT0.res]; omega, by simp only [dwSymT0.res]; omega, hpost⟩
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 8) := by
    simp only [hs1, SymState.toState_pc, dwSymT0.res, E.eval, CmpOp.eval, BinOp.eval, paramBase, paramW0, paramT0, hX5, BitVec.add_assoc, BitVec.reduceAdd, hm0', mW0, mT0_0,
      hmulT0W0, hw0_ge, hA, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_pc0 base 0x20#64
  have hs1_x5 : s1.getReg .x5 = X5 := by
    simp only [hs1, SymState.toState_getReg, dwSymT0.res, RegFile.get, E.eval, BinOp.eval, paramBase, paramW0, paramT0, hX5, BitVec.add_assoc, BitVec.reduceAdd, hX5]
  have hs1_x6 : s1.getReg .x6 = 4608#64 := by
    simp only [hs1, SymState.toState_getReg, dwSymT0.res, RegFile.get, E.eval, BinOp.eval]
  have hs1_x7 : s1.getReg .x7 = BitVec.ofNat 64 w0 := by
    simp only [hs1, SymState.toState_getReg, dwSymT0.res, RegFile.get, E.eval, BinOp.eval, hm0']
  have hs1_x14 : s1.getReg .x14 = BitVec.ofNat 64 T0 := by
    simp only [hs1, SymState.toState_getReg, dwSymT0.res, RegFile.get, E.eval, BinOp.eval, paramBase, paramW0, paramT0, hX5, BitVec.add_assoc, BitVec.reduceAdd, mT0_0]
  have hs1_x29 : s1.getReg .x29 = BitVec.ofNat 64 W0 := by
    simp only [hs1, SymState.toState_getReg, dwSymT0.res, RegFile.get, E.eval, BinOp.eval, paramBase, paramW0, paramT0, hX5, BitVec.add_assoc, BitVec.reduceAdd, mW0]
  -- T1a (words 11..13): q0, r0, load w1_lo
  have hsubT1a : CodeAt image (base + BitVec.ofNat 64 (4 * 8)) dwBlkT1a := CodeAt.sub hcode 8 3 (by decide)
  have hoblT1a : dwSymT1a.res.obligs s1 := by
    simp only [Result.obligs, dwSymT1a.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs1_x6]; decide
  have hst1a := symRun_reloc dwSymT1a dwIndepT1a hsubT1a s1 hs1_pc hoblT1a
  set s1b := dwSymT1a.res.st.toState s1 (dwSymT1a.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 8) - 0x1000#64)) with hs1b
  have hr1a : RegsPreserved [.x7, .x17, .x28] s1 s1b := SymState.regsPreserved dwPresT1a s1 _
  have hm1a : ∀ a, s1b.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil dwMemT1a s1 _ a).trans (hm1 a)
  have hs1b_pc : s1b.pc = base + BitVec.ofNat 64 (4 * 11) := by
    simp only [hs1b, SymState.toState_pc, dwSymT1a.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 8)) 0xc#64
  set q0 := w0 / W0 with hq0def
  set x0 := w0 % W0 with hx0def
  have hq0lt : q0 < T0 := (Nat.div_lt_iff_lt_mul hW0p).mpr hA
  have hx0lt : x0 < W0 := Nat.mod_lt _ hW0p
  have hdiv0 : rv64_divu (BitVec.ofNat 64 w0) (BitVec.ofNat 64 W0) = BitVec.ofNat 64 q0 :=
    rv64_divu_ofNat w0 W0 hw0lt hW0p hW0lt
  have hrem0 : rv64_remu (BitVec.ofNat 64 w0) (BitVec.ofNat 64 W0) = BitVec.ofNat 64 x0 :=
    rv64_remu_ofNat w0 W0 hw0lt hW0p hW0lt
  have hs1b_x5 : s1b.getReg .x5 = X5 := (hr1a .x5 (by decide)).trans hs1_x5
  have hs1b_x6 : s1b.getReg .x6 = 4608#64 := (hr1a .x6 (by decide)).trans hs1_x6
  have hs1b_x14 : s1b.getReg .x14 = BitVec.ofNat 64 T0 := (hr1a .x14 (by decide)).trans hs1_x14
  have hs1b_x17 : s1b.getReg .x17 = BitVec.ofNat 64 q0 := by
    simp only [hs1b, SymState.toState_getReg, dwSymT1a.res, RegFile.get, E.eval, BinOp.eval, hs1_x7, hs1_x29, hdiv0]
  have hs1b_x7 : s1b.getReg .x7 = BitVec.ofNat 64 x0 := by
    simp only [hs1b, SymState.toState_getReg, dwSymT1a.res, RegFile.get, E.eval, BinOp.eval, hs1_x7, hs1_x29, hrem0]
  have hs1b_x28 : s1b.getReg .x28 = BitVec.ofNat 64 lo := by
    simp only [hs1b, SymState.toState_getReg, dwSymT1a.res, RegFile.get, E.eval, BinOp.eval, hs1_x6, hm1, hm8']
  -- Word 14: lbu t5, 16(t1)
  have hlbu_code : decodeWotsVerifyCode[11]? = some 0x01034f03#32 := rfl
  have hfetch_lbu : fetch image s1b = some (.base (.LBU .x30 .x6 16#12)) := by
    rw [CodeAt.fetch_at hcode 11 0x01034f03#32 hlbu_code s1b hs1b_pc, decode_lbu_x30_x6_16]
  have hvalid_lbu : accessValid (s1b.getReg .x6 + signExtend12 16#12) 1 = true := by
    rw [hs1b_x6]; decide
  have hstLbu := Steps.of_lbu hfetch_lbu hvalid_lbu
  set s1c := (s1b.setReg .x30 ((s1b.getByte (s1b.getReg .x6 + signExtend12 16#12)).zeroExtend 64)).setPC (s1b.pc + 4#64) with hs1c
  have hrLbu : RegsPreserved [.x30] s1b s1c :=
    (setReg_regsPreserved (clob := [.x30]) (rd := .x30) (by simp) s1b _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hm1c : ∀ a, s1c.getMem a = s.getMem a := fun a => by
    simp only [hs1c, MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hm1a a
  have hs1c_pc : s1c.pc = base + BitVec.ofNat 64 (4 * 12) := by
    simp only [hs1c, pc_setPC, hs1b_pc]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
  have hs1c_x30 : s1c.getReg .x30 = BitVec.ofNat 64 hi := by
    simp only [hs1c, MachineState.getReg_setPC, hs1b_x6, show signExtend12 16#12 = 16#64 by rfl]
    rw [MachineState.getReg_setReg_eq (by decide)]
    have hgb : s1b.getByte (4608#64 + 16#64) = s.getByte (4608#64 + 16#64) := by
      unfold MachineState.getByte; rw [hm1a]
    rw [hgb]; exact hbyte16
  have hs1c_x5 : s1c.getReg .x5 = X5 := (hrLbu .x5 (by decide)).trans hs1b_x5
  -- T1b (words 15..16): load LIMHI, bltu t5, t6, dw_lim_ok (20)
  have hsubT1b : CodeAt image (base + BitVec.ofNat 64 (4 * 12)) dwBlkT1b := CodeAt.sub hcode 12 2 (by decide)
  have hoblT1b : dwSymT1b.res.obligs s1c := by
    simp only [Result.obligs, dwSymT1b.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs1c_x5]
    exact vX5 40 (by decide) (by decide)
  have hst1b := symRun_reloc dwSymT1b dwIndepT1b hsubT1b s1c hs1c_pc hoblT1b
  set s2 := dwSymT1b.res.st.toState s1c (dwSymT1b.res.pc.eval s1c + (base + BitVec.ofNat 64 (4 * 12) - 0x1000#64)) with hs2
  have hr1b : RegsPreserved [.x31] s1c s2 := SymState.regsPreserved dwPresT1b s1c _
  have hr12 : RegsPreserved decodeWotsClob s s2 :=
    (((hr1.mono (by decide)).trans (hr1a.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hrLbu.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans (hr1b.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hm2 : ∀ a, s2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil dwMemT1b s1c _ a).trans (hm1c a)
  have hs2_x5 : s2.getReg .x5 = X5 := (hr1b .x5 (by decide)).trans hs1c_x5
  have hs2_x6 : s2.getReg .x6 = 4608#64 := (hr1b .x6 (by decide)).trans ((hrLbu .x6 (by decide)).trans hs1b_x6)
  have hs2_x7 : s2.getReg .x7 = BitVec.ofNat 64 x0 := (hr1b .x7 (by decide)).trans ((hrLbu .x7 (by decide)).trans hs1b_x7)
  have hs2_x14 : s2.getReg .x14 = BitVec.ofNat 64 T0 := (hr1b .x14 (by decide)).trans ((hrLbu .x14 (by decide)).trans hs1b_x14)
  have hs2_x17 : s2.getReg .x17 = BitVec.ofNat 64 q0 := (hr1b .x17 (by decide)).trans ((hrLbu .x17 (by decide)).trans hs1b_x17)
  have hs2_x28 : s2.getReg .x28 = BitVec.ofNat 64 lo := (hr1b .x28 (by decide)).trans ((hrLbu .x28 (by decide)).trans hs1b_x28)
  have hs2_x30 : s2.getReg .x30 = BitVec.ofNat 64 hi := (hr1b .x30 (by decide)).trans hs1c_x30
  have hs2_x31 : s2.getReg .x31 = BitVec.ofNat 64 (LIM1 / 2 ^ 64) := by
    simp only [hs2, SymState.toState_getReg, dwSymT1b.res, RegFile.get, E.eval, BinOp.eval, hs1c_x5, hm1c, mLH]
  have hhi_lt : (BitVec.ofNat 64 hi).ult (BitVec.ofNat 64 (LIM1 / 2 ^ 64)) = decide (hi < LIM1 / 2 ^ 64) := by
    rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
  have hst02 := ((hst0.trans hst1a).trans hstLbu).trans hst1b
  -- 72-bit limit test w1' < 489*T1*W1
  have hlim_step : ∃ (s3 : MachineState) (n3 : Nat),
      Steps image s2 n3 n3 s3 ∧ n3 ≤ 3 ∧
      (lo + 2 ^ 64 * hi < LIM1 → s3.pc = base + BitVec.ofNat 64 (4 * 17)) ∧
      (¬ lo + 2 ^ 64 * hi < LIM1 → s3.pc = base + BitVec.ofNat 64 (4 * 90)) ∧
      RegsPreserved [.x31] s2 s3 ∧ (∀ a, s3.getMem a = s2.getMem a) := by
    by_cases h1 : hi < LIM1 / 2 ^ 64
    · have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 17) := by
        simp only [hs2, SymState.toState_pc, dwSymT1b.res, E.eval, CmpOp.eval, BinOp.eval, hs1c_x5, hs1c_x30, hm1c,
          mLH, hhi_lt, h1, decide_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 12)) 0x14#64
      have hlt72 : lo + 2 ^ 64 * hi < LIM1 := (dw_hit_iff LIM1 lo hi hlolt).mp (Or.inl h1)
      exact ⟨s2, 0, Steps.refl _, by omega, fun _ => hs2_pc, fun hn => absurd hlt72 hn,
        RegsPreserved.refl _ _, fun _ => rfl⟩
    · have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 14) := by
        simp only [hs2, SymState.toState_pc, dwSymT1b.res, E.eval, CmpOp.eval, BinOp.eval, hs1c_x5, hs1c_x30, hm1c,
          mLH, hhi_lt, h1, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 12)) 0x8#64
      have hsubT2 : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) dwBlkT2 := CodeAt.sub hcode 14 1 (by decide)
      have hst2 := symRun_reloc dwSymT2 dwIndepT2 hsubT2 s2 hs2_pc trivial
      set s2b := dwSymT2.res.st.toState s2 (dwSymT2.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 14) - 0x1000#64)) with hs2b
      have hr2b : RegsPreserved [] s2 s2b := SymState.regsPreserved dwPresT2 s2 _
      have hm2b : ∀ a, s2b.getMem a = s2.getMem a := SymState.memEq_of_nil dwMemT2 s2 _
      have hne_hi : (BitVec.ofNat 64 hi != BitVec.ofNat 64 (LIM1 / 2 ^ 64)) = decide (hi ≠ LIM1 / 2 ^ 64) := by
        by_cases he : hi = LIM1 / 2 ^ 64
        · simp [he]
        · have hne : BitVec.ofNat 64 hi ≠ BitVec.ofNat 64 (LIM1 / 2 ^ 64) := by
            intro h; apply he; have := congrArg BitVec.toNat h
            rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact this
          rw [bne_iff_ne.mpr hne, decide_eq_true_eq.mpr he]
      by_cases h2 : hi = LIM1 / 2 ^ 64
      · have hs2b_pc : s2b.pc = base + BitVec.ofNat 64 (4 * 15) := by
          simp only [hs2b, SymState.toState_pc, dwSymT2.res, E.eval, CmpOp.eval, hs2_x30, hs2_x31, hne_hi]
          simp only [h2, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 14)) 0x4#64
        have hsubT3 : CodeAt image (base + BitVec.ofNat 64 (4 * 15)) dwBlkT3 := CodeAt.sub hcode 15 2 (by decide)
        have hoblT3 : dwSymT3.res.obligs s2b := by
          simp only [Result.obligs, dwSymT3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            hr2b .x5 (by decide), hs2_x5]
          exact vX5 32 (by decide) (by decide)
        have hst3 := symRun_reloc dwSymT3 dwIndepT3 hsubT3 s2b hs2b_pc hoblT3
        set s3 := dwSymT3.res.st.toState s2b (dwSymT3.res.pc.eval s2b + (base + BitVec.ofNat 64 (4 * 15) - 0x1000#64)) with hs3
        have hr3 : RegsPreserved [.x31] s2b s3 := SymState.regsPreserved dwPresT3 s2b _
        have hm3 : ∀ a, s3.getMem a = s2.getMem a := fun a => (SymState.memEq_of_nil dwMemT3 s2b _ a).trans (hm2b a)
        have hlo_ge : (!BitVec.ult (BitVec.ofNat 64 lo) (BitVec.ofNat 64 (LIM1 % 2 ^ 64))) = decide (¬ lo < LIM1 % 2 ^ 64) := by
          rw [BitVec.ult, bv_ofNat_toNat_of_lt hlolt, bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide)), decide_not]
        have hiff := dw_hit_iff LIM1 lo hi hlolt
        refine ⟨s3, 3, Steps.of_eq (hst2.trans hst3) rfl rfl, le_rfl, ?_, ?_,
          hr2b.trans hr3 (by decide) (fun _ h => h), hm3⟩
        · intro hlt
          have h3 : lo < LIM1 % 2 ^ 64 := (hiff.mpr hlt).elim (fun ha => absurd ha h1) (fun hb => hb.2)
          simp only [hs3, SymState.toState_pc, dwSymT3.res, E.eval, CmpOp.eval, BinOp.eval,
            hr2b .x5 (by decide), hs2_x5, hr2b .x28 (by decide), hs2_x28, hm2b, hm2, mLL, hlo_ge,
            h3, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 15)) 0x8#64
        · intro hge
          have h3 : ¬ lo < LIM1 % 2 ^ 64 := fun hc => hge (hiff.mp (Or.inr ⟨h2, hc⟩))
          simp only [hs3, SymState.toState_pc, dwSymT3.res, E.eval, CmpOp.eval, BinOp.eval,
            hr2b .x5 (by decide), hs2_x5, hr2b .x28 (by decide), hs2_x28, hm2b, hm2, mLL, hlo_ge,
            h3, not_false_eq_true, decide_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 15)) 0x12c#64
      · have hs2b_pc : s2b.pc = base + BitVec.ofNat 64 (4 * 90) := by
          simp only [hs2b, SymState.toState_pc, dwSymT2.res, E.eval, CmpOp.eval, hs2_x30, hs2_x31, hne_hi,
            h2, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 14)) 0x130#64
        have hge : ¬ lo + 2 ^ 64 * hi < LIM1 := fun hc => by
          rcases (dw_hit_iff LIM1 lo hi hlolt).mpr hc with ha | hb
          · exact h1 ha
          · exact h2 hb.1
        exact ⟨s2b, 1, hst2, by omega, fun hc => absurd hc hge, fun _ => hs2b_pc, hr2b.mono (by decide), hm2b⟩
  obtain ⟨s3, n3, hst3, hn3, hs3_ok, hs3_fail, hr3, hm3⟩ := hlim_step
  by_cases hB : lo + 2 ^ 64 * hi < LIM1
  swap
  · have hnone : decodeHWotsCarry l ans = none := by
      unfold decodeHWotsCarry; dsimp only; rw [hW0toNat, hW1toNat, if_neg (fun h => hB h.2)]
    obtain ⟨t, hst, hpost⟩ := dw_fail_path hcode l ans s s3 _ _ (hst02.trans hst3) (hs3_fail hB)
      (hr12.trans (hr3.mono (by decide)) (fun _ h => h) (fun _ h => h)) (fun a _ => (hm3 a).trans (hm2 a)) hnone
    exact ⟨t, _, _, hst, by simp only [dwSymT0.res, dwSymT1a.res, dwSymT1b.res]; omega,
      by simp only [dwSymT0.res, dwSymT1a.res, dwSymT1b.res]; omega, hpost⟩
  have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 17) := hs3_ok hB
  set Q := (2 ^ 64 - W1) / W1 + 1 with hQdef
  set R := (2 ^ 64 - W1) % W1 with hRdef
  have hRlt : R < W1 := Nat.mod_lt _ hW1p
  set x1 := (lo + 2 ^ 64 * hi) % W1 with hx1def
  set q1_full := (lo + 2 ^ 64 * hi) / W1 with hq1fdef
  have hx1lt : x1 < W1 := Nat.mod_lt _ hW1p
  have hq1flt : q1_full < 489 * T1 := (Nat.div_lt_iff_lt_mul hW1p).mpr (by rw [hLIM1def] at hB; exact hB)
  have hrA : RegsPreserved decodeWotsClob s s3 := hr12.trans (hr3.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hmA : ∀ a, s3.getMem a = s.getMem a := fun a => (hm3 a).trans (hm2 a)
  have hs3_x5 : s3.getReg .x5 = X5 := (hr3 .x5 (by decide)).trans hs2_x5
  have hs3_x6 : s3.getReg .x6 = 4608#64 := (hr3 .x6 (by decide)).trans hs2_x6
  have hs3_x7 : s3.getReg .x7 = BitVec.ofNat 64 x0 := (hr3 .x7 (by decide)).trans hs2_x7
  have hs3_x14 : s3.getReg .x14 = BitVec.ofNat 64 T0 := (hr3 .x14 (by decide)).trans hs2_x14
  have hs3_x17 : s3.getReg .x17 = BitVec.ofNat 64 q0 := (hr3 .x17 (by decide)).trans hs2_x17
  have hs3_x28 : s3.getReg .x28 = BitVec.ofNat 64 lo := (hr3 .x28 (by decide)).trans hs2_x28
  have hs3_x30 : s3.getReg .x30 = BitVec.ofNat 64 hi := (hr3 .x30 (by decide)).trans hs2_x30
  -- T4 (words 20..28 -> word 29)
  have hsubT4 : CodeAt image (base + BitVec.ofNat 64 (4 * 17)) dwBlkT4 := CodeAt.sub hcode 17 9 (by decide)
  have hoblT4 : dwSymT4.res.obligs s3 := by
    simp only [Result.obligs, dwSymT4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs3_x5]
    exact vX5 56 (by decide) (by decide)
  have hst4 := symRun_reloc dwSymT4 dwIndepT4 hsubT4 s3 hs3_pc hoblT4
  set s4a := dwSymT4.res.st.toState s3 (dwSymT4.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 17) - 0x1000#64)) with hs4a
  have hr4a : RegsPreserved [.x12, .x13, .x28, .x29, .x31] s3 s4a := SymState.regsPreserved dwPresT4 s3 _
  have hm4a : ∀ a, s4a.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil dwMemT4 s3 _ a).trans (hmA a)
  have hnegW1 : 0#64 - BitVec.ofNat 64 W1 = BitVec.ofNat 64 (2 ^ 64 - W1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_zero, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    omega
  have hdivQ : rv64_divu (BitVec.ofNat 64 (2 ^ 64 - W1)) (BitVec.ofNat 64 W1) = BitVec.ofNat 64 ((2 ^ 64 - W1) / W1) :=
    rv64_divu_ofNat _ _ (by omega) hW1p (by omega)
  have hdivLo : rv64_divu (BitVec.ofNat 64 lo) (BitVec.ofNat 64 W1) = BitVec.ofNat 64 (lo / W1) :=
    rv64_divu_ofNat _ _ hlolt hW1p (by omega)
  have hremR : rv64_remu (BitVec.ofNat 64 (2 ^ 64 - W1)) (BitVec.ofNat 64 W1) = BitVec.ofNat 64 R :=
    rv64_remu_ofNat _ _ (by omega) hW1p (by omega)
  have hremLo : rv64_remu (BitVec.ofNat 64 lo) (BitVec.ofNat 64 W1) = BitVec.ofNat 64 (lo % W1) :=
    rv64_remu_ofNat _ _ hlolt hW1p (by omega)
  have hs4a_pc : s4a.pc = base + BitVec.ofNat 64 (4 * 26) := by
    simp only [hs4a, SymState.toState_pc, dwSymT4.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 17)) 0x24#64
  have hs4a_12 : s4a.getReg .x12 = BitVec.ofNat 64 (Q * hi + lo / W1) := by
    simp only [hs4a, SymState.toState_getReg, dwSymT4.res, RegFile.get, E.eval, BinOp.eval,
      hs3_x5, hs3_x28, hs3_x30, hmA, mW1, hnegW1, hdivQ, hdivLo]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add, ← hQdef, ← BitVec.ofNat_mul, bv_ofNat_add]
  have hs4a_28 : s4a.getReg .x28 = BitVec.ofNat 64 (lo % W1) := by
    simp only [hs4a, SymState.toState_getReg, dwSymT4.res, RegFile.get, E.eval, BinOp.eval, hs3_x5, hs3_x28, hmA, mW1, hremLo]
  have hs4a_29 : s4a.getReg .x29 = BitVec.ofNat 64 W1 := by
    simp only [hs4a, SymState.toState_getReg, dwSymT4.res, RegFile.get, E.eval, BinOp.eval, hs3_x5, hmA, mW1]
  have hs4a_31 : s4a.getReg .x31 = BitVec.ofNat 64 R := by
    simp only [hs4a, SymState.toState_getReg, dwSymT4.res, RegFile.get, E.eval, BinOp.eval, hs3_x5, hmA, mW1, hnegW1, hremR]
  have hs4a_30 : s4a.getReg .x30 = BitVec.ofNat 64 hi := (hr4a .x30 (by decide)).trans hs3_x30
  -- Radix-16 dw_red (words 29..42 -> word 43, <= 22 steps / <= 50 cycles!)
  have hfold := dw_fold_div_mod W1 lo hi hW1p (by omega)
  obtain ⟨s4b, nR, cR, hstR, hnR, hcR, hs4b_pc, hs4b_28', hs4b_12', hrR, hmR⟩ :=
    dw_red_radix16 hcode W1 R hW1p h16W1 hRlt hi (lo % W1) (Q * hi + lo / W1) s4a hhilt (Nat.mod_lt _ hW1p)
      hs4a_pc hs4a_28 hs4a_12 hs4a_29 hs4a_31 hs4a_30
  have hs4b_28 : s4b.getReg .x28 = BitVec.ofNat 64 x1 := by rw [hs4b_28', hfold.1]
  have hs4b_12 : s4b.getReg .x12 = BitVec.ofNat 64 q1_full := by rw [hs4b_12', hfold.2]
  have hr4b : RegsPreserved decodeWotsClob s s4b :=
    (hrA.trans (hr4a.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans (hrR.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hm4b : ∀ a, s4b.getMem a = s.getMem a := fun a => (hmR a).trans (hm4a a)
  have hs4b_x5 : s4b.getReg .x5 = X5 := (hrR .x5 (by decide)).trans ((hr4a .x5 (by decide)).trans hs3_x5)
  have hs4b_x6 : s4b.getReg .x6 = 4608#64 := (hrR .x6 (by decide)).trans ((hr4a .x6 (by decide)).trans hs3_x6)
  have hs4b_x7 : s4b.getReg .x7 = BitVec.ofNat 64 x0 := (hrR .x7 (by decide)).trans ((hr4a .x7 (by decide)).trans hs3_x7)
  have hs4b_x14 : s4b.getReg .x14 = BitVec.ofNat 64 T0 := (hrR .x14 (by decide)).trans ((hr4a .x14 (by decide)).trans hs3_x14)
  have hs4b_x17 : s4b.getReg .x17 = BitVec.ofNat 64 q0 := (hrR .x17 (by decide)).trans ((hr4a .x17 (by decide)).trans hs3_x17)
  -- T5 (words 43..58 -> word 59): carry = q0 + T0 * (q1_full % T1), load params, init loop0
  have hsubT5 : CodeAt image (base + BitVec.ofNat 64 (4 * 40)) dwBlkT5 := CodeAt.sub hcode 40 16 (by decide)
  have hoblT5 : dwSymT5.res.obligs s4b := by
    simp only [Result.obligs, dwSymT5.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs4b_x5]
    exact ⟨vX5 24 (by decide) (by decide), vX5 8 (by decide) (by decide),
           vX5 16 (by decide) (by decide), vX5 96 (by decide) (by decide)⟩
  have hst5 := symRun_reloc dwSymT5 dwIndepT5 hsubT5 s4b hs4b_pc hoblT5
  set s4 := dwSymT5.res.st.toState s4b (dwSymT5.res.pc.eval s4b + (base + BitVec.ofNat 64 (4 * 40) - 0x1000#64)) with hs4
  have hr5 : RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x13, .x15, .x16, .x17, .x29, .x30] s4b s4 :=
    SymState.regsPreserved dwPresT5 s4b _
  have hm5 : ∀ a, s4.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil dwMemT5 s4b _ a).trans (hm4b a)
  set carry := q0 + T0 * (q1_full % T1) with hcarrydef
  have hremT1 : rv64_remu (BitVec.ofNat 64 q1_full) (BitVec.ofNat 64 T1) = BitVec.ofNat 64 (q1_full % T1) :=
    rv64_remu_ofNat q1_full T1 (by omega) hT1p (by omega)
  have hcarry_bv : BitVec.ofNat 64 q0 + BitVec.ofNat 64 (q1_full % T1) * BitVec.ofNat 64 T0 = BitVec.ofNat 64 carry := by
    rw [← BitVec.ofNat_mul, bv_ofNat_add, Nat.mul_comm, ← hcarrydef]
  have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 56) := by
    simp only [hs4, SymState.toState_pc, dwSymT5.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 40)) 0x40#64
  have hs4_x5 : s4.getReg .x5 = BitVec.ofNat 64 carry := by
    simp only [hs4, SymState.toState_getReg, dwSymT5.res, RegFile.get, E.eval, BinOp.eval,
      hs4b_x5, hs4b_12, hs4b_x14, hs4b_x17, hm4b, mT1, hremT1, BitVec.add_zero]
    exact hcarry_bv
  have hs4_x6 : s4.getReg .x6 = ADDR_DIGITS := by
    simp only [hs4, SymState.toState_getReg, dwSymT5.res, RegFile.get, E.eval, BinOp.eval, hs4b_x6]
    decide
  have hs4_x7 : s4.getReg .x7 = BitVec.ofNat 64 x0 := (hr5 .x7 (by decide)).trans hs4b_x7
  have hs4_x28 : s4.getReg .x28 = BitVec.ofNat 64 x1 := (hr5 .x28 (by decide)).trans hs4b_28
  have hs4_x10 : s4.getReg .x10 = BitVec.ofNat 64 w := by
    simp only [hs4, SymState.toState_getReg, dwSymT5.res, RegFile.get, E.eval, BinOp.eval, hs4b_x5, hm4b, mW]
  have hs4_x11 : s4.getReg .x11 = BitVec.ofNat 64 (htL0 l) := by
    simp only [hs4, SymState.toState_getReg, dwSymT5.res, RegFile.get, E.eval, BinOp.eval, hL0eq]
  have hs4_x12 : s4.getReg .x12 = BitVec.ofNat 64 (htL0 l + htL1 l) := by
    simp only [hs4, SymState.toState_getReg, dwSymT5.res, RegFile.get, E.eval, BinOp.eval, hs4b_x5, hm4b, mL]
    have hneg1 : (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) := by decide
    rw [hneg1, bv_ofNat_add_neg_nat (by omega) (by omega), show htL l - 1 = htL0 l + htL1 l by omega]
  have hs4_x13 : s4.getReg .x13 = BitVec.ofNat 64 (htV l) := by
    simp only [hs4, SymState.toState_getReg, dwSymT5.res, RegFile.get, E.eval, BinOp.eval, hs4b_x5, hm4b, mV]
  have hs4_x15 : s4.getReg .x15 = BitVec.ofNat 64 (w - 2) := by
    simp only [hs4, SymState.toState_getReg, dwSymT5.res, RegFile.get, E.eval, BinOp.eval, hs4b_x5, hm4b, mW]
    have hneg2 : (18446744073709551614#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 2) := by decide
    rw [hneg2, bv_ofNat_add_neg_nat (by omega) (by omega)]
  have hs4_x16 : s4.getReg .x16 = BitVec.ofNat 64 0 := by
    simp only [hs4, SymState.toState_getReg, dwSymT5.res, RegFile.get, E.eval, BinOp.eval]
  have hs4_x17 : s4.getReg .x17 = ADDR_DIGITS + BitVec.ofNat 64 0 := by
    simp only [hs4, SymState.toState_getReg, dwSymT5.res, RegFile.get, E.eval, BinOp.eval, hs4b_x6]
    decide
  have hs4_x29 : s4.getReg .x29 = BitVec.ofNat 64 0 := by
    simp only [hs4, SymState.toState_getReg, dwSymT5.res, RegFile.get, E.eval, BinOp.eval]
  have hs4_x30 : s4.getReg .x30 = BitVec.ofNat 64 0 := by
    simp only [hs4, SymState.toState_getReg, dwSymT5.res, RegFile.get, E.eval, BinOp.eval]
  -- Loop 0 (words 59..68 -> word 69)
  set g0 : Nat → Nat := fun j => (x0 / w ^ j) % w
  set g1 : Nat → Nat := fun j => (x1 / w ^ j) % w
  obtain ⟨u0, n0, hstL0, _, hn0, hu0_pc, hu0_29, hu0_16, hu0_17, hu0_30, hu0_bytes, _, hru0, hmu0⟩ :=
    dw_loop0_spec hcode w (htL0 l) 0 x0 hw2 hw80 (by omega) (lt_trans hx0lt hW0lt) 0 0 0 (htL0 l) 0 s4
      (by omega) (by omega) hs4_pc (by simpa [BitVec.add_zero] using hs4_x6) (by simpa using hs4_x7) hs4_x10 hs4_x11 hs4_x15
      (by simpa [sumDigF] using hs4_x29) (by simpa [cntHitF] using hs4_x16)
      (by simpa [lastHitOff] using hs4_x17) hs4_x30
  -- Loop 1 (words 69..78 -> word 79, t1 = ADDR_DIGITS, t5 starts at htL0 l = 10, a2 = htL0 l + htL1 l)
  obtain ⟨u2, n1, hstL1, _, hn1, hu2_pc, hu2_29, hu2_16, hu2_17, hu2_bytes, hu2_prev, hru2, hmu2⟩ :=
    dw_loop1_spec hcode w (htL1 l) (htL0 l) x1 hw2 hw80 (by omega) (by omega)
      (sumDigF g0 (htL0 l)) (cntHitF g0 (w - 2) (htL0 l)) (lastHitOff g0 (w - 2) 0 0 (htL0 l)) (htL1 l) 0 u0
      (by omega) hL1p hu0_pc ((hru0 .x6 (by decide)).trans hs4_x6)
      (by simpa using (hru0 .x28 (by decide)).trans hs4_x28)
      ((hru0 .x10 (by decide)).trans hs4_x10)
      ((hru0 .x12 (by decide)).trans hs4_x12)
      ((hru0 .x15 (by decide)).trans hs4_x15)
      (by rw [hu0_29]; simp [sumDigF, g0])
      (by rw [hu0_16]; simp [cntHitF, g0])
      (by rw [hu0_17]; simp [lastHitOff, g0])
      (by simpa [Nat.add_zero] using hu0_30)
  -- Combined prefix up to u2 (word 79)
  have hstB := (((((hst02.trans hst3).trans hst4).trans hstR).trans hst5).trans hstL0).trans hstL1
  have hrB : RegsPreserved decodeWotsClob s u2 :=
    ((hr4b.trans (hr5.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans (hru0.mono (by decide))
      (fun _ h => h) (fun _ h => h)).trans (hru2.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hmB : MemEqOutside decodeWotsMem s u2 := fun a ha =>
    (hmu2 a ha).trans ((hmu0 a ha).trans (hm5 a))
  have hu2_5 : u2.getReg .x5 = BitVec.ofNat 64 carry :=
    (hru2 .x5 (by decide)).trans ((hru0 .x5 (by decide)).trans hs4_x5)
  have hu2_6 : u2.getReg .x6 = ADDR_DIGITS :=
    (hru2 .x6 (by decide)).trans ((hru0 .x6 (by decide)).trans hs4_x6)
  have hu2_10 : u2.getReg .x10 = BitVec.ofNat 64 w :=
    (hru2 .x10 (by decide)).trans ((hru0 .x10 (by decide)).trans hs4_x10)
  have hu2_12 : u2.getReg .x12 = BitVec.ofNat 64 (htL l - 1) := by
    rw [hru2 .x12 (by decide), hru0 .x12 (by decide), hs4_x12, show htL0 l + htL1 l = htL l - 1 by omega]
  have hu2_13 : u2.getReg .x13 = BitVec.ofNat 64 (htV l) :=
    (hru2 .x13 (by decide)).trans ((hru0 .x13 (by decide)).trans hs4_x13)
  have hu2_15 : u2.getReg .x15 = BitVec.ofNat 64 (w - 2) :=
    (hru2 .x15 (by decide)).trans ((hru0 .x15 (by decide)).trans hs4_x15)
  set pref := wotsPrefSum l x0 x1 with hprefdef
  have hpref_eq : sumDigF g0 (htL0 l) + sumDigF g1 (htL1 l) = pref := (wotsPrefSum_eq_sumDigF l x0 x1).symm
  have hpref_lt : pref < 2 ^ 64 := by
    have hle : ∀ (g : Nat → Nat) (n : Nat), (∀ i < n, g i < w) → sumDigF g n ≤ n * w := by
      intro g n; induction n with
      | zero => intro _; simp [sumDigF]
      | succ n ih => intro hg; rw [sumDigF, Nat.succ_mul]; have := ih (fun i hi => hg i (by omega)); have := hg n (by omega); omega
    have h1 := hle g0 (htL0 l) (fun i _ => Nat.mod_lt _ (by omega))
    have h2 := hle g1 (htL1 l) (fun i _ => Nat.mod_lt _ (by omega))
    nlinarith
  have hu2_29' : u2.getReg .x29 = BitVec.ofNat 64 pref := by rw [hu2_29, hpref_eq]
  have hdec_core : decodeHWotsCarry l ans =
      match unrankWotsCarry l x0 x1 with
      | none => none
      | some v => if wotsStep1Count l v ≤ 1 then some (v, carry) else none := by
    unfold decodeHWotsCarry; dsimp only
    rw [hW0toNat, hW1toNat, show WOTS_HIT_K * htCarryT1 l * htW1 l = LIM1 from rfl, if_pos ⟨hA, hB⟩]; cases unrankWotsCarry l x0 x1 <;> rfl
  -- K0 (word 79): bltu a3, t4, dw_fail (check pref <= V)
  have hsubK0 : CodeAt image (base + BitVec.ofNat 64 (4 * 76)) dwBlkK0 := CodeAt.sub hcode 76 1 (by decide)
  have hstK0 := symRun_reloc dwSymK0 dwIndepK0 hsubK0 u2 hu2_pc trivial
  set u3 := dwSymK0.res.st.toState u2 (dwSymK0.res.pc.eval u2 + (base + BitVec.ofNat 64 (4 * 76) - 0x1000#64)) with hu3
  have hrK0 : RegsPreserved [] u2 u3 := SymState.regsPreserved dwPresK0 u2 _
  have hmK0 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil dwMemK0 u2 _
  have hV_lt_pref : (BitVec.ofNat 64 (htV l)).ult (BitVec.ofNat 64 pref) = decide (htV l < pref) := by
    rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt hpref_lt]
  by_cases hP : pref ≤ htV l
  swap
  · have hu3_pc : u3.pc = base + BitVec.ofNat 64 (4 * 90) := by
      simp only [hu3, SymState.toState_pc, dwSymK0.res, E.eval, CmpOp.eval, hu2_13, hu2_29', hV_lt_pref,
        show htV l < pref by omega, decide_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 76)) 0x38#64
    have hnone : decodeHWotsCarry l ans = none := by
      rw [hdec_core]; unfold unrankWotsCarry; dsimp only; rw [dif_neg (fun h => hP h.1)]
    obtain ⟨t, hst, hpost⟩ := dw_fail_path hcode l ans s u3 _ _ (hstB.trans hstK0) hu3_pc
      (hrB.trans hrK0 (fun _ h => h) (by simp)) (fun a ha => (hmK0 a).trans (hmB a ha)) hnone
    exact ⟨t, _, _, hst, by simp only [dwSymT0.res, dwSymT1a.res, dwSymT1b.res, dwSymT4.res, dwSymT5.res, dwSymK0.res]; omega,
      by simp only [dwSymT0.res, dwSymT1a.res, dwSymT1b.res, dwSymT4.res, dwSymT5.res, dwSymK0.res]; omega, hpost⟩
  have hu3_pc : u3.pc = base + BitVec.ofNat 64 (4 * 77) := by
    simp only [hu3, SymState.toState_pc, dwSymK0.res, E.eval, CmpOp.eval, hu2_13, hu2_29', hV_lt_pref,
      show ¬ htV l < pref by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 76)) 4#64
  -- K1 (words 80..81): dLast = V - pref; bgeu dLast, w, dw_fail
  set dLast := htV l - pref with hdLastdef
  have hsubK1 : CodeAt image (base + BitVec.ofNat 64 (4 * 77)) dwBlkK1 := CodeAt.sub hcode 77 2 (by decide)
  have hstK1 := symRun_reloc dwSymK1 dwIndepK1 hsubK1 u3 hu3_pc trivial
  set u4 := dwSymK1.res.st.toState u3 (dwSymK1.res.pc.eval u3 + (base + BitVec.ofNat 64 (4 * 77) - 0x1000#64)) with hu4
  have hrK1 : RegsPreserved [.x31] u3 u4 := SymState.regsPreserved dwPresK1 u3 _
  have hmK1 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil dwMemK1 u3 _
  have hdLast_sub : BitVec.ofNat 64 (htV l) - BitVec.ofNat 64 pref = BitVec.ofNat 64 dLast :=
    bv_ofNat_sub hP hV
  have hdLast_ge : (!BitVec.ult (BitVec.ofNat 64 dLast) (BitVec.ofNat 64 w)) = decide (¬ dLast < w) := by
    rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), decide_not]
  by_cases hD : dLast < w
  swap
  · have hu4_pc : u4.pc = base + BitVec.ofNat 64 (4 * 90) := by
      simp only [hu4, SymState.toState_pc, dwSymK1.res, E.eval, CmpOp.eval, BinOp.eval,
        hrK0 .x13 (by decide), hu2_13, hrK0 .x29 (by decide), hu2_29', hrK0 .x10 (by decide), hu2_10,
        hdLast_sub, hdLast_ge, hD, not_false_eq_true, decide_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 77)) 0x34#64
    have hnone : decodeHWotsCarry l ans = none := by
      rw [hdec_core]; unfold unrankWotsCarry; dsimp only; rw [dif_neg (fun h => hD h.2)]
    obtain ⟨t, hst, hpost⟩ := dw_fail_path hcode l ans s u4 _ _ ((hstB.trans hstK0).trans hstK1) hu4_pc
      ((hrB.trans hrK0 (fun _ h => h) (by simp)).trans hrK1 (fun _ h => h) (by decide))
      (fun a ha => (hmK1 a).trans ((hmK0 a).trans (hmB a ha))) hnone
    exact ⟨t, _, _, hst, by simp only [dwSymT0.res, dwSymT1a.res, dwSymT1b.res, dwSymT4.res, dwSymT5.res, dwSymK0.res, dwSymK1.res]; omega,
      by simp only [dwSymT0.res, dwSymT1a.res, dwSymT1b.res, dwSymT4.res, dwSymT5.res, dwSymK0.res, dwSymK1.res]; omega, hpost⟩
  have hu4_pc : u4.pc = base + BitVec.ofNat 64 (4 * 79) := by
    simp only [hu4, SymState.toState_pc, dwSymK1.res, E.eval, CmpOp.eval, BinOp.eval,
      hrK0 .x13 (by decide), hu2_13, hrK0 .x29 (by decide), hu2_29', hrK0 .x10 (by decide), hu2_10,
      hdLast_sub, hdLast_ge, hD, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 77)) 8#64
  have hu4_31 : u4.getReg .x31 = BitVec.ofNat 64 dLast := by
    simp only [hu4, SymState.toState_getReg, dwSymK1.res, RegFile.get, E.eval, BinOp.eval,
      hrK0 .x13 (by decide), hu2_13, hrK0 .x29 (by decide), hu2_29', hdLast_sub]
  -- unrankWotsCarry l x0 x1 = some v
  obtain ⟨v, hv_eq⟩ : ∃ v, unrankWotsCarry l x0 x1 = some v := by
    unfold unrankWotsCarry; exact ⟨_, dif_pos ⟨hP, hD⟩⟩
  have hv_dig : ∀ i < htL l, wotsNat v i = wotsDigitOf l x0 x1 dLast i := by
    have hv' := hv_eq; unfold unrankWotsCarry at hv'; rw [dif_pos ⟨hP, hD⟩] at hv'
    injection hv' with hv''; subst hv''
    intro i hi; unfold wotsNat; rw [dif_pos (by omega)]
  -- K2 (word 82): a4 = t1 + a2 = ADDR_DIGITS + (L - 1)
  have hsubK2 : CodeAt image (base + BitVec.ofNat 64 (4 * 79)) dwBlkK2 := CodeAt.sub hcode 79 1 (by decide)
  have hstK2 := symRun_reloc dwSymK2 dwIndepK2 hsubK2 u4 hu4_pc trivial
  set u5 := dwSymK2.res.st.toState u4 (dwSymK2.res.pc.eval u4 + (base + BitVec.ofNat 64 (4 * 79) - 0x1000#64)) with hu5
  have hrK2 : RegsPreserved [.x14] u4 u5 := SymState.regsPreserved dwPresK2 u4 _
  have hmK2 : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil dwMemK2 u4 _
  have hu5_pc : u5.pc = base + BitVec.ofNat 64 (4 * 80) := by
    simp only [hu5, SymState.toState_pc, dwSymK2.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 79)) 4#64
  have hu5_14 : u5.getReg .x14 = ADDR_DIGITS + BitVec.ofNat 64 (htL l - 1) := by
    simp only [hu5, SymState.toState_getReg, dwSymK2.res, RegFile.get, E.eval, BinOp.eval,
      hrK1 .x6 (by decide), hrK0 .x6 (by decide), hu2_6,
      hrK1 .x12 (by decide), hrK0 .x12 (by decide), hu2_12]
  have hu5_31 : u5.getReg .x31 = BitVec.ofNat 64 dLast := (hrK2 .x31 (by decide)).trans hu4_31
  -- sb t6, 0(a4) at word 83
  have hsb_code83 : decodeWotsVerifyCode[80]? = some 0x01f70023#32 := rfl
  have hok_sb83 : htL l - 1 < 24 := by omega
  have hfetch_sb83 : fetch image u5 = some (.base (.SB .x14 .x31 0#12)) := by
    rw [CodeAt.fetch_at hcode 80 0x01f70023#32 hsb_code83 u5 hu5_pc, decode_sb_x14_x31_0]
  have hvalid_sb83 : accessValid (u5.getReg .x14 + signExtend12 0#12) 1 = true := by
    rw [hu5_14, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
    exact accessValid_digits_byte hok_sb83
  have hstSb83 := Steps.of_sb hfetch_sb83 hvalid_sb83
  set u6 := (u5.setByte (u5.getReg .x14 + signExtend12 0#12) ((u5.getReg .x31).truncate 8)).setPC (u5.pc + 4#64) with hu6
  have hrK_sb : RegsPreserved [] u5 u6 :=
    (setByte_regsPreserved [] u5 _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hrK_u6 : RegsPreserved decodeWotsClob s u6 :=
    ((((hrB.trans hrK0 (fun _ h => h) (by simp)).trans hrK1 (fun _ h => h) (by decide)).trans
      hrK2 (fun _ h => h) (by decide)).trans hrK_sb (fun _ h => h) (by simp))
  have hm_u6 : MemEqOutside decodeWotsMem s u6 := fun a ha => by
    have h1 := setByte_digits_wotsMem u5 (n := htL l - 1) hok_sb83 ((u5.getReg .x31).truncate 8) a ha
    simp only [hu6, MachineState.getMem_setPC, hu5_14, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
    exact h1.trans ((hmK2 a).trans ((hmK1 a).trans ((hmK0 a).trans (hmB a ha))))
  have hu6_pc : u6.pc = base + BitVec.ofNat 64 (4 * 81) := by
    simp only [hu6, pc_setPC, hu5_pc]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
  have hu6_31 : u6.getReg .x31 = BitVec.ofNat 64 dLast := (hrK_sb .x31 (by simp)).trans hu5_31
  have hu6_14 : u6.getReg .x14 = ADDR_DIGITS + BitVec.ofNat 64 (htL l - 1) := (hrK_sb .x14 (by simp)).trans hu5_14
  have hu6_15 : u6.getReg .x15 = BitVec.ofNat 64 (w - 2) :=
    (hrK_sb .x15 (by simp)).trans ((hrK2 .x15 (by decide)).trans ((hrK1 .x15 (by decide)).trans ((hrK0 .x15 (by decide)).trans hu2_15)))
  have hu6_16 : u6.getReg .x16 = BitVec.ofNat 64 (cntHitF g0 (w - 2) (htL0 l) + cntHitF g1 (w - 2) (htL1 l)) :=
    (hrK_sb .x16 (by simp)).trans ((hrK2 .x16 (by decide)).trans ((hrK1 .x16 (by decide)).trans ((hrK0 .x16 (by decide)).trans hu2_16)))
  have hu6_17 : u6.getReg .x17 = ADDR_DIGITS + BitVec.ofNat 64 (lastHitOff g1 (w - 2) (htL0 l) (lastHitOff g0 (w - 2) 0 0 (htL0 l)) (htL1 l)) :=
    (hrK_sb .x17 (by simp)).trans ((hrK2 .x17 (by decide)).trans ((hrK1 .x17 (by decide)).trans ((hrK0 .x17 (by decide)).trans hu2_17)))
  have hu6_5 : u6.getReg .x5 = BitVec.ofNat 64 carry :=
    (hrK_sb .x5 (by simp)).trans ((hrK2 .x5 (by decide)).trans ((hrK1 .x5 (by decide)).trans ((hrK0 .x5 (by decide)).trans hu2_5)))
  have hu6_6 : u6.getReg .x6 = ADDR_DIGITS :=
    (hrK_sb .x6 (by simp)).trans ((hrK2 .x6 (by decide)).trans ((hrK1 .x6 (by decide)).trans ((hrK0 .x6 (by decide)).trans hu2_6)))
  -- K3/K4 (words 84..86 -> word 87)
  have hsubK3 : CodeAt image (base + BitVec.ofNat 64 (4 * 81)) dwBlkK3 := CodeAt.sub hcode 81 1 (by decide)
  have hsubK4 : CodeAt image (base + BitVec.ofNat 64 (4 * 82)) dwBlkK4 := CodeAt.sub hcode 82 2 (by decide)
  have hstK3 := symRun_reloc dwSymK3 dwIndepK3 hsubK3 u6 hu6_pc trivial
  set u6b := dwSymK3.res.st.toState u6 (dwSymK3.res.pc.eval u6 + (base + BitVec.ofNat 64 (4 * 81) - 0x1000#64)) with hu6b
  have hrK3 : RegsPreserved [] u6 u6b := SymState.regsPreserved dwPresK3 u6 _
  have hmK3 : ∀ a, u6b.getMem a = u6.getMem a := SymState.memEq_of_nil dwMemK3 u6 _
  have hne_last : (BitVec.ofNat 64 dLast != BitVec.ofNat 64 (w - 2)) = decide (dLast ≠ w - 2) := by
    by_cases h : dLast = w - 2
    · simp [h]
    · have hne : BitVec.ofNat 64 dLast ≠ BitVec.ofNat 64 (w - 2) := by
        intro he; apply h; have := congrArg BitVec.toNat he
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact this
      rw [bne_iff_ne.mpr hne, decide_eq_true_eq.mpr h]
  have hcnt_eq : cntHitF g0 (w - 2) (htL0 l) + cntHitF g1 (w - 2) (htL1 l) + (if dLast = w - 2 then 1 else 0) = wotsStep1Count l v :=
    (wotsStep1Count_unrankCarry hv_eq).symm
  have hlast_step : ∃ (u7 : MachineState) (nL : Nat), Steps image u6 nL nL u7 ∧ nL ≤ 3 ∧
      u7.pc = base + BitVec.ofNat 64 (4 * 84) ∧
      u7.getReg .x16 = BitVec.ofNat 64 (wotsStep1Count l v) ∧
      u7.getReg .x17 = ADDR_DIGITS + BitVec.ofNat 64 (if dLast = w - 2 then htL l - 1
        else lastHitOff g1 (w - 2) (htL0 l) (lastHitOff g0 (w - 2) 0 0 (htL0 l)) (htL1 l)) ∧
      RegsPreserved [.x16, .x17] u6 u7 ∧ (∀ a, u7.getMem a = u6.getMem a) := by
    by_cases hdl : dLast = w - 2
    · have hu6b_pc : u6b.pc = base + BitVec.ofNat 64 (4 * 82) := by
        simp only [hu6b, SymState.toState_pc, dwSymK3.res, E.eval, CmpOp.eval, hu6_31, hu6_15, hne_last]
        simp only [hdl, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 81)) 4#64
      have hstK4 := symRun_reloc dwSymK4 dwIndepK4 hsubK4 u6b hu6b_pc trivial
      set u7 := dwSymK4.res.st.toState u6b (dwSymK4.res.pc.eval u6b + (base + BitVec.ofNat 64 (4 * 82) - 0x1000#64)) with hu7
      have hrK4 : RegsPreserved [.x16, .x17] u6b u7 := SymState.regsPreserved dwPresK4 u6b _
      have hmK4 : ∀ a, u7.getMem a = u6.getMem a := fun a => (SymState.memEq_of_nil dwMemK4 u6b _ a).trans (hmK3 a)
      refine ⟨u7, 3, Steps.of_eq (hstK3.trans hstK4) rfl rfl, le_rfl, ?_, ?_, ?_,
        hrK3.trans hrK4 (by decide) (fun _ h => h), hmK4⟩
      · simp only [hu7, SymState.toState_pc, dwSymK4.res, E.eval]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 82)) 8#64
      · simp only [hu7, SymState.toState_getReg, dwSymK4.res, RegFile.get, E.eval, BinOp.eval,
          hrK3 .x16 (by decide), hu6_16, bv_ofNat_add]
        rw [← hcnt_eq, if_pos hdl]
      · simp only [hu7, SymState.toState_getReg, dwSymK4.res, RegFile.get, E.eval, BinOp.eval,
          hrK3 .x14 (by decide), hu6_14, BitVec.add_zero, if_pos hdl]
    · have hu6b_pc : u6b.pc = base + BitVec.ofNat 64 (4 * 84) := by
        simp only [hu6b, SymState.toState_pc, dwSymK3.res, E.eval, CmpOp.eval, hu6_31, hu6_15, hne_last,
          hdl, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 81)) 0xc#64
      refine ⟨u6b, 1, hstK3, by omega, hu6b_pc, ?_, ?_, hrK3.mono (by decide), hmK3⟩
      · rw [hrK3 .x16 (by decide), hu6_16, ← hcnt_eq, if_neg hdl, Nat.add_zero]
      · rw [hrK3 .x17 (by decide), hu6_17, if_neg hdl]
  obtain ⟨u7, nL, hstL, hnL, hu7_pc, hu7_16, hu7_17, hrL, hmL⟩ := hlast_step
  have hstU7 := ((((hstB.trans hstK0).trans hstK1).trans hstK2).trans hstSb83).trans hstL
  have hrU7 : RegsPreserved decodeWotsClob s u7 := hrK_u6.trans (hrL.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hmU7 : MemEqOutside decodeWotsMem s u7 := fun a ha => (hmL a).trans (hm_u6 a ha)
  have hu7_5 : u7.getReg .x5 = BitVec.ofNat 64 carry := (hrL .x5 (by decide)).trans hu6_5
  have hu7_6 : u7.getReg .x6 = ADDR_DIGITS := (hrL .x6 (by decide)).trans hu6_6
  -- K5 (words 87..89): a2 = carry, t0 = 2, bgeu a6, t0, dw_fail
  have hsubK5 : CodeAt image (base + BitVec.ofNat 64 (4 * 84)) dwBlkK5 := CodeAt.sub hcode 84 3 (by decide)
  have hstK5 := symRun_reloc dwSymK5 dwIndepK5 hsubK5 u7 hu7_pc trivial
  set u8 := dwSymK5.res.st.toState u7 (dwSymK5.res.pc.eval u7 + (base + BitVec.ofNat 64 (4 * 84) - 0x1000#64)) with hu8
  have hrK5 : RegsPreserved [.x5, .x12] u7 u8 := SymState.regsPreserved dwPresK5 u7 _
  have hmK5 : ∀ a, u8.getMem a = u7.getMem a := SymState.memEq_of_nil dwMemK5 u7 _
  have hcntlt : wotsStep1Count l v < 2 ^ 64 := by
    have : wotsStep1Count l v ≤ 24 := by
      unfold wotsStep1Count
      calc (∑ i : Fin 24, if i.val < htL l ∧ (v i).val = htW l - 2 then 1 else 0)
          ≤ ∑ _i : Fin 24, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
        _ = 24 := by simp
    omega
  have hcnt_bv : (!(BitVec.ofNat 64 (wotsStep1Count l v)).ult (2#64)) = decide (¬ wotsStep1Count l v < 2) := by
    rw [BitVec.ult, bv_ofNat_toNat_of_lt hcntlt, show (2#64 : Word).toNat = 2 from rfl, decide_not]
  by_cases hC : wotsStep1Count l v < 2
  swap
  · have hu8_pc : u8.pc = base + BitVec.ofNat 64 (4 * 90) := by
      simp only [hu8, SymState.toState_pc, dwSymK5.res, E.eval, CmpOp.eval, hu7_16, hcnt_bv, hC,
        not_false_eq_true, decide_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 84)) 0x18#64
    have hnone : decodeHWotsCarry l ans = none := by
      rw [hdec_core, hv_eq]; simp [show ¬ wotsStep1Count l v ≤ 1 by omega]
    obtain ⟨t, hst, hpost⟩ := dw_fail_path hcode l ans s u8 _ _ (hstU7.trans hstK5) hu8_pc
      (hrU7.trans (hrK5.mono (by decide)) (fun _ h => h) (fun _ h => h))
      (fun a ha => (hmK5 a).trans (hmU7 a ha)) hnone
    exact ⟨t, _, _, hst,
      by simp only [dwSymT0.res, dwSymT1a.res, dwSymT1b.res, dwSymT4.res, dwSymT5.res, dwSymK0.res, dwSymK1.res, dwSymK2.res, dwSymK5.res]; omega,
      by simp only [dwSymT0.res, dwSymT1a.res, dwSymT1b.res, dwSymT4.res, dwSymT5.res, dwSymK0.res, dwSymK1.res, dwSymK2.res, dwSymK5.res]; omega, hpost⟩
  have hu8_pc : u8.pc = base + BitVec.ofNat 64 (4 * 87) := by
    simp only [hu8, SymState.toState_pc, dwSymK5.res, E.eval, CmpOp.eval, hu7_16, hcnt_bv, hC,
      not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 84)) 0xc#64
  have hu8_12 : u8.getReg .x12 = BitVec.ofNat 64 carry := by
    simp only [hu8, SymState.toState_getReg, dwSymK5.res, RegFile.get, E.eval, BinOp.eval, hu7_5, BitVec.add_zero]
  have hu8_6 : u8.getReg .x6 = ADDR_DIGITS := (hrK5 .x6 (by decide)).trans hu7_6
  -- Ok (words 90..91) + ret (word 92)
  have hsubOk : CodeAt image (base + BitVec.ofNat 64 (4 * 87)) dwBlkOk := CodeAt.sub hcode 87 2 (by decide)
  have hstOk := symRun_reloc dwSymOk dwIndepOk hsubOk u8 hu8_pc trivial
  set u9 := dwSymOk.res.st.toState u8 (dwSymOk.res.pc.eval u8 + (base + BitVec.ofNat 64 (4 * 87) - 0x1000#64)) with hu9
  have hrOk : RegsPreserved [.x10, .x11] u8 u9 := SymState.regsPreserved dwPresOk u8 _
  have hmOk : ∀ a, u9.getMem a = u8.getMem a := SymState.memEq_of_nil dwMemOk u8 _
  have hu9_pc : u9.pc = base + BitVec.ofNat 64 (4 * 89) := by
    simp only [hu9, SymState.toState_pc, dwSymOk.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 87)) 8#64
  have hu9_10 : u9.getReg .x10 = 1#64 := by
    simp only [hu9, SymState.toState_getReg, dwSymOk.res, RegFile.get, E.eval]
  have hu9_12 : u9.getReg .x12 = BitVec.ofNat 64 carry := (hrOk .x12 (by decide)).trans hu8_12
  have hret := Steps.of_ret hcode 89 rfl u9 hu9_pc
  set t := u9.setPC (u9.getReg .x1 &&& ~~~1#64) with ht
  have hrC : RegsPreserved decodeWotsClob s u9 :=
    (hrU7.trans (hrK5.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans (hrOk.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hdecv : decodeHWotsCarry l ans = some (v, carry) := by
    rw [hdec_core, hv_eq]; dsimp only; rw [if_pos (by omega)]
  have hlast : (if dLast = w - 2 then htL l - 1
      else lastHitOff g1 (w - 2) (htL0 l) (lastHitOff g0 (w - 2) 0 0 (htL0 l)) (htL1 l)) = Scheme.step1Idx l v :=
    (step1Idx_unrankCarry hv_eq (by omega)).symm
  have hu8_17 : u8.getReg .x17 = ADDR_DIGITS + BitVec.ofNat 64 (Scheme.step1Idx l v) := by
    rw [hrK5 .x17 (by decide), hu7_17, hlast]
  have hu9_11 : u9.getReg .x11 = BitVec.ofNat 64 (Scheme.step1Idx l v) := by
    simp only [hu9, SymState.toState_getReg, dwSymOk.res, RegFile.get, E.eval, BinOp.eval, hu8_17, hu8_6]
    generalize ADDR_DIGITS = a; generalize BitVec.ofNat 64 (Scheme.step1Idx l v) = x
    first
      | exact BitVec.add_sub_cancel_left a x
      | (rw [BitVec.add_comm]; exact BitVec.add_sub_cancel x a)
      | (rw [BitVec.sub_eq_add_neg, BitVec.add_comm a x, BitVec.add_assoc, BitVec.add_neg_eq_sub, BitVec.sub_self, BitVec.add_zero])
  have hbytes : ∀ i < htL l, (u9.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = wotsNat v i := by
    intro i hi
    have hbyte : u9.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) = u6.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) := by
      unfold MachineState.getByte; rw [hmOk, hmK5, hmL]
    rw [hbyte, hv_dig i hi]
    by_cases hlasti : i = htL l - 1
    · subst hlasti
      simp only [hu6, getByte_setPC, hu5_14, hu5_31, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [getByte_setByte_eq, bv_truncate8_ofNat_toNat (by omega)]
      unfold wotsDigitOf; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
    · have hne_sb : u6.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) = u2.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) := by
        simp only [hu6, getByte_setPC, hu5_14, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
        rw [getByte_setByte_ne _ _ _ _ (digits_addr_ne (by omega) hok_sb83 hlasti)]
        unfold MachineState.getByte; rw [hmK2, hmK1, hmK0]
      rw [hne_sb]
      by_cases hi0 : i < htL0 l
      · rw [hu2_prev i (by omega)]
        have := hu0_bytes i (by omega) hi0
        simp only [Nat.zero_add] at this
        rw [this]
        unfold wotsDigitOf; rw [if_pos hi0]
      · have := hu2_bytes (i - htL0 l) (by omega) (by omega)
        rw [show htL0 l + (i - htL0 l) = i by omega] at this
        rw [this]
        unfold wotsDigitOf; rw [if_neg hi0, if_pos (by omega)]
  refine ⟨t, _, _, Steps.of_eq (((hstU7.trans hstK5).trans hstOk).trans hret) rfl rfl,
    by simp only [dwSymT0.res, dwSymT1a.res, dwSymT1b.res, dwSymT4.res, dwSymT5.res, dwSymK0.res, dwSymK1.res, dwSymK2.res, dwSymK5.res, dwSymOk.res]; omega,
    by simp only [dwSymT0.res, dwSymT1a.res, dwSymT1b.res, dwSymT4.res, dwSymT5.res, dwSymK0.res, dwSymK1.res, dwSymK2.res, dwSymK5.res, dwSymOk.res]; omega, ?_⟩
  unfold DwPost
  refine ⟨by change u9.getReg .x1 &&& ~~~1#64 = _; rw [hrC .x1 (by decide)],
    fun v' c' hv' => ?_, (fun hn => by rw [hdecv] at hn; cases hn),
    fun r hr => by rw [ht, MachineState.getReg_setPC]; exact hrC r hr,
    fun a ha => by rw [ht, MachineState.getMem_setPC, hmOk, hmK5]; exact hmU7 a ha⟩
  rw [hdecv] at hv'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hv').symm
  exact ⟨by rw [ht, MachineState.getReg_setPC, hu9_10],
         by rw [ht, MachineState.getReg_setPC, hu9_11],
         by rw [ht, MachineState.getReg_setPC, hu9_12],
         fun i hi => by rw [ht, getByte_setPC]; exact hbytes i hi⟩

end VerifyWots

end ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
