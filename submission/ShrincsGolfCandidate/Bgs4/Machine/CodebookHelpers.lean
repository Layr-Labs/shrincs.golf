import ShrincsGolfCandidate.Bgs4.Codebook
import ShrincsGolfCandidate.Bgs4.Machine.Base
import ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs

/-!
# Bgs4-S1 Verified RV64IM Specs for Shared Codebook Subroutines (`CodebookHelpers.lean`)

Relocatable RV64IM specifications shared identically between `signImage` and `verifyImage`:
1. `bgsBuildDp_spec`: `bgs_build_dp` (`41` insns, `≤ 6500` cycles), populates `ADDR_DP` (`BgsDpTableAt`)
   matching `Codebook.bgsDp m rem` for all `m ≤ 7`, `rem ≤ 11`.
2. `bgsUnrank_spec`: `bgs_unrank` (`31` insns, `≤ 500` cycles), writes `(bgsUnrank rank j).val`
   to `ADDR_DIGITS + j` for `j : Fin 7`.
3. `bgsCheckHMsg_spec`: `bgs_check_hmsg` (`37` insns, `≤ 35` cycles, zero memory writes),
   returns `1` iff `(decodeHMsg ans).isSome` else `0`.
4. `bgsExtractRanks_spec`: `bgs_extract_ranks` (`46` insns, exact `88` steps / `142` cycles),
   writes `(extractRank ans idx).val` as `u16` to `ADDR_RANKS + 2 * idx`.
5. `decodeWots_spec`: `decode_wots` (`41` insns, `≤ 186` steps / `≤ 324` cycles), unified table-driven
   WOTS+C decoder for all 4 hypertree layers `l < D_LAYERS`, matching `Codebook.decodeWots l ans`.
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

private theorem accessValid_dp_hw {off : Nat} (hoff : off + 2 ≤ 256) (hal : off % 2 = 0) :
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

private theorem dp_addr_ne {a b : Nat} (ha : a < 256) (hb : b < 256) (hne : a ≠ b) :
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
  have hfast : ∀ m < 8, ∀ rem < 12, (bgsDpFast m).getD rem 0 ≤ BGS_N := by decide
  intro m hm rem hrem
  rw [bgsDp_eq_fast m rem hrem]
  exact hfast m (by omega) rem (by unfold BGS_E at hrem; omega)

private theorem bv_ofNat_shl5_eq {k : Nat} (_hk : 32 * k < 2 ^ 64) :
    (BitVec.ofNat 64 k <<< ((5#64 : Word).toNat % 64)) = BitVec.ofNat 64 (32 * k) := by
  simpa [show (5#64 : Word).toNat % 64 = 5 by rfl, show 2 ^ 5 = 32 by decide, Nat.mul_comm] using bv_ofNat_shl k 5

private theorem bv_ofNat_shl1_eq {k : Nat} (_hk : 2 * k < 2 ^ 64) :
    (BitVec.ofNat 64 k <<< ((1#64 : Word).toNat % 64)) = BitVec.ofNat 64 (2 * k) := by
  simpa [show (1#64 : Word).toNat % 64 = 1 by rfl, show 2 ^ 1 = 2 by decide, Nat.mul_comm] using bv_ofNat_shl k 1

private theorem bv_ofNat_shl7_eq {k : Nat} :
    (BitVec.ofNat 64 k <<< ((7#64 : Word).toNat % 64)) = BitVec.ofNat 64 (128 * k) := by
  simpa [show (7#64 : Word).toNat % 64 = 7 by rfl, show 2 ^ 7 = 128 by decide, Nat.mul_comm] using bv_ofNat_shl k 7

private theorem bgsCap_val_lt_256 (j : Nat) : bgsCap j < 256 := by
  have h := bgsCap_le_five j; omega

/-! ============================================================================
    SECTION 1: `bgs_build_dp` (`41` insns, shared between `sign` and `verify`)
    ============================================================================ -/

/-- `ADDR_DP + 32*m + 2*rem` holds `bgsDp m rem` as a 16-bit unsigned halfword (`m ≤ 7, rem ≤ 11`). -/
def BgsDpTableAt (s : MachineState) : Prop :=
  ∀ m ≤ 7, ∀ rem ≤ BGS_E,
    (s.getHalfword (ADDR_DP + BitVec.ofNat 64 (32 * m + 2 * rem))).toNat = bgsDp m rem

/-- Exact set of registers clobbered by `bgs_build_dp`. -/
def bgsBuildDpClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29, .x30, .x31]

/-- Memory range written by `bgs_build_dp`: `ADDR_DP[0..256)` (`[0x1400, 0x1500)`). -/
def bgsBuildDpMem : List (Nat × Nat) := [(0x1400, 0x1500)]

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

private theorem setHalfword_dp_mem (s : MachineState) {off : Nat} (hoff : off + 2 ≤ 256) (h : BitVec 16) :
    MemEqOutside bgsBuildDpMem s (s.setHalfword (ADDR_DP + BitVec.ofNat 64 off) h) := by
  apply setHalfword_memEqOutside
  intro addr haddr heq
  have h1 := haddr (0x1400, 0x1500) (by simp [bgsBuildDpMem])
  rw [heq, alignToDword_toNat, show ADDR_DP = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega)] at h1
  omega

/-- Zeroing loop `bdp_z`: zeroes `k + 1` 8-byte dwords `[0x1400, 0x1400 + 8*(k+1))`. -/
private theorem bdp_zero_loop {image : Image} {base : Word}
    (hcode : CodeAt image base bgsBuildDpCode)
    (hsubZeroA : CodeAt image (base + BitVec.ofNat 64 (4 * 3)) bdpBlkZeroA)
    (hsubZeroB : CodeAt image (base + BitVec.ofNat 64 (4 * 6)) bdpBlkZeroB)
    (hsd_code  : bgsBuildDpCode[5]? = some 0x0003b023#32) :
    ∀ (k : Nat) (s : MachineState), k < 32 →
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
      have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 3)) 8#64
      rwa [show BitVec.ofNat 64 (4 * 3) + 8#64 = BitVec.ofNat 64 (4 * 5) by decide] at hrel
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
      have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 6)) 4#64
      rwa [show BitVec.ofNat 64 (4 * 6) + 4#64 = BitVec.ofNat 64 (4 * 7) by decide] at hrel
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
      have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 3)) 8#64
      rwa [show BitVec.ofNat 64 (4 * 3) + 8#64 = BitVec.ofNat 64 (4 * 5) by decide] at hrel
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
      have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 6)) 0xfffffffffffffff4#64
      rwa [show BitVec.ofNat 64 (4 * 6) + 0xfffffffffffffff4#64 = BitVec.ofNat 64 (4 * 3) by decide] at hrel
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
    (m sIdx cap : Nat) (hm1 : 1 ≤ m) (hm7 : m ≤ 7) (hsIdx : sIdx ≤ BGS_E) (hcap : cap ≤ 5) :
    ∀ (fuel d acc : Nat) (s : MachineState),
      d + fuel = min cap sIdx + 1 →
      1 ≤ fuel →
      acc + (∑ k ∈ Finset.range fuel, bgsDp (m - 1) (sIdx - (d + k))) < 2 ^ 16 →
      (∀ rem ≤ BGS_E, (s.getHalfword (ADDR_DP + BitVec.ofNat 64 (32 * (m - 1) + 2 * rem))).toNat =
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
    have hoff_lt : 32 * (m - 1) + 2 * (sIdx - d) + 2 ≤ 256 := by unfold BGS_E at hsIdx; omega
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
    have hs1_x30 : s1.getReg .x30 = ADDR_DP + BitVec.ofNat 64 (32 * (m - 1) + 2 * (sIdx - d)) := by
      simp only [s1, SymState.toState_getReg, bdpSymDAddr.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hx5, hx6, hx7, hx29,
        hm_sub, hs_sub]
      rw [bv_ofNat_shl5_eq (by omega), bv_ofNat_shl1_eq (by unfold BGS_E at hsIdx; omega), bv_ofNat_add]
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
      sIdx + remS = 12 → 1 ≤ remS →
      (∀ m' < m, ∀ rem ≤ BGS_E,
        (s.getHalfword (ADDR_DP + BitVec.ofNat 64 (32 * m' + 2 * rem))).toNat = bgsDp m' rem) →
      (∀ rem < sIdx,
        (s.getHalfword (ADDR_DP + BitVec.ofNat 64 (32 * m + 2 * rem))).toNat = bgsDp m rem) →
      s.pc = base + BitVec.ofNat 64 (4 * 18) →
      s.getReg .x5 = ADDR_DP →
      s.getReg .x6 = BitVec.ofNat 64 m →
      s.getReg .x7 = BitVec.ofNat 64 sIdx →
      s.getReg .x11 = 12#64 →
      s.getReg .x12 = BitVec.ofNat 64 (bgsCap (7 - m)) →
      ∃ (k c : Nat) (t : MachineState),
        k ≤ 75 * remS ∧ c ≤ 75 * remS ∧
        Steps image s k c t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 38) ∧
        (∀ m' ≤ m, ∀ rem ≤ BGS_E,
          (t.getHalfword (ADDR_DP + BitVec.ofNat 64 (32 * m' + 2 * rem))).toNat = bgsDp m' rem) ∧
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
    have hfuel_le : min (bgsCap (7 - m)) sIdx + 1 ≤ 6 := by
      have hc := bgsCap_le_five (7 - m); omega
    obtain ⟨kd, cd, s2, hkd, hcd, hstD, hs2_pc, hs2_x28, hregsD, hmemD⟩ :=
      bdp_d_loop hcode hsubDAddr hsubDStep1 hsubDStep2 hlhu_code m sIdx (bgsCap (7 - m))
        hm1 hm7 hsIdx_le (bgsCap_le_five _) (min (bgsCap (7 - m)) sIdx + 1) 0 0 s1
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
    have hs3_x30 : s3.getReg .x30 = ADDR_DP + BitVec.ofNat 64 (32 * m + 2 * sIdx) := by
      have h2x5 : s2.getReg .x5 = ADDR_DP := (hregs2 .x5 (by decide)).trans hx5
      have h2x6 : s2.getReg .x6 = BitVec.ofNat 64 m := (hregs2 .x6 (by decide)).trans hx6
      have h2x7 : s2.getReg .x7 = BitVec.ofNat 64 sIdx := (hregs2 .x7 (by decide)).trans hx7
      simp only [s3, SymState.toState_getReg, bdpSymStoreAddr.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, h2x5, h2x6, h2x7]
      rw [bv_ofNat_shl5_eq (by omega), bv_ofNat_shl1_eq (by omega), bv_ofNat_add]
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
      have h1 := setHalfword_dp_mem s3 (off := 32 * m + 2 * sIdx) (by omega) ((s3.getReg .x28).truncate 16) a ha
      simp only [s4, MachineState.getMem_setPC, hs3_x30, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact h1.trans (hmem3 a)
    have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 36) := by
      simp only [s4, pc_setPC, hs3_pc]
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
    have hs4_hw_eq : (s4.getHalfword (ADDR_DP + BitVec.ofNat 64 (32 * m + 2 * sIdx))).toNat = bgsDp m sIdx := by
      simp only [s4, getHalfword_setPC, hs3_x30, hs3_x28,
        show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [getHalfword_setHalfword_eq, bv_truncate16_ofNat_toNat hdp_lt]
    have hs4_hw_ne : ∀ off < 256, off % 2 = 0 → off ≠ 32 * m + 2 * sIdx →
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
    have hs4_x11 : s4.getReg .x11 = 12#64 := (hregs4 .x11 (by decide)).trans hx11
    have hs_add : BitVec.ofNat 64 sIdx + 1#64 = BitVec.ofNat 64 (sIdx + 1) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
    have hbrS : BitVec.slt (BitVec.ofNat 64 (sIdx + 1)) 12#64 = decide (sIdx + 1 < 12) := by
      rw [show (12#64 : Word) = BitVec.ofNat 64 12 by rfl]
      exact bv_ofNat_slt (by omega) (by decide)
    have hprev5 : ∀ m' < m, ∀ rem ≤ BGS_E,
        (s5.getHalfword (ADDR_DP + BitVec.ofNat 64 (32 * m' + 2 * rem))).toNat = bgsDp m' rem := by
      intro m' hm' rem hrem
      have : s5.getHalfword (ADDR_DP + BitVec.ofNat 64 (32 * m' + 2 * rem)) =
          s4.getHalfword (ADDR_DP + BitVec.ofNat 64 (32 * m' + 2 * rem)) := by
        unfold MachineState.getHalfword; rw [hmem5_eq]
      rw [this, hs4_hw_ne _ (by unfold BGS_E at hrem; omega) (by omega) (by unfold BGS_E at hrem; omega)]
      exact hprev m' hm' rem hrem
    have hcur5 : ∀ rem < sIdx + 1,
        (s5.getHalfword (ADDR_DP + BitVec.ofNat 64 (32 * m + 2 * rem))).toNat = bgsDp m rem := by
      intro rem hrem
      have : s5.getHalfword (ADDR_DP + BitVec.ofNat 64 (32 * m + 2 * rem)) =
          s4.getHalfword (ADDR_DP + BitVec.ofNat 64 (32 * m + 2 * rem)) := by
        unfold MachineState.getHalfword; rw [hmem5_eq]
      rw [this]
      by_cases hlt : rem < sIdx
      · rw [hs4_hw_ne _ (by omega) (by omega) (by omega)]; exact hcur rem hlt
      · have heq : rem = sIdx := by omega
        subst heq; exact hs4_hw_eq
    cases remS with
    | zero =>
      have hsIdx11 : sIdx = 11 := by omega
      have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 38) := by
        simp only [s5, SymState.toState_pc, bdpSymSNext.res, E.eval, BinOp.eval, CmpOp.eval, hs4_x7, hs4_x11, hs_add, hbrS,
          show ¬ (sIdx + 1 < 12) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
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
          show sIdx + 1 < 12 by omega, decide_true, ↓reduceIte]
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
        (s.getHalfword (ADDR_DP + BitVec.ofNat 64 (32 * m' + 2 * rem))).toNat = bgsDp m' rem) →
      s.pc = base + BitVec.ofNat 64 (4 * 14) →
      s.getReg .x5 = ADDR_DP →
      s.getReg .x6 = BitVec.ofNat 64 m →
      s.getReg .x10 = 7#64 →
      s.getReg .x11 = 12#64 →
      s.getReg .x13 = ADDR_CCAP →
      ∃ (k c : Nat) (t : MachineState),
        k ≤ 906 * remM ∧ c ≤ 906 * remM ∧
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
        unfold MachineState.getByte; rw [hmem1]; exact hccap.1 (7 - m) (by omega)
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
        hlhu_code hsh_code m hm1 hm7 12 0 s3 rfl (by decide)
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
        (s5.getHalfword (ADDR_DP + BitVec.ofNat 64 (32 * m' + 2 * rem))).toNat = bgsDp m' rem := by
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
        refine ⟨fun j hj => ?_, TabsAt.of_getMem (fun a hal h1 h2 => hmem5 a (fun r hr => by
          simp only [bgsBuildDpMem, List.mem_singleton] at hr; subst hr; first | (left; omega) | (right; omega))) hccap.2⟩
        rw [hmem5.getByte (by decide) (ADDR_CCAP + BitVec.ofNat 64 j) (by
          intro r hr; simp only [bgsBuildDpMem, List.mem_singleton] at hr; subst hr
          rw [show ADDR_CCAP = BitVec.ofNat 64 0x1320 by rfl, bv_ofNat_add,
              bv_ofNat_toNat_of_lt (by omega)]
          left; omega)]
        exact hccap.1 j hj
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

/-- Verified relocatable RV64IM specification for `bgs_build_dp` (`41` insns, `≤ 6500` cycles). -/
theorem bgsBuildDp_spec {image : Image} {base : Word}
    (hcode : CodeAt image base bgsBuildDpCode)
    (s : MachineState) (hpc : s.pc = base) (hccap : CCapTableAt s) :
    ∃ (k c : Nat) (t : MachineState),
      k ≤ 6500 ∧ c ≤ 6500 ∧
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
  have hs1_x6 : s1.getReg .x6 = BitVec.ofNat 64 (8 * (31 + 1)) := by
    simp [s1, bdpSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval]
  -- 2. Zero loop (128 steps)
  obtain ⟨s2, hstZ, hs2_pc, hs2_x5, hz2, hregsZ, hmoutZ⟩ :=
    bdp_zero_loop hcode hsubZeroA hsubZeroB hsd_code 31 s1 (by decide) hs1_pc hs1_x5 hs1_x6
  have hregs2 : RegsPreserved [.x5, .x6, .x7] s s2 :=
    hregs1.trans hregsZ (by decide) (by decide)
  have hmem2 : MemEqOutside bgsBuildDpMem s s2 := fun a ha => by
    have h1 := ha (0x1400, 0x1500) (by simp [bgsBuildDpMem])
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
      (s5.getHalfword (ADDR_DP + BitVec.ofNat 64 (32 * m' + 2 * rem))).toNat = bgsDp m' rem := by
    intro m' hm' rem hrem
    have hm0 : m' = 0 := by omega
    subst hm0
    have hsame : s5.getHalfword (ADDR_DP + BitVec.ofNat 64 (32 * 0 + 2 * rem)) =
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
  have hccap5 : CCapTableAt s5 := by
    refine ⟨fun j hj => ?_, TabsAt.of_getMem (fun a hal h1 h2 => hmem5 a (fun r hr => by
          simp only [bgsBuildDpMem, List.mem_singleton] at hr; subst hr; first | (left; omega) | (right; omega))) hccap.2⟩
    rw [hmem5.getByte (by decide) (ADDR_CCAP + BitVec.ofNat 64 j) (by
      intro r hr; simp only [bgsBuildDpMem, List.mem_singleton] at hr; subst hr
      rw [show ADDR_CCAP = BitVec.ofNat 64 0x1320 by rfl, bv_ofNat_add,
          bv_ofNat_toNat_of_lt (by omega)]
      left; omega)]
    exact hccap.1 j hj
  -- 6. Outer m loop (≤ 6342 steps)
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
  refine ⟨3 + 128 + 1 + 1 + 5 + km + 1, 3 + 128 + 1 + 1 + 5 + cm + 1, t,
    by omega, by omega,
    Steps.of_eq ((((((hstInit.trans hstZ).trans hstOne).trans hstSh0).trans hstLI).trans hstM).trans hstRet)
      (by simp only [bdpSymInit.res, bdpSymOneInit.res, bdpSymLoopInit.res]; try omega) (by simp only [bdpSymInit.res, bdpSymOneInit.res, bdpSymLoopInit.res]; try omega),
    by change s6.getReg .x1 &&& ~~~1#64 = _; rw [hregs6 .x1 (by decide)],
    fun m hm rem hrem => by
      simp only [t, getHalfword_setPC]; exact hdp6 m hm rem hrem,
    hregs6.trans (setPC_regsPreserved [] s6 _) (fun _ h => h) (by simp),
    hmem6.trans (setPC_memEqOutside bgsBuildDpMem s6 _)⟩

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
    have hcap5 : bgsCap j ≤ 5 := bgsCap_le_five j
    have hd_le5 : d ≤ 5 := by omega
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
    have hs1_x30 : s1.getReg .x30 = ADDR_DP + BitVec.ofNat 64 (32 * (6 - j) + 2 * (rem - d)) := by
      simp only [s1, SymState.toState_getReg, buSymDAddr.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hx5, hx7, hx28, hx29,
        h6j_sub, hrem_sub]
      rw [bv_ofNat_shl5_eq (by omega), bv_ofNat_shl1_eq (by unfold BGS_E at hrem; omega), bv_ofNat_add]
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
        k ≤ 80 * remJ ∧ c ≤ 80 * remJ ∧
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
    -- 4. bu_d_loop (≤ 12*(bgsCap j + 1) ≤ 72 steps)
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
    have hp1_le5 : p.1 ≤ 5 := le_trans hp_bnds.2.1 (bgsCap_le_five j)
    have hp1_le_rem : p.1 ≤ rem := hp_bnds.2.2.1
    have hp2_lt : p.2 < bgsDp (remJ + 1) (rem - p.1) := by simpa [p, h6j] using hp_bnds.2.2.2
    have hcap_le5 : bgsCap j ≤ 5 := bgsCap_le_five j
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
        rw [hmem7_out.getHalfword (by decide) (ADDR_DP + BitVec.ofNat 64 (32 * m' + 2 * rem')) (by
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

/-- Verified relocatable RV64IM specification for `bgs_unrank` (`31` insns, `≤ 500` cycles). -/
theorem bgsUnrank_spec {image : Image} {base : Word}
    (hcode : CodeAt image base bgsUnrankCode)
    (rank : Fin BGS_N) (s : MachineState) (hpc : s.pc = base)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 rank.val)
    (hdp : BgsDpTableAt s) :
    ∃ (k c : Nat) (t : MachineState),
      k ≤ 500 ∧ c ≤ 500 ∧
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
  -- 2. Outer loop bu_j (≤ 480 steps)
  have hr_lt : rank.val < bgsDp 7 BGS_E := by rw [bgsDp_7_11]; exact rank.isLt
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

/-! ============================================================================
    SECTION 3: `bgs_check_hmsg` (`37` insns, `≤ 35` cycles, zero memory writes)
    ============================================================================ -/

/-- Exact set of registers clobbered by `bgs_check_hmsg`. -/
def bgsCheckHMsgClob : List Reg := [.x5, .x6, .x7, .x10]

private def bchBlk0    : List (BitVec 32) := (bgsCheckHMsgCode.drop 0).take 7
private def bchBlk1    : List (BitVec 32) := (bgsCheckHMsgCode.drop 7).take 13
private def bchBlk2    : List (BitVec 32) := (bgsCheckHMsgCode.drop 20).take 13
private def bchBlkOk   : List (BitVec 32) := (bgsCheckHMsgCode.drop 33).take 1
private def bchBlkFail : List (BitVec 32) := (bgsCheckHMsgCode.drop 35).take 1

shrincs_block bchSym0    := symRun {} bchBlk0 0x1000#64 10
shrincs_block bchSym1    := symRun {} bchBlk1 0x1000#64 16
shrincs_block bchSym2    := symRun {} bchBlk2 0x1000#64 16
shrincs_block bchSymOk   := symRun {} bchBlkOk 0x1000#64 4
shrincs_block bchSymFail := symRun {} bchBlkFail 0x1000#64 4

private theorem bchIndep0    : allPcIndep bchBlk0 = true := rfl
private theorem bchIndep1    : allPcIndep bchBlk1 = true := rfl
private theorem bchIndep2    : allPcIndep bchBlk2 = true := rfl
private theorem bchIndepOk   : allPcIndep bchBlkOk = true := rfl
private theorem bchIndepFail : allPcIndep bchBlkFail = true := rfl

private theorem bchPres0    : regFilePreserved [.x5, .x6, .x7] bchSym0.res.st.regs = true := rfl
private theorem bchPres1    : regFilePreserved [.x6, .x7] bchSym1.res.st.regs = true := rfl
private theorem bchPres2    : regFilePreserved [.x6, .x7] bchSym2.res.st.regs = true := rfl
private theorem bchPresOk   : regFilePreserved [.x10] bchSymOk.res.st.regs = true := rfl
private theorem bchPresFail : regFilePreserved [.x10] bchSymFail.res.st.regs = true := rfl

private theorem bchMemNil0    : bchSym0.res.st.mem = [] := rfl
private theorem bchMemNil1    : bchSym1.res.st.mem = [] := rfl
private theorem bchMemNil2    : bchSym2.res.st.mem = [] := rfl
private theorem bchMemNilOk   : bchSymOk.res.st.mem = [] := rfl
private theorem bchMemNilFail : bchSymFail.res.st.mem = [] := rfl

private theorem hmsg_gate27_shift (ans : BitVec 256) :
    (((hMsgW0 ans) <<< ((37#64 : Word).toNat % 64)) >>> ((37#64 : Word).toNat % 64)).toNat =
      (ans.extractLsb' 0 27).toNat := by
  change (((hMsgW0 ans) <<< 37) >>> 37).toNat = (ans.extractLsb' 0 27).toNat
  have heq : (((hMsgW0 ans) <<< 37) >>> 37) = (ans.extractLsb' 0 27).zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [hMsgW0, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
    by_cases h27 : i < 27
    · simp [h27, show 37 + i < 64 by omega, show ¬ (37 + i < 37) by omega,
            show 37 + i - 37 = i by omega, show i < 64 by omega]
    · simp [h27, show ¬ (37 + i < 64) by omega]
  rw [heq, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans (ans.extractLsb' 0 27).isLt (by decide))]

private theorem bgs_lim4_word : (0xffff023fa8920cb0#64 : Word).toNat = BGS_LIM4 := by decide

private theorem decodeHMsg_isSome_iff_bgs (ans : BitVec 256) :
    (decodeHMsg ans).isSome = true ↔
      (ans.extractLsb' 0 27).toNat < T_GATE ∧
      (hMsgW2 ans).toNat < BGS_LIM4 ∧
      (hMsgW3 ans).toNat < BGS_LIM4 := by
  unfold decodeHMsg
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun hc => (by cases hc), fun h' => absurd h' h⟩

private theorem bch_fail_finish {image : Image} {base : Word}
    (hcode : CodeAt image base bgsCheckHMsgCode)
    (hsubFail : CodeAt image (base + BitVec.ofNat 64 (4 * 35)) bchBlkFail)
    (hretFail_code : bgsCheckHMsgCode[36]? = some 0x00008067#32)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 35)) :
    ∃ t : MachineState,
      Steps image s 2 2 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = 0#64 ∧
      RegsPreserved [.x10] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hstFail := symRun_reloc bchSymFail bchIndepFail hsubFail s hpc trivial
  set s2 := bchSymFail.res.st.toState s
    (bchSymFail.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 35) - 0x1000#64))
  have hregs2 : RegsPreserved [.x10] s s2 := SymState.regsPreserved bchPresFail s _
  have hmem2 : ∀ a, s2.getMem a = s.getMem a := SymState.memEq_of_nil bchMemNilFail s _
  have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 36) := by
    simp only [s2, SymState.toState_pc, bchSymFail.res, E.eval, BinOp.eval, CmpOp.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 35)) 4#64
  have hstRet := Steps.of_ret hcode 36 hretFail_code s2 hpc2
  set t := s2.setPC (s2.getReg .x1 &&& ~~~1#64)
  refine ⟨t, Steps.of_eq (hstFail.trans hstRet) rfl rfl,
    by change s2.getReg .x1 &&& ~~~1#64 = _; rw [hregs2 .x1 (by decide)],
    by dsimp only [t]; rw [MachineState.getReg_setPC]; simp [s2, bchSymFail.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval],
    hregs2.trans (setPC_regsPreserved [] s2 _) (fun _ h => h) (by simp),
    fun a => by dsimp only [t]; rw [MachineState.getMem_setPC, hmem2]⟩

/-- Verified relocatable RV64IM specification for `bgs_check_hmsg` (`37` insns, `≤ 35` cycles, 0 writes). -/
theorem bgsCheckHMsg_spec {image : Image} {base : Word}
    (hcode : CodeAt image base bgsCheckHMsgCode)
    (ans : BitVec 256) (s : MachineState) (hpc : s.pc = base)
    (hm0 : s.getMem ADDR_DIG = hMsgW0 ans)
    (hm2 : s.getMem (ADDR_DIG + 16#64) = hMsgW2 ans)
    (hm3 : s.getMem (ADDR_DIG + 24#64) = hMsgW3 ans) :
    ∃ (k c : Nat) (t : MachineState),
      k ≤ 35 ∧ c ≤ 35 ∧
      Steps image s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (if (decodeHMsg ans).isSome then 1#64 else 0#64) ∧
      RegsPreserved bgsCheckHMsgClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hretOk_code   : bgsCheckHMsgCode[34]? = some 0x00008067#32 := rfl
  have hretFail_code : bgsCheckHMsgCode[36]? = some 0x00008067#32 := rfl
  have hsub0    : CodeAt image base bchBlk0 := by simpa [bchBlk0] using CodeAt.sub hcode 0 7 (by decide)
  have hsub1    : CodeAt image (base + BitVec.ofNat 64 (4 * 7)) bchBlk1 := CodeAt.sub hcode 7 13 (by decide)
  have hsub2    : CodeAt image (base + BitVec.ofNat 64 (4 * 20)) bchBlk2 := CodeAt.sub hcode 20 13 (by decide)
  have hsubOk   : CodeAt image (base + BitVec.ofNat 64 (4 * 33)) bchBlkOk := CodeAt.sub hcode 33 1 (by decide)
  have hsubFail : CodeAt image (base + BitVec.ofNat 64 (4 * 35)) bchBlkFail := CodeAt.sub hcode 35 1 (by decide)
  have hm0' : s.getMem 0x1240#64 = hMsgW0 ans := hm0
  have hm2' : s.getMem 0x1250#64 = hMsgW2 ans := hm2
  have hm3' : s.getMem 0x1258#64 = hMsgW3 ans := hm3
  -- 1. bchBlk0 (7 steps): check gate27 < T_GATE = 1384
  have hobl0 : bchSym0.res.obligs s := by simp [Result.obligs, bchSym0.res, Oblig.all]
  have hst0 := symRun_reloc bchSym0 bchIndep0 hsub0 s hpc hobl0
  set s1 := bchSym0.res.st.toState s (bchSym0.res.pc.eval s + (base - 0x1000#64))
  have hregs1 : RegsPreserved [.x5, .x6, .x7] s s1 := SymState.regsPreserved bchPres0 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bchMemNil0 s _
  have hult0 : BitVec.ult ((hMsgW0 ans <<< ((37#64 : Word).toNat % 64)) >>> ((37#64 : Word).toNat % 64)) 0x568#64 =
      decide ((ans.extractLsb' 0 27).toNat < T_GATE) := by
    rw [bv_ult_eq, hmsg_gate27_shift]; rfl
  by_cases hg : (ans.extractLsb' 0 27).toNat < T_GATE
  · have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 7) := by
      simp only [s1, SymState.toState_pc, bchSym0.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hm0', hult0,
        hg, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc0 base 0x1c#64
    have hs1_x5 : s1.getReg .x5 = 0x1240#64 := by simp [s1, bchSym0.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval]
    -- 2. bchBlk1 (13 steps): check W2 < BGS_LIM4
    have hobl1 : bchSym1.res.obligs s1 := by
      simp only [Result.obligs, bchSym1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, CmpOp.eval, hs1_x5]
      decide
    have hst1 := symRun_reloc bchSym1 bchIndep1 hsub1 s1 hs1_pc hobl1
    set s2 := bchSym1.res.st.toState s1
      (bchSym1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 7) - 0x1000#64))
    have hregs2 : RegsPreserved [.x5, .x6, .x7] s s2 :=
      hregs1.trans (SymState.regsPreserved bchPres1 s1 _) (fun _ h => h) (by decide)
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil bchMemNil1 s1 _ a).trans (hmem1 a)
    have hult2 : BitVec.ult (hMsgW2 ans) 0xffff023fa8920cb0#64 =
        decide ((hMsgW2 ans).toNat < BGS_LIM4) := by
      rw [bv_ult_eq, bgs_lim4_word]
    have hs1_m2 : s1.getMem (0x1240#64 + 16#64) = hMsgW2 ans := (hmem1 _).trans hm2'
    by_cases hw2 : (hMsgW2 ans).toNat < BGS_LIM4
    · have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 20) := by
        simp only [s2, SymState.toState_pc, bchSym1.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hs1_x5, hs1_m2,
          hult2, hw2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 7)) 0x34#64
        rwa [show BitVec.ofNat 64 (4 * 7) + 0x34#64 = BitVec.ofNat 64 (4 * 20) by decide] at hrel
      have hs2_x5 : s2.getReg .x5 = 0x1240#64 :=
        (SymState.regsPreserved bchPres1 s1 _ .x5 (by decide)).trans hs1_x5
      -- 3. bchBlk2 (13 steps): check W3 < BGS_LIM4
      have hobl2 : bchSym2.res.obligs s2 := by
        simp only [Result.obligs, bchSym2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, CmpOp.eval, hs2_x5]
        decide
      have hst2 := symRun_reloc bchSym2 bchIndep2 hsub2 s2 hs2_pc hobl2
      set s3 := bchSym2.res.st.toState s2
        (bchSym2.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 20) - 0x1000#64))
      have hregs3 : RegsPreserved [.x5, .x6, .x7] s s3 :=
        hregs2.trans (SymState.regsPreserved bchPres2 s2 _) (fun _ h => h) (by decide)
      have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a =>
        (SymState.memEq_of_nil bchMemNil2 s2 _ a).trans (hmem2 a)
      have hult3 : BitVec.ult (hMsgW3 ans) 0xffff023fa8920cb0#64 =
          decide ((hMsgW3 ans).toNat < BGS_LIM4) := by
        rw [bv_ult_eq, bgs_lim4_word]
      have hs2_m3 : s2.getMem (0x1240#64 + 24#64) = hMsgW3 ans := (hmem2 _).trans hm3'
      by_cases hw3 : (hMsgW3 ans).toNat < BGS_LIM4
      · have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 33) := by
          simp only [s3, SymState.toState_pc, bchSym2.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hs2_x5, hs2_m3,
            hult3, hw3, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 20)) 0x34#64
          rwa [show BitVec.ofNat 64 (4 * 20) + 0x34#64 = BitVec.ofNat 64 (4 * 33) by decide] at hrel
        have hstOk := symRun_reloc bchSymOk bchIndepOk hsubOk s3 hs3_pc trivial
        set s4 := bchSymOk.res.st.toState s3
          (bchSymOk.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 33) - 0x1000#64))
        have hregs4 : RegsPreserved bgsCheckHMsgClob s s4 :=
          hregs3.trans (SymState.regsPreserved bchPresOk s3 _) (by decide) (by decide)
        have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a =>
          (SymState.memEq_of_nil bchMemNilOk s3 _ a).trans (hmem3 a)
        have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 34) := by
          simp only [s4, SymState.toState_pc, bchSymOk.res, E.eval, BinOp.eval, CmpOp.eval]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 33)) 4#64
        have hstRet := Steps.of_ret hcode 34 hretOk_code s4 hs4_pc
        set t := s4.setPC (s4.getReg .x1 &&& ~~~1#64)
        have his : (decodeHMsg ans).isSome = true := (decodeHMsg_isSome_iff_bgs ans).mpr ⟨hg, hw2, hw3⟩
        refine ⟨35, 35, t, le_rfl, le_rfl,
          Steps.of_eq ((((hst0.trans hst1).trans hst2).trans hstOk).trans hstRet) rfl rfl,
          by change s4.getReg .x1 &&& ~~~1#64 = _; rw [hregs4 .x1 (by decide)],
          by simp [t, s4, bchSymOk.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, his],
          hregs4.trans (setPC_regsPreserved [] s4 _) (fun _ h => h) (by simp),
          fun a => by dsimp only [t]; rw [MachineState.getMem_setPC, hmem4]⟩
      · have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 35) := by
          simp only [s3, SymState.toState_pc, bchSym2.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hs2_x5, hs2_m3,
            hult3, hw3, decide_false, Bool.not_false, ↓reduceIte]
          have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 20)) 0x3c#64
          rwa [show BitVec.ofNat 64 (4 * 20) + 0x3c#64 = BitVec.ofNat 64 (4 * 35) by decide] at hrel
        obtain ⟨t, hstF, htpc, htx10, hrf, hmf⟩ := bch_fail_finish hcode hsubFail hretFail_code s3 hs3_pc
        have his : (decodeHMsg ans).isSome = false := by
          by_contra h
          have := (decodeHMsg_isSome_iff_bgs ans).mp (Bool.eq_true_of_not_eq_false h)
          exact hw3 this.2.2
        refine ⟨35, 35, t, le_rfl, le_rfl,
          Steps.of_eq (((hst0.trans hst1).trans hst2).trans hstF) rfl rfl,
          htpc.trans (congrArg (· &&& ~~~1#64) (hregs3 .x1 (by decide))),
          by simp [htx10, his],
          hregs3.trans hrf (by decide) (by decide),
          fun a => (hmf a).trans (hmem3 a)⟩
    · have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 35) := by
        simp only [s2, SymState.toState_pc, bchSym1.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hs1_x5, hs1_m2,
          hult2, hw2, decide_false, Bool.not_false, ↓reduceIte]
        have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 7)) 0x70#64
        rwa [show BitVec.ofNat 64 (4 * 7) + 0x70#64 = BitVec.ofNat 64 (4 * 35) by decide] at hrel
      obtain ⟨t, hstF, htpc, htx10, hrf, hmf⟩ := bch_fail_finish hcode hsubFail hretFail_code s2 hs2_pc
      have his : (decodeHMsg ans).isSome = false := by
        by_contra h
        have := (decodeHMsg_isSome_iff_bgs ans).mp (Bool.eq_true_of_not_eq_false h)
        exact hw2 this.2.1
      refine ⟨22, 22, t, by decide, by decide,
        Steps.of_eq ((hst0.trans hst1).trans hstF) rfl rfl,
        htpc.trans (congrArg (· &&& ~~~1#64) (hregs2 .x1 (by decide))),
        by simp [htx10, his],
        hregs2.trans hrf (by decide) (by decide),
        fun a => (hmf a).trans (hmem2 a)⟩
  · have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 35) := by
      simp only [s1, SymState.toState_pc, bchSym0.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hm0', hult0,
        hg, decide_false, Bool.not_false, ↓reduceIte]
      exact bv_reloc_pc0 base 0x8c#64
    obtain ⟨t, hstF, htpc, htx10, hrf, hmf⟩ := bch_fail_finish hcode hsubFail hretFail_code s1 hs1_pc
    have his : (decodeHMsg ans).isSome = false := by
      by_contra h
      have := (decodeHMsg_isSome_iff_bgs ans).mp (Bool.eq_true_of_not_eq_false h)
      exact hg this.1
    refine ⟨9, 9, t, by decide, by decide,
      Steps.of_eq (hst0.trans hstF) rfl rfl,
      htpc.trans (congrArg (· &&& ~~~1#64) (hregs1 .x1 (by decide))),
      by simp [htx10, his],
      hregs1.trans hrf (by decide) (by decide),
      fun a => (hmf a).trans (hmem1 a)⟩

/-! ============================================================================
    SECTION 4: `bgs_extract_ranks` (`46` insns, exact `88` steps / `142` cycles)
    ============================================================================ -/

/-- Exact set of registers clobbered by `bgs_extract_ranks`. -/
def bgsExtractRanksClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30, .x31]

/-- Memory range written by `bgs_extract_ranks`: `ADDR_RANKS[0..16)` (`[0x1330, 0x1340)`). -/
def bgsExtractRanksMem : List (Nat × Nat) := [(0x1330, 0x1340)]

private def berBlkInit0 : List (BitVec 32) := (bgsExtractRanksCode.drop 0).take 19
private def berBlkL0A   : List (BitVec 32) := (bgsExtractRanksCode.drop 19).take 3
private def berBlkL0B   : List (BitVec 32) := (bgsExtractRanksCode.drop 23).take 3
private def berBlkMid   : List (BitVec 32) := (bgsExtractRanksCode.drop 26).take 12
private def berBlkL1A   : List (BitVec 32) := (bgsExtractRanksCode.drop 38).take 3
private def berBlkL1B   : List (BitVec 32) := (bgsExtractRanksCode.drop 42).take 3

shrincs_block berSymInit0 := symRun {} berBlkInit0 0x1000#64 24
shrincs_block berSymL0A   := symRun {} berBlkL0A 0x1000#64 6
shrincs_block berSymL0B   := symRun {} berBlkL0B 0x1000#64 6
shrincs_block berSymMid   := symRun {} berBlkMid 0x1000#64 16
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

private theorem bgs_n4_word : (537061899763216#64 : Word) = BitVec.ofNat 64 BGS_N4 := rfl
private theorem bgs_n_word  : (0x12ce#64 : Word) = BitVec.ofNat 64 BGS_N := by decide

/-- Generic 4-iteration base-`BGS_N` rank extraction loop (used identically for loops 0 and 1). -/
private theorem ber_radix_loop {image : Image} {base : Word}
    (hcode : CodeAt image base bgsExtractRanksCode)
    (loopOff : Nat) (hloop : loopOff < 100) (hsh_code : bgsExtractRanksCode[loopOff + 3]? = some 0x01f59023#32)
    (hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * loopOff)) berBlkL0A)
    (hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * (loopOff + 4))) berBlkL0B)
    (idxBase v : Nat) (hv : v < BGS_N4) (hidxBase : idxBase + 4 ≤ 8) :
    ∀ (rem k : Nat) (s : MachineState),
      k + rem = 4 → 1 ≤ rem →
      s.pc = base + BitVec.ofNat 64 (4 * loopOff) →
      s.getReg .x6 = ADDR_RANKS →
      s.getReg .x7 = BitVec.ofNat 64 (v / BGS_N ^ k) →
      s.getReg .x10 = BitVec.ofNat 64 BGS_N →
      s.getReg .x29 = BitVec.ofNat 64 (idxBase + k) →
      s.getReg .x30 = BitVec.ofNat 64 (idxBase + 4) →
      ∃ t : MachineState,
        Steps image s (7 * rem) (13 * rem) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * (loopOff + 7)) ∧
        t.getReg .x29 = BitVec.ofNat 64 (idxBase + 4) ∧
        (∀ j < rem,
          (t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * (idxBase + k + j)))).toNat =
            (v / BGS_N ^ (k + j)) % BGS_N) ∧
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
    have hvk64 : v / BGS_N ^ k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hv64
    -- 1. berBlkL0A (3 steps, 6 cyc): x31 = (v / N^k) % N, x11 = ADDR_RANKS + 2*(idxBase+k)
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
    have hs1_x31 : s1.getReg .x31 = BitVec.ofNat 64 ((v / BGS_N ^ k) % BGS_N) := by
      simp only [s1, SymState.toState_getReg, berSymL0A.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hx7, hx10]
      exact rv64_remu_ofNat _ _ hvk64 bgsN_pos (by decide)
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
        (v / BGS_N ^ k) % BGS_N := by
      simp only [s2, getHalfword_setPC, hs1_x11, hs1_x31,
        show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [getHalfword_setHalfword_eq, bv_truncate16_ofNat_toNat
        (lt_trans (Nat.mod_lt _ bgsN_pos) (by decide))]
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
    -- 3. berBlkL0B (3 steps, 6 cyc): x7 := x7 / N, x29 := x29 + 1, blt x29, x30, loop
    have hstB := symRun_reloc berSymL0B berIndepL0B hsubB s2 hs2_pc trivial
    set s3 := berSymL0B.res.st.toState s2
      (berSymL0B.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * (loopOff + 4)) - 0x1000#64))
    have hregs3 : RegsPreserved [.x7, .x11, .x29, .x31] s s3 :=
      hregs2.trans (SymState.regsPreserved berPresL0B s2 _) (by decide) (by decide)
    have hmem3_eq : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil berMemNilL0B s2 _
    have hmem3_out : MemEqOutside bgsExtractRanksMem s s3 := fun a ha => (hmem3_eq a).trans (hmem2_out a ha)
    have hs2_x7 : s2.getReg .x7 = BitVec.ofNat 64 (v / BGS_N ^ k) := (hregs2 .x7 (by decide)).trans hx7
    have hs2_x10 : s2.getReg .x10 = BitVec.ofNat 64 BGS_N := (hregs2 .x10 (by decide)).trans hx10
    have hs2_x29 : s2.getReg .x29 = BitVec.ofNat 64 (idxBase + k) := (hregs2 .x29 (by decide)).trans hx29
    have hs2_x30 : s2.getReg .x30 = BitVec.ofNat 64 (idxBase + 4) := (hregs2 .x30 (by decide)).trans hx30
    have hs3_x7 : s3.getReg .x7 = BitVec.ofNat 64 (v / BGS_N ^ (k + 1)) := by
      simp only [s3, SymState.toState_getReg, berSymL0B.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs2_x7, hs2_x10]
      rw [rv64_divu_ofNat _ _ hvk64 bgsN_pos (by decide), Nat.div_div_eq_div_mul, ← pow_succ]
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

/-- Verified relocatable RV64IM specification for `bgs_extract_ranks` (`46` insns, `88` steps / `142` cyc). -/
theorem bgsExtractRanks_spec {image : Image} {base : Word}
    (hcode : CodeAt image base bgsExtractRanksCode)
    (ans : BitVec 256) (s : MachineState) (hpc : s.pc = base)
    (hm2 : s.getMem (ADDR_DIG + 16#64) = hMsgW2 ans)
    (hm3 : s.getMem (ADDR_DIG + 24#64) = hMsgW3 ans) :
    ∃ t : MachineState,
      Steps image s 88 142 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ idx : Fin BGS_R,
        (t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx.val))).toNat = (extractRank ans idx).val) ∧
      RegsPreserved bgsExtractRanksClob s t ∧
      MemEqOutside bgsExtractRanksMem s t := by
  have hsh0_code : bgsExtractRanksCode[22]? = some 0x01f59023#32 := rfl
  have hsh1_code : bgsExtractRanksCode[41]? = some 0x01f59023#32 := rfl
  have hret_code : bgsExtractRanksCode[45]? = some 0x00008067#32 := rfl
  have hsubInit0 : CodeAt image base berBlkInit0 := by simpa [berBlkInit0] using CodeAt.sub hcode 0 19 (by decide)
  have hsubL0A   : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) berBlkL0A := CodeAt.sub hcode 19 3 (by decide)
  have hsubL0B   : CodeAt image (base + BitVec.ofNat 64 (4 * 23)) berBlkL0B := CodeAt.sub hcode 23 3 (by decide)
  have hsubMid   : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) berBlkMid := CodeAt.sub hcode 26 12 (by decide)
  have hsubL1A   : CodeAt image (base + BitVec.ofNat 64 (4 * 38)) berBlkL0A := by
    rw [show berBlkL0A = berBlkL1A from rfl]; exact CodeAt.sub hcode 38 3 (by decide)
  have hsubL1B   : CodeAt image (base + BitVec.ofNat 64 (4 * 42)) berBlkL0B := by
    rw [show berBlkL0B = berBlkL1B from rfl]; exact CodeAt.sub hcode 42 3 (by decide)
  have hm2' : s.getMem 0x1250#64 = hMsgW2 ans := hm2
  have hm3' : s.getMem 0x1258#64 = hMsgW3 ans := hm3
  -- 1. berBlkInit0 (19 steps, 22 cyc)
  have hobl0 : berSymInit0.res.obligs s := by simp [Result.obligs, berSymInit0.res, Oblig.all]
  have hstInit0 := symRun_reloc berSymInit0 berIndepInit0 hsubInit0 s hpc hobl0
  set s1 := berSymInit0.res.st.toState s (berSymInit0.res.pc.eval s + (base - 0x1000#64))
  have hregs1 : RegsPreserved [.x5, .x6, .x7, .x10, .x28, .x29, .x30] s s1 :=
    SymState.regsPreserved berPresInit0 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil berMemNilInit0 s _
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 19) := by
    simp only [s1, SymState.toState_pc, berSymInit0.res, E.eval, BinOp.eval, CmpOp.eval]; exact bv_reloc_pc0 base 0x4c#64
  have hs1_x7 : s1.getReg .x7 = BitVec.ofNat 64 (((hMsgW2 ans).toNat % BGS_N4) / BGS_N ^ 0) := by
    simp only [s1, SymState.toState_getReg, berSymInit0.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hm2',
      pow_zero, Nat.div_one]
    conv_lhs => rw [show hMsgW2 ans = BitVec.ofNat 64 (hMsgW2 ans).toNat by simp, bgs_n4_word]
    exact rv64_remu_ofNat _ _ (hMsgW2 ans).isLt bgsN4_pos (by decide)
  -- 2. Loop 0 (28 steps, 52 cyc)
  obtain ⟨s2, hstL0, hs2_pc, hs2_x29, hhw0, _, hregsL0, hmemL0⟩ :=
    ber_radix_loop hcode 19 (by decide) hsh0_code hsubL0A hsubL0B 0 ((hMsgW2 ans).toNat % BGS_N4)
      (Nat.mod_lt _ bgsN4_pos) (by decide) 4 0 s1 rfl (by decide) hs1_pc
      (by simp [s1, berSymInit0.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, ADDR_RANKS])
      hs1_x7
      (by simp [s1, berSymInit0.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, bgs_n_word])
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
  -- 3. berBlkMid (12 steps, 15 cyc)
  have hoblMid : berSymMid.res.obligs s2 := by
    simp only [Result.obligs, berSymMid.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, CmpOp.eval, hs2_x5]
    decide
  have hstMid := symRun_reloc berSymMid berIndepMid hsubMid s2 hs2_pc hoblMid
  set s3 := berSymMid.res.st.toState s2
    (berSymMid.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 26) - 0x1000#64))
  have hregs3 : RegsPreserved bgsExtractRanksClob s s3 :=
    hregs2.trans (SymState.regsPreserved berPresMid s2 _) (fun _ h => h) (by decide)
  have hmem3_eq : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil berMemNilMid s2 _
  have hmem3 : MemEqOutside bgsExtractRanksMem s s3 := fun a ha => (hmem3_eq a).trans (hmem2 a ha)
  have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 38) := by
    simp only [s3, SymState.toState_pc, berSymMid.res, E.eval, BinOp.eval, CmpOp.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 26)) 0x30#64
  have hs3_x7 : s3.getReg .x7 = BitVec.ofNat 64 (((hMsgW3 ans).toNat % BGS_N4) / BGS_N ^ 0) := by
    simp only [s3, SymState.toState_getReg, berSymMid.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hs2_x5, hs2_m3,
      pow_zero, Nat.div_one]
    conv_lhs => rw [show hMsgW3 ans = BitVec.ofNat 64 (hMsgW3 ans).toNat by simp, bgs_n4_word]
    exact rv64_remu_ofNat _ _ (hMsgW3 ans).isLt bgsN4_pos (by decide)
  -- 4. Loop 1 (28 steps, 52 cyc)
  obtain ⟨s4, hstL1, hs4_pc, _, hhw1, hprev1, hregsL1, hmemL1⟩ :=
    ber_radix_loop hcode 38 (by decide) hsh1_code hsubL1A hsubL1B 4 ((hMsgW3 ans).toNat % BGS_N4)
      (Nat.mod_lt _ bgsN4_pos) (by decide) 4 0 s3 rfl (by decide) hs3_pc
      ((SymState.regsPreserved berPresMid s2 _ .x6 (by decide)).trans
        ((hregsL0 .x6 (by decide)).trans (by simp [s1, berSymInit0.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, ADDR_RANKS])))
      hs3_x7
      ((SymState.regsPreserved berPresMid s2 _ .x10 (by decide)).trans
        ((hregsL0 .x10 (by decide)).trans (by simp [s1, berSymInit0.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, bgs_n_word])))
      ((SymState.regsPreserved berPresMid s2 _ .x29 (by decide)).trans hs2_x29)
      (by simp [s3, berSymMid.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
  have hregs4 : RegsPreserved bgsExtractRanksClob s s4 :=
    hregs3.trans hregsL1 (fun _ h => h) (by decide)
  have hmem4 : MemEqOutside bgsExtractRanksMem s s4 := hmem3.trans hmemL1
  -- 5. ret (1 step, 1 cyc)
  have hstRet := Steps.of_ret hcode 45 hret_code s4 hs4_pc
  set t := s4.setPC (s4.getReg .x1 &&& ~~~1#64)
  refine ⟨t, Steps.of_eq ((((hstInit0.trans hstL0).trans hstMid).trans hstL1).trans hstRet) rfl rfl,
    by change s4.getReg .x1 &&& ~~~1#64 = _; rw [hregs4 .x1 (by decide)],
    ?_,
    hregs4.trans (setPC_regsPreserved [] s4 _) (fun _ h => h) (by simp),
    hmem4.trans (setPC_memEqOutside bgsExtractRanksMem s4 _)⟩
  intro idx
  have hidx8 : idx.val < 8 := idx.isLt
  simp only [t, getHalfword_setPC]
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

/-! ============================================================================
    SECTION 5: `decode_wots` (`41` insns, unified for all 4 layers `l < D_LAYERS`)
    ============================================================================ -/

/-- Exact set of registers clobbered by `decode_wots`. -/
def decodeWotsClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x28, .x29, .x30, .x31]

/-- Memory range written by `decode_wots`: `ADDR_DIGITS[0..23)` inside `[0x1300, 0x1318)`. -/
def decodeWotsMem : List (Nat × Nat) := [(0x1300, 0x1318)]

private def dwBlkTop0  : List (BitVec 32) := (decodeWotsCode.drop 0).take 10
private def dwBlkTop1  : List (BitVec 32) := (decodeWotsCode.drop 10).take 2
private def dwBlkInit  : List (BitVec 32) := (decodeWotsCode.drop 12).take 8
private def dwBlkL0A   : List (BitVec 32) := (decodeWotsCode.drop 20).take 3
private def dwBlkL0B   : List (BitVec 32) := (decodeWotsCode.drop 24).take 3
private def dwBlkMid   : List (BitVec 32) := (decodeWotsCode.drop 27).take 2
private def dwBlkL1A   : List (BitVec 32) := (decodeWotsCode.drop 29).take 3
private def dwBlkL1B   : List (BitVec 32) := (decodeWotsCode.drop 33).take 3
private def dwBlkCheck : List (BitVec 32) := (decodeWotsCode.drop 36).take 1
private def dwBlkOk    : List (BitVec 32) := (decodeWotsCode.drop 37).take 1
private def dwBlkFail  : List (BitVec 32) := (decodeWotsCode.drop 39).take 1

shrincs_block dwSymTop0  := symRun {} dwBlkTop0 0x1000#64 14
shrincs_block dwSymTop1  := symRun {} dwBlkTop1 0x1000#64 4
shrincs_block dwSymInit  := symRun {} dwBlkInit 0x1000#64 12
shrincs_block dwSymL0A   := symRun {} dwBlkL0A 0x1000#64 6
shrincs_block dwSymL0B   := symRun {} dwBlkL0B 0x1000#64 6
shrincs_block dwSymMid   := symRun {} dwBlkMid 0x1000#64 4
shrincs_block dwSymL1A   := symRun {} dwBlkL1A 0x1000#64 6
shrincs_block dwSymL1B   := symRun {} dwBlkL1B 0x1000#64 6
shrincs_block dwSymCheck := symRun {} dwBlkCheck 0x1000#64 4
shrincs_block dwSymOk    := symRun {} dwBlkOk 0x1000#64 4
shrincs_block dwSymFail  := symRun {} dwBlkFail 0x1000#64 4

private theorem dwIndepTop0  : allPcIndep dwBlkTop0 = true := rfl
private theorem dwIndepTop1  : allPcIndep dwBlkTop1 = true := rfl
private theorem dwIndepInit  : allPcIndep dwBlkInit = true := rfl
private theorem dwIndepL0A   : allPcIndep dwBlkL0A = true := rfl
private theorem dwIndepL0B   : allPcIndep dwBlkL0B = true := rfl
private theorem dwIndepMid   : allPcIndep dwBlkMid = true := rfl
private theorem dwIndepL1A   : allPcIndep dwBlkL1A = true := rfl
private theorem dwIndepL1B   : allPcIndep dwBlkL1B = true := rfl
private theorem dwIndepCheck : allPcIndep dwBlkCheck = true := rfl
private theorem dwIndepOk    : allPcIndep dwBlkOk = true := rfl
private theorem dwIndepFail  : allPcIndep dwBlkFail = true := rfl

private theorem dwPresTop0  : regFilePreserved [.x5, .x6, .x7, .x28, .x29] dwSymTop0.res.st.regs = true := rfl
private theorem dwPresTop1  : regFilePreserved [.x29] dwSymTop1.res.st.regs = true := rfl
private theorem dwPresInit  : regFilePreserved [.x6, .x10, .x11, .x12, .x13, .x29, .x30] dwSymInit.res.st.regs = true := rfl
private theorem dwPresL0A   : regFilePreserved [.x14, .x29, .x31] dwSymL0A.res.st.regs = true := rfl
private theorem dwPresL0B   : regFilePreserved [.x7, .x30] dwSymL0B.res.st.regs = true := rfl
private theorem dwPresMid   : regFilePreserved [.x6, .x30] dwSymMid.res.st.regs = true := rfl
private theorem dwPresL1A   : regFilePreserved [.x14, .x29, .x31] dwSymL1A.res.st.regs = true := rfl
private theorem dwPresL1B   : regFilePreserved [.x28, .x30] dwSymL1B.res.st.regs = true := rfl
private theorem dwPresCheck : regFilePreserved [] dwSymCheck.res.st.regs = true := rfl
private theorem dwPresOk    : regFilePreserved [.x10] dwSymOk.res.st.regs = true := rfl
private theorem dwPresFail  : regFilePreserved [.x10] dwSymFail.res.st.regs = true := rfl

private theorem dwMemNilTop0  : dwSymTop0.res.st.mem = [] := rfl
private theorem dwMemNilTop1  : dwSymTop1.res.st.mem = [] := rfl
private theorem dwMemNilInit  : dwSymInit.res.st.mem = [] := rfl
private theorem dwMemNilL0A   : dwSymL0A.res.st.mem = [] := rfl
private theorem dwMemNilL0B   : dwSymL0B.res.st.mem = [] := rfl
private theorem dwMemNilMid   : dwSymMid.res.st.mem = [] := rfl
private theorem dwMemNilL1A   : dwSymL1A.res.st.mem = [] := rfl
private theorem dwMemNilL1B   : dwSymL1B.res.st.mem = [] := rfl
private theorem dwMemNilCheck : dwSymCheck.res.st.mem = [] := rfl
private theorem dwMemNilOk    : dwSymOk.res.st.mem = [] := rfl
private theorem dwMemNilFail  : dwSymFail.res.st.mem = [] := rfl

private theorem decode_sb_x14_x31_0 : decodeInstruction 0x01f70023#32 = some (.base (.SB .x14 .x31 0#12)) := rfl

private theorem setByte_digits_wotsMem (s : MachineState) {n : Nat} (hn : n < 24) (b : BitVec 8) :
    MemEqOutside decodeWotsMem s (s.setByte (ADDR_DIGITS + BitVec.ofNat 64 n) b) := by
  apply setByte_memEqOutside
  intro addr haddr heq
  have h1 := haddr (0x1300, 0x1318) (by simp [decodeWotsMem])
  rw [heq, alignToDword_toNat, show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega)] at h1
  omega

private theorem htL0_pos (l : Nat) : 1 ≤ htL0 l := by
  match l with | 0 | 1 | 2 => decide | _ + 3 => simp [htL0, htL]

private theorem htL1_pos (l : Nat) : 1 ≤ htL1 l := by
  match l with | 0 | 1 | 2 => decide | _ + 3 => simp [htL1, htL]

private theorem htL0_le_12 (l : Nat) : htL0 l ≤ 12 := by
  match l with | 0 | 1 | 2 => decide | _ + 3 => simp [htL0, htL]

private theorem htL1_le_11 (l : Nat) : htL1 l ≤ 11 := by
  match l with | 0 | 1 | 2 => decide | _ + 3 => simp [htL1, htL]

private theorem htV_lt_2p64 (l : Nat) : htV l < 2 ^ 64 := by
  match l with | 0 | 1 | 2 => decide | _ + 3 => simp [htV]

private theorem wots_cap0_lt (l : Nat) : htW l ^ htL0 l < 2 ^ 64 := by
  match l with | 0 | 1 | 2 => simp only [htW, htL0, htL]; norm_num | _ + 3 => simp only [htW, htL0, htL]; norm_num

private theorem wots_cap1_lt (l : Nat) : htW l ^ htL1 l < 2 ^ 64 := by
  match l with | 0 | 1 | 2 => simp only [htW, htL1, htL]; norm_num | _ + 3 => simp only [htW, htL1, htL]; norm_num

private theorem sum_fin_split (n a b : Nat) (hab : a + b ≤ n) (f : Nat → Nat)
    (h0 : ∀ k, a + b ≤ k → f k = 0) :
    (∑ i : Fin n, f i.val) = (∑ j ∈ Finset.range a, f j) + (∑ j ∈ Finset.range b, f (a + j)) := by
  rw [Fin.sum_univ_eq_sum_range f n, show n = (a + b) + (n - (a + b)) by omega,
      Finset.sum_range_add, Finset.sum_range_add]
  have htail : (∑ x ∈ Finset.range (n - (a + b)), f (a + b + x)) = 0 :=
    Finset.sum_eq_zero fun x _ => h0 _ (by omega)
  rw [htail, Nat.add_zero]

private theorem wotsSum_extract_split (l : Nat) (ans : BitVec 256) :
    wotsSum (extractWotsDigit l ans) =
      (∑ j ∈ Finset.range (htL0 l), ((ans.extractLsb' 0 64).toNat / htW l ^ j) % htW l) +
      (∑ j ∈ Finset.range (htL1 l), ((ans.extractLsb' 64 64).toNat / htW l ^ j) % htW l) := by
  have hL := htL_eq_l0_add_l1 l
  have hL23 := htL_le_23 l
  have hstep1 : wotsSum (extractWotsDigit l ans) = ∑ i : Fin 23, wotsDigitNat l ans i.val := by
    unfold wotsSum
    exact congrArg (Finset.sum Finset.univ) (funext fun _ => rfl)
  rw [hstep1, sum_fin_split 23 (htL0 l) (htL1 l) (by omega) (wotsDigitNat l ans) (fun k hk => by
    unfold wotsDigitNat; rw [if_neg (by omega), if_neg (by omega)])]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl; intro j hj
    have hj' : j < htL0 l := Finset.mem_range.mp hj
    unfold wotsDigitNat; rw [if_pos hj']
  · apply Finset.sum_congr rfl; intro j hj
    have hj' : j < htL1 l := Finset.mem_range.mp hj
    unfold wotsDigitNat
    rw [if_neg (by omega), if_pos (by omega), show htL0 l + j - htL0 l = j by omega]

private theorem wotsSum_lt_2p64 (v : WotsDigits) : wotsSum v < 2 ^ 64 := by
  have hle : wotsSum v ≤ ∑ _i : Fin 23, 80 :=
    Finset.sum_le_sum fun i _ => le_of_lt (v i).isLt
  simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul] at hle
  omega

private theorem dw_fail_finish {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWotsCode)
    (hsubFail : CodeAt image (base + BitVec.ofNat 64 (4 * 39)) dwBlkFail)
    (hretFail_code : decodeWotsCode[40]? = some 0x00008067#32)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 39)) :
    ∃ t : MachineState,
      Steps image s 2 2 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = 0#64 ∧
      RegsPreserved [.x10] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hstFail := symRun_reloc dwSymFail dwIndepFail hsubFail s hpc trivial
  set s2 := dwSymFail.res.st.toState s
    (dwSymFail.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 39) - 0x1000#64))
  have hregs2 : RegsPreserved [.x10] s s2 := SymState.regsPreserved dwPresFail s _
  have hmem2 : ∀ a, s2.getMem a = s.getMem a := SymState.memEq_of_nil dwMemNilFail s _
  have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 40) := by
    simp only [s2, SymState.toState_pc, dwSymFail.res, E.eval, BinOp.eval, CmpOp.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 39)) 4#64
  have hstRet := Steps.of_ret hcode 40 hretFail_code s2 hpc2
  set t := s2.setPC (s2.getReg .x1 &&& ~~~1#64)
  refine ⟨t, Steps.of_eq (hstFail.trans hstRet) rfl rfl,
    by change s2.getReg .x1 &&& ~~~1#64 = _; rw [hregs2 .x1 (by decide)],
    by dsimp only [t]; rw [MachineState.getReg_setPC]; simp [s2, dwSymFail.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval],
    hregs2.trans (setPC_regsPreserved [] s2 _) (fun _ h => h) (by simp),
    fun a => by dsimp only [t]; rw [MachineState.getMem_setPC, hmem2]⟩

/-- Loop 0 of `decode_wots` (`words 20..26`, exits at `word 27`), unpacking `htL0 l` base-`w` digits from `x7`. -/
private theorem dw_loop0_spec {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWotsCode)
    (hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 20)) dwBlkL0A)
    (hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 24)) dwBlkL0B)
    (hsb_code : decodeWotsCode[23]? = some 0x01f70023#32)
    (w L0 : Nat) (hw0 : 0 < w) (hw80 : w ≤ 80) (hL0 : L0 ≤ 12) (w0 : Word) :
    ∀ (rem k acc : Nat) (s : MachineState),
      k + rem = L0 → 1 ≤ rem →
      s.pc = base + BitVec.ofNat 64 (4 * 20) →
      s.getReg .x6 = ADDR_DIGITS →
      s.getReg .x7 = BitVec.ofNat 64 (w0.toNat / w ^ k) →
      s.getReg .x10 = BitVec.ofNat 64 w →
      s.getReg .x11 = BitVec.ofNat 64 L0 →
      s.getReg .x29 = BitVec.ofNat 64 acc →
      s.getReg .x30 = BitVec.ofNat 64 k →
      ∃ t : MachineState,
        Steps image s (7 * rem) (13 * rem) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 27) ∧
        t.getReg .x29 = BitVec.ofNat 64 (acc + ∑ j ∈ Finset.range rem, (w0.toNat / w ^ (k + j)) % w) ∧
        (∀ j < rem, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 (k + j))).toNat = (w0.toNat / w ^ (k + j)) % w) ∧
        (∀ idx < k, t.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) =
          s.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx)) ∧
        RegsPreserved [.x7, .x14, .x29, .x30, .x31] s t ∧
        MemEqOutside decodeWotsMem s t := by
  intro rem
  induction rem with
  | zero => intro k acc s _ hpos; omega
  | succ rem ih =>
    intro k acc s hkr _ hpc hx6 hx7 hx10 hx11 hx29 hx30
    have hwk64 : w0.toNat / w ^ k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) w0.isLt
    set d := (w0.toNat / w ^ k) % w
    have hd_lt : d < 256 := lt_of_lt_of_le (Nat.mod_lt _ hw0) (by omega)
    -- 1. dwBlkL0A (3 steps, 6 cyc)
    have hstA := symRun_reloc dwSymL0A dwIndepL0A hsubA s hpc trivial
    set s1 := dwSymL0A.res.st.toState s
      (dwSymL0A.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 20) - 0x1000#64))
    have hregs1 : RegsPreserved [.x14, .x29, .x31] s s1 := SymState.regsPreserved dwPresL0A s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil dwMemNilL0A s _
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 23) := by
      simp only [s1, SymState.toState_pc, dwSymL0A.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 20)) 0xc#64
    have hrem_bv : rv64_remu (BitVec.ofNat 64 (w0.toNat / w ^ k)) (BitVec.ofNat 64 w) = BitVec.ofNat 64 d :=
      rv64_remu_ofNat _ _ hwk64 hw0 (by omega)
    have hs1_x31 : s1.getReg .x31 = BitVec.ofNat 64 d := by
      simp only [s1, SymState.toState_getReg, dwSymL0A.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hx7, hx10, hrem_bv]
    have hs1_x29 : s1.getReg .x29 = BitVec.ofNat 64 (acc + d) := by
      simp only [s1, SymState.toState_getReg, dwSymL0A.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hx7, hx10, hx29, hrem_bv, bv_ofNat_add]
    have hs1_x14 : s1.getReg .x14 = ADDR_DIGITS + BitVec.ofNat 64 k := by
      simp only [s1, SymState.toState_getReg, dwSymL0A.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hx6, hx30]
    -- 2. sb x31, 0(x14) (1 step, 1 cyc)
    have hfetch_sb : fetch image s1 = some (.base (.SB .x14 .x31 0#12)) := by
      rw [CodeAt.fetch_at hcode 23 0x01f70023#32 hsb_code s1 hs1_pc, decode_sb_x14_x31_0]
    have hvalid_sb : accessValid (s1.getReg .x14 + signExtend12 0#12) 1 = true := by
      rw [hs1_x14, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact accessValid_digits_byte (by omega)
    have hstSb := Steps.of_sb hfetch_sb hvalid_sb
    set s2 := (s1.setByte (s1.getReg .x14 + signExtend12 0#12) ((s1.getReg .x31).truncate 8)).setPC
      (s1.pc + 4#64)
    have hregs2 : RegsPreserved [.x14, .x29, .x31] s s2 :=
      hregs1.trans ((setByte_regsPreserved [] s1 _ _).trans (setPC_regsPreserved [] _ _)
        (fun _ h => h) (by simp)) (fun _ h => h) (by simp)
    have hmem2_out : MemEqOutside decodeWotsMem s s2 := fun a ha => by
      have h1 := setByte_digits_wotsMem s1 (n := k) (by omega) ((s1.getReg .x31).truncate 8) a ha
      simp only [s2, MachineState.getMem_setPC, hs1_x14, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact h1.trans (hmem1 a)
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 24) := by
      simp only [s2, pc_setPC, hs1_pc]
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
    have hs2_byte_eq : (s2.getByte (ADDR_DIGITS + BitVec.ofNat 64 k)).toNat = d := by
      simp only [s2, getByte_setPC, hs1_x14, hs1_x31,
        show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [getByte_setByte_eq, bv_truncate8_ofNat_toNat hd_lt]
    have hs2_byte_ne : ∀ idx < 24, idx ≠ k →
        s2.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) := by
      intro idx hidx hne
      simp only [s2, getByte_setPC, hs1_x14, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [getByte_setByte_ne _ _ _ _ (digits_addr_ne hidx (by omega) hne)]
      unfold MachineState.getByte; rw [hmem1]
    -- 3. dwBlkL0B (3 steps, 6 cyc)
    have hstB := symRun_reloc dwSymL0B dwIndepL0B hsubB s2 hs2_pc trivial
    set s3 := dwSymL0B.res.st.toState s2
      (dwSymL0B.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 24) - 0x1000#64))
    have hregs3 : RegsPreserved [.x7, .x14, .x29, .x30, .x31] s s3 :=
      hregs2.trans (SymState.regsPreserved dwPresL0B s2 _) (by decide) (by decide)
    have hmem3_eq : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil dwMemNilL0B s2 _
    have hmem3_out : MemEqOutside decodeWotsMem s s3 := fun a ha => (hmem3_eq a).trans (hmem2_out a ha)
    have hs2_x7 : s2.getReg .x7 = BitVec.ofNat 64 (w0.toNat / w ^ k) := (hregs2 .x7 (by decide)).trans hx7
    have hs2_x10 : s2.getReg .x10 = BitVec.ofNat 64 w := (hregs2 .x10 (by decide)).trans hx10
    have hs2_x11 : s2.getReg .x11 = BitVec.ofNat 64 L0 := (hregs2 .x11 (by decide)).trans hx11
    have hs2_x30 : s2.getReg .x30 = BitVec.ofNat 64 k := (hregs2 .x30 (by decide)).trans hx30
    have hs3_x7 : s3.getReg .x7 = BitVec.ofNat 64 (w0.toNat / w ^ (k + 1)) := by
      simp only [s3, SymState.toState_getReg, dwSymL0B.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs2_x7, hs2_x10]
      rw [rv64_divu_ofNat _ _ hwk64 hw0 (by omega), Nat.div_div_eq_div_mul, ← pow_succ]
    have hk_add : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
    have hs3_x30 : s3.getReg .x30 = BitVec.ofNat 64 (k + 1) := by
      simp only [s3, SymState.toState_getReg, dwSymL0B.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs2_x30, hk_add]
    have hs3_x29 : s3.getReg .x29 = BitVec.ofNat 64 (acc + d) :=
      (SymState.regsPreserved dwPresL0B s2 _ .x29 (by decide)).trans
        (((setByte_regsPreserved [] s1 _ _).trans (setPC_regsPreserved [] _ _)
            (fun _ h => h) (by simp) .x29 (by decide)).trans hs1_x29)
    have hbr : BitVec.slt (BitVec.ofNat 64 (k + 1)) (BitVec.ofNat 64 L0) = decide (k + 1 < L0) :=
      bv_ofNat_slt (by omega) (by omega)
    have hsum_split :
        acc + (∑ j ∈ Finset.range (rem + 1), (w0.toNat / w ^ (k + j)) % w) =
        (acc + d) + ∑ j ∈ Finset.range rem, (w0.toNat / w ^ (k + 1 + j)) % w := by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      have hsh : (∑ j ∈ Finset.range rem, (w0.toNat / w ^ (k + (j + 1))) % w) =
          ∑ j ∈ Finset.range rem, (w0.toNat / w ^ (k + 1 + j)) % w :=
        Finset.sum_congr rfl fun j _ => by rw [show k + (j + 1) = k + 1 + j by omega]
      rw [hsh]; omega
    cases rem with
    | zero =>
      have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 27) := by
        simp only [s3, SymState.toState_pc, dwSymL0B.res, E.eval, BinOp.eval, CmpOp.eval, hs2_x30, hs2_x11, hk_add, hbr,
          show ¬ (k + 1 < L0) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 24)) 0xc#64
      refine ⟨s3, Steps.of_eq ((hstA.trans hstSb).trans hstB) rfl rfl, hs3_pc,
        by rw [hsum_split]; simp [hs3_x29], ?_, ?_, hregs3, hmem3_out⟩
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0; simp only [Nat.add_zero]
        have hget : s3.getByte (ADDR_DIGITS + BitVec.ofNat 64 k) = s2.getByte (ADDR_DIGITS + BitVec.ofNat 64 k) := by
          unfold MachineState.getByte; rw [hmem3_eq]
        rw [hget]; exact hs2_byte_eq
      · intro idx hidx
        have hget : s3.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) = s2.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) := by
          unfold MachineState.getByte; rw [hmem3_eq]
        rw [hget]; exact hs2_byte_ne idx (by omega) (by omega)
    | succ rem' =>
      have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 20) := by
        simp only [s3, SymState.toState_pc, dwSymL0B.res, E.eval, BinOp.eval, CmpOp.eval, hs2_x30, hs2_x11, hk_add, hbr,
          show k + 1 < L0 by omega, decide_true, ↓reduceIte]
        simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 24)) 0xfffffffffffffff0#64
      obtain ⟨t, hstTail, htpc, htx29, htbytes, htprev, hrtail, hmtail⟩ :=
        ih (k + 1) (acc + d) s3 (by omega) (by omega) hs3_pc
          ((hregs3 .x6 (by decide)).trans hx6) hs3_x7
          ((hregs3 .x10 (by decide)).trans hx10) ((hregs3 .x11 (by decide)).trans hx11)
          hs3_x29 hs3_x30
      refine ⟨t, Steps.of_eq (((hstA.trans hstSb).trans hstB).trans hstTail) (by simp only [dwSymL0A.res, dwSymL0B.res]; try omega) (by simp only [dwSymL0A.res, dwSymL0B.res]; try omega),
        htpc, by rw [hsum_split]; exact htx29, ?_, ?_,
        hregs3.trans hrtail (fun _ h => h) (fun _ h => h), hmem3_out.trans hmtail⟩
      · intro j hj
        cases j with
        | zero =>
          simp only [Nat.add_zero]
          rw [htprev k (by omega)]
          unfold MachineState.getByte; rw [hmem3_eq]; exact hs2_byte_eq
        | succ j' =>
          have h1 := htbytes j' (by omega)
          rwa [show k + 1 + j' = k + (j' + 1) by omega] at h1
      · intro idx hidx
        rw [htprev idx (by omega)]
        unfold MachineState.getByte; rw [hmem3_eq]
        exact hs2_byte_ne idx (by omega) (by omega)

/-- Loop 1 of `decode_wots` (`words 29..35`, exits at `word 36`), unpacking `htL1 l` base-`w` digits from `x28`. -/
private theorem dw_loop1_spec {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWotsCode)
    (hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 29)) dwBlkL1A)
    (hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 33)) dwBlkL1B)
    (hsb_code : decodeWotsCode[32]? = some 0x01f70023#32)
    (w L0 L1 : Nat) (hw0 : 0 < w) (hw80 : w ≤ 80) (hL01 : L0 + L1 ≤ 23) (w1 : Word) :
    ∀ (rem k acc : Nat) (s : MachineState),
      k + rem = L1 → 1 ≤ rem →
      s.pc = base + BitVec.ofNat 64 (4 * 29) →
      s.getReg .x6 = ADDR_DIGITS + BitVec.ofNat 64 L0 →
      s.getReg .x28 = BitVec.ofNat 64 (w1.toNat / w ^ k) →
      s.getReg .x10 = BitVec.ofNat 64 w →
      s.getReg .x12 = BitVec.ofNat 64 L1 →
      s.getReg .x29 = BitVec.ofNat 64 acc →
      s.getReg .x30 = BitVec.ofNat 64 k →
      ∃ t : MachineState,
        Steps image s (7 * rem) (13 * rem) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 36) ∧
        t.getReg .x29 = BitVec.ofNat 64 (acc + ∑ j ∈ Finset.range rem, (w1.toNat / w ^ (k + j)) % w) ∧
        (∀ j < rem, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 (L0 + k + j))).toNat =
          (w1.toNat / w ^ (k + j)) % w) ∧
        (∀ idx < L0 + k, t.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) =
          s.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx)) ∧
        RegsPreserved [.x14, .x28, .x29, .x30, .x31] s t ∧
        MemEqOutside decodeWotsMem s t := by
  intro rem
  induction rem with
  | zero => intro k acc s _ hpos; omega
  | succ rem ih =>
    intro k acc s hkr _ hpc hx6 hx28 hx10 hx12 hx29 hx30
    have hwk64 : w1.toNat / w ^ k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) w1.isLt
    set d := (w1.toNat / w ^ k) % w
    have hd_lt : d < 256 := lt_of_lt_of_le (Nat.mod_lt _ hw0) (by omega)
    -- 1. dwBlkL1A (3 steps, 6 cyc)
    have hstA := symRun_reloc dwSymL1A dwIndepL1A hsubA s hpc trivial
    set s1 := dwSymL1A.res.st.toState s
      (dwSymL1A.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 29) - 0x1000#64))
    have hregs1 : RegsPreserved [.x14, .x29, .x31] s s1 := SymState.regsPreserved dwPresL1A s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil dwMemNilL1A s _
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 32) := by
      simp only [s1, SymState.toState_pc, dwSymL1A.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 29)) 0xc#64
    have hrem_bv : rv64_remu (BitVec.ofNat 64 (w1.toNat / w ^ k)) (BitVec.ofNat 64 w) = BitVec.ofNat 64 d :=
      rv64_remu_ofNat _ _ hwk64 hw0 (by omega)
    have hs1_x31 : s1.getReg .x31 = BitVec.ofNat 64 d := by
      simp only [s1, SymState.toState_getReg, dwSymL1A.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hx28, hx10, hrem_bv]
    have hs1_x29 : s1.getReg .x29 = BitVec.ofNat 64 (acc + d) := by
      simp only [s1, SymState.toState_getReg, dwSymL1A.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hx28, hx10, hx29, hrem_bv, bv_ofNat_add]
    have hs1_x14 : s1.getReg .x14 = ADDR_DIGITS + BitVec.ofNat 64 (L0 + k) := by
      simp only [s1, SymState.toState_getReg, dwSymL1A.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hx6, hx30,
        BitVec.add_assoc, bv_ofNat_add]
    -- 2. sb x31, 0(x14) (1 step, 1 cyc)
    have hfetch_sb : fetch image s1 = some (.base (.SB .x14 .x31 0#12)) := by
      rw [CodeAt.fetch_at hcode 32 0x01f70023#32 hsb_code s1 hs1_pc, decode_sb_x14_x31_0]
    have hvalid_sb : accessValid (s1.getReg .x14 + signExtend12 0#12) 1 = true := by
      rw [hs1_x14, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact accessValid_digits_byte (by omega)
    have hstSb := Steps.of_sb hfetch_sb hvalid_sb
    set s2 := (s1.setByte (s1.getReg .x14 + signExtend12 0#12) ((s1.getReg .x31).truncate 8)).setPC
      (s1.pc + 4#64)
    have hregs2 : RegsPreserved [.x14, .x29, .x31] s s2 :=
      hregs1.trans ((setByte_regsPreserved [] s1 _ _).trans (setPC_regsPreserved [] _ _)
        (fun _ h => h) (by simp)) (fun _ h => h) (by simp)
    have hmem2_out : MemEqOutside decodeWotsMem s s2 := fun a ha => by
      have h1 := setByte_digits_wotsMem s1 (n := L0 + k) (by omega) ((s1.getReg .x31).truncate 8) a ha
      simp only [s2, MachineState.getMem_setPC, hs1_x14, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact h1.trans (hmem1 a)
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 33) := by
      simp only [s2, pc_setPC, hs1_pc]
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
    have hs2_byte_eq : (s2.getByte (ADDR_DIGITS + BitVec.ofNat 64 (L0 + k))).toNat = d := by
      simp only [s2, getByte_setPC, hs1_x14, hs1_x31,
        show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [getByte_setByte_eq, bv_truncate8_ofNat_toNat hd_lt]
    have hs2_byte_ne : ∀ idx < 24, idx ≠ L0 + k →
        s2.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) := by
      intro idx hidx hne
      simp only [s2, getByte_setPC, hs1_x14, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [getByte_setByte_ne _ _ _ _ (digits_addr_ne hidx (by omega) hne)]
      unfold MachineState.getByte; rw [hmem1]
    -- 3. dwBlkL1B (3 steps, 6 cyc)
    have hstB := symRun_reloc dwSymL1B dwIndepL1B hsubB s2 hs2_pc trivial
    set s3 := dwSymL1B.res.st.toState s2
      (dwSymL1B.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 33) - 0x1000#64))
    have hregs3 : RegsPreserved [.x14, .x28, .x29, .x30, .x31] s s3 :=
      hregs2.trans (SymState.regsPreserved dwPresL1B s2 _) (by decide) (by decide)
    have hmem3_eq : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil dwMemNilL1B s2 _
    have hmem3_out : MemEqOutside decodeWotsMem s s3 := fun a ha => (hmem3_eq a).trans (hmem2_out a ha)
    have hs2_x28 : s2.getReg .x28 = BitVec.ofNat 64 (w1.toNat / w ^ k) := (hregs2 .x28 (by decide)).trans hx28
    have hs2_x10 : s2.getReg .x10 = BitVec.ofNat 64 w := (hregs2 .x10 (by decide)).trans hx10
    have hs2_x12 : s2.getReg .x12 = BitVec.ofNat 64 L1 := (hregs2 .x12 (by decide)).trans hx12
    have hs2_x30 : s2.getReg .x30 = BitVec.ofNat 64 k := (hregs2 .x30 (by decide)).trans hx30
    have hs3_x28 : s3.getReg .x28 = BitVec.ofNat 64 (w1.toNat / w ^ (k + 1)) := by
      simp only [s3, SymState.toState_getReg, dwSymL1B.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs2_x28, hs2_x10]
      rw [rv64_divu_ofNat _ _ hwk64 hw0 (by omega), Nat.div_div_eq_div_mul, ← pow_succ]
    have hk_add : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
    have hs3_x30 : s3.getReg .x30 = BitVec.ofNat 64 (k + 1) := by
      simp only [s3, SymState.toState_getReg, dwSymL1B.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs2_x30, hk_add]
    have hs3_x29 : s3.getReg .x29 = BitVec.ofNat 64 (acc + d) :=
      (SymState.regsPreserved dwPresL1B s2 _ .x29 (by decide)).trans
        (((setByte_regsPreserved [] s1 _ _).trans (setPC_regsPreserved [] _ _)
            (fun _ h => h) (by simp) .x29 (by decide)).trans hs1_x29)
    have hbr : BitVec.slt (BitVec.ofNat 64 (k + 1)) (BitVec.ofNat 64 L1) = decide (k + 1 < L1) :=
      bv_ofNat_slt (by omega) (by omega)
    have hsum_split :
        acc + (∑ j ∈ Finset.range (rem + 1), (w1.toNat / w ^ (k + j)) % w) =
        (acc + d) + ∑ j ∈ Finset.range rem, (w1.toNat / w ^ (k + 1 + j)) % w := by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      have hsh : (∑ j ∈ Finset.range rem, (w1.toNat / w ^ (k + (j + 1))) % w) =
          ∑ j ∈ Finset.range rem, (w1.toNat / w ^ (k + 1 + j)) % w :=
        Finset.sum_congr rfl fun j _ => by rw [show k + (j + 1) = k + 1 + j by omega]
      rw [hsh]; omega
    cases rem with
    | zero =>
      have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 36) := by
        simp only [s3, SymState.toState_pc, dwSymL1B.res, E.eval, BinOp.eval, CmpOp.eval, hs2_x30, hs2_x12, hk_add, hbr,
          show ¬ (k + 1 < L1) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 33)) 0xc#64
      refine ⟨s3, Steps.of_eq ((hstA.trans hstSb).trans hstB) rfl rfl, hs3_pc,
        by rw [hsum_split]; simp [hs3_x29], ?_, ?_, hregs3, hmem3_out⟩
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0; simp only [Nat.add_zero]
        have hget : s3.getByte (ADDR_DIGITS + BitVec.ofNat 64 (L0 + k)) = s2.getByte (ADDR_DIGITS + BitVec.ofNat 64 (L0 + k)) := by
          unfold MachineState.getByte; rw [hmem3_eq]
        rw [hget]; exact hs2_byte_eq
      · intro idx hidx
        have hget : s3.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) = s2.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) := by
          unfold MachineState.getByte; rw [hmem3_eq]
        rw [hget]; exact hs2_byte_ne idx (by omega) (by omega)
    | succ rem' =>
      have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 29) := by
        simp only [s3, SymState.toState_pc, dwSymL1B.res, E.eval, BinOp.eval, CmpOp.eval, hs2_x30, hs2_x12, hk_add, hbr,
          show k + 1 < L1 by omega, decide_true, ↓reduceIte]
        simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 33)) 0xfffffffffffffff0#64
      obtain ⟨t, hstTail, htpc, htx29, htbytes, htprev, hrtail, hmtail⟩ :=
        ih (k + 1) (acc + d) s3 (by omega) (by omega) hs3_pc
          ((hregs3 .x6 (by decide)).trans hx6) hs3_x28
          ((hregs3 .x10 (by decide)).trans hx10) ((hregs3 .x12 (by decide)).trans hx12)
          hs3_x29 hs3_x30
      refine ⟨t, Steps.of_eq (((hstA.trans hstSb).trans hstB).trans hstTail) (by simp only [dwSymL1A.res, dwSymL1B.res]; try omega) (by simp only [dwSymL1A.res, dwSymL1B.res]; try omega),
        htpc, by rw [hsum_split]; exact htx29, ?_, ?_,
        hregs3.trans hrtail (fun _ h => h) (fun _ h => h), hmem3_out.trans hmtail⟩
      · intro j hj
        cases j with
        | zero =>
          simp only [Nat.add_zero]
          rw [htprev (L0 + k) (by omega)]
          unfold MachineState.getByte; rw [hmem3_eq]; exact hs2_byte_eq
        | succ j' =>
          have h1 := htbytes j' (by omega)
          rwa [show L0 + (k + 1) + j' = L0 + k + (j' + 1) by omega,
               show k + 1 + j' = k + (j' + 1) by omega] at h1
      · intro idx hidx
        rw [htprev idx (by omega)]
        unfold MachineState.getByte; rw [hmem3_eq]
        exact hs2_byte_ne idx (by omega) (by omega)

/-- Verified relocatable RV64IM specification for unified `decode_wots` (`41` insns, `≤ 186` steps / `≤ 324` cyc). -/
theorem decodeWots_spec {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWotsCode)
    (l : Nat) (hl : l < D_LAYERS) (ans : BitVec 256)
    (s : MachineState) (hpc : s.pc = base)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 l)
    (hht : HtParamsTableAt s)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm1 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64) :
    ∃ (k c : Nat) (t : MachineState),
      k ≤ 186 ∧ c ≤ 324 ∧
      Steps image s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (match decodeWots l ans with
       | some v => t.getReg .x10 = 1#64 ∧
           ∀ i : Fin 23, i.val < htL l →
             (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val)).toNat = (v i).val
       | none => t.getReg .x10 = 0#64) ∧
      RegsPreserved decodeWotsClob s t ∧
      MemEqOutside decodeWotsMem s t := by
  have hl4 : l < 4 := hl
  have hsb0_code     : decodeWotsCode[23]? = some 0x01f70023#32 := rfl
  have hsb1_code     : decodeWotsCode[32]? = some 0x01f70023#32 := rfl
  have hretOk_code   : decodeWotsCode[38]? = some 0x00008067#32 := rfl
  have hretFail_code : decodeWotsCode[40]? = some 0x00008067#32 := rfl
  have hsubTop0  : CodeAt image base dwBlkTop0 := by simpa [dwBlkTop0] using CodeAt.sub hcode 0 10 (by decide)
  have hsubTop1  : CodeAt image (base + BitVec.ofNat 64 (4 * 10)) dwBlkTop1 := CodeAt.sub hcode 10 2 (by decide)
  have hsubInit  : CodeAt image (base + BitVec.ofNat 64 (4 * 12)) dwBlkInit := CodeAt.sub hcode 12 8 (by decide)
  have hsubL0A   : CodeAt image (base + BitVec.ofNat 64 (4 * 20)) dwBlkL0A := CodeAt.sub hcode 20 3 (by decide)
  have hsubL0B   : CodeAt image (base + BitVec.ofNat 64 (4 * 24)) dwBlkL0B := CodeAt.sub hcode 24 3 (by decide)
  have hsubMid   : CodeAt image (base + BitVec.ofNat 64 (4 * 27)) dwBlkMid := CodeAt.sub hcode 27 2 (by decide)
  have hsubL1A   : CodeAt image (base + BitVec.ofNat 64 (4 * 29)) dwBlkL1A := CodeAt.sub hcode 29 3 (by decide)
  have hsubL1B   : CodeAt image (base + BitVec.ofNat 64 (4 * 33)) dwBlkL1B := CodeAt.sub hcode 33 3 (by decide)
  have hsubCheck : CodeAt image (base + BitVec.ofNat 64 (4 * 36)) dwBlkCheck := CodeAt.sub hcode 36 1 (by decide)
  have hsubOk    : CodeAt image (base + BitVec.ofNat 64 (4 * 37)) dwBlkOk := CodeAt.sub hcode 37 1 (by decide)
  have hsubFail  : CodeAt image (base + BitVec.ofNat 64 (4 * 39)) dwBlkFail := CodeAt.sub hcode 39 1 (by decide)
  set w0 := ans.extractLsb' 0 64
  set w1 := ans.extractLsb' 64 64
  have hm0' : s.getMem 0x1200#64 = w0 := hm0
  have hm1' : s.getMem 0x1208#64 = w1 := hm1
  have hpar := hht l hl4
  set pbase := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)
  have hpbase_eq : BitVec.ofNat 64 (128 * l) + 0x2c00#64 = pbase := by
    rw [BitVec.add_comm]; rfl
  have hpbase48_eq : BitVec.ofNat 64 (128 * l) + 11312#64 = pbase + 48#64 := by
    rw [show (11312#64 : Word) = 0x2c00#64 + 48#64 by decide, ← BitVec.add_assoc, hpbase_eq]
  have hpbase_nat : pbase.toNat = 0x2c00 + 128 * l := by
    rw [show pbase = BitVec.ofNat 64 0x2c00 + BitVec.ofNat 64 (128 * l) from rfl,
        bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
  have hpbase_av : ∀ off : Nat, off ≤ 72 → off % 8 = 0 → accessValid (pbase + BitVec.ofNat 64 off) 8 = true := by
    intro off hoff hal
    rw [show pbase = BitVec.ofNat 64 (0x2c00 + 128 * l) from by
          rw [show pbase = BitVec.ofNat 64 0x2c00 + BitVec.ofNat 64 (128 * l) from rfl, bv_ofNat_add],
        bv_ofNat_add]
    exact accessValid_of_nat _ 8
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  -- 1. dwBlkTop0 (10 steps)
  have hoblTop0 : dwSymTop0.res.obligs s := by
    simp only [Result.obligs, dwSymTop0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx10,
      bv_ofNat_shl7_eq, hpbase48_eq]
    exact hpbase_av 48 (by decide) (by decide)
  have hstTop0 := symRun_reloc dwSymTop0 dwIndepTop0 hsubTop0 s hpc hoblTop0
  set s1 := dwSymTop0.res.st.toState s (dwSymTop0.res.pc.eval s + (base - 0x1000#64))
  have hregs1 : RegsPreserved [.x5, .x6, .x7, .x28, .x29] s s1 := SymState.regsPreserved dwPresTop0 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil dwMemNilTop0 s _
  have hcap0_mem : s.getMem (pbase + 48#64) = BitVec.ofNat 64 (htW l ^ htL0 l) := hpar.2.2.2.2.2.2.1
  have hult0 : BitVec.ult w0 (BitVec.ofNat 64 (htW l ^ htL0 l)) = decide (w0.toNat < htW l ^ htL0 l) := by
    rw [bv_ult_eq, bv_ofNat_toNat_of_lt (wots_cap0_lt l)]
  by_cases hw0 : w0.toNat < htW l ^ htL0 l
  · have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 10) := by
      simp only [s1, SymState.toState_pc, dwSymTop0.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hx10, bv_ofNat_shl7_eq,
        hpbase48_eq, hm0', hcap0_mem, hult0, hw0, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc0 base 0x28#64
    have hs1_x5 : s1.getReg .x5 = pbase := by
      simp only [s1, SymState.toState_getReg, dwSymTop0.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hx10,
        bv_ofNat_shl7_eq, hpbase_eq]
    have hs1_x7 : s1.getReg .x7 = w0 := by
      simp only [s1, SymState.toState_getReg, dwSymTop0.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hm0']
    have hs1_x28 : s1.getReg .x28 = w1 := by
      simp only [s1, SymState.toState_getReg, dwSymTop0.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hm1']
    -- 2. dwBlkTop1 (2 steps)
    have hoblTop1 : dwSymTop1.res.obligs s1 := by
      simp only [Result.obligs, dwSymTop1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, CmpOp.eval, hs1_x5]
      exact hpbase_av 56 (by decide) (by decide)
    have hstTop1 := symRun_reloc dwSymTop1 dwIndepTop1 hsubTop1 s1 hs1_pc hoblTop1
    set s2 := dwSymTop1.res.st.toState s1
      (dwSymTop1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 10) - 0x1000#64))
    have hregs2 : RegsPreserved [.x5, .x6, .x7, .x28, .x29] s s2 :=
      hregs1.trans (SymState.regsPreserved dwPresTop1 s1 _) (fun _ h => h) (by decide)
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil dwMemNilTop1 s1 _ a).trans (hmem1 a)
    have hcap1_mem : s1.getMem (pbase + 56#64) = BitVec.ofNat 64 (htW l ^ htL1 l) :=
      (hmem1 _).trans hpar.2.2.2.2.2.2.2.1
    have hult1 : BitVec.ult w1 (BitVec.ofNat 64 (htW l ^ htL1 l)) = decide (w1.toNat < htW l ^ htL1 l) := by
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt (wots_cap1_lt l)]
    by_cases hw1 : w1.toNat < htW l ^ htL1 l
    · have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 12) := by
        simp only [s2, SymState.toState_pc, dwSymTop1.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hs1_x5, hs1_x28,
          hcap1_mem, hult1, hw1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 10)) 8#64
      have hs2_x5 : s2.getReg .x5 = pbase :=
        (SymState.regsPreserved dwPresTop1 s1 _ .x5 (by decide)).trans hs1_x5
      -- 3. dwBlkInit (8 steps)
      have hoblInit : dwSymInit.res.obligs s2 := by
        simp only [Result.obligs, dwSymInit.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs2_x5]
        exact ⟨hpbase_av 24 (by decide) (by decide), hpbase_av 40 (by decide) (by decide),
               hpbase_av 32 (by decide) (by decide), hpbase_av 16 (by decide) (by decide)⟩
      have hstInit := symRun_reloc dwSymInit dwIndepInit hsubInit s2 hs2_pc hoblInit
      set s3 := dwSymInit.res.st.toState s2
        (dwSymInit.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 12) - 0x1000#64))
      have hregs3 : RegsPreserved decodeWotsClob s s3 :=
        hregs2.trans (SymState.regsPreserved dwPresInit s2 _) (by decide) (by decide)
      have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a =>
        (SymState.memEq_of_nil dwMemNilInit s2 _ a).trans (hmem2 a)
      have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 20) := by
        simp only [s3, SymState.toState_pc, dwSymInit.res, E.eval, BinOp.eval, CmpOp.eval]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 12)) 0x20#64
      have hs3_x7 : s3.getReg .x7 = BitVec.ofNat 64 (w0.toNat / htW l ^ 0) := by
        rw [pow_zero, Nat.div_one, BitVec.ofNat_toNat]
        exact (SymState.regsPreserved dwPresInit s2 _ .x7 (by decide)).trans
          ((SymState.regsPreserved dwPresTop1 s1 _ .x7 (by decide)).trans hs1_x7)
      have hs3_x28 : s3.getReg .x28 = BitVec.ofNat 64 (w1.toNat / htW l ^ 0) := by
        rw [pow_zero, Nat.div_one, BitVec.ofNat_toNat]
        exact (SymState.regsPreserved dwPresInit s2 _ .x28 (by decide)).trans
          ((SymState.regsPreserved dwPresTop1 s1 _ .x28 (by decide)).trans hs1_x28)
      have hs3_x10 : s3.getReg .x10 = BitVec.ofNat 64 (htW l) := by
        simp only [s3, SymState.toState_getReg, dwSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hs2_x5]
        exact (hmem2 _).trans hpar.2.2.1
      have hs3_x11 : s3.getReg .x11 = BitVec.ofNat 64 (htL0 l) := by
        simp only [s3, SymState.toState_getReg, dwSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hs2_x5]
        exact (hmem2 _).trans hpar.2.2.2.2.1
      have hs3_x12 : s3.getReg .x12 = BitVec.ofNat 64 (htL1 l) := by
        simp only [s3, SymState.toState_getReg, dwSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hs2_x5]
        exact (hmem2 _).trans hpar.2.2.2.2.2.1
      have hs3_x13 : s3.getReg .x13 = BitVec.ofNat 64 (htV l) := by
        simp only [s3, SymState.toState_getReg, dwSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hs2_x5]
        exact (hmem2 _).trans hpar.2.2.2.1
      -- 4. dw_loop0_spec (7*L0 steps, 13*L0 cyc)
      obtain ⟨s4, hstL0, hs4_pc, hs4_x29, hbytes0, _, hregsL0, hmemL0⟩ :=
        dw_loop0_spec hcode hsubL0A hsubL0B hsb0_code (htW l) (htL0 l) (htW_pos l) (htW_le_80 l)
          (htL0_le_12 l) w0 (htL0 l) 0 0 s3 (Nat.zero_add _) (htL0_pos l) hs3_pc
          (by simp [s3, dwSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, ADDR_DIGITS])
          hs3_x7 hs3_x10 hs3_x11
          (by simp [s3, dwSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
          (by simp [s3, dwSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
      have hregs4 : RegsPreserved decodeWotsClob s s4 := hregs3.trans hregsL0 (fun _ h => h) (by decide)
      have hmem4 : MemEqOutside decodeWotsMem s s4 := fun a ha => (hmemL0 a ha).trans (hmem3 a)
      -- 5. dwBlkMid (2 steps)
      have hstMid := symRun_reloc dwSymMid dwIndepMid hsubMid s4 hs4_pc trivial
      set s5 := dwSymMid.res.st.toState s4
        (dwSymMid.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 27) - 0x1000#64))
      have hregs5 : RegsPreserved decodeWotsClob s s5 :=
        hregs4.trans (SymState.regsPreserved dwPresMid s4 _) (fun _ h => h) (by decide)
      have hmem5_eq : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil dwMemNilMid s4 _
      have hmem5 : MemEqOutside decodeWotsMem s s5 := fun a ha => (hmem5_eq a).trans (hmem4 a ha)
      have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 29) := by
        simp only [s5, SymState.toState_pc, dwSymMid.res, E.eval, BinOp.eval, CmpOp.eval]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 27)) 8#64
      have hs4_x6 : s4.getReg .x6 = ADDR_DIGITS :=
        (hregsL0 .x6 (by decide)).trans (by simp [s3, dwSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, ADDR_DIGITS])
      have hs4_x11 : s4.getReg .x11 = BitVec.ofNat 64 (htL0 l) := (hregsL0 .x11 (by decide)).trans hs3_x11
      have hs5_x6 : s5.getReg .x6 = ADDR_DIGITS + BitVec.ofNat 64 (htL0 l) := by
        simp only [s5, SymState.toState_getReg, dwSymMid.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs4_x6, hs4_x11]
      -- 6. dw_loop1_spec (7*L1 steps, 13*L1 cyc)
      set sum0 := ∑ j ∈ Finset.range (htL0 l), (w0.toNat / htW l ^ j) % htW l
      have hs5_x29 : s5.getReg .x29 = BitVec.ofNat 64 sum0 := by
        have h29 : s5.getReg .x29 = s4.getReg .x29 := SymState.regsPreserved dwPresMid s4 _ .x29 (by decide)
        simpa [sum0] using h29.trans hs4_x29
      obtain ⟨s6, hstL1, hs6_pc, hs6_x29, hbytes1, hprev1, hregsL1, hmemL1⟩ :=
        dw_loop1_spec hcode hsubL1A hsubL1B hsb1_code (htW l) (htL0 l) (htL1 l) (htW_pos l) (htW_le_80 l)
          (by rw [← htL_eq_l0_add_l1]; exact htL_le_23 l) w1 (htL1 l) 0 sum0 s5 (Nat.zero_add _) (htL1_pos l)
          hs5_pc hs5_x6
          ((SymState.regsPreserved dwPresMid s4 _ .x28 (by decide)).trans ((hregsL0 .x28 (by decide)).trans hs3_x28))
          ((SymState.regsPreserved dwPresMid s4 _ .x10 (by decide)).trans ((hregsL0 .x10 (by decide)).trans hs3_x10))
          ((SymState.regsPreserved dwPresMid s4 _ .x12 (by decide)).trans ((hregsL0 .x12 (by decide)).trans hs3_x12))
          hs5_x29
          (by simp [s5, dwSymMid.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
      have hregs6 : RegsPreserved decodeWotsClob s s6 := hregs5.trans hregsL1 (fun _ h => h) (by decide)
      have hmem6 : MemEqOutside decodeWotsMem s s6 := hmem5.trans hmemL1
      have hsum_eq : wotsSum (extractWotsDigit l ans) =
          sum0 + ∑ j ∈ Finset.range (htL1 l), (w1.toNat / htW l ^ (0 + j)) % htW l := by
        simpa [sum0, w0, w1] using wotsSum_extract_split l ans
      have hs6_x29' : s6.getReg .x29 = BitVec.ofNat 64 (wotsSum (extractWotsDigit l ans)) := by
        rw [hsum_eq]; exact hs6_x29
      have hs6_x13 : s6.getReg .x13 = BitVec.ofNat 64 (htV l) :=
        (hregsL1 .x13 (by decide)).trans
          ((SymState.regsPreserved dwPresMid s4 _ .x13 (by decide)).trans
            ((hregsL0 .x13 (by decide)).trans hs3_x13))
      -- 7. dwBlkCheck (1 step): bne x29, x13, dw_fail
      have hstChk := symRun_reloc dwSymCheck dwIndepCheck hsubCheck s6 hs6_pc trivial
      set s7 := dwSymCheck.res.st.toState s6
        (dwSymCheck.res.pc.eval s6 + (base + BitVec.ofNat 64 (4 * 36) - 0x1000#64))
      have hregs7 : RegsPreserved decodeWotsClob s s7 :=
        hregs6.trans (SymState.regsPreserved dwPresCheck s6 _) (fun _ h => h) (by simp)
      have hmem7_eq : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil dwMemNilCheck s6 _
      have hmem7 : MemEqOutside decodeWotsMem s s7 := fun a ha => (hmem7_eq a).trans (hmem6 a ha)
      have hne_iff : (BitVec.ofNat 64 (wotsSum (extractWotsDigit l ans)) != BitVec.ofNat 64 (htV l)) =
          decide (wotsSum (extractWotsDigit l ans) ≠ htV l) := by
        by_cases he : wotsSum (extractWotsDigit l ans) = htV l
        · simp [he]
        · rw [decide_eq_true he, bne_iff_ne]; intro h
          have h1 := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt (wotsSum_lt_2p64 _), bv_ofNat_toNat_of_lt (htV_lt_2p64 l)] at h1
          exact he h1
      have hL0_12 := htL0_le_12 l
      have hL1_11 := htL1_le_11 l
      by_cases hsum : wotsSum (extractWotsDigit l ans) = htV l
      · have hne_f : (BitVec.ofNat 64 (wotsSum (extractWotsDigit l ans)) != BitVec.ofNat 64 (htV l)) = false := by
          rw [hsum, bne_self_eq_false]
        have hs7_pc : s7.pc = base + BitVec.ofNat 64 (4 * 37) := by
          simp only [s7, SymState.toState_pc, dwSymCheck.res, E.eval, BinOp.eval, CmpOp.eval, hs6_x29', hs6_x13,
            hne_f, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 36)) 4#64
        have hstOk := symRun_reloc dwSymOk dwIndepOk hsubOk s7 hs7_pc trivial
        set s8 := dwSymOk.res.st.toState s7
          (dwSymOk.res.pc.eval s7 + (base + BitVec.ofNat 64 (4 * 37) - 0x1000#64))
        have hregs8 : RegsPreserved decodeWotsClob s s8 :=
          hregs7.trans (SymState.regsPreserved dwPresOk s7 _) (fun _ h => h) (by decide)
        have hmem8_eq : ∀ a, s8.getMem a = s7.getMem a := SymState.memEq_of_nil dwMemNilOk s7 _
        have hmem8 : MemEqOutside decodeWotsMem s s8 := fun a ha => (hmem8_eq a).trans (hmem7 a ha)
        have hs8_pc : s8.pc = base + BitVec.ofNat 64 (4 * 38) := by
          simp only [s8, SymState.toState_pc, dwSymOk.res, E.eval, BinOp.eval, CmpOp.eval]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 37)) 4#64
        have hstRet := Steps.of_ret hcode 38 hretOk_code s8 hs8_pc
        set t := s8.setPC (s8.getReg .x1 &&& ~~~1#64)
        have hdec : decodeWots l ans = some (extractWotsDigit l ans) := by
          unfold decodeWots; rw [if_pos ⟨hw0, hw1⟩, if_pos hsum]
        refine ⟨10 + 2 + 8 + 7 * htL0 l + 2 + 7 * htL1 l + 1 + 1 + 1,
                10 + 2 + 8 + 13 * htL0 l + 2 + 13 * htL1 l + 1 + 1 + 1, t,
          by omega, by omega,
          Steps.of_eq ((((((((hstTop0.trans hstTop1).trans hstInit).trans hstL0).trans hstMid).trans hstL1).trans hstChk).trans hstOk).trans hstRet)
            (by simp only [dwSymTop0.res, dwSymTop1.res, dwSymInit.res, dwSymMid.res, dwSymCheck.res, dwSymOk.res]; try omega) (by simp only [dwSymTop0.res, dwSymTop1.res, dwSymInit.res, dwSymMid.res, dwSymCheck.res, dwSymOk.res]; try omega),
          by change s8.getReg .x1 &&& ~~~1#64 = _; rw [hregs8 .x1 (by decide)],
          ?_,
          hregs8.trans (setPC_regsPreserved [] s8 _) (fun _ h => h) (by simp),
          hmem8.trans (setPC_memEqOutside decodeWotsMem s8 _)⟩
        rw [hdec]
        refine ⟨by simp [t, s8, dwSymOk.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval], ?_⟩
        intro i hi
        have hbt : t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val) =
            s6.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val) := by
          simp only [t, getByte_setPC]
          unfold MachineState.getByte; rw [hmem8_eq, hmem7_eq]
        rw [hbt]
        show _ = wotsDigitNat l ans i.val
        unfold wotsDigitNat
        by_cases hi0 : i.val < htL0 l
        · rw [if_pos hi0, hprev1 i.val (by omega)]
          have hget5 : s5.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val) =
              s4.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val) := by
            unfold MachineState.getByte; rw [hmem5_eq]
          rw [hget5]
          simpa [w0] using hbytes0 i.val hi0
        · rw [if_neg hi0, if_pos hi]
          have hL := htL_eq_l0_add_l1 l
          have h1 := hbytes1 (i.val - htL0 l) (by omega)
          simpa [w1, show htL0 l + (i.val - htL0 l) = i.val by omega] using h1
      · have hne_t : (BitVec.ofNat 64 (wotsSum (extractWotsDigit l ans)) != BitVec.ofNat 64 (htV l)) = true := by
          rw [hne_iff, decide_eq_true hsum]
        have hs7_pc : s7.pc = base + BitVec.ofNat 64 (4 * 39) := by
          simp only [s7, SymState.toState_pc, dwSymCheck.res, E.eval, BinOp.eval, CmpOp.eval, hs6_x29', hs6_x13,
            hne_t, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 36)) 0xc#64
        obtain ⟨t, hstF, htpc, htx10, hrf, hmf⟩ := dw_fail_finish hcode hsubFail hretFail_code s7 hs7_pc
        have hdec : decodeWots l ans = none := by
          unfold decodeWots; rw [if_pos ⟨hw0, hw1⟩, if_neg hsum]
        refine ⟨10 + 2 + 8 + 7 * htL0 l + 2 + 7 * htL1 l + 1 + 2,
                10 + 2 + 8 + 13 * htL0 l + 2 + 13 * htL1 l + 1 + 2, t,
          by omega, by omega,
          Steps.of_eq (((((((hstTop0.trans hstTop1).trans hstInit).trans hstL0).trans hstMid).trans hstL1).trans hstChk).trans hstF)
            (by simp only [dwSymTop0.res, dwSymTop1.res, dwSymInit.res, dwSymMid.res, dwSymCheck.res]; try omega) (by simp only [dwSymTop0.res, dwSymTop1.res, dwSymInit.res, dwSymMid.res, dwSymCheck.res]; try omega),
          htpc.trans (congrArg (· &&& ~~~1#64) (hregs7 .x1 (by decide))),
          by rw [hdec]; exact htx10,
          hregs7.trans hrf (fun _ h => h) (by decide),
          fun a ha => (hmf a).trans (hmem7 a ha)⟩
    · have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 39) := by
        simp only [s2, SymState.toState_pc, dwSymTop1.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hs1_x5, hs1_x28,
          hcap1_mem, hult1, hw1, decide_false, Bool.not_false, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 10)) 0x74#64
      obtain ⟨t, hstF, htpc, htx10, hrf, hmf⟩ := dw_fail_finish hcode hsubFail hretFail_code s2 hs2_pc
      have hdec : decodeWots l ans = none := by
        unfold decodeWots; rw [if_neg (fun h => hw1 h.2)]
      refine ⟨14, 14, t, by decide, by decide,
        Steps.of_eq ((hstTop0.trans hstTop1).trans hstF) rfl rfl,
        htpc.trans (congrArg (· &&& ~~~1#64) (hregs2 .x1 (by decide))),
        by rw [hdec]; exact htx10,
        hregs2.trans hrf (by decide) (by decide),
        fun a _ => (hmf a).trans (hmem2 a)⟩
  · have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 39) := by
      simp only [s1, SymState.toState_pc, dwSymTop0.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hx10, bv_ofNat_shl7_eq,
        hpbase48_eq, hm0', hcap0_mem, hult0, hw0, decide_false, Bool.not_false, ↓reduceIte]
      exact bv_reloc_pc0 base 0x9c#64
    obtain ⟨t, hstF, htpc, htx10, hrf, hmf⟩ := dw_fail_finish hcode hsubFail hretFail_code s1 hs1_pc
    have hdec : decodeWots l ans = none := by
      unfold decodeWots; rw [if_neg (fun h => hw0 h.1)]
    refine ⟨12, 12, t, by decide, by decide,
      Steps.of_eq (hstTop0.trans hstF) rfl rfl,
      htpc.trans (congrArg (· &&& ~~~1#64) (hregs1 .x1 (by decide))),
      by rw [hdec]; exact htx10,
      hregs1.trans hrf (by decide) (by decide),
      fun a _ => (hmf a).trans (hmem1 a)⟩

end ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
