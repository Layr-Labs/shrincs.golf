import ShrincsGolfCandidate.Bgs4.Codebook
import ShrincsGolfCandidate.Bgs4.CarryCodebook
import ShrincsGolfCandidate.Bgs4.SchemeCodec
import ShrincsGolfCandidate.Bgs4.Machine.Base
import ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs

/-!
# `S = 2,889 B` verified RV64IM specs for the shared codebook subroutines (`CodebookHelpers.lean`)

Relocatable RV64IM specifications for the BGS codebook subroutines (`2,889 B` images):
1. `bgsBuildDp_spec`: `bgs_build_dp` (`41` insns, `≤ 15429` steps = cycles), populates `ADDR_DP`
   (`64`-byte rows, `BgsDpTableAt`) matching `Codebook.bgsDp m rem` for all `m ≤ 7`, `rem ≤ BGS_E = 16`.
2. `bgsUnrank_spec`: `bgs_unrank` (`31` insns, `≤ 800` cycles), writes `(bgsUnrank rank j).val`
   to `ADDR_DIGITS + j` for `j : Fin 7`.
3. `bgsCheckHMsgVerify_spec` (`47` insns, `≤ 45` steps, `≤ 48` cycles) and
   `bgsCheckHMsgSign_spec` (`53` insns, `≤ 51` steps, `≤ 54` cycles): generalized-carry `H_msg`
   gate check (`payload = gate40 / T_GATE < Q_MSG`, `leaf3 < 416`, `W2, W3 < BGS_LIM4`, plus
   `payload = l3Auth1Mod[leaf3/2]` in `sign`).
4. `bgsExtractRanks_spec`: `bgs_extract_ranks` (`55` insns, `160` steps, `214` cycles), writes the `8`
   base-`5352` rank indices `k_s` and replaces each by `d180Sel k_s = (d180SelFin k_s).val` through the D180
   select table at `SEL_BASE = 0xffd630` (`SelTableAt`).
(The `2,889 B` DP-table `decode_wots` / `dw_unrank_half` specs live in `Machine/DecodeWots.lean`.)
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.CarryCodebook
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

/-! ============================================================================
    SECTION 3: `bgs_check_hmsg` (`verify`: 47 insns, `≤ 45` steps, `≤ 48` cycles;
               `sign`: 53 insns, `≤ 51` steps, `≤ 54` cycles; zero memory writes)
    ============================================================================ -/

/-- Exact set of registers clobbered by `bgs_check_hmsg` in `verifyImage`. -/
def bgsCheckHMsgVerifyClob : List Reg := [.x5, .x6, .x7, .x10, .x11]

/-- Exact set of registers clobbered by `bgs_check_hmsg` in `signImage`. -/
def bgsCheckHMsgSignClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x28]

/-- Shared 28-word tail of `bgs_check_hmsg` (`W2 < BGS_LIM4`, `W3 < BGS_LIM4`, ok/fail returns). -/
private def bchTailCode : List (BitVec 32) := bgsCheckHMsgVerifyCode.drop 19

private theorem bchTailCode_eq_sign : bchTailCode = bgsCheckHMsgSignCode.drop 25 := rfl

private def bchVBlk0   : List (BitVec 32) := (bgsCheckHMsgVerifyCode.drop 0).take 15
private def bchVBlk1   : List (BitVec 32) := (bgsCheckHMsgVerifyCode.drop 15).take 4
private def bchSBlk0   : List (BitVec 32) := (bgsCheckHMsgSignCode.drop 0).take 15
private def bchSBlk1   : List (BitVec 32) := (bgsCheckHMsgSignCode.drop 15).take 4
private def bchSBlk1bA : List (BitVec 32) := (bgsCheckHMsgSignCode.drop 19).take 4
private def bchSBlk1bB : List (BitVec 32) := (bgsCheckHMsgSignCode.drop 24).take 1
private def bchBlk2    : List (BitVec 32) := (bchTailCode.drop 0).take 12
private def bchBlk3    : List (BitVec 32) := (bchTailCode.drop 12).take 12
private def bchBlkOk   : List (BitVec 32) := (bchTailCode.drop 24).take 1
private def bchBlkFail : List (BitVec 32) := (bchTailCode.drop 26).take 1

shrincs_block bchVSym0   := symRun {} bchVBlk0 0x1000#64 20
shrincs_block bchVSym1   := symRun {} bchVBlk1 0x1000#64 8
shrincs_block bchSSym0   := symRun {} bchSBlk0 0x1000#64 20
shrincs_block bchSSym1   := symRun {} bchSBlk1 0x1000#64 8
shrincs_block bchSSym1bA := symRun {} bchSBlk1bA 0x1000#64 8
shrincs_block bchSSym1bB := symRun {} bchSBlk1bB 0x1000#64 4
shrincs_block bchSym2    := symRun {} bchBlk2 0x1000#64 16
shrincs_block bchSym3    := symRun {} bchBlk3 0x1000#64 16
shrincs_block bchSymOk   := symRun {} bchBlkOk 0x1000#64 4
shrincs_block bchSymFail := symRun {} bchBlkFail 0x1000#64 4

private theorem bchVIndep0   : allPcIndep bchVBlk0 = true := rfl
private theorem bchVIndep1   : allPcIndep bchVBlk1 = true := rfl
private theorem bchSIndep0   : allPcIndep bchSBlk0 = true := rfl
private theorem bchSIndep1   : allPcIndep bchSBlk1 = true := rfl
private theorem bchSIndep1bA : allPcIndep bchSBlk1bA = true := rfl
private theorem bchSIndep1bB : allPcIndep bchSBlk1bB = true := rfl
private theorem bchIndep2    : allPcIndep bchBlk2 = true := rfl
private theorem bchIndep3    : allPcIndep bchBlk3 = true := rfl
private theorem bchIndepOk   : allPcIndep bchBlkOk = true := rfl
private theorem bchIndepFail : allPcIndep bchBlkFail = true := rfl

private theorem bchVPres0   : regFilePreserved [.x5, .x6, .x7, .x11] bchVSym0.res.st.regs = true := rfl
private theorem bchVPres1   : regFilePreserved [.x6, .x7] bchVSym1.res.st.regs = true := rfl
private theorem bchSPres0   : regFilePreserved [.x5, .x6, .x7, .x11] bchSSym0.res.st.regs = true := rfl
private theorem bchSPres1   : regFilePreserved [.x6, .x7] bchSSym1.res.st.regs = true := rfl
private theorem bchSPres1bA : regFilePreserved [.x7, .x28] bchSSym1bA.res.st.regs = true := rfl
private theorem bchSPres1bB : regFilePreserved [] bchSSym1bB.res.st.regs = true := rfl
private theorem bchPres2    : regFilePreserved [.x6, .x7] bchSym2.res.st.regs = true := rfl
private theorem bchPres3    : regFilePreserved [.x6, .x7] bchSym3.res.st.regs = true := rfl
private theorem bchPresOk   : regFilePreserved [.x10] bchSymOk.res.st.regs = true := rfl
private theorem bchPresFail : regFilePreserved [.x10] bchSymFail.res.st.regs = true := rfl

private theorem bchVMemNil0   : bchVSym0.res.st.mem = [] := rfl
private theorem bchVMemNil1   : bchVSym1.res.st.mem = [] := rfl
private theorem bchSMemNil0   : bchSSym0.res.st.mem = [] := rfl
private theorem bchSMemNil1   : bchSSym1.res.st.mem = [] := rfl
private theorem bchSMemNil1bA : bchSSym1bA.res.st.mem = [] := rfl
private theorem bchSMemNil1bB : bchSSym1bB.res.st.mem = [] := rfl
private theorem bchMemNil2    : bchSym2.res.st.mem = [] := rfl

private theorem decode_lwu_x7_x7_0 : decodeInstruction 0x0003e383#32 = some (.base (.LWU .x7 .x7 0#12)) := rfl

private theorem steps_of_lwu {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LWU rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 4 = true) :
    Steps image s 1 1
      ((s.setReg rd ((s.getWord32 (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LWU rd rs1 off)) =
      some ((s.setReg rd ((s.getWord32 (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)
private theorem bchMemNil3    : bchSym3.res.st.mem = [] := rfl
private theorem bchMemNilOk   : bchSymOk.res.st.mem = [] := rfl
private theorem bchMemNilFail : bchSymFail.res.st.mem = [] := rfl

private theorem hmsg_gate40_bv (ans : BitVec 256) :
    ((((hMsgW0 ans) <<< ((37#64 : Word).toNat % 64)) >>> ((37#64 : Word).toNat % 64)) |||
      (((hMsgW1 ans) >>> ((51#64 : Word).toNat % 64)) <<< ((27#64 : Word).toNat % 64))) =
      BitVec.ofNat 64 (gate40 ans) := by
  have hlo := (ans.extractLsb' 0 27).isLt
  have hhi := (ans.extractLsb' 115 13).isLt
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_ofNat]
  unfold gate40 extractGateHi
  rw [Nat.mul_comm, testBit_add_mul_two_pow hlo]
  simp only [hMsgW0, hMsgW1, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_extractLsb', BitVec.testBit_toNat, hi, decide_true, Bool.true_and, Nat.zero_add,
    show (37#64 : Word).toNat % 64 = 37 from rfl, show (51#64 : Word).toNat % 64 = 51 from rfl,
    show (27#64 : Word).toNat % 64 = 27 from rfl]
  by_cases h27 : i < 27
  · simp [h27, hi, show 37 + i < 64 by omega, show ¬ (37 + i < 37) by omega, show 37 + i - 37 = i by omega,
      show ¬ (27 ≤ i) by omega]
  · by_cases h40 : i < 40
    · simp [h27, h40, hi, show ¬ (37 + i < 64) by omega, show 27 ≤ i by omega, show i - 27 < 64 by omega,
        show 51 + (i - 27) < 64 by omega, show i - 27 < 13 by omega,
        show 64 + (51 + (i - 27)) = 115 + (i - 27) by omega]
    · simp [h27, h40, show ¬ (37 + i < 64) by omega, show 27 ≤ i by omega, show ¬ (51 + (i - 27) < 64) by omega,
        show ¬ (i - 27 < 13) by omega]

private theorem hmsg_gate40_lt (ans : BitVec 256) : gate40 ans < 2 ^ 40 := by
  have hlo := (ans.extractLsb' 0 27).isLt
  have hhi := (ans.extractLsb' 115 13).isLt
  unfold gate40 extractGateHi; omega

private theorem hmsg_leaf3_word (ans : BitVec 256) :
    (hMsgW0 ans >>> ((55#64 : Word).toNat % 64)) = BitVec.ofNat 64 ((extractPos ans).toNat / 2 ^ 28) := by
  apply BitVec.eq_of_toNat_eq
  change (hMsgW0 ans >>> 55).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  unfold hMsgW0 extractPos
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one,
    BitVec.toNat_ofNat]
  have hA := ans.isLt
  generalize ans.toNat = A at *
  omega

/-- The layer-3 leaf test `w0 >> 55 < 416` is the position test `pos < 416·2^28`. -/
private theorem hmsg_pos_word (ans : BitVec 256) :
    ((hMsgW0 ans >>> ((55#64 : Word).toNat % 64)).toNat < 416) ↔ (extractPos ans).toNat < POS_LIMIT := by
  rw [hmsg_leaf3_word]
  have hpos := (extractPos ans).isLt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold POS_LIMIT HT_INST; omega

private theorem bgs_tgate_word : (15441834#64 : Word) = BitVec.ofNat 64 T_GATE := rfl
private theorem bgs_qmsg_word : (71203#64 : Word).toNat = Q_MSG := by decide
private theorem bgs_lim4_word : (0xffffd7b576743000#64 : Word).toNat = BGS_LIM4 := by decide

/-- `bgs_check_hmsg`'s structural acceptance test in `verifyImage`:
    `gate40 / T_GATE < Q_MSG`, `W2, W3 < BGS_LIM4`, and `pos < POS_LIMIT`. -/
def hmsgCarryGateOk (ans : BitVec 256) : Prop :=
  gate40 ans / T_GATE < Q_MSG ∧ (hMsgW2 ans).toNat < BGS_LIM4 ∧ (hMsgW3 ans).toNat < BGS_LIM4 ∧
    (extractPos ans).toNat < POS_LIMIT

instance (ans : BitVec 256) : Decidable (hmsgCarryGateOk ans) := by unfold hmsgCarryGateOk; infer_instance

/-- `decodeHMsgCarry` accepts iff `hmsgCarryGateOk ans`. -/
theorem decodeHMsgCarry_isSome_iff_gateOk (ans : BitVec 256) :
    (decodeHMsgCarry ans).isSome = true ↔ hmsgCarryGateOk ans := by
  unfold decodeHMsgCarry hmsgCarryGateOk
  dsimp only
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun hc => (by cases hc), fun h' => absurd h' h⟩

/-- Memory frame for the precomputed `T_3` level-1 sibling table at `ADDR_L3_AUTH1_MOD = 0x50000`:
    for every `leaf3 < 416`, the 32-bit word at `0x50000 + 4*(leaf3 / 2)` holds `target leaf3 < Q_MSG`. -/
def L3Auth1ModTableAt (target : Nat → Nat) (s : MachineState) : Prop :=
  ∀ leaf3 < 416,
    (s.getWord32 (ADDR_L3_AUTH1_MOD + BitVec.ofNat 64 (4 * (leaf3 / 2)))).toNat = target leaf3 ∧
    target leaf3 < Q_MSG

/-- `decodeHMsgFor target` accepts iff `hmsgCarryGateOk ans` and `gate40 / T_GATE = target (pos / 2^28)`. -/
theorem decodeHMsgFor_isSome_iff_signOk (target : Nat → Nat) (ans : BitVec 256) :
    (decodeHMsgFor target ans).isSome = true ↔
      hmsgCarryGateOk ans ∧ gate40 ans / T_GATE = target ((extractPos ans).toNat / 2 ^ 28) := by
  unfold decodeHMsgFor decodeHMsgCarry hmsgCarryGateOk
  dsimp only
  by_cases h1 : gate40 ans / T_GATE < Q_MSG ∧ (hMsgW2 ans).toNat < BGS_LIM4 ∧
      (hMsgW3 ans).toNat < BGS_LIM4 ∧ (extractPos ans).toNat < POS_LIMIT
  · rw [dif_pos h1]; dsimp only
    by_cases h2 : gate40 ans / T_GATE = target ((extractPos ans).toNat / 2 ^ 28)
    · rw [if_pos h2]; exact ⟨fun _ => ⟨h1, h2⟩, fun _ => rfl⟩
    · rw [if_neg h2]; exact ⟨fun hc => (by cases hc), fun h => absurd h.2 h2⟩
  · rw [dif_neg h1]; dsimp only; exact ⟨fun hc => (by cases hc), fun h => absurd h.1 h1⟩

private theorem bch_fail_finish {image : Image} {tailBase : Word}
    (htail : CodeAt image tailBase bchTailCode)
    (s : MachineState) (hpc : s.pc = tailBase + BitVec.ofNat 64 (4 * 26)) :
    ∃ t : MachineState,
      Steps image s 2 2 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = 0#64 ∧
      RegsPreserved [.x10] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsubFail : CodeAt image (tailBase + BitVec.ofNat 64 (4 * 26)) bchBlkFail :=
    CodeAt.sub htail 26 1 (by decide)
  have hretFail_code : bchTailCode[27]? = some 0x00008067#32 := rfl
  have hstFail := symRun_reloc bchSymFail bchIndepFail hsubFail s hpc trivial
  set s2 := bchSymFail.res.st.toState s
    (bchSymFail.res.pc.eval s + (tailBase + BitVec.ofNat 64 (4 * 26) - 0x1000#64))
  have hregs2 : RegsPreserved [.x10] s s2 := SymState.regsPreserved bchPresFail s _
  have hmem2 : ∀ a, s2.getMem a = s.getMem a := SymState.memEq_of_nil bchMemNilFail s _
  have hpc2 : s2.pc = tailBase + BitVec.ofNat 64 (4 * 27) := by
    simp only [s2, SymState.toState_pc, bchSymFail.res, E.eval, BinOp.eval, CmpOp.eval]
    exact bv_reloc_pc tailBase (BitVec.ofNat 64 (4 * 26)) 4#64
  have hstRet := Steps.of_ret htail 27 hretFail_code s2 hpc2
  set t := s2.setPC (s2.getReg .x1 &&& ~~~1#64)
  refine ⟨t, Steps.of_eq (hstFail.trans hstRet) rfl rfl,
    by change s2.getReg .x1 &&& ~~~1#64 = _; rw [hregs2 .x1 (by decide)],
    by dsimp only [t]; rw [MachineState.getReg_setPC]; simp [s2, bchSymFail.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval],
    hregs2.trans (setPC_regsPreserved [] s2 _) (fun _ h => h) (by simp),
    fun a => by dsimp only [t]; rw [MachineState.getMem_setPC, hmem2]⟩

/-- Shared tail spec for `bgs_check_hmsg` (`28` words: check `W2 < BGS_LIM4`, `W3 < BGS_LIM4`, return `1` or `0`). -/
private theorem bch_tail_spec {image : Image} {tailBase : Word}
    (htail : CodeAt image tailBase bchTailCode)
    (ans : BitVec 256) (s : MachineState) (hpc : s.pc = tailBase)
    (hx5 : s.getReg .x5 = 0x1240#64)
    (hm2 : s.getMem (ADDR_DIG + 16#64) = hMsgW2 ans)
    (hm3 : s.getMem (ADDR_DIG + 24#64) = hMsgW3 ans) :
    ∃ (k c : Nat) (t : MachineState),
      k ≤ 26 ∧ c ≤ 26 ∧
      Steps image s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (if (hMsgW2 ans).toNat < BGS_LIM4 ∧ (hMsgW3 ans).toNat < BGS_LIM4 then 1#64 else 0#64) ∧
      RegsPreserved [.x6, .x7, .x10] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hretOk_code : bchTailCode[25]? = some 0x00008067#32 := rfl
  have hsub2 : CodeAt image tailBase bchBlk2 := by simpa [bchBlk2] using CodeAt.sub htail 0 12 (by decide)
  have hsub3 : CodeAt image (tailBase + BitVec.ofNat 64 (4 * 12)) bchBlk3 := CodeAt.sub htail 12 12 (by decide)
  have hsubOk : CodeAt image (tailBase + BitVec.ofNat 64 (4 * 24)) bchBlkOk := CodeAt.sub htail 24 1 (by decide)
  have hm2' : s.getMem (0x1240#64 + 16#64) = hMsgW2 ans := hm2
  have hm3' : s.getMem (0x1240#64 + 24#64) = hMsgW3 ans := hm3
  -- Block 2 (12 steps): check W2 < BGS_LIM4
  have hobl2 : bchSym2.res.obligs s := by
    simp only [Result.obligs, bchSym2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, CmpOp.eval, hx5]
    decide
  have hst2 := symRun_reloc bchSym2 bchIndep2 hsub2 s hpc hobl2
  set s3 := bchSym2.res.st.toState s (bchSym2.res.pc.eval s + (tailBase - 0x1000#64))
  have hregs3 : RegsPreserved [.x6, .x7] s s3 := SymState.regsPreserved bchPres2 s _
  have hmem3 : ∀ a, s3.getMem a = s.getMem a := SymState.memEq_of_nil bchMemNil2 s _
  have hult2 : BitVec.ult (hMsgW2 ans) 0xffffd7b576743000#64 = decide ((hMsgW2 ans).toNat < BGS_LIM4) := by
    rw [bv_ult_eq, bgs_lim4_word]
  by_cases hw2 : (hMsgW2 ans).toNat < BGS_LIM4
  · have hs3_pc : s3.pc = tailBase + BitVec.ofNat 64 (4 * 12) := by
      simp only [s3, SymState.toState_pc, bchSym2.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hx5, hm2',
        hult2, hw2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc0 tailBase 0x30#64
    have hs3_x5 : s3.getReg .x5 = 0x1240#64 := (hregs3 .x5 (by decide)).trans hx5
    -- Block 3 (12 steps): check W3 < BGS_LIM4
    have hobl3 : bchSym3.res.obligs s3 := by
      simp only [Result.obligs, bchSym3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, CmpOp.eval, hs3_x5]
      decide
    have hst3 := symRun_reloc bchSym3 bchIndep3 hsub3 s3 hs3_pc hobl3
    set s4 := bchSym3.res.st.toState s3 (bchSym3.res.pc.eval s3 + (tailBase + BitVec.ofNat 64 (4 * 12) - 0x1000#64))
    have hregs4 : RegsPreserved [.x6, .x7] s s4 :=
      hregs3.trans (SymState.regsPreserved bchPres3 s3 _) (fun _ h => h) (by decide)
    have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil bchMemNil3 s3 _ a).trans (hmem3 a)
    have hult3 : BitVec.ult (hMsgW3 ans) 0xffffd7b576743000#64 = decide ((hMsgW3 ans).toNat < BGS_LIM4) := by
      rw [bv_ult_eq, bgs_lim4_word]
    have hs3_m3 : s3.getMem (0x1240#64 + 24#64) = hMsgW3 ans := (hmem3 _).trans hm3'
    by_cases hw3 : (hMsgW3 ans).toNat < BGS_LIM4
    · have hs4_pc : s4.pc = tailBase + BitVec.ofNat 64 (4 * 24) := by
        simp only [s4, SymState.toState_pc, bchSym3.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hs3_x5,
          hs3_m3, hult3, hw3, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hrel := bv_reloc_pc tailBase (BitVec.ofNat 64 (4 * 12)) 0x30#64
        rwa [show BitVec.ofNat 64 (4 * 12) + 0x30#64 = BitVec.ofNat 64 (4 * 24) by decide] at hrel
      have hstOk := symRun_reloc bchSymOk bchIndepOk hsubOk s4 hs4_pc trivial
      set s5 := bchSymOk.res.st.toState s4 (bchSymOk.res.pc.eval s4 + (tailBase + BitVec.ofNat 64 (4 * 24) - 0x1000#64))
      have hregs5 : RegsPreserved [.x6, .x7, .x10] s s5 :=
        hregs4.trans (SymState.regsPreserved bchPresOk s4 _) (by decide) (by decide)
      have hmem5 : ∀ a, s5.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil bchMemNilOk s4 _ a).trans (hmem4 a)
      have hs5_pc : s5.pc = tailBase + BitVec.ofNat 64 (4 * 25) := by
        simp only [s5, SymState.toState_pc, bchSymOk.res, E.eval, BinOp.eval, CmpOp.eval]
        exact bv_reloc_pc tailBase (BitVec.ofNat 64 (4 * 24)) 4#64
      have hstRet := Steps.of_ret htail 25 hretOk_code s5 hs5_pc
      set t := s5.setPC (s5.getReg .x1 &&& ~~~1#64)
      refine ⟨26, 26, t, le_rfl, le_rfl,
        Steps.of_eq (((hst2.trans hst3).trans hstOk).trans hstRet) rfl rfl,
        by change s5.getReg .x1 &&& ~~~1#64 = _; rw [hregs5 .x1 (by decide)],
        by simp [t, s5, bchSymOk.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hw2, hw3],
        hregs5.trans (setPC_regsPreserved [] s5 _) (fun _ h => h) (by simp),
        fun a => by dsimp only [t]; rw [MachineState.getMem_setPC, hmem5]⟩
    · have hs4_pc : s4.pc = tailBase + BitVec.ofNat 64 (4 * 26) := by
        simp only [s4, SymState.toState_pc, bchSym3.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hs3_x5,
          hs3_m3, hult3, hw3, decide_false, Bool.not_false, ↓reduceIte]
        have hrel := bv_reloc_pc tailBase (BitVec.ofNat 64 (4 * 12)) 0x38#64
        rwa [show BitVec.ofNat 64 (4 * 12) + 0x38#64 = BitVec.ofNat 64 (4 * 26) by decide] at hrel
      obtain ⟨t, hstF, htpc, htx10, hrf, hmf⟩ := bch_fail_finish htail s4 hs4_pc
      refine ⟨26, 26, t, le_rfl, le_rfl, Steps.of_eq ((hst2.trans hst3).trans hstF) rfl rfl,
        htpc.trans (congrArg (· &&& ~~~1#64) (hregs4 .x1 (by decide))),
        by simp [htx10, hw3],
        hregs4.trans hrf (by decide) (by decide),
        fun a => (hmf a).trans (hmem4 a)⟩
  · have hs3_pc : s3.pc = tailBase + BitVec.ofNat 64 (4 * 26) := by
      simp only [s3, SymState.toState_pc, bchSym2.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hx5, hm2',
        hult2, hw2, decide_false, Bool.not_false, ↓reduceIte]
      exact bv_reloc_pc0 tailBase 0x68#64
    obtain ⟨t, hstF, htpc, htx10, hrf, hmf⟩ := bch_fail_finish htail s3 hs3_pc
    refine ⟨14, 14, t, by decide, by decide, Steps.of_eq (hst2.trans hstF) rfl rfl,
      htpc.trans (congrArg (· &&& ~~~1#64) (hregs3 .x1 (by decide))),
      by simp [htx10, hw2],
      hregs3.trans hrf (by decide) (by decide),
      fun a => (hmf a).trans (hmem3 a)⟩

/-- Verified relocatable RV64IM specification for `bgs_check_hmsg` in `verifyImage`
    (`47` insns, `≤ 45` steps, `≤ 48` cycles, 0 writes):
    - `a0 = 1` iff `hmsgCarryGateOk ans` (i.e. `(decodeHMsgCarry ans).isSome = true`);
    - `a1 = BitVec.ofNat 64 (gate40 ans / T_GATE)` (the extracted carry payload). -/
theorem bgsCheckHMsgVerify_spec {image : Image} {base : Word}
    (hcode : CodeAt image base bgsCheckHMsgVerifyCode)
    (ans : BitVec 256) (s : MachineState) (hpc : s.pc = base)
    (hm0 : s.getMem ADDR_DIG = hMsgW0 ans)
    (hm1 : s.getMem (ADDR_DIG + 8#64) = hMsgW1 ans)
    (hm2 : s.getMem (ADDR_DIG + 16#64) = hMsgW2 ans)
    (hm3 : s.getMem (ADDR_DIG + 24#64) = hMsgW3 ans) :
    ∃ (k c : Nat) (t : MachineState),
      k ≤ 45 ∧ c ≤ 48 ∧
      Steps image s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (if hmsgCarryGateOk ans then 1#64 else 0#64) ∧
      t.getReg .x11 = BitVec.ofNat 64 (gate40 ans / T_GATE) ∧
      RegsPreserved bgsCheckHMsgVerifyClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub0 : CodeAt image base bchVBlk0 := by simpa [bchVBlk0] using CodeAt.sub hcode 0 15 (by decide)
  have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 15)) bchVBlk1 := CodeAt.sub hcode 15 4 (by decide)
  have htail : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) bchTailCode := by
    have := CodeAt.sub hcode 19 28 (by decide)
    simpa [bchTailCode, List.take_of_length_le (by decide : (bgsCheckHMsgVerifyCode.drop 19).length ≤ 28)] using this
  have hm0' : s.getMem 0x1240#64 = hMsgW0 ans := hm0
  have hm1' : s.getMem 0x1248#64 = hMsgW1 ans := hm1
  have hdiv : rv64_divu ((((hMsgW0 ans) <<< ((37#64 : Word).toNat % 64)) >>> ((37#64 : Word).toNat % 64)) |||
      (((hMsgW1 ans) >>> ((51#64 : Word).toNat % 64)) <<< ((27#64 : Word).toNat % 64))) 15441834#64 =
      BitVec.ofNat 64 (gate40 ans / T_GATE) := by
    rw [hmsg_gate40_bv, bgs_tgate_word]
    exact rv64_divu_ofNat _ _ (lt_trans (hmsg_gate40_lt ans) (by decide)) (by decide) (by decide)
  have hqlt : gate40 ans / T_GATE < 2 ^ 64 := lt_trans (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hmsg_gate40_lt ans)) (by decide)
  have hult0 : BitVec.ult (BitVec.ofNat 64 (gate40 ans / T_GATE)) 71203#64 = decide (gate40 ans / T_GATE < Q_MSG) := by
    rw [bv_ult_eq, bv_ofNat_toNat_of_lt hqlt, bgs_qmsg_word]
  -- Block 0 (15 steps, 18 cycles)
  have hobl0 : bchVSym0.res.obligs s := by simp [Result.obligs, bchVSym0.res, Oblig.all]
  have hst0 := symRun_reloc bchVSym0 bchVIndep0 hsub0 s hpc hobl0
  set s1 := bchVSym0.res.st.toState s (bchVSym0.res.pc.eval s + (base - 0x1000#64))
  have hregs1 : RegsPreserved [.x5, .x6, .x7, .x11] s s1 := SymState.regsPreserved bchVPres0 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bchVMemNil0 s _
  have hs1_x5 : s1.getReg .x5 = 0x1240#64 := by simp [s1, bchVSym0.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval]
  have hs1_x11 : s1.getReg .x11 = BitVec.ofNat 64 (gate40 ans / T_GATE) := by
    simp only [s1, SymState.toState_getReg, bchVSym0.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
      hm0', hm1', hdiv]
  by_cases hg : gate40 ans / T_GATE < Q_MSG
  · have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 15) := by
      simp only [s1, SymState.toState_pc, bchVSym0.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hm0', hm1',
        hdiv, hult0, hg, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc0 base 0x3c#64
    -- Block 1 (4 steps, 4 cycles)
    have hobl1 : bchVSym1.res.obligs s1 := by
      simp only [Result.obligs, bchVSym1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, CmpOp.eval, hs1_x5]
      decide
    have hst1 := symRun_reloc bchVSym1 bchVIndep1 hsub1 s1 hs1_pc hobl1
    set s2 := bchVSym1.res.st.toState s1 (bchVSym1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 15) - 0x1000#64))
    have hregs2 : RegsPreserved [.x5, .x6, .x7, .x11] s s2 :=
      hregs1.trans (SymState.regsPreserved bchVPres1 s1 _) (fun _ h => h) (by decide)
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil bchVMemNil1 s1 _ a).trans (hmem1 a)
    have hs1_m0 : s1.getMem 0x1240#64 = hMsgW0 ans := (hmem1 _).trans hm0'
    have hultP : BitVec.ult (hMsgW0 ans >>> ((55#64 : Word).toNat % 64)) 416#64 =
        decide ((extractPos ans).toNat < POS_LIMIT) := by
      rw [bv_ult_eq, show (416#64 : Word).toNat = 416 from rfl]
      exact decide_eq_decide.mpr (hmsg_pos_word ans)
    have hs2_x11 : s2.getReg .x11 = BitVec.ofNat 64 (gate40 ans / T_GATE) :=
      (SymState.regsPreserved bchVPres1 s1 _ .x11 (by decide)).trans hs1_x11
    by_cases hp : (extractPos ans).toNat < POS_LIMIT
    · have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 19) := by
        simp only [s2, SymState.toState_pc, bchVSym1.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hs1_x5, hs1_m0,
          hultP, hp, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 15)) 0x10#64
        rwa [show BitVec.ofNat 64 (4 * 15) + 0x10#64 = BitVec.ofNat 64 (4 * 19) by decide] at hrel
      have hs2_x5 : s2.getReg .x5 = 0x1240#64 := (SymState.regsPreserved bchVPres1 s1 _ .x5 (by decide)).trans hs1_x5
      obtain ⟨kt, ct, t, hkt, hct, hstT, htpc, htx10, hrt, hmt⟩ :=
        bch_tail_spec htail ans s2 hs2_pc hs2_x5 ((hmem2 _).trans hm2) ((hmem2 _).trans hm3)
      refine ⟨15 + 4 + kt, 18 + 4 + ct, t, by omega, by omega,
        Steps.of_eq ((hst0.trans hst1).trans hstT) (by simp only [bchVSym0.res, bchVSym1.res])
          (by simp only [bchVSym0.res, bchVSym1.res]),
        htpc.trans (congrArg (· &&& ~~~1#64) (hregs2 .x1 (by decide))),
        by rw [htx10]; unfold hmsgCarryGateOk; by_cases h23 : (hMsgW2 ans).toNat < BGS_LIM4 ∧ (hMsgW3 ans).toNat < BGS_LIM4 <;> simp [hg, hp, h23],
        (hrt .x11 (by decide)).trans hs2_x11,
        hregs2.trans hrt (by decide) (by decide),
        fun a => (hmt a).trans (hmem2 a)⟩
    · have hs2_pc : s2.pc = (base + BitVec.ofNat 64 (4 * 19)) + BitVec.ofNat 64 (4 * 26) := by
        simp only [s2, SymState.toState_pc, bchVSym1.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hs1_x5, hs1_m0,
          hultP, hp, decide_false, Bool.not_false, ↓reduceIte]
        have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 15)) 0x78#64
        rw [BitVec.add_assoc]
        rwa [show BitVec.ofNat 64 (4 * 15) + 0x78#64 = BitVec.ofNat 64 (4 * 19) + BitVec.ofNat 64 (4 * 26) by decide] at hrel
      obtain ⟨t, hstF, htpc, htx10, hrf, hmf⟩ := bch_fail_finish htail s2 hs2_pc
      have his : ¬ hmsgCarryGateOk ans := fun h => hp h.2.2.2
      refine ⟨21, 24, t, by decide, by decide,
        Steps.of_eq ((hst0.trans hst1).trans hstF) (by simp only [bchVSym0.res, bchVSym1.res]) (by simp only [bchVSym0.res, bchVSym1.res]),
        htpc.trans (congrArg (· &&& ~~~1#64) (hregs2 .x1 (by decide))),
        by simp [htx10, his],
        (hrf .x11 (by decide)).trans hs2_x11,
        hregs2.trans hrf (by decide) (by decide),
        fun a => (hmf a).trans (hmem2 a)⟩
  · have hs1_pc : s1.pc = (base + BitVec.ofNat 64 (4 * 19)) + BitVec.ofNat 64 (4 * 26) := by
      simp only [s1, SymState.toState_pc, bchVSym0.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hm0', hm1',
        hdiv, hult0, hg, decide_false, Bool.not_false, ↓reduceIte]
      rw [BitVec.add_assoc, show BitVec.ofNat 64 (4 * 19) + BitVec.ofNat 64 (4 * 26) = 0xb4#64 by decide]
      exact bv_reloc_pc0 base 0xb4#64
    obtain ⟨t, hstF, htpc, htx10, hrf, hmf⟩ := bch_fail_finish htail s1 hs1_pc
    have his : ¬ hmsgCarryGateOk ans := fun h => hg h.1
    refine ⟨17, 20, t, by decide, by decide,
      Steps.of_eq (hst0.trans hstF) (by simp only [bchVSym0.res]) (by simp only [bchVSym0.res]),
      htpc.trans (congrArg (· &&& ~~~1#64) (hregs1 .x1 (by decide))),
      by simp [htx10, his],
      (hrf .x11 (by decide)).trans hs1_x11,
      hregs1.trans hrf (by decide) (by decide),
      fun a => (hmf a).trans (hmem1 a)⟩

/-- Verified relocatable RV64IM specification for `bgs_check_hmsg` in `signImage`
    (`53` insns, `≤ 51` steps, `≤ 54` cycles, 0 writes):
    - `a0 = 1` iff `hmsgCarryGateOk ans ∧ gate40 ans / T_GATE = target ((extractPos ans).toNat / 2^28)`
      (i.e. `(decodeHMsgFor target ans).isSome = true`);
    - `a1 = BitVec.ofNat 64 (gate40 ans / T_GATE)`. -/
theorem bgsCheckHMsgSign_spec {image : Image} {base : Word}
    (hcode : CodeAt image base bgsCheckHMsgSignCode)
    (target : Nat → Nat) (ans : BitVec 256) (s : MachineState) (hpc : s.pc = base)
    (hm0 : s.getMem ADDR_DIG = hMsgW0 ans)
    (hm1 : s.getMem (ADDR_DIG + 8#64) = hMsgW1 ans)
    (hm2 : s.getMem (ADDR_DIG + 16#64) = hMsgW2 ans)
    (hm3 : s.getMem (ADDR_DIG + 24#64) = hMsgW3 ans)
    (htab : L3Auth1ModTableAt target s) :
    ∃ (k c : Nat) (t : MachineState),
      k ≤ 51 ∧ c ≤ 54 ∧
      Steps image s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (if hmsgCarryGateOk ans ∧ gate40 ans / T_GATE = target ((extractPos ans).toNat / 2 ^ 28) then 1#64 else 0#64) ∧
      t.getReg .x11 = BitVec.ofNat 64 (gate40 ans / T_GATE) ∧
      RegsPreserved bgsCheckHMsgSignClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub0 : CodeAt image base bchSBlk0 := by simpa [bchSBlk0] using CodeAt.sub hcode 0 15 (by decide)
  have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 15)) bchSBlk1 := CodeAt.sub hcode 15 4 (by decide)
  have hsub1bA : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) bchSBlk1bA := CodeAt.sub hcode 19 4 (by decide)
  have hsub1bB : CodeAt image (base + BitVec.ofNat 64 (4 * 24)) bchSBlk1bB := CodeAt.sub hcode 24 1 (by decide)
  have hlwu_code : bgsCheckHMsgSignCode[23]? = some 0x0003e383#32 := rfl
  have htail : CodeAt image (base + BitVec.ofNat 64 (4 * 25)) bchTailCode := by
    rw [bchTailCode_eq_sign]
    have := CodeAt.sub hcode 25 28 (by decide)
    simpa [List.take_of_length_le (by decide : (bgsCheckHMsgSignCode.drop 25).length ≤ 28)] using this
  have hm0' : s.getMem 0x1240#64 = hMsgW0 ans := hm0
  have hm1' : s.getMem 0x1248#64 = hMsgW1 ans := hm1
  have hdiv : rv64_divu ((((hMsgW0 ans) <<< ((37#64 : Word).toNat % 64)) >>> ((37#64 : Word).toNat % 64)) |||
      (((hMsgW1 ans) >>> ((51#64 : Word).toNat % 64)) <<< ((27#64 : Word).toNat % 64))) 15441834#64 =
      BitVec.ofNat 64 (gate40 ans / T_GATE) := by
    rw [hmsg_gate40_bv, bgs_tgate_word]
    exact rv64_divu_ofNat _ _ (lt_trans (hmsg_gate40_lt ans) (by decide)) (by decide) (by decide)
  have hqlt : gate40 ans / T_GATE < 2 ^ 64 := lt_trans (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hmsg_gate40_lt ans)) (by decide)
  have hult0 : BitVec.ult (BitVec.ofNat 64 (gate40 ans / T_GATE)) 71203#64 = decide (gate40 ans / T_GATE < Q_MSG) := by
    rw [bv_ult_eq, bv_ofNat_toNat_of_lt hqlt, bgs_qmsg_word]
  -- Block 0 (15 steps, 18 cycles)
  have hobl0 : bchSSym0.res.obligs s := by simp [Result.obligs, bchSSym0.res, Oblig.all]
  have hst0 := symRun_reloc bchSSym0 bchSIndep0 hsub0 s hpc hobl0
  set s1 := bchSSym0.res.st.toState s (bchSSym0.res.pc.eval s + (base - 0x1000#64))
  have hregs1 : RegsPreserved [.x5, .x6, .x7, .x11] s s1 := SymState.regsPreserved bchSPres0 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bchSMemNil0 s _
  have hs1_x5 : s1.getReg .x5 = 0x1240#64 := by simp [s1, bchSSym0.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval]
  have hs1_x11 : s1.getReg .x11 = BitVec.ofNat 64 (gate40 ans / T_GATE) := by
    simp only [s1, SymState.toState_getReg, bchSSym0.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
      hm0', hm1', hdiv]
  by_cases hg : gate40 ans / T_GATE < Q_MSG
  · have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 15) := by
      simp only [s1, SymState.toState_pc, bchSSym0.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hm0', hm1',
        hdiv, hult0, hg, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc0 base 0x3c#64
    -- Block 1 (4 steps, 4 cycles)
    have hobl1 : bchSSym1.res.obligs s1 := by
      simp only [Result.obligs, bchSSym1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, CmpOp.eval, hs1_x5]
      decide
    have hst1 := symRun_reloc bchSSym1 bchSIndep1 hsub1 s1 hs1_pc hobl1
    set s2 := bchSSym1.res.st.toState s1 (bchSSym1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 15) - 0x1000#64))
    have hregs2 : RegsPreserved [.x5, .x6, .x7, .x11] s s2 :=
      hregs1.trans (SymState.regsPreserved bchSPres1 s1 _) (fun _ h => h) (by decide)
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil bchSMemNil1 s1 _ a).trans (hmem1 a)
    have hs1_m0 : s1.getMem 0x1240#64 = hMsgW0 ans := (hmem1 _).trans hm0'
    have hultP : BitVec.ult (hMsgW0 ans >>> ((55#64 : Word).toNat % 64)) 416#64 =
        decide ((extractPos ans).toNat < POS_LIMIT) := by
      rw [bv_ult_eq, show (416#64 : Word).toNat = 416 from rfl]
      exact decide_eq_decide.mpr (hmsg_pos_word ans)
    have hs2_x11 : s2.getReg .x11 = BitVec.ofNat 64 (gate40 ans / T_GATE) :=
      (SymState.regsPreserved bchSPres1 s1 _ .x11 (by decide)).trans hs1_x11
    by_cases hp : (extractPos ans).toNat < POS_LIMIT
    · have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 19) := by
        simp only [s2, SymState.toState_pc, bchSSym1.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hs1_x5, hs1_m0,
          hultP, hp, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 15)) 0x10#64
        rwa [show BitVec.ofNat 64 (4 * 15) + 0x10#64 = BitVec.ofNat 64 (4 * 19) by decide] at hrel
      have hs2_x5 : s2.getReg .x5 = 0x1240#64 := (SymState.regsPreserved bchSPres1 s1 _ .x5 (by decide)).trans hs1_x5
      set leaf3 := (extractPos ans).toNat / 2 ^ 28
      have hleaf3_lt : leaf3 < 416 := by unfold leaf3; unfold POS_LIMIT HT_INST at hp; omega
      have hs2_x6 : s2.getReg .x6 = BitVec.ofNat 64 leaf3 := by
        simp only [s2, SymState.toState_getReg, bchSSym1.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs1_x5, hs1_m0]
        exact hmsg_leaf3_word ans
      have haddr_t2 : ((BitVec.ofNat 64 leaf3 >>> ((1#64 : Word).toNat % 64)) <<< ((2#64 : Word).toNat % 64)) + 0x50000#64 =
          ADDR_L3_AUTH1_MOD + BitVec.ofNat 64 (4 * (leaf3 / 2)) := by
        apply BitVec.eq_of_toNat_eq
        change (((BitVec.ofNat 64 leaf3 >>> 1) <<< 2) + 0x50000#64).toNat = _
        rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : leaf3 < 2 ^ 64), Nat.shiftRight_eq_div_pow,
          Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : leaf3 / 2 ^ 1 * 2 ^ 2 < 2 ^ 64),
          show ADDR_L3_AUTH1_MOD = BitVec.ofNat 64 0x50000 from rfl, BitVec.toNat_add,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        rw [show (2 : Nat) ^ 1 = 2 by rfl, show (2 : Nat) ^ 2 = 4 by rfl]; omega
      have hvalid_t2 : accessValid (ADDR_L3_AUTH1_MOD + BitVec.ofNat 64 (4 * (leaf3 / 2))) 4 = true := by
        rw [show ADDR_L3_AUTH1_MOD = BitVec.ofNat 64 0x50000 from rfl, bv_ofNat_add]
        exact accessValid_of_nat _ 4
          (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
          (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      -- Block 1bA (4 steps, 4 cycles): compute t2 = 0x50000 + 4*(leaf3/2)
      have hst1bA := symRun_reloc bchSSym1bA bchSIndep1bA hsub1bA s2 hs2_pc trivial
      set s2a := bchSSym1bA.res.st.toState s2 (bchSSym1bA.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 19) - 0x1000#64))
      have hregs2a : RegsPreserved [.x5, .x6, .x7, .x11, .x28] s s2a :=
        hregs2.trans (SymState.regsPreserved bchSPres1bA s2 _) (by decide) (by decide)
      have hmem2a : ∀ a, s2a.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil bchSMemNil1bA s2 _ a).trans (hmem2 a)
      have hs2a_pc : s2a.pc = base + BitVec.ofNat 64 (4 * 23) := by
        simp only [s2a, SymState.toState_pc, bchSSym1bA.res, E.eval, BinOp.eval, CmpOp.eval]
        have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 19)) 0x10#64
        rwa [show BitVec.ofNat 64 (4 * 19) + 0x10#64 = BitVec.ofNat 64 (4 * 23) by decide] at hrel
      have hs2a_x7 : s2a.getReg .x7 = ADDR_L3_AUTH1_MOD + BitVec.ofNat 64 (4 * (leaf3 / 2)) := by
        simp only [s2a, SymState.toState_getReg, bchSSym1bA.res, RegFile.get, E.eval, BinOp.eval, hs2_x6]
        exact haddr_t2
      have hs2a_x11 : s2a.getReg .x11 = BitVec.ofNat 64 (gate40 ans / T_GATE) :=
        (SymState.regsPreserved bchSPres1bA s2 _ .x11 (by decide)).trans hs2_x11
      have hs2a_x5 : s2a.getReg .x5 = 0x1240#64 :=
        (SymState.regsPreserved bchSPres1bA s2 _ .x5 (by decide)).trans hs2_x5
      -- Word 23 (1 step, 1 cycle): lwu t2, 0(t2)
      have hfetch_lwu : fetch image s2a = some (.base (.LWU .x7 .x7 0#12)) := by
        rw [CodeAt.fetch_at hcode 23 0x0003e383#32 hlwu_code s2a hs2a_pc, decode_lwu_x7_x7_0]
      have hvalid_lwu : accessValid (s2a.getReg .x7 + signExtend12 0#12) 4 = true := by
        rw [hs2a_x7, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]; exact hvalid_t2
      have hstLwu := steps_of_lwu hfetch_lwu hvalid_lwu
      set s2l := (s2a.setReg .x7 ((s2a.getWord32 (s2a.getReg .x7 + signExtend12 0#12)).zeroExtend 64)).setPC (s2a.pc + 4#64)
      have hregs2l : RegsPreserved [.x5, .x6, .x7, .x11, .x28] s s2l := fun r hr => by
        have hne : Reg.x7 ≠ r := fun heq => hr (by simp [← heq])
        rw [show s2l.getReg r = s2a.getReg r by
          simp only [s2l, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s2a .x7 r _ hne]]
        exact hregs2a r hr
      have hmem2l : ∀ a, s2l.getMem a = s.getMem a := fun a => by
        simp only [s2l, MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hmem2a a
      have hs2l_pc : s2l.pc = base + BitVec.ofNat 64 (4 * 24) := by
        simp only [s2l, pc_setPC, hs2a_pc]
        rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
      have hs2l_x7 : s2l.getReg .x7 = BitVec.ofNat 64 (target leaf3) := by
        simp only [s2l, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x7) (by decide), hs2a_x7,
          show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
        have ht := htab leaf3 hleaf3_lt
        have hmw : s2a.getWord32 (ADDR_L3_AUTH1_MOD + BitVec.ofNat 64 (4 * (leaf3 / 2))) =
            s.getWord32 (ADDR_L3_AUTH1_MOD + BitVec.ofNat 64 (4 * (leaf3 / 2))) := by
          unfold MachineState.getWord32; rw [hmem2a]
        rw [hmw]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, ht.1,
          Nat.mod_eq_of_lt (by unfold Q_MSG at *; omega)]
      have hs2l_x11 : s2l.getReg .x11 = BitVec.ofNat 64 (gate40 ans / T_GATE) := by
        simp only [s2l, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s2a .x7 .x11 _ (by decide)]; exact hs2a_x11
      have hs2l_x5 : s2l.getReg .x5 = 0x1240#64 := by
        simp only [s2l, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s2a .x7 .x5 _ (by decide)]; exact hs2a_x5
      -- Block 1bB (1 step, 1 cycle): bne a1, t2, bch_fail
      have hst1bB := symRun_reloc bchSSym1bB bchSIndep1bB hsub1bB s2l hs2l_pc trivial
      set s2b := bchSSym1bB.res.st.toState s2l (bchSSym1bB.res.pc.eval s2l + (base + BitVec.ofNat 64 (4 * 24) - 0x1000#64))
      have hregs2b : RegsPreserved [.x5, .x6, .x7, .x11, .x28] s s2b :=
        hregs2l.trans (SymState.regsPreserved bchSPres1bB s2l _) (fun _ h => h) (by simp)
      have hmem2b : ∀ a, s2b.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil bchSMemNil1bB s2l _ a).trans (hmem2l a)
      have hs2b_x11 : s2b.getReg .x11 = BitVec.ofNat 64 (gate40 ans / T_GATE) :=
        (SymState.regsPreserved bchSPres1bB s2l _ .x11 (by simp)).trans hs2l_x11
      have hne_eq : (BitVec.ofNat 64 (gate40 ans / T_GATE) != BitVec.ofNat 64 (target leaf3)) =
          decide (gate40 ans / T_GATE ≠ target leaf3) := by
        have ht := (htab leaf3 hleaf3_lt).2
        by_cases h : gate40 ans / T_GATE = target leaf3
        · simp [h]
        · have hne : BitVec.ofNat 64 (gate40 ans / T_GATE) ≠ BitVec.ofNat 64 (target leaf3) := by
            intro heq; have h1 := congrArg BitVec.toNat heq
            rw [bv_ofNat_toNat_of_lt hqlt, bv_ofNat_toNat_of_lt (by unfold Q_MSG at *; omega)] at h1
            exact h h1
          simp [h, hne]
      by_cases hpay : gate40 ans / T_GATE = target leaf3
      · have hs2b_pc : s2b.pc = base + BitVec.ofNat 64 (4 * 25) := by
          simp only [s2b, SymState.toState_pc, bchSSym1bB.res, E.eval, CmpOp.eval,
            hs2l_x7, hs2l_x11, hpay, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 24)) 4#64
          rwa [show BitVec.ofNat 64 (4 * 24) + 4#64 = BitVec.ofNat 64 (4 * 25) by decide] at hrel
        have hs2b_x5 : s2b.getReg .x5 = 0x1240#64 := (SymState.regsPreserved bchSPres1bB s2l _ .x5 (by simp)).trans hs2l_x5
        obtain ⟨kt, ct, t, hkt, hct, hstT, htpc, htx10, hrt, hmt⟩ :=
          bch_tail_spec htail ans s2b hs2b_pc hs2b_x5 ((hmem2b _).trans hm2) ((hmem2b _).trans hm3)
        refine ⟨15 + 4 + 6 + kt, 18 + 4 + 6 + ct, t, by omega, by omega,
          Steps.of_eq (((((hst0.trans hst1).trans hst1bA).trans hstLwu).trans hst1bB).trans hstT)
            (by simp only [bchSSym0.res, bchSSym1.res, bchSSym1bA.res, bchSSym1bB.res])
            (by simp only [bchSSym0.res, bchSSym1.res, bchSSym1bA.res, bchSSym1bB.res]),
          htpc.trans (congrArg (· &&& ~~~1#64) (hregs2b .x1 (by decide))),
          by rw [htx10]; by_cases h23 : (hMsgW2 ans).toNat < BGS_LIM4 ∧ (hMsgW3 ans).toNat < BGS_LIM4
             · rw [if_pos h23, if_pos ⟨⟨hg, h23.1, h23.2, hp⟩, hpay⟩]
             · rw [if_neg h23, if_neg (fun h => h23 ⟨h.1.2.1, h.1.2.2.1⟩)],
          (hrt .x11 (by decide)).trans hs2b_x11,
          hregs2b.trans hrt (by decide) (by decide),
          fun a => (hmt a).trans (hmem2b a)⟩
      · have hs2b_pc : s2b.pc = (base + BitVec.ofNat 64 (4 * 25)) + BitVec.ofNat 64 (4 * 26) := by
          simp only [s2b, SymState.toState_pc, bchSSym1bB.res, E.eval, CmpOp.eval,
            hs2l_x7, hs2l_x11, hne_eq, hpay, ne_eq, not_false_eq_true,
            decide_true, ↓reduceIte]
          have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 24)) 0x6c#64
          rw [BitVec.add_assoc]
          rwa [show BitVec.ofNat 64 (4 * 24) + 0x6c#64 = BitVec.ofNat 64 (4 * 25) + BitVec.ofNat 64 (4 * 26) by decide] at hrel
        obtain ⟨t, hstF, htpc, htx10, hrf, hmf⟩ := bch_fail_finish htail s2b hs2b_pc
        have hpay' : ¬ (gate40 ans / T_GATE = target ((extractPos ans).toNat / 2 ^ 28)) := hpay
        refine ⟨27, 30, t, by decide, by decide,
          Steps.of_eq (((((hst0.trans hst1).trans hst1bA).trans hstLwu).trans hst1bB).trans hstF)
            (by simp only [bchSSym0.res, bchSSym1.res, bchSSym1bA.res, bchSSym1bB.res])
            (by simp only [bchSSym0.res, bchSSym1.res, bchSSym1bA.res, bchSSym1bB.res]),
          htpc.trans (congrArg (· &&& ~~~1#64) (hregs2b .x1 (by decide))),
          by rw [htx10, if_neg (fun h => hpay h.2)],
          (hrf .x11 (by decide)).trans hs2b_x11,
          hregs2b.trans hrf (by decide) (by decide),
          fun a => (hmf a).trans (hmem2b a)⟩
    · have hs2_pc : s2.pc = (base + BitVec.ofNat 64 (4 * 25)) + BitVec.ofNat 64 (4 * 26) := by
        simp only [s2, SymState.toState_pc, bchSSym1.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hs1_x5, hs1_m0,
          hultP, hp, decide_false, Bool.not_false, ↓reduceIte]
        have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 15)) 0x90#64
        rw [BitVec.add_assoc]
        rwa [show BitVec.ofNat 64 (4 * 15) + 0x90#64 = BitVec.ofNat 64 (4 * 25) + BitVec.ofNat 64 (4 * 26) by decide] at hrel
      obtain ⟨t, hstF, htpc, htx10, hrf, hmf⟩ := bch_fail_finish htail s2 hs2_pc
      have his : ¬ hmsgCarryGateOk ans := fun h => hp h.2.2.2
      refine ⟨21, 24, t, by decide, by decide,
        Steps.of_eq ((hst0.trans hst1).trans hstF) (by simp only [bchSSym0.res, bchSSym1.res]) (by simp only [bchSSym0.res, bchSSym1.res]),
        htpc.trans (congrArg (· &&& ~~~1#64) (hregs2 .x1 (by decide))),
        by simp [htx10, his],
        (hrf .x11 (by decide)).trans hs2_x11,
        hregs2.trans hrf (by decide) (by decide),
        fun a => (hmf a).trans (hmem2 a)⟩
  · have hs1_pc : s1.pc = (base + BitVec.ofNat 64 (4 * 25)) + BitVec.ofNat 64 (4 * 26) := by
      simp only [s1, SymState.toState_pc, bchSSym0.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hm0', hm1',
        hdiv, hult0, hg, decide_false, Bool.not_false, ↓reduceIte]
      rw [BitVec.add_assoc, show BitVec.ofNat 64 (4 * 25) + BitVec.ofNat 64 (4 * 26) = 0xcc#64 by decide]
      exact bv_reloc_pc0 base 0xcc#64
    obtain ⟨t, hstF, htpc, htx10, hrf, hmf⟩ := bch_fail_finish htail s1 hs1_pc
    have his : ¬ hmsgCarryGateOk ans := fun h => hg h.1
    refine ⟨17, 20, t, by decide, by decide,
      Steps.of_eq (hst0.trans hstF) (by simp only [bchSSym0.res]) (by simp only [bchSSym0.res]),
      htpc.trans (congrArg (· &&& ~~~1#64) (hregs1 .x1 (by decide))),
      by simp [htx10, his],
      (hrf .x11 (by decide)).trans hs1_x11,
      hregs1.trans hrf (by decide) (by decide),
      fun a => (hmf a).trans (hmem1 a)⟩

/-! ============================================================================
    SECTION 4: `bgs_extract_ranks` (`55` insns, `160` steps, `214` cycles, D180 select-table lookup)
    ============================================================================ -/

/-- Exact set of registers clobbered by `bgs_extract_ranks`. -/
def bgsExtractRanksClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x13, .x28, .x29, .x30, .x31]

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

/-- A 2-aligned halfword is its two bytes (little endian). -/
theorem getHalfword_toNat_bytes (s : MachineState) (a : Word) (ha : a.toNat % 2 = 0) :
    (s.getHalfword a).toNat = (s.getByte a).toNat + 256 * (s.getByte (a + 1#64)).toNat := by
  have hlt := a.isLt
  have h1 : (a.toNat + 1) % 2 ^ 64 = a.toNat + 1 := Nat.mod_eq_of_lt (by omega)
  have hal : alignToDword (a + 1#64) = alignToDword a := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, alignToDword_toNat, BitVec.toNat_add, show (1#64 : Word).toNat = 1 from rfl, h1]
    omega
  have hbo : byteOffset (a + 1#64) = byteOffset a + 1 := by
    rw [byteOffset_eq, byteOffset_eq, BitVec.toNat_add, show (1#64 : Word).toNat = 1 from rfl, h1]; omega
  unfold MachineState.getHalfword MachineState.getByte
  rw [hal, hbo, byteOffset_eq]
  generalize s.getMem (alignToDword a) = w
  simp only [extractHalfword, extractByte, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hb : a.toNat % 8 / 2 * 16 = a.toNat % 8 * 8 := by omega
  rw [hb, show (a.toNat % 8 + 1) * 8 = a.toNat % 8 * 8 + 8 by ring, pow_add, ← Nat.div_div_eq_div_mul]
  generalize w.toNat / 2 ^ (a.toNat % 8 * 8) = x
  omega

/-- The select-table halfword the lookup loop loads for rank `k` (`lhu` at `SEL_BASE + 2k`). -/
theorem SelTableAt.getHalfword_sel {s : MachineState} (h : SelTableAt s) (k : Nat) (hk : k < 5352) :
    (s.getHalfword (SEL_BASE + BitVec.ofNat 64 (2 * k))).toNat = d180Sel k := by
  rw [getHalfword_toNat_bytes s _ (by rw [sel_addr_toNat _ (by omega)]; unfold SEL_LO; omega),
    BitVec.add_assoc, show BitVec.ofNat 64 (2 * k) + 1#64 = BitVec.ofNat 64 (2 * k + 1) by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add],
    h (2 * k) (by omega), h (2 * k + 1) (by omega)]
  rfl

private theorem d180Sel_lt (k : Nat) : d180Sel k < 2 ^ 16 := by
  unfold d180Sel
  have h1 := (d180SelData.getD (2 * k) 0#8).isLt
  have h2 := (d180SelData.getD (2 * k + 1) 0#8).isLt
  omega

private def berBlkP  : List (BitVec 32) := (bgsExtractRanksCode.drop 43).take 2
private def berBlkM1 : List (BitVec 32) := (bgsExtractRanksCode.drop 45).take 3
private def berBlkM2 : List (BitVec 32) := (bgsExtractRanksCode.drop 49).take 2
private def berBlkM3 : List (BitVec 32) := (bgsExtractRanksCode.drop 53).take 1
shrincs_block berSymP := symRun {} berBlkP 0x1000#64 4
shrincs_block berSymM1 := symRun {} berBlkM1 0x1000#64 4
shrincs_block berSymM2 := symRun {} berBlkM2 0x1000#64 4
shrincs_block berSymM3 := symRun {} berBlkM3 0x1000#64 4

private theorem berIndepP : allPcIndep berBlkP = true := rfl
private theorem berPresP : regFilePreserved [.x13] berSymP.res.st.regs = true := rfl
private theorem berMemNilP : berSymP.res.st.mem = [] := rfl
private theorem berIndepM1 : allPcIndep berBlkM1 = true := rfl
private theorem berIndepM2 : allPcIndep berBlkM2 = true := rfl
private theorem berIndepM3 : allPcIndep berBlkM3 = true := rfl
private theorem berPresM1 : regFilePreserved [.x11, .x29] berSymM1.res.st.regs = true := rfl
private theorem berPresM2 : regFilePreserved [.x31] berSymM2.res.st.regs = true := rfl
private theorem berPresM3 : regFilePreserved [] berSymM3.res.st.regs = true := rfl
private theorem berMemNilM1 : berSymM1.res.st.mem = [] := rfl
private theorem berMemNilM2 : berSymM2.res.st.mem = [] := rfl
private theorem berMemNilM3 : berSymM3.res.st.mem = [] := rfl

private theorem decode_lhu_x31_x11_0 : decodeInstruction 0x0005df83#32 = some (.base (.LHU .x31 .x11 0#12)) := rfl
private theorem decode_lhu_x31_x31_0 : decodeInstruction 0x000fdf83#32 = some (.base (.LHU .x31 .x31 0#12)) := rfl

set_option maxRecDepth 4000 in
private theorem ber_m_loop {image : Image} {base : Word}
    (hcode : CodeAt image base bgsExtractRanksCode)
    (hsubM1 : CodeAt image (base + BitVec.ofNat 64 (4 * 45)) berBlkM1)
    (hsubM2 : CodeAt image (base + BitVec.ofNat 64 (4 * 49)) berBlkM2)
    (hsubM3 : CodeAt image (base + BitVec.ofNat 64 (4 * 53)) berBlkM3)
    (rk : Nat → Nat) (hrk : ∀ i < 8, rk i < BGS_NP) :
    ∀ (n : Nat) (s : MachineState), 1 ≤ n → n ≤ 8 →
      s.pc = base + BitVec.ofNat 64 (4 * 45) →
      s.getReg .x6 = ADDR_RANKS →
      s.getReg .x13 = SEL_BASE →
      s.getReg .x29 = BitVec.ofNat 64 n →
      (∀ i < n, (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat = rk i) →
      (∀ i, n ≤ i → i < 8 → (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat = d180Sel (rk i)) →
      SelTableAt s →
      ∃ t : MachineState,
        Steps image s (9 * n) (9 * n) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 54) ∧
        (∀ i < 8, (t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat = d180Sel (rk i)) ∧
        RegsPreserved [.x11, .x29, .x31] s t ∧
        MemEqOutside bgsExtractRanksMem s t := by
  have hlhu1_code : bgsExtractRanksCode[48]? = some 0x0005df83#32 := rfl
  have hlhu2_code : bgsExtractRanksCode[51]? = some 0x000fdf83#32 := rfl
  have hsh_code : bgsExtractRanksCode[52]? = some 0x01f59023#32 := rfl
  intro n
  induction n with
  | zero => intro s h1 _; omega
  | succ n ih =>
    intro s _ hn8 hpc hx6 hx13 hx29 hlo hhi hsel
    have hrkn : rk n < BGS_NP := hrk n (by omega)
    have hrkn' : rk n < 5352 := by unfold BGS_NP at hrkn; exact hrkn
    -- 1. M1 (3 steps): x29 := n, x11 := ADDR_RANKS + 2n
    have hst1 := symRun_reloc berSymM1 berIndepM1 hsubM1 s hpc trivial
    set s1 := berSymM1.res.st.toState s (berSymM1.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 45) - 0x1000#64))
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil berMemNilM1 s _
    have hregs1 : RegsPreserved [.x11, .x29] s s1 := SymState.regsPreserved berPresM1 s _
    have hdec : BitVec.ofNat 64 (n + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 n := bv_ofNat_add_neg1 (by omega)
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 48) := by
      simp only [s1, SymState.toState_pc, berSymM1.res, E.eval]
      have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 45)) 0xc#64
      rwa [show BitVec.ofNat 64 (4 * 45) + 0xc#64 = BitVec.ofNat 64 (4 * 48) by decide] at hrel
    have hs1_x29 : s1.getReg .x29 = BitVec.ofNat 64 n := by
      simp only [s1, SymState.toState_getReg, berSymM1.res, RegFile.get, E.eval, BinOp.eval, hx29, hdec]
    have hs1_x11 : s1.getReg .x11 = ADDR_RANKS + BitVec.ofNat 64 (2 * n) := by
      simp only [s1, SymState.toState_getReg, berSymM1.res, RegFile.get, E.eval, BinOp.eval, hx6, hx29, hdec]
      rw [show (1#64 : Word).toNat % 64 = 1 from rfl, bv_ofNat_shl n 1]
      congr 2; omega
    -- 2. lhu x31, 0(x11) (1 step): x31 := rk n
    have hf_lhu : fetch image s1 = some (.base (.LHU .x31 .x11 0#12)) := by
      rw [CodeAt.fetch_at hcode 48 _ hlhu1_code s1 hs1_pc, decode_lhu_x31_x11_0]
    have haddr1 : s1.getReg .x11 + signExtend12 0#12 = ADDR_RANKS + BitVec.ofNat 64 (2 * n) := by
      rw [hs1_x11, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
    have hst2 := Steps.of_lhu hf_lhu (by rw [haddr1]; exact accessValid_ranks_hw (by omega))
    set s2 := (s1.setReg .x31 ((s1.getHalfword (s1.getReg .x11 + signExtend12 0#12)).zeroExtend 64)).setPC (s1.pc + 4#64)
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => by
      simp only [s2, MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hmem1 a
    have hregs2 : RegsPreserved [.x11, .x29, .x31] s s2 :=
      hregs1.trans ((setReg_regsPreserved (clob := [.x11, .x29, .x31]) (by decide) s1 _).trans (setPC_regsPreserved [] _ _)
        (fun _ h => h) (by simp)) (by simp) (by simp)
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 49) := by
      change s1.pc + 4#64 = _; rw [hs1_pc, BitVec.add_assoc]; rfl
    have hs2_x31 : s2.getReg .x31 = BitVec.ofNat 64 (rk n) := by
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr1]
      apply BitVec.eq_of_toNat_eq
      rw [bv_zeroExtend16_toNat, bv_ofNat_toNat_of_lt (by omega)]
      have := hlo n (by omega)
      unfold MachineState.getHalfword at this ⊢; rw [hmem1]; exact this
    have hs2_x11 : s2.getReg .x11 = ADDR_RANKS + BitVec.ofNat 64 (2 * n) := by
      simp only [s2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x31 .x11 _ (by decide)]
      exact hs1_x11
    -- 3. M2 (2 steps): x31 := (x31 <<< 1) + x13 = SEL_BASE + 2 rk n
    have hst3 := symRun_reloc berSymM2 berIndepM2 hsubM2 s2 hs2_pc trivial
    set s3 := berSymM2.res.st.toState s2 (berSymM2.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 49) - 0x1000#64))
    have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil berMemNilM2 s2 _ a).trans (hmem2 a)
    have hregs3 : RegsPreserved [.x11, .x29, .x31] s s3 :=
      hregs2.trans (SymState.regsPreserved berPresM2 s2 _) (fun _ h => h) (by decide)
    have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 51) := by
      simp only [s3, SymState.toState_pc, berSymM2.res, E.eval]
      have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 49)) 0x8#64
      rwa [show BitVec.ofNat 64 (4 * 49) + 0x8#64 = BitVec.ofNat 64 (4 * 51) by decide] at hrel
    have hs3_x31 : s3.getReg .x31 = SEL_BASE + BitVec.ofNat 64 (2 * rk n) := by
      have hx13' : s2.getReg .x13 = SEL_BASE := (hregs2 .x13 (by decide)).trans hx13
      simp only [s3, SymState.toState_getReg, berSymM2.res, RegFile.get, E.eval, BinOp.eval, hs2_x31, hx13']
      rw [show (1#64 : Word).toNat % 64 = 1 from rfl, bv_ofNat_shl (rk n) 1, BitVec.add_comm]
      congr 2; omega
    have hs3_x11 : s3.getReg .x11 = ADDR_RANKS + BitVec.ofNat 64 (2 * n) :=
      (SymState.regsPreserved berPresM2 s2 _ .x11 (by decide)).trans hs2_x11
    -- 4. lhu x31, 0(x31) (1 step): x31 := d180Sel (rk n)
    have hf_lhu2 : fetch image s3 = some (.base (.LHU .x31 .x31 0#12)) := by
      rw [CodeAt.fetch_at hcode 51 _ hlhu2_code s3 hs3_pc, decode_lhu_x31_x31_0]
    have haddr3 : s3.getReg .x31 + signExtend12 0#12 = SEL_BASE + BitVec.ofNat 64 (2 * rk n) := by
      rw [hs3_x31, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
    have hst4 := Steps.of_lhu hf_lhu2 (by
      rw [haddr3]
      exact accessValid_of_nat _ 2
        (by rw [sel_addr_toNat _ (by omega)]; unfold SEL_LO; simp [MEMORY_BYTES]; omega)
        (by rw [sel_addr_toNat _ (by omega)]; unfold SEL_LO; omega))
    set s4 := (s3.setReg .x31 ((s3.getHalfword (s3.getReg .x31 + signExtend12 0#12)).zeroExtend 64)).setPC (s3.pc + 4#64)
    have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a => by
      simp only [s4, MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hmem3 a
    have hregs4 : RegsPreserved [.x11, .x29, .x31] s s4 :=
      hregs3.trans ((setReg_regsPreserved (clob := [.x11, .x29, .x31]) (by decide) s3 _).trans (setPC_regsPreserved [] _ _)
        (fun _ h => h) (by simp)) (fun _ h => h) (by simp)
    have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 52) := by
      change s3.pc + 4#64 = _; rw [hs3_pc, BitVec.add_assoc]; rfl
    have hsel3 : SelTableAt s3 := hsel.of_getMem_eq fun a _ => hmem3 a
    have hs4_x31 : s4.getReg .x31 = BitVec.ofNat 64 (d180Sel (rk n)) := by
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr3]
      apply BitVec.eq_of_toNat_eq
      rw [bv_zeroExtend16_toNat, SelTableAt.getHalfword_sel hsel3 (rk n) hrkn',
        bv_ofNat_toNat_of_lt (lt_trans (d180Sel_lt _) (by decide))]
    have hs4_x11 : s4.getReg .x11 = ADDR_RANKS + BitVec.ofNat 64 (2 * n) := by
      simp only [s4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s3 .x31 .x11 _ (by decide)]
      exact hs3_x11
    -- 5. sh x31, 0(x11) (1 step): RANKS[n] := d180Sel (rk n)
    have hf_sh : fetch image s4 = some (.base (.SH .x11 .x31 0#12)) := by
      rw [CodeAt.fetch_at hcode 52 _ hsh_code s4 hs4_pc, decode_sh_x11_x31_0]
    have haddr4 : s4.getReg .x11 + signExtend12 0#12 = ADDR_RANKS + BitVec.ofNat 64 (2 * n) := by
      rw [hs4_x11, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
    have hst5 := Steps.of_sh hf_sh (by rw [haddr4]; exact accessValid_ranks_hw (by omega))
    set s5 := (s4.setHalfword (s4.getReg .x11 + signExtend12 0#12) ((s4.getReg .x31).truncate 16)).setPC
      (s4.pc + 4#64)
    have hregs5 : RegsPreserved [.x11, .x29, .x31] s s5 :=
      hregs4.trans ((setHalfword_regsPreserved [] s4 _ _).trans (setPC_regsPreserved [] _ _)
        (fun _ h => h) (by simp)) (fun _ h => h) (by simp)
    have hmem5 : MemEqOutside bgsExtractRanksMem s s5 := fun a ha => by
      have h1 := setHalfword_ranks_mem s4 (idx := n) (by omega) ((s4.getReg .x31).truncate 16) a ha
      simp only [s5, MachineState.getMem_setPC, haddr4]
      exact h1.trans (hmem4 a)
    have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 53) := by
      change s4.pc + 4#64 = _; rw [hs4_pc, BitVec.add_assoc]; rfl
    have hs5_hw : ∀ i < 8, (s5.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat =
        if i = n then d180Sel (rk n) else (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat := by
      intro i hi
      simp only [s5, getHalfword_setPC, haddr4]
      by_cases hin : i = n
      · subst hin
        rw [if_pos rfl, getHalfword_setHalfword_eq, hs4_x31, bv_truncate16_ofNat_toNat (d180Sel_lt _)]
      · rw [if_neg hin, getHalfword_setHalfword_ne _ _ _ _
          (by rw [show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
          (by rw [show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
          (ranks_addr_ne hi (by omega) hin)]
        unfold MachineState.getHalfword; rw [hmem4]
    have hs4_x29 : s4.getReg .x29 = BitVec.ofNat 64 n := by
      simp only [s4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s3 .x31 .x29 _ (by decide)]
      refine (SymState.regsPreserved berPresM2 s2 _ .x29 (by decide)).trans ?_
      simp only [s2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x31 .x29 _ (by decide)]
      exact hs1_x29
    have hs5_x29 : s5.getReg .x29 = BitVec.ofNat 64 n := by
      have := (setHalfword_regsPreserved [] s4 (s4.getReg .x11 + signExtend12 0#12)
        ((s4.getReg .x31).truncate 16)) .x29 (by simp)
      simp only [s5, MachineState.getReg_setPC]; rw [this, hs4_x29]
    have hst_pre : Steps image s 8 8 s5 :=
      Steps.of_eq ((((hst1.trans hst2).trans hst3).trans hst4).trans hst5) rfl rfl
    -- 6. M3 (1 step): bnez x29, ber_m
    have hst6 := symRun_reloc berSymM3 berIndepM3 hsubM3 s5 hs5_pc trivial
    set s6 := berSymM3.res.st.toState s5 (berSymM3.res.pc.eval s5 + (base + BitVec.ofNat 64 (4 * 53) - 0x1000#64))
    have hmem6_eq : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil berMemNilM3 s5 _
    have hregs6 : RegsPreserved [.x11, .x29, .x31] s s6 :=
      hregs5.trans (SymState.regsPreserved berPresM3 s5 _) (fun _ h => h) (by decide)
    have hmem6 : MemEqOutside bgsExtractRanksMem s s6 := fun a ha => (hmem6_eq a).trans (hmem5 a ha)
    have hs6_hw : ∀ i < 8, (s6.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat =
        if i = n then d180Sel (rk n) else (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat := by
      intro i hi; unfold MachineState.getHalfword; rw [hmem6_eq]; exact hs5_hw i hi
    cases n with
    | zero =>
      have hs6_pc : s6.pc = base + BitVec.ofNat 64 (4 * 54) := by
        simp only [s6, SymState.toState_pc, berSymM3.res, E.eval, BinOp.eval, CmpOp.eval, hs5_x29]
        simp only [show (BitVec.ofNat 64 0 != 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 53)) 0x4#64
      refine ⟨s6, Steps.of_eq (hst_pre.trans hst6) rfl rfl, hs6_pc, ?_, hregs6, hmem6⟩
      intro i hi
      rw [hs6_hw i hi]
      split_ifs with hin
      · subst hin; rfl
      · exact hhi i (by omega) hi
    | succ n' =>
      have hne0 : (BitVec.ofNat 64 (n' + 1) != 0#64) = true := by
        rw [bne_iff_ne]; intro h
        have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this
      have hs6_pc : s6.pc = base + BitVec.ofNat 64 (4 * 45) := by
        simp only [s6, SymState.toState_pc, berSymM3.res, E.eval, BinOp.eval, CmpOp.eval, hs5_x29, hne0, ↓reduceIte]
        have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 53)) 0xffffffffffffffe0#64
        rw [show BitVec.ofNat 64 (4 * 53) + 0xffffffffffffffe0#64 = BitVec.ofNat 64 (4 * 45) by decide] at hrel
        exact hrel
      have hs6_x29 : s6.getReg .x29 = BitVec.ofNat 64 (n' + 1) :=
        (SymState.regsPreserved berPresM3 s5 _ .x29 (by decide)).trans hs5_x29
      obtain ⟨t, hst', htpc, htw, hregs', hmem'⟩ :=
        ih s6 (by omega) (by omega) hs6_pc ((hregs6 .x6 (by decide)).trans hx6)
          ((hregs6 .x13 (by decide)).trans hx13) hs6_x29
          (fun i hi => by rw [hs6_hw i (by omega), if_neg (by omega)]; exact hlo i (by omega))
          (fun i hi1 hi2 => by
            rw [hs6_hw i hi2]
            split_ifs with hin
            · subst hin; rfl
            · exact hhi i (by omega) hi2)
          (hsel.of_memEqOutside hmem6 (by
            intro rng hrng; simp only [bgsExtractRanksMem, List.mem_singleton] at hrng; subst hrng
            unfold SEL_LO; decide))
      refine ⟨t, Steps.of_eq ((hst_pre.trans hst6).trans hst') (by simp only [berSymM3.res]; omega)
          (by simp only [berSymM3.res]; omega), htpc, htw,
        hregs6.trans hregs' (fun _ h => h) (fun _ h => h), hmem6.trans hmem'⟩

/-- `rk` view of the `8` extracted rank indices (`0` past index `7`). -/
def extractRankNat (ans : BitVec 256) (i : Nat) : Nat :=
  if h : i < BGS_R then (extractRank ans ⟨i, h⟩).val else 0

/-- Verified relocatable RV64IM specification for `bgs_extract_ranks` (`55` insns): writes the `8` rank
    indices `k_s` (base-`5352` digits of `W2 mod 5352^4`, `W3 mod 5352^4`) as `u16` to `ADDR_RANKS + 2s`, then
    replaces each by its D180 select-table entry `d180Sel k_s = (d180SelFin k_s).val` (`lhu` at
    `SEL_BASE + 2 k_s`), so `RANKS[s]` is the `bgsUnrank` rank of `d180Unrank k_s`. No rejection, no return
    value (`a0` is clobbered). Exactly `160` steps and `214` cycles (`18` `remu`/`divu`). -/
theorem bgsExtractRanks_spec {image : Image} {base : Word}
    (hcode : CodeAt image base bgsExtractRanksCode)
    (ans : BitVec 256) (s : MachineState) (hpc : s.pc = base)
    (hm2 : s.getMem (ADDR_DIG + 16#64) = hMsgW2 ans)
    (hm3 : s.getMem (ADDR_DIG + 24#64) = hMsgW3 ans)
    (hsel : SelTableAt s) :
    ∃ t : MachineState,
      Steps image s 160 214 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ idx : Fin BGS_R,
        (t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx.val))).toNat = (d180SelFin (extractRank ans idx)).val) ∧
      RegsPreserved bgsExtractRanksClob s t ∧
      MemEqOutside bgsExtractRanksMem s t := by
  have hsh0_code : bgsExtractRanksCode[21]? = some 0x01f59023#32 := rfl
  have hsh1_code : bgsExtractRanksCode[39]? = some 0x01f59023#32 := rfl
  have hret_code : bgsExtractRanksCode[54]? = some 0x00008067#32 := rfl
  have hsubInit0 : CodeAt image base berBlkInit0 := by simpa [berBlkInit0] using CodeAt.sub hcode 0 18 (by decide)
  have hsubL0A   : CodeAt image (base + BitVec.ofNat 64 (4 * 18)) berBlkL0A := CodeAt.sub hcode 18 3 (by decide)
  have hsubL0B   : CodeAt image (base + BitVec.ofNat 64 (4 * 22)) berBlkL0B := CodeAt.sub hcode 22 3 (by decide)
  have hsubMid   : CodeAt image (base + BitVec.ofNat 64 (4 * 25)) berBlkMid := CodeAt.sub hcode 25 11 (by decide)
  have hsubL1A   : CodeAt image (base + BitVec.ofNat 64 (4 * 36)) berBlkL0A := by
    rw [show berBlkL0A = berBlkL1A from rfl]; exact CodeAt.sub hcode 36 3 (by decide)
  have hsubL1B   : CodeAt image (base + BitVec.ofNat 64 (4 * 40)) berBlkL0B := by
    rw [show berBlkL0B = berBlkL1B from rfl]; exact CodeAt.sub hcode 40 3 (by decide)
  have hsubP     : CodeAt image (base + BitVec.ofNat 64 (4 * 43)) berBlkP := CodeAt.sub hcode 43 2 (by decide)
  have hsubM1    : CodeAt image (base + BitVec.ofNat 64 (4 * 45)) berBlkM1 := CodeAt.sub hcode 45 3 (by decide)
  have hsubM2    : CodeAt image (base + BitVec.ofNat 64 (4 * 49)) berBlkM2 := CodeAt.sub hcode 49 2 (by decide)
  have hsubM3    : CodeAt image (base + BitVec.ofNat 64 (4 * 53)) berBlkM3 := CodeAt.sub hcode 53 1 (by decide)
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
  -- 5. berBlkP (2 steps): x13 := SEL_BASE
  have hstP := symRun_reloc berSymP berIndepP hsubP s4 hs4_pc trivial
  set s5 := berSymP.res.st.toState s4 (berSymP.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 43) - 0x1000#64))
  have hmem5_eq : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil berMemNilP s4 _
  have hregs5 : RegsPreserved bgsExtractRanksClob s s5 :=
    hregs4.trans (SymState.regsPreserved berPresP s4 _) (fun _ h => h) (by decide)
  have hmem5 : MemEqOutside bgsExtractRanksMem s s5 := fun a ha => (hmem5_eq a).trans (hmem4 a ha)
  have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 45) := by
    simp only [s5, SymState.toState_pc, berSymP.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 43)) 0x8#64
  have hs5_x13 : s5.getReg .x13 = SEL_BASE := by simp [s5, berSymP.res, RegFile.get, E.eval, SEL_BASE]
  have hs5_x6 : s5.getReg .x6 = ADDR_RANKS :=
    (SymState.regsPreserved berPresP s4 _ .x6 (by decide)).trans ((hregsL1 .x6 (by decide)).trans hs3_x6)
  have hs5_x29 : s5.getReg .x29 = BitVec.ofNat 64 8 :=
    (SymState.regsPreserved berPresP s4 _ .x29 (by decide)).trans hs4_x29
  have hrk : ∀ i < 8, extractRankNat ans i < BGS_NP := fun i hi => by
    unfold extractRankNat; rw [dif_pos (by unfold BGS_R; omega)]; exact (extractRank ans _).isLt
  have hhw5 : ∀ i < 8, (s5.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat = extractRankNat ans i := by
    intro i hi
    unfold extractRankNat; rw [dif_pos (by unfold BGS_R; omega)]
    unfold MachineState.getHalfword; rw [hmem5_eq]
    exact hranks4 ⟨i, by unfold BGS_R; omega⟩
  have hsel5 : SelTableAt s5 := hsel.of_memEqOutside hmem5 (by
    intro rng hrng; simp only [bgsExtractRanksMem, List.mem_singleton] at hrng; subst hrng; unfold SEL_LO; decide)
  -- 6. Select-table lookup loop (72 steps = cycles)
  obtain ⟨t6, hstM, ht6pc, ht6hw, hregsM, hmemM⟩ :=
    ber_m_loop hcode hsubM1 hsubM2 hsubM3 (extractRankNat ans) hrk 8 s5
      (by decide) le_rfl hs5_pc hs5_x6 hs5_x13 hs5_x29 hhw5 (fun i h1 h2 => by omega) hsel5
  -- 7. ret
  have hstRet := Steps.of_ret hcode 54 hret_code t6 ht6pc
  refine ⟨t6.setPC (t6.getReg .x1 &&& ~~~1#64),
    Steps.of_eq ((((((hstInit0.trans hstL0).trans hstMid).trans hstL1).trans hstP).trans hstM).trans hstRet)
      (by simp only [berSymInit0.res, berSymMid.res, berSymP.res])
      (by simp only [berSymInit0.res, berSymMid.res, berSymP.res]),
    by change t6.getReg .x1 &&& ~~~1#64 = _; rw [hregsM .x1 (by decide), hregs5 .x1 (by decide)], ?_,
    (hregs5.trans hregsM (fun _ h => h) (by decide)).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp),
    fun a ha => by rw [MachineState.getMem_setPC]; exact (hmemM a ha).trans (hmem5 a ha)⟩
  intro idx
  rw [getHalfword_setPC, ht6hw idx.val idx.isLt]
  unfold extractRankNat; rw [dif_pos idx.isLt]
  exact d180SelByte_d180SelFin _


end ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
