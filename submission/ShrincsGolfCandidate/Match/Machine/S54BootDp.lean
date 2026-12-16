import ShrincsGolfCandidate.Match.Machine.S54BootNtt
import ShrincsGolfCandidate.Match.Machine.WotsDpTab
import ShrincsGolfCandidate.Match.Machine.WotsDpRows
import ShrincsGolfCandidate.Match.Machine.S54BootRle
import ShrincsGolfCandidate.Match.Machine.S54BootEg

/-! # In-Place Copy + Palindromic DP Boot Synthesizer (`S54BootDp`)

Proves that the Sign boot synthesizer (`318` words):
1. Copies the `8,400 B` mid-section (`Lower.books ++ fTables ++ offerBytes ++ fold_odd ++ fold_even`)
   from `[0xffaea0 .. 0xffcf70)` down to `[0xfcbea0 .. 0xfcdf70)` and zeroes `[0xffaea0 .. 0xffcf70)`.
2. Synthesizes all 4 palindromic DP tables (`192,512 B` total) into `[0xfcdf70 .. 0xffcf70)`
   matching `Img.dpBytes` byte-for-byte.
3. Synthesizes `Ntt.data` (`109,400 B`) at `0xfb1340` via `BootNtt.ntt_synth_run`.
4. Zeroes temporary registers, sets `sp = 0xfb1340`, and jumps to `0x13dc#64` (`sg_boot_run`).

Fully proved and kernel-typechecked.
-/

namespace ShrincsGolfCandidate.S2769.Machine.BootDp

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.RodInit (load_ne load_word load_bytes len_bytes dataSt)
open ShrincsGolfCandidate.S2769.Machine.BootNtt
open ShrincsGolfCandidate.S2769.Machine.WDp
open ShrincsGolfCandidate.S2795 (cntW)
open ShrincsGolfCandidate.S2769.Machine.Survive (DataAt)
open ShrincsGolfCandidate.S2769.Machine.BootRle
open ShrincsGolfCandidate.S2769.Machine.BootLz
open ShrincsGolfCandidate.S2769.Machine.BootEg

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

/-! ### 1. Sign Boot Machine Code & Symbolic Blocks -/

def sgPreCode : List (BitVec 32) := [
  0x00ffd2b7#32, 0xa5028293#32, 0x00fff337#32, 0xb2030313#32, 0x00fcc3b7#32, 0xea038393#32, 0x0002be03#32, 0x01c3b023#32,
  0x0002b023#32, 0x00828293#32, 0x00838393#32, 0xfe6296e3#32, 0x00fce537#32, 0xf7050513#32, 0x02b00593#32, 0x00b00613#32,
  0x00b00693#32, 0x050000ef#32, 0x00fda537#32, 0xf7050513#32, 0x02b00593#32, 0x00900613#32, 0x00b00693#32, 0x038000ef#32,
  0x00fe6537#32, 0xf7050513#32, 0x03600593#32, 0x00a00613#32, 0x00a00693#32, 0x020000ef#32, 0x00ff1537#32, 0xf7050513#32,
  0x03600593#32, 0x00a00613#32, 0x00b00693#32, 0x008000ef#32, 0x0a40006f#32, 0x00100293#32, 0x00553023#32, 0x00000713#32,
  0x00100793#32, 0x20000f93#32, 0x00058813#32, 0x00f65463#32, 0xfff80813#32, 0x01070733#32, 0xfff70713#32, 0x000018b7#32,
  0x011508b3#32, 0x00175293#32, 0x01f2c463#32, 0xffff8293#32, 0x00000313#32, 0x00000393#32, 0x00381f13#32, 0x00339e13#32,
  0x01c50eb3#32, 0x000ebe83#32, 0x01d30333#32, 0x0103ca63#32, 0x01c50eb3#32, 0x41ee8eb3#32, 0x000ebe83#32, 0x41d30333#32,
  0x01c88eb3#32, 0x006eb023#32, 0x40770eb3#32, 0x01fed863#32, 0x003e9e93#32, 0x01d88eb3#32, 0x006eb023#32, 0x00138393#32,
  0xfa72dee3#32, 0x00088513#32, 0x00178793#32, 0xf6f6dee3#32, 0x00008067#32
]

def sgCleanupCode : List (BitVec 32) := [0x00fb1137#32, 0x34010113#32, 0xaa4f506f#32]

/-- Stages the run-length stream `[0xffeb20, 2^24)` at `0x100000`, zeroing the source. -/
def sgStageInitCode : List (BitVec 32) := [0x00fff2b7#32, 0x26028293#32, 0x01000337#32, 0x001003b7#32]

def sgStageCode : List (BitVec 32) :=
  sgStageInitCode ++ (sgPreCode.drop 6).take 6

def sgBootCode : List (BitVec 32) :=
  sgStageCode ++ (egInitCode ++ egLoopCode ++ egMidCode ++ egDecCode) ++ sgPreCode.drop 12 ++ nttSynthCode 0xfb1340 ++
    sgCleanupCode

theorem sgPreCode_length : sgPreCode.length = 77 := rfl
theorem sgCleanupCode_length : sgCleanupCode.length = 3 := rfl
theorem sgStageCode_length : sgStageCode.length = 10 := rfl
theorem rleAllCode_length : (rleInitCode ++ rleCode).length = 14 := rfl
theorem lzAllCode_length : (egInitCode ++ egLoopCode ++ egMidCode ++ egDecCode).length = 65 := rfl
theorem sgPreDrop_length : (sgPreCode.drop 12).length = 65 := rfl

theorem mid_slice {α : Type _} (A B C : List α) : ((A ++ B ++ C).drop A.length).take B.length = B := by
  rw [List.append_assoc, List.drop_left, List.take_left]
theorem sgBootCode_length : sgBootCode.length = 342 := by
  rw [sgBootCode, List.length_append, List.length_append, List.length_append, List.length_append,
    lzAllCode_length, sgPreDrop_length, nttSynthCode_length 0xfb1340 (Or.inr rfl),
    sgStageCode_length, sgCleanupCode_length]

abbrev sgCopyInitCode : List (BitVec 32) := sgPreCode.take 6
abbrev sgCopyStepCode : List (BitVec 32) := (sgPreCode.drop 6).take 6
abbrev dpCall0PreCode : List (BitVec 32) := (sgPreCode.drop 12).take 5
abbrev dpCall1PreCode : List (BitVec 32) := (sgPreCode.drop 18).take 5
abbrev dpCall2PreCode : List (BitVec 32) := (sgPreCode.drop 24).take 5
abbrev dpCall3PreCode : List (BitVec 32) := (sgPreCode.drop 30).take 5
abbrev dpTableInitCode : List (BitVec 32) := (sgPreCode.drop 37).take 5
abbrev dpRowHeadCode : List (BitVec 32) := (sgPreCode.drop 42).take 2
abbrev dpRowCutCode : List (BitVec 32) := (sgPreCode.drop 44).take 1
abbrev dpRowMidCode : List (BitVec 32) := (sgPreCode.drop 45).take 6
abbrev dpRowMidCapCode : List (BitVec 32) := (sgPreCode.drop 51).take 1
abbrev dpRowPrepCode : List (BitVec 32) := (sgPreCode.drop 52).take 3
abbrev dpColHeadCode : List (BitVec 32) := (sgPreCode.drop 55).take 5
abbrev dpColSubCode : List (BitVec 32) := (sgPreCode.drop 60).take 4
abbrev dpColStoreCode : List (BitVec 32) := (sgPreCode.drop 64).take 4
abbrev dpColMirCode : List (BitVec 32) := (sgPreCode.drop 68).take 3
abbrev dpColNextCode : List (BitVec 32) := (sgPreCode.drop 71).take 2
abbrev dpRowNextCode : List (BitVec 32) := (sgPreCode.drop 73).take 3

shrincs_block sgCopyInitBlock := symRun {} sgCopyInitCode 0x1000#64 6
shrincs_block sgCopyStepBlock := symRun {} sgCopyStepCode 0x1000#64 6
shrincs_block dpCall0PreBlock := symRun {} dpCall0PreCode 0x1000#64 5
shrincs_block dpCall1PreBlock := symRun {} dpCall1PreCode 0x1000#64 5
shrincs_block dpCall2PreBlock := symRun {} dpCall2PreCode 0x1000#64 5
shrincs_block dpCall3PreBlock := symRun {} dpCall3PreCode 0x1000#64 5
shrincs_block dpTableInitBlock := symRun {} dpTableInitCode 0x1000#64 5
shrincs_block dpRowHeadBlock := symRun {} dpRowHeadCode 0x1000#64 2
shrincs_block dpRowCutBlock := symRun {} dpRowCutCode 0x1000#64 1
shrincs_block dpRowMidBlock := symRun {} dpRowMidCode 0x1000#64 6
shrincs_block dpRowMidCapBlock := symRun {} dpRowMidCapCode 0x1000#64 1
shrincs_block dpRowPrepBlock := symRun {} dpRowPrepCode 0x1000#64 3
shrincs_block dpColHeadBlock := symRun {} dpColHeadCode 0x1000#64 5
shrincs_block dpColSubBlock := symRun {} dpColSubCode 0x1000#64 4
shrincs_block dpColStoreBlock := symRun {} dpColStoreCode 0x1000#64 4
shrincs_block dpColMirBlock := symRun {} dpColMirCode 0x1000#64 3
shrincs_block dpColNextBlock := symRun {} dpColNextCode 0x1000#64 2
shrincs_block dpRowNextBlock := symRun {} dpRowNextCode 0x1000#64 3
shrincs_block sgStageInitBlock := symRun {} sgStageInitCode 0x1000#64 4
shrincs_block sgCleanupBlock := symRun {} sgCleanupCode 0xc130#64 3

/-! ### 2. Palindromic Symmetry & Boundedness of `WDp.count` -/

def hiSum (w plain : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => hiSum w plain k + (widthAt w plain k - 1)

theorem widthAt_pos {w : Nat} (hw : 1 < w) (plain k : Nat) : 1 ≤ widthAt w plain k := by
  unfold widthAt; split <;> omega

theorem hiSum_succ {w : Nat} (hw : 1 < w) (plain k : Nat) :
    hiSum w plain (k + 1) = hiSum w plain k + widthAt w plain k - 1 := by
  have hpos := widthAt_pos hw plain k
  simp only [hiSum]
  omega

theorem count_zero_gt {w : Nat} (hw : 1 < w) (plain : Nat) :
    ∀ k x, hiSum w plain k < x → count w plain k x = 0
  | 0, x, hx => by
    have : 0 < x := hx
    rw [WDp.count, Nat.zero_sub, cntCut, cntW, if_neg (by omega)]
  | k + 1, x, hx => by
    rw [count_succ]
    refine Finset.sum_eq_zero fun d hd => ?_
    have hd_lt := Finset.mem_range.mp hd
    have hhi : hiSum w plain (k + 1) = hiSum w plain k + (widthAt w plain k - 1) := rfl
    dsimp only [dc]
    split_ifs with hle
    · exact count_zero_gt hw plain k (x - d) (by omega)
    · rfl

theorem count_palindromic {w : Nat} (hw : 1 < w) (plain : Nat) :
    ∀ k x, x ≤ hiSum w plain k → count w plain k x = count w plain k (hiSum w plain k - x)
  | 0, x, hx => by
    have hx0 : x = 0 := by simpa [hiSum] using hx
    subst hx0; rfl
  | k + 1, x, hx => by
    let W' := widthAt w plain k
    have hW1 : 1 ≤ W' := widthAt_pos hw plain k
    let S := hiSum w plain k
    have hS1 : hiSum w plain (k + 1) = S + (W' - 1) := rfl
    have hle1 : x ≤ S + (W' - 1) := hx
    have hle2 : hiSum w plain (k + 1) - x ≤ S + (W' - 1) := by omega
    rw [count_succ, count_succ]
    have hsum_eq :
        ∑ d ∈ Finset.range W', dc w plain k x d =
        ∑ d ∈ Finset.range W', dc w plain k (S + (W' - 1) - x) (W' - 1 - d) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_lt := Finset.mem_range.mp hd
      dsimp only [dc]
      by_cases hx_d : d ≤ x
      · by_cases hxs : x - d ≤ S
        · have hy_d : W' - 1 - d ≤ S + (W' - 1) - x := by omega
          have hys : S + (W' - 1) - x - (W' - 1 - d) ≤ S := by omega
          have hcomp : S - (x - d) = S + (W' - 1) - x - (W' - 1 - d) := by omega
          rw [if_pos hx_d, if_pos hy_d, count_palindromic hw plain k (x - d) hxs, hcomp]
        · have hy_not : ¬ (W' - 1 - d ≤ S + (W' - 1) - x) := by omega
          rw [if_pos hx_d, if_neg hy_not, count_zero_gt hw plain k (x - d) (by omega)]
      · have hy_d : W' - 1 - d ≤ S + (W' - 1) - x := by omega
        have hy_gt : S < S + (W' - 1) - x - (W' - 1 - d) := by omega
        rw [if_neg hx_d, if_pos hy_d, count_zero_gt hw plain k _ hy_gt]
    rw [hsum_eq, ← hS1]
    exact Finset.sum_range_reflect (dc w plain k (hiSum w plain (k + 1) - x)) W'

theorem slt_ofNat_dp {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    (W a).slt (W b) = decide (a < b) := by
  have hma : (W a).msb = false := by
    rw [BitVec.msb_eq_decide, bv_ofNat_toNat_of_lt (by omega : a < 2 ^ 64)]
    exact decide_eq_false (by omega)
  have hmb : (W b).msb = false := by
    rw [BitVec.msb_eq_decide, bv_ofNat_toNat_of_lt (by omega : b < 2 ^ 64)]
    exact decide_eq_false (by omega)
  rw [BitVec.slt_eq_ult_of_msb_eq (hma.trans hmb.symm), bv_ult_eq,
    bv_ofNat_toNat_of_lt (by omega : a < 2 ^ 64), bv_ofNat_toNat_of_lt (by omega : b < 2 ^ 64)]

theorem hiSum_le {w : Nat} (hw : w ≤ 54) (plain : Nat) :
    ∀ k, hiSum w plain k ≤ k * (w - 1)
  | 0 => by simp [hiSum]
  | k + 1 => by
    have ih := hiSum_le hw plain k
    have hwa : widthAt w plain k ≤ w := by unfold widthAt; split <;> omega
    have hstep : hiSum w plain (k + 1) = hiSum w plain k + (widthAt w plain k - 1) := rfl
    rw [hstep, Nat.succ_mul]
    omega

/-! ### 3. Initial Mid-Blob Copy & Zeroing (`sg_copy_run`) -/

theorem copy_zero_loop_run {im : Image} {loopPc : Word}
    (hcode : CodeAt im loopPc sgCopyStepCode)
    (src0 dst0 count : Nat)
    (hs8 : src0 % 8 = 0) (hd8 : dst0 % 8 = 0) (h1c : 1 ≤ count)
    (hshi : src0 + 8 * count ≤ MEMORY_BYTES)
    (hdlo : dst0 + 8 * count ≤ src0) :
    ∀ (rem i : Nat) (s : MachineState),
      1 ≤ rem → i + rem = count → s.pc = loopPc →
      s.getReg .x5 = W (src0 + 8 * i) →
      s.getReg .x6 = W (src0 + 8 * count) →
      s.getReg .x7 = W (dst0 + 8 * i) →
      ∃ t, Steps im s (6 * rem) (6 * rem) t ∧
        t.pc = loopPc + 4 * 6 ∧
        (∀ j, i ≤ j → j < count → t.getMem (W (dst0 + 8 * j)) = s.getMem (W (src0 + 8 * j))) ∧
        (∀ j, i ≤ j → j < count → t.getMem (W (src0 + 8 * j)) = 0#64) ∧
        MemEqOutside [(dst0 + 8 * i, dst0 + 8 * count), (src0 + 8 * i, src0 + 8 * count)] s t := by
  intro rem
  induction rem with
  | zero => intro i s h1; omega
  | succ rem' ih =>
    intro i s _ hsum hp ht0 ht1 ht2
    have hmem : MEMORY_BYTES = 2 ^ 24 := rfl
    have hoblig : sgCopyStepBlock.res.obligs s := by
      simp only [Result.obligs, sgCopyStepBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        BitVec.add_zero, ht0, ht2]
      have ha1 : accessValid (W (src0 + 8 * i)) 8 = true := accessValid_of_align8 (by omega) (by omega)
      have ha2 : accessValid (W (dst0 + 8 * i)) 8 = true := accessValid_of_align8 (by omega) (by omega)
      simp [ha1, ha2]
    let u := sgCopyStepBlock.res.st.toState s (sgCopyStepBlock.res.pc.eval s + (loopPc - 0x1000#64))
    have hrun : Steps im s 6 6 u := symRun_reloc sgCopyStepBlock (by decide) hcode s hp hoblig
    have hne_addr : W (src0 + 8 * i) ≠ W (dst0 + 8 * i) := by
      intro e; have := congrArg BitVec.toNat e
      rw [bv_ofNat_toNat_of_lt (by omega : src0 + 8 * i < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : dst0 + 8 * i < 2 ^ 64)] at this; omega
    have hu_dst : u.getMem (W (dst0 + 8 * i)) = s.getMem (W (src0 + 8 * i)) := by
      simp only [u, SymState.toState_getMem, sgCopyStepBlock.res, memEval_cons, memEval_nil, Addr.eval, E.eval,
        BitVec.add_zero, ht0, ht2, if_neg hne_addr.symm, if_pos rfl, ↓reduceIte]
    have hu_src : u.getMem (W (src0 + 8 * i)) = 0#64 := by
      simp only [u, SymState.toState_getMem, sgCopyStepBlock.res, memEval_cons, Addr.eval, E.eval,
        BitVec.add_zero, ht0, ht2, if_pos rfl]
      rfl
    have hu_out : MemEqOutside [(dst0 + 8 * i, dst0 + 8 * (i + 1)),
                                (src0 + 8 * i, src0 + 8 * (i + 1))] s u := by
      apply SymState.memEqOutside
      intro kv hkv a ha
      have h1 := ha _ (List.mem_cons_self ..)
      have h2 := ha _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
      simp only [sgCopyStepBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl
      · simp only [Addr.eval, E.eval, BitVec.add_zero, ht0]
        intro e; rw [e, bv_ofNat_toNat_of_lt (by omega : src0 + 8 * i < 2 ^ 64)] at h2; omega
      · simp only [Addr.eval, E.eval, BitVec.add_zero, ht2]
        intro e; rw [e, bv_ofNat_toNat_of_lt (by omega : dst0 + 8 * i < 2 ^ 64)] at h1; omega
    cases rem' with
    | zero =>
      have hlast : src0 + 8 * i + 8 = src0 + 8 * count := by omega
      have hbr : (W (src0 + 8 * i) + 8#64 != W (src0 + 8 * count)) = false := by
        rw [bv_ofNat_add, hlast, bne_self_eq_false]
      have hupc : u.pc = loopPc + 4 * 6 := by
        have hev : sgCopyStepBlock.res.pc.eval s =
            if (W (src0 + 8 * i) + 8#64 != W (src0 + 8 * count)) = true then 0x1000#64 + 4 * 0 else 0x1000#64 + 4 * 6 := by
          simp only [sgCopyStepBlock.res, E.eval, CmpOp.eval, BinOp.eval, ht0, ht1]; rfl
        dsimp only [u]
        rw [SymState.toState_pc, hev, hbr]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_eq loopPc _ _ rfl
      refine ⟨u, by simpa using hrun, hupc, ?_, ?_, ?_⟩
      · intro j hj1 hj2; obtain rfl : j = i := by omega
        exact hu_dst
      · intro j hj1 hj2; obtain rfl : j = i := by omega
        exact hu_src
      · intro a ha
        apply hu_out a
        intro rng hr
        have h1 := ha _ (List.mem_cons_self ..)
        have h2 := ha _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> omega
    | succ rem'' =>
      have hne_loop : (W (src0 + 8 * i) + 8#64 != W (src0 + 8 * count)) = true := by
        rw [bne_iff_ne, bv_ofNat_add]
        exact WDp.ofNat_ne (by omega) (by omega) (by omega)
      have hupc : u.pc = loopPc := by
        have hev : sgCopyStepBlock.res.pc.eval s =
            if (W (src0 + 8 * i) + 8#64 != W (src0 + 8 * count)) = true then 0x1000#64 + 4 * 0 else 0x1000#64 + 4 * 6 := by
          simp only [sgCopyStepBlock.res, E.eval, CmpOp.eval, BinOp.eval, ht0, ht1]; rfl
        dsimp only [u]
        rw [SymState.toState_pc, hev, hne_loop]
        simp only [↓reduceIte]
        exact (bv_reloc_eq loopPc _ _ rfl).trans (BitVec.add_zero _)
      have hu_t0 : u.getReg .x5 = W (src0 + 8 * (i + 1)) := by
        simp only [u, SymState.toState_getReg, sgCopyStepBlock.res, RegFile.get, E.eval, BinOp.eval, ht0]
        rw [bv_ofNat_add]; apply congrArg W; omega
      have hu_t1 : u.getReg .x6 = W (src0 + 8 * count) := by
        simp only [u, SymState.toState_getReg, sgCopyStepBlock.res, RegFile.get, E.eval, ht1]
      have hu_t2 : u.getReg .x7 = W (dst0 + 8 * (i + 1)) := by
        simp only [u, SymState.toState_getReg, sgCopyStepBlock.res, RegFile.get, E.eval, BinOp.eval, ht2]
        rw [bv_ofNat_add]; apply congrArg W; omega
      obtain ⟨t, hrun_ih, htpc, htdst, htsrc, htout⟩ :=
        ih (i + 1) u (by omega) (by omega) hupc hu_t0 hu_t1 hu_t2
      refine ⟨t, Steps.of_eq (hrun.trans hrun_ih) (by omega) (by omega), htpc, ?_, ?_, ?_⟩
      · intro j hj1 hj2
        by_cases hjeq : j = i
        · subst hjeq
          have ha_out : ∀ rng ∈ [(dst0 + 8 * (j + 1), dst0 + 8 * count), (src0 + 8 * (j + 1), src0 + 8 * count)],
              (W (dst0 + 8 * j)).toNat < rng.1 ∨ rng.2 ≤ (W (dst0 + 8 * j)).toNat := by
            intro rng hr; rw [bv_ofNat_toNat_of_lt (by omega)]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega
          rw [htout _ ha_out]; exact hu_dst
        · have hs_src : u.getMem (W (src0 + 8 * j)) = s.getMem (W (src0 + 8 * j)) := by
            apply hu_out
            intro rng hr; rw [bv_ofNat_toNat_of_lt (by omega)]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega
          rw [htdst j (by omega) hj2, hs_src]
      · intro j hj1 hj2
        by_cases hjeq : j = i
        · subst hjeq
          have ha_out : ∀ rng ∈ [(dst0 + 8 * (j + 1), dst0 + 8 * count), (src0 + 8 * (j + 1), src0 + 8 * count)],
              (W (src0 + 8 * j)).toNat < rng.1 ∨ rng.2 ≤ (W (src0 + 8 * j)).toNat := by
            intro rng hr; rw [bv_ofNat_toNat_of_lt (by omega)]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega
          rw [htout _ ha_out]; exact hu_src
        · exact htsrc j (by omega) hj2
      · intro a ha
        have h1 := ha _ (List.mem_cons_self ..)
        have h2 := ha _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
        have hout_u : u.getMem a = s.getMem a := by
          apply hu_out a; intro rng hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega
        have hout_t : t.getMem a = u.getMem a := by
          apply htout a; intro rng hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega
        exact hout_t.trans hout_u

theorem sg_copy_run {im : Image} {base : Word} (hc : CodeAt im base sgPreCode)
    {s : MachineState} (hp : s.pc = base) :
    ∃ t, Steps im s 6306 6306 t ∧ t.pc = base + 4 * 12 ∧
      (∀ j < 1050, t.getMem (W (0xfcbea0 + 8 * j)) = s.getMem (W (0xffca50 + 8 * j))) ∧
      (∀ j < 1050, t.getMem (W (0xffca50 + 8 * j)) = 0#64) ∧
      MemEqOutside [(0xfcbea0, 0xfcdf70), (0xffca50, 0xffeb20)] s t := by
  have hcodeI : CodeAt im base sgCopyInitCode := by
    simpa [sgCopyInitCode] using CodeAt.sub hc 0 6 (by decide)
  let u := sgCopyInitBlock.res.st.toState s (sgCopyInitBlock.res.pc.eval s + (base - 0x1000#64))
  have hrunI : Steps im s 6 6 u :=
    symRun_reloc sgCopyInitBlock (by decide) hcodeI s hp (by simp [Result.obligs, sgCopyInitBlock.res, Oblig.all])
  have hupc : u.pc = base + 4 * 6 := by
    simp only [u, SymState.toState_pc, sgCopyInitBlock.res, E.eval]
    exact bv_reloc_eq base _ _ rfl
  have hu5 : u.getReg .x5 = W (0xffca50 + 8 * 0) := by
    simp only [u, SymState.toState_getReg, sgCopyInitBlock.res, RegFile.get, E.eval]
  have hu6 : u.getReg .x6 = W 0xffeb20 := by
    simp only [u, SymState.toState_getReg, sgCopyInitBlock.res, RegFile.get, E.eval]
  have hu7 : u.getReg .x7 = W (0xfcbea0 + 8 * 0) := by
    simp only [u, SymState.toState_getReg, sgCopyInitBlock.res, RegFile.get, E.eval]
  have hcodeStep : CodeAt im (base + 4 * 6) sgCopyStepCode := by
    simpa [sgCopyStepCode] using CodeAt.sub hc 6 6 (by decide)
  obtain ⟨t, hrunL, htpc, htdst, htsrc, htout⟩ := copy_zero_loop_run hcodeStep 0xffca50 0xfcbea0 1050
    (by decide) (by decide) (by decide) (by unfold MEMORY_BYTES; decide) (by decide)
    1050 0 u (by decide) rfl hupc hu5 hu6 hu7
  have htpc' : t.pc = base + 4 * 12 := by rw [htpc, BitVec.add_assoc]; rfl
  refine ⟨t, Steps.of_eq (hrunI.trans hrunL) (by omega) (by omega), htpc',
    fun j hj => by
      rw [htdst j (Nat.zero_le _) hj]
      exact SymState.memEq_of_nil (st := sgCopyInitBlock.res.st) rfl s _ _,
    fun j hj => htsrc j (Nat.zero_le _) hj,
    fun a ha => by
      have hum : u.getMem a = s.getMem a :=
        SymState.memEq_of_nil (st := sgCopyInitBlock.res.st) rfl s _ a
      have htm := htout a (by simpa using ha)
      exact htm.trans hum⟩

/-- Overlapping downward move: same loop as `copy_zero_loop_run`, but source and destination may
    overlap (`dst0 < src0`). Words of the source not covered by the destination end up zero. -/
theorem move_zero_loop_run {im : Image} {loopPc : Word}
    (hcode : CodeAt im loopPc sgCopyStepCode)
    (src0 dst0 count : Nat)
    (hs8 : src0 % 8 = 0) (hd8 : dst0 % 8 = 0) (h1c : 1 ≤ count)
    (hshi : src0 + 8 * count ≤ MEMORY_BYTES)
    (hlt : dst0 < src0) :
    ∀ (rem i : Nat) (s : MachineState),
      1 ≤ rem → i + rem = count → s.pc = loopPc →
      s.getReg .x5 = W (src0 + 8 * i) →
      s.getReg .x6 = W (src0 + 8 * count) →
      s.getReg .x7 = W (dst0 + 8 * i) →
      ∃ t, Steps im s (6 * rem) (6 * rem) t ∧
        t.pc = loopPc + 4 * 6 ∧
        t.getReg .x5 = W (src0 + 8 * count) ∧ t.getReg .x7 = W (dst0 + 8 * count) ∧
        (∀ j, i ≤ j → j < count → t.getMem (W (dst0 + 8 * j)) = s.getMem (W (src0 + 8 * j))) ∧
        (∀ j, i ≤ j → j < count → dst0 + 8 * count ≤ src0 + 8 * j →
          t.getMem (W (src0 + 8 * j)) = 0#64) ∧
        MemEqOutside [(dst0 + 8 * i, dst0 + 8 * count), (src0 + 8 * i, src0 + 8 * count)] s t := by
  intro rem
  induction rem with
  | zero => intro i s h1; omega
  | succ rem' ih =>
    intro i s _ hsum hp ht0 ht1 ht2
    have hmem : MEMORY_BYTES = 2 ^ 24 := rfl
    have hoblig : sgCopyStepBlock.res.obligs s := by
      simp only [Result.obligs, sgCopyStepBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        BitVec.add_zero, ht0, ht2]
      have ha1 : accessValid (W (src0 + 8 * i)) 8 = true := accessValid_of_align8 (by omega) (by omega)
      have ha2 : accessValid (W (dst0 + 8 * i)) 8 = true := accessValid_of_align8 (by omega) (by omega)
      simp [ha1, ha2]
    let u := sgCopyStepBlock.res.st.toState s (sgCopyStepBlock.res.pc.eval s + (loopPc - 0x1000#64))
    have hrun : Steps im s 6 6 u := symRun_reloc sgCopyStepBlock (by decide) hcode s hp hoblig
    have hne_addr : W (src0 + 8 * i) ≠ W (dst0 + 8 * i) := by
      intro e; have := congrArg BitVec.toNat e
      rw [bv_ofNat_toNat_of_lt (by omega : src0 + 8 * i < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : dst0 + 8 * i < 2 ^ 64)] at this; omega
    have hu_dst : u.getMem (W (dst0 + 8 * i)) = s.getMem (W (src0 + 8 * i)) := by
      simp only [u, SymState.toState_getMem, sgCopyStepBlock.res, memEval_cons, memEval_nil, Addr.eval, E.eval,
        BitVec.add_zero, ht0, ht2, if_neg hne_addr.symm, if_pos rfl, ↓reduceIte]
    have hu_src : u.getMem (W (src0 + 8 * i)) = 0#64 := by
      simp only [u, SymState.toState_getMem, sgCopyStepBlock.res, memEval_cons, Addr.eval, E.eval,
        BitVec.add_zero, ht0, ht2, if_pos rfl]
      rfl
    have hu_out : MemEqOutside [(dst0 + 8 * i, dst0 + 8 * (i + 1)),
                                (src0 + 8 * i, src0 + 8 * (i + 1))] s u := by
      apply SymState.memEqOutside
      intro kv hkv a ha
      have h1 := ha _ (List.mem_cons_self ..)
      have h2 := ha _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
      simp only [sgCopyStepBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl
      · simp only [Addr.eval, E.eval, BitVec.add_zero, ht0]
        intro e; rw [e, bv_ofNat_toNat_of_lt (by omega : src0 + 8 * i < 2 ^ 64)] at h2; omega
      · simp only [Addr.eval, E.eval, BitVec.add_zero, ht2]
        intro e; rw [e, bv_ofNat_toNat_of_lt (by omega : dst0 + 8 * i < 2 ^ 64)] at h1; omega
    have hu_t0 : u.getReg .x5 = W (src0 + 8 * (i + 1)) := by
      simp only [u, SymState.toState_getReg, sgCopyStepBlock.res, RegFile.get, E.eval, BinOp.eval, ht0]
      rw [bv_ofNat_add]; apply congrArg W; omega
    have hu_t2 : u.getReg .x7 = W (dst0 + 8 * (i + 1)) := by
      simp only [u, SymState.toState_getReg, sgCopyStepBlock.res, RegFile.get, E.eval, BinOp.eval, ht2]
      rw [bv_ofNat_add]; apply congrArg W; omega
    cases rem' with
    | zero =>
      have hlast : src0 + 8 * i + 8 = src0 + 8 * count := by omega
      have hbr : (W (src0 + 8 * i) + 8#64 != W (src0 + 8 * count)) = false := by
        rw [bv_ofNat_add, hlast, bne_self_eq_false]
      have hupc : u.pc = loopPc + 4 * 6 := by
        have hev : sgCopyStepBlock.res.pc.eval s =
            if (W (src0 + 8 * i) + 8#64 != W (src0 + 8 * count)) = true then 0x1000#64 + 4 * 0 else 0x1000#64 + 4 * 6 := by
          simp only [sgCopyStepBlock.res, E.eval, CmpOp.eval, BinOp.eval, ht0, ht1]; rfl
        dsimp only [u]
        rw [SymState.toState_pc, hev, hbr]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_eq loopPc _ _ rfl
      refine ⟨u, by simpa using hrun, hupc, by rw [hu_t0, show i + 1 = count by omega],
        by rw [hu_t2, show i + 1 = count by omega], ?_, ?_, ?_⟩
      · intro j hj1 hj2; obtain rfl : j = i := by omega
        exact hu_dst
      · intro j hj1 hj2 _; obtain rfl : j = i := by omega
        exact hu_src
      · intro a ha
        apply hu_out a
        intro rng hr
        have h1 := ha _ (List.mem_cons_self ..)
        have h2 := ha _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> omega
    | succ rem'' =>
      have hne_loop : (W (src0 + 8 * i) + 8#64 != W (src0 + 8 * count)) = true := by
        rw [bne_iff_ne, bv_ofNat_add]
        exact WDp.ofNat_ne (by omega) (by omega) (by omega)
      have hupc : u.pc = loopPc := by
        have hev : sgCopyStepBlock.res.pc.eval s =
            if (W (src0 + 8 * i) + 8#64 != W (src0 + 8 * count)) = true then 0x1000#64 + 4 * 0 else 0x1000#64 + 4 * 6 := by
          simp only [sgCopyStepBlock.res, E.eval, CmpOp.eval, BinOp.eval, ht0, ht1]; rfl
        dsimp only [u]
        rw [SymState.toState_pc, hev, hne_loop]
        simp only [↓reduceIte]
        exact (bv_reloc_eq loopPc _ _ rfl).trans (BitVec.add_zero _)
      have hu_t1 : u.getReg .x6 = W (src0 + 8 * count) := by
        simp only [u, SymState.toState_getReg, sgCopyStepBlock.res, RegFile.get, E.eval, ht1]
      obtain ⟨t, hrun_ih, htpc, htx5, htx7, htdst, htsrc, htout⟩ :=
        ih (i + 1) u (by omega) (by omega) hupc hu_t0 hu_t1 hu_t2
      refine ⟨t, Steps.of_eq (hrun.trans hrun_ih) (by omega) (by omega), htpc, htx5, htx7, ?_, ?_, ?_⟩
      · intro j hj1 hj2
        by_cases hjeq : j = i
        · subst hjeq
          have ha_out : ∀ rng ∈ [(dst0 + 8 * (j + 1), dst0 + 8 * count), (src0 + 8 * (j + 1), src0 + 8 * count)],
              (W (dst0 + 8 * j)).toNat < rng.1 ∨ rng.2 ≤ (W (dst0 + 8 * j)).toNat := by
            intro rng hr; rw [bv_ofNat_toNat_of_lt (by omega)]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega
          rw [htout _ ha_out]; exact hu_dst
        · have hs_src : u.getMem (W (src0 + 8 * j)) = s.getMem (W (src0 + 8 * j)) := by
            apply hu_out
            intro rng hr; rw [bv_ofNat_toNat_of_lt (by omega)]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega
          rw [htdst j (by omega) hj2, hs_src]
      · intro j hj1 hj2 hcov
        by_cases hjeq : j = i
        · subst hjeq
          have ha_out : ∀ rng ∈ [(dst0 + 8 * (j + 1), dst0 + 8 * count), (src0 + 8 * (j + 1), src0 + 8 * count)],
              (W (src0 + 8 * j)).toNat < rng.1 ∨ rng.2 ≤ (W (src0 + 8 * j)).toNat := by
            intro rng hr; rw [bv_ofNat_toNat_of_lt (by omega)]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega
          rw [htout _ ha_out]; exact hu_src
        · exact htsrc j (by omega) hj2 hcov
      · intro a ha
        have h1 := ha _ (List.mem_cons_self ..)
        have h2 := ha _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
        have hout_u : u.getMem a = s.getMem a := by
          apply hu_out a; intro rng hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega
        have hout_t : t.getMem a = u.getMem a := by
          apply htout a; intro rng hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega
        exact hout_t.trans hout_u

theorem sg_stage_run {im : Image} {base : Word} (hc : CodeAt im base sgStageCode)
    {s : MachineState} (hp : s.pc = base) :
    ∃ t, Steps im s 2620 2620 t ∧ t.pc = base + 4 * 10 ∧
      (∀ j < 436, t.getMem (W (0x100000 + 8 * j)) = s.getMem (W (0xfff260 + 8 * j))) ∧
      (∀ j < 436, t.getMem (W (0xfff260 + 8 * j)) = 0#64) ∧
      MemEqOutside [(0x100000, 0x100da0), (0xfff260, 0x1000000)] s t := by
  have hcodeI : CodeAt im base sgStageInitCode := by
    have h := CodeAt.sub hc 0 4 (by decide)
    rwa [show (sgStageCode.drop 0).take 4 = sgStageInitCode from rfl, BitVec.add_zero] at h
  let u := sgStageInitBlock.res.st.toState s (sgStageInitBlock.res.pc.eval s + (base - 0x1000#64))
  have hrunI : Steps im s 4 4 u :=
    symRun_reloc sgStageInitBlock (by decide) hcodeI s hp (by simp [Result.obligs, sgStageInitBlock.res, Oblig.all])
  have hupc : u.pc = base + 4 * 4 := by
    simp only [u, SymState.toState_pc, sgStageInitBlock.res, E.eval]
    exact bv_reloc_eq base _ _ rfl
  have hu5 : u.getReg .x5 = W (0xfff260 + 8 * 0) := by
    simp only [u, SymState.toState_getReg, sgStageInitBlock.res, RegFile.get, E.eval]
  have hu6 : u.getReg .x6 = W (0xfff260 + 8 * 436) := by
    simp only [u, SymState.toState_getReg, sgStageInitBlock.res, RegFile.get, E.eval]
  have hu7 : u.getReg .x7 = W (0x100000 + 8 * 0) := by
    simp only [u, SymState.toState_getReg, sgStageInitBlock.res, RegFile.get, E.eval]
  have hcodeStep : CodeAt im (base + 4 * 4) sgCopyStepCode := by
    have h := CodeAt.sub hc 4 6 (by decide)
    rwa [show (sgStageCode.drop 4).take 6 = sgCopyStepCode from rfl] at h
  obtain ⟨t, hrunL, htpc, htdst, htsrc, htout⟩ := copy_zero_loop_run hcodeStep 0xfff260 0x100000 436
    (by decide) (by decide) (by decide) (by unfold MEMORY_BYTES; decide) (by decide)
    436 0 u (by decide) rfl hupc hu5 hu6 hu7
  have htpc' : t.pc = base + 4 * 10 := by rw [htpc, BitVec.add_assoc]; rfl
  refine ⟨t, Steps.of_eq (hrunI.trans hrunL) (by omega) (by omega), htpc',
    fun j hj => by
      rw [htdst j (Nat.zero_le _) hj]
      exact SymState.memEq_of_nil (st := sgStageInitBlock.res.st) rfl s _ _,
    fun j hj => htsrc j (Nat.zero_le _) hj,
    fun a ha => by
      have hum : u.getMem a = s.getMem a :=
        SymState.memEq_of_nil (st := sgStageInitBlock.res.st) rfl s _ a
      have htm := htout a (by simpa using ha)
      exact htm.trans hum⟩

/-! ### 4. Palindromic DP Table Synthesizer (`dp_table_run`) -/

def DpRowMem (s : MachineState) (rowBase width plain r : Nat) : Prop :=
  ∀ x < 512, s.getMem (W (rowBase + 8 * x)) = W (count width plain r x)

def DpRowZero (s : MachineState) (rowBase : Nat) : Prop :=
  ∀ x < 512, s.getMem (W (rowBase + 8 * x)) = 0#64

def dpPreCode : List (BitVec 32) := sgPreCode.drop 12

theorem dpPreCode_length : dpPreCode.length = 65 := rfl

/-- Any subslice of `sgPreCode[12..77)` relocated at `base + 4 * j`. -/
def CodeSlice (im : Image) (base : Word) : Prop :=
  ∀ j n : Nat, 12 ≤ j → j + n ≤ 77 → CodeAt im (base + BitVec.ofNat 64 (4 * j)) ((sgPreCode.drop j).take n)

theorem CodeSlice.of_sgPre {im : Image} {base : Word} (hc : CodeAt im base sgPreCode) :
    CodeSlice im base := fun j n _ hjn => CodeAt.sub hc j n hjn

theorem CodeSlice.of_dpPre {im : Image} {dpBase : Word} (hc : CodeAt im dpBase dpPreCode)
    (_hb48 : 48 ≤ dpBase.toNat) :
    CodeSlice im (dpBase - 48#64) := fun j n hj hjn => by
  have hsub := CodeAt.sub hc (j - 12) n (by rw [dpPreCode_length]; omega)
  have hdrop : (dpPreCode.drop (j - 12)).take n = (sgPreCode.drop j).take n := by
    rw [dpPreCode, List.drop_drop, show 12 + (j - 12) = j by omega]
  have hpc : dpBase + BitVec.ofNat 64 (4 * (j - 12)) = (dpBase - 48#64) + BitVec.ofNat 64 (4 * j) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show 4 * (j - 12) < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 48 < 2 ^ 64 by decide),
      Nat.mod_eq_of_lt (show 4 * j < 2 ^ 64 by omega)]
    omega
  rwa [hdrop, hpc] at hsub

def dpRowBound (width r : Nat) : Nat :=
  16 + 19 * (min 511 (((width - 1) * r) / 2) + 1)

def dpRemCost (width r : Nat) : Nat → Nat
  | 0 => 0
  | rem + 1 => dpRowBound width r + dpRemCost width (r + 1) rem

private theorem bv_add_shl3 (b i : Nat) (hi : i < 2 ^ 61) :
    W b + (W i <<< 3) = W (b + 8 * i) := by
  rw [bv_shl_ofNat_eq i 3 (by decide) (by omega), bv_ofNat_add]
  apply congrArg W; omega

private theorem bv_sll3_eq (i : Nat) (hi : i < 2 ^ 61) :
    (W i <<< ((3#64 : Word).toNat % 64)) = W i <<< 3 := rfl

private theorem word_add_sub_eq {a b c d : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hc : c < 2 ^ 64) (hd : d < 2 ^ 64) (hle : c ≤ a + b) (heq : a + b - c = d) :
    W a + W b - W c = W d := by
  rw [← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt hc, BitVec.toNat_ofNat, bv_ofNat_toNat_of_lt hd]
  by_cases hm : a + b < 2 ^ 64
  · rw [Nat.mod_eq_of_lt hm]
    have h1 : 2 ^ 64 - c + (a + b) = d + 2 ^ 64 := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hd]
  · have hm_lt : a + b - 2 ^ 64 < 2 ^ 64 := by omega
    have hm_eq : (a + b) % 2 ^ 64 = a + b - 2 ^ 64 := by
      have h2 : a + b = (a + b - 2 ^ 64) + 2 ^ 64 := by omega
      conv_lhs => rw [h2]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hm_lt]
    rw [hm_eq]
    have h3 : 2 ^ 64 - c + (a + b - 2 ^ 64) = d := by omega
    rw [h3, Nat.mod_eq_of_lt hd]

private theorem dp_row_bounds {tblBase r count : Nat} (h1r : 1 ≤ r) (hrc : r ≤ count)
    (hthi : tblBase + 4096 * (count + 1) ≤ 2 ^ 24) :
    (tblBase + 4096 * (r - 1) + 4096 ≤ 2 ^ 24) ∧
    (tblBase + 4096 * r + 4096 ≤ 2 ^ 24) ∧
    (tblBase + 4096 * (r - 1) + 4096 ≤ tblBase + 4096 * r ∨
     tblBase + 4096 * r + 4096 ≤ tblBase + 4096 * (r - 1)) := by
  have h1 : 4096 * (r - 1) + 4096 = 4096 * r := by
    have hr_eq : r = (r - 1) + 1 := (Nat.sub_add_cancel h1r).symm
    conv_rhs => rw [hr_eq, Nat.mul_add, Nat.mul_one]
  have hcur : tblBase + 4096 * r + 4096 ≤ 2 ^ 24 := by
    calc tblBase + 4096 * r + 4096
        = tblBase + (4096 * r + 4096 * 1) := by rw [Nat.add_assoc, Nat.mul_one]
      _ = tblBase + 4096 * (r + 1) := by rw [← Nat.mul_add]
      _ ≤ tblBase + 4096 * (count + 1) := Nat.add_le_add_left (Nat.mul_le_mul_left 4096 (Nat.succ_le_succ hrc)) _
      _ ≤ 2 ^ 24 := hthi
  have hprev : tblBase + 4096 * (r - 1) + 4096 ≤ 2 ^ 24 := by
    calc tblBase + 4096 * (r - 1) + 4096
        = tblBase + (4096 * (r - 1) + 4096) := Nat.add_assoc ..
      _ = tblBase + 4096 * r := by rw [h1]
      _ ≤ tblBase + 4096 * r + 4096 := Nat.le_add_right ..
      _ ≤ 2 ^ 24 := hcur
  exact ⟨hprev, hcur, Or.inl (by rw [Nat.add_assoc, h1])⟩

theorem dp_col_run {im : Image} {base : Word} (hc : CodeSlice im base)
    (width plain r prevBase curBase w hiSum' mid : Nat)
    (hw1 : 1 < width) (hw54 : width ≤ 54) (hr11 : r ≤ 11) (h1r : 1 ≤ r)
    (hw_eq : w = widthAt width plain (r - 1))
    (hhi_eq : hiSum' = hiSum width plain r)
    (hmid_eq : mid = min 511 (hiSum' / 2))
    (hp8 : prevBase % 8 = 0) (hc8 : curBase % 8 = 0)
    (hphi : prevBase + 4096 ≤ MEMORY_BYTES) (hchi : curBase + 4096 ≤ MEMORY_BYTES)
    (hdisj : prevBase + 4096 ≤ curBase ∨ curBase + 4096 ≤ prevBase) :
    ∀ (rem i : Nat) (s : MachineState),
      i + rem = mid + 1 → 1 ≤ rem →
      s.pc = base + 4 * 55 →
      s.getReg .x10 = W prevBase →
      s.getReg .x14 = W hiSum' →
      s.getReg .x16 = W w →
      s.getReg .x17 = W curBase →
      s.getReg .x5 = W mid →
      s.getReg .x6 = W (if i = 0 then 0 else count width plain r (i - 1)) →
      s.getReg .x7 = W i →
      s.getReg .x30 = W (8 * w) →
      s.getReg .x31 = W 512 →
      DpRowMem s prevBase width plain (r - 1) →
      (∀ x < i, s.getMem (W (curBase + 8 * x)) = W (count width plain r x)) →
      (∀ x < 512, hiSum' - i < x → s.getMem (W (curBase + 8 * x)) = W (count width plain r x)) →
      ∃ t steps cyc, steps ≤ 19 * rem ∧ cyc ≤ 19 * rem ∧
        Steps im s steps cyc t ∧ t.pc = base + 4 * 73 ∧
        t.getReg .x17 = W curBase ∧
        DpRowMem t curBase width plain r ∧
        RegsPreserved [.x6, .x7, .x28, .x29] s t ∧
        MemEqOutside [(curBase, curBase + 4096)] s t := by
  intro rem
  induction rem with
  | zero => intro i s _ h1; omega
  | succ rem' ih =>
    intro i s hsum _ hpc ha0 ha4 ha6 ha7 ht0 ht1 ht2 ht5 ht6 hprev hcur_lo hcur_hi
    have hmem : MEMORY_BYTES = 2 ^ 24 := rfl
    have hi_le_mid : i ≤ mid := by omega
    have hi_lt512 : i < 512 := by omega
    have hw_bound : 1 ≤ w ∧ w ≤ 54 := by rw [hw_eq]; unfold widthAt; split <;> omega
    have hprev_i : s.getMem (W prevBase + (W i <<< 3)) = W (count width plain (r - 1) i) := by
      rw [bv_add_shl3 prevBase i (by omega)]
      exact hprev i hi_lt512
    have hcodeH : CodeAt im (base + 4 * 55) dpColHeadCode := by
      simpa [dpColHeadCode] using hc 55 5 (by decide) (by decide)
    have hobligH : dpColHeadBlock.res.obligs s := by
      simp only [Result.obligs, dpColHeadBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        BitVec.add_zero, ha0, ht2]
      change accessValid (W prevBase + (W i <<< 3)) 8 = true
      rw [bv_add_shl3 prevBase i (by omega)]
      exact accessValid_of_align8 (by omega) (by omega)
    let u1 := dpColHeadBlock.res.st.toState s (dpColHeadBlock.res.pc.eval s + ((base + 4 * 55) - 0x1000#64))
    have hrunH : Steps im s 5 5 u1 := symRun_reloc dpColHeadBlock (by decide) hcodeH s hpc hobligH
    have hu1_pres : RegsPreserved [.x6, .x28, .x29] s u1 := SymState.regsPreserved rfl s _
    have hu1_mem : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
    -- Compute acc after optional subtract
    let acc_prev := if i = 0 then 0 else count width plain r (i - 1)
    have hstep_math :
        acc_prev + count width plain (r - 1) i - (if i < w then 0 else count width plain (r - 1) (i - w)) =
        count width plain r i := by
      cases i with
      | zero =>
        simp only [acc_prev, if_pos rfl, Nat.zero_add, if_pos (by omega : 0 < w), Nat.sub_zero]
        have hr_eq : r = (r - 1) + 1 := (Nat.sub_add_cancel h1r).symm
        conv_rhs => rw [hr_eq]
        rw [count_zero width plain (r - 1) hw1]
      | succ j =>
        simp only [acc_prev, if_neg (Nat.succ_ne_zero j), Nat.add_sub_cancel]
        have hr_eq : r = (r - 1) + 1 := (Nat.sub_add_cancel h1r).symm
        have cs := count_step width plain (r - 1) j
        rw [← hw_eq, ← hr_eq] at cs
        unfold dc at cs
        by_cases hlt : j + 1 < w
        · rw [if_neg (by omega)] at cs; rw [if_pos hlt]; omega
        · rw [if_pos (by omega)] at cs; rw [if_neg hlt]; omega
    have hu1_t3 : u1.getReg .x28 = W i <<< 3 := by
      simp only [u1, SymState.toState_getReg, dpColHeadBlock.res, RegFile.get, E.eval, BinOp.eval, ht2]; rfl
    have hsub_run : ∃ u2 k_sub, k_sub ≤ 4 ∧ Steps im u1 k_sub k_sub u2 ∧
        u2.pc = base + 4 * 64 ∧
        u2.getReg .x6 = W (count width plain r i) ∧
        u2.getReg .x28 = W i <<< 3 ∧
        RegsPreserved [.x6, .x28, .x29] s u2 ∧
        ∀ a, u2.getMem a = s.getMem a := by
      by_cases hiw : i < w
      · have hbr : (W i).slt (W w) = true := by
          rw [slt_ofNat_dp (by omega) (by omega), decide_eq_true hiw]
        have hu1_pc : u1.pc = base + 4 * 64 := by
          dsimp only [u1]
          rw [SymState.toState_pc]
          simp only [dpColHeadBlock.res, E.eval, CmpOp.eval, ha6, ht2, hbr, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hu1_t1 : u1.getReg .x6 = W (count width plain r i) := by
          simp only [u1, SymState.toState_getReg, dpColHeadBlock.res, RegFile.get, E.eval, BinOp.eval,
            ht1, ha0, ht2, bv_sll3_eq i (by omega), hprev_i]
          rw [← BitVec.ofNat_add]
          apply congrArg W
          have := hstep_math
          rw [if_pos hiw, Nat.sub_zero] at this
          exact this
        exact ⟨u1, 0, by decide, Steps.refl _, hu1_pc, hu1_t1, hu1_t3, hu1_pres, hu1_mem⟩
      · have hbr : (W i).slt (W w) = false := by
          rw [slt_ofNat_dp (by omega) (by omega), decide_eq_false hiw]
        have hu1_pc : u1.pc = base + 4 * 60 := by
          dsimp only [u1]
          rw [SymState.toState_pc]
          simp only [dpColHeadBlock.res, E.eval, CmpOp.eval, ha6, ht2, hbr, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hcodeSub : CodeAt im (base + 4 * 60) dpColSubCode := by
          simpa [dpColSubCode] using hc 60 4 (by decide) (by decide)
        have hu1_a0 : u1.getReg .x10 = W prevBase := (hu1_pres .x10 (by decide)).trans ha0
        have hu1_t5 : u1.getReg .x30 = W (8 * w) := (hu1_pres .x30 (by decide)).trans ht5
        have hsub_addr : W prevBase + (W i <<< 3) - W (8 * w) = W (prevBase + 8 * (i - w)) := by
          rw [bv_add_shl3 prevBase i (by omega)]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega : prevBase + 8 * i < 2 ^ 64),
            bv_ofNat_toNat_of_lt (by omega : 8 * w < 2 ^ 64),
            bv_ofNat_toNat_of_lt (by omega : prevBase + 8 * (i - w) < 2 ^ 64)]
          have : 2 ^ 64 - 8 * w + (prevBase + 8 * i) = (prevBase + 8 * (i - w)) + 2 ^ 64 := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hobligSub : dpColSubBlock.res.obligs u1 := by
          simp only [Result.obligs, dpColSubBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            BitVec.add_zero, hu1_a0, hu1_t3, hu1_t5]
          change accessValid (W prevBase + (W i <<< 3) - W (8 * w)) 8 = true
          rw [hsub_addr]
          exact accessValid_of_align8 (by omega) (by omega)
        let u2 := dpColSubBlock.res.st.toState u1 (dpColSubBlock.res.pc.eval u1 + ((base + 4 * 60) - 0x1000#64))
        have hrunSub : Steps im u1 4 4 u2 := symRun_reloc dpColSubBlock (by decide) hcodeSub u1 hu1_pc hobligSub
        have hu2_pres : RegsPreserved [.x6, .x29] u1 u2 := SymState.regsPreserved rfl u1 _
        have hu2_t1 : u2.getReg .x6 = W (count width plain r i) := by
          have hu1_t1 : u1.getReg .x6 = W acc_prev + W (count width plain (r - 1) i) := by
            simp only [u1, SymState.toState_getReg, dpColHeadBlock.res, RegFile.get, E.eval, BinOp.eval,
              ht1, ha0, ht2, bv_sll3_eq i (by omega), hprev_i]; rfl
          have hsub_val : u1.getMem (W prevBase + (W i <<< 3) - W (8 * w)) =
              W (count width plain (r - 1) (i - w)) := by
            rw [hsub_addr, hu1_mem]; exact hprev (i - w) (by omega)
          simp only [u2, SymState.toState_getReg, dpColSubBlock.res, RegFile.get, E.eval, BinOp.eval,
            hu1_t1, hu1_a0, hu1_t3, hu1_t5, hsub_val]
          have hle_sub : count width plain (r - 1) (i - w) ≤ acc_prev + count width plain (r - 1) i := by
            cases i with
            | zero => omega
            | succ j =>
              have hr_eq : r = (r - 1) + 1 := (Nat.sub_add_cancel h1r).symm
              have cs := count_step width plain (r - 1) j
              rw [← hw_eq, ← hr_eq] at cs
              unfold dc at cs; rw [if_pos (by omega)] at cs
              dsimp only [acc_prev]; rw [if_neg (Nat.succ_ne_zero j), Nat.add_sub_cancel]; omega
          have hsub_eq_step := hstep_math
          rw [if_neg hiw] at hsub_eq_step
          have hlt1 := count_lt64 hw54 hr11 plain i (w := width) (k := r)
          have h_sub_nat := count_lt64 hw54 (by omega) plain (i - w) (w := width) (k := r - 1)
          have h_acc_lt : acc_prev < 2 ^ 64 := by
            dsimp only [acc_prev]; split_ifs
            · decide
            · exact count_lt64 hw54 hr11 _ _
          have h_p_lt : count width plain (r - 1) i < 2 ^ 64 := count_lt64 hw54 (by omega) _ _
          exact word_add_sub_eq h_acc_lt h_p_lt h_sub_nat hlt1 hle_sub hsub_eq_step
        have hu2_pc : u2.pc = base + 4 * 64 := by
          simp only [u2, SymState.toState_pc, dpColSubBlock.res, E.eval]
          exact bv_reloc_off base _ _ _ rfl
        exact ⟨u2, 4, le_rfl, hrunSub, hu2_pc, hu2_t1,
          (hu2_pres .x28 (by decide)).trans hu1_t3,
          hu1_pres.trans hu2_pres (fun _ h => h) (fun _ hr => reg_mem_of_subset (by decide) hr),
          fun a => (SymState.memEq_of_nil rfl u1 _ a).trans (hu1_mem a)⟩
    obtain ⟨u2, k_sub, hk_sub, hrunSub, hu2_pc, hu2_t1, hu2_t3, hu2_pres, hu2_mem⟩ := hsub_run
    have hu2_a4 : u2.getReg .x14 = W hiSum' := (hu2_pres .x14 (by decide)).trans ha4
    have hu2_a7 : u2.getReg .x17 = W curBase := (hu2_pres .x17 (by decide)).trans ha7
    have hu2_t0 : u2.getReg .x5 = W mid := (hu2_pres .x5 (by decide)).trans ht0
    have hu2_t2 : u2.getReg .x7 = W i := (hu2_pres .x7 (by decide)).trans ht2
    have hu2_t6 : u2.getReg .x31 = W 512 := (hu2_pres .x31 (by decide)).trans ht6
    have hhi_le583 : hiSum' ≤ 583 := by
      rw [hhi_eq]
      exact (hiSum_le hw54 plain r).trans (Nat.mul_le_mul hr11 (show width - 1 ≤ 53 by omega))
    have hi_le_hiSum : i ≤ hiSum' := by
      have : 2 * mid ≤ hiSum' := by rw [hmid_eq]; omega
      omega
    have hcodeStore : CodeAt im (base + 4 * 64) dpColStoreCode := by
      simpa [dpColStoreCode] using hc 64 4 (by decide) (by decide)
    have hcur_addr_i : W curBase + (W i <<< 3) = W (curBase + 8 * i) :=
      bv_add_shl3 curBase i (by omega)
    have hobligStore : dpColStoreBlock.res.obligs u2 := by
      simp only [Result.obligs, dpColStoreBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        BitVec.add_zero, hu2_a7, hu2_t3]
      change accessValid (W curBase + (W i <<< 3)) 8 = true
      rw [hcur_addr_i]
      exact accessValid_of_align8 (by omega) (by omega)
    let u3 := dpColStoreBlock.res.st.toState u2 (dpColStoreBlock.res.pc.eval u2 + ((base + 4 * 64) - 0x1000#64))
    have hrunStore : Steps im u2 4 4 u3 := symRun_reloc dpColStoreBlock (by decide) hcodeStore u2 hu2_pc hobligStore
    have hu3_pres : RegsPreserved [.x29] u2 u3 := SymState.regsPreserved rfl u2 _
    have hu3_mem_i : u3.getMem (W (curBase + 8 * i)) = W (count width plain r i) := by
      simp only [u3, SymState.toState_getMem, dpColStoreBlock.res, memEval_cons, Addr.eval, E.eval, BinOp.eval,
        BitVec.add_zero, hu2_a7, hu2_t3, hu2_t1, bv_sll3_eq i (by omega), hcur_addr_i, if_pos rfl, ↓reduceIte]
    have hu3_out : MemEqOutside [(curBase, curBase + 4096)] u2 u3 := by
      apply SymState.memEqOutside
      intro kv hkv a ha
      have hrng := ha _ (List.mem_singleton.mpr rfl)
      simp only [dpColStoreBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv
      simp only [Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, hu2_a7, hu2_t3, bv_sll3_eq i (by omega), hcur_addr_i]
      intro e; rw [e, bv_ofNat_toNat_of_lt (by omega : curBase + 8 * i < 2 ^ 64)] at hrng; omega
    have hu3_ne_i {x : Nat} (hx : x < 512) (hne : x ≠ i) : u3.getMem (W (curBase + 8 * x)) = s.getMem (W (curBase + 8 * x)) := by
      have hneW : W (curBase + 8 * x) ≠ W (curBase + 8 * i) :=
        WDp.ofNat_ne (by omega) (by omega) (by omega)
      simp only [u3, SymState.toState_getMem, dpColStoreBlock.res, memEval_cons, Addr.eval, E.eval, BinOp.eval,
        BitVec.add_zero, hu2_a7, hu2_t3, hcur_addr_i, if_neg hneW, memEval_nil]
      exact hu2_mem _
    have hsub_hi_eq : W hiSum' - W i = W (hiSum' - i) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega : hiSum' < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : i < 2 ^ 64), bv_ofNat_toNat_of_lt (by omega : hiSum' - i < 2 ^ 64)]
      have : 2 ^ 64 - i + hiSum' = (hiSum' - i) + 2 ^ 64 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hmir_run : ∃ u4 k_mir, k_mir ≤ 3 ∧ Steps im u3 k_mir k_mir u4 ∧
        u4.pc = base + 4 * 71 ∧
        u4.getReg .x6 = W (count width plain r i) ∧
        (∀ x < 512, x ≤ i → u4.getMem (W (curBase + 8 * x)) = W (count width plain r x)) ∧
        (∀ x < 512, hiSum' - (i + 1) < x → u4.getMem (W (curBase + 8 * x)) = W (count width plain r x)) ∧
        RegsPreserved [.x6, .x28, .x29] s u4 ∧
        MemEqOutside [(curBase, curBase + 4096)] s u4 := by
      by_cases hmir : hiSum' - i < 512
      · have hbr : (W (hiSum' - i)).slt (W 512) = true := by
          rw [slt_ofNat_dp (by omega) (by decide), decide_eq_true hmir]
        have hu3_pc : u3.pc = base + 4 * 68 := by
          dsimp only [u3]
          rw [SymState.toState_pc]
          simp only [dpColStoreBlock.res, E.eval, CmpOp.eval, BinOp.eval, hu2_a4, hu2_t2, hu2_t6,
            hsub_hi_eq, hbr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hcodeMir : CodeAt im (base + 4 * 68) dpColMirCode := by
          simpa [dpColMirCode] using hc 68 3 (by decide) (by decide)
        have hu3_a7 : u3.getReg .x17 = W curBase := (hu3_pres .x17 (by decide)).trans hu2_a7
        have hu3_t1 : u3.getReg .x6 = W (count width plain r i) := (hu3_pres .x6 (by decide)).trans hu2_t1
        have hu3_t4 : u3.getReg .x29 = W (hiSum' - i) := by
          simp only [u3, SymState.toState_getReg, dpColStoreBlock.res, RegFile.get, E.eval, BinOp.eval, hu2_a4, hu2_t2]
          exact hsub_hi_eq
        have hmir_addr : W curBase + (W (hiSum' - i) <<< 3) = W (curBase + 8 * (hiSum' - i)) :=
          bv_add_shl3 curBase (hiSum' - i) (by omega)
        have hobligMir : dpColMirBlock.res.obligs u3 := by
          simp only [Result.obligs, dpColMirBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            BitVec.add_zero, hu3_a7, hu3_t4, bv_sll3_eq (hiSum' - i) (by omega)]
          change accessValid (W curBase + (W (hiSum' - i) <<< 3)) 8 = true
          rw [hmir_addr]
          exact accessValid_of_align8 (by omega) (by omega)
        let u4 := dpColMirBlock.res.st.toState u3 (dpColMirBlock.res.pc.eval u3 + ((base + 4 * 68) - 0x1000#64))
        have hrunMir : Steps im u3 3 3 u4 := symRun_reloc dpColMirBlock (by decide) hcodeMir u3 hu3_pc hobligMir
        have hu4_pres : RegsPreserved [.x29] u3 u4 := SymState.regsPreserved rfl u3 _
        have hpal : count width plain r i = count width plain r (hiSum' - i) := by
          rw [hhi_eq]; exact count_palindromic hw1 plain r i (by rw [← hhi_eq]; exact hi_le_hiSum)
        have hu4_mem_j : u4.getMem (W (curBase + 8 * (hiSum' - i))) = W (count width plain r (hiSum' - i)) := by
          simp only [u4, SymState.toState_getMem, dpColMirBlock.res, memEval_cons, Addr.eval, E.eval, BinOp.eval,
            BitVec.add_zero, hu3_a7, hu3_t4, hu3_t1, bv_sll3_eq (hiSum' - i) (by omega), hmir_addr, if_pos rfl, ↓reduceIte]
          rw [hpal]
        have hu4_ne_j {x : Nat} (hx : x < 512) (hne : x ≠ hiSum' - i) :
            u4.getMem (W (curBase + 8 * x)) = u3.getMem (W (curBase + 8 * x)) := by
          have hneW : W (curBase + 8 * x) ≠ W (curBase + 8 * (hiSum' - i)) :=
            WDp.ofNat_ne (by omega) (by omega) (by omega)
          simp only [u4, SymState.toState_getMem, dpColMirBlock.res, memEval_cons, Addr.eval, E.eval, BinOp.eval,
            BitVec.add_zero, hu3_a7, hu3_t4, bv_sll3_eq (hiSum' - i) (by omega), hmir_addr, if_neg hneW, memEval_nil]
        have hu4_out_u3 : MemEqOutside [(curBase, curBase + 4096)] u3 u4 := by
          apply SymState.memEqOutside
          intro kv hkv a ha
          have hrng := ha _ (List.mem_singleton.mpr rfl)
          simp only [dpColMirBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          subst hkv
          simp only [Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, hu3_a7, hu3_t4, bv_sll3_eq (hiSum' - i) (by omega), hmir_addr]
          intro e; rw [e, bv_ofNat_toNat_of_lt (by omega : curBase + 8 * (hiSum' - i) < 2 ^ 64)] at hrng; omega
        have hu4_pc : u4.pc = base + 4 * 71 := by
          simp only [u4, SymState.toState_pc, dpColMirBlock.res, E.eval]
          exact bv_reloc_off base _ _ _ rfl
        refine ⟨u4, 3, le_rfl, hrunMir, hu4_pc, (hu4_pres .x6 (by decide)).trans hu3_t1, ?_, ?_, ?_, ?_⟩
        · intro x hx hxle
          by_cases hxj : x = hiSum' - i
          · subst hxj; exact hu4_mem_j
          · rw [hu4_ne_j hx hxj]
            by_cases hxi : x = i
            · subst hxi; exact hu3_mem_i
            · rw [hu3_ne_i hx hxi]; exact hcur_lo x (by omega)
        · intro x hx hxgt
          by_cases hxj : x = hiSum' - i
          · subst hxj; exact hu4_mem_j
          · rw [hu4_ne_j hx hxj]
            by_cases hxi : x = i
            · subst hxi; exact hu3_mem_i
            · rw [hu3_ne_i hx hxi]; exact hcur_hi x hx (by omega)
        · exact (hu2_pres.trans hu3_pres (fun _ h => h) (fun _ hr => reg_mem_of_subset (by decide) hr)).trans
            hu4_pres (fun _ h => h) (fun _ hr => reg_mem_of_subset (by decide) hr)
        · intro a ha
          rw [hu4_out_u3 a ha, hu3_out a ha, hu2_mem a]
      · have hbr : (W (hiSum' - i)).slt (W 512) = false := by
          rw [slt_ofNat_dp (by omega) (by decide), decide_eq_false hmir]
        have hu3_pc : u3.pc = base + 4 * 71 := by
          dsimp only [u3]
          rw [SymState.toState_pc]
          simp only [dpColStoreBlock.res, E.eval, CmpOp.eval, BinOp.eval, hu2_a4, hu2_t2, hu2_t6,
            hsub_hi_eq, hbr, Bool.not_false, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        refine ⟨u3, 0, by decide, Steps.refl _, hu3_pc, (hu3_pres .x6 (by decide)).trans hu2_t1, ?_, ?_, ?_, ?_⟩
        · intro x hx hxle
          by_cases hxi : x = i
          · subst hxi; exact hu3_mem_i
          · rw [hu3_ne_i hx hxi]; exact hcur_lo x (by omega)
        · intro x hx hxgt; omega
        · exact hu2_pres.trans hu3_pres (fun _ h => h) (fun _ hr => reg_mem_of_subset (by decide) hr)
        · intro a ha; rw [hu3_out a ha, hu2_mem a]
    obtain ⟨u4, k_mir, hk_mir, hrunMir, hu4_pc, hu4_t1, hu4_lo, hu4_hi, hu4_regs, hu4_out⟩ := hmir_run
    have hu4_t0 : u4.getReg .x5 = W mid := (hu4_regs .x5 (by decide)).trans ht0
    have hu4_t2 : u4.getReg .x7 = W i := (hu4_regs .x7 (by decide)).trans ht2
    have hcodeNext : CodeAt im (base + 4 * 71) dpColNextCode := by
      simpa [dpColNextCode] using hc 71 2 (by decide) (by decide)
    let u5 := dpColNextBlock.res.st.toState u4 (dpColNextBlock.res.pc.eval u4 + ((base + 4 * 71) - 0x1000#64))
    have hrunNext : Steps im u4 2 2 u5 :=
      symRun_reloc dpColNextBlock (by decide) hcodeNext u4 hu4_pc (by simp [Result.obligs, dpColNextBlock.res, Oblig.all])
    have hu5_pres : RegsPreserved [.x7] u4 u5 := SymState.regsPreserved rfl u4 _
    have hu5_mem : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil rfl u4 _
    have hregs_su5 : RegsPreserved [.x6, .x7, .x28, .x29] s u5 :=
      hu4_regs.trans hu5_pres (fun _ hr => reg_mem_of_subset (by decide) hr) (fun _ hr => reg_mem_of_subset (by decide) hr)
    have hadd_i1 : W i + 1#64 = W (i + 1) := (BitVec.ofNat_add i 1).symm
    cases rem' with
    | zero =>
      have himid : i = mid := by omega
      have hbr : (W mid).slt (W (i + 1)) = true := by
        rw [himid, slt_ofNat_dp (by omega) (by omega), decide_eq_true (by omega)]
      have hu5_pc : u5.pc = base + 4 * 73 := by
        dsimp only [u5]
        rw [SymState.toState_pc]
        simp only [dpColNextBlock.res, E.eval, CmpOp.eval, BinOp.eval, hu4_t0, hu4_t2, hadd_i1, hbr,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      refine ⟨u5, 5 + k_sub + 4 + k_mir + 2, 5 + k_sub + 4 + k_mir + 2, by omega, by omega,
        (((hrunH.trans hrunSub).trans hrunStore).trans hrunMir).trans hrunNext,
        hu5_pc, (hregs_su5 .x17 (by decide)).trans ha7, ?_, hregs_su5, fun a ha => (hu5_mem a).trans (hu4_out a ha)⟩
      intro x hx
      rw [hu5_mem]
      by_cases hxle : x ≤ i
      · exact hu4_lo x hx hxle
      · have hgt : hiSum' - (i + 1) < x := by
          have : mid < 511 → mid = hiSum' / 2 := by rw [hmid_eq]; omega
          omega
        exact hu4_hi x hx hgt
    | succ rem'' =>
      have hle_next : ¬ (mid < i + 1) := by omega
      have hbr : (W mid).slt (W (i + 1)) = false := by
        rw [slt_ofNat_dp (by omega) (by omega), decide_eq_false hle_next]
      have hu5_pc : u5.pc = base + 4 * 55 := by
        dsimp only [u5]
        rw [SymState.toState_pc]
        simp only [dpColNextBlock.res, E.eval, CmpOp.eval, BinOp.eval, hu4_t0, hu4_t2, hadd_i1, hbr,
          Bool.not_false, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hu5_t1 : u5.getReg .x6 = W (if i + 1 = 0 then 0 else count width plain r (i + 1 - 1)) := by
        have hx6 := (hu5_pres .x6 (by decide)).trans hu4_t1
        simpa [Nat.succ_ne_zero, Nat.add_sub_cancel] using hx6
      have hu5_t2 : u5.getReg .x7 = W (i + 1) := by
        simp only [u5, SymState.toState_getReg, dpColNextBlock.res, RegFile.get, E.eval, BinOp.eval, hu4_t2, hadd_i1]
      have hu5_prev : DpRowMem u5 prevBase width plain (r - 1) := by
        intro x hx
        rw [hu5_mem, hu4_out _ (fun rng hr => by
          rw [List.mem_singleton] at hr; subst hr
          rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hphi; omega)]
          rcases hdisj with h1 | h2 <;> omega)]
        exact hprev x hx
      obtain ⟨t, st_ih, cyc_ih, hst_ih, hcyc_ih, hrun_ih, htpc, hta7, htrow, htregs, htout⟩ :=
        ih (i + 1) u5 (by omega) (by omega) hu5_pc
          ((hregs_su5 .x10 (by decide)).trans ha0)
          ((hregs_su5 .x14 (by decide)).trans ha4)
          ((hregs_su5 .x16 (by decide)).trans ha6)
          ((hregs_su5 .x17 (by decide)).trans ha7)
          ((hregs_su5 .x5 (by decide)).trans ht0)
          hu5_t1 hu5_t2
          ((hregs_su5 .x30 (by decide)).trans ht5)
          ((hregs_su5 .x31 (by decide)).trans ht6)
          hu5_prev
          (fun x hx => by rw [hu5_mem]; exact hu4_lo x (by omega) (by omega))
          (fun x hx hxgt => by rw [hu5_mem]; exact hu4_hi x hx hxgt)
      refine ⟨t, 5 + k_sub + 4 + k_mir + 2 + st_ih, 5 + k_sub + 4 + k_mir + 2 + cyc_ih,
        by omega, by omega,
        ((((hrunH.trans hrunSub).trans hrunStore).trans hrunMir).trans hrunNext).trans hrun_ih,
        htpc, hta7, htrow,
        hregs_su5.trans htregs (fun _ h => h) (fun _ h => h),
        fun a ha => (htout a ha).trans ((hu5_mem a).trans (hu4_out a ha))⟩

private theorem memEqOutside_sub {a1 b1 a2 b2 : Nat} {s t : MachineState}
    (h : MemEqOutside [(a1, b1)] s t) (h1 : a2 ≤ a1) (h2 : b1 ≤ b2) :
    MemEqOutside [(a2, b2)] s t := fun x hx =>
  h x (fun _ hr => by rw [List.mem_singleton] at hr; subst hr; have := hx _ (List.mem_singleton.mpr rfl); omega)

theorem dp_row_run {im : Image} {base : Word} (hc : CodeSlice im base)
    (width plain count tblBase r : Nat)
    (hw1 : 1 < width) (hw54 : width ≤ 54) (hp63 : plain < 2 ^ 63) (hc11 : count ≤ 11) (h1r : 1 ≤ r) (hrc : r ≤ count)
    (ht8 : tblBase % 8 = 0) (hthi : tblBase + 4096 * (count + 1) ≤ MEMORY_BYTES)
    {s : MachineState} (hpc : s.pc = base + 4 * 42)
    (ha0 : s.getReg .x10 = W (tblBase + 4096 * (r - 1)))
    (ha1 : s.getReg .x11 = W width)
    (ha2 : s.getReg .x12 = W plain)
    (ha3 : s.getReg .x13 = W count)
    (ha4 : s.getReg .x14 = W (hiSum width plain (r - 1)))
    (ha5 : s.getReg .x15 = W r)
    (ht6 : s.getReg .x31 = W 512)
    (hprev : DpRowMem s (tblBase + 4096 * (r - 1)) width plain (r - 1))
    (hcur0 : DpRowZero s (tblBase + 4096 * r)) :
    ∃ t steps cyc, steps ≤ dpRowBound width r - 3 ∧ cyc ≤ dpRowBound width r - 3 ∧
      Steps im s steps cyc t ∧ t.pc = base + 4 * 73 ∧
      t.getReg .x14 = W (hiSum width plain r) ∧
      t.getReg .x17 = W (tblBase + 4096 * r) ∧
      DpRowMem t (tblBase + 4096 * r) width plain r ∧
      RegsPreserved [.x5, .x6, .x7, .x14, .x16, .x17, .x28, .x29, .x30] s t ∧
      MemEqOutside [(tblBase + 4096 * r, tblBase + 4096 * (r + 1))] s t := by
  have hr11 : r ≤ 11 := by omega
  have hmem : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨hprev_hi, hcur_hi_bound, hdisj_rows⟩ := dp_row_bounds h1r hrc (by unfold MEMORY_BYTES at hthi; exact hthi)
  let w := widthAt width plain (r - 1)
  have hw_eq : w = widthAt width plain (r - 1) := rfl
  have hw_lt63 : w < 2 ^ 63 := by unfold w widthAt; split <;> omega
  have hw_pos : 1 ≤ w := widthAt_pos hw1 plain (r - 1)
  have hcodeRH : CodeAt im (base + 4 * 42) dpRowHeadCode := by
    simpa [dpRowHeadCode] using hc 42 2 (by decide) (by decide)
  let u0 := dpRowHeadBlock.res.st.toState s (dpRowHeadBlock.res.pc.eval s + ((base + 4 * 42) - 0x1000#64))
  have hrunRH : Steps im s 2 2 u0 :=
    symRun_reloc dpRowHeadBlock (by decide) hcodeRH s hpc (by simp [Result.obligs, dpRowHeadBlock.res, Oblig.all])
  have hu0_pres : RegsPreserved [.x16] s u0 := SymState.regsPreserved rfl s _
  have hu0_mem : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hcut_run : ∃ u1 k_cut, k_cut ≤ 1 ∧ Steps im u0 k_cut k_cut u1 ∧
      u1.pc = base + 4 * 45 ∧
      u1.getReg .x16 = W w ∧
      RegsPreserved [.x16] s u1 ∧
      ∀ a, u1.getMem a = s.getMem a := by
    have hu0_16 : u0.getReg .x16 = W width := by
      simp only [u0, SymState.toState_getReg, dpRowHeadBlock.res, RegFile.get, E.eval, ha1]
    by_cases hrp : r ≤ plain
    · have hw_val : w = width := by unfold w widthAt; rw [if_pos (by omega)]
      have hbr : (W plain).slt (W r) = false := by
        rw [slt_ofNat_dp hp63 (by omega), decide_eq_false (by omega)]
      have hu0_pc : u0.pc = base + 4 * 45 := by
        dsimp only [u0]; rw [SymState.toState_pc]
        simp only [dpRowHeadBlock.res, E.eval, CmpOp.eval, ha2, ha5, hbr, Bool.not_false, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      exact ⟨u0, 0, by decide, Steps.refl _, hu0_pc, hu0_16.trans (by rw [hw_val]), hu0_pres, hu0_mem⟩
    · have hw_val : w = width - 1 := by unfold w widthAt; rw [if_neg (by omega)]
      have hbr : (W plain).slt (W r) = true := by
        rw [slt_ofNat_dp hp63 (by omega), decide_eq_true (by omega)]
      have hu0_pc : u0.pc = base + 4 * 44 := by
        dsimp only [u0]; rw [SymState.toState_pc]
        simp only [dpRowHeadBlock.res, E.eval, CmpOp.eval, ha2, ha5, hbr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hcodeCut : CodeAt im (base + 4 * 44) dpRowCutCode := by
        simpa [dpRowCutCode] using hc 44 1 (by decide) (by decide)
      let u1 := dpRowCutBlock.res.st.toState u0 (dpRowCutBlock.res.pc.eval u0 + ((base + 4 * 44) - 0x1000#64))
      have hrunCut : Steps im u0 1 1 u1 :=
        symRun_reloc dpRowCutBlock (by decide) hcodeCut u0 hu0_pc (by simp [Result.obligs, dpRowCutBlock.res, Oblig.all])
      have hu1_pres : RegsPreserved [.x16] u0 u1 := SymState.regsPreserved rfl u0 _
      have hu1_16 : u1.getReg .x16 = W w := by
        simp only [u1, SymState.toState_getReg, dpRowCutBlock.res, RegFile.get, E.eval, BinOp.eval, hu0_16]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega : width < 2 ^ 64),
          show (18446744073709551615#64 : Word).toNat = 2 ^ 64 - 1 from rfl,
          hw_val, bv_ofNat_toNat_of_lt (by omega : width - 1 < 2 ^ 64),
          show width + (2 ^ 64 - 1) = (width - 1) + 2 ^ 64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hu1_pc : u1.pc = base + 4 * 45 := by
        simp only [u1, SymState.toState_pc, dpRowCutBlock.res, E.eval]
        exact bv_reloc_off base _ _ _ rfl
      exact ⟨u1, 1, le_rfl, hrunCut, hu1_pc, hu1_16,
        hu0_pres.trans hu1_pres (fun _ h => h) (fun _ h => h),
        fun a => (SymState.memEq_of_nil rfl u0 _ a).trans (hu0_mem a)⟩
  obtain ⟨u1, k_cut, hk_cut, hrunCut, hu1_pc, hu1_16, hu1_pres, hu1_mem⟩ := hcut_run
  have hu1_a0 : u1.getReg .x10 = W (tblBase + 4096 * (r - 1)) := (hu1_pres .x10 (by decide)).trans ha0
  have hu1_a4 : u1.getReg .x14 = W (hiSum width plain (r - 1)) := (hu1_pres .x14 (by decide)).trans ha4
  have hu1_t6 : u1.getReg .x31 = W 512 := (hu1_pres .x31 (by decide)).trans ht6
  let hiSum' := hiSum width plain r
  have hhi_eq : hiSum' = hiSum width plain (r - 1) + w - 1 := by
    have hr_eq : r = (r - 1) + 1 := (Nat.sub_add_cancel h1r).symm
    dsimp only [hiSum', w]; conv_lhs => rw [hr_eq]
    exact hiSum_succ hw1 plain (r - 1)
  have hhi_le583 : hiSum' ≤ 583 := (hiSum_le hw54 plain r).trans (Nat.mul_le_mul hr11 (show width - 1 ≤ 53 by omega))
  have hcodeMid : CodeAt im (base + 4 * 45) dpRowMidCode := by
    simpa [dpRowMidCode] using hc 45 6 (by decide) (by decide)
  let u2 := dpRowMidBlock.res.st.toState u1 (dpRowMidBlock.res.pc.eval u1 + ((base + 4 * 45) - 0x1000#64))
  have hrunMid : Steps im u1 6 6 u2 :=
    symRun_reloc dpRowMidBlock (by decide) hcodeMid u1 hu1_pc (by simp [Result.obligs, dpRowMidBlock.res, Oblig.all])
  have hu2_pres : RegsPreserved [.x5, .x14, .x17] u1 u2 := SymState.regsPreserved rfl u1 _
  have hu2_mem : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
  have hu2_a4 : u2.getReg .x14 = W hiSum' := by
    simp only [u2, SymState.toState_getReg, dpRowMidBlock.res, RegFile.get, E.eval, BinOp.eval, hu1_a4, hu1_16]
    apply BitVec.eq_of_toNat_eq
    have hpre_lt : hiSum width plain (r - 1) + w < 2 ^ 64 := by
      have := hiSum_le hw54 plain (r - 1); omega
    rw [BitVec.toNat_add, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by have := hiSum_le hw54 plain (r - 1); omega),
      bv_ofNat_toNat_of_lt (by omega : w < 2 ^ 64), Nat.mod_eq_of_lt hpre_lt,
      show (18446744073709551615#64 : Word).toNat = 2 ^ 64 - 1 from rfl,
      hhi_eq, bv_ofNat_toNat_of_lt (by omega : hiSum width plain (r - 1) + w - 1 < 2 ^ 64),
      show hiSum width plain (r - 1) + w + (2 ^ 64 - 1) = (hiSum width plain (r - 1) + w - 1) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hu2_a7 : u2.getReg .x17 = W (tblBase + 4096 * r) := by
    simp only [u2, SymState.toState_getReg, dpRowMidBlock.res, RegFile.get, E.eval, BinOp.eval, hu1_a0]
    rw [show (0x00001000#64 : Word) = W 4096 from rfl, ← BitVec.ofNat_add]
    apply congrArg W
    have h4096 : 4096 * (r - 1) + 4096 = 4096 * r := by
      have hr_eq : r = (r - 1) + 1 := (Nat.sub_add_cancel h1r).symm
      conv_rhs => rw [hr_eq]; rw [Nat.mul_add, Nat.mul_one]
    omega
  have hu2_t0_val : (W (hiSum width plain (r - 1)) + W w + 18446744073709551615#64) >>> 1 = W (hiSum' / 2) := by
    have heq4 : W (hiSum width plain (r - 1)) + W w + 18446744073709551615#64 = W hiSum' := by
      have h := hu2_a4
      simpa only [u2, SymState.toState_getReg, dpRowMidBlock.res, RegFile.get, E.eval, BinOp.eval, hu1_a4, hu1_16] using h
    rw [heq4, bv_shr_ofNat_eq _ 1 (by omega), Nat.pow_one]
  let mid := min 511 (hiSum' / 2)
  have hmid_cap : ∃ u3 k_cap, k_cap ≤ 1 ∧ Steps im u2 k_cap k_cap u3 ∧
      u3.pc = base + 4 * 52 ∧
      u3.getReg .x5 = W mid ∧
      u3.getReg .x14 = W hiSum' ∧
      u3.getReg .x16 = W w ∧
      u3.getReg .x17 = W (tblBase + 4096 * r) ∧
      RegsPreserved [.x5, .x14, .x16, .x17] s u3 ∧
      ∀ a, u3.getMem a = s.getMem a := by
    have hregs_su2 : RegsPreserved [.x5, .x14, .x16, .x17] s u2 :=
      hu1_pres.trans hu2_pres (fun _ hr => reg_mem_of_subset (by decide) hr) (fun _ hr => reg_mem_of_subset (by decide) hr)
    have hu2_16 : u2.getReg .x16 = W w := (hu2_pres .x16 (by decide)).trans hu1_16
    by_cases hlt : hiSum' / 2 < 512
    · have hmid_eq : mid = hiSum' / 2 := by dsimp only [mid]; omega
      have hbr : (W (hiSum' / 2)).slt (W 512) = true := by
        rw [slt_ofNat_dp (by omega) (by decide), decide_eq_true hlt]
      have hu2_pc : u2.pc = base + 4 * 52 := by
        dsimp only [u2]; rw [SymState.toState_pc]
        simp only [dpRowMidBlock.res, E.eval, CmpOp.eval, BinOp.eval, hu1_a4, hu1_16, hu1_t6,
          show ((1#64 : Word).toNat % 64) = 1 from rfl, hu2_t0_val, hbr, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hu2_t0 : u2.getReg .x5 = W mid := by
        simp only [u2, SymState.toState_getReg, dpRowMidBlock.res, RegFile.get, E.eval, BinOp.eval, hu1_a4, hu1_16]
        change (W (hiSum width plain (r - 1)) + W w + 18446744073709551615#64) >>> 1 = W mid
        rw [hu2_t0_val, hmid_eq]
      exact ⟨u2, 0, by decide, Steps.refl _, hu2_pc, hu2_t0, hu2_a4, hu2_16, hu2_a7,
        hregs_su2, fun a => (hu2_mem a).trans (hu1_mem a)⟩
    · have hmid_eq : mid = 511 := by dsimp only [mid]; omega
      have hbr : (W (hiSum' / 2)).slt (W 512) = false := by
        rw [slt_ofNat_dp (by omega) (by decide), decide_eq_false hlt]
      have hu2_pc : u2.pc = base + 4 * 51 := by
        dsimp only [u2]; rw [SymState.toState_pc]
        simp only [dpRowMidBlock.res, E.eval, CmpOp.eval, BinOp.eval, hu1_a4, hu1_16, hu1_t6,
          show ((1#64 : Word).toNat % 64) = 1 from rfl, hu2_t0_val, hbr, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hcodeCap : CodeAt im (base + 4 * 51) dpRowMidCapCode := by
        simpa [dpRowMidCapCode] using hc 51 1 (by decide) (by decide)
      let u3 := dpRowMidCapBlock.res.st.toState u2 (dpRowMidCapBlock.res.pc.eval u2 + ((base + 4 * 51) - 0x1000#64))
      have hrunCap : Steps im u2 1 1 u3 :=
        symRun_reloc dpRowMidCapBlock (by decide) hcodeCap u2 hu2_pc (by simp [Result.obligs, dpRowMidCapBlock.res, Oblig.all])
      have hu3_pres : RegsPreserved [.x5] u2 u3 := SymState.regsPreserved rfl u2 _
      have hu3_t0 : u3.getReg .x5 = W mid := by
        have hu2_t6 : u2.getReg .x31 = W 512 := (hregs_su2 .x31 (by decide)).trans ht6
        simp only [u3, SymState.toState_getReg, dpRowMidCapBlock.res, RegFile.get, E.eval, BinOp.eval, hu2_t6, hmid_eq]
        decide
      have hu3_pc : u3.pc = base + 4 * 52 := by
        simp only [u3, SymState.toState_pc, dpRowMidCapBlock.res, E.eval]
        exact bv_reloc_off base _ _ _ rfl
      exact ⟨u3, 1, le_rfl, hrunCap, hu3_pc, hu3_t0,
        (hu3_pres .x14 (by decide)).trans hu2_a4, (hu3_pres .x16 (by decide)).trans hu2_16,
        (hu3_pres .x17 (by decide)).trans hu2_a7,
        hregs_su2.trans hu3_pres (fun _ h => h) (fun _ hr => reg_mem_of_subset (by decide) hr),
        fun a => (SymState.memEq_of_nil rfl u2 _ a).trans ((hu2_mem a).trans (hu1_mem a))⟩
  obtain ⟨u3, k_cap, hk_cap, hrunCap, hu3_pc, hu3_t0, hu3_a4, hu3_16, hu3_a7, hu3_pres, hu3_mem⟩ := hmid_cap
  have hcodePrep : CodeAt im (base + 4 * 52) dpRowPrepCode := by
    simpa [dpRowPrepCode] using hc 52 3 (by decide) (by decide)
  let u4 := dpRowPrepBlock.res.st.toState u3 (dpRowPrepBlock.res.pc.eval u3 + ((base + 4 * 52) - 0x1000#64))
  have hrunPrep : Steps im u3 3 3 u4 :=
    symRun_reloc dpRowPrepBlock (by decide) hcodePrep u3 hu3_pc (by simp [Result.obligs, dpRowPrepBlock.res, Oblig.all])
  have hu4_pc : u4.pc = base + 4 * 55 := by
    simp only [u4, SymState.toState_pc, dpRowPrepBlock.res, E.eval]
    exact bv_reloc_off base _ _ _ rfl
  have hu4_pres : RegsPreserved [.x6, .x7, .x30] u3 u4 := SymState.regsPreserved rfl u3 _
  have hu4_mem : ∀ a, u4.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u3 _ a).trans (hu3_mem a)
  have hregs_su4 : RegsPreserved [.x5, .x6, .x7, .x14, .x16, .x17, .x30] s u4 :=
    hu3_pres.trans hu4_pres (fun _ hr => reg_mem_of_subset (by decide) hr) (fun _ hr => reg_mem_of_subset (by decide) hr)
  have hu4_a6 : u4.getReg .x16 = W w := (hu4_pres .x16 (by decide)).trans hu3_16
  have hu4_t5 : u4.getReg .x30 = W (8 * w) := by
    simp only [u4, SymState.toState_getReg, dpRowPrepBlock.res, RegFile.get, E.eval, BinOp.eval, hu3_16]
    change W w <<< 3 = W (8 * w)
    rw [bv_shl_ofNat_eq w 3 (by decide) (by omega), show (2 ^ 3 : Nat) = 8 from rfl, Nat.mul_comm w 8]
  have hu4_t1 : u4.getReg .x6 = W (if (0 : Nat) = 0 then 0 else WDp.count width plain r (0 - 1)) := by
    simp only [u4, SymState.toState_getReg, dpRowPrepBlock.res, RegFile.get, E.eval, ↓reduceIte]
  have hu4_t2 : u4.getReg .x7 = W 0 := by
    simp only [u4, SymState.toState_getReg, dpRowPrepBlock.res, RegFile.get, E.eval]
  have hprev_u4 : DpRowMem u4 (tblBase + 4096 * (r - 1)) width plain (r - 1) := fun x hx => by
    rw [hu4_mem]; exact hprev x hx
  have hcur_hi_u4 : ∀ x < 512, hiSum' - 0 < x → u4.getMem (W (tblBase + 4096 * r + 8 * x)) = W (WDp.count width plain r x) := by
    intro x hx hxgt
    rw [hu4_mem, hcur0 x hx, count_zero_gt hw1 plain r x (by simpa [hiSum'] using hxgt)]
  obtain ⟨t, st_col, cyc_col, hst_col, hcyc_col, hrun_col, htpc, hta7, htrow, htregs, htout⟩ :=
    dp_col_run hc width plain r (tblBase + 4096 * (r - 1)) (tblBase + 4096 * r) w hiSum' mid
      hw1 hw54 (by omega) h1r hw_eq rfl rfl (by omega) (by omega)
      (by unfold MEMORY_BYTES; exact hprev_hi) (by unfold MEMORY_BYTES; exact hcur_hi_bound) hdisj_rows
      (mid + 1) 0 u4 (by omega) (by omega) hu4_pc
      ((hregs_su4 .x10 (by decide)).trans ha0)
      ((hu4_pres .x14 (by decide)).trans hu3_a4)
      hu4_a6
      ((hu4_pres .x17 (by decide)).trans hu3_a7)
      ((hu4_pres .x5 (by decide)).trans hu3_t0)
      hu4_t1 hu4_t2 hu4_t5
      ((hregs_su4 .x31 (by decide)).trans ht6)
      hprev_u4 (fun x hx => absurd hx (Nat.not_lt_zero _)) hcur_hi_u4
  have hmid_le : mid ≤ min 511 (((width - 1) * r) / 2) := by
    dsimp only [mid, hiSum']
    have hhi : hiSum width plain r ≤ (width - 1) * r := (hiSum_le hw54 plain r).trans_eq (Nat.mul_comm _ _)
    omega
  have hst_bound : st_col ≤ dpRowBound width r - 16 := by
    unfold dpRowBound; omega
  have hcyc_bound : cyc_col ≤ dpRowBound width r - 16 := by
    unfold dpRowBound; omega
  have hrb16 : 16 ≤ dpRowBound width r := by unfold dpRowBound; omega
  refine ⟨t, 2 + k_cut + 6 + k_cap + 3 + st_col, 2 + k_cut + 6 + k_cap + 3 + cyc_col,
    by omega, by omega,
    ((((hrunRH.trans hrunCut).trans hrunMid).trans hrunCap).trans hrunPrep).trans hrun_col,
    htpc, (htregs .x14 (by decide)).trans ((hu4_pres .x14 (by decide)).trans hu3_a4), hta7, htrow,
    hregs_su4.trans htregs (fun _ hr => reg_mem_of_subset (by decide) hr) (fun _ hr => reg_mem_of_subset (by decide) hr),
    fun a ha => (memEqOutside_sub htout (le_refl _)
      (by rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]) a ha).trans (hu4_mem a)⟩

theorem dp_row_loop_run {im : Image} {base : Word} (hc : CodeSlice im base)
    (width plain count tblBase : Nat)
    (hw1 : 1 < width) (hw54 : width ≤ 54) (hp63 : plain < 2 ^ 63) (hc11 : count ≤ 11) (h1c : 1 ≤ count)
    (ht8 : tblBase % 8 = 0) (hthi : tblBase + 4096 * (count + 1) ≤ MEMORY_BYTES) :
    ∀ (rem r : Nat) (s : MachineState),
      r + rem = count + 1 → 1 ≤ rem → 1 ≤ r →
      s.pc = base + 4 * 42 →
      (s.getReg .x1).toNat % 2 = 0 →
      s.getReg .x10 = W (tblBase + 4096 * (r - 1)) →
      s.getReg .x11 = W width →
      s.getReg .x12 = W plain →
      s.getReg .x13 = W count →
      s.getReg .x14 = W (hiSum width plain (r - 1)) →
      s.getReg .x15 = W r →
      s.getReg .x31 = W 512 →
      DpRowMem s (tblBase + 4096 * (r - 1)) width plain (r - 1) →
      (∀ k, r ≤ k → k ≤ count → DpRowZero s (tblBase + 4096 * k)) →
      ∃ t steps cyc, steps ≤ dpRemCost width r rem + 1 ∧ cyc ≤ dpRemCost width r rem + 1 ∧
        Steps im s steps cyc t ∧ t.pc = s.getReg .x1 ∧
        (∀ k, r ≤ k → k ≤ count → DpRowMem t (tblBase + 4096 * k) width plain k) ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31] s t ∧
        MemEqOutside [(tblBase + 4096 * r, tblBase + 4096 * (count + 1))] s t := by
  intro rem
  induction rem with
  | zero => intro r s _ h1; omega
  | succ rem' ih =>
    intro r s hsum _ hr1 hpc hra ha0 ha1 ha2 ha3 ha4 ha5 ht6 hprev hzeros
    have hmem : MEMORY_BYTES = 2 ^ 24 := rfl
    have hrc : r ≤ count := by omega
    obtain ⟨u1, st_r, cyc_r, hst_r, hcyc_r, hrun_r, hu1_pc, hu1_a4, hu1_a7, hu1_row, hu1_regs, hu1_out⟩ :=
      dp_row_run hc width plain count tblBase r hw1 hw54 hp63 hc11 hr1 hrc ht8 hthi
        hpc ha0 ha1 ha2 ha3 ha4 ha5 ht6 hprev (hzeros r (le_refl r) hrc)
    have hcodeRN : CodeAt im (base + 4 * 73) dpRowNextCode := by
      simpa [dpRowNextCode] using hc 73 3 (by decide) (by decide)
    let u2 := dpRowNextBlock.res.st.toState u1 (dpRowNextBlock.res.pc.eval u1 + ((base + 4 * 73) - 0x1000#64))
    have hrunRN : Steps im u1 3 3 u2 :=
      symRun_reloc dpRowNextBlock (by decide) hcodeRN u1 hu1_pc (by simp [Result.obligs, dpRowNextBlock.res, Oblig.all])
    have hu2_pres : RegsPreserved [.x10, .x15] u1 u2 := SymState.regsPreserved rfl u1 _
    have hu2_mem : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
    have hregs_su2 : RegsPreserved [.x5, .x6, .x7, .x10, .x14, .x15, .x16, .x17, .x28, .x29, .x30] s u2 :=
      hu1_regs.trans hu2_pres (fun _ hr => reg_mem_of_subset (by decide) hr) (fun _ hr => reg_mem_of_subset (by decide) hr)
    have hu1_a3 : u1.getReg .x13 = W count := (hu1_regs .x13 (by decide)).trans ha3
    have hu1_a5 : u1.getReg .x15 = W r := (hu1_regs .x15 (by decide)).trans ha5
    have hadd_r1 : W r + 1#64 = W (r + 1) := (BitVec.ofNat_add r 1).symm
    cases rem' with
    | zero =>
      have hreq : r = count := by omega
      have hbr : (W count).slt (W (r + 1)) = true := by
        rw [hreq, slt_ofNat_dp (by omega) (by omega), decide_eq_true (by omega)]
      have hu2_pc : u2.pc = base + 4 * 76 := by
        dsimp only [u2]; rw [SymState.toState_pc]
        simp only [dpRowNextBlock.res, E.eval, CmpOp.eval, BinOp.eval, hu1_a3, hu1_a5, hadd_r1, hbr,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hcodeRet : CodeAt im (base + 4 * 76) [0x00008067#32] := by
        have hsub := hc 76 1 (by decide) (by decide)
        have htake : (sgPreCode.drop 76).take 1 = [0x00008067#32] := rfl
        rwa [htake] at hsub
      have hfetchRet : fetch im u2 = some (.base (.JALR .x0 .x1 0#12)) := by
        rw [CodeAt.fetch_at hcodeRet 0 0x00008067#32 rfl u2 (hu2_pc.trans (BitVec.add_zero _).symm)]; rfl
      have hrunRet : Steps im u2 1 1 (u2.setPC (u2.getReg .x1 &&& ~~~1#64)) := Steps.of_jalr_reg hfetchRet
      have hu2_ra : u2.getReg .x1 = s.getReg .x1 := hregs_su2 .x1 (by decide)
      have hpc_final : u2.getReg .x1 &&& ~~~1#64 = s.getReg .x1 := by
        rw [hu2_ra, even_and_not_one hra]
      have hrb16 : 16 ≤ dpRowBound width r := by unfold dpRowBound; omega
      refine ⟨u2.setPC (u2.getReg .x1 &&& ~~~1#64), st_r + 3 + 1, cyc_r + 3 + 1,
        by simp only [dpRemCost]; omega, by simp only [dpRemCost]; omega,
        (hrun_r.trans hrunRN).trans hrunRet, hpc_final, ?_,
        fun reg hr => by
          rw [MachineState.getReg_setPC]
          exact hregs_su2 reg (fun hm => hr (reg_mem_of_subset (a := [.x5, .x6, .x7, .x10, .x14, .x15, .x16, .x17, .x28, .x29, .x30])
            (b := [.x5, .x6, .x7, .x10, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]) (by decide) hm)),
        fun a ha => by
          rw [MachineState.getMem_setPC, hu2_mem]
          exact memEqOutside_sub hu1_out (le_refl _)
            (Nat.add_le_add_left (Nat.mul_le_mul_left 4096 (by omega)) tblBase) a ha⟩
      intro k hk1 hk2
      obtain rfl : k = r := by omega
      intro x hx
      rw [MachineState.getMem_setPC, hu2_mem]
      exact hu1_row x hx
    | succ rem'' =>
      have hle_next : ¬ (count < r + 1) := by omega
      have hbr : (W count).slt (W (r + 1)) = false := by
        rw [slt_ofNat_dp (by omega) (by omega), decide_eq_false hle_next]
      have hu2_pc : u2.pc = base + 4 * 42 := by
        dsimp only [u2]; rw [SymState.toState_pc]
        simp only [dpRowNextBlock.res, E.eval, CmpOp.eval, BinOp.eval, hu1_a3, hu1_a5, hadd_r1, hbr,
          Bool.not_false, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hu2_a0 : u2.getReg .x10 = W (tblBase + 4096 * (r + 1 - 1)) := by
        simp only [u2, SymState.toState_getReg, dpRowNextBlock.res, RegFile.get, E.eval, hu1_a7, Nat.add_sub_cancel]
      have hu2_a5 : u2.getReg .x15 = W (r + 1) := by
        simp only [u2, SymState.toState_getReg, dpRowNextBlock.res, RegFile.get, E.eval, BinOp.eval, hu1_a5, hadd_r1]
      have hu2_prev : DpRowMem u2 (tblBase + 4096 * (r + 1 - 1)) width plain (r + 1 - 1) := by
        simp only [Nat.add_sub_cancel]
        intro x hx; rw [hu2_mem]; exact hu1_row x hx
      have hu2_zeros : ∀ k, r + 1 ≤ k → k ≤ count → DpRowZero u2 (tblBase + 4096 * k) := by
        intro k hk1 hk2 x hx
        rw [hu2_mem, hu1_out _ (fun rng hr => by
          rw [List.mem_singleton] at hr; subst hr
          rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hthi; omega)]
          omega)]
        exact hzeros k (by omega) hk2 x hx
      obtain ⟨t, st_ih, cyc_ih, hst_ih, hcyc_ih, hrun_ih, htpc, htrows, htregs, htout⟩ :=
        ih (r + 1) u2 (by omega) (by omega) (by omega) hu2_pc
          (by rw [hregs_su2 .x1 (by decide)]; exact hra)
          hu2_a0
          ((hregs_su2 .x11 (by decide)).trans ha1)
          ((hregs_su2 .x12 (by decide)).trans ha2)
          ((hregs_su2 .x13 (by decide)).trans ha3)
          (by simp only [Nat.add_sub_cancel]; exact (hu2_pres .x14 (by decide)).trans hu1_a4)
          hu2_a5
          ((hregs_su2 .x31 (by decide)).trans ht6)
          hu2_prev hu2_zeros
      have hrem_eq : dpRemCost width r (rem'' + 1 + 1) = dpRowBound width r + dpRemCost width (r + 1) (rem'' + 1) := rfl
      have hrb16 : 16 ≤ dpRowBound width r := by unfold dpRowBound; omega
      have hst_bound : st_r + 3 + st_ih ≤ dpRemCost width r (rem'' + 1 + 1) + 1 := by omega
      have hcyc_bound : cyc_r + 3 + cyc_ih ≤ dpRemCost width r (rem'' + 1 + 1) + 1 := by omega
      refine ⟨t, st_r + 3 + st_ih, cyc_r + 3 + cyc_ih, hst_bound, hcyc_bound,
        (hrun_r.trans hrunRN).trans hrun_ih,
        htpc.trans (hregs_su2 .x1 (by decide)), ?_,
        hregs_su2.trans htregs (fun _ hr => reg_mem_of_subset (by decide) hr) (fun _ h => h),
        fun a ha => by
          have h1 := memEqOutside_sub hu1_out (le_refl _)
            (Nat.add_le_add_left (Nat.mul_le_mul_left 4096 (by omega)) tblBase) a ha
          have h2 := memEqOutside_sub htout
            (Nat.add_le_add_left (Nat.mul_le_mul_left 4096 (Nat.le_succ r)) tblBase) (le_refl _) a ha
          rw [h2, hu2_mem, h1]⟩
      intro k hk1 hk2
      by_cases hkr : k = r
      · subst hkr
        intro x hx
        rw [htout _ (fun rng hr => by
          rw [List.mem_singleton] at hr; subst hr
          rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hthi; omega)]
          omega), hu2_mem]
        exact hu1_row x hx
      · exact htrows k (by omega) hk2

private theorem bytesLE_len (n : Nat) : (Survive.bytesLE n 8).length = 8 := by
  simp [Survive.bytesLE]

private theorem dp_drop_append_add {α : Type _} (l₁ l₂ : List α) (k : Nat) :
    (l₁ ++ l₂).drop (l₁.length + k) = l₂.drop k := by
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left]

private theorem wordsLE_drop_take (row : List Nat) (x : Nat) (hx : x < row.length) :
    ((Survive.wordsLE row).drop (8 * x)).take 8 = Survive.bytesLE row[x] 8 := by
  have hlen : (Survive.wordsLE (row.take x)).length = 8 * x := by
    rw [Survive.wordsLE_length, List.length_take, Nat.min_eq_left hx.le, Nat.mul_comm]
  conv_lhs => rw [← List.take_append_drop x row, List.drop_eq_getElem_cons hx]
  rw [Survive.wordsLE, List.flatMap_append, List.flatMap_cons]
  have hrhs : (Survive.wordsLE (row.take x) ++ (Survive.bytesLE row[x] 8 ++
      (row.drop (x + 1)).flatMap (fun n => Survive.bytesLE n 8))).drop (8 * x) =
      Survive.bytesLE row[x] 8 ++ (row.drop (x + 1)).flatMap (fun n => Survive.bytesLE n 8) := by
    rw [← hlen, List.drop_append_length]
  change ((Survive.wordsLE (row.take x) ++ (Survive.bytesLE row[x] 8 ++
      (row.drop (x + 1)).flatMap (fun n => Survive.bytesLE n 8))).drop (8 * x)).take 8 = _
  rw [hrhs]
  conv_lhs => arg 1; rw [← bytesLE_len row[x]]
  exact List.take_append_length

private theorem dpRows_drop_take {w plain : Nat} (hw : 1 < w) :
    ∀ (n k x : Nat), k ≤ n → x < 512 →
      (((Survive.dpRows (widths w plain n)).flatMap Survive.wordsLE).drop (4096 * k + 8 * x)).take 8 =
        Survive.bytesLE (count w plain k x) 8
  | 0, k, x, hk, hx => by
    obtain rfl : k = 0 := by omega
    rw [show widths w plain 0 = [] by simp [widths], Survive.dpRows, List.flatMap_singleton]
    have hlast := last_row hw plain 0
    rw [show widths w plain 0 = [] by simp [widths], Survive.dpRows] at hlast
    change RowOK w plain 0 (1 :: List.replicate 511 0) at hlast
    have hx' : x < (1 :: List.replicate 511 0).length := by rw [hlast.1]; exact hx
    have htake := wordsLE_drop_take (1 :: List.replicate 511 0) x hx'
    rw [hlast.2 x hx'] at htake
    rw [show 4096 * 0 + 8 * x = 8 * x by omega]
    exact htake
  | n + 1, k, x, hk, hx => by
    rw [widths_succ, Survive.dpRows, List.flatMap_append, List.flatMap_singleton]
    have hpre_len : ((Survive.dpRows (widths w plain n)).flatMap Survive.wordsLE).length = 4096 * (n + 1) := by
      rw [Survive.dpRows_bytes_length, widths_length, Nat.mul_comm]
    by_cases hkn : k = n + 1
    · subst k
      rw [show 4096 * (n + 1) + 8 * x = ((Survive.dpRows (widths w plain n)).flatMap Survive.wordsLE).length + 8 * x by omega,
        dp_drop_append_add]
      have hlast := next_row (last_row hw plain n) hw
      have hx' : x < (Survive.dpRow (widthAt w plain n) ((Survive.dpRows (widths w plain n)).getLastD [])).length := by
        rw [hlast.1]; exact hx
      have htake := wordsLE_drop_take _ x hx'
      rw [hlast.2 x hx'] at htake
      exact htake
    · rw [List.drop_append_of_le_length (by rw [hpre_len]; omega),
        List.take_append_of_le_length (by rw [List.length_drop, hpre_len]; omega)]
      exact dpRows_drop_take hw n k x (by omega) hx

theorem dataAt_dpBytes_of_rows {s : MachineState} {tblBase width plain count : Nat}
    (hw1 : 1 < width) (hp : plain ≤ count)
    (hrows : ∀ k ≤ count, DpRowMem s (tblBase + 4096 * k) width plain k) :
    DataAt (Survive.dpBytes width (count - plain) count) tblBase s := by
  have he : Survive.dpBytes width (count - plain) count =
      (Survive.dpRows (widths width plain count)).flatMap Survive.wordsLE := by
    rw [Survive.dpBytes, widths, show count - (count - plain) = plain by omega, min_eq_right hp]
  intro i hi
  rw [he] at hi ⊢
  have hlen : ((Survive.dpRows (widths width plain count)).flatMap Survive.wordsLE).length = 4096 * (count + 1) := by
    rw [Survive.dpRows_bytes_length, widths_length, Nat.mul_comm]
  rw [hlen] at hi
  let k := i / 512
  let x := i % 512
  have hk : k ≤ count := by omega
  have hx : x < 512 := Nat.mod_lt _ (by decide)
  have hslice := dpRows_drop_take (plain := plain) hw1 count k x hk hx
  rw [show 4096 * k + 8 * x = 8 * i by omega] at hslice
  rw [hslice, read_word, show tblBase + 8 * i = tblBase + 4096 * k + 8 * x by omega]
  exact hrows k hk x hx

theorem dp_table_run {im : Image} {base : Word} (hc : CodeSlice im base)
    (width plain count tblBase : Nat)
    (hw1 : 1 < width) (hw54 : width ≤ 54) (hp : plain ≤ count) (hc11 : count ≤ 11) (h1c : 1 ≤ count)
    (ht8 : tblBase % 8 = 0) (hthi : tblBase + 4096 * (count + 1) ≤ MEMORY_BYTES)
    {s : MachineState} (hpc : s.pc = base + 4 * 37) (hra : (s.getReg .x1).toNat % 2 = 0)
    (ha0 : s.getReg .x10 = W tblBase)
    (ha1 : s.getReg .x11 = W width)
    (ha2 : s.getReg .x12 = W plain)
    (ha3 : s.getReg .x13 = W count)
    (hzeros : ∀ k ≤ count, DpRowZero s (tblBase + 4096 * k)) :
    ∃ t steps cyc, steps ≤ dpRemCost width 1 count + 6 ∧ cyc ≤ dpRemCost width 1 count + 6 ∧
      Steps im s steps cyc t ∧ t.pc = s.getReg .x1 ∧
      DataAt (Survive.dpBytes width (count - plain) count) tblBase t ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31] s t ∧
      MemEqOutside [(tblBase, tblBase + 4096 * (count + 1))] s t := by
  have hmem : MEMORY_BYTES = 2 ^ 24 := rfl
  have hp63 : plain < 2 ^ 63 := by omega
  have hcodeI : CodeAt im (base + 4 * 37) dpTableInitCode := by
    simpa [dpTableInitCode] using hc 37 5 (by decide) (by decide)
  have hobligI : dpTableInitBlock.res.obligs s := by
    simp only [Result.obligs, dpTableInitBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      BitVec.add_zero, ha0]
    exact accessValid_of_align8 (by omega) (by omega)
  let u := dpTableInitBlock.res.st.toState s (dpTableInitBlock.res.pc.eval s + ((base + 4 * 37) - 0x1000#64))
  have hrunI : Steps im s 5 5 u := symRun_reloc dpTableInitBlock (by decide) hcodeI s hpc hobligI
  have hupc : u.pc = base + 4 * 42 := by
    simp only [u, SymState.toState_pc, dpTableInitBlock.res, E.eval]
    exact bv_reloc_off base _ _ _ rfl
  have hupres : RegsPreserved [.x5, .x14, .x15, .x31] s u := SymState.regsPreserved rfl s _
  have hu_out : MemEqOutside [(tblBase, tblBase + 8)] s u := by
    apply SymState.memEqOutside
    intro kv hkv a ha
    have hrng := ha _ (List.mem_singleton.mpr rfl)
    simp only [dpTableInitBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv
    simp only [Addr.eval, E.eval, BitVec.add_zero, ha0]
    intro e; rw [e, bv_ofNat_toNat_of_lt (by omega : tblBase < 2 ^ 64)] at hrng; omega
  have hu_row0 : DpRowMem u (tblBase + 4096 * 0) width plain 0 := by
    intro x hx
    cases x with
    | zero =>
      simp only [u, SymState.toState_getMem, dpTableInitBlock.res, memEval_cons, Addr.eval, E.eval,
        BitVec.add_zero, ha0, Nat.mul_zero, Nat.add_zero, if_pos rfl]
      rw [WDp.count, Nat.zero_sub, cntCut, cntW, if_pos rfl]; rfl
    | succ x' =>
      have hneW : W (tblBase + 8 * (x' + 1)) ≠ W tblBase := WDp.ofNat_ne (by omega) (by omega) (by omega)
      have hu_eq : u.getMem (W (tblBase + 8 * (x' + 1))) = 0#64 := by
        simp only [u, SymState.toState_getMem, dpTableInitBlock.res, memEval_cons, Addr.eval, E.eval,
          BitVec.add_zero, ha0, if_neg hneW, memEval_nil]
        exact hzeros 0 (Nat.zero_le _) (x' + 1) hx
      rw [Nat.mul_zero, Nat.add_zero, hu_eq, WDp.count, Nat.zero_sub, cntCut, cntW, if_neg (by omega)]
  have hu_zeros : ∀ k, 1 ≤ k → k ≤ count → DpRowZero u (tblBase + 4096 * k) := by
    intro k hk1 hk2 x hx
    rw [hu_out _ (fun rng hr => by
      rw [List.mem_singleton] at hr; subst hr
      rw [bv_ofNat_toNat_of_lt (by omega : tblBase + 4096 * k + 8 * x < 2 ^ 64)]
      omega)]
    exact hzeros k hk2 x hx
  have hu_a0 : u.getReg .x10 = W (tblBase + 4096 * (1 - 1)) := by
    simpa using (hupres .x10 (by decide)).trans ha0
  have hu_a4 : u.getReg .x14 = W (hiSum width plain (1 - 1)) := by
    simp only [u, SymState.toState_getReg, dpTableInitBlock.res, RegFile.get, E.eval, Nat.sub_self, hiSum]
  have hu_a5 : u.getReg .x15 = W 1 := by
    simp only [u, SymState.toState_getReg, dpTableInitBlock.res, RegFile.get, E.eval]
  have hu_t6 : u.getReg .x31 = W 512 := by
    simp only [u, SymState.toState_getReg, dpTableInitBlock.res, RegFile.get, E.eval]
  obtain ⟨t, st_l, cyc_l, hst_l, hcyc_l, hrun_l, htpc, htrows, htregs, htout⟩ :=
    dp_row_loop_run hc width plain count tblBase hw1 hw54 hp63 hc11 h1c ht8 hthi count 1 u
      (by omega) h1c le_rfl hupc (by rw [hupres .x1 (by decide)]; exact hra)
      hu_a0 ((hupres .x11 (by decide)).trans ha1) ((hupres .x12 (by decide)).trans ha2)
      ((hupres .x13 (by decide)).trans ha3) hu_a4 hu_a5 hu_t6 hu_row0 hu_zeros
  have ht_all_rows : ∀ k ≤ count, DpRowMem t (tblBase + 4096 * k) width plain k := by
    intro k hk
    cases k with
    | zero =>
      intro x hx
      rw [htout _ (fun rng hr => by
        rw [List.mem_singleton] at hr; subst hr
        rw [bv_ofNat_toNat_of_lt (by omega : tblBase + 4096 * 0 + 8 * x < 2 ^ 64)]
        omega)]
      exact hu_row0 x hx
    | succ k' => exact htrows (k' + 1) (by omega) hk
  refine ⟨t, 5 + st_l, 5 + cyc_l, by omega, by omega, hrunI.trans hrun_l,
    htpc.trans (hupres .x1 (by decide)), dataAt_dpBytes_of_rows hw1 hp ht_all_rows,
    hupres.trans htregs (fun _ hr => reg_mem_of_subset (by decide) hr) (fun _ h => h),
    fun a ha => by
      have ha' := ha _ (List.mem_singleton.mpr rfl)
      rw [htout a (fun rng hr => by rw [List.mem_singleton] at hr; subst hr; omega),
        hu_out a (fun rng hr => by rw [List.mem_singleton] at hr; subst hr; omega)]⟩

private theorem dpBytes_len (width cut count : Nat) (hc : cut ≤ count) :
    (Survive.dpBytes width cut count).length = (count + 1) * 4096 := by
  rw [Survive.dpBytes, Survive.dpRows_bytes_length, List.length_append, List.length_replicate,
    List.length_replicate]
  omega

theorem dp_all_run {im : Image} {base : Word} (hc : CodeSlice im base)
    (h4 : base.toNat % 4 = 0) (hb64 : base.toNat + 4 * 77 < 2 ^ 64)
    {s : MachineState} (hp : s.pc = base + 4 * 12)
    (hzero : ∀ j : Nat, 0xfcdf70 + 8 * j < 0xffcf70 → s.getMem (W (0xfcdf70 + 8 * j)) = 0#64) :
    ∃ t steps cyc, steps ≤ 115041 ∧ cyc ≤ 115041 ∧
      Steps im s steps cyc t ∧ t.pc = base + 4 * 77 ∧
      DataAt (Survive.dpBytes 43 0 11) 0xfcdf70 t ∧
      DataAt (Survive.dpBytes 43 2 11) 0xfd9f70 t ∧
      DataAt (Survive.dpBytes 54 0 10) 0xfe5f70 t ∧
      DataAt (Survive.dpBytes 54 1 11) 0xff0f70 t ∧
      MemEqOutside [(0xfcdf70, 0xffcf70)] s t := by
  have hmem : MEMORY_BYTES = 2 ^ 24 := rfl
  -- Call 0: (0xfcdf70, 43, 11, 11) at words 12..17
  have hcP0 : CodeAt im (base + 4 * 12) dpCall0PreCode := by
    simpa [dpCall0PreCode] using hc 12 5 (by decide) (by decide)
  let u0a := dpCall0PreBlock.res.st.toState s (dpCall0PreBlock.res.pc.eval s + ((base + 4 * 12) - 0x1000#64))
  have hrP0 : Steps im s 5 5 u0a := symRun_reloc dpCall0PreBlock (by decide) hcP0 s hp (by simp [Result.obligs, dpCall0PreBlock.res, Oblig.all])
  have hu0a_pc : u0a.pc = base + 4 * 17 := by
    simp only [u0a, SymState.toState_pc, dpCall0PreBlock.res, E.eval]
    exact bv_reloc_off base _ _ _ rfl
  have hcJ0 : CodeAt im (base + 4 * 17) [0x050000ef#32] := hc 17 1 (by decide) (by decide)
  have hfJ0 : fetch im u0a = some (.base (.JAL .x1 80#21)) := by
    rw [CodeAt.fetch_at hcJ0 0 0x050000ef#32 rfl u0a (hu0a_pc.trans (BitVec.add_zero _).symm)]; rfl
  let u0b := (u0a.setReg .x1 (u0a.pc + 4#64)).setPC (u0a.pc + signExtend21 80#21)
  have hrJ0 : Steps im u0a 1 1 u0b := Steps.of_jal_reg hfJ0
  have hu0b_pc : u0b.pc = base + 4 * 37 := by dsimp only [u0b]; change u0a.pc + signExtend21 80#21 = _; rw [hu0a_pc, BitVec.add_assoc]; rfl
  have hu0b_ra : u0b.getReg .x1 = base + 4 * 18 := by
    dsimp only [u0b]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu0a_pc, BitVec.add_assoc]; rfl
  have hu0b_mem : ∀ a, u0b.getMem a = s.getMem a := fun a => by
    rw [jal_getMem, SymState.memEq_of_nil rfl s _ a]
  obtain ⟨t0, st0, cyc0, hst0, hcyc0, hrun0, ht0_pc, ht0_dp, _, ht0_out⟩ :=
    dp_table_run hc 43 11 11 0xfcdf70 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by unfold MEMORY_BYTES; decide) hu0b_pc
      (by rw [hu0b_ra]; exact base_add_4k_even h4 18 (by omega))
      (by dsimp only [u0b]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; simp [u0a, dpCall0PreBlock.res, RegFile.get, E.eval, BinOp.eval])
      (by dsimp only [u0b]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; simp [u0a, dpCall0PreBlock.res, RegFile.get, E.eval])
      (by dsimp only [u0b]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; simp [u0a, dpCall0PreBlock.res, RegFile.get, E.eval])
      (by dsimp only [u0b]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; simp [u0a, dpCall0PreBlock.res, RegFile.get, E.eval])
      (fun k hk x hx => by
        rw [hu0b_mem, show 0xfcdf70 + 4096 * k + 8 * x = 0xfcdf70 + 8 * (512 * k + x) by omega]
        exact hzero (512 * k + x) (by omega))
  rw [hu0b_ra] at ht0_pc
  -- Call 1: (0xfd9f70, 43, 9, 11) at words 18..23
  have hcP1 : CodeAt im (base + 4 * 18) dpCall1PreCode := by
    simpa [dpCall1PreCode] using hc 18 5 (by decide) (by decide)
  let u1a := dpCall1PreBlock.res.st.toState t0 (dpCall1PreBlock.res.pc.eval t0 + ((base + 4 * 18) - 0x1000#64))
  have hrP1 : Steps im t0 5 5 u1a := symRun_reloc dpCall1PreBlock (by decide) hcP1 t0 ht0_pc (by simp [Result.obligs, dpCall1PreBlock.res, Oblig.all])
  have hu1a_pc : u1a.pc = base + 4 * 23 := by
    simp only [u1a, SymState.toState_pc, dpCall1PreBlock.res, E.eval]
    exact bv_reloc_off base _ _ _ rfl
  have hcJ1 : CodeAt im (base + 4 * 23) [0x038000ef#32] := hc 23 1 (by decide) (by decide)
  have hfJ1 : fetch im u1a = some (.base (.JAL .x1 56#21)) := by
    rw [CodeAt.fetch_at hcJ1 0 0x038000ef#32 rfl u1a (hu1a_pc.trans (BitVec.add_zero _).symm)]; rfl
  let u1b := (u1a.setReg .x1 (u1a.pc + 4#64)).setPC (u1a.pc + signExtend21 56#21)
  have hrJ1 : Steps im u1a 1 1 u1b := Steps.of_jal_reg hfJ1
  have hu1b_pc : u1b.pc = base + 4 * 37 := by dsimp only [u1b]; change u1a.pc + signExtend21 56#21 = _; rw [hu1a_pc, BitVec.add_assoc]; rfl
  have hu1b_ra : u1b.getReg .x1 = base + 4 * 24 := by
    dsimp only [u1b]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1a_pc, BitVec.add_assoc]; rfl
  have hu1b_mem : ∀ a, u1b.getMem a = t0.getMem a := fun a => by
    rw [jal_getMem, SymState.memEq_of_nil rfl t0 _ a]
  obtain ⟨t1, st1, cyc1, hst1, hcyc1, hrun1, ht1_pc, ht1_dp, _, ht1_out⟩ :=
    dp_table_run hc 43 9 11 0xfd9f70 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by unfold MEMORY_BYTES; decide) hu1b_pc
      (by rw [hu1b_ra]; exact base_add_4k_even h4 24 (by omega))
      (by dsimp only [u1b]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; simp [u1a, dpCall1PreBlock.res, RegFile.get, E.eval, BinOp.eval])
      (by dsimp only [u1b]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; simp [u1a, dpCall1PreBlock.res, RegFile.get, E.eval])
      (by dsimp only [u1b]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; simp [u1a, dpCall1PreBlock.res, RegFile.get, E.eval])
      (by dsimp only [u1b]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; simp [u1a, dpCall1PreBlock.res, RegFile.get, E.eval])
      (fun k hk x hx => by
        rw [hu1b_mem, ht0_out _ (fun rng hr => by
          rw [List.mem_singleton] at hr; subst hr
          rw [bv_ofNat_toNat_of_lt (by omega : 0xfd9f70 + 4096 * k + 8 * x < 2 ^ 64)]; omega), hu0b_mem,
          show 0xfd9f70 + 4096 * k + 8 * x = 0xfcdf70 + 8 * (6144 + 512 * k + x) by omega]
        exact hzero (6144 + 512 * k + x) (by omega))
  rw [hu1b_ra] at ht1_pc
  -- Call 2: (0xfe5f70, 54, 10, 10) at words 24..29
  have hcP2 : CodeAt im (base + 4 * 24) dpCall2PreCode := by
    simpa [dpCall2PreCode] using hc 24 5 (by decide) (by decide)
  let u2a := dpCall2PreBlock.res.st.toState t1 (dpCall2PreBlock.res.pc.eval t1 + ((base + 4 * 24) - 0x1000#64))
  have hrP2 : Steps im t1 5 5 u2a := symRun_reloc dpCall2PreBlock (by decide) hcP2 t1 ht1_pc (by simp [Result.obligs, dpCall2PreBlock.res, Oblig.all])
  have hu2a_pc : u2a.pc = base + 4 * 29 := by
    simp only [u2a, SymState.toState_pc, dpCall2PreBlock.res, E.eval]
    exact bv_reloc_off base _ _ _ rfl
  have hcJ2 : CodeAt im (base + 4 * 29) [0x020000ef#32] := hc 29 1 (by decide) (by decide)
  have hfJ2 : fetch im u2a = some (.base (.JAL .x1 32#21)) := by
    rw [CodeAt.fetch_at hcJ2 0 0x020000ef#32 rfl u2a (hu2a_pc.trans (BitVec.add_zero _).symm)]; rfl
  let u2b := (u2a.setReg .x1 (u2a.pc + 4#64)).setPC (u2a.pc + signExtend21 32#21)
  have hrJ2 : Steps im u2a 1 1 u2b := Steps.of_jal_reg hfJ2
  have hu2b_pc : u2b.pc = base + 4 * 37 := by dsimp only [u2b]; change u2a.pc + signExtend21 32#21 = _; rw [hu2a_pc, BitVec.add_assoc]; rfl
  have hu2b_ra : u2b.getReg .x1 = base + 4 * 30 := by
    dsimp only [u2b]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu2a_pc, BitVec.add_assoc]; rfl
  have hu2b_mem : ∀ a, u2b.getMem a = t1.getMem a := fun a => by
    rw [jal_getMem, SymState.memEq_of_nil rfl t1 _ a]
  obtain ⟨t2, st2, cyc2, hst2, hcyc2, hrun2, ht2_pc, ht2_dp, _, ht2_out⟩ :=
    dp_table_run hc 54 10 10 0xfe5f70 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by unfold MEMORY_BYTES; decide) hu2b_pc
      (by rw [hu2b_ra]; exact base_add_4k_even h4 30 (by omega))
      (by dsimp only [u2b]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; simp [u2a, dpCall2PreBlock.res, RegFile.get, E.eval, BinOp.eval])
      (by dsimp only [u2b]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; simp [u2a, dpCall2PreBlock.res, RegFile.get, E.eval])
      (by dsimp only [u2b]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; simp [u2a, dpCall2PreBlock.res, RegFile.get, E.eval])
      (by dsimp only [u2b]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; simp [u2a, dpCall2PreBlock.res, RegFile.get, E.eval])
      (fun k hk x hx => by
        rw [hu2b_mem,
          ht1_out _ (fun rng hr => by rw [List.mem_singleton] at hr; subst hr; rw [bv_ofNat_toNat_of_lt (by omega : 0xfe5f70 + 4096 * k + 8 * x < 2 ^ 64)]; omega),
          hu1b_mem,
          ht0_out _ (fun rng hr => by rw [List.mem_singleton] at hr; subst hr; rw [bv_ofNat_toNat_of_lt (by omega : 0xfe5f70 + 4096 * k + 8 * x < 2 ^ 64)]; omega),
          hu0b_mem,
          show 0xfe5f70 + 4096 * k + 8 * x = 0xfcdf70 + 8 * (12288 + 512 * k + x) by omega]
        exact hzero (12288 + 512 * k + x) (by omega))
  rw [hu2b_ra] at ht2_pc
  -- Call 3: (0xff0f70, 54, 10, 11) at words 30..35
  have hcP3 : CodeAt im (base + 4 * 30) dpCall3PreCode := by
    simpa [dpCall3PreCode] using hc 30 5 (by decide) (by decide)
  let u3a := dpCall3PreBlock.res.st.toState t2 (dpCall3PreBlock.res.pc.eval t2 + ((base + 4 * 30) - 0x1000#64))
  have hrP3 : Steps im t2 5 5 u3a := symRun_reloc dpCall3PreBlock (by decide) hcP3 t2 ht2_pc (by simp [Result.obligs, dpCall3PreBlock.res, Oblig.all])
  have hu3a_pc : u3a.pc = base + 4 * 35 := by
    simp only [u3a, SymState.toState_pc, dpCall3PreBlock.res, E.eval]
    exact bv_reloc_off base _ _ _ rfl
  have hcJ3 : CodeAt im (base + 4 * 35) [0x008000ef#32] := hc 35 1 (by decide) (by decide)
  have hfJ3 : fetch im u3a = some (.base (.JAL .x1 8#21)) := by
    rw [CodeAt.fetch_at hcJ3 0 0x008000ef#32 rfl u3a (hu3a_pc.trans (BitVec.add_zero _).symm)]; rfl
  let u3b := (u3a.setReg .x1 (u3a.pc + 4#64)).setPC (u3a.pc + signExtend21 8#21)
  have hrJ3 : Steps im u3a 1 1 u3b := Steps.of_jal_reg hfJ3
  have hu3b_pc : u3b.pc = base + 4 * 37 := by dsimp only [u3b]; change u3a.pc + signExtend21 8#21 = _; rw [hu3a_pc, BitVec.add_assoc]; rfl
  have hu3b_ra : u3b.getReg .x1 = base + 4 * 36 := by
    dsimp only [u3b]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu3a_pc, BitVec.add_assoc]; rfl
  have hu3b_mem : ∀ a, u3b.getMem a = t2.getMem a := fun a => by
    rw [jal_getMem, SymState.memEq_of_nil rfl t2 _ a]
  obtain ⟨t3, st3, cyc3, hst3, hcyc3, hrun3, ht3_pc, ht3_dp, _, ht3_out⟩ :=
    dp_table_run hc 54 10 11 0xff0f70 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by unfold MEMORY_BYTES; decide) hu3b_pc
      (by rw [hu3b_ra]; exact base_add_4k_even h4 36 (by omega))
      (by dsimp only [u3b]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; simp [u3a, dpCall3PreBlock.res, RegFile.get, E.eval, BinOp.eval])
      (by dsimp only [u3b]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; simp [u3a, dpCall3PreBlock.res, RegFile.get, E.eval])
      (by dsimp only [u3b]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; simp [u3a, dpCall3PreBlock.res, RegFile.get, E.eval])
      (by dsimp only [u3b]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; simp [u3a, dpCall3PreBlock.res, RegFile.get, E.eval])
      (fun k hk x hx => by
        rw [hu3b_mem,
          ht2_out _ (fun rng hr => by rw [List.mem_singleton] at hr; subst hr; rw [bv_ofNat_toNat_of_lt (by omega : 0xff0f70 + 4096 * k + 8 * x < 2 ^ 64)]; omega),
          hu2b_mem,
          ht1_out _ (fun rng hr => by rw [List.mem_singleton] at hr; subst hr; rw [bv_ofNat_toNat_of_lt (by omega : 0xff0f70 + 4096 * k + 8 * x < 2 ^ 64)]; omega),
          hu1b_mem,
          ht0_out _ (fun rng hr => by rw [List.mem_singleton] at hr; subst hr; rw [bv_ofNat_toNat_of_lt (by omega : 0xff0f70 + 4096 * k + 8 * x < 2 ^ 64)]; omega),
          hu0b_mem,
          show 0xff0f70 + 4096 * k + 8 * x = 0xfcdf70 + 8 * (17920 + 512 * k + x) by omega]
        exact hzero (17920 + 512 * k + x) (by omega))
  rw [hu3b_ra] at ht3_pc
  -- Word 36: j sg_ntt (base + 4 * 77)
  have hcJn : CodeAt im (base + 4 * 36) [0x0a40006f#32] := hc 36 1 (by decide) (by decide)
  have hfJn : fetch im t3 = some (.base (.JAL .x0 164#21)) := by
    rw [CodeAt.fetch_at hcJn 0 0x0a40006f#32 rfl t3 (ht3_pc.trans (BitVec.add_zero _).symm)]; rfl
  let t4 := t3.setPC (t3.pc + signExtend21 164#21)
  have hrJn : Steps im t3 1 1 t4 := Steps.of_j hfJn
  have ht4_pc : t4.pc = base + 4 * 77 := by
    dsimp only [t4]; change t3.pc + signExtend21 164#21 = _; rw [ht3_pc, BitVec.add_assoc]; rfl
  have ht4_mem : ∀ a, t4.getMem a = t3.getMem a := fun _ => MachineState.getMem_setPC
  have hdp_sum : 5 + 1 + (dpRemCost 43 1 11 + 6) + 5 + 1 + (dpRemCost 43 1 11 + 6) +
      5 + 1 + (dpRemCost 54 1 10 + 6) + 5 + 1 + (dpRemCost 54 1 11 + 6) + 1 = 115041 := by decide
  refine ⟨t4, 5 + 1 + st0 + 5 + 1 + st1 + 5 + 1 + st2 + 5 + 1 + st3 + 1,
    5 + 1 + cyc0 + 5 + 1 + cyc1 + 5 + 1 + cyc2 + 5 + 1 + cyc3 + 1,
    by omega, by omega,
    ((((((((((((hrP0.trans hrJ0).trans hrun0).trans hrP1).trans hrJ1).trans hrun1).trans hrP2).trans hrJ2).trans hrun2).trans hrP3).trans hrJ3).trans hrun3).trans hrJn),
    ht4_pc, ?_, ?_, ?_, fun i hi => by rw [ht4_mem]; exact ht3_dp i hi, ?_⟩
  · intro i hi; rw [ht4_mem]
    have hlen0 : (Survive.dpBytes 43 0 11).length = 49152 := dpBytes_len 43 0 11 (by decide)
    rw [ht3_out _ (fun r hr => by rw [List.mem_singleton] at hr; subst hr; rw [bv_ofNat_toNat_of_lt (by omega : 0xfcdf70 + 8 * i < 2 ^ 64)]; omega),
      hu3b_mem,
      ht2_out _ (fun r hr => by rw [List.mem_singleton] at hr; subst hr; rw [bv_ofNat_toNat_of_lt (by omega : 0xfcdf70 + 8 * i < 2 ^ 64)]; omega),
      hu2b_mem,
      ht1_out _ (fun r hr => by rw [List.mem_singleton] at hr; subst hr; rw [bv_ofNat_toNat_of_lt (by omega : 0xfcdf70 + 8 * i < 2 ^ 64)]; omega),
      hu1b_mem]
    exact ht0_dp i hi
  · intro i hi; rw [ht4_mem]
    have hlen1 : (Survive.dpBytes 43 2 11).length = 49152 := dpBytes_len 43 2 11 (by decide)
    rw [ht3_out _ (fun r hr => by rw [List.mem_singleton] at hr; subst hr; rw [bv_ofNat_toNat_of_lt (by omega : 0xfd9f70 + 8 * i < 2 ^ 64)]; omega),
      hu3b_mem,
      ht2_out _ (fun r hr => by rw [List.mem_singleton] at hr; subst hr; rw [bv_ofNat_toNat_of_lt (by omega : 0xfd9f70 + 8 * i < 2 ^ 64)]; omega),
      hu2b_mem]
    exact ht1_dp i hi
  · intro i hi; rw [ht4_mem]
    have hlen2 : (Survive.dpBytes 54 0 10).length = 45056 := dpBytes_len 54 0 10 (by decide)
    rw [ht3_out _ (fun r hr => by rw [List.mem_singleton] at hr; subst hr; rw [bv_ofNat_toNat_of_lt (by omega : 0xfe5f70 + 8 * i < 2 ^ 64)]; omega),
      hu3b_mem]
    exact ht2_dp i hi
  · intro a ha
    have ha' := ha _ (List.mem_singleton.mpr rfl)
    rw [ht4_mem,
      ht3_out a (fun r hr => by rw [List.mem_singleton] at hr; subst hr; omega), hu3b_mem,
      ht2_out a (fun r hr => by rw [List.mem_singleton] at hr; subst hr; omega), hu2b_mem,
      ht1_out a (fun r hr => by rw [List.mem_singleton] at hr; subst hr; omega), hu1b_mem,
      ht0_out a (fun r hr => by rw [List.mem_singleton] at hr; subst hr; omega), hu0b_mem]

/-! ### 5. Sign Boot Image & `sg_boot_run` -/

def sgMidTailData (_oldData : List Byte) : List Byte :=
  egStream

def bootSgImage (oldSg : Image) : Image :=
  ⟨(0x3e50a06f#32 :: oldSg.code.tail) ++ sgBootCode, sgMidTailData oldSg.data⟩

theorem bootSgImage_byteSize {oldSg : Image} (hc : oldSg.code.length = 11001) (hd : oldSg.data.length = 322752) :
    (bootSgImage oldSg).byteSize = 48860 := by
  unfold bootSgImage sgMidTailData Image.byteSize
  have htail : oldSg.code.tail.length = 11000 := by rw [List.length_tail, hc]
  have hclen : ((0x3e50a06f#32 :: oldSg.code.tail) ++ sgBootCode).length = 11343 := by
    rw [List.length_append, List.length_cons, htail, sgBootCode_length]
  rw [hclen, show egStream.length = 3488 from egStream_length]

theorem bootSgImage_dataBase {oldSg : Image} (hd : oldSg.data.length = 322752) :
    dataBase (bootSgImage oldSg) = 0xfff260 := by
  unfold dataBase bootSgImage sgMidTailData
  rw [egStream_length]
  rfl

theorem bootSgImage_code_eq {oldSg : Image} (hc : 0 < oldSg.code.length) :
    ∀ i, 1 ≤ i → i < oldSg.code.length → (bootSgImage oldSg).code[i]? = oldSg.code[i]? := by
  intro i hi1 hlt
  unfold bootSgImage
  rw [List.getElem?_append_left (by simp only [List.length_cons, List.length_tail]; omega)]
  cases i with
  | zero => omega
  | succ k =>
    rcases hcons : oldSg.code with _ | ⟨hd, tl⟩
    · simp [hcons] at hc
    · rfl

def sgDpConcat : List Byte :=
  Survive.dpBytes 43 0 11 ++ Survive.dpBytes 43 2 11 ++
    Survive.dpBytes 54 0 10 ++ Survive.dpBytes 54 1 11

theorem sgDpConcat_length : sgDpConcat.length = 192512 := by
  unfold sgDpConcat
  rw [List.length_append, List.length_append, List.length_append,
    dpBytes_len 43 0 11 (by decide), dpBytes_len 43 2 11 (by decide),
    dpBytes_len 54 0 10 (by decide), dpBytes_len 54 1 11 (by decide)]

theorem sg_read_initial (sub : Submission) (sk : SecretKey) (msg : Message)
    (lay : sub.layout = layout69) {im : Image} (himg : sub.image .sign = im)
    (hdb : dataBase im = 0xfff260) (hdlen : im.data.length = 3488) :
    let s := initialState sub .sign (sk, msg)
    s.pc = 0x1000#64 ∧ s.getReg .x2 = W 0xfff260 ∧
      DataAt im.data 0xfff260 s ∧
      (∀ a : Word, 2834 ≤ a.toNat → a.toNat < 0xfff260 → s.getMem a = 0#64) ∧
      (∀ i < 4, s.getMem (W (8 * i)) = sk.extractLsb' (64 * i) 64) ∧
      (∀ i < 4, s.getMem (W (48 + 8 * i)) = msg.extractLsb' (64 * i) 64) ∧
      s.getMem 16 = (S2795.skSeedOf sk).extractLsb' 0 64 ∧
      s.getMem 24 = (S2795.skSeedOf sk).extractLsb' 64 64 := by
  let a := dataSt 0xfff260 im.data
  let b := a.writeBytesAsWords (W 0) (bytes sk)
  let c := b.writeBytesAsWords (W 48) (bytes msg)
  have init : initialState sub .sign (sk, msg) = c.setReg .x2 (W 0xfff260) := by
    have h0 : initialState sub .sign (sk, msg) =
        (((initialMachine.writeBytesAsWords (W (dataBase im)) im.data).writeBytesAsWords
          (W 0) (bytes sk)).writeBytesAsWords (W 48) (bytes msg)).setReg .x2 (W (dataBase im)) := by
      simp only [initialState, himg, inputBuffers, lay, List.foldl_cons, List.foldl_nil]; rfl
    rwa [hdb] at h0
  have keepMsg (q : Word) (hq : q.toNat < 48 ∨ 80 ≤ q.toNat) : c.getMem q = b.getMem q :=
    load_ne b 48 32 _ q (len_bytes msg) (by decide) hq
  have keepSk (q : Word) (hq : q.toNat < 0 ∨ 32 ≤ q.toNat) : b.getMem q = a.getMem q :=
    load_ne a 0 32 _ q (len_bytes sk) (by decide) hq
  dsimp only
  rw [init]
  refine ⟨?_, MachineState.getReg_setReg_eq (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [c, b, a, dataSt, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl
  · intro j hj
    have hi : 80 ≤ (W (0xfff260 + 8 * j)).toNat := by rw [bv_ofNat_toNat_of_lt (by rw [hdlen] at hj; omega)]; omega
    exact (keepMsg _ (.inr hi)).trans ((keepSk _ (.inr (by omega))).trans
      (load_word im.data j 0xfff260 initialMachine (by rw [hdlen]; decide) hj))
  · intro q hlo hhi
    exact (keepMsg q (Or.inr (by omega))).trans ((keepSk q (Or.inr (by omega))).trans
      (S2795.Machine.RodInit.data_zero 0xfff260 3488 im.data q hdlen (by decide) hhi))
  · intro i hi
    have hq := keepMsg (W (8 * i)) (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega : 8 * i < 2 ^ 64)]; omega))
    exact hq.trans (by simpa only [Nat.zero_add] using load_bytes a 0 sk rfl (by decide) i (by omega))
  · intro i hi
    exact load_bytes b 48 msg rfl (by decide) i (by omega)
  · exact (keepMsg 16 (by decide)).trans ((load_bytes a 0 sk rfl (by decide) 2 (by decide)).trans (S2795.Machine.RodInit.seed_lo sk))
  · exact (keepMsg 24 (by decide)).trans ((load_bytes a 0 sk rfl (by decide) 3 (by decide)).trans (S2795.Machine.RodInit.seed_hi sk))

theorem sg_boot_run (oldSg : Image) (hc : oldSg.code.length = 11001) (hd : oldSg.data.length = 322752)
    (hntt : oldSg.data.take 109408 = Ntt.data ++ List.replicate 8 0)
    (hdp : (oldSg.data.drop 117808).take 192512 = sgDpConcat)
    (hz : oldSg.data.drop 322160 = List.replicate 592 0)
    (htail : (oldSg.data.drop 310320).take 11840 = Survive.vfTail.take 11840)
    (hpre : (oldSg.data.drop 109408).take 8400 = lzW.flatMap u32le)
    (sub : Submission) (sk : SecretKey) (msg : Message)
    (lay : sub.layout = layout69) (himg : sub.image .sign = bootSgImage oldSg) :
    let im := bootSgImage oldSg
    let s := initialState sub .sign (sk, msg)
    ∃ a k cyc, k ≤ 1640000 ∧ cyc ≤ 1880000 ∧ Steps im s k cyc a ∧
      a.pc = 0x13dc#64 ∧ a.getReg .x2 = 0xfb1340#64 ∧
      DataAt oldSg.data 0xfb1340 a ∧
      (∀ i < 4, a.getMem (W (8 * i)) = sk.extractLsb' (64 * i) 64) ∧
      (∀ i < 4, a.getMem (W (48 + 8 * i)) = msg.extractLsb' (64 * i) 64) ∧
      a.getMem 16 = (S2795.skSeedOf sk).extractLsb' 0 64 ∧
      a.getMem 24 = (S2795.skSeedOf sk).extractLsb' 64 64 := by
  intro im s
  have him_db : dataBase im = 0xfff260 := bootSgImage_dataBase hd
  have him_dlen : im.data.length = 3488 := egStream_length
  obtain ⟨hpc0, hsp0, hdata0, hzero0, hsk0, hmsg0, hslo0, hshi0⟩ :=
    sg_read_initial sub sk msg lay himg him_db him_dlen
  have hc0 : CodeAt im 0x1000#64 [0x3e50a06f#32] :=
    ⟨by decide, by decide, by decide, ⟨oldSg.code.tail ++ sgBootCode, by simp [im, bootSgImage]⟩⟩
  have hf0 : fetch im s = some (.base (.JAL .x0 0xabe4#21)) := by
    rw [CodeAt.fetch_at hc0 0 0x3e50a06f#32 rfl s (hpc0.trans (BitVec.add_zero _).symm)]; rfl
  let s1 := s.setPC (s.pc + signExtend21 0xabe4#21)
  have hrun0 : Steps im s 1 1 s1 := Steps.of_j hf0
  have hs1_pc : s1.pc = 0xbbe4#64 := by dsimp only [s1]; change s.pc + signExtend21 0xabe4#21 = _; rw [hpc0]; rfl
  have hs1_mem : ∀ a, s1.getMem a = s.getMem a := fun _ => MachineState.getMem_setPC
  have hcBoot : CodeAt im 0xbbe4#64 sgBootCode := by
    apply CodeAt.of_append (pre := 0x3e50a06f#32 :: oldSg.code.tail) (post := [])
    · rw [List.append_nil]; rfl
    · rw [List.length_cons, List.length_tail, hc]; rfl
    · rw [List.length_cons, List.length_tail, hc, sgBootCode_length]; decide
  -- 1. stage the stream to 0x100000
  have hcStage : CodeAt im 0xbbe4#64 sgStageCode := by
    have hsub := CodeAt.sub hcBoot 0 10 (by rw [sgBootCode_length]; decide)
    have htake : sgBootCode.take 10 = sgStageCode := by
      have h := mid_slice [] sgStageCode ((egInitCode ++ egLoopCode ++ egMidCode ++ egDecCode) ++ sgPreCode.drop 12 ++
        nttSynthCode 0xfb1340 ++ sgCleanupCode)
      rw [List.nil_append, sgStageCode_length, List.length_nil, List.drop_zero] at h
      rw [← h]; simp only [sgBootCode, List.append_assoc]
    rw [BitVec.add_zero, List.drop_zero, htake] at hsub
    exact hsub
  obtain ⟨u0, hrunStage, hu0_pc, hu0_dst, hu0_zero, hu0_out⟩ := sg_stage_run hcStage hs1_pc
  have hstaged : ∀ i < 436, u0.getMem (W (0x100000 + 8 * i)) = bytesToWordLE ((egStream.drop (8 * i)).take 8) := by
    intro i hi
    rw [hu0_dst i hi, hs1_mem, hdata0 i (by rw [him_dlen]; omega)]
    rfl
  clear him_dlen
  -- 2. LZ-decode both blocks
  have hcLz : CodeAt im 0xbc0c#64 (egInitCode ++ egLoopCode ++ egMidCode ++ egDecCode) := by
    have hsub := CodeAt.sub hcBoot 10 65 (by rw [sgBootCode_length]; decide)
    have heqpc : (0xbbe4#64 : Word) + W (4 * 10) = 0xbc0c#64 := rfl
    have htake : (sgBootCode.drop 10).take 65 = egInitCode ++ egLoopCode ++ egMidCode ++ egDecCode := by
      have h := mid_slice sgStageCode (egInitCode ++ egLoopCode ++ egMidCode ++ egDecCode) (sgPreCode.drop 12 ++
        nttSynthCode 0xfb1340 ++ sgCleanupCode)
      rw [sgStageCode_length, lzAllCode_length] at h
      rw [← h]; simp only [sgBootCode, List.append_assoc]
    rwa [heqpc, htake] at hsub
  obtain ⟨u1, hrunLz, hu1_pc, hu1_dst, hu1_tail, hu1_out⟩ := eg_run hcLz (by decide) (by decide)
    (by simpa [show (0xbbe4#64 : Word) + 4 * 10 = 0xbc0c#64 from rfl] using hu0_pc) hstaged
  have hzero_dp : ∀ j : Nat, 0xfcdf70 + 8 * j < 0xffcf70 → u1.getMem (W (0xfcdf70 + 8 * j)) = 0#64 := by
    intro j hj
    rw [hu1_out _ (.inr (.inl (by rw [bv_ofNat_toNat_of_lt (by omega : 0xfcdf70 + 8 * j < 2 ^ 64)]; omega))),
      hu0_out _ (fun r hr => by
        rw [bv_ofNat_toNat_of_lt (by omega : 0xfcdf70 + 8 * j < 2 ^ 64)]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega),
      hs1_mem]
    exact hzero0 _ (by rw [bv_ofNat_toNat_of_lt (by omega : 0xfcdf70 + 8 * j < 2 ^ 64)]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega : 0xfcdf70 + 8 * j < 2 ^ 64)]; omega)
  -- 3. DP tables
  have hcDp : CodeAt im 0xbd10#64 dpPreCode := by
    have hsub := CodeAt.sub hcBoot 75 65 (by rw [sgBootCode_length]; decide)
    have heqpc : (0xbbe4#64 : Word) + W (4 * 75) = 0xbd10#64 := rfl
    have htake : (sgBootCode.drop 75).take 65 = dpPreCode := by
      have hl : (sgStageCode ++ (egInitCode ++ egLoopCode ++ egMidCode ++ egDecCode)).length = 75 := by
        rw [List.length_append, sgStageCode_length, lzAllCode_length]
      have h := mid_slice (sgStageCode ++ (egInitCode ++ egLoopCode ++ egMidCode ++ egDecCode)) (sgPreCode.drop 12)
        (nttSynthCode 0xfb1340 ++ sgCleanupCode)
      rw [hl, sgPreDrop_length] at h
      show _ = sgPreCode.drop 12
      rw [← h]; simp only [sgBootCode, List.append_assoc]
    rwa [heqpc, htake] at hsub
  obtain ⟨u2, st_dp, cyc_dp, hst_dp, hcyc_dp, hrunDp, hu2_pc, hu2_dp0, hu2_dp1, hu2_dp2, hu2_dp3, hu2_out⟩ :=
    dp_all_run (CodeSlice.of_dpPre hcDp (by decide)) (by decide) (by decide)
      (by rw [hu1_pc]; rfl) hzero_dp
  -- 4. NTT data
  have hcNtt : CodeAt im 0xbe14#64 (nttSynthCode 0xfb1340) := by
    have hsub := CodeAt.sub hcBoot 140 199 (by rw [sgBootCode_length]; decide)
    have heqpc : (0xbbe4#64 : Word) + W (4 * 140) = 0xbe14#64 := rfl
    have htake : (sgBootCode.drop 140).take 199 = nttSynthCode 0xfb1340 := by
      have hlen_ntt := nttSynthCode_length 0xfb1340 (Or.inr rfl)
      have hl : (sgStageCode ++ (egInitCode ++ egLoopCode ++ egMidCode ++ egDecCode) ++ sgPreCode.drop 12).length = 140 := by
        rw [List.length_append, List.length_append, sgStageCode_length, lzAllCode_length, sgPreDrop_length]
      have h := mid_slice (sgStageCode ++ (egInitCode ++ egLoopCode ++ egMidCode ++ egDecCode) ++ sgPreCode.drop 12)
        (nttSynthCode 0xfb1340) sgCleanupCode
      rw [hl, hlen_ntt] at h
      rw [← h]; simp only [sgBootCode, List.append_assoc]
    rwa [heqpc, htake] at hsub
  obtain ⟨u3, st_n, cyc_n, hst_n, hcyc_n, hrunNtt, hu3_pc, _, hu3_ntt, hu3_out⟩ :=
    ntt_synth_run (Or.inr rfl) hcNtt (by decide) (by decide)
      (by simpa [show (0xbd10#64 - 48#64 : Word) + 4 * 77 = 0xbe14#64 from rfl] using hu2_pc)
  -- 5. cleanup
  have hcClean : CodeAt im 0xc130#64 sgCleanupCode := by
    have hsub := CodeAt.sub hcBoot 339 3 (by rw [sgBootCode_length])
    have heqpc : (0xbbe4#64 : Word) + W (4 * 339) = 0xc130#64 := rfl
    have htake : (sgBootCode.drop 339).take 3 = sgCleanupCode := by
      have hl : (sgStageCode ++ (egInitCode ++ egLoopCode ++ egMidCode ++ egDecCode) ++ sgPreCode.drop 12 ++
          nttSynthCode 0xfb1340).length = 339 := by
        rw [List.length_append, List.length_append, List.length_append, sgStageCode_length, lzAllCode_length,
          sgPreDrop_length, nttSynthCode_length 0xfb1340 (Or.inr rfl)]
      have h := mid_slice (sgStageCode ++ (egInitCode ++ egLoopCode ++ egMidCode ++ egDecCode) ++ sgPreCode.drop 12 ++
        nttSynthCode 0xfb1340) sgCleanupCode []
      rw [hl, sgCleanupCode_length, List.append_nil] at h
      rw [← h]; simp only [sgBootCode, List.append_assoc]
    rwa [heqpc, htake] at hsub
  let a := sgCleanupBlock.res.toState u3
  have hrunC : Steps im u3 3 3 a :=
    symRun_sound sgCleanupBlock hcClean u3
      (by simpa [show (0xbe14#64 : Word) + 4 * 199 = 0xc130#64 from rfl] using hu3_pc)
      (by simp [Result.obligs, sgCleanupBlock.res, Oblig.all])
  have ha_pc : a.pc = 0x13dc#64 := rfl
  have ha_x2 : a.getReg .x2 = 0xfb1340#64 := by
    simp only [a, Result.toState_getReg, sgCleanupBlock.res, RegFile.get, E.eval]
  have ha_mem : ∀ p, a.getMem p = u3.getMem p := SymState.memEq_of_nil rfl u3 _
  have hfr : ∀ p : Word, p.toNat + 8 ≤ 0xffcf70 → (p.toNat < 0x100000 ∨ 0x1014e0 ≤ p.toNat) →
      a.getMem p = u3.getMem p := fun p _ _ => ha_mem p
  have hu_mem_lo : ∀ p : Word, p.toNat < 0x100000 → a.getMem p = s.getMem p := fun p hp => by
    rw [ha_mem,
      hu3_out p (fun r hr => by rw [List.mem_singleton] at hr; subst hr; omega),
      hu2_out p (fun r hr => by rw [List.mem_singleton] at hr; subst hr; omega),
      hu1_out p (.inl (by omega)),
      hu0_out p (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega),
      hs1_mem]
  have hntt_slice {k : Nat} (hk : 8 * k < 109400) :
      (oldSg.data.drop (8 * k)).take 8 = (Ntt.data.drop (8 * k)).take 8 := by
    have ht1 : (oldSg.data.drop (8 * k)).take 8 = ((oldSg.data.take 109408).drop (8 * k)).take 8 := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    rw [ht1, hntt, List.drop_append_of_le_length (by rw [Ntt.data_length]; omega),
      List.take_append_of_le_length (by rw [List.length_drop, Ntt.data_length]; omega)]
  have hdp_len0 : (Survive.dpBytes 43 0 11).length = 49152 := dpBytes_len 43 0 11 (by decide)
  have hdp_len1 : (Survive.dpBytes 43 2 11).length = 49152 := dpBytes_len 43 2 11 (by decide)
  have hdp_len2 : (Survive.dpBytes 54 0 10).length = 45056 := dpBytes_len 54 0 10 (by decide)
  have hdp_len3 : (Survive.dpBytes 54 1 11).length = 49152 := dpBytes_len 54 1 11 (by decide)
  have hdp_slice {off : Nat} (hoff : off + 8 ≤ 192512) :
      (oldSg.data.drop (117808 + off)).take 8 = (sgDpConcat.drop off).take 8 := by
    have ht1 : (oldSg.data.drop (117808 + off)).take 8 = (((oldSg.data.drop 117808).take 192512).drop off).take 8 := by
      rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]
    rw [ht1, hdp]
  refine ⟨a, 1 + 2620 + 399675 + st_dp + st_n + 3, 1 + 2620 + 399675 + cyc_dp + cyc_n + 3,
    by omega, by omega,
    ((((hrun0.trans hrunStage).trans hrunLz).trans hrunDp).trans hrunNtt).trans hrunC,
    ha_pc, ha_x2, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hd] at hi
    by_cases h0 : i < 13675
    · rw [hfr _ (by rw [bv_ofNat_toNat_of_lt (by omega : 0xfb1340 + 8 * i < 2 ^ 64)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega : 0xfb1340 + 8 * i < 2 ^ 64)]; omega), hntt_slice (by omega), ← hu3_ntt i (by rw [Ntt.data_length]; omega)]
    · by_cases h1 : i = 13675
      · subst h1
        have hzero_slice : (oldSg.data.drop (8 * 13675)).take 8 = List.replicate 8 0 := by
          have ht1 : (oldSg.data.drop 109400).take 8 = ((oldSg.data.take 109408).drop 109400).take 8 := by
            rw [List.drop_take, List.take_take]; rfl
          rw [show 8 * 13675 = 109400 from rfl, ht1, hntt, ← Ntt.data_length, List.drop_append_length]
          rfl
        rw [hzero_slice, show bytesToWordLE (List.replicate 8 0) = 0#64 from rfl,
          hfr _ (by rw [bv_ofNat_toNat_of_lt (by decide : 0xfb1340 + 8 * 13675 < 2 ^ 64)]; decide)
            (by rw [bv_ofNat_toNat_of_lt (by decide : 0xfb1340 + 8 * 13675 < 2 ^ 64)]; decide),
          hu3_out _ (fun r hr => by rw [List.mem_singleton] at hr; subst hr; rw [bv_ofNat_toNat_of_lt (by decide)]; decide),
          hu2_out _ (fun r hr => by rw [List.mem_singleton] at hr; subst hr; rw [bv_ofNat_toNat_of_lt (by decide)]; decide),
          hu1_out _ (.inl (by rw [bv_ofNat_toNat_of_lt (by decide)])),
          hu0_out _ (fun r hr => by
            rw [bv_ofNat_toNat_of_lt (by decide)]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> decide),
          hs1_mem]
        exact hzero0 _ (by decide) (by decide)
      · by_cases h2 : i < 14726
        · let j := i - 13676
          have hj : j < 1050 := by omega
          have him_slice : (oldSg.data.drop (8 * i)).take 8 = ((lzW.flatMap u32le).drop (8 * j)).take 8 := by
            have hmid : (oldSg.data.drop (8 * i)).take 8 = (((oldSg.data.drop 109408).take 8400).drop (8 * j)).take 8 := by
              rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega),
                show 109408 + 8 * j = 8 * i by omega]
            rw [hmid, hpre]
          rw [him_slice, hfr _ (by rw [bv_ofNat_toNat_of_lt (by omega : 0xfb1340 + 8 * i < 2 ^ 64)]; omega)
              (by rw [bv_ofNat_toNat_of_lt (by omega : 0xfb1340 + 8 * i < 2 ^ 64)]; omega),
            hu3_out _ (fun r hr => by rw [List.mem_singleton] at hr; subst hr; rw [bv_ofNat_toNat_of_lt (by omega : 0xfb1340 + 8 * i < 2 ^ 64)]; omega),
            hu2_out _ (fun r hr => by rw [List.mem_singleton] at hr; subst hr; rw [bv_ofNat_toNat_of_lt (by omega : 0xfb1340 + 8 * i < 2 ^ 64)]; omega),
            show 0xfb1340 + 8 * i = 0xfcbea0 + 8 * j by omega, hu1_dst j hj]
        · by_cases h3 : i < 20870
          · let j := i - 14726
            have hslice := hdp_slice (off := 8 * j) (by omega)
            rw [show 117808 + 8 * j = 8 * i by omega] at hslice
            rw [hslice]
            have hsub : (sgDpConcat.drop (8 * j)).take 8 = ((Survive.dpBytes 43 0 11).drop (8 * j)).take 8 := by
              unfold sgDpConcat; simp only [List.append_assoc]
              rw [List.drop_append_of_le_length (by rw [hdp_len0]; omega),
                List.take_append_of_le_length (by simp only [List.length_drop, hdp_len0]; omega)]
            rw [hsub, hfr _ (by rw [bv_ofNat_toNat_of_lt (by omega : 0xfb1340 + 8 * i < 2 ^ 64)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega : 0xfb1340 + 8 * i < 2 ^ 64)]; omega),
              hu3_out _ (fun r hr => by rw [List.mem_singleton] at hr; subst hr; rw [bv_ofNat_toNat_of_lt (by omega : 0xfb1340 + 8 * i < 2 ^ 64)]; omega),
              show 0xfb1340 + 8 * i = 0xfcdf70 + 8 * j by omega]
            exact hu2_dp0 j (by rw [hdp_len0]; omega)
          · by_cases h4 : i < 27014
            · let j := i - 20870
              have hslice := hdp_slice (off := 49152 + 8 * j) (by omega)
              rw [show 117808 + (49152 + 8 * j) = 8 * i by omega] at hslice
              rw [hslice]
              have hsub : (sgDpConcat.drop (49152 + 8 * j)).take 8 = ((Survive.dpBytes 43 2 11).drop (8 * j)).take 8 := by
                unfold sgDpConcat; simp only [List.append_assoc]
                rw [show 49152 + 8 * j = (Survive.dpBytes 43 0 11).length + 8 * j by rw [hdp_len0],
                  dp_drop_append_add,
                  List.drop_append_of_le_length (by rw [hdp_len1]; omega),
                  List.take_append_of_le_length (by simp only [List.length_drop, hdp_len1]; omega)]
              rw [hsub, hfr _ (by rw [bv_ofNat_toNat_of_lt (by omega : 0xfb1340 + 8 * i < 2 ^ 64)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega : 0xfb1340 + 8 * i < 2 ^ 64)]; omega),
                hu3_out _ (fun r hr => by rw [List.mem_singleton] at hr; subst hr; rw [bv_ofNat_toNat_of_lt (by omega : 0xfb1340 + 8 * i < 2 ^ 64)]; omega),
                show 0xfb1340 + 8 * i = 0xfd9f70 + 8 * j by omega]
              exact hu2_dp1 j (by rw [hdp_len1]; omega)
            · by_cases h5 : i < 32646
              · let j := i - 27014
                have hslice := hdp_slice (off := 98304 + 8 * j) (by omega)
                rw [show 117808 + (98304 + 8 * j) = 8 * i by omega] at hslice
                rw [hslice]
                have hsub : (sgDpConcat.drop (98304 + 8 * j)).take 8 = ((Survive.dpBytes 54 0 10).drop (8 * j)).take 8 := by
                  unfold sgDpConcat; simp only [List.append_assoc]
                  rw [show 98304 + 8 * j = (Survive.dpBytes 43 0 11).length + (49152 + 8 * j) by rw [hdp_len0]; omega,
                    dp_drop_append_add,
                    show 49152 + 8 * j = (Survive.dpBytes 43 2 11).length + 8 * j by rw [hdp_len1],
                    dp_drop_append_add,
                    List.drop_append_of_le_length (by rw [hdp_len2]; omega),
                    List.take_append_of_le_length (by simp only [List.length_drop, hdp_len2]; omega)]
                rw [hsub, hfr _ (by rw [bv_ofNat_toNat_of_lt (by omega : 0xfb1340 + 8 * i < 2 ^ 64)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega : 0xfb1340 + 8 * i < 2 ^ 64)]; omega),
                  hu3_out _ (fun r hr => by rw [List.mem_singleton] at hr; subst hr; rw [bv_ofNat_toNat_of_lt (by omega : 0xfb1340 + 8 * i < 2 ^ 64)]; omega),
                  show 0xfb1340 + 8 * i = 0xfe5f70 + 8 * j by omega]
                exact hu2_dp2 j (by rw [hdp_len2]; omega)
              · by_cases h6 : i < 38790
                · let j := i - 32646
                  have hslice := hdp_slice (off := 143360 + 8 * j) (by omega)
                  rw [show 117808 + (143360 + 8 * j) = 8 * i by omega] at hslice
                  rw [hslice]
                  have hsub : (sgDpConcat.drop (143360 + 8 * j)).take 8 = ((Survive.dpBytes 54 1 11).drop (8 * j)).take 8 := by
                    unfold sgDpConcat; simp only [List.append_assoc]
                    rw [show 143360 + 8 * j = (Survive.dpBytes 43 0 11).length + (94208 + 8 * j) by rw [hdp_len0]; omega,
                      dp_drop_append_add,
                      show 94208 + 8 * j = (Survive.dpBytes 43 2 11).length + (45056 + 8 * j) by rw [hdp_len1]; omega,
                      dp_drop_append_add,
                      show 45056 + 8 * j = (Survive.dpBytes 54 0 10).length + 8 * j by rw [hdp_len2],
                      dp_drop_append_add]
                  rw [hsub, hfr _ (by rw [bv_ofNat_toNat_of_lt (by omega : 0xfb1340 + 8 * i < 2 ^ 64)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega : 0xfb1340 + 8 * i < 2 ^ 64)]; omega),
                    hu3_out _ (fun r hr => by rw [List.mem_singleton] at hr; subst hr; rw [bv_ofNat_toNat_of_lt (by omega : 0xfb1340 + 8 * i < 2 ^ 64)]; omega),
                    show 0xfb1340 + 8 * i = 0xff0f70 + 8 * j by omega]
                  exact hu2_dp3 j (by rw [hdp_len3]; omega)
                · let j := i - 38790
                  have hj : j < 1554 := by omega
                  by_cases hjm : j < 1480
                  · have hts : (oldSg.data.drop (8 * i)).take 8 = (Survive.vfTail.drop (8 * j)).take 8 := by
                      have h1 : (oldSg.data.drop (8 * i)).take 8 = (((oldSg.data.drop 310320).take 11840).drop (8 * j)).take 8 := by
                        rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega),
                          show 310320 + 8 * j = 8 * i by omega]
                      rw [h1, htail, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
                    rw [hts, ha_mem,
                      hu3_out _ (fun r hr => by rw [List.mem_singleton] at hr; subst hr; rw [bv_ofNat_toNat_of_lt (by omega : 0xfb1340 + 8 * i < 2 ^ 64)]; omega),
                      hu2_out _ (fun r hr => by rw [List.mem_singleton] at hr; subst hr; rw [bv_ofNat_toNat_of_lt (by omega : 0xfb1340 + 8 * i < 2 ^ 64)]; omega),
                      show 0xfb1340 + 8 * i = 0xffcf70 + 8 * j by omega, hu1_tail j hjm]
                  · have hzs : (oldSg.data.drop (8 * i)).take 8 = List.replicate 8 0 := by
                      rw [show 8 * i = 322160 + 8 * (j - 1480) by omega, ← List.drop_drop, hz,
                        List.drop_replicate, List.take_replicate, Nat.min_eq_left (by omega)]
                    rw [hzs, show bytesToWordLE (List.replicate 8 0) = 0#64 from rfl, ha_mem,
                      hu3_out _ (fun r hr => by rw [List.mem_singleton] at hr; subst hr; rw [bv_ofNat_toNat_of_lt (by omega : 0xfb1340 + 8 * i < 2 ^ 64)]; omega),
                      hu2_out _ (fun r hr => by rw [List.mem_singleton] at hr; subst hr; rw [bv_ofNat_toNat_of_lt (by omega : 0xfb1340 + 8 * i < 2 ^ 64)]; omega),
                      hu1_out (W (0xfb1340 + 8 * i)) (.inr (.inr (by rw [bv_ofNat_toNat_of_lt (by omega : 0xfb1340 + 8 * i < 2 ^ 64)]; omega))),
                      show 0xfb1340 + 8 * i = 0xfff260 + 8 * (j - 1118) by omega]
                    exact hu0_zero (j - 1118) (Nat.lt_of_lt_of_le (Nat.sub_lt_sub_right (by omega) hj) (by decide))
  · intro i hi; rw [hu_mem_lo _ (by rw [bv_ofNat_toNat_of_lt (by omega : 8 * i < 2 ^ 64)]; omega)]; exact hsk0 i hi
  · intro i hi; rw [hu_mem_lo _ (by rw [bv_ofNat_toNat_of_lt (by omega : 48 + 8 * i < 2 ^ 64)]; omega)]; exact hmsg0 i hi
  · rw [hu_mem_lo 16 (by decide)]; exact hslo0
  · rw [hu_mem_lo 24 (by decide)]; exact hshi0

end ShrincsGolfCandidate.S2769.Machine.BootDp
