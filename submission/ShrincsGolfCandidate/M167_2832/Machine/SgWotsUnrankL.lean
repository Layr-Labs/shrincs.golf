import ShrincsGolfCandidate.M167_2832.Machine.SgWotsUnrankSplit

/-!
# `M167_2832` WOTS+C MitM Left-Half Unranking Loop (`SgWotsUnrankL.lean`)

Proves the S=2802 `C ∈ {0, 1, 2}` left-half lexicographic unranking loop
(`CODE_SG_unrank_wots_mitm[132]` → `CODE_SG_uwm_L_c2`, 67 insns at `0x3928` → `0x2150`),
matching `WotsCode.unrankExact` bit-for-bit.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgWotsUnrankL

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpMath
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsSplitBsearch
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsUnrankSplit

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Section 1: Segment-Sum, DP Lookup & Arithmetic Helpers -/

theorem segExact_full (w b k c s : Nat) :
    dpExactSeg w b k c s 0 w = dpCnt w b (k + 1) c s := by
  unfold dpExactSeg; rw [Nat.Ico_zero_eq_range, dpCnt]

theorem segExact_succ (w b k c s lo hi : Nat) (h : lo < hi) :
    dpExactSeg w b k c s lo hi =
      (if lo ≤ s then
        if lo = b then if c = 0 then 0 else dpCnt w b k (c - 1) (s - lo)
        else dpCnt w b k c (s - lo)
       else 0) + dpExactSeg w b k c s (lo + 1) hi := by
  unfold dpExactSeg; rw [Finset.sum_eq_sum_Ico_succ_bot h]

theorem segExact_zero_above (w b k c s lo hi : Nat) (h : s < lo) :
    dpExactSeg w b k c s lo hi = 0 := by
  unfold dpExactSeg; apply Finset.sum_eq_zero; intro d hd
  have := (Finset.mem_Ico.mp hd).1; simp [show ¬ d ≤ s by omega]

theorem segAtMost_full (w b k maxC s : Nat) (hmax : maxC ≤ 2) :
    dpAtMostSeg w b k maxC s 0 w = dpAtMost w b (k + 1) maxC s := by
  unfold dpAtMostSeg; rw [Nat.Ico_zero_eq_range, dpAtMost_succ w b k maxC s hmax]

theorem segAtMost_succ (w b k maxC s lo hi : Nat) (h : lo < hi) :
    dpAtMostSeg w b k maxC s lo hi =
      (if lo ≤ s then
        if lo = b then if maxC = 0 then 0 else dpAtMost w b k (maxC - 1) (s - lo)
        else dpAtMost w b k maxC (s - lo)
       else 0) + dpAtMostSeg w b k maxC s (lo + 1) hi := by
  unfold dpAtMostSeg; rw [Finset.sum_eq_sum_Ico_succ_bot h]

theorem segAtMost_zero_above (w b k maxC s lo hi : Nat) (h : s < lo) :
    dpAtMostSeg w b k maxC s lo hi = 0 := by
  unfold dpAtMostSeg; apply Finset.sum_eq_zero; intro d hd
  have := (Finset.mem_Ico.mp hd).1; simp [show ¬ d ≤ s by omega]

theorem sh_13 : ((13#64 : Word).toNat % 64) = 13 := rfl

theorem bv_choose2 {k : Nat} (hk : k ≤ 11) :
    ((BitVec.ofNat 64 k + 0xffffffffffffffff#64) * BitVec.ofNat 64 k) >>> 1 =
      BitVec.ofNat 64 (k * (k - 1) / 2) := by
  cases k with
  | zero => decide
  | succ k' =>
    have hsub : BitVec.ofNat 64 (k' + 1) + (0xffffffffffffffff#64 : Word) = BitVec.ofNat 64 k' := by
      rw [show (0xffffffffffffffff#64 : Word) = -BitVec.ofNat 64 1 from rfl, ← BitVec.sub_eq_add_neg,
        bv_ofNat_sub (by omega) (by omega)]; simp
    have hlt1 : k' * (k' + 1) < 2 ^ 64 := by
      have : k' * (k' + 1) ≤ 10 * 11 := Nat.mul_le_mul (by omega) hk
      omega
    have hlt2 : (k' + 1) * (k' + 1 - 1) / 2 < 2 ^ 64 := by
      rw [Nat.add_sub_cancel, Nat.mul_comm]; omega
    rw [hsub]; apply BitVec.eq_of_toNat_eq
    rw [bv_shr_toNat, BitVec.toNat_mul, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
      Nat.mod_eq_of_lt hlt1, bv_ofNat_toNat_of_lt hlt2, pow_one, Nat.add_sub_cancel, Nat.mul_comm]

theorem dp0_read1_mul {s : MachineState} {dpBase : Word} {w V k rem_s : Nat}
    (hw2 : 2 ≤ w) (hw66 : w ≤ 66) (_hV : V ≤ 560) (hk0 : 0 < k) (hk11 : k ≤ 11) (hrem : rem_s ≤ V)
    (hdp : Dp0TableAt s dpBase 11 w V) :
    s.getMem (dpBase + BitVec.ofNat 64 (8192 * (k - 1) + 512 + 8 * rem_s) - BitVec.ofNat 64 (8 * (w - 2))) *
        BitVec.ofNat 64 k =
      BitVec.ofNat 64 (dpCnt w (w - 2) k 1 rem_s) := by
  have hrow := (hdp (k - 1) (by omega)).read_sub (t := rem_s) (d := w - 2) (by unfold dp0RowLen; omega) (by omega)
  rw [hrow, dpCnt_one_eq w (w - 2) (by omega) k rem_s]
  split_ifs with hb
  · apply BitVec.eq_of_toNat_eq
    have hlt1 : dpCnt w (w - 2) (k - 1) 0 (rem_s - (w - 2)) < 2 ^ 63 :=
      dpCnt_zero_lt_pow63 hw2 hw66 (by omega)
    have hlt2 : k * dpCnt w (w - 2) (k - 1) 0 (rem_s - (w - 2)) < 2 ^ 63 := by
      have h := dpCnt_one_lt_pow63 (w := w) (k := k) (s := rem_s) hw2 hw66 hk11
      rwa [dpCnt_one_eq w (w - 2) (by omega) k rem_s, if_pos hb] at h
    rw [BitVec.toNat_mul, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega), Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  · simp

theorem dp0_read2_mul {s : MachineState} {dpBase : Word} {w V k rem_s : Nat}
    (hw2 : 2 ≤ w) (hw66 : w ≤ 66) (hV : V ≤ 560) (hk2 : 2 ≤ k) (hk11 : k ≤ 11) (hrem : rem_s ≤ V)
    (hguard : 3 ≤ k ∨ 2 * (w - 2) ≤ rem_s + 64)
    (hdp : Dp0TableAt s dpBase 11 w V) :
    s.getMem (dpBase + BitVec.ofNat 64 (8192 * (k - 2) + 512 + 8 * rem_s) - BitVec.ofNat 64 (16 * (w - 2))) *
        BitVec.ofNat 64 (k * (k - 1) / 2) =
      BitVec.ofNat 64 (dpCnt w (w - 2) k 2 rem_s) := by
  have hraw : s.getMem (dpBase + BitVec.ofNat 64 (8192 * (k - 2) + 512 + 8 * rem_s) - BitVec.ofNat 64 (16 * (w - 2))) =
      if 2 * (w - 2) ≤ rem_s then BitVec.ofNat 64 (dpCnt w (w - 2) (k - 2) 0 (rem_s - 2 * (w - 2))) else 0#64 := by
    rcases hguard with hk3 | hlow
    · have h := hdp.read_sub2 (k := k - 2) (t := rem_s) (d := 2 * (w - 2)) hV (by omega) (by omega)
        (by unfold dp0RowLen; omega) (by omega)
      simpa only [show 8 * (2 * (w - 2)) = 16 * (w - 2) by omega] using h
    · have haddr : dpBase + BitVec.ofNat 64 (8192 * (k - 2) + 512 + 8 * rem_s) - BitVec.ofNat 64 (16 * (w - 2)) =
          dpBase + BitVec.ofNat 64 (8192 * (k - 2) + 512 + 8 * rem_s - 16 * (w - 2)) := by
        rw [add_sub_assoc]; congr 1
        have hsum : BitVec.ofNat 64 (8192 * (k - 2) + 512 + 8 * rem_s - 16 * (w - 2)) + BitVec.ofNat 64 (16 * (w - 2)) =
            BitVec.ofNat 64 (8192 * (k - 2) + 512 + 8 * rem_s) := by rw [bv_ofNat_add]; congr 1; omega
        rw [← hsum]; abel
      rw [haddr]
      by_cases h2b : 2 * (w - 2) ≤ rem_s
      · rw [if_pos h2b, show 8192 * (k - 2) + 512 + 8 * rem_s - 16 * (w - 2) =
            8192 * (k - 2) + 512 + 8 * (rem_s - 2 * (w - 2)) by omega]
        exact (hdp (k - 2) (by omega)).2.1 (rem_s - 2 * (w - 2)) (by unfold dp0RowLen; omega)
      · rw [if_neg h2b, show 8192 * (k - 2) + 512 + 8 * rem_s - 16 * (w - 2) =
            8192 * (k - 2) + 8 * (64 + rem_s - 2 * (w - 2)) by omega]
        exact (hdp (k - 2) (by omega)).1 (64 + rem_s - 2 * (w - 2)) (by omega)
  rw [hraw, dpCnt_two_eq w (w - 2) (by omega) k rem_s]
  split_ifs with hb
  · apply BitVec.eq_of_toNat_eq
    have hlt1 : dpCnt w (w - 2) (k - 2) 0 (rem_s - 2 * (w - 2)) < 2 ^ 63 :=
      dpCnt_zero_lt_pow63 hw2 hw66 (by omega)
    have hlt2 : (k * (k - 1) / 2) * dpCnt w (w - 2) (k - 2) 0 (rem_s - 2 * (w - 2)) < 2 ^ 63 := by
      have h := dpCnt_two_lt_pow63 (w := w) (k := k) (s := rem_s) hw2 hw66 hk11
      rwa [dpCnt_two_eq w (w - 2) (by omega) k rem_s, if_pos hb] at h
    have hc_lt : k * (k - 1) / 2 < 2 ^ 64 := by have : k * (k - 1) ≤ 11 * 10 := Nat.mul_le_mul hk11 (by omega); omega
    rw [BitVec.toNat_mul, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt hc_lt,
      bv_ofNat_toNat_of_lt (by omega), Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  · simp

theorem dp_t0_valid {dpBase : Word} {k s : Nat}
    (hbaseLo : 0x10000 ≤ dpBase.toNat) (hbaseHi : dpBase.toNat ≤ 0x30000) (hbase8 : dpBase.toNat % 8 = 0)
    (hk : k ≤ 11) (hs : s ≤ 560) :
    accessValid (dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * s)) 8 = true := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hnat : (dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * s)).toNat =
      dpBase.toNat + (8192 * k + 512 + 8 * s) := by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact accessValid_of_align8 (by rw [hnat]; omega) (by rw [hnat]; omega)

theorem dp_t1_valid {dpBase : Word} {k b s : Nat}
    (hbaseLo : 0x10000 ≤ dpBase.toNat) (hbaseHi : dpBase.toNat ≤ 0x30000) (hbase8 : dpBase.toNat % 8 = 0)
    (hk0 : 0 < k) (hk11 : k ≤ 11) (hb : b ≤ 64) (hs : s ≤ 560) :
    accessValid (dpBase + BitVec.ofNat 64 (8192 * (k - 1) + 512 + 8 * s) - BitVec.ofNat 64 (8 * b)) 8 = true := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have heq : dpBase + BitVec.ofNat 64 (8192 * (k - 1) + 512 + 8 * s) - BitVec.ofNat 64 (8 * b) =
      dpBase + BitVec.ofNat 64 (8192 * (k - 1) + 512 + 8 * s - 8 * b) := by
    rw [add_sub_assoc]; congr 1
    have h := bv_ofNat_add (a := 8192 * (k - 1) + 512 + 8 * s - 8 * b) (b := 8 * b)
    rw [show 8192 * (k - 1) + 512 + 8 * s - 8 * b + 8 * b = 8192 * (k - 1) + 512 + 8 * s by omega] at h
    rw [← h]; abel
  have hnat : (dpBase + BitVec.ofNat 64 (8192 * (k - 1) + 512 + 8 * s) - BitVec.ofNat 64 (8 * b)).toNat =
      dpBase.toNat + (8192 * (k - 1) + 512 + 8 * s - 8 * b) := by
    rw [heq, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact accessValid_of_align8 (by rw [hnat]; omega) (by rw [hnat]; omega)

theorem dp_t2_valid {dpBase : Word} {k b s : Nat}
    (hbaseLo : 0x10000 ≤ dpBase.toNat) (hbaseHi : dpBase.toNat ≤ 0x30000) (hbase8 : dpBase.toNat % 8 = 0)
    (hk2 : 2 ≤ k) (hk11 : k ≤ 11) (hb : b ≤ 64) (hs : s ≤ 560)
    (hguard : 3 ≤ k ∨ 2 * b ≤ s + 64) :
    accessValid (dpBase + BitVec.ofNat 64 (8192 * (k - 2) + 512 + 8 * s) - BitVec.ofNat 64 (16 * b)) 8 = true := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hge : 16 * b ≤ 8192 * (k - 2) + 512 + 8 * s := by rcases hguard with h | h <;> omega
  have heq : dpBase + BitVec.ofNat 64 (8192 * (k - 2) + 512 + 8 * s) - BitVec.ofNat 64 (16 * b) =
      dpBase + BitVec.ofNat 64 (8192 * (k - 2) + 512 + 8 * s - 16 * b) := by
    rw [add_sub_assoc]; congr 1
    have h := bv_ofNat_add (a := 8192 * (k - 2) + 512 + 8 * s - 16 * b) (b := 16 * b)
    rw [show 8192 * (k - 2) + 512 + 8 * s - 16 * b + 16 * b = 8192 * (k - 2) + 512 + 8 * s by omega] at h
    rw [← h]; abel
  have hnat : (dpBase + BitVec.ofNat 64 (8192 * (k - 2) + 512 + 8 * s) - BitVec.ofNat 64 (16 * b)).toNat =
      dpBase.toNat + (8192 * (k - 2) + 512 + 8 * s - 16 * b) := by
    rw [heq, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact accessValid_of_align8 (by rw [hnat]; omega) (by rw [hnat]; omega)

theorem sg_bv_ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun h => hne (by
  have := congrArg BitVec.toNat h; rwa [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this)

/-- If `dpExactSeg w b k 2 rem_s d w > 0` (`b < w`), then `b ≤ rem_s - d`, so `t2` stays inside row `k - 2`. -/
private theorem exact_c2_rem_ge_b {w b k rem_s d : Nat} (hb : b < w)
    (hpos : 0 < dpExactSeg w b k 2 rem_s d w) : b ≤ rem_s - d := by
  unfold dpExactSeg at hpos
  obtain ⟨d', hd', hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
  have hd'_lo : d ≤ d' := (Finset.mem_Ico.mp hd').1
  by_cases hds : d' ≤ rem_s
  · rw [if_pos hds] at hterm
    by_cases hdb : d' = b
    · rw [if_pos hdb, if_neg (by decide), show 2 - 1 = 1 from rfl, dpCnt_one_eq w b hb] at hterm
      split_ifs at hterm with hge
      · omega
      · exact absurd rfl hterm
    · rw [if_neg hdb, dpCnt_two_eq w b hb] at hterm
      split_ifs at hterm with hge
      · omega
      · exact absurd rfl hterm
  · rw [if_neg hds] at hterm; exact absurd rfl hterm

/-! ### Section 2: Basic Blocks for `CODE_SG_uwm_L_c2` (67 insns at `0x3928`) -/

private def uwmLHd      : List (BitVec 32) := CODE_SG_uwm_L_c2.take 9
private def uwmL0Chk    : List (BitVec 32) := (CODE_SG_uwm_L_c2.drop 9).take 1
private def uwmL0Body   : List (BitVec 32) := (CODE_SG_uwm_L_c2.drop 10).take 2
private def uwmL0Sub    : List (BitVec 32) := (CODE_SG_uwm_L_c2.drop 12).take 1
private def uwmL0Next   : List (BitVec 32) := (CODE_SG_uwm_L_c2.drop 13).take 3
private def uwmLCpos    : List (BitVec 32) := (CODE_SG_uwm_L_c2.drop 16).take 6
private def uwmL1Init   : List (BitVec 32) := (CODE_SG_uwm_L_c2.drop 22).take 2
private def uwmL1Chk    : List (BitVec 32) := (CODE_SG_uwm_L_c2.drop 24).take 1
private def uwmL1K0     : List (BitVec 32) := (CODE_SG_uwm_L_c2.drop 25).take 1
private def uwmL1Body   : List (BitVec 32) := (CODE_SG_uwm_L_c2.drop 26).take 3
private def uwmL1Sub    : List (BitVec 32) := (CODE_SG_uwm_L_c2.drop 29).take 1
private def uwmL1Next   : List (BitVec 32) := (CODE_SG_uwm_L_c2.drop 30).take 4
private def uwmL1Isb    : List (BitVec 32) := (CODE_SG_uwm_L_c2.drop 34).take 2
private def uwmL1IsbSub : List (BitVec 32) := (CODE_SG_uwm_L_c2.drop 36).take 2
private def uwmL2Init   : List (BitVec 32) := (CODE_SG_uwm_L_c2.drop 38).take 5
private def uwmL2Chk    : List (BitVec 32) := (CODE_SG_uwm_L_c2.drop 43).take 1
private def uwmL2K2     : List (BitVec 32) := (CODE_SG_uwm_L_c2.drop 44).take 1
private def uwmL2Body   : List (BitVec 32) := (CODE_SG_uwm_L_c2.drop 45).take 3
private def uwmL2Sub    : List (BitVec 32) := (CODE_SG_uwm_L_c2.drop 48).take 1
private def uwmL2Next   : List (BitVec 32) := (CODE_SG_uwm_L_c2.drop 49).take 4
private def uwmL2IsbK   : List (BitVec 32) := (CODE_SG_uwm_L_c2.drop 53).take 1
private def uwmL2IsbB   : List (BitVec 32) := (CODE_SG_uwm_L_c2.drop 54).take 3
private def uwmL2IsbSub : List (BitVec 32) := (CODE_SG_uwm_L_c2.drop 57).take 2
private def uwmLPickDec : List (BitVec 32) := (CODE_SG_uwm_L_c2.drop 59).take 1
private def uwmLPick    : List (BitVec 32) := (CODE_SG_uwm_L_c2.drop 60).take 6
private def uwmLExit    : List (BitVec 32) := (CODE_SG_uwm_L_c2.drop 66).take 1

shrincs_block uwmLHdSym      := symRun {} uwmLHd      0x1000#64 14
shrincs_block uwmL0ChkSym    := symRun {} uwmL0Chk    0x1000#64 4
shrincs_block uwmL0BodySym   := symRun {} uwmL0Body   0x1000#64 6
shrincs_block uwmL0SubSym    := symRun {} uwmL0Sub    0x1000#64 4
shrincs_block uwmL0NextSym   := symRun {} uwmL0Next   0x1000#64 6
shrincs_block uwmLCposSym    := symRun {} uwmLCpos    0x1000#64 10
shrincs_block uwmL1InitSym   := symRun {} uwmL1Init   0x1000#64 6
shrincs_block uwmL1ChkSym    := symRun {} uwmL1Chk    0x1000#64 4
shrincs_block uwmL1K0Sym     := symRun {} uwmL1K0     0x1000#64 4
shrincs_block uwmL1BodySym   := symRun {} uwmL1Body   0x1000#64 8
shrincs_block uwmL1SubSym    := symRun {} uwmL1Sub    0x1000#64 4
shrincs_block uwmL1NextSym   := symRun {} uwmL1Next   0x1000#64 8
shrincs_block uwmL1IsbSym    := symRun {} uwmL1Isb    0x1000#64 6
shrincs_block uwmL1IsbSubSym := symRun {} uwmL1IsbSub 0x1000#64 6
shrincs_block uwmL2InitSym   := symRun {} uwmL2Init   0x1000#64 10
shrincs_block uwmL2ChkSym    := symRun {} uwmL2Chk    0x1000#64 4
shrincs_block uwmL2K2Sym     := symRun {} uwmL2K2     0x1000#64 4
shrincs_block uwmL2BodySym   := symRun {} uwmL2Body   0x1000#64 8
shrincs_block uwmL2SubSym    := symRun {} uwmL2Sub    0x1000#64 4
shrincs_block uwmL2NextSym   := symRun {} uwmL2Next   0x1000#64 8
shrincs_block uwmL2IsbKSym   := symRun {} uwmL2IsbK   0x1000#64 4
shrincs_block uwmL2IsbBSym   := symRun {} uwmL2IsbB   0x1000#64 8
shrincs_block uwmL2IsbSubSym := symRun {} uwmL2IsbSub 0x1000#64 6
shrincs_block uwmLPickDecSym := symRun {} uwmLPickDec 0x1000#64 4
shrincs_block uwmLPickSym    := symRun {} uwmLPick    0x1000#64 10
shrincs_block uwmLExitSym    := symRun {} uwmLExit    0x1000#64 4

private theorem uwmIndepLHd      : allPcIndep uwmLHd      = true := rfl
private theorem uwmIndepL0Chk    : allPcIndep uwmL0Chk    = true := rfl
private theorem uwmIndepL0Body   : allPcIndep uwmL0Body   = true := rfl
private theorem uwmIndepL0Sub    : allPcIndep uwmL0Sub    = true := rfl
private theorem uwmIndepL0Next   : allPcIndep uwmL0Next   = true := rfl
private theorem uwmIndepLCpos    : allPcIndep uwmLCpos    = true := rfl
private theorem uwmIndepL1Init   : allPcIndep uwmL1Init   = true := rfl
private theorem uwmIndepL1Chk    : allPcIndep uwmL1Chk    = true := rfl
private theorem uwmIndepL1K0     : allPcIndep uwmL1K0     = true := rfl
private theorem uwmIndepL1Body   : allPcIndep uwmL1Body   = true := rfl
private theorem uwmIndepL1Sub    : allPcIndep uwmL1Sub    = true := rfl
private theorem uwmIndepL1Next   : allPcIndep uwmL1Next   = true := rfl
private theorem uwmIndepL1Isb    : allPcIndep uwmL1Isb    = true := rfl
private theorem uwmIndepL1IsbSub : allPcIndep uwmL1IsbSub = true := rfl
private theorem uwmIndepL2Init   : allPcIndep uwmL2Init   = true := rfl
private theorem uwmIndepL2Chk    : allPcIndep uwmL2Chk    = true := rfl
private theorem uwmIndepL2K2     : allPcIndep uwmL2K2     = true := rfl
private theorem uwmIndepL2Body   : allPcIndep uwmL2Body   = true := rfl
private theorem uwmIndepL2Sub    : allPcIndep uwmL2Sub    = true := rfl
private theorem uwmIndepL2Next   : allPcIndep uwmL2Next   = true := rfl
private theorem uwmIndepL2IsbK   : allPcIndep uwmL2IsbK   = true := rfl
private theorem uwmIndepL2IsbB   : allPcIndep uwmL2IsbB   = true := rfl
private theorem uwmIndepL2IsbSub : allPcIndep uwmL2IsbSub = true := rfl
private theorem uwmIndepLPickDec : allPcIndep uwmLPickDec = true := rfl
private theorem uwmIndepLPick    : allPcIndep uwmLPick    = true := rfl
private theorem uwmIndepLExit    : allPcIndep uwmLExit    = true := rfl

def uwmLClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x25, .x28, .x29, .x30, .x31]
private def uwmLDClob : List Reg := [.x5, .x6, .x7, .x11, .x14, .x25, .x28]
private def uwmLDispClob : List Reg := [.x5, .x6, .x7, .x11, .x14, .x15, .x25, .x28, .x30, .x31]

private theorem uwmPresLHd      : regFilePreserved [.x5, .x6, .x13, .x14]      uwmLHdSym.res.st.regs      = true := rfl
private theorem uwmPresL0Chk    : regFilePreserved []                          uwmL0ChkSym.res.st.regs    = true := rfl
private theorem uwmPresL0Body   : regFilePreserved [.x28]                      uwmL0BodySym.res.st.regs   = true := rfl
private theorem uwmPresL0Sub    : regFilePreserved [.x25]                      uwmL0SubSym.res.st.regs    = true := rfl
private theorem uwmPresL0Next   : regFilePreserved [.x5, .x14]                 uwmL0NextSym.res.st.regs   = true := rfl
private theorem uwmPresLCpos    : regFilePreserved [.x6, .x30, .x31]           uwmLCposSym.res.st.regs    = true := rfl
private theorem uwmPresL1Init   : regFilePreserved [.x15]                      uwmL1InitSym.res.st.regs   = true := rfl
private theorem uwmPresL1Chk    : regFilePreserved []                          uwmL1ChkSym.res.st.regs    = true := rfl
private theorem uwmPresL1K0     : regFilePreserved []                          uwmL1K0Sym.res.st.regs     = true := rfl
private theorem uwmPresL1Body   : regFilePreserved [.x28]                      uwmL1BodySym.res.st.regs   = true := rfl
private theorem uwmPresL1Sub    : regFilePreserved [.x25]                      uwmL1SubSym.res.st.regs    = true := rfl
private theorem uwmPresL1Next   : regFilePreserved [.x5, .x6, .x14]            uwmL1NextSym.res.st.regs   = true := rfl
private theorem uwmPresL1Isb    : regFilePreserved [.x28]                      uwmL1IsbSym.res.st.regs    = true := rfl
private theorem uwmPresL1IsbSub : regFilePreserved [.x25]                      uwmL1IsbSubSym.res.st.regs = true := rfl
private theorem uwmPresL2Init   : regFilePreserved [.x7, .x15, .x31]           uwmL2InitSym.res.st.regs   = true := rfl
private theorem uwmPresL2Chk    : regFilePreserved []                          uwmL2ChkSym.res.st.regs    = true := rfl
private theorem uwmPresL2K2     : regFilePreserved []                          uwmL2K2Sym.res.st.regs     = true := rfl
private theorem uwmPresL2Body   : regFilePreserved [.x28]                      uwmL2BodySym.res.st.regs   = true := rfl
private theorem uwmPresL2Sub    : regFilePreserved [.x25]                      uwmL2SubSym.res.st.regs    = true := rfl
private theorem uwmPresL2Next   : regFilePreserved [.x6, .x7, .x14]            uwmL2NextSym.res.st.regs   = true := rfl
private theorem uwmPresL2IsbK   : regFilePreserved []                          uwmL2IsbKSym.res.st.regs   = true := rfl
private theorem uwmPresL2IsbB   : regFilePreserved [.x28]                      uwmL2IsbBSym.res.st.regs   = true := rfl
private theorem uwmPresL2IsbSub : regFilePreserved [.x25]                      uwmL2IsbSubSym.res.st.regs = true := rfl
private theorem uwmPresLPickDec : regFilePreserved [.x11]                      uwmLPickDecSym.res.st.regs = true := rfl
private theorem uwmPresLPick    : regFilePreserved [.x10, .x12, .x29]          uwmLPickSym.res.st.regs    = true := rfl
private theorem uwmPresLExit    : regFilePreserved []                          uwmLExitSym.res.st.regs    = true := rfl

private theorem uwmMemLHd      : uwmLHdSym.res.st.mem      = [] := rfl
private theorem uwmMemL0Chk    : uwmL0ChkSym.res.st.mem    = [] := rfl
private theorem uwmMemL0Body   : uwmL0BodySym.res.st.mem   = [] := rfl
private theorem uwmMemL0Sub    : uwmL0SubSym.res.st.mem    = [] := rfl
private theorem uwmMemL0Next   : uwmL0NextSym.res.st.mem   = [] := rfl
private theorem uwmMemLCpos    : uwmLCposSym.res.st.mem    = [] := rfl
private theorem uwmMemL1Init   : uwmL1InitSym.res.st.mem   = [] := rfl
private theorem uwmMemL1Chk    : uwmL1ChkSym.res.st.mem    = [] := rfl
private theorem uwmMemL1K0     : uwmL1K0Sym.res.st.mem     = [] := rfl
private theorem uwmMemL1Body   : uwmL1BodySym.res.st.mem   = [] := rfl
private theorem uwmMemL1Sub    : uwmL1SubSym.res.st.mem    = [] := rfl
private theorem uwmMemL1Next   : uwmL1NextSym.res.st.mem   = [] := rfl
private theorem uwmMemL1Isb    : uwmL1IsbSym.res.st.mem    = [] := rfl
private theorem uwmMemL1IsbSub : uwmL1IsbSubSym.res.st.mem = [] := rfl
private theorem uwmMemL2Init   : uwmL2InitSym.res.st.mem   = [] := rfl
private theorem uwmMemL2Chk    : uwmL2ChkSym.res.st.mem    = [] := rfl
private theorem uwmMemL2K2     : uwmL2K2Sym.res.st.mem     = [] := rfl
private theorem uwmMemL2Body   : uwmL2BodySym.res.st.mem   = [] := rfl
private theorem uwmMemL2Sub    : uwmL2SubSym.res.st.mem    = [] := rfl
private theorem uwmMemL2Next   : uwmL2NextSym.res.st.mem   = [] := rfl
private theorem uwmMemL2IsbK   : uwmL2IsbKSym.res.st.mem   = [] := rfl
private theorem uwmMemL2IsbB   : uwmL2IsbBSym.res.st.mem   = [] := rfl
private theorem uwmMemL2IsbSub : uwmL2IsbSubSym.res.st.mem = [] := rfl
private theorem uwmMemLPickDec : uwmLPickDecSym.res.st.mem = [] := rfl
private theorem uwmMemLExit    : uwmLExitSym.res.st.mem    = [] := rfl

/-! ### Section 3: Inner Digit Loops (`c = 0`, `c = 1`, `c = 2`) -/

/-- `uwm2_L0_d` (`+0x24` → `+0xf0`): inner digit loop for `rem_c = 0`. -/
private theorem uwm_L0_d_loop {image : Image} {base dpBase : Word}
    (hcode : CodeAt image base CODE_SG_uwm_L_c2)
    (w V k rem_s : Nat) (hw2 : 2 ≤ w) (hw66 : w ≤ 66) (hV : V ≤ 560) (hk10 : k ≤ 10) (hsV : rem_s ≤ V)
    (hbaseLo : 0x10000 ≤ dpBase.toNat) (hbaseHi : dpBase.toNat ≤ 0x30000) (hbase8 : dpBase.toNat % 8 = 0) :
    ∀ (rem_d d r : Nat), d + rem_d = w → r < dpExactSeg w (w - 2) k 0 rem_s d w →
    ∀ (s : MachineState),
      s.pc = base + 0x24#64 →
      Dp0TableAt s dpBase 11 w V →
      s.getReg .x22 = BitVec.ofNat 64 (w - 2) →
      s.getReg .x11 = 0#64 →
      s.getReg .x14 = BitVec.ofNat 64 d →
      s.getReg .x25 = BitVec.ofNat 64 r →
      s.getReg .x5 = dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * (rem_s - d)) →
      let res := unrankExactFind w (w - 2) k 0 rem_s r d
      let nc := if res.1 = w - 2 then 0 else 0
      ∃ st cyc t,
        Steps image s st cyc t ∧ cyc ≤ 8 * rem_d ∧ t.pc = base + 0xf0#64 ∧
        RegsPreserved uwmLDClob s t ∧ MemEqOutside [] s t ∧
        res.1 < w ∧ res.1 ≤ rem_s ∧ res.2 < dpCnt w (w - 2) k nc (rem_s - res.1) ∧
        t.getReg .x14 = BitVec.ofNat 64 res.1 ∧ t.getReg .x11 = BitVec.ofNat 64 nc ∧
        t.getReg .x25 = BitVec.ofNat 64 res.2 := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  intro rem_d; induction rem_d with
  | zero =>
    intro d r hdw hr
    have : d = w := by omega
    subst this; unfold dpExactSeg at hr; simp at hr
  | succ rem_d' ih =>
    intro d r hdw hr s hpc hdp h22 h11 h14 h25 h5
    have hd_lt : d < w := by omega
    rw [segExact_succ w (w - 2) k 0 rem_s d w hd_lt] at hr
    have hds : d ≤ rem_s := by
      by_contra hlt; push Not at hlt
      rw [if_neg (by omega), Nat.zero_add, segExact_zero_above w (w - 2) k 0 rem_s (d + 1) w (by omega)] at hr; omega
    rw [if_pos hds] at hr
    set b := w - 2
    set cnt := if d = b then 0 else dpCnt w b k 0 (rem_s - d)
    have hcnt64 : cnt < 2 ^ 64 := by
      dsimp only [cnt]; split_ifs
      · decide
      · exact lt_trans (dpCnt_zero_lt_pow63 hw2 hw66 (by omega)) (by decide)
    have hr64 : r < 2 ^ 64 := by
      have hseg_le : dpExactSeg w b k 0 rem_s d w ≤ dpCnt w b (k + 1) 0 rem_s := by
        rw [← segExact_full]; exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left (Nat.zero_le d))
      have htot : dpCnt w b (k + 1) 0 rem_s < 2 ^ 64 := lt_trans (dpCnt_zero_lt_pow63 hw2 hw66 (by omega)) (by decide)
      rw [segExact_succ w b k 0 rem_s d w hd_lt, if_pos hds] at hseg_le; omega
    have hdo_next : ∀ (sN : MachineState), ¬ r < cnt → sN.pc = base + 0x34#64 →
        RegsPreserved uwmLDClob s sN → MemEqOutside [] s sN →
        sN.getReg .x25 = BitVec.ofNat 64 (r - cnt) → sN.getReg .x11 = 0#64 →
        sN.getReg .x14 = BitVec.ofNat 64 d → sN.getReg .x5 = s.getReg .x5 →
        let res := unrankExactFind w b k 0 rem_s r d
        let nc := if res.1 = b then 0 else 0
        ∃ st cyc t, Steps image sN st cyc t ∧ cyc ≤ 3 + 8 * rem_d' ∧ t.pc = base + 0xf0#64 ∧
          RegsPreserved uwmLDClob sN t ∧ MemEqOutside [] sN t ∧
          res.1 < w ∧ res.1 ≤ rem_s ∧ res.2 < dpCnt w b k nc (rem_s - res.1) ∧
          t.getReg .x14 = BitVec.ofNat 64 res.1 ∧ t.getReg .x11 = BitVec.ofNat 64 nc ∧ t.getReg .x25 = BitVec.ofNat 64 res.2 := by
      intro sN hrc hNpc hNpr hNm hN25 hN11 hN14 hN5
      have hr' : r - cnt < dpExactSeg w b k 0 rem_s (d + 1) w := by
        simp only [cnt] at hrc ⊢; simp only [↓reduceIte] at hr; omega
      have hds1 : d + 1 ≤ rem_s := by
        by_contra hlt; push Not at hlt; rw [segExact_zero_above w b k 0 rem_s (d + 1) w (by omega)] at hr'; omega
      have hblkNx := symRun_reloc uwmL0NextSym uwmIndepL0Next (CodeAt.sub hcode 13 3 (by decide)) sN hNpc (by trivial)
      set sM := uwmL0NextSym.res.st.toState sN (uwmL0NextSym.res.pc.eval sN + ((base + 0x34#64) - 0x1000#64))
      have hsMpc : sM.pc = base + 0x24#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmL0NextSym.res, E.eval]
        exact bv_reloc_off base 0x34#64 0xff0#64 0x24#64 (by decide)
      have hsMm : MemEqOutside [] sN sM := memEqOutside_of_sym_empty uwmMemL0Next sN _
      have hsMpr : RegsPreserved [.x5, .x14] sN sM := regsPreserved_of_sym uwmPresL0Next sN _
      have hsM_14 : sM.getReg .x14 = BitVec.ofNat 64 (d + 1) := by
        rw [SymState.toState_getReg]; dsimp only [uwmL0NextSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hN14, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
      have hsM_5 : sM.getReg .x5 = dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * (rem_s - (d + 1))) := by
        rw [SymState.toState_getReg]; dsimp only [uwmL0NextSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hN5, h5, BitVec.add_assoc, show (0xfffffffffffffff8#64 : Word) = -BitVec.ofNat 64 8 from rfl,
          ← BitVec.sub_eq_add_neg, bv_ofNat_sub (by omega) (by omega)]
        apply congrArg (dpBase + ·); apply congrArg (BitVec.ofNat 64); omega
      obtain ⟨stR, cycR, t, hstR, hcycR, htpc, htpr, htm, h1, h2, h3, ht14, ht11, ht25⟩ :=
        ih (d + 1) (r - cnt) (by omega) hr' sM hsMpc
          (hdp.of_memEqOutside (hNm.trans hsMm) le_rfl (by omega) (by omega) (by simp))
          ((hsMpr .x22 (by simp)).trans ((hNpr .x22 (by simp [uwmLDClob])).trans h22))
          ((hsMpr .x11 (by simp)).trans hN11)
          hsM_14 ((hsMpr .x25 (by simp)).trans hN25) hsM_5
      have hstep_eq : unrankExactFind w b k 0 rem_s r d = unrankExactFind w b k 0 rem_s (r - cnt) (d + 1) := by
        rw [unrankExactFind, if_pos hd_lt, if_pos hds]
        have hceq : (if d = b then if (0 : Nat) = 0 then 0 else dpCnt w b k (0 - 1) (rem_s - d) else dpCnt w b k 0 (rem_s - d)) = cnt := by
          simp only [cnt, ↓reduceIte]
        dsimp only; rw [hceq, if_neg hrc]
      refine ⟨_, _, t, hblkNx.trans hstR, by dsimp only [uwmL0NextSym.res]; omega, htpc,
        (hsMpr.sgWeaken (by decide)).sgComp htpr, hsMm.trans htm, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simpa only [hstep_eq]
    have hblk0 := symRun_reloc uwmL0ChkSym uwmIndepL0Chk (CodeAt.sub hcode 9 1 (by decide)) s hpc (by trivial)
    set s1 := uwmL0ChkSym.res.st.toState s (uwmL0ChkSym.res.pc.eval s + ((base + 0x24#64) - 0x1000#64))
    have hs1m : MemEqOutside [] s s1 := memEqOutside_of_sym_empty uwmMemL0Chk s _
    have hs1pr : RegsPreserved [] s s1 := regsPreserved_of_sym uwmPresL0Chk s _
    by_cases hdb : d = b
    · have hcnt0 : cnt = 0 := by simp [cnt, hdb]
      have hs1pc : s1.pc = base + 0x34#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmL0ChkSym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [h14, h22, hdb]; simp)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x24#64 0x1010#64 0x34#64 (by decide)
      obtain ⟨stN, cycN, t, hstN, hcycN, htpc, htpr, htm, h1, h2, h3, ht14, ht11, ht25⟩ :=
        hdo_next s1 (by omega) hs1pc (hs1pr.sgWeaken (by simp)) hs1m
          (by rw [hs1pr .x25 (by simp), h25, hcnt0, Nat.sub_zero]) ((hs1pr .x11 (by simp)).trans h11)
          ((hs1pr .x14 (by simp)).trans h14) (hs1pr .x5 (by simp))
      exact ⟨_, _, t, hblk0.trans hstN, by dsimp only [uwmL0ChkSym.res]; omega, htpc,
        (hs1pr.sgWeaken (by simp)).sgComp htpr, hs1m.trans htm, h1, h2, h3, ht14, ht11, ht25⟩
    · have hcnt_eq : cnt = dpCnt w b k 0 (rem_s - d) := by simp [cnt, hdb]
      have hs1pc : s1.pc = base + 0x28#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmL0ChkSym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [h14, h22, beq_eq_false_iff_ne]
                                 exact sg_bv_ofNat_ne (by omega) (by omega) hdb)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x24#64 0x1004#64 0x28#64 (by decide)
      have hblkB := symRun_reloc uwmL0BodySym uwmIndepL0Body (CodeAt.sub hcode 10 2 (by decide)) s1 hs1pc
        (by dsimp only [Result.obligs, Oblig.all, uwmL0BodySym.res, Oblig.holds, Addr.eval, E.eval]
            rw [hs1pr .x5 (by simp), h5, BitVec.add_zero]
            exact dp_t0_valid hbaseLo hbaseHi hbase8 (by omega) (by omega))
      set s2 := uwmL0BodySym.res.st.toState s1 (uwmL0BodySym.res.pc.eval s1 + ((base + 0x28#64) - 0x1000#64))
      have hs2m : MemEqOutside [] s s2 := hs1m.trans (memEqOutside_of_sym_empty uwmMemL0Body s1 _)
      have hs2pr : RegsPreserved [.x28] s s2 := (hs1pr.sgWeaken (by simp)).sgComp (regsPreserved_of_sym uwmPresL0Body s1 _)
      have hs1_ld : s1.getMem (s1.getReg .x5) = BitVec.ofNat 64 cnt := by
        rw [hs1m _ (by simp), hs1pr .x5 (by simp), h5, hcnt_eq]
        exact (hdp k (by omega)).2.1 (rem_s - d) (by unfold dp0RowLen; omega)
      have hs2_28 : s2.getReg .x28 = BitVec.ofNat 64 cnt := by
        rw [SymState.toState_getReg]; dsimp only [uwmL0BodySym.res, RegFile.get, E.eval, Addr.eval]; exact hs1_ld
      have hult : BitVec.ult (s1.getReg .x25) (s1.getMem (s1.getReg .x5)) = true ↔ r < cnt := by
        rw [bv_ult_iff, hs1pr .x25 (by simp), h25, hs1_ld, bv_ofNat_toNat_of_lt hr64, bv_ofNat_toNat_of_lt hcnt64]
      by_cases hrc : r < cnt
      · have hs2pc : s2.pc = base + 0xf0#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmL0BodySym.res]
          rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, Addr.eval]; exact hult.mpr hrc)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x28#64 0x10c8#64 0xf0#64 (by decide)
        have hres : unrankExactFind w b k 0 rem_s r d = (d, r) := by
          rw [unrankExactFind, if_pos hd_lt, if_pos hds]; dsimp only
          rw [if_neg hdb, if_pos (by rwa [← hcnt_eq])]
        refine ⟨_, _, s2, hblk0.trans hblkB, by dsimp only [uwmL0ChkSym.res, uwmL0BodySym.res]; omega, hs2pc,
          hs2pr.sgWeaken (by decide), hs2m, by rw [hres]; exact hd_lt, by rw [hres]; exact hds,
          by rw [hres, if_neg hdb]; dsimp only; rw [← hcnt_eq]; exact hrc,
          by rw [hres]; exact (hs2pr .x14 (by simp)).trans h14,
          by rw [hres, if_neg hdb]; exact (hs2pr .x11 (by simp)).trans h11,
          by rw [hres]; exact (hs2pr .x25 (by simp)).trans h25⟩
      · have hs2pc : s2.pc = base + 0x30#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmL0BodySym.res]
          rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, Addr.eval]; exact Bool.eq_false_iff.mpr (mt hult.mp hrc))]
          dsimp only [E.eval]; exact bv_reloc_off base 0x28#64 0x1008#64 0x30#64 (by decide)
        have hblkSub := symRun_reloc uwmL0SubSym uwmIndepL0Sub (CodeAt.sub hcode 12 1 (by decide)) s2 hs2pc (by trivial)
        set s3 := uwmL0SubSym.res.st.toState s2 (uwmL0SubSym.res.pc.eval s2 + ((base + 0x30#64) - 0x1000#64))
        have hs3pc : s3.pc = base + 0x34#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmL0SubSym.res, E.eval]
          exact bv_reloc_off base 0x30#64 0x1004#64 0x34#64 (by decide)
        have hs3pr2 : RegsPreserved [.x25] s2 s3 := regsPreserved_of_sym uwmPresL0Sub s2 _
        have hs3pr : RegsPreserved uwmLDClob s s3 := (hs2pr.sgWeaken (by decide)).sgComp (hs3pr2.sgWeaken (by decide))
        have hs3m : MemEqOutside [] s s3 := hs2m.trans (memEqOutside_of_sym_empty uwmMemL0Sub s2 _)
        have hs3_25 : s3.getReg .x25 = BitVec.ofNat 64 (r - cnt) := by
          rw [SymState.toState_getReg]; dsimp only [uwmL0SubSym.res, RegFile.get, E.eval, BinOp.eval]
          rw [hs2pr .x25 (by simp), h25, hs2_28, bv_ofNat_sub (by omega) hr64]
        obtain ⟨stN, cycN, t, hstN, hcycN, htpc, htpr, htm, h1, h2, h3, ht14, ht11, ht25⟩ :=
          hdo_next s3 hrc hs3pc hs3pr hs3m hs3_25
            ((hs3pr2 .x11 (by simp)).trans ((hs2pr .x11 (by simp)).trans h11))
            ((hs3pr2 .x14 (by simp)).trans ((hs2pr .x14 (by simp)).trans h14))
            ((hs3pr2 .x5 (by simp)).trans (hs2pr .x5 (by simp)))
        exact ⟨_, _, t, ((hblk0.trans hblkB).trans hblkSub).trans hstN,
          by dsimp only [uwmL0ChkSym.res, uwmL0BodySym.res, uwmL0SubSym.res]; omega,
          htpc, hs3pr.sgComp htpr, hs3m.trans htm, h1, h2, h3, ht14, ht11, ht25⟩

/-- `uwm2_L1_d` (`+0x60` → `+0xf0`): inner digit loop for `rem_c = 1`. -/
private theorem uwm_L1_d_loop {image : Image} {base dpBase : Word}
    (hcode : CodeAt image base CODE_SG_uwm_L_c2)
    (w V k rem_s : Nat) (hw2 : 2 ≤ w) (hw66 : w ≤ 66) (hV : V ≤ 560) (hk10 : k ≤ 10) (hsV : rem_s ≤ V)
    (hbaseLo : 0x10000 ≤ dpBase.toNat) (hbaseHi : dpBase.toNat ≤ 0x30000) (hbase8 : dpBase.toNat % 8 = 0) :
    ∀ (rem_d d r : Nat), d + rem_d = w → r < dpExactSeg w (w - 2) k 1 rem_s d w →
    ∀ (s : MachineState),
      s.pc = base + 0x60#64 →
      Dp0TableAt s dpBase 11 w V →
      s.getReg .x22 = BitVec.ofNat 64 (w - 2) →
      s.getReg .x13 = BitVec.ofNat 64 k →
      s.getReg .x15 = BitVec.ofNat 64 k →
      s.getReg .x11 = 1#64 →
      s.getReg .x14 = BitVec.ofNat 64 d →
      s.getReg .x25 = BitVec.ofNat 64 r →
      s.getReg .x5 = dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * (rem_s - d)) →
      (0 < k → s.getReg .x6 = dpBase + BitVec.ofNat 64 (8192 * (k - 1) + 512 + 8 * (rem_s - d)) - BitVec.ofNat 64 (8 * (w - 2))) →
      let res := unrankExactFind w (w - 2) k 1 rem_s r d
      let nc := if res.1 = w - 2 then 0 else 1
      ∃ st cyc t,
        Steps image s st cyc t ∧ cyc ≤ 14 * rem_d ∧ t.pc = base + 0xf0#64 ∧
        RegsPreserved uwmLDClob s t ∧ MemEqOutside [] s t ∧
        res.1 < w ∧ res.1 ≤ rem_s ∧ nc ≤ 1 ∧ res.2 < dpCnt w (w - 2) k nc (rem_s - res.1) ∧
        t.getReg .x14 = BitVec.ofNat 64 res.1 ∧ t.getReg .x11 = BitVec.ofNat 64 nc ∧
        t.getReg .x25 = BitVec.ofNat 64 res.2 := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  intro rem_d; induction rem_d with
  | zero =>
    intro d r hdw hr
    have : d = w := by omega
    subst this; unfold dpExactSeg at hr; simp at hr
  | succ rem_d' ih =>
    intro d r hdw hr s hpc hdp h22 h13 h15 h11 h14 h25 h5 h6
    have hd_lt : d < w := by omega
    rw [segExact_succ w (w - 2) k 1 rem_s d w hd_lt] at hr
    have hds : d ≤ rem_s := by
      by_contra hlt; push Not at hlt
      rw [if_neg (by omega), Nat.zero_add, segExact_zero_above w (w - 2) k 1 rem_s (d + 1) w (by omega)] at hr; omega
    rw [if_pos hds] at hr
    set b := w - 2
    set cnt := if d = b then dpCnt w b k 0 (rem_s - d) else dpCnt w b k 1 (rem_s - d)
    have hcnt64 : cnt < 2 ^ 64 := by
      dsimp only [cnt]; split_ifs
      · exact lt_trans (dpCnt_zero_lt_pow63 hw2 hw66 (by omega)) (by decide)
      · exact lt_trans (dpCnt_one_lt_pow63 hw2 hw66 (by omega)) (by decide)
    have hr64 : r < 2 ^ 64 := by
      have hseg_le : dpExactSeg w b k 1 rem_s d w ≤ dpCnt w b (k + 1) 1 rem_s := by
        rw [← segExact_full]; exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left (Nat.zero_le d))
      have htot : dpCnt w b (k + 1) 1 rem_s < 2 ^ 64 := lt_trans (dpCnt_one_lt_pow63 hw2 hw66 (by omega)) (by decide)
      rw [segExact_succ w b k 1 rem_s d w hd_lt, if_pos hds] at hseg_le; omega
    have hdo_next : ∀ (sN : MachineState), ¬ r < cnt → sN.pc = base + 0x78#64 →
        RegsPreserved uwmLDClob s sN → MemEqOutside [] s sN →
        sN.getReg .x25 = BitVec.ofNat 64 (r - cnt) → sN.getReg .x11 = 1#64 →
        sN.getReg .x14 = BitVec.ofNat 64 d → sN.getReg .x5 = s.getReg .x5 → sN.getReg .x6 = s.getReg .x6 →
        let res := unrankExactFind w b k 1 rem_s r d
        let nc := if res.1 = b then 0 else 1
        ∃ st cyc t, Steps image sN st cyc t ∧ cyc ≤ 4 + 14 * rem_d' ∧ t.pc = base + 0xf0#64 ∧
          RegsPreserved uwmLDClob sN t ∧ MemEqOutside [] sN t ∧
          res.1 < w ∧ res.1 ≤ rem_s ∧ nc ≤ 1 ∧ res.2 < dpCnt w b k nc (rem_s - res.1) ∧
          t.getReg .x14 = BitVec.ofNat 64 res.1 ∧ t.getReg .x11 = BitVec.ofNat 64 nc ∧
          t.getReg .x25 = BitVec.ofNat 64 res.2 := by
      intro sN hrc hNpc hNpr hNm hN25 hN11 hN14 hN5 hN6
      have hr' : r - cnt < dpExactSeg w b k 1 rem_s (d + 1) w := by
        simp only [cnt] at hrc ⊢; simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self] at hr; omega
      have hds1 : d + 1 ≤ rem_s := by
        by_contra hlt; push Not at hlt; rw [segExact_zero_above w b k 1 rem_s (d + 1) w (by omega)] at hr'; omega
      have hblkNx := symRun_reloc uwmL1NextSym uwmIndepL1Next (CodeAt.sub hcode 30 4 (by decide)) sN hNpc (by trivial)
      set sM := uwmL1NextSym.res.st.toState sN (uwmL1NextSym.res.pc.eval sN + ((base + 0x78#64) - 0x1000#64))
      have hsMpc : sM.pc = base + 0x60#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmL1NextSym.res, E.eval]
        exact bv_reloc_off base 0x78#64 0xfe8#64 0x60#64 (by decide)
      have hsMm : MemEqOutside [] sN sM := memEqOutside_of_sym_empty uwmMemL1Next sN _
      have hsMpr : RegsPreserved [.x5, .x6, .x14] sN sM := regsPreserved_of_sym uwmPresL1Next sN _
      have hsM_14 : sM.getReg .x14 = BitVec.ofNat 64 (d + 1) := by
        rw [SymState.toState_getReg]; dsimp only [uwmL1NextSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hN14, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
      have hsM_5 : sM.getReg .x5 = dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * (rem_s - (d + 1))) := by
        rw [SymState.toState_getReg]; dsimp only [uwmL1NextSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hN5, h5, BitVec.add_assoc, show (0xfffffffffffffff8#64 : Word) = -BitVec.ofNat 64 8 from rfl,
          ← BitVec.sub_eq_add_neg, bv_ofNat_sub (by omega) (by omega)]
        apply congrArg (dpBase + ·); apply congrArg (BitVec.ofNat 64); omega
      have hsM_6 : 0 < k → sM.getReg .x6 = dpBase + BitVec.ofNat 64 (8192 * (k - 1) + 512 + 8 * (rem_s - (d + 1))) - BitVec.ofNat 64 (8 * b) := by
        intro hk0; rw [SymState.toState_getReg]; dsimp only [uwmL1NextSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hN6, h6 hk0, sub_add_eq_add_sub, BitVec.add_assoc, show (0xfffffffffffffff8#64 : Word) = -BitVec.ofNat 64 8 from rfl,
          ← BitVec.sub_eq_add_neg, bv_ofNat_sub (by omega) (by omega)]
        apply congrArg (· - BitVec.ofNat 64 (8 * b)); apply congrArg (dpBase + ·); apply congrArg (BitVec.ofNat 64); omega
      obtain ⟨stR, cycR, t, hstR, hcycR, htpc, htpr, htm, h1, h2, h3, h4, ht14, ht11, ht25⟩ :=
        ih (d + 1) (r - cnt) (by omega) hr' sM hsMpc
          (hdp.of_memEqOutside (hNm.trans hsMm) le_rfl (by omega) (by omega) (by simp))
          ((hsMpr .x22 (by simp)).trans ((hNpr .x22 (by simp [uwmLDClob])).trans h22))
          ((hsMpr .x13 (by simp)).trans ((hNpr .x13 (by simp [uwmLDClob])).trans h13))
          ((hsMpr .x15 (by simp)).trans ((hNpr .x15 (by simp [uwmLDClob])).trans h15))
          ((hsMpr .x11 (by simp)).trans hN11) hsM_14 ((hsMpr .x25 (by simp)).trans hN25) hsM_5 hsM_6
      have hstep_eq : unrankExactFind w b k 1 rem_s r d = unrankExactFind w b k 1 rem_s (r - cnt) (d + 1) := by
        rw [unrankExactFind, if_pos hd_lt, if_pos hds]; dsimp only
        have hceq : (if d = b then if (1 : Nat) = 0 then 0 else dpCnt w b k (1 - 1) (rem_s - d) else dpCnt w b k 1 (rem_s - d)) = cnt := by
          simp only [cnt, Nat.one_ne_zero, ↓reduceIte, Nat.sub_self]
        rw [hceq, if_neg hrc]
      refine ⟨_, _, t, hblkNx.trans hstR, by dsimp only [uwmL1NextSym.res]; omega, htpc,
        (hsMpr.sgWeaken (by decide)).sgComp htpr, hsMm.trans htm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simpa only [hstep_eq]
    have hblk0 := symRun_reloc uwmL1ChkSym uwmIndepL1Chk (CodeAt.sub hcode 24 1 (by decide)) s hpc (by trivial)
    set s1 := uwmL1ChkSym.res.st.toState s (uwmL1ChkSym.res.pc.eval s + ((base + 0x60#64) - 0x1000#64))
    have hs1m : MemEqOutside [] s s1 := memEqOutside_of_sym_empty uwmMemL1Chk s _
    have hs1pr : RegsPreserved [] s s1 := regsPreserved_of_sym uwmPresL1Chk s _
    by_cases hdb : d = b
    · -- d = b -> +0x88 (uwm2_L1_isb)
      have hcnt_eq : cnt = dpCnt w b k 0 (rem_s - d) := by simp [cnt, hdb]
      have hs1pc : s1.pc = base + 0x88#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmL1ChkSym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [h14, h22, hdb]; simp)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x60#64 0x1028#64 0x88#64 (by decide)
      have hblkB := symRun_reloc uwmL1IsbSym uwmIndepL1Isb (CodeAt.sub hcode 34 2 (by decide)) s1 hs1pc
        (by dsimp only [Result.obligs, Oblig.all, uwmL1IsbSym.res, Oblig.holds, Addr.eval, E.eval]
            rw [hs1pr .x5 (by simp), h5, BitVec.add_zero]
            exact dp_t0_valid hbaseLo hbaseHi hbase8 (by omega) (by omega))
      set s2 := uwmL1IsbSym.res.st.toState s1 (uwmL1IsbSym.res.pc.eval s1 + ((base + 0x88#64) - 0x1000#64))
      have hs2m : MemEqOutside [] s s2 := hs1m.trans (memEqOutside_of_sym_empty uwmMemL1Isb s1 _)
      have hs2pr : RegsPreserved [.x28] s s2 := (hs1pr.sgWeaken (by simp)).sgComp (regsPreserved_of_sym uwmPresL1Isb s1 _)
      have hs1_ld : s1.getMem (s1.getReg .x5) = BitVec.ofNat 64 cnt := by
        rw [hs1m _ (by simp), hs1pr .x5 (by simp), h5, hcnt_eq]
        exact (hdp k (by omega)).2.1 (rem_s - d) (by unfold dp0RowLen; omega)
      have hs2_28 : s2.getReg .x28 = BitVec.ofNat 64 cnt := by
        rw [SymState.toState_getReg]; dsimp only [uwmL1IsbSym.res, RegFile.get, E.eval, Addr.eval]; exact hs1_ld
      have hult : BitVec.ult (s1.getReg .x25) (s1.getMem (s1.getReg .x5)) = true ↔ r < cnt := by
        rw [bv_ult_iff, hs1pr .x25 (by simp), h25, hs1_ld, bv_ofNat_toNat_of_lt hr64, bv_ofNat_toNat_of_lt hcnt64]
      by_cases hrc : r < cnt
      · have hs2pc : s2.pc = base + 0xec#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmL1IsbSym.res]
          rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, Addr.eval]; exact hult.mpr hrc)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x88#64 0x1064#64 0xec#64 (by decide)
        have hblkDec := symRun_reloc uwmLPickDecSym uwmIndepLPickDec (CodeAt.sub hcode 59 1 (by decide)) s2 hs2pc (by trivial)
        set t := uwmLPickDecSym.res.st.toState s2 (uwmLPickDecSym.res.pc.eval s2 + ((base + 0xec#64) - 0x1000#64))
        have htpc : t.pc = base + 0xf0#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmLPickDecSym.res, E.eval]
          exact bv_reloc_off base 0xec#64 0x1004#64 0xf0#64 (by decide)
        have htpr2 : RegsPreserved [.x11] s2 t := regsPreserved_of_sym uwmPresLPickDec s2 _
        have hres : unrankExactFind w b k 1 rem_s r d = (d, r) := by
          rw [unrankExactFind, if_pos hd_lt, if_pos hds]; dsimp only
          rw [if_pos hdb, if_neg Nat.one_ne_zero, if_pos (by rwa [Nat.sub_self, ← hcnt_eq])]
        refine ⟨_, _, t, (hblk0.trans hblkB).trans hblkDec,
          by dsimp only [uwmL1ChkSym.res, uwmL1IsbSym.res, uwmLPickDecSym.res]; omega, htpc,
          (hs2pr.sgWeaken (by decide)).sgComp (htpr2.sgWeaken (by decide)),
          hs2m.trans (memEqOutside_of_sym_empty uwmMemLPickDec s2 _),
          by rw [hres]; exact hd_lt, by rw [hres]; exact hds, by rw [hres, if_pos hdb]; omega,
          by rw [hres, if_pos hdb]; dsimp only; rw [← hcnt_eq]; exact hrc,
          by rw [hres]; exact (htpr2 .x14 (by simp)).trans ((hs2pr .x14 (by simp)).trans h14),
          by rw [hres, if_pos hdb]; rw [SymState.toState_getReg]; dsimp only [uwmLPickDecSym.res, RegFile.get, E.eval, BinOp.eval]
             rw [hs2pr .x11 (by simp), h11]; decide,
          by rw [hres]; exact (htpr2 .x25 (by simp)).trans ((hs2pr .x25 (by simp)).trans h25)⟩
      · have hs2pc : s2.pc = base + 0x90#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmL1IsbSym.res]
          rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, Addr.eval]; exact Bool.eq_false_iff.mpr (mt hult.mp hrc))]
          dsimp only [E.eval]; exact bv_reloc_off base 0x88#64 0x1008#64 0x90#64 (by decide)
        have hblkSub := symRun_reloc uwmL1IsbSubSym uwmIndepL1IsbSub (CodeAt.sub hcode 36 2 (by decide)) s2 hs2pc (by trivial)
        set s3 := uwmL1IsbSubSym.res.st.toState s2 (uwmL1IsbSubSym.res.pc.eval s2 + ((base + 0x90#64) - 0x1000#64))
        have hs3pc : s3.pc = base + 0x78#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmL1IsbSubSym.res, E.eval]
          exact bv_reloc_off base 0x90#64 0xfe8#64 0x78#64 (by decide)
        have hs3pr2 : RegsPreserved [.x25] s2 s3 := regsPreserved_of_sym uwmPresL1IsbSub s2 _
        have hs3pr : RegsPreserved uwmLDClob s s3 := (hs2pr.sgWeaken (by decide)).sgComp (hs3pr2.sgWeaken (by decide))
        have hs3m : MemEqOutside [] s s3 := hs2m.trans (memEqOutside_of_sym_empty uwmMemL1IsbSub s2 _)
        have hs3_25 : s3.getReg .x25 = BitVec.ofNat 64 (r - cnt) := by
          rw [SymState.toState_getReg]; dsimp only [uwmL1IsbSubSym.res, RegFile.get, E.eval, BinOp.eval]
          rw [hs2pr .x25 (by simp), h25, hs2_28, bv_ofNat_sub (by omega) hr64]
        obtain ⟨stN, cycN, t, hstN, hcycN, htpc, htpr, htm, h1, h2, h3, h4, ht14, ht11, ht25⟩ :=
          hdo_next s3 hrc hs3pc hs3pr hs3m hs3_25
            ((hs3pr2 .x11 (by simp)).trans ((hs2pr .x11 (by simp)).trans h11))
            ((hs3pr2 .x14 (by simp)).trans ((hs2pr .x14 (by simp)).trans h14))
            ((hs3pr2 .x5 (by simp)).trans (hs2pr .x5 (by simp))) ((hs3pr2 .x6 (by simp)).trans (hs2pr .x6 (by simp)))
        exact ⟨_, _, t, ((hblk0.trans hblkB).trans hblkSub).trans hstN,
          by dsimp only [uwmL1ChkSym.res, uwmL1IsbSym.res, uwmL1IsbSubSym.res]; omega,
          htpc, hs3pr.sgComp htpr, hs3m.trans htm, h1, h2, h3, h4, ht14, ht11, ht25⟩
    · -- d ≠ b -> +0x64 (beq a3, zero, next)
      have hcnt_eq : cnt = dpCnt w b k 1 (rem_s - d) := by simp [cnt, hdb]
      have hs1pc : s1.pc = base + 0x64#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmL1ChkSym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [h14, h22, beq_eq_false_iff_ne]
                                 exact sg_bv_ofNat_ne (by omega) (by omega) hdb)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x60#64 0x1004#64 0x64#64 (by decide)
      have hblkK := symRun_reloc uwmL1K0Sym uwmIndepL1K0 (CodeAt.sub hcode 25 1 (by decide)) s1 hs1pc (by trivial)
      set s2 := uwmL1K0Sym.res.st.toState s1 (uwmL1K0Sym.res.pc.eval s1 + ((base + 0x64#64) - 0x1000#64))
      have hs2m : MemEqOutside [] s s2 := hs1m.trans (memEqOutside_of_sym_empty uwmMemL1K0 s1 _)
      have hs2pr : RegsPreserved [] s s2 := hs1pr.sgComp (regsPreserved_of_sym uwmPresL1K0 s1 _)
      by_cases hk0 : k = 0
      · have hcnt0 : cnt = 0 := by rw [hcnt_eq, hk0]; simp [dpCnt]
        have hs2pc : s2.pc = base + 0x78#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmL1K0Sym.res]
          rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs1pr .x13 (by simp), h13, hk0]; decide)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x64#64 0x1014#64 0x78#64 (by decide)
        obtain ⟨stN, cycN, t, hstN, hcycN, htpc, htpr, htm, h1, h2, h3, h4, ht14, ht11, ht25⟩ :=
          hdo_next s2 (by omega) hs2pc (hs2pr.sgWeaken (by simp)) hs2m
            (by rw [hs2pr .x25 (by simp), h25, hcnt0, Nat.sub_zero])
            ((hs2pr .x11 (by simp)).trans h11) ((hs2pr .x14 (by simp)).trans h14)
            (hs2pr .x5 (by simp)) (hs2pr .x6 (by simp))
        exact ⟨_, _, t, (hblk0.trans hblkK).trans hstN,
          by dsimp only [uwmL1ChkSym.res, uwmL1K0Sym.res]; omega,
          htpc, (hs2pr.sgWeaken (by simp)).sgComp htpr, hs2m.trans htm, h1, h2, h3, h4, ht14, ht11, ht25⟩
      · have hkpos : 0 < k := by omega
        have hs2pc : s2.pc = base + 0x68#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmL1K0Sym.res]
          rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs1pr .x13 (by simp), h13, beq_eq_false_iff_ne]
                                   exact sg_bv_ofNat_ne (by omega) (by decide) hk0)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x64#64 0x1004#64 0x68#64 (by decide)
        have hblkB := symRun_reloc uwmL1BodySym uwmIndepL1Body (CodeAt.sub hcode 26 3 (by decide)) s2 hs2pc
          (by dsimp only [Result.obligs, Oblig.all, uwmL1BodySym.res, Oblig.holds, Addr.eval, E.eval]
              rw [hs2pr .x6 (by simp), h6 hkpos, BitVec.add_zero]
              exact dp_t1_valid hbaseLo hbaseHi hbase8 hkpos (by omega) (by omega) (by omega))
        set s3 := uwmL1BodySym.res.st.toState s2 (uwmL1BodySym.res.pc.eval s2 + ((base + 0x68#64) - 0x1000#64))
        have hs3m : MemEqOutside [] s s3 := hs2m.trans (memEqOutside_of_sym_empty uwmMemL1Body s2 _)
        have hs3pr : RegsPreserved [.x28] s s3 := (hs2pr.sgWeaken (by simp)).sgComp (regsPreserved_of_sym uwmPresL1Body s2 _)
        have hs2_val : s2.getMem (s2.getReg .x6) * s2.getReg .x15 = BitVec.ofNat 64 cnt := by
          rw [hs2m _ (by simp), hs2pr .x6 (by simp), hs2pr .x15 (by simp), h6 hkpos, h15, hcnt_eq]
          exact dp0_read1_mul hw2 hw66 hV hkpos (by omega) (by omega) hdp
        have hs3_28 : s3.getReg .x28 = BitVec.ofNat 64 cnt := by
          rw [SymState.toState_getReg]; dsimp only [uwmL1BodySym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
          exact hs2_val
        have hult : BitVec.ult (s2.getReg .x25) (s2.getMem (s2.getReg .x6) * s2.getReg .x15) = true ↔ r < cnt := by
          rw [bv_ult_iff, hs2pr .x25 (by simp), h25, hs2_val, bv_ofNat_toNat_of_lt hr64, bv_ofNat_toNat_of_lt hcnt64]
        by_cases hrc : r < cnt
        · have hs3pc : s3.pc = base + 0xf0#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmL1BodySym.res]
            rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval, Addr.eval]; exact hult.mpr hrc)]
            dsimp only [E.eval]; exact bv_reloc_off base 0x68#64 0x1088#64 0xf0#64 (by decide)
          have hres : unrankExactFind w b k 1 rem_s r d = (d, r) := by
            rw [unrankExactFind, if_pos hd_lt, if_pos hds]; dsimp only
            rw [if_neg hdb, if_pos (by rwa [← hcnt_eq])]
          refine ⟨_, _, s3, (hblk0.trans hblkK).trans hblkB,
            by dsimp only [uwmL1ChkSym.res, uwmL1K0Sym.res, uwmL1BodySym.res]; omega, hs3pc,
            hs3pr.sgWeaken (by decide), hs3m, by rw [hres]; exact hd_lt, by rw [hres]; exact hds,
            by rw [hres, if_neg hdb], by rw [hres, if_neg hdb]; dsimp only; rw [← hcnt_eq]; exact hrc,
            by rw [hres]; exact (hs3pr .x14 (by simp)).trans h14,
            by rw [hres, if_neg hdb]; exact (hs3pr .x11 (by simp)).trans h11,
            by rw [hres]; exact (hs3pr .x25 (by simp)).trans h25⟩
        · have hs3pc : s3.pc = base + 0x74#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmL1BodySym.res]
            rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval, Addr.eval]; exact Bool.eq_false_iff.mpr (mt hult.mp hrc))]
            dsimp only [E.eval]; exact bv_reloc_off base 0x68#64 0x100c#64 0x74#64 (by decide)
          have hblkSub := symRun_reloc uwmL1SubSym uwmIndepL1Sub (CodeAt.sub hcode 29 1 (by decide)) s3 hs3pc (by trivial)
          set s4 := uwmL1SubSym.res.st.toState s3 (uwmL1SubSym.res.pc.eval s3 + ((base + 0x74#64) - 0x1000#64))
          have hs4pc : s4.pc = base + 0x78#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmL1SubSym.res, E.eval]
            exact bv_reloc_off base 0x74#64 0x1004#64 0x78#64 (by decide)
          have hs4pr3 : RegsPreserved [.x25] s3 s4 := regsPreserved_of_sym uwmPresL1Sub s3 _
          have hs4pr : RegsPreserved uwmLDClob s s4 := (hs3pr.sgWeaken (by decide)).sgComp (hs4pr3.sgWeaken (by decide))
          have hs4m : MemEqOutside [] s s4 := hs3m.trans (memEqOutside_of_sym_empty uwmMemL1Sub s3 _)
          have hs4_25 : s4.getReg .x25 = BitVec.ofNat 64 (r - cnt) := by
            rw [SymState.toState_getReg]; dsimp only [uwmL1SubSym.res, RegFile.get, E.eval, BinOp.eval]
            rw [hs3pr .x25 (by simp), h25, hs3_28, bv_ofNat_sub (by omega) hr64]
          obtain ⟨stN, cycN, t, hstN, hcycN, htpc, htpr, htm, h1, h2, h3, h4, ht14, ht11, ht25⟩ :=
            hdo_next s4 hrc hs4pc hs4pr hs4m hs4_25
              ((hs4pr3 .x11 (by simp)).trans ((hs3pr .x11 (by simp)).trans h11))
              ((hs4pr3 .x14 (by simp)).trans ((hs3pr .x14 (by simp)).trans h14))
              ((hs4pr3 .x5 (by simp)).trans (hs3pr .x5 (by simp))) ((hs4pr3 .x6 (by simp)).trans (hs3pr .x6 (by simp)))
          exact ⟨_, _, t, (((hblk0.trans hblkK).trans hblkB).trans hblkSub).trans hstN,
            by dsimp only [uwmL1ChkSym.res, uwmL1K0Sym.res, uwmL1BodySym.res, uwmL1SubSym.res]; omega,
            htpc, hs4pr.sgComp htpr, hs4m.trans htm, h1, h2, h3, h4, ht14, ht11, ht25⟩

/-- `uwm2_L2_d` (`+0xac` → `+0xf0`): inner digit loop for `rem_c = 2`. -/
private theorem uwm_L2_d_loop {image : Image} {base dpBase : Word}
    (hcode : CodeAt image base CODE_SG_uwm_L_c2)
    (w V k rem_s : Nat) (hw2 : 2 ≤ w) (hw66 : w ≤ 66) (hV : V ≤ 560) (hk10 : k ≤ 10) (hsV : rem_s ≤ V)
    (hbaseLo : 0x10000 ≤ dpBase.toNat) (hbaseHi : dpBase.toNat ≤ 0x30000) (hbase8 : dpBase.toNat % 8 = 0) :
    ∀ (rem_d d r : Nat), d + rem_d = w → r < dpExactSeg w (w - 2) k 2 rem_s d w →
    ∀ (s : MachineState),
      s.pc = base + 0xac#64 →
      Dp0TableAt s dpBase 11 w V →
      s.getReg .x22 = BitVec.ofNat 64 (w - 2) →
      s.getReg .x13 = BitVec.ofNat 64 k →
      s.getReg .x15 = BitVec.ofNat 64 (k * (k - 1) / 2) →
      s.getReg .x31 = 2#64 →
      s.getReg .x11 = 2#64 →
      s.getReg .x14 = BitVec.ofNat 64 d →
      s.getReg .x25 = BitVec.ofNat 64 r →
      (0 < k → s.getReg .x6 = dpBase + BitVec.ofNat 64 (8192 * (k - 1) + 512 + 8 * (rem_s - d)) - BitVec.ofNat 64 (8 * (w - 2))) →
      (2 ≤ k → s.getReg .x7 = dpBase + BitVec.ofNat 64 (8192 * (k - 2) + 512 + 8 * (rem_s - d)) - BitVec.ofNat 64 (16 * (w - 2))) →
      let res := unrankExactFind w (w - 2) k 2 rem_s r d
      let nc := if res.1 = w - 2 then 1 else 2
      ∃ st cyc t,
        Steps image s st cyc t ∧ cyc ≤ 14 * rem_d ∧ t.pc = base + 0xf0#64 ∧
        RegsPreserved uwmLDClob s t ∧ MemEqOutside [] s t ∧
        res.1 < w ∧ res.1 ≤ rem_s ∧ nc ≤ 2 ∧ res.2 < dpCnt w (w - 2) k nc (rem_s - res.1) ∧
        t.getReg .x14 = BitVec.ofNat 64 res.1 ∧ t.getReg .x11 = BitVec.ofNat 64 nc ∧
        t.getReg .x25 = BitVec.ofNat 64 res.2 := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  intro rem_d; induction rem_d with
  | zero =>
    intro d r hdw hr
    have : d = w := by omega
    subst this; unfold dpExactSeg at hr; simp at hr
  | succ rem_d' ih =>
    intro d r hdw hr s hpc hdp h22 h13 h15 h31 h11 h14 h25 h6 h7
    have hd_lt : d < w := by omega
    have hrem_ge_b : w - 2 ≤ rem_s - d := exact_c2_rem_ge_b (b := w - 2) (by omega) (Nat.zero_lt_of_lt hr)
    rw [segExact_succ w (w - 2) k 2 rem_s d w hd_lt] at hr
    have hds : d ≤ rem_s := by
      by_contra hlt; push Not at hlt
      rw [if_neg (by omega), Nat.zero_add, segExact_zero_above w (w - 2) k 2 rem_s (d + 1) w (by omega)] at hr; omega
    rw [if_pos hds] at hr
    set b := w - 2
    set cnt := if d = b then dpCnt w b k 1 (rem_s - d) else dpCnt w b k 2 (rem_s - d)
    have hcnt64 : cnt < 2 ^ 64 := by
      dsimp only [cnt]; split_ifs
      · exact lt_trans (dpCnt_one_lt_pow63 hw2 hw66 (by omega)) (by decide)
      · exact lt_trans (dpCnt_two_lt_pow63 hw2 hw66 (by omega)) (by decide)
    have hr64 : r < 2 ^ 64 := by
      have hseg_le : dpExactSeg w b k 2 rem_s d w ≤ dpCnt w b (k + 1) 2 rem_s := by
        rw [← segExact_full]; exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left (Nat.zero_le d))
      have htot : dpCnt w b (k + 1) 2 rem_s < 2 ^ 64 := lt_trans (dpCnt_two_lt_pow63 hw2 hw66 (by omega)) (by decide)
      rw [segExact_succ w b k 2 rem_s d w hd_lt, if_pos hds] at hseg_le; omega
    have hdo_next : ∀ (sN : MachineState), ¬ r < cnt → sN.pc = base + 0xc4#64 →
        RegsPreserved uwmLDClob s sN → MemEqOutside [] s sN →
        sN.getReg .x25 = BitVec.ofNat 64 (r - cnt) → sN.getReg .x11 = 2#64 →
        sN.getReg .x14 = BitVec.ofNat 64 d → sN.getReg .x6 = s.getReg .x6 → sN.getReg .x7 = s.getReg .x7 →
        let res := unrankExactFind w b k 2 rem_s r d
        let nc := if res.1 = b then 1 else 2
        ∃ st cyc t, Steps image sN st cyc t ∧ cyc ≤ 4 + 14 * rem_d' ∧ t.pc = base + 0xf0#64 ∧
          RegsPreserved uwmLDClob sN t ∧ MemEqOutside [] sN t ∧
          res.1 < w ∧ res.1 ≤ rem_s ∧ nc ≤ 2 ∧ res.2 < dpCnt w b k nc (rem_s - res.1) ∧
          t.getReg .x14 = BitVec.ofNat 64 res.1 ∧ t.getReg .x11 = BitVec.ofNat 64 nc ∧
          t.getReg .x25 = BitVec.ofNat 64 res.2 := by
      intro sN hrc hNpc hNpr hNm hN25 hN11 hN14 hN6 hN7
      have hr' : r - cnt < dpExactSeg w b k 2 rem_s (d + 1) w := by
        simp only [cnt, show (2 : Nat) ≠ 0 by decide, show 2 - 1 = 1 from rfl, ↓reduceIte] at hrc hr ⊢; omega
      have hds1 : d + 1 ≤ rem_s := by
        by_contra hlt; push Not at hlt; rw [segExact_zero_above w b k 2 rem_s (d + 1) w (by omega)] at hr'; omega
      have hblkNx := symRun_reloc uwmL2NextSym uwmIndepL2Next (CodeAt.sub hcode 49 4 (by decide)) sN hNpc (by trivial)
      set sM := uwmL2NextSym.res.st.toState sN (uwmL2NextSym.res.pc.eval sN + ((base + 0xc4#64) - 0x1000#64))
      have hsMpc : sM.pc = base + 0xac#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmL2NextSym.res, E.eval]
        exact bv_reloc_off base 0xc4#64 0xfe8#64 0xac#64 (by decide)
      have hsMm : MemEqOutside [] sN sM := memEqOutside_of_sym_empty uwmMemL2Next sN _
      have hsMpr : RegsPreserved [.x6, .x7, .x14] sN sM := regsPreserved_of_sym uwmPresL2Next sN _
      have hsM_14 : sM.getReg .x14 = BitVec.ofNat 64 (d + 1) := by
        rw [SymState.toState_getReg]; dsimp only [uwmL2NextSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hN14, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
      have hsM_6 : 0 < k → sM.getReg .x6 = dpBase + BitVec.ofNat 64 (8192 * (k - 1) + 512 + 8 * (rem_s - (d + 1))) - BitVec.ofNat 64 (8 * b) := by
        intro hk0; rw [SymState.toState_getReg]; dsimp only [uwmL2NextSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hN6, h6 hk0, sub_add_eq_add_sub, BitVec.add_assoc, show (0xfffffffffffffff8#64 : Word) = -BitVec.ofNat 64 8 from rfl,
          ← BitVec.sub_eq_add_neg, bv_ofNat_sub (by omega) (by omega)]
        apply congrArg (· - BitVec.ofNat 64 (8 * b)); apply congrArg (dpBase + ·); apply congrArg (BitVec.ofNat 64); omega
      have hsM_7 : 2 ≤ k → sM.getReg .x7 = dpBase + BitVec.ofNat 64 (8192 * (k - 2) + 512 + 8 * (rem_s - (d + 1))) - BitVec.ofNat 64 (16 * b) := by
        intro hk2; rw [SymState.toState_getReg]; dsimp only [uwmL2NextSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hN7, h7 hk2, sub_add_eq_add_sub, BitVec.add_assoc, show (0xfffffffffffffff8#64 : Word) = -BitVec.ofNat 64 8 from rfl,
          ← BitVec.sub_eq_add_neg, bv_ofNat_sub (by omega) (by omega)]
        apply congrArg (· - BitVec.ofNat 64 (16 * b)); apply congrArg (dpBase + ·); apply congrArg (BitVec.ofNat 64); omega
      obtain ⟨stR, cycR, t, hstR, hcycR, htpc, htpr, htm, h1, h2, h3, h4, ht14, ht11, ht25⟩ :=
        ih (d + 1) (r - cnt) (by omega) hr' sM hsMpc
          (hdp.of_memEqOutside (hNm.trans hsMm) le_rfl (by omega) (by omega) (by simp))
          ((hsMpr .x22 (by simp)).trans ((hNpr .x22 (by simp [uwmLDClob])).trans h22))
          ((hsMpr .x13 (by simp)).trans ((hNpr .x13 (by simp [uwmLDClob])).trans h13))
          ((hsMpr .x15 (by simp)).trans ((hNpr .x15 (by simp [uwmLDClob])).trans h15))
          ((hsMpr .x31 (by simp)).trans ((hNpr .x31 (by simp [uwmLDClob])).trans h31))
          ((hsMpr .x11 (by simp)).trans hN11) hsM_14 ((hsMpr .x25 (by simp)).trans hN25) hsM_6 hsM_7
      have hstep_eq : unrankExactFind w b k 2 rem_s r d = unrankExactFind w b k 2 rem_s (r - cnt) (d + 1) := by
        rw [unrankExactFind, if_pos hd_lt, if_pos hds]; dsimp only
        have hceq : (if d = b then if (2 : Nat) = 0 then 0 else dpCnt w b k (2 - 1) (rem_s - d) else dpCnt w b k 2 (rem_s - d)) = cnt := by
          simp only [cnt, show (2 : Nat) ≠ 0 by decide, show 2 - 1 = 1 from rfl, ↓reduceIte]
        rw [hceq, if_neg hrc]
      refine ⟨_, _, t, hblkNx.trans hstR, by dsimp only [uwmL2NextSym.res]; omega, htpc,
        (hsMpr.sgWeaken (by decide)).sgComp htpr, hsMm.trans htm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simpa only [hstep_eq]
    have hblk0 := symRun_reloc uwmL2ChkSym uwmIndepL2Chk (CodeAt.sub hcode 43 1 (by decide)) s hpc (by trivial)
    set s1 := uwmL2ChkSym.res.st.toState s (uwmL2ChkSym.res.pc.eval s + ((base + 0xac#64) - 0x1000#64))
    have hs1m : MemEqOutside [] s s1 := memEqOutside_of_sym_empty uwmMemL2Chk s _
    have hs1pr : RegsPreserved [] s s1 := regsPreserved_of_sym uwmPresL2Chk s _
    by_cases hdb : d = b
    · -- d = b -> +0xd4 (uwm2_L2_isb)
      have hcnt_eq : cnt = dpCnt w b k 1 (rem_s - d) := by simp [cnt, hdb]
      have hs1pc : s1.pc = base + 0xd4#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmL2ChkSym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [h14, h22, hdb]; simp)]
        dsimp only [E.eval]; exact bv_reloc_off base 0xac#64 0x1028#64 0xd4#64 (by decide)
      have hblkK := symRun_reloc uwmL2IsbKSym uwmIndepL2IsbK (CodeAt.sub hcode 53 1 (by decide)) s1 hs1pc (by trivial)
      set s2 := uwmL2IsbKSym.res.st.toState s1 (uwmL2IsbKSym.res.pc.eval s1 + ((base + 0xd4#64) - 0x1000#64))
      have hs2m : MemEqOutside [] s s2 := hs1m.trans (memEqOutside_of_sym_empty uwmMemL2IsbK s1 _)
      have hs2pr : RegsPreserved [] s s2 := hs1pr.sgComp (regsPreserved_of_sym uwmPresL2IsbK s1 _)
      by_cases hk0 : k = 0
      · have hcnt0 : cnt = 0 := by rw [hcnt_eq, hk0]; simp [dpCnt]
        have hs2pc : s2.pc = base + 0xc4#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmL2IsbKSym.res]
          rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs1pr .x13 (by simp), h13, hk0]; decide)]
          dsimp only [E.eval]; exact bv_reloc_off base 0xd4#64 0xff0#64 0xc4#64 (by decide)
        obtain ⟨stN, cycN, t, hstN, hcycN, htpc, htpr, htm, h1, h2, h3, h4, ht14, ht11, ht25⟩ :=
          hdo_next s2 (by omega) hs2pc (hs2pr.sgWeaken (by simp)) hs2m
            (by rw [hs2pr .x25 (by simp), h25, hcnt0, Nat.sub_zero])
            ((hs2pr .x11 (by simp)).trans h11) ((hs2pr .x14 (by simp)).trans h14)
            (hs2pr .x6 (by simp)) (hs2pr .x7 (by simp))
        exact ⟨_, _, t, (hblk0.trans hblkK).trans hstN,
          by dsimp only [uwmL2ChkSym.res, uwmL2IsbKSym.res]; omega,
          htpc, (hs2pr.sgWeaken (by simp)).sgComp htpr, hs2m.trans htm, h1, h2, h3, h4, ht14, ht11, ht25⟩
      · have hkpos : 0 < k := by omega
        have hs2pc : s2.pc = base + 0xd8#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmL2IsbKSym.res]
          rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs1pr .x13 (by simp), h13, beq_eq_false_iff_ne]
                                   exact sg_bv_ofNat_ne (by omega) (by decide) hk0)]
          dsimp only [E.eval]; exact bv_reloc_off base 0xd4#64 0x1004#64 0xd8#64 (by decide)
        have hblkB := symRun_reloc uwmL2IsbBSym uwmIndepL2IsbB (CodeAt.sub hcode 54 3 (by decide)) s2 hs2pc
          (by dsimp only [Result.obligs, Oblig.all, uwmL2IsbBSym.res, Oblig.holds, Addr.eval, E.eval]
              rw [hs2pr .x6 (by simp), h6 hkpos, BitVec.add_zero]
              exact dp_t1_valid hbaseLo hbaseHi hbase8 hkpos (by omega) (by omega) (by omega))
        set s3 := uwmL2IsbBSym.res.st.toState s2 (uwmL2IsbBSym.res.pc.eval s2 + ((base + 0xd8#64) - 0x1000#64))
        have hs3m : MemEqOutside [] s s3 := hs2m.trans (memEqOutside_of_sym_empty uwmMemL2IsbB s2 _)
        have hs3pr : RegsPreserved [.x28] s s3 := (hs2pr.sgWeaken (by simp)).sgComp (regsPreserved_of_sym uwmPresL2IsbB s2 _)
        have hs2_val : s2.getMem (s2.getReg .x6) * s2.getReg .x13 = BitVec.ofNat 64 cnt := by
          rw [hs2m _ (by simp), hs2pr .x6 (by simp), hs2pr .x13 (by simp), h6 hkpos, h13, hcnt_eq]
          exact dp0_read1_mul hw2 hw66 hV hkpos (by omega) (by omega) hdp
        have hs3_28 : s3.getReg .x28 = BitVec.ofNat 64 cnt := by
          rw [SymState.toState_getReg]; dsimp only [uwmL2IsbBSym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]; exact hs2_val
        have hult : BitVec.ult (s2.getReg .x25) (s2.getMem (s2.getReg .x6) * s2.getReg .x13) = true ↔ r < cnt := by
          rw [bv_ult_iff, hs2pr .x25 (by simp), h25, hs2_val, bv_ofNat_toNat_of_lt hr64, bv_ofNat_toNat_of_lt hcnt64]
        by_cases hrc : r < cnt
        · have hs3pc : s3.pc = base + 0xec#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmL2IsbBSym.res]
            rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval, Addr.eval]; exact hult.mpr hrc)]
            dsimp only [E.eval]; exact bv_reloc_off base 0xd8#64 0x1014#64 0xec#64 (by decide)
          have hblkDec := symRun_reloc uwmLPickDecSym uwmIndepLPickDec (CodeAt.sub hcode 59 1 (by decide)) s3 hs3pc (by trivial)
          set t := uwmLPickDecSym.res.st.toState s3 (uwmLPickDecSym.res.pc.eval s3 + ((base + 0xec#64) - 0x1000#64))
          have htpc : t.pc = base + 0xf0#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmLPickDecSym.res, E.eval]
            exact bv_reloc_off base 0xec#64 0x1004#64 0xf0#64 (by decide)
          have htpr3 : RegsPreserved [.x11] s3 t := regsPreserved_of_sym uwmPresLPickDec s3 _
          have hres : unrankExactFind w b k 2 rem_s r d = (d, r) := by
            rw [unrankExactFind, if_pos hd_lt, if_pos hds]; dsimp only
            have h2ne : (2 : Nat) ≠ 0 := by decide
            rw [if_pos hdb, if_neg h2ne, if_pos (by rwa [show 2 - 1 = 1 from rfl, ← hcnt_eq])]
          refine ⟨_, _, t, ((hblk0.trans hblkK).trans hblkB).trans hblkDec,
            by dsimp only [uwmL2ChkSym.res, uwmL2IsbKSym.res, uwmL2IsbBSym.res, uwmLPickDecSym.res]; omega, htpc,
            (hs3pr.sgWeaken (by decide)).sgComp (htpr3.sgWeaken (by decide)),
            hs3m.trans (memEqOutside_of_sym_empty uwmMemLPickDec s3 _),
            by rw [hres]; exact hd_lt, by rw [hres]; exact hds, by rw [hres, if_pos hdb]; omega,
            by rw [hres, if_pos hdb]; dsimp only; rw [← hcnt_eq]; exact hrc,
            by rw [hres]; exact (htpr3 .x14 (by simp)).trans ((hs3pr .x14 (by simp)).trans h14),
            by rw [hres, if_pos hdb]; rw [SymState.toState_getReg]; dsimp only [uwmLPickDecSym.res, RegFile.get, E.eval, BinOp.eval]
               rw [hs3pr .x11 (by simp), h11]; decide,
            by rw [hres]; exact (htpr3 .x25 (by simp)).trans ((hs3pr .x25 (by simp)).trans h25)⟩
        · have hs3pc : s3.pc = base + 0xe4#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmL2IsbBSym.res]
            rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval, Addr.eval]; exact Bool.eq_false_iff.mpr (mt hult.mp hrc))]
            dsimp only [E.eval]; exact bv_reloc_off base 0xd8#64 0x100c#64 0xe4#64 (by decide)
          have hblkSub := symRun_reloc uwmL2IsbSubSym uwmIndepL2IsbSub (CodeAt.sub hcode 57 2 (by decide)) s3 hs3pc (by trivial)
          set s4 := uwmL2IsbSubSym.res.st.toState s3 (uwmL2IsbSubSym.res.pc.eval s3 + ((base + 0xe4#64) - 0x1000#64))
          have hs4pc : s4.pc = base + 0xc4#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmL2IsbSubSym.res, E.eval]
            exact bv_reloc_off base 0xe4#64 0xfe0#64 0xc4#64 (by decide)
          have hs4pr3 : RegsPreserved [.x25] s3 s4 := regsPreserved_of_sym uwmPresL2IsbSub s3 _
          have hs4pr : RegsPreserved uwmLDClob s s4 := (hs3pr.sgWeaken (by decide)).sgComp (hs4pr3.sgWeaken (by decide))
          have hs4m : MemEqOutside [] s s4 := hs3m.trans (memEqOutside_of_sym_empty uwmMemL2IsbSub s3 _)
          have hs4_25 : s4.getReg .x25 = BitVec.ofNat 64 (r - cnt) := by
            rw [SymState.toState_getReg]; dsimp only [uwmL2IsbSubSym.res, RegFile.get, E.eval, BinOp.eval]
            rw [hs3pr .x25 (by simp), h25, hs3_28, bv_ofNat_sub (by omega) hr64]
          obtain ⟨stN, cycN, t, hstN, hcycN, htpc, htpr, htm, h1, h2, h3, h4, ht14, ht11, ht25⟩ :=
            hdo_next s4 hrc hs4pc hs4pr hs4m hs4_25
              ((hs4pr3 .x11 (by simp)).trans ((hs3pr .x11 (by simp)).trans h11))
              ((hs4pr3 .x14 (by simp)).trans ((hs3pr .x14 (by simp)).trans h14))
              ((hs4pr3 .x6 (by simp)).trans (hs3pr .x6 (by simp))) ((hs4pr3 .x7 (by simp)).trans (hs3pr .x7 (by simp)))
          exact ⟨_, _, t, (((hblk0.trans hblkK).trans hblkB).trans hblkSub).trans hstN,
            by dsimp only [uwmL2ChkSym.res, uwmL2IsbKSym.res, uwmL2IsbBSym.res, uwmL2IsbSubSym.res]; omega,
            htpc, hs4pr.sgComp htpr, hs4m.trans htm, h1, h2, h3, h4, ht14, ht11, ht25⟩
    · -- d ≠ b -> +0xb0 (bltu a3, t6, next)
      have hcnt_eq : cnt = dpCnt w b k 2 (rem_s - d) := by simp [cnt, hdb]
      have hs1pc : s1.pc = base + 0xb0#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmL2ChkSym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [h14, h22, beq_eq_false_iff_ne]
                                 exact sg_bv_ofNat_ne (by omega) (by omega) hdb)]
        dsimp only [E.eval]; exact bv_reloc_off base 0xac#64 0x1004#64 0xb0#64 (by decide)
      have hblkK := symRun_reloc uwmL2K2Sym uwmIndepL2K2 (CodeAt.sub hcode 44 1 (by decide)) s1 hs1pc (by trivial)
      set s2 := uwmL2K2Sym.res.st.toState s1 (uwmL2K2Sym.res.pc.eval s1 + ((base + 0xb0#64) - 0x1000#64))
      have hs2m : MemEqOutside [] s s2 := hs1m.trans (memEqOutside_of_sym_empty uwmMemL2K2 s1 _)
      have hs2pr : RegsPreserved [] s s2 := hs1pr.sgComp (regsPreserved_of_sym uwmPresL2K2 s1 _)
      have hk_ult : BitVec.ult (s1.getReg .x13) (s1.getReg .x31) = true ↔ k < 2 := by
        rw [bv_ult_iff, hs1pr .x13 (by simp), hs1pr .x31 (by simp), h13, h31, bv_ofNat_toNat_of_lt (by omega)]; rfl
      by_cases hklt : k < 2
      · have hcnt0 : cnt = 0 := by
          rw [hcnt_eq, dpCnt_two_eq w b (by omega)]
          have : k * (k - 1) / 2 = 0 := by rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> decide
          rw [this]; simp
        have hs2pc : s2.pc = base + 0xc4#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmL2K2Sym.res]
          rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; exact hk_ult.mpr hklt)]
          dsimp only [E.eval]; exact bv_reloc_off base 0xb0#64 0x1014#64 0xc4#64 (by decide)
        obtain ⟨stN, cycN, t, hstN, hcycN, htpc, htpr, htm, h1, h2, h3, h4, ht14, ht11, ht25⟩ :=
          hdo_next s2 (by omega) hs2pc (hs2pr.sgWeaken (by simp)) hs2m
            (by rw [hs2pr .x25 (by simp), h25, hcnt0, Nat.sub_zero])
            ((hs2pr .x11 (by simp)).trans h11) ((hs2pr .x14 (by simp)).trans h14)
            (hs2pr .x6 (by simp)) (hs2pr .x7 (by simp))
        exact ⟨_, _, t, (hblk0.trans hblkK).trans hstN,
          by dsimp only [uwmL2ChkSym.res, uwmL2K2Sym.res]; omega,
          htpc, (hs2pr.sgWeaken (by simp)).sgComp htpr, hs2m.trans htm, h1, h2, h3, h4, ht14, ht11, ht25⟩
      · have hk2 : 2 ≤ k := by omega
        have hguard : 3 ≤ k ∨ 2 * (w - 2) ≤ (rem_s - d) + 64 := Or.inr (by omega)
        have hs2pc : s2.pc = base + 0xb4#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmL2K2Sym.res]
          rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; exact Bool.eq_false_iff.mpr (mt hk_ult.mp hklt))]
          dsimp only [E.eval]; exact bv_reloc_off base 0xb0#64 0x1004#64 0xb4#64 (by decide)
        have hblkB := symRun_reloc uwmL2BodySym uwmIndepL2Body (CodeAt.sub hcode 45 3 (by decide)) s2 hs2pc
          (by dsimp only [Result.obligs, Oblig.all, uwmL2BodySym.res, Oblig.holds, Addr.eval, E.eval]
              rw [hs2pr .x7 (by simp), h7 hk2, BitVec.add_zero]
              exact dp_t2_valid hbaseLo hbaseHi hbase8 hk2 (by omega) (by omega) (by omega) hguard)
        set s3 := uwmL2BodySym.res.st.toState s2 (uwmL2BodySym.res.pc.eval s2 + ((base + 0xb4#64) - 0x1000#64))
        have hs3m : MemEqOutside [] s s3 := hs2m.trans (memEqOutside_of_sym_empty uwmMemL2Body s2 _)
        have hs3pr : RegsPreserved [.x28] s s3 := (hs2pr.sgWeaken (by simp)).sgComp (regsPreserved_of_sym uwmPresL2Body s2 _)
        have hs2_val : s2.getMem (s2.getReg .x7) * s2.getReg .x15 = BitVec.ofNat 64 cnt := by
          rw [hs2m _ (by simp), hs2pr .x7 (by simp), hs2pr .x15 (by simp), h7 hk2, h15, hcnt_eq]
          exact dp0_read2_mul hw2 hw66 hV hk2 (by omega) (by omega) hguard hdp
        have hs3_28 : s3.getReg .x28 = BitVec.ofNat 64 cnt := by
          rw [SymState.toState_getReg]; dsimp only [uwmL2BodySym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]; exact hs2_val
        have hult : BitVec.ult (s2.getReg .x25) (s2.getMem (s2.getReg .x7) * s2.getReg .x15) = true ↔ r < cnt := by
          rw [bv_ult_iff, hs2pr .x25 (by simp), h25, hs2_val, bv_ofNat_toNat_of_lt hr64, bv_ofNat_toNat_of_lt hcnt64]
        by_cases hrc : r < cnt
        · have hs3pc : s3.pc = base + 0xf0#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmL2BodySym.res]
            rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval, Addr.eval]; exact hult.mpr hrc)]
            dsimp only [E.eval]; exact bv_reloc_off base 0xb4#64 0x103c#64 0xf0#64 (by decide)
          have hres : unrankExactFind w b k 2 rem_s r d = (d, r) := by
            rw [unrankExactFind, if_pos hd_lt, if_pos hds]; dsimp only
            rw [if_neg hdb, if_pos (by rwa [← hcnt_eq])]
          refine ⟨_, _, s3, (hblk0.trans hblkK).trans hblkB,
            by dsimp only [uwmL2ChkSym.res, uwmL2K2Sym.res, uwmL2BodySym.res]; omega, hs3pc,
            hs3pr.sgWeaken (by decide), hs3m, by rw [hres]; exact hd_lt, by rw [hres]; exact hds,
            by rw [hres, if_neg hdb], by rw [hres, if_neg hdb]; dsimp only; rw [← hcnt_eq]; exact hrc,
            by rw [hres]; exact (hs3pr .x14 (by simp)).trans h14,
            by rw [hres, if_neg hdb]; exact (hs3pr .x11 (by simp)).trans h11,
            by rw [hres]; exact (hs3pr .x25 (by simp)).trans h25⟩
        · have hs3pc : s3.pc = base + 0xc0#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmL2BodySym.res]
            rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval, Addr.eval]; exact Bool.eq_false_iff.mpr (mt hult.mp hrc))]
            dsimp only [E.eval]; exact bv_reloc_off base 0xb4#64 0x100c#64 0xc0#64 (by decide)
          have hblkSub := symRun_reloc uwmL2SubSym uwmIndepL2Sub (CodeAt.sub hcode 48 1 (by decide)) s3 hs3pc (by trivial)
          set s4 := uwmL2SubSym.res.st.toState s3 (uwmL2SubSym.res.pc.eval s3 + ((base + 0xc0#64) - 0x1000#64))
          have hs4pc : s4.pc = base + 0xc4#64 := by
            rw [SymState.toState_pc]; dsimp only [uwmL2SubSym.res, E.eval]
            exact bv_reloc_off base 0xc0#64 0x1004#64 0xc4#64 (by decide)
          have hs4pr3 : RegsPreserved [.x25] s3 s4 := regsPreserved_of_sym uwmPresL2Sub s3 _
          have hs4pr : RegsPreserved uwmLDClob s s4 := (hs3pr.sgWeaken (by decide)).sgComp (hs4pr3.sgWeaken (by decide))
          have hs4m : MemEqOutside [] s s4 := hs3m.trans (memEqOutside_of_sym_empty uwmMemL2Sub s3 _)
          have hs4_25 : s4.getReg .x25 = BitVec.ofNat 64 (r - cnt) := by
            rw [SymState.toState_getReg]; dsimp only [uwmL2SubSym.res, RegFile.get, E.eval, BinOp.eval]
            rw [hs3pr .x25 (by simp), h25, hs3_28, bv_ofNat_sub (by omega) hr64]
          obtain ⟨stN, cycN, t, hstN, hcycN, htpc, htpr, htm, h1, h2, h3, h4, ht14, ht11, ht25⟩ :=
            hdo_next s4 hrc hs4pc hs4pr hs4m hs4_25
              ((hs4pr3 .x11 (by simp)).trans ((hs3pr .x11 (by simp)).trans h11))
              ((hs4pr3 .x14 (by simp)).trans ((hs3pr .x14 (by simp)).trans h14))
              ((hs4pr3 .x6 (by simp)).trans (hs3pr .x6 (by simp))) ((hs4pr3 .x7 (by simp)).trans (hs3pr .x7 (by simp)))
          exact ⟨_, _, t, (((hblk0.trans hblkK).trans hblkB).trans hblkSub).trans hstN,
            by dsimp only [uwmL2ChkSym.res, uwmL2K2Sym.res, uwmL2BodySym.res, uwmL2SubSym.res]; omega,
            htpc, hs4pr.sgComp htpr, hs4m.trans htm, h1, h2, h3, h4, ht14, ht11, ht25⟩

/-! ### Section 4: Left-Half Outer Loop (`CODE_SG_uwm_L_c2`, `0x3928` → `0x2150`) -/

private theorem uwm_L_c2_loop {image : Image} {dpBase : Word}
    (hcodeL : CodeAt image SG_PC_uwm_L_c2 CODE_SG_uwm_L_c2)
    (w V l0 : Nat) (hw2 : 2 ≤ w) (hw66 : w ≤ 66) (hV : V ≤ 560) (hl0 : l0 ≤ 11)
    (hbaseLo : 0x10000 ≤ dpBase.toNat) (hbaseHi : dpBase.toNat ≤ 0x30000) (hbase8 : dpBase.toNat % 8 = 0) :
    ∀ (rem i rem_s rem_c r : Nat), i + rem = l0 → 0 < rem → rem_s ≤ V → rem_c ≤ 2 →
    r < dpCnt w (w - 2) rem rem_c rem_s →
    ∀ (s : MachineState),
      s.pc = SG_PC_uwm_L_c2 →
      Dp0TableAt s dpBase 11 w V →
      s.getReg .x19 = dpBase →
      s.getReg .x20 = BitVec.ofNat 64 l0 →
      s.getReg .x22 = BitVec.ofNat 64 (w - 2) →
      s.getReg .x27 = ADDR_WOTS_DIGS →
      s.getReg .x10 = BitVec.ofNat 64 rem_s →
      s.getReg .x11 = BitVec.ofNat 64 rem_c →
      s.getReg .x12 = BitVec.ofNat 64 i →
      s.getReg .x25 = BitVec.ofNat 64 r →
      ∃ st cyc t,
        Steps image s st cyc t ∧
        cyc ≤ 1000 * rem ∧
        t.pc = SG_PC_unrank_wots_mitm + 0x2a8#64 ∧
        RegsPreserved uwmLClob s t ∧
        MemEqOutside [(0x1260 + 8 * i, 0x1260 + 8 * l0)] s t ∧
        ∀ j < rem, t.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * (i + j))) =
          BitVec.ofNat 64 ((unrankExact w (w - 2) rem rem_c rem_s r).getD j 0) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set base := SG_PC_uwm_L_c2
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ h; omega
  | succ k ih =>
    intro i rem_s rem_c r hir _ hsV hc2 hr s hpc hdp h19 h20 h22 h27 h10 h11 h12 h25
    -- 1. Header (`0..8`)
    have hblkHd := symRun_reloc uwmLHdSym uwmIndepLHd (CodeAt.sub hcodeL 0 9 (by decide)) s (by rw [hpc]; simp) (by trivial)
    set s1 := uwmLHdSym.res.st.toState s (uwmLHdSym.res.pc.eval s + ((base + 0#64) - 0x1000#64))
    have hs1m : MemEqOutside [] s s1 := memEqOutside_of_sym_empty uwmMemLHd s _
    have hs1pr : RegsPreserved [.x5, .x6, .x13, .x14] s s1 := regsPreserved_of_sym uwmPresLHd s _
    have hk_eq : BitVec.ofNat 64 l0 - BitVec.ofNat 64 i + (0xffffffffffffffff#64 : Word) = BitVec.ofNat 64 k := by
      rw [bv_ofNat_sub (by omega) (by omega), show (0xffffffffffffffff#64 : Word) = -BitVec.ofNat 64 1 from rfl,
        ← BitVec.sub_eq_add_neg, bv_ofNat_sub (by omega) (by omega)]; congr 1; omega
    have hs1_13 : s1.getReg .x13 = BitVec.ofNat 64 k := by
      rw [SymState.toState_getReg]; dsimp only [uwmLHdSym.res, RegFile.get, E.eval, BinOp.eval]; rw [h20, h12]; exact hk_eq
    have hk_sh13 : BitVec.ofNat 64 k <<< 13 = BitVec.ofNat 64 (8192 * k) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; ring
    have hs_sh3 : BitVec.ofNat 64 rem_s <<< 3 = BitVec.ofNat 64 (8 * rem_s) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; ring
    have hb_sh3 : BitVec.ofNat 64 (w - 2) <<< 3 = BitVec.ofNat 64 (8 * (w - 2)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; ring
    have hs1_5 : s1.getReg .x5 = dpBase + BitVec.ofNat 64 (8192 * k + 512 + 8 * (rem_s - 0)) := by
      rw [SymState.toState_getReg]; dsimp only [uwmLHdSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [sh_13, sh_3, h19, h20, h12, h10, hk_eq, hk_sh13, hs_sh3, Nat.sub_zero,
        show (512#64 : Word) = BitVec.ofNat 64 512 from rfl, BitVec.add_assoc, bv_ofNat_add, BitVec.add_assoc, bv_ofNat_add]
      apply congrArg (dpBase + ·); apply congrArg (BitVec.ofNat 64); omega
    have hs1_14 : s1.getReg .x14 = BitVec.ofNat 64 0 := by rw [SymState.toState_getReg]; rfl
    have hr_seg : r < dpExactSeg w (w - 2) k rem_c rem_s 0 w := by rw [segExact_full]; exact hr
    -- 2. Dispatch rem_c ∈ {0, 1, 2} -> land at base + 0xf0 with res, nc
    set res := unrankExactFind w (w - 2) k rem_c rem_s r 0
    set nc := if res.1 = w - 2 then rem_c - 1 else rem_c
    have hdisp : ∃ stD cycD s2,
        Steps image s1 stD cycD s2 ∧ cycD ≤ 970 ∧ s2.pc = base + 0xf0#64 ∧
        RegsPreserved uwmLDispClob s1 s2 ∧ MemEqOutside [] s1 s2 ∧
        res.1 < w ∧ res.1 ≤ rem_s ∧ nc ≤ 2 ∧ res.2 < dpCnt w (w - 2) k nc (rem_s - res.1) ∧
        s2.getReg .x14 = BitVec.ofNat 64 res.1 ∧ s2.getReg .x11 = BitVec.ofNat 64 nc ∧
        s2.getReg .x25 = BitVec.ofNat 64 res.2 := by
      have hcases : rem_c = 0 ∨ rem_c = 1 ∨ rem_c = 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · -- rem_c = 0
        have hs1pc : s1.pc = base + 0x24#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmLHdSym.res]
          rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [h11]; decide)]
          dsimp only [E.eval]; rw [BitVec.add_zero]; exact bv_reloc_pc0 base 0x24#64
        obtain ⟨stD, cycD, s2, hstD, hcycD, hs2pc, hs2pr, hs2m, h1, h2, h4, ht14, ht11, ht25⟩ :=
          uwm_L0_d_loop hcodeL w V k rem_s hw2 hw66 hV (by omega) hsV hbaseLo hbaseHi hbase8
            w 0 r (Nat.zero_add w) hr_seg s1 hs1pc (hdp.of_memEqOutside hs1m le_rfl (by omega) (by omega) (by simp))
            ((hs1pr .x22 (by simp)).trans h22) ((hs1pr .x11 (by simp)).trans h11) hs1_14
            ((hs1pr .x25 (by simp)).trans h25) hs1_5
        exact ⟨stD, cycD, s2, hstD, by omega, hs2pc, hs2pr.sgWeaken (by decide), hs2m,
          h1, h2, by dsimp only [nc]; split_ifs <;> omega, by simpa [nc, res] using h4, ht14, by simpa [nc, res] using ht11, ht25⟩
      · -- rem_c = 1 -> uwmLCpos (`16..21`) -> uwmL1Init (`22..23`) -> uwm_L1_d_loop
        have hs1pc : s1.pc = base + 0x40#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmLHdSym.res]
          rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [h11]; decide)]
          dsimp only [E.eval]; rw [BitVec.add_zero]; exact bv_reloc_pc0 base 0x40#64
        have hblkCp := symRun_reloc uwmLCposSym uwmIndepLCpos (CodeAt.sub hcodeL 16 6 (by decide)) s1 hs1pc (by trivial)
        set s1a := uwmLCposSym.res.st.toState s1 (uwmLCposSym.res.pc.eval s1 + ((base + 0x40#64) - 0x1000#64))
        have hs1am : MemEqOutside [] s1 s1a := memEqOutside_of_sym_empty uwmMemLCpos s1 _
        have hs1apr : RegsPreserved [.x6, .x30, .x31] s1 s1a := regsPreserved_of_sym uwmPresLCpos s1 _
        have hs1apc : s1a.pc = base + 0x58#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmLCposSym.res]
          rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs1pr .x11 (by simp), h11]; decide)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x40#64 0x1018#64 0x58#64 (by decide)
        have hs1a_6 : 0 < k → s1a.getReg .x6 = dpBase + BitVec.ofNat 64 (8192 * (k - 1) + 512 + 8 * (rem_s - 0)) - BitVec.ofNat 64 (8 * (w - 2)) := by
          intro hk0; rw [SymState.toState_getReg]; dsimp only [uwmLCposSym.res, RegFile.get, E.eval, BinOp.eval]
          rw [sh_3, hs1_5, hs1pr .x22 (by simp), h22, hb_sh3,
            show (0x2000#64 : Word) = BitVec.ofNat 64 8192 from rfl,
            BitVec.add_comm (BitVec.ofNat 64 (8 * (w - 2))),
            sub_add_eq_sub_sub, add_sub_assoc, bv_ofNat_sub (by omega) (by omega)]
          apply congrArg (· - BitVec.ofNat 64 (8 * (w - 2))); apply congrArg (dpBase + ·); apply congrArg (BitVec.ofNat 64); omega
        have hblkI1 := symRun_reloc uwmL1InitSym uwmIndepL1Init (CodeAt.sub hcodeL 22 2 (by decide)) s1a hs1apc (by trivial)
        set s1b := uwmL1InitSym.res.st.toState s1a (uwmL1InitSym.res.pc.eval s1a + ((base + 0x58#64) - 0x1000#64))
        have hs1bm : MemEqOutside [] s1a s1b := memEqOutside_of_sym_empty uwmMemL1Init s1a _
        have hs1bpr : RegsPreserved [.x15] s1a s1b := regsPreserved_of_sym uwmPresL1Init s1a _
        have hs1bpc : s1b.pc = base + 0x60#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmL1InitSym.res]
          by_cases hcond : (s1a.getReg .x13 != 0#64) = true
          · rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; exact hcond)]
            dsimp only [E.eval]; exact bv_reloc_off base 0x58#64 0x1008#64 0x60#64 (by decide)
          · rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; exact Bool.eq_false_iff.mpr hcond)]
            dsimp only [E.eval]; exact bv_reloc_off base 0x58#64 0x1008#64 0x60#64 (by decide)
        have hs1b_15 : s1b.getReg .x15 = BitVec.ofNat 64 k := by
          rw [SymState.toState_getReg]; dsimp only [uwmL1InitSym.res, RegFile.get, E.eval]
          exact (hs1apr .x13 (by simp)).trans hs1_13
        obtain ⟨stD, cycD, s2, hstD, hcycD, hs2pc, hs2pr, hs2m, h1, h2, h3, h4, ht14, ht11, ht25⟩ :=
          uwm_L1_d_loop hcodeL w V k rem_s hw2 hw66 hV (by omega) hsV hbaseLo hbaseHi hbase8
            w 0 r (Nat.zero_add w) hr_seg s1b hs1bpc
            (hdp.of_memEqOutside ((hs1m.trans hs1am).trans hs1bm) le_rfl (by omega) (by omega) (by simp))
            ((hs1bpr .x22 (by simp)).trans ((hs1apr .x22 (by simp)).trans ((hs1pr .x22 (by simp)).trans h22)))
            ((hs1bpr .x13 (by simp)).trans ((hs1apr .x13 (by simp)).trans hs1_13))
            hs1b_15
            ((hs1bpr .x11 (by simp)).trans ((hs1apr .x11 (by simp)).trans ((hs1pr .x11 (by simp)).trans h11)))
            ((hs1bpr .x14 (by simp)).trans ((hs1apr .x14 (by simp)).trans hs1_14))
            ((hs1bpr .x25 (by simp)).trans ((hs1apr .x25 (by simp)).trans ((hs1pr .x25 (by simp)).trans h25)))
            ((hs1bpr .x5 (by simp)).trans ((hs1apr .x5 (by simp)).trans hs1_5))
            (fun hk0 => (hs1bpr .x6 (by simp)).trans (hs1a_6 hk0))
        exact ⟨_, _, s2, (hblkCp.trans hblkI1).trans hstD,
          by dsimp only [uwmLCposSym.res, uwmL1InitSym.res]; omega, hs2pc,
          ((hs1apr.sgWeaken (by decide)).sgComp (hs1bpr.sgWeaken (by decide))).sgComp (hs2pr.sgWeaken (by decide)),
          (hs1am.trans hs1bm).trans hs2m, h1, h2, by dsimp only [nc]; split_ifs <;> omega, by simpa [nc, res] using h4, ht14, by simpa [nc, res] using ht11, ht25⟩
      · -- rem_c = 2 -> uwmLCpos (`16..21`) -> uwmL2Init (`38..42`) -> uwm_L2_d_loop
        have hs1pc : s1.pc = base + 0x40#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmLHdSym.res]
          rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [h11]; decide)]
          dsimp only [E.eval]; rw [BitVec.add_zero]; exact bv_reloc_pc0 base 0x40#64
        have hblkCp := symRun_reloc uwmLCposSym uwmIndepLCpos (CodeAt.sub hcodeL 16 6 (by decide)) s1 hs1pc (by trivial)
        set s1a := uwmLCposSym.res.st.toState s1 (uwmLCposSym.res.pc.eval s1 + ((base + 0x40#64) - 0x1000#64))
        have hs1am : MemEqOutside [] s1 s1a := memEqOutside_of_sym_empty uwmMemLCpos s1 _
        have hs1apr : RegsPreserved [.x6, .x30, .x31] s1 s1a := regsPreserved_of_sym uwmPresLCpos s1 _
        have hs1apc : s1a.pc = base + 0x98#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmLCposSym.res]
          rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs1pr .x11 (by simp), h11]; decide)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x40#64 0x1058#64 0x98#64 (by decide)
        have hs1a_30 : s1a.getReg .x30 = BitVec.ofNat 64 (8192 + 8 * (w - 2)) := by
          rw [SymState.toState_getReg]; dsimp only [uwmLCposSym.res, RegFile.get, E.eval, BinOp.eval]
          rw [sh_3, hs1pr .x22 (by simp), h22, hb_sh3, BitVec.add_comm, show (0x2000#64 : Word) = BitVec.ofNat 64 8192 from rfl, bv_ofNat_add]
        have hs1a_6 : 0 < k → s1a.getReg .x6 = dpBase + BitVec.ofNat 64 (8192 * (k - 1) + 512 + 8 * (rem_s - 0)) - BitVec.ofNat 64 (8 * (w - 2)) := by
          intro hk0; rw [SymState.toState_getReg]; dsimp only [uwmLCposSym.res, RegFile.get, E.eval, BinOp.eval]
          rw [sh_3, hs1_5, hs1pr .x22 (by simp), h22, hb_sh3,
            show (0x2000#64 : Word) = BitVec.ofNat 64 8192 from rfl,
            BitVec.add_comm (BitVec.ofNat 64 (8 * (w - 2))),
            sub_add_eq_sub_sub, add_sub_assoc, bv_ofNat_sub (by omega) (by omega)]
          apply congrArg (· - BitVec.ofNat 64 (8 * (w - 2))); apply congrArg (dpBase + ·); apply congrArg (BitVec.ofNat 64); omega
        have hblkI2 := symRun_reloc uwmL2InitSym uwmIndepL2Init (CodeAt.sub hcodeL 38 5 (by decide)) s1a hs1apc (by trivial)
        set s1b := uwmL2InitSym.res.st.toState s1a (uwmL2InitSym.res.pc.eval s1a + ((base + 0x98#64) - 0x1000#64))
        have hs1bm : MemEqOutside [] s1a s1b := memEqOutside_of_sym_empty uwmMemL2Init s1a _
        have hs1bpr : RegsPreserved [.x7, .x15, .x31] s1a s1b := regsPreserved_of_sym uwmPresL2Init s1a _
        have hs1bpc : s1b.pc = base + 0xac#64 := by
          rw [SymState.toState_pc]; dsimp only [uwmL2InitSym.res, E.eval]
          exact bv_reloc_off base 0x98#64 0x1014#64 0xac#64 (by decide)
        have hs1b_15 : s1b.getReg .x15 = BitVec.ofNat 64 (k * (k - 1) / 2) := by
          rw [SymState.toState_getReg]; dsimp only [uwmL2InitSym.res, RegFile.get, E.eval, BinOp.eval]
          rw [sh_1, hs1apr .x13 (by simp), hs1_13]; exact bv_choose2 (by omega)
        have hs1b_31 : s1b.getReg .x31 = 2#64 := by rw [SymState.toState_getReg]; rfl
        have hs1b_7 : 2 ≤ k → s1b.getReg .x7 = dpBase + BitVec.ofNat 64 (8192 * (k - 2) + 512 + 8 * (rem_s - 0)) - BitVec.ofNat 64 (16 * (w - 2)) := by
          intro hk2; rw [SymState.toState_getReg]; dsimp only [uwmL2InitSym.res, RegFile.get, E.eval, BinOp.eval]
          rw [hs1a_6 (by omega), hs1a_30, sub_sub, bv_ofNat_add, add_sub_assoc]
          have hsub : BitVec.ofNat 64 (8192 * (k - 1) + 512 + 8 * (rem_s - 0)) - BitVec.ofNat 64 (8 * (w - 2) + (8192 + 8 * (w - 2))) =
              BitVec.ofNat 64 (8192 * (k - 2) + 512 + 8 * (rem_s - 0)) - BitVec.ofNat 64 (16 * (w - 2)) := by
            have h1 : BitVec.ofNat 64 (8192 * (k - 2) + 512 + 8 * (rem_s - 0)) + BitVec.ofNat 64 8192 =
                BitVec.ofNat 64 (8192 * (k - 1) + 512 + 8 * (rem_s - 0)) := by rw [bv_ofNat_add]; congr 1; omega
            have h2 : BitVec.ofNat 64 (8 * (w - 2) + (8192 + 8 * (w - 2))) =
                BitVec.ofNat 64 8192 + BitVec.ofNat 64 (16 * (w - 2)) := by rw [bv_ofNat_add]; congr 1; omega
            rw [← h1, h2]; abel
          rw [hsub, ← add_sub_assoc]
        obtain ⟨stD, cycD, s2, hstD, hcycD, hs2pc, hs2pr, hs2m, h1, h2, h3, h4, ht14, ht11, ht25⟩ :=
          uwm_L2_d_loop hcodeL w V k rem_s hw2 hw66 hV (by omega) hsV hbaseLo hbaseHi hbase8
            w 0 r (Nat.zero_add w) hr_seg s1b hs1bpc
            (hdp.of_memEqOutside ((hs1m.trans hs1am).trans hs1bm) le_rfl (by omega) (by omega) (by simp))
            ((hs1bpr .x22 (by simp)).trans ((hs1apr .x22 (by simp)).trans ((hs1pr .x22 (by simp)).trans h22)))
            ((hs1bpr .x13 (by simp)).trans ((hs1apr .x13 (by simp)).trans hs1_13))
            hs1b_15 hs1b_31
            ((hs1bpr .x11 (by simp)).trans ((hs1apr .x11 (by simp)).trans ((hs1pr .x11 (by simp)).trans h11)))
            ((hs1bpr .x14 (by simp)).trans ((hs1apr .x14 (by simp)).trans hs1_14))
            ((hs1bpr .x25 (by simp)).trans ((hs1apr .x25 (by simp)).trans ((hs1pr .x25 (by simp)).trans h25)))
            (fun hk0 => (hs1bpr .x6 (by simp)).trans (hs1a_6 hk0)) hs1b_7
        exact ⟨_, _, s2, (hblkCp.trans hblkI2).trans hstD,
          by dsimp only [uwmLCposSym.res, uwmL2InitSym.res]; omega, hs2pc,
          ((hs1apr.sgWeaken (by decide)).sgComp (hs1bpr.sgWeaken (by decide))).sgComp (hs2pr.sgWeaken (by decide)),
          (hs1am.trans hs1bm).trans hs2m, h1, h2, h3, by simpa [nc, res] using h4, ht14, by simpa [nc, res] using ht11, ht25⟩
    obtain ⟨stD, cycD, s2, hstD, hcycD, hs2pc, hs2pr1, hs2m1, hd_w, hd_s, hnc2, hr2, hs2_14, hs2_11, hs2_25⟩ := hdisp
    have hpr_s_2 : RegsPreserved uwmLClob s s2 := (hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))
    have hm_s_2 : MemEqOutside [] s s2 := hs1m.trans hs2m1
    have hs2_10 : s2.getReg .x10 = BitVec.ofNat 64 rem_s :=
      (hs2pr1 .x10 (by simp [uwmLDispClob])).trans ((hs1pr .x10 (by simp)).trans h10)
    have hs2_12 : s2.getReg .x12 = BitVec.ofNat 64 i :=
      (hs2pr1 .x12 (by simp [uwmLDispClob])).trans ((hs1pr .x12 (by simp)).trans h12)
    have hs2_20 : s2.getReg .x20 = BitVec.ofNat 64 l0 := (hpr_s_2 .x20 (by simp [uwmLClob])).trans h20
    have hs2_27 : s2.getReg .x27 = ADDR_WOTS_DIGS := (hpr_s_2 .x27 (by simp [uwmLClob])).trans h27
    -- 3. Pick (`60..65`)
    have hi_sh3 : BitVec.ofNat 64 i <<< 3 = BitVec.ofNat 64 (8 * i) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; ring
    have haddr_nat : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1260 + 8 * i := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_WOTS_DIGS]; omega
    have hblkPk := symRun_reloc uwmLPickSym uwmIndepLPick (CodeAt.sub hcodeL 60 6 (by decide)) s2 hs2pc
      (by dsimp only [Result.obligs, Oblig.all, uwmLPickSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [sh_3, hs2_12, hs2_27, hi_sh3, BitVec.add_zero]
          exact accessValid_of_align8 (by rw [haddr_nat]; omega) (by rw [haddr_nat]; omega))
    set s3 := uwmLPickSym.res.st.toState s2 (uwmLPickSym.res.pc.eval s2 + ((base + 0xf0#64) - 0x1000#64))
    have hs3pr2 : RegsPreserved [.x10, .x12, .x29] s2 s3 := regsPreserved_of_sym uwmPresLPick s2 _
    have hs3pr : RegsPreserved uwmLClob s s3 := hpr_s_2.sgComp (hs3pr2.sgWeaken (by decide))
    have hs3m2 : MemEqOutside [(0x1260 + 8 * i, 0x1260 + 8 * i + 8)] s2 s3 := by
      apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [uwmLPickSym.res] at hkv
      simp only [List.mem_singleton] at hkv; subst hkv
      dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sh_3, hs2_12, hs2_27, hi_sh3, BitVec.add_zero]
      intro heq; subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;> (rw [haddr_nat] at h; omega)
    have hs3_get : s3.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 res.1 := by
      rw [SymState.toState_getMem]; dsimp only [uwmLPickSym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sh_3, hs2_12, hs2_27, hi_sh3, BitVec.add_zero])]
      dsimp only [E.eval]; exact hs2_14
    have h12_next : s2.getReg .x12 + 1#64 = BitVec.ofNat 64 (i + 1) := by
      rw [hs2_12, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
    have hult_loop : BitVec.ult (s2.getReg .x12 + 1#64) (s2.getReg .x20) = true ↔ i + 1 < l0 := by
      rw [bv_ult_iff, h12_next, hs2_20, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    cases k with
    | zero =>
      have hs3pc : s3.pc = base + 0x108#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmLPickSym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; exact Bool.eq_false_iff.mpr (mt hult_loop.mp (by omega)))]
        dsimp only [E.eval]; exact bv_reloc_off base 0xf0#64 0x1018#64 0x108#64 (by decide)
      have hblkEx := symRun_reloc uwmLExitSym uwmIndepLExit (CodeAt.sub hcodeL 66 1 (by decide)) s3 hs3pc (by trivial)
      set t := uwmLExitSym.res.st.toState s3 (uwmLExitSym.res.pc.eval s3 + ((base + 0x108#64) - 0x1000#64))
      have htpc : t.pc = SG_PC_unrank_wots_mitm + 0x2a8#64 := by
        rw [SymState.toState_pc]; dsimp only [uwmLExitSym.res, E.eval]; decide
      have htm3 : MemEqOutside [] s3 t := memEqOutside_of_sym_empty uwmMemLExit s3 _
      have hm_zero : MemEqOutside [(0x1260 + 8 * i, 0x1260 + 8 * l0)] s t :=
        ((sgMemEq_nil_weaken hm_s_2).trans (hs3m2.sgWeaken (by
          intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩))).trans (sgMemEq_nil_weaken htm3)
      refine ⟨_, _, t, ((hblkHd.trans hstD).trans hblkPk).trans hblkEx,
        by dsimp only [uwmLHdSym.res, uwmLPickSym.res, uwmLExitSym.res]; omega, htpc,
        hs3pr.sgComp ((regsPreserved_of_sym uwmPresLExit s3 _).sgWeaken (by simp)), hm_zero, ?_⟩
      intro j hj; have hj0 : j = 0 := by omega
      subst hj0; rw [htm3 _ (by simp)]; simpa [unrankExact, res] using hs3_get
    | succ k' =>
      have hs3pc : s3.pc = base := by
        rw [SymState.toState_pc]; dsimp only [uwmLPickSym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; exact hult_loop.mpr (by omega))]
        dsimp only [E.eval]; exact bv_reloc_off base 0xf0#64 0xf10#64 0#64 (by decide)
      have hs3_10 : s3.getReg .x10 = BitVec.ofNat 64 (rem_s - res.1) := by
        rw [SymState.toState_getReg]; dsimp only [uwmLPickSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hs2_10, hs2_14, bv_ofNat_sub hd_s (by omega)]
      have hs3_12 : s3.getReg .x12 = BitVec.ofNat 64 (i + 1) := by
        rw [SymState.toState_getReg]; dsimp only [uwmLPickSym.res, RegFile.get, E.eval, BinOp.eval]; exact h12_next
      have hs3_dp : Dp0TableAt s3 dpBase 11 w V :=
        (hdp.of_memEqOutside hm_s_2 le_rfl (by omega) (by omega) (by simp)).of_memEqOutside hs3m2 le_rfl (by omega) (by omega)
          (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; right; omega)
      obtain ⟨stR, cycR, t, hstR, hcycR, htpc, htpr, htm, htget⟩ :=
        ih (i + 1) (rem_s - res.1) nc res.2 (by omega) (by omega) (by omega) hnc2 hr2 s3 hs3pc hs3_dp
          ((hs3pr .x19 (by simp [uwmLClob])).trans h19) ((hs3pr .x20 (by simp [uwmLClob])).trans h20)
          ((hs3pr .x22 (by simp [uwmLClob])).trans h22) ((hs3pr .x27 (by simp [uwmLClob])).trans h27)
          hs3_10 ((hs3pr2 .x11 (by simp)).trans hs2_11) hs3_12 ((hs3pr2 .x25 (by simp)).trans hs2_25)
      have hm_all : MemEqOutside [(0x1260 + 8 * i, 0x1260 + 8 * l0)] s t := by
        have h1 : MemEqOutside [(0x1260 + 8 * i, 0x1260 + 8 * l0)] s s3 :=
          (sgMemEq_nil_weaken hm_s_2).trans (hs3m2.sgWeaken (by
            intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
            exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩))
        have h2 : MemEqOutside [(0x1260 + 8 * i, 0x1260 + 8 * l0)] s3 t :=
          htm.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
                           exact ⟨_, List.mem_cons_self .., by omega, le_rfl⟩)
        exact h1.trans h2
      refine ⟨_, _, t, ((hblkHd.trans hstD).trans hblkPk).trans hstR,
        by dsimp only [uwmLHdSym.res, uwmLPickSym.res]; omega, htpc, hs3pr.sgComp htpr, hm_all, ?_⟩
      intro j hj
      cases j with
      | zero =>
        have hpres := htm (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i)) (by
          intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; rw [haddr_nat]; omega)
        simpa [unrankExact, res] using hpres.trans hs3_get
      | succ j' =>
        have hrec := htget j' (by omega)
        rw [show i + (j' + 1) = (i + 1) + j' by omega, hrec]
        simp [unrankExact, res, nc]

/-- Entry wrapper from `SG_PC_unrank_wots_mitm + 0x210` (idx 132 `jal zero, SG_PC_uwm_L_c2`)
    through `CODE_SG_uwm_L_c2` to `SG_PC_unrank_wots_mitm + 0x2a8`. -/
theorem uwm_L_loop {image : Image} {dpBase : Word}
    (hcode : CodeAt image SG_PC_unrank_wots_mitm CODE_SG_unrank_wots_mitm)
    (hcodeL : CodeAt image SG_PC_uwm_L_c2 CODE_SG_uwm_L_c2)
    (w V l0 rem_s rem_c r : Nat) (hw2 : 2 ≤ w) (hw66 : w ≤ 66) (hV : V ≤ 560)
    (hl0_pos : 0 < l0) (hl0 : l0 ≤ 11) (hsV : rem_s ≤ V) (hc2 : rem_c ≤ 2)
    (hr : r < dpCnt w (w - 2) l0 rem_c rem_s)
    (hbaseLo : 0x10000 ≤ dpBase.toNat) (hbaseHi : dpBase.toNat ≤ 0x30000) (hbase8 : dpBase.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = SG_PC_unrank_wots_mitm + 0x210#64)
    (hdp : Dp0TableAt s dpBase 11 w V)
    (h19 : s.getReg .x19 = dpBase)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 l0)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 (w - 2))
    (h27 : s.getReg .x27 = ADDR_WOTS_DIGS)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 rem_s)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 rem_c)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 0)
    (h25 : s.getReg .x25 = BitVec.ofNat 64 r) :
    ∃ st cyc t,
      Steps image s st cyc t ∧
      cyc ≤ 1000 * l0 + 1 ∧
      t.pc = SG_PC_unrank_wots_mitm + 0x2a8#64 ∧
      RegsPreserved uwmLClob s t ∧
      MemEqOutside [(0x1260, 0x1260 + 8 * l0)] s t ∧
      ∀ j < l0, t.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * j)) =
        BitVec.ofNat 64 ((unrankExact w (w - 2) l0 rem_c rem_s r).getD j 0) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hfJ : fetch image s = some (.base (.JAL .x0 0x001870#21)) := by
    rw [CodeAt.fetch_at hcode 132 0x0710106f#32 rfl s hpc]; rfl
  have hsJ0 : ordinaryStep s (.base (.JAL .x0 0x001870#21)) = some (s.setPC (s.pc + signExtend21 0x001870#21)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg]
  have hstJ : Steps image s 1 1 (s.setPC (s.pc + signExtend21 0x001870#21)) :=
    Steps.step hfJ hsJ0 (Steps.refl _)
  set s1 := s.setPC (s.pc + signExtend21 0x001870#21)
  have hs1pc : s1.pc = SG_PC_uwm_L_c2 := by
    change s.pc + signExtend21 0x001870#21 = SG_PC_uwm_L_c2; rw [hpc]; decide
  obtain ⟨st, cyc, t, hst, hcyc, htpc, htpr, htm, htget⟩ :=
    uwm_L_c2_loop hcodeL w V l0 hw2 hw66 hV hl0 hbaseLo hbaseHi hbase8
      l0 0 rem_s rem_c r (Nat.zero_add l0) hl0_pos hsV hc2 hr s1 hs1pc
      (hdp.of_memEqOutside (ranges := []) (fun _ _ => MachineState.getMem_setPC) le_rfl (by omega) (by omega) (by simp))
      (MachineState.getReg_setPC.trans h19) (MachineState.getReg_setPC.trans h20)
      (MachineState.getReg_setPC.trans h22) (MachineState.getReg_setPC.trans h27)
      (MachineState.getReg_setPC.trans h10) (MachineState.getReg_setPC.trans h11)
      (MachineState.getReg_setPC.trans h12) (MachineState.getReg_setPC.trans h25)
  refine ⟨_, _, t, hstJ.trans hst, by omega, htpc,
    fun r hr => (htpr r hr).trans MachineState.getReg_setPC,
    fun a ha => (htm a (by simpa only [Nat.mul_zero, Nat.add_zero] using ha)).trans MachineState.getMem_setPC,
    fun j hj => by simpa only [Nat.zero_add] using htget j hj⟩

end ShrincsGolfCandidate.M167_2832.Machine.SgWotsUnrankL
