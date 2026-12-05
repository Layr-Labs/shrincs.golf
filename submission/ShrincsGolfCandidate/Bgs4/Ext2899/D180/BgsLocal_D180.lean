import ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocalCert1
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocalCert2

/-!
# Exact local owner-tree coverage table for V5 (`L = 5, c = [4,5,6,6,5,9], E = 12, N' = 1120`)

Exact inclusion–exclusion numerators `ieLocalSum m v` over the kept code (`BGS_NK = 1120`
of `3962` codewords) for all `1 ≤ v ≤ min(m, 3)`, `m ≤ 10`, and the one-sided `2^160` fixed-point
upper-bound table `fUb160`.
No `sorry`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal

open ShrincsGolfCandidate.Bgs4.Ext2899.D180 ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook
open scoped BigOperators

/-- Exact numerators, indexed like `PAIRS`. -/
def exactNum : List Int := [1120, 595874109, 76801736, 57756997811323, 6137398178353, 262025404084, 3415517350687956321, 311280154155370535, 14364158009401149, 166152032465443891803955, 13532294632004321664349, 624538923806296130503, 7333896487702290294962964609, 548017907619851762006721695, 24888438948320383800466029, 305793360640196814547332230302243, 21344232779761625776948617095533, 951218217333371352795811675735, 12285075800321982315617923314080749521, 811321646681785242072570577199520575, 35509780503160484809430073609696909, 480841776367518069358517119319625632119795, 30331457009867762478426250670303611408909, 1306030687580716383541742804508887473303, 18461777885988496560739092912495158637653987169, 1120371723909952623302110001165846698447289855, 47545458420543882965538950447983530914867949]

theorem ieLocalSum_eq_exactNum (i : Nat) (hi : i < 27) :
    ieLocalSum (PAIRS.getD i (0, 0)).1 (PAIRS.getD i (0, 0)).2 = exactNum.getD i 0 := by
  rw [ieLocalSum_eq_gSum _ _ (PAIRS_valid i hi).1, gSum_eq_specSum tbLit_valid, specSum_top_split]
  have hS : ∀ c0 c1, specSum (mkPQ tbLit) 4 2 (stepA (mkPQ tbLit) 1 c1 (stepA (mkPQ tbLit) 0 c0 tbLit.ones))
      (stepE (mkPQ tbLit) 1 c1 (stepE (mkPQ tbLit) 0 c0 tbLit.ones))
      (stepD 1 c1 (stepA (mkPQ tbLit) 0 c0 tbLit.ones) (stepD 0 c0 tbLit.ones 0)) (stepS c1 (stepS c0 1))
      (PAIRS.getD i (0, 0)).1 (PAIRS.getD i (0, 0)).2 =
      (dfsL pqLit 3 2 (stepA pqLit 1 c1 (stepA pqLit 0 c0 tbLit.ones)) (stepE pqLit 1 c1 (stepE pqLit 0 c0 tbLit.ones))
        (stepD 1 c1 (stepA pqLit 0 c0 tbLit.ones) (stepD 0 c0 tbLit.ones 0)) (stepS c1 (stepS c0 1))).getD i 0 := by
    intro c0 c1; exact (dfsL_getD pqLit 3 2 rfl _ _ _ _ i hi).symm
  simp only [hS]
  rw [show bgsCap 0 + 1 = 5 from rfl, show bgsCap 1 + 1 = 6 from rfl]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [slice_0_0, slice_0_1, slice_0_2, slice_0_3, slice_0_4, slice_0_5, slice_1_0, slice_1_1, slice_1_2, slice_1_3, slice_1_4, slice_1_5, slice_2_0, slice_2_1, slice_2_2, slice_2_3, slice_2_4, slice_2_5, slice_3_0, slice_3_1, slice_3_2, slice_3_3, slice_3_4, slice_3_5, slice_4_0, slice_4_1, slice_4_2, slice_4_3, slice_4_4, slice_4_5]
  interval_cases i <;> rfl

def SCALE_160 : Nat := 2 ^ 160

/-- One-sided `2^160` fixed-point upper bounds `f[m][v] ≤ fUb160 m v / 2^160`
    (`1 ≤ v ≤ min(m, 3)`, `m ≤ 10`; clamped to `2^160` elsewhere). -/
def fUb160 : Nat → Nat → Nat
  | 1, 1 => 1304912176188306176967575743496681267549939771
  | 2, 1 => 19995766651308888439653722588002424877548731016
  | 2, 2 => 79894388120854414294190874371839789211189286569
  | 3, 1 => 55822391538316071993124171498364588535374957412
  | 3, 2 => 183886489443076483993426480119084077456616749572
  | 3, 3 => 243372002166568485285681720312780899976885851104
  | 4, 1 => 95078124710063712187975813903758195199982511237
  | 4, 2 => 268619315497934485451731062014847776740393787826
  | 4, 3 => 384262207086198563417672059078966616511805890515
  | 5, 1 => 133214056457483751759226182077766641095539796198
  | 5, 2 => 336339236210929550630639699968736766445047733359
  | 5, 3 => 481201855280820860740960658430674488268461344768
  | 6, 1 => 169355558074248094796259180786544304843565446253
  | 6, 2 => 392302542147045092614477493285380835037209084559
  | 6, 3 => 552313582723992171919177271189233124151304959382
  | 7, 1 => 203382234122878776242308216163887210306468325428
  | 7, 2 => 440075513471753735956769854294230564120402270547
  | 7, 3 => 607978901927140867293573176696830041741120934054
  | 8, 1 => 235333137989781817972268314495740095338252983009
  | 8, 2 => 481792463979536879104695704594173840129261163112
  | 8, 3 => 653697194118761838222898332613843203954425449200
  | 9, 1 => 265294179498734481201796557889471440070136965359
  | 9, 2 => 518776739612563059176537746516565732280623136929
  | 9, 3 => 692472128629240179687812041305147296994528603359
  | 10, 1 => 293372454247705113267571760911357099044320498663
  | 10, 2 => 551911757070924409187366295660109420262307416146
  | 10, 3 => 726069575897074496530929727815659078494893079533
  | _, _ => SCALE_160

private theorem exactNum_le_fUb160 (i : Nat) (hi : i < 27) :
    exactNum.getD i 0 * (SCALE_160 : Int) ≤
      (fUb160 (PAIRS.getD i (0, 0)).1 (PAIRS.getD i (0, 0)).2 : Int) *
        ((BGS_NK : Int) ^ ((PAIRS.getD i (0, 0)).1 + 1) * 31 ^ ((PAIRS.getD i (0, 0)).1 - (PAIRS.getD i (0, 0)).2)) := by
  interval_cases i <;> decide +kernel

private theorem pairs_index (m v : Nat) (hm : 1 ≤ m) (hm8 : m ≤ 10) (hv : 1 ≤ v) (hv3 : v ≤ 3) (hvm : v ≤ m) :
    ∃ i, i < 27 ∧ PAIRS.getD i (0, 0) = (m, v) := by
  refine ⟨if m = 1 then 0 else if m = 2 then v else 3 * (m - 3) + 2 + v, ?_, ?_⟩ <;>
    interval_cases m <;> interval_cases v <;> first | omega | decide

theorem ieLocalSum_div_le_fUb160 (m v : Nat)
    (hm : 1 ≤ m) (hm8 : m ≤ 10) (hv : 1 ≤ v) (hv3 : v ≤ 3) (hvm : v ≤ m) :
    (ieLocalSum m v : ℚ) / ((BGS_NK : ℚ) ^ (m + 1) * (31 : ℚ) ^ (m - v)) ≤
      (fUb160 m v : ℚ) / (SCALE_160 : ℚ) := by
  obtain ⟨i, hi, hpi⟩ := pairs_index m v hm hm8 hv hv3 hvm
  have he := ieLocalSum_eq_exactNum i hi
  have hb := exactNum_le_fUb160 i hi
  rw [hpi] at he hb
  simp only at he hb
  rw [he]
  have hden1 : (0 : ℚ) < (BGS_NK : ℚ) ^ (m + 1) * (31 : ℚ) ^ (m - v) := by unfold BGS_NK; positivity
  have hden2 : (0 : ℚ) < (SCALE_160 : ℚ) := by unfold SCALE_160; positivity
  rw [div_le_div_iff₀ hden1 hden2]
  have hq : ((exactNum.getD i 0 * (SCALE_160 : Int) : Int) : ℚ) ≤
      (((fUb160 m v : Int) * ((BGS_NK : Int) ^ (m + 1) * 31 ^ (m - v)) : Int) : ℚ) := by exact_mod_cast hb
  push_cast at hq ⊢
  linarith

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal
