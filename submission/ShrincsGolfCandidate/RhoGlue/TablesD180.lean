import ShrincsGolfCandidate.RhoGlue.IEJ
import ShrincsGolfCandidate.RhoB2.PairD180
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KernelFoldD180

/-!
# RHO-GLUE · `TablesSound` for `9L5` Butterfly D180 (`K = 96`)

Codebook: the PCW-kept code `KC = {r // r ∈ keptRanks}` (`|KC| = BGS_NK = 2300` out of `BGS_N = 6804`),
digits `digK c i = (bgsUnrank c.val i).val : Fin 6 → ℕ`.

Tables: RHO-B1's clamped literal table `KFold.litTab` (Fable T1 literal inside the certified range,
`2^96` outside: `f` v≤3, `f2` v≤4, `J` v1+v2≤4, `F3` v+x≤3, `n ≤ 10`, `d : Fin 5`).

1. `locf_eq`, `locf2_eq`, `locF_eq`, `locJ_eq`: RHO-B2's canonical-leaf counts on `Fin 32` equal
   `multinomial × ie*Sum` (RHO-B1 numerators), from the generic expansions `locf_ie` … `locJ_ie`.
2. In range, RHO-B1's `KFold.tabRel` (`certTab ≤ litTab`) gives the bound; out of range `litTab = 2^96`
   and RHO-B2's `clamp_*` apply.
3. `tablesSound_D180 : TablesSound digK 96 KFold.litTab.f KFold.litTab.f2 KFold.litTab.j KFold.litTab.f3`,
   through RHO-B2's `tablesSound_of_canonical`.
-/

namespace ShrincsGolfCandidate.RhoGlue.D180

open scoped BigOperators
open Finset
open ShrincsGolfCandidate.RhoB2 ShrincsGolfCandidate.RhoGlue
open ShrincsGolfCandidate.Bgs4.Ext2899.D180 ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal (keptRanks card_keptRanks ieLocalSum A_count D_count)
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1

/-- The PCW-kept code. -/
abbrev KC := {r : Fin BGS_N // r ∈ keptRanks}

/-- Digits of a kept codeword (`Fin 6 → ℕ`). -/
abbrev digK : KC → Fin 6 → ℕ := fun c i => (bgsUnrank c.val i).val

theorem card_KC : Fintype.card KC = BGS_NK := by
  rw [Fintype.card_of_subtype keptRanks (fun _ => Iff.rfl), card_keptRanks]

instance : Nonempty KC := Fintype.card_pos_iff.mp (by rw [card_KC]; unfold BGS_NK; norm_num)

theorem sum_KC (F : Fin BGS_N → ℚ) : ∑ e : KC, F e.val = ∑ r ∈ keptRanks, F r := by
  refine Finset.sum_bij' (fun e _ => e.val) (fun r hr => ⟨r, hr⟩) ?_ ?_ ?_ ?_ ?_ <;> intro a ha <;>
    first | exact a.2 | exact Finset.mem_univ _ | rfl

/-- The generic fail count over the kept code is RHO-B1's `A_vec`. -/
theorem AcG_eq : AcG digK = A_vec := by
  funext t S
  unfold AcG A_vec
  apply Finset.card_bij (fun c _ => c.val)
  · intro c hc
    rw [Finset.mem_filter] at hc ⊢
    exact ⟨c.2, hc.2⟩
  · intro a _ b _ h; exact Subtype.ext h
  · intro y hy
    rw [Finset.mem_filter] at hy
    exact ⟨⟨y, hy.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.2⟩, rfl⟩

/-! ### 1. The canonical counts are the RHO-B1 numerators -/

theorem A_eq (r : Fin BGS_N) (S : Finset (Fin 6)) :
    A_vec (fun i => (bgsUnrank r i).val) S = A_count (bgsUnrank r) S := rfl

theorem D_eq (r : Fin BGS_N) (S : Finset (Fin 6)) :
    DcA A_vec (fun i => (bgsUnrank r i).val) S = D_count (bgsUnrank r) S := by
  unfold DcA D_count
  exact Finset.sum_congr rfl fun j _ => by rw [A_eq]; rfl

theorem Dc_eq : DcA A_vec = D_vec := rfl

theorem Fc_eq (r : Fin BGS_N) (S : Finset (Fin 6)) (d : Fin 5) :
    FcA A_vec (fun i => (bgsUnrank r i).val) S d = F_count r S d := rfl

theorem D62_eq (r : Fin BGS_N) (S : Finset (Fin 6)) (d : Fin 5) :
    (D62A A_vec (fun i => (bgsUnrank r i).val) S d : ℚ) = (D62_count r S d : ℚ) := by
  rw [D62A_eq, D_eq, Fc_eq]
  unfold D62_count
  rw [Nat.cast_sub (F_count_le_D_count r S d)]

theorem lowS_eq (d : Fin 5) : (lowG d).powerset = SL_set d := by
  ext S
  simp [lowG, SL_set, Finset.subset_iff]

theorem highS_eq (d : Fin 5) : (highG d).powerset = Sh_set d := by
  ext S
  simp [highG, Sh_set, Finset.subset_iff]

theorem mixv_eq (d : Fin 5) (r1 r2 : Fin BGS_N) :
    mixvG d (fun i => (bgsUnrank r1 i).val) (fun i => (bgsUnrank r2 i).val) = mix d r1 r2 := rfl

theorem emaxv_eq (r1 r2 : Fin BGS_N) :
    vmax (fun i => (bgsUnrank r1 i).val) (fun i => (bgsUnrank r2 i).val) = maxD r1 r2 := rfl

theorem Rj_eq (d : Fin 5) (r1 r2 : Fin BGS_N) (SL S1 S2 : Finset (Fin 6)) :
    RjA A_vec d (mix d r1 r2) (mix d r2 r1) SL S1 S2 =
      Rj_low d r1 r2 SL + Ah d r1 r2 SL S1 + Ah d r2 r1 SL S2 := by
  unfold RjA Rj_low Ah wt
  rw [Nat.add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy j.val d.val with hlt | heq | hgt
  · have hnd : ¬ d.val < j.val := by omega
    simp only [hlt, hnd, ↓reduceIte, true_and, false_and, add_zero]
    by_cases hm : Fin.castSucc j ∈ SL
    · have hm' : (⟨j.val, by omega⟩ : Fin 6) ∈ SL := hm
      simp [hm, hm']
    · have hm' : (⟨j.val, by omega⟩ : Fin 6) ∉ SL := hm
      simp [hm, hm']
  · have hn1 : ¬ j.val < d.val := by omega
    have hn2 : ¬ d.val < j.val := by omega
    simp [hn1, hn2]
  · have hn : ¬ j.val < d.val := by omega
    simp only [hn, hgt, ↓reduceIte, false_and, true_and, zero_add]
    congr 1
    · by_cases hm : Fin.castSucc j ∈ S1
      · have hm' : (⟨j.val, by omega⟩ : Fin 6) ∈ S1 := hm
        simp [hm, hm']
      · have hm' : (⟨j.val, by omega⟩ : Fin 6) ∉ S1 := hm
        simp [hm, hm']
    · by_cases hm : Fin.castSucc j ∈ S2
      · have hm' : (⟨j.val, by omega⟩ : Fin 6) ∈ S2 := hm
        simp [hm, hm']
      · have hm' : (⟨j.val, by omega⟩ : Fin 6) ∉ S2 := hm
        simp [hm, hm']

theorem locf_eq (n v : ℕ) : (locf digK n 0 v : ℚ) = (n.choose v : ℚ) * (ieLocalSum n v : ℚ) := by
  rw [locf_ie, AcG_eq]
  refine congrArg (fun z => (n.choose v : ℚ) * z) ?_
  unfold ieLocalSum
  push_cast
  simp only [← sum_KC, A_eq, D_eq]

theorem locf2_eq (n v : ℕ) : (locf2 digK n 0 v : ℚ) = (n.choose v : ℚ) * (ieF2Sum n v : ℚ) := by
  rw [locf2_ie, AcG_eq]
  refine congrArg (fun z => (n.choose v : ℚ) * z) ?_
  unfold ieF2Sum
  push_cast
  simp only [← sum_KC, Dc_eq, emaxv_eq]

theorem locF_eq (n : ℕ) (d : Fin 5) (v x : ℕ) :
    (locF digK n 0 (canon d) v x : ℚ) =
      (n.choose v : ℚ) * ((n - v).choose x : ℚ) * (ieF3Sum n v x d : ℚ) := by
  rw [locF_ie, AcG_eq]
  refine congrArg (fun z => (n.choose v : ℚ) * ((n - v).choose x : ℚ) * z) ?_
  unfold ieF3Sum
  push_cast
  simp only [← sum_KC, A_eq, Fc_eq, D62_eq]

theorem locJ_eq (n : ℕ) (d : Fin 5) (v1 v2 : ℕ) :
    (locJ digK n 0 (canon d) v1 v2 : ℚ) =
      (n.choose v1 : ℚ) * ((n - v1).choose v2 : ℚ) * (ieJSum n v1 v2 d : ℚ) := by
  rw [locJ_ie, AcG_eq]
  refine congrArg (fun z => (n.choose v1 : ℚ) * ((n - v1).choose v2 : ℚ) * z) ?_
  unfold ieJSum
  push_cast
  simp only [← sum_KC, lowS_eq, highS_eq, mixv_eq, Rj_eq, Nat.cast_add]

/-! ### 2. From `certTab ≤ litTab` to the `ℕ` obligations -/

theorem glue_le (N cfgc lit : ℕ) (coef ie den : ℚ) (hcoef : 0 ≤ coef) (hden : 0 < den)
    (hN : (N : ℚ) = coef * ie) (hcfg : (cfgc : ℚ) = coef * den) (hT : 2 ^ 96 * (ie / den) ≤ (lit : ℚ)) :
    N * 2 ^ 96 ≤ cfgc * lit := by
  have key : ie * 2 ^ 96 ≤ (lit : ℚ) * den := by
    have := mul_le_mul_of_nonneg_right hT hden.le
    calc ie * 2 ^ 96 = 2 ^ 96 * (ie / den) * den := by field_simp
      _ ≤ (lit : ℚ) * den := this
  have hq : (N : ℚ) * 2 ^ 96 ≤ (cfgc : ℚ) * (lit : ℚ) := by
    rw [hN, hcfg]
    calc coef * ie * 2 ^ 96 = coef * (ie * 2 ^ 96) := by ring
      _ ≤ coef * ((lit : ℚ) * den) := mul_le_mul_of_nonneg_left key hcoef
      _ = coef * den * (lit : ℚ) := by ring
  exact_mod_cast hq

theorem nk_pos : (0 : ℚ) < (BGS_NK : ℚ) := by unfold BGS_NK; norm_num

theorem hf (n v : ℕ) (_h1 : 1 ≤ n) (h7 : n ≤ 7) (h3 : 1 ≤ v) (h4 : v ≤ n) :
    locf digK n 0 v * 2 ^ 96 ≤ cfg1 n v * Fintype.card KC ^ (n + 1) * KFold.litTab.f n v := by
  have h2 : n ≤ 10 := by omega
  by_cases hv : v ≤ 3
  · have hT := (KFold.tabRel.f n v).2
    have hc : KFold.certTab.f n v =
        2 ^ 96 * ((ieLocalSum n v : ℚ) / ((BGS_NK : ℚ) ^ (n + 1) * 31 ^ (n - v))) :=
      if_pos ⟨h3, hv, h4, h2⟩
    rw [hc] at hT
    refine glue_le _ _ _ (n.choose v : ℚ) _ _ (by positivity) (by have := nk_pos; positivity)
      (locf_eq n v) ?_ hT
    rw [card_KC]; unfold cfg1; push_cast; ring
  · have hl : KFold.litTab.f n v = 2 ^ 96 :=
      if_neg (fun h : 1 ≤ v ∧ v ≤ 3 ∧ v ≤ n ∧ n ≤ 10 => hv h.2.1)
    rw [hl]
    exact clamp_f digK 96 n v 0

theorem hf2 (n v : ℕ) (_h1 : 1 ≤ n) (h2 : n ≤ 10) (h3 : 1 ≤ v) (h4 : v ≤ n) :
    locf2 digK n 0 v * 2 ^ 96 ≤ cfg1 n v * Fintype.card KC ^ (n + 2) * KFold.litTab.f2 n v := by
  by_cases hv : v ≤ 4
  · have hT := (KFold.tabRel.f2 n v).2
    have hc : KFold.certTab.f2 n v =
        2 ^ 96 * ((ieF2Sum n v : ℚ) / ((BGS_NK : ℚ) ^ (n + 2) * 31 ^ (n - v))) :=
      if_pos ⟨h3, hv, h4, h2⟩
    rw [hc] at hT
    refine glue_le _ _ _ (n.choose v : ℚ) _ _ (by positivity) (by have := nk_pos; positivity)
      (locf2_eq n v) ?_ hT
    rw [card_KC]; unfold cfg1; push_cast; ring
  · have hl : KFold.litTab.f2 n v = 2 ^ 96 :=
      if_neg (fun h : 1 ≤ v ∧ v ≤ 4 ∧ v ≤ n ∧ n ≤ 10 => hv h.2.1)
    rw [hl]
    exact clamp_f2 digK 96 n v 0

theorem hJ (n v1 v2 : ℕ) (d : Fin 5) (_h0 : 1 ≤ n) (h10 : n ≤ 10) (h1 : 1 ≤ v1) (h2 : 1 ≤ v2)
    (h4 : v1 + v2 ≤ n) :
    locJ digK n 0 (canon d) v1 v2 * 2 ^ 96 ≤
      cfg2 n v1 v2 * Fintype.card KC ^ (n + 2) * KFold.litTab.j n v1 v2 d.val := by
  by_cases hv : v1 + v2 ≤ 4
  · have hT := (KFold.tabRel.j n v1 v2 d.val).2
    have hc : KFold.certTab.j n v1 v2 d.val =
        2 ^ 96 * ((ieJSum n v1 v2 d : ℚ) / ((BGS_NK : ℚ) ^ (n + 2) * 30 ^ (n - v1 - v2))) :=
      dif_pos ⟨h1, h2, hv, h4, h10, d.isLt⟩
    rw [hc] at hT
    refine glue_le _ _ _ ((n.choose v1 : ℚ) * ((n - v1).choose v2 : ℚ)) _ _ (by positivity)
      (by have := nk_pos; positivity) (locJ_eq n d v1 v2) ?_ hT
    rw [card_KC]; unfold cfg2; push_cast; ring
  · have hl : KFold.litTab.j n v1 v2 d.val = 2 ^ 96 :=
      if_neg (fun h : 1 ≤ v1 ∧ 1 ≤ v2 ∧ v1 + v2 ≤ 4 ∧ v1 + v2 ≤ n ∧ n ≤ 10 ∧ d.val < 5 => hv h.2.2.1)
    rw [hl]
    exact clamp_J digK 96 n v1 v2 0 (canon d) (RhoGlue.canon_ne_zero d).symm

theorem hF3 (n v x : ℕ) (d : Fin 5) (_h0 : 1 ≤ n) (h7 : n ≤ 7) (h1 : 1 ≤ v) (hvn : v ≤ n)
    (hx : x ≤ n - v) :
    locF digK n 0 (canon d) v x * 2 ^ 96 ≤
      cfg2 n v x * Fintype.card KC ^ (n + 1) * KFold.litTab.f3 n v x d.val := by
  have h10 : n ≤ 10 := by omega
  have h4 : v + x ≤ n := by omega
  by_cases hv : v + x ≤ 3
  · have hT := (KFold.tabRel.f3 n v x d.val).2
    have hc : KFold.certTab.f3 n v x d.val =
        2 ^ 96 * ((ieF3Sum n v x d : ℚ) / ((BGS_NK : ℚ) ^ (n + 1) * 30 ^ (n - v - x))) :=
      dif_pos ⟨h1, hv, h4, h10, d.isLt⟩
    rw [hc] at hT
    refine glue_le _ _ _ ((n.choose v : ℚ) * ((n - v).choose x : ℚ)) _ _ (by positivity)
      (by have := nk_pos; positivity) (locF_eq n d v x) ?_ hT
    rw [card_KC]; unfold cfg2; push_cast; ring
  · have hl : KFold.litTab.f3 n v x d.val = 2 ^ 96 :=
      if_neg (fun h : 1 ≤ v ∧ v + x ≤ 3 ∧ v + x ≤ n ∧ n ≤ 10 ∧ d.val < 5 => hv h.2.1)
    rw [hl]
    exact clamp_F3 digK 96 n v x 0 (canon d) (RhoGlue.canon_ne_zero d).symm

/-! ### 3. `TablesSound` and `exactPairCover` bound -/

/-- **RHO-B2 obligation 1 for `9L5` D180**, with RHO-B1's clamped Fable T1 literal tables at `K = 96`. -/
theorem tablesSound_D180 :
    TablesSound digK 96 KFold.litTab.f KFold.litTab.f2 KFold.litTab.j KFold.litTab.f3 :=
  tablesSound_of_canonical digK 96 _ _ _ _ hf hf2 hJ hF3

/-- `exactPairCover` bound (`U = 16`, `K = 96`) for `9L5` D180 from `TablesSound` (this file) and
RHO-B2's `KernelFold` for the same four table functions. -/
theorem exactPairCover_le_D180
    (hKF : KernelFold KFold.litTab.f KFold.litTab.f2 KFold.litTab.j KFold.litTab.f3) (q : ℕ) :
    exactPairCover digK 16 q ≤
      (ShrincsGolfCandidate.Fable.T1.PairDP.pairNum q : ℝ) /
        (ShrincsGolfCandidate.Fable.T1.PairDP.pairDen q : ℝ) :=
  exactPairCover_le_tkD180_tables digK _ _ _ _ tablesSound_D180 hKF q

end ShrincsGolfCandidate.RhoGlue.D180
