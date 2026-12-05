import ShrincsGolfCandidate.RhoGlue.IEJ
import ShrincsGolfCandidate.RhoB2.PairD180
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KernelFoldD180

/-!
# RHO-GLUE · `TablesSound` for D180 with the Fable T1 literal tables (`K = 96`)

Codebook: the PCW-kept code `KC = {r // r ∈ keptRanks}` (`|KC| = BGS_NK = 5352`, the code RHO-B1's
denominators `N'^(·)` count), digits `digK c i = (bgsUnrank c i).val`.

Tables: RHO-B1's clamped literal table `KFold.litTab` (Fable T1 literal inside the certified range,
`2^96` outside). The raw `fUbD180`/`f2UbD180`/`jUbD180` lookups would read `0` at clamped entries.

1. `locf_eq`, `locf2_eq`, `locF_eq`, `locJ_eq`: RHO-B2's canonical-leaf counts are exactly
   `multinomial × ieXSum` (RHO-B1 / EXT-4 numerators), from the generic expansions `locf_ie` … `locJ_ie`.
2. In range, RHO-B1's `KFold.tabRel` (`certTab ≤ litTab`) gives the bound; out of range `litTab = 2^96`
   and RHO-B2's `clamp_*` apply.
3. `tablesSound_D180 : TablesSound digK 96 litTab.f litTab.f2 litTab.j litTab.f3`, through RHO-B2's
   `tablesSound_of_canonical`.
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

/-- Digits of a kept codeword. -/
abbrev digK : KC → Fin 7 → ℕ := fun c => digv c.val

theorem card_KC : Fintype.card KC = BGS_NK := by
  rw [Fintype.card_of_subtype keptRanks (fun _ => Iff.rfl), card_keptRanks]

instance : Nonempty KC := Fintype.card_pos_iff.mp (by rw [card_KC]; unfold BGS_NK; norm_num)

theorem sum_KC (F : Fin BGS_N → ℚ) : ∑ e : KC, F e.val = ∑ r ∈ keptRanks, F r := by
  refine Finset.sum_bij' (fun e _ => e.val) (fun r hr => ⟨r, hr⟩) ?_ ?_ ?_ ?_ ?_ <;> intro a ha <;>
    first | exact a.2 | exact Finset.mem_univ _ | rfl

/-- The generic fail count over the kept code is RHO-B1's `Ac`. -/
theorem AcG_eq : AcG digK = Ac := by
  funext t S
  unfold AcG Ac
  apply Finset.card_bij (fun c _ => c.val)
  · intro c hc
    rw [Finset.mem_filter] at hc ⊢
    exact ⟨c.2, hc.2⟩
  · intro a _ b _ h; exact Subtype.ext h
  · intro y hy
    rw [Finset.mem_filter] at hy
    exact ⟨⟨y, hy.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.2⟩, rfl⟩

/-! ### 1. The canonical counts are the RHO-B1 numerators -/

theorem A_eq (r : Fin BGS_N) (S : Finset (Fin 7)) : A_count (bgsUnrank r) S = Ac (digv r) S := rfl

theorem D_eq (r : Fin BGS_N) (S : Finset (Fin 7)) : D_count (bgsUnrank r) S = DcA Ac (digv r) S := by
  unfold D_count DcA
  exact Finset.sum_congr rfl (fun j _ => by rw [A_eq]; rfl)

theorem Dc_eq : Dc = DcA Ac := rfl
theorem Fc_eq : Fc = FcA Ac := rfl
theorem D62_eq : D62c = D62A Ac := rfl
theorem Rj_eq : Rj = RjA Ac := rfl
theorem lowS_eq : lowS = lowG := rfl
theorem highS_eq : highS = highG := rfl
theorem mixv_eq (d : Fin 6) (r1 r2 : Fin BGS_N) : mixv d r1 r2 = mixvG d (digv r1) (digv r2) := rfl
theorem emaxv_eq (r1 r2 : Fin BGS_N) : emaxv r1 r2 = vmax (digv r1) (digv r2) := rfl

theorem locf_eq (n v : ℕ) : (locf digK n 0 v : ℚ) = (n.choose v : ℚ) * (ieLocalSum n v : ℚ) := by
  rw [locf_ie, AcG_eq]
  refine congrArg (fun z => (n.choose v : ℚ) * z) ?_
  unfold ieLocalSum
  push_cast
  simp only [← sum_KC, A_eq, D_eq, digK]

theorem locf2_eq (n v : ℕ) : (locf2 digK n 0 v : ℚ) = (n.choose v : ℚ) * (ieF2Sum n v : ℚ) := by
  rw [locf2_ie, AcG_eq]
  refine congrArg (fun z => (n.choose v : ℚ) * z) ?_
  unfold ieF2Sum
  push_cast
  simp only [← sum_KC, Dc_eq, emaxv_eq, digK]

theorem locF_eq (n : ℕ) (d : Fin 6) (v x : ℕ) :
    (locF digK n 0 (canon d) v x : ℚ) = (n.choose v : ℚ) * ((n - v).choose x : ℚ) * (ieF3Sum n v x d : ℚ) := by
  rw [locF_ie, AcG_eq]
  refine congrArg (fun z => (n.choose v : ℚ) * ((n - v).choose x : ℚ) * z) ?_
  unfold ieF3Sum
  push_cast
  simp only [← sum_KC, Fc_eq, D62_eq, digK]

theorem locJ_eq (n : ℕ) (d : Fin 6) (v1 v2 : ℕ) :
    (locJ digK n 0 (canon d) v1 v2 : ℚ) =
      (n.choose v1 : ℚ) * ((n - v1).choose v2 : ℚ) * (ieJSum n v1 v2 d : ℚ) := by
  rw [locJ_ie, AcG_eq]
  refine congrArg (fun z => (n.choose v1 : ℚ) * ((n - v1).choose v2 : ℚ) * z) ?_
  unfold ieJSum
  push_cast
  simp only [← sum_KC, Rj_eq, lowS_eq, highS_eq, mixv_eq, digK]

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

theorem hf (n v : ℕ) (_h1 : 1 ≤ n) (h2 : n ≤ 10) (h3 : 1 ≤ v) (h4 : v ≤ n) :
    locf digK n 0 v * 2 ^ 96 ≤ cfg1 n v * Fintype.card KC ^ (n + 1) * KFold.litTab.f n v := by
  by_cases hv : v ≤ 3
  · have hT := (KFold.tabRel.f n v).2
    have hc : KFold.certTab.f n v =
        2 ^ 96 * ((ieLocalSum n v : ℚ) / ((BGS_NK : ℚ) ^ (n + 1) * 63 ^ (n - v))) :=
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
        2 ^ 96 * ((ieF2Sum n v : ℚ) / ((BGS_NK : ℚ) ^ (n + 2) * 63 ^ (n - v))) :=
      if_pos ⟨h3, hv, h4, h2⟩
    rw [hc] at hT
    refine glue_le _ _ _ (n.choose v : ℚ) _ _ (by positivity) (by have := nk_pos; positivity)
      (locf2_eq n v) ?_ hT
    rw [card_KC]; unfold cfg1; push_cast; ring
  · have hl : KFold.litTab.f2 n v = 2 ^ 96 :=
      if_neg (fun h : 1 ≤ v ∧ v ≤ 4 ∧ v ≤ n ∧ n ≤ 10 => hv h.2.1)
    rw [hl]
    exact clamp_f2 digK 96 n v 0

theorem hJ (n v1 v2 : ℕ) (d : Fin 6) (h10 : n ≤ 10) (h1 : 1 ≤ v1) (h2 : 1 ≤ v2) (h4 : v1 + v2 ≤ n) :
    locJ digK n 0 (canon d) v1 v2 * 2 ^ 96 ≤
      cfg2 n v1 v2 * Fintype.card KC ^ (n + 2) * KFold.litTab.j n v1 v2 d.val := by
  by_cases hv : v1 + v2 ≤ 4
  · have hT := (KFold.tabRel.j n v1 v2 d.val).2
    have hc : KFold.certTab.j n v1 v2 d.val =
        2 ^ 96 * ((ieJSum n v1 v2 d : ℚ) / ((BGS_NK : ℚ) ^ (n + 2) * 62 ^ (n - v1 - v2))) :=
      dif_pos ⟨h1, h2, hv, h4, h10, d.isLt⟩
    rw [hc] at hT
    refine glue_le _ _ _ ((n.choose v1 : ℚ) * ((n - v1).choose v2 : ℚ)) _ _ (by positivity)
      (by have := nk_pos; positivity) (locJ_eq n d v1 v2) ?_ hT
    rw [card_KC]; unfold cfg2; push_cast; ring
  · have hl : KFold.litTab.j n v1 v2 d.val = 2 ^ 96 :=
      if_neg (fun h : 1 ≤ v1 ∧ 1 ≤ v2 ∧ v1 + v2 ≤ 4 ∧ v1 + v2 ≤ n ∧ n ≤ 10 ∧ d.val < 6 => hv h.2.2.1)
    rw [hl]
    exact clamp_J digK 96 n v1 v2 0 (canon d) (canon_ne_zero d).symm

theorem hF3 (n v x : ℕ) (d : Fin 6) (h10 : n ≤ 10) (h1 : 1 ≤ v) (h4 : v + x ≤ n) :
    locF digK n 0 (canon d) v x * 2 ^ 96 ≤
      cfg2 n v x * Fintype.card KC ^ (n + 1) * KFold.litTab.f3 n v x d.val := by
  by_cases hv : v + x ≤ 3
  · have hT := (KFold.tabRel.f3 n v x d.val).2
    have hc : KFold.certTab.f3 n v x d.val =
        2 ^ 96 * ((ieF3Sum n v x d : ℚ) / ((BGS_NK : ℚ) ^ (n + 1) * 62 ^ (n - v - x))) :=
      dif_pos ⟨h1, hv, h4, h10, d.isLt⟩
    rw [hc] at hT
    refine glue_le _ _ _ ((n.choose v : ℚ) * ((n - v).choose x : ℚ)) _ _ (by positivity)
      (by have := nk_pos; positivity) (locF_eq n d v x) ?_ hT
    rw [card_KC]; unfold cfg2; push_cast; ring
  · have hl : KFold.litTab.f3 n v x d.val = 2 ^ 96 :=
      if_neg (fun h : 1 ≤ v ∧ v + x ≤ 3 ∧ v + x ≤ n ∧ n ≤ 10 ∧ d.val < 6 => hv h.2.1)
    rw [hl]
    exact clamp_F3 digK 96 n v x 0 (canon d) (canon_ne_zero d).symm

/-! ### 3. `TablesSound` -/

/-- **RHO-B2 obligation 1 for D180**, with RHO-B1's clamped Fable T1 literal tables at `K = 96`. -/
theorem tablesSound_D180 :
    TablesSound digK 96 KFold.litTab.f KFold.litTab.f2 KFold.litTab.j KFold.litTab.f3 :=
  tablesSound_of_canonical digK 96 _ _ _ _ hf hf2 hJ hF3

theorem tkD180_K : ShrincsGolfCandidate.Fable.T1.PairDP.tkD180.K = 96 := rfl

/-- `exactPairCover` bound for D180 from `TablesSound` (this file) and RHO-B2's `KernelFold`
(the remaining hypothesis, for the same four table functions). -/
theorem exactPairCover_le_D180
    (hKF : KernelFold ShrincsGolfCandidate.Fable.T1.PairDP.tkD180 KFold.litTab.f KFold.litTab.f2
      KFold.litTab.j KFold.litTab.f3) (q : ℕ) :
    exactPairCover digK (2 ^ ShrincsGolfCandidate.Fable.T1.PairDP.tkD180.u) q ≤
      (ShrincsGolfCandidate.Fable.T1.PairDP.pairNum ShrincsGolfCandidate.Fable.T1.PairDP.tkD180 q : ℝ) /
        (ShrincsGolfCandidate.Fable.T1.PairDP.pairDen ShrincsGolfCandidate.Fable.T1.PairDP.tkD180 q : ℝ) :=
  exactPairCover_le_tkD180_tables digK _ _ _ _ (tkD180_K ▸ tablesSound_D180) hKF q

end ShrincsGolfCandidate.RhoGlue.D180
