import ShrincsGolfCandidate.Ext2899.RhoB3.VarDecompCore
import ShrincsGolfCandidate.Bgs4.Ext2899.OccProbBridge2899

/-!
# EXT-12 · `OccCap2899`: first-moment occupancy certificates at the capped i.i.d. tape load (`2,899 B`)

The capped deterministic load of EXT-3 / EXT-10 is a fixed i.i.d. tape of length `L + N` with `L = 2^40` and
`N = 2^31 + 2^20` (EXT-10's `ideal_secure_maxform_r97_avg`) or `N = 2^32` (RHO-B3's robustness variant).
At a position of a uniform-position model with `m` positions the per-position load is `Bin(L + N, 1/m)`.

This file certifies, by single `decide +kernel` checks of cross-multiplied `ℕ` inequalities,

  `E_{Bin(n, 1/m)}[exactBgsCover_D180] ≤ μ_cap / 2^160`

for every `m ≥ inst0` and every `n ≤ n0`, at

| theorem | `n0` | `inst0` | `μ_cap · 2^160` |
|---|---|---|---|
| `fmCert_cap_cov` | `2^40 + 2^31 + 2^20` | `111669149280` (`inst_cov`) | `181016756705495` |
| `fmCert_e32_cov` | `2^40 + 2^32` | `111669149280` | `183827651731369` |
| `fmCert_cap_pr`  | `2^40 + 2^31 + 2^20` | `110000000000` (`M_PR`, path-rejection robust) | `203981751913282` |
| `fmCert_e32_pr`  | `2^40 + 2^32` | `110000000000` | `207162732006069` |

Each `μ_cap` is `⌈2^160 · (Σ_{q=1}^{100} pmfUb(q) · Cs(q) / 2^480 + tailUb(101) / 2^320)⌉`: the tightest numerator at
scale `2^160`; nothing is rounded to a nicer constant.  `pmfUb` is RHO-B3's `pmfUbN` (`2^320` scale, any load, any
instance count), `Cs` is EXT-2's `CsD180` table (`= clampedC160 fuD180`), and `Cs` bounds EXT-9's
`exactBgsCover_D180` on `1 ≤ q ≤ 100` (`exactBgsCover_D180_le`).

Section 5 lifts this to RHO-B3's `ProbComp` model with the concrete 2,899 B body sampler (EXT-9's `sampleBgsBody`)
and the coverage predicate `cov9` (EXT-9's `bgsDigestCovered`, written on bodies):
`E_{t ← sampleList (digestD posD sampleBgsBody) n}[covDen posD sampleBgsBody cov9 t] ≤ μ_cap / 2^160` for every
uniform position law `posD` on a finite type with at least `inst0` elements.

**No coupling hypothesis.** Nothing here uses EXT-9's `hcouple` or EXT-2's `AdaptivePoissonDom`: the load is the
fixed i.i.d. tape, whose per-position thinning is RHO-B3's exact `mean_covDen`.
EXT-9 theorems used: `exactBgsCover_D180_le`, `exactBgsCover_eq_list`, `exactBgsCover_ne_top`, `toGD`, `posEquiv`,
`bgsDigestCovered`, `sampleBgsBody`, `sampleBgsBodyList`.

No `sorry`, no `admit`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.Ext12

open OracleComp OracleComp.EvalDist
open ShrincsGolfCandidate.Ext2899.RhoB3
open ShrincsGolfCandidate.Ext2899.RhoB3.VarDecomp (sampleList digestD bodiesAt covDen cover1 cfun cover1R
  mean_covDen eAvg1_ofReal wN_eq c1N_eq cover1_ne_top cover1R_nonneg ev_sampleList_zero ev_sampleList_succ)
open ShrincsGolfCandidate.Fable.T1.NegAssoc (avg avg_mono_fn)
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Ext2899.Occ2899
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ2899 (BgsBody sampleBgsBody exactBgsCover)
open ShrincsGolfCandidate.Bgs4.Ext2899.ConvOcc (CsD180 clampedC160_D180_eq)
open scoped ENNReal BigOperators

/-! ### 1. Loads and the `2^320`-scaled pmf at the capped load -/

/-- EXT-10's capped load `L + N = 2^40 + (2^31 + 2^20)`. -/
def N_CAP : ℕ := 2 ^ 40 + 2 ^ 31 + 2 ^ 20
/-- RHO-B3's robustness load `2^40 + 2^32`. -/
def N_E32 : ℕ := 2 ^ 40 + 2 ^ 32
/-- `inst_cov` of `wel_mf.py` (EXT-4 / RHO-B3 / EXT-2). -/
def INST_COV : ℕ := 111669149280
/-- Path-rejection-robust instance threshold (`MaxForm2899Closure` §6: `Pr[|S| < M_PR] ≤ 2^-160`). -/
def M_PR : ℕ := 110000000000

theorem N_CAP_le_N_E32 : N_CAP ≤ N_E32 := by unfold N_CAP N_E32; norm_num

/-- Upper-rounded `(1 - 1/inst)^(2^40 + 2^31 + 2^20)` at scale `2^320`. -/
def yCap320 (inst : ℕ) : ℕ := dcl (dcl (yPow320 inst 40 * yPow320 inst 31) S320 * yPow320 inst 20) S320

theorem yCap320_spec {inst : ℕ} (hinst : 1 ≤ inst) :
    (1 - 1 / (inst : ℝ)) ^ N_CAP ≤ (yCap320 inst : ℝ) / S320 := by
  have h0 := one_sub_inv_nonneg hinst
  have h1 := mul_le_dcl_scaled (pow_nonneg h0 (2 ^ 40)) (pow_nonneg h0 (2 ^ 31))
    (yPow320_spec hinst 40) (yPow320_spec hinst 31)
  have h2 := mul_le_dcl_scaled (mul_nonneg (pow_nonneg h0 (2 ^ 40)) (pow_nonneg h0 (2 ^ 31)))
    (pow_nonneg h0 (2 ^ 20)) h1 (yPow320_spec hinst 20)
  unfold N_CAP
  rw [pow_add, pow_add]
  exact h2

/-- `2^320`-scaled pmf literal at the capped load. -/
def pmfCapUb320 (inst q : ℕ) : ℕ := pmfUbN inst N_CAP (yCap320 inst) q

theorem pmfCapUb320_le {inst : ℕ} (hinst : 2 ≤ inst) (q : ℕ) :
    pmfR (1 / (inst : ℝ)) N_CAP q ≤ (pmfCapUb320 inst q : ℝ) / S320 :=
  pmfR_le_pmfUbN hinst (yCap320_spec (by omega)) q

theorem pmfE32Ub320_le {inst : ℕ} (hinst : 2 ≤ inst) (q : ℕ) :
    pmfR (1 / (inst : ℝ)) N_E32 q ≤ (pmfConvUb320 inst 32 q : ℝ) / S320 :=
  pmfConvUb320_le hinst 32 q

/-! ### 2. The first-moment grid and its integer certificate form -/

/-- The 100 loads `1, …, 100` on which `Cs` bounds the coverage function. -/
def fmGrid : List ℕ := List.range' 1 100

theorem fmGrid_asc : ascB 0 fmGrid = true := by decide
theorem fmGrid_end : endOf 0 fmGrid = 100 := by decide
theorem fmGrid_mem {g : ℕ} (hg : g ∈ fmGrid) : 1 ≤ g ∧ g ≤ 100 := by
  unfold fmGrid at hg
  rw [List.mem_range'_1] at hg
  omega

/-- `Σ_blocks bsum wt · cs g` (numerator over `2^320 · 2^160`). -/
def fmSum (wt cs : ℕ → ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | prev, g :: t => bsum wt (g - prev) (prev + 1) * cs g + fmSum wt cs g t

theorem gridR_eq_fmSum (wt cs : ℕ → ℕ) :
    ∀ (L : List ℕ) (prev : ℕ),
      gridR wt (fun g => (cs g : ℝ) / 2 ^ 160) (S320 : ℝ) prev L =
        (fmSum wt cs prev L : ℝ) / ((S320 : ℝ) * 2 ^ 160)
  | [], _ => by simp [gridR, fmSum]
  | g :: t, prev => by
      simp only [gridR, fmSum, gridR_eq_fmSum wt cs t g, Nat.cast_add, Nat.cast_mul]
      have hS : (S320 : ℝ) ≠ 0 := S320_pos.ne'
      field_simp
      try ring

/-- **First-moment grid bridge.** A monotone `[0,1]`-valued load functional with `P 0 = 0` and
`P g ≤ cs g / 2^160` on `1 ≤ g ≤ 100` has binomial average bounded by the certificate's left side. -/
theorem avg_le_fmCert {inst n : ℕ} (hinst : 2 ≤ inst) (wt cs : ℕ → ℕ) (tw : ℕ)
    (hwt : ∀ j, pmfR (1 / (inst : ℝ)) n j ≤ (wt j : ℝ) / S320)
    (htail : avg (1 / (inst : ℝ)) n (fun q => if 101 ≤ q then (1 : ℝ) else 0) ≤ (tw : ℝ) / S320)
    (P : ℕ → ℝ) (hP0 : P 0 = 0) (hP1 : ∀ q, P q ≤ 1) (hPm : Monotone P)
    (hPub : ∀ g, 1 ≤ g → g ≤ 100 → P g ≤ (cs g : ℝ) / 2 ^ 160) :
    avg (1 / (inst : ℝ)) n P ≤
      ((fmSum wt cs 0 fmGrid : ℝ) + (tw : ℝ) * 2 ^ 160) / ((S320 : ℝ) * 2 ^ 160) := by
  have hi : (0 : ℝ) < inst := by exact_mod_cast (show 0 < inst by omega)
  have hp0 : (0 : ℝ) ≤ 1 / (inst : ℝ) := by positivity
  have hp1 : 1 / (inst : ℝ) ≤ 1 := by
    rw [div_le_one hi]; exact_mod_cast (show 1 ≤ inst by omega)
  have hub : ∀ g, 0 ≤ (fun g => (cs g : ℝ) / 2 ^ 160) g := fun g => by positivity
  have hPub' : ∀ g ∈ fmGrid, P g ≤ (fun g => (cs g : ℝ) / 2 ^ 160) g := fun g hg => by
    obtain ⟨h1, h2⟩ := fmGrid_mem hg
    exact hPub g h1 h2
  have hpt : ∀ q, P q ≤ gridF (fun g => (cs g : ℝ) / 2 ^ 160) 0 fmGrid q +
      (if 100 + 1 ≤ q then (1 : ℝ) else 0) := by
    intro q
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · rw [hP0, if_neg (by omega), add_zero]
      exact gridF_nonneg hub fmGrid 0 0
    · have h := le_gridF hPm hP1 hub fmGrid 0 fmGrid_asc hPub' q hq
      rw [fmGrid_end] at h
      have hiff : tailI 100 q = if 100 + 1 ≤ q then (1 : ℝ) else 0 := by
        unfold tailI
        split_ifs <;> first | rfl | (exfalso; omega)
      rwa [hiff] at h
  have hS := S320_pos
  calc avg (1 / (inst : ℝ)) n P
      ≤ avg (1 / (inst : ℝ)) n (fun q => gridF (fun g => (cs g : ℝ) / 2 ^ 160) 0 fmGrid q +
          (if 100 + 1 ≤ q then (1 : ℝ) else 0)) :=
        avg_mono_fn hp0 hp1 n _ _ hpt
    _ = avg (1 / (inst : ℝ)) n (gridF (fun g => (cs g : ℝ) / 2 ^ 160) 0 fmGrid) +
          avg (1 / (inst : ℝ)) n (fun q => if 100 + 1 ≤ q then (1 : ℝ) else 0) := avg_add' _ _ _ _
    _ ≤ gridR wt (fun g => (cs g : ℝ) / 2 ^ 160) (S320 : ℝ) 0 fmGrid + (tw : ℝ) / S320 :=
        add_le_add (avg_gridF_le hp0 hp1 hS hwt hub fmGrid 0) htail
    _ = ((fmSum wt cs 0 fmGrid : ℝ) + (tw : ℝ) * 2 ^ 160) / ((S320 : ℝ) * 2 ^ 160) := by
        rw [gridR_eq_fmSum wt cs fmGrid 0, add_div,
          mul_div_mul_right _ _ (by positivity : (2 : ℝ) ^ 160 ≠ 0)]

/-- **From a first-moment certificate to `E_{Bin(n, 1/m)}[P] ≤ μ / 2^160`** for every `m ≥ inst0` (more
positions, smaller per-position load: `avg_mono_p`) and every `n ≤ n0` (`avg_mono_n`). -/
theorem fm_of_cert {wt : ℕ → ℕ} {tw inst0 n0 mu : ℕ} (hinst : 2 ≤ inst0)
    (hwt : ∀ j, pmfR (1 / (inst0 : ℝ)) n0 j ≤ (wt j : ℝ) / S320)
    (htw : avg (1 / (inst0 : ℝ)) n0 (fun q => if 101 ≤ q then (1 : ℝ) else 0) ≤ (tw : ℝ) / S320)
    (hcert : fmSum wt CsD180 0 fmGrid + tw * 2 ^ 160 ≤ mu * S320)
    (P : ℕ → ℝ) (hP0 : P 0 = 0) (hP1 : ∀ q, P q ≤ 1) (hPm : Monotone P)
    (hPub : ∀ g, 1 ≤ g → g ≤ 100 → P g ≤ (CsD180 g : ℝ) / 2 ^ 160)
    {m n : ℕ} (hm : inst0 ≤ m) (hn : n ≤ n0) :
    avg (1 / (m : ℝ)) n P ≤ (mu : ℝ) / 2 ^ 160 := by
  have hi0 : (0 : ℝ) < inst0 := by exact_mod_cast (show 0 < inst0 by omega)
  have hmi : (inst0 : ℝ) ≤ m := by exact_mod_cast hm
  have hpm1 : 1 / (m : ℝ) ≤ 1 / (inst0 : ℝ) := one_div_le_one_div_of_le hi0 hmi
  have hpi1 : 1 / (inst0 : ℝ) ≤ 1 := by
    rw [div_le_one hi0]; exact_mod_cast (show 1 ≤ inst0 by omega)
  have h1 : avg (1 / (m : ℝ)) n P ≤ avg (1 / (inst0 : ℝ)) n P :=
    avg_mono_p (by positivity) hpm1 hpi1 n P hPm
  have h2 : avg (1 / (inst0 : ℝ)) n P ≤ avg (1 / (inst0 : ℝ)) n0 P :=
    avg_mono_n (by positivity) hpi1 hPm hn
  have h3 := avg_le_fmCert hinst wt CsD180 tw hwt htw P hP0 hP1 hPm hPub
  have hc0 : ((fmSum wt CsD180 0 fmGrid + tw * 2 ^ 160 : ℕ) : ℝ) ≤ ((mu * S320 : ℕ) : ℝ) :=
    Nat.cast_le.mpr hcert
  have hc : ((fmSum wt CsD180 0 fmGrid : ℕ) : ℝ) + (tw : ℝ) * 2 ^ 160 ≤ (mu : ℝ) * S320 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hc0
    exact hc0
  have hS := S320_pos
  have h4 : ((fmSum wt CsD180 0 fmGrid : ℝ) + (tw : ℝ) * 2 ^ 160) / ((S320 : ℝ) * 2 ^ 160) ≤
      (mu : ℝ) / 2 ^ 160 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc ((fmSum wt CsD180 0 fmGrid : ℝ) + (tw : ℝ) * 2 ^ 160) * 2 ^ 160 ≤ ((mu : ℝ) * S320) * 2 ^ 160 :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (mu : ℝ) * ((S320 : ℝ) * 2 ^ 160) := by rw [mul_assoc]
  exact h1.trans (h2.trans (h3.trans h4))

/-! ### 3. The four kernel certificates -/

/-- Capped load `2^40 + 2^31 + 2^20`, `inst_cov`: `μ_cap · 2^160 = 181016756705495` (`a·μ_cap = 0.96185421 u`). -/
theorem fmCert_cap_cov :
    fmSum (pmfCapUb320 111669149280) CsD180 0 fmGrid + tailUbN 111669149280 N_CAP 101 * 2 ^ 160 ≤
      181016756705495 * S320 := by
  decide +kernel

/-- Load `2^40 + 2^32`, `inst_cov`: `μ_cap · 2^160 = 183827651731369` (`0.97679024 u`). -/
theorem fmCert_e32_cov :
    fmSum (pmfConvUb320 111669149280 32) CsD180 0 fmGrid + tailUbN 111669149280 N_E32 101 * 2 ^ 160 ≤
      183827651731369 * S320 := by
  decide +kernel

/-- Capped load, `M_PR = 110000000000` instances: `μ_cap · 2^160 = 203981751913282` (`1.08388146 u`). -/
theorem fmCert_cap_pr :
    fmSum (pmfCapUb320 110000000000) CsD180 0 fmGrid + tailUbN 110000000000 N_CAP 101 * 2 ^ 160 ≤
      203981751913282 * S320 := by
  decide +kernel

/-- Load `2^40 + 2^32`, `M_PR`: `μ_cap · 2^160 = 207162732006069` (`1.10078398 u`). -/
theorem fmCert_e32_pr :
    fmSum (pmfConvUb320 110000000000 32) CsD180 0 fmGrid + tailUbN 110000000000 N_E32 101 * 2 ^ 160 ≤
      207162732006069 * S320 := by
  decide +kernel

/-! ### 4. `exactBgsCover_D180` satisfies the certificate's side conditions -/

theorem exactBgsCover_D180_le_Cs (g : ℕ) (h1 : 1 ≤ g) (h2 : g ≤ 100) :
    exactBgsCover_D180 g ≤ (CsD180 g : ℝ) / 2 ^ 160 := by
  have h := exactBgsCover_D180_le g h1 h2
  rw [clampedC160_D180_eq g h1 h2] at h
  have hS : ((ConvOcc.SCALE : ℕ) : ℝ) = 2 ^ 160 := by unfold ConvOcc.SCALE; norm_num
  rwa [hS] at h

/-- `E_{Bin(n, 1/m)}[exactBgsCover_D180]` at the capped load, `m ≥ inst_cov`. -/
theorem occ_cap_cov {m n : ℕ} (hm : INST_COV ≤ m) (hn : n ≤ N_CAP) :
    avg (1 / (m : ℝ)) n exactBgsCover_D180 ≤ (181016756705495 : ℝ) / 2 ^ 160 := by
  have h := fm_of_cert (wt := pmfCapUb320 111669149280) (tw := tailUbN 111669149280 N_CAP 101)
    (inst0 := 111669149280) (n0 := N_CAP) (mu := 181016756705495) (by norm_num)
    (fun j => pmfCapUb320_le (by norm_num) j) (avg_tail_le_tailUbN (by norm_num) _ 101) fmCert_cap_cov
    exactBgsCover_D180 exactBgsCover_D180_zero exactBgsCover_D180_le_one exactBgsCover_D180_mono
    exactBgsCover_D180_le_Cs hm hn
  simpa only [Nat.cast_ofNat] using h

theorem occ_e32_cov {m n : ℕ} (hm : INST_COV ≤ m) (hn : n ≤ N_E32) :
    avg (1 / (m : ℝ)) n exactBgsCover_D180 ≤ (183827651731369 : ℝ) / 2 ^ 160 := by
  have h := fm_of_cert (wt := pmfConvUb320 111669149280 32) (tw := tailUbN 111669149280 N_E32 101)
    (inst0 := 111669149280) (n0 := N_E32) (mu := 183827651731369) (by norm_num)
    (fun j => pmfE32Ub320_le (by norm_num) j) (avg_tail_le_tailUbN (by norm_num) _ 101) fmCert_e32_cov
    exactBgsCover_D180 exactBgsCover_D180_zero exactBgsCover_D180_le_one exactBgsCover_D180_mono
    exactBgsCover_D180_le_Cs hm hn
  simpa only [Nat.cast_ofNat] using h

theorem occ_cap_pr {m n : ℕ} (hm : M_PR ≤ m) (hn : n ≤ N_CAP) :
    avg (1 / (m : ℝ)) n exactBgsCover_D180 ≤ (203981751913282 : ℝ) / 2 ^ 160 := by
  have h := fm_of_cert (wt := pmfCapUb320 110000000000) (tw := tailUbN 110000000000 N_CAP 101)
    (inst0 := 110000000000) (n0 := N_CAP) (mu := 203981751913282) (by norm_num)
    (fun j => pmfCapUb320_le (by norm_num) j) (avg_tail_le_tailUbN (by norm_num) _ 101) fmCert_cap_pr
    exactBgsCover_D180 exactBgsCover_D180_zero exactBgsCover_D180_le_one exactBgsCover_D180_mono
    exactBgsCover_D180_le_Cs hm hn
  simpa only [Nat.cast_ofNat] using h

theorem occ_e32_pr {m n : ℕ} (hm : M_PR ≤ m) (hn : n ≤ N_E32) :
    avg (1 / (m : ℝ)) n exactBgsCover_D180 ≤ (207162732006069 : ℝ) / 2 ^ 160 := by
  have h := fm_of_cert (wt := pmfConvUb320 110000000000 32) (tw := tailUbN 110000000000 N_E32 101)
    (inst0 := 110000000000) (n0 := N_E32) (mu := 207162732006069) (by norm_num)
    (fun j => pmfE32Ub320_le (by norm_num) j) (avg_tail_le_tailUbN (by norm_num) _ 101) fmCert_e32_pr
    exactBgsCover_D180 exactBgsCover_D180_zero exactBgsCover_D180_le_one exactBgsCover_D180_mono
    exactBgsCover_D180_le_Cs hm hn
  simpa only [Nat.cast_ofNat] using h

/-! ### 5. The concrete 2,899 B body model: `cov9` and `cover1 = exactBgsCover` -/

/-- Owner tree of layer `s` of a body: `uIdx` at `s = 0`, the layer `s - 1` leaf otherwise
(`Codebook.openOwner` on bodies). -/
def ownerOf (b : BgsBody) (s : Fin BGS_R) : Fin BGS_T :=
  if h : s.val = 0 then ⟨b.1.val, lt_of_lt_of_le b.1.isLt (by decide)⟩
  else b.2.1 ⟨s.val - 1, by omega⟩

theorem openOwner_toGD (p : Fin HT_INST) (b : BgsBody) (s : Fin BGS_R) :
    openOwner (toGD p b) s = ownerOf b s := rfl

/-- EXT-9's `bgsDigestCovered`, written on bodies at one position: every requirement of every layer is
covered by a prior in the target's owner tree (EXT-4's `priorCoversReq` on `d180Unrank` digits). -/
def cov9 (l : List BgsBody) (t : BgsBody) : Prop :=
  ∀ s : Fin BGS_R, ∀ i : Fin 7, ∃ h ∈ l, ownerOf h s = ownerOf t s ∧
    D180.BgsLocal.priorCoversReq (t.2.1 s, d180Unrank (t.2.2 s)) (h.2.1 s, d180Unrank (h.2.2 s)) i

theorem cov9_mono (l l' : List BgsBody) (b : BgsBody) (hsub : ∀ y ∈ l, y ∈ l') (h : cov9 l b) :
    cov9 l' b := by
  intro s i
  obtain ⟨h0, hh, ho, hc⟩ := h s i
  exact ⟨h0, hsub h0 hh, ho, hc⟩

theorem cov9_nil (b : BgsBody) : ¬ cov9 [] b := by
  intro h
  obtain ⟨_, hh, _⟩ := h ⟨0, by decide⟩ ⟨0, by decide⟩
  simp at hh

theorem toGD_pos_eq_iff (p p' : Fin HT_INST) (b b' : BgsBody) :
    (toGD p b).pos = (toGD p' b').pos ↔ p = p' := by
  constructor
  · intro h
    exact posEquiv.injective (Subtype.ext h)
  · rintro rfl; rfl

/-- On a single position, EXT-9's predicate is `cov9`. -/
theorem bgsDigestCovered_map_toGD (pos : Fin HT_INST) (l : List BgsBody) (t : BgsBody) :
    bgsDigestCovered (l.map (toGD pos)) (toGD pos t) ↔ cov9 l t := by
  unfold bgsDigestCovered bgsLayerCovered cov9
  refine forall_congr' fun s => forall_congr' fun i => ?_
  constructor
  · rintro ⟨h, hh, _, ho, hc⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hh
    exact ⟨b, hb, ho, hc⟩
  · rintro ⟨b, hb, ho, hc⟩
    exact ⟨toGD pos b, List.mem_map.mpr ⟨b, hb, rfl⟩, rfl, ho, hc⟩

theorem mem_bodiesAt {Pos Body : Type} [DecidableEq Pos] (p : Pos) (h : Body) :
    ∀ (t : List (Pos × Body)), h ∈ bodiesAt p t ↔ ∃ y ∈ t, y.1 = p ∧ y.2 = h := by
  intro t
  induction t with
  | nil => simp [bodiesAt]
  | cons x t ih =>
    unfold bodiesAt
    split_ifs with hx
    · constructor
      · intro hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact ⟨x, List.mem_cons.mpr (Or.inl rfl), hx, rfl⟩
        · obtain ⟨y, hy, h1, h2⟩ := ih.mp hm
          exact ⟨y, List.mem_cons_of_mem _ hy, h1, h2⟩
      · rintro ⟨y, hy, h1, rfl⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact List.mem_cons.mpr (Or.inl rfl)
        · exact List.mem_cons_of_mem _ (ih.mpr ⟨y, hy, h1, rfl⟩)
    · constructor
      · intro hm
        obtain ⟨y, hy, h1, h2⟩ := ih.mp hm
        exact ⟨y, List.mem_cons_of_mem _ hy, h1, h2⟩
      · rintro ⟨y, hy, h1, h2⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact absurd h1 hx
        · exact ih.mpr ⟨y, hy, h1, h2⟩

/-- **Locality (`hloc` of RHO-B3's `covered_transfer`)** for any position type embedded in the `HT_INST`
positions: EXT-9's `bgsDigestCovered` on assembled digests is `cov9` on the bodies at the target's position. -/
theorem bgsDigestCovered_loc {Pos : Type} [DecidableEq Pos] (ι : Pos → Fin HT_INST)
    (hι : Function.Injective ι) (t : List (Pos × BgsBody)) (x : Pos × BgsBody) :
    bgsDigestCovered (t.map (fun y => toGD (ι y.1) y.2)) (toGD (ι x.1) x.2) ↔
      cov9 (bodiesAt x.1 t) x.2 := by
  unfold bgsDigestCovered bgsLayerCovered cov9
  refine forall_congr' fun s => forall_congr' fun i => ?_
  constructor
  · rintro ⟨h, hh, hp, ho, hc⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hh
    have hyx : y.1 = x.1 := hι ((toGD_pos_eq_iff _ _ _ _).mp hp)
    exact ⟨y.2, (mem_bodiesAt x.1 y.2 t).mpr ⟨y, hy, hyx, rfl⟩, ho, hc⟩
  · rintro ⟨b, hb, ho, hc⟩
    obtain ⟨y, hy, hy1, rfl⟩ := (mem_bodiesAt x.1 b t).mp hb
    exact ⟨toGD (ι y.1) y.2, List.mem_map.mpr ⟨y, hy, rfl⟩,
      (toGD_pos_eq_iff _ _ _ _).mpr (congrArg ι hy1), ho, hc⟩

theorem sampleList_bgsBody (k : ℕ) : sampleList sampleBgsBody k = sampleBgsBodyList k := by
  induction k with
  | zero => simp only [sampleList, sampleBgsBodyList]
  | succ k ih => simp only [sampleList, sampleBgsBodyList, ih]

theorem probEvent_eq_ev_ind {α : Type} (mx : ProbComp α) (P : α → Prop) :
    Pr[P | mx] = expectedValue mx (fun x => VarDecomp.ind (P x)) := by
  rw [D180.Occ2899.probEvent_eq_expectedValue_indicator]
  refine congrArg (expectedValue mx) (funext fun x => ?_)
  by_cases h : P x <;> simp [Set.indicator, h, VarDecomp.ind]

/-- **RHO-B3's single-target cover is EXT-9's `exactBgsCover`** for the 2,899 B body sampler and `cov9`. -/
theorem cover1_eq_exactBgsCover (q : ℕ) : cover1 sampleBgsBody cov9 q = exactBgsCover q := by
  rw [← exactBgsCover_eq_list ⟨0, htInst_pos⟩ q, ← sampleList_bgsBody q]
  unfold cover1 cfun
  congr 1; funext pref
  rw [probEvent_eq_ev_ind]
  congr 1; funext tgt
  rw [show bgsDigestCovered (mkDigestsAt ⟨0, htInst_pos⟩ pref) (toGD ⟨0, htInst_pos⟩ tgt) = cov9 pref tgt from
    propext (bgsDigestCovered_map_toGD _ pref tgt)]

theorem cover1R_eq (q : ℕ) : cover1R sampleBgsBody cov9 q = exactBgsCover_D180 q := by
  unfold cover1R exactBgsCover_D180
  rw [cover1_eq_exactBgsCover]

/-! ### 6. `ProbComp` first moment on any uniform-position model with the 2,899 B body law -/

section Model

variable {Pos : Type} [Fintype Pos] [DecidableEq Pos] (posD : ProbComp Pos)

/-- Exact thinning (RHO-B3 `mean_covDen`): the expected coverage density of a fixed i.i.d. tape of length
`n` is the `Bin(n, 1/|Pos|)` average of `exactBgsCover_D180`. -/
theorem mean_covDen_eq_avg (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹)
    (hN1 : 1 ≤ Fintype.card Pos) (n : ℕ) :
    (expectedValue (sampleList (digestD posD sampleBgsBody) n) (covDen posD sampleBgsBody cov9)).toReal =
      avg (1 / (Fintype.card Pos : ℝ)) n exactBgsCover_D180 := by
  have hN0 : (0 : ℝ) < Fintype.card Pos := by exact_mod_cast (show 0 < Fintype.card Pos by omega)
  have hp0 : 0 ≤ 1 / (Fintype.card Pos : ℝ) := by positivity
  have hp1 : 1 / (Fintype.card Pos : ℝ) ≤ 1 := by rw [div_le_one hN0]; exact_mod_cast hN1
  have hc1 : cover1 sampleBgsBody cov9 = fun k => ENNReal.ofReal (cover1R sampleBgsBody cov9 k) :=
    funext fun k => (ENNReal.ofReal_toReal (cover1_ne_top sampleBgsBody k)).symm
  rw [mean_covDen posD sampleBgsBody cov9 hpos hN1, hc1, wN_eq hN1, c1N_eq hN1,
    eAvg1_ofReal hp0 hp1 n _ (cover1R_nonneg sampleBgsBody),
    ENNReal.toReal_ofReal (avg_nonneg' hp0 hp1 n (cover1R_nonneg sampleBgsBody))]
  congr 1; funext k; exact cover1R_eq k

theorem firstMoment_cap_cov (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹)
    (hN : INST_COV ≤ Fintype.card Pos) {n : ℕ} (hn : n ≤ N_CAP) :
    (expectedValue (sampleList (digestD posD sampleBgsBody) n) (covDen posD sampleBgsBody cov9)).toReal ≤
      (181016756705495 : ℝ) / 2 ^ 160 := by
  rw [mean_covDen_eq_avg posD hpos (le_trans (by unfold INST_COV; norm_num) hN)]
  exact occ_cap_cov hN hn

theorem firstMoment_e32_cov (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹)
    (hN : INST_COV ≤ Fintype.card Pos) {n : ℕ} (hn : n ≤ N_E32) :
    (expectedValue (sampleList (digestD posD sampleBgsBody) n) (covDen posD sampleBgsBody cov9)).toReal ≤
      (183827651731369 : ℝ) / 2 ^ 160 := by
  rw [mean_covDen_eq_avg posD hpos (le_trans (by unfold INST_COV; norm_num) hN)]
  exact occ_e32_cov hN hn

theorem firstMoment_cap_pr (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹)
    (hN : M_PR ≤ Fintype.card Pos) {n : ℕ} (hn : n ≤ N_CAP) :
    (expectedValue (sampleList (digestD posD sampleBgsBody) n) (covDen posD sampleBgsBody cov9)).toReal ≤
      (203981751913282 : ℝ) / 2 ^ 160 := by
  rw [mean_covDen_eq_avg posD hpos (le_trans (by unfold M_PR; norm_num) hN)]
  exact occ_cap_pr hN hn

theorem firstMoment_e32_pr (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹)
    (hN : M_PR ≤ Fintype.card Pos) {n : ℕ} (hn : n ≤ N_E32) :
    (expectedValue (sampleList (digestD posD sampleBgsBody) n) (covDen posD sampleBgsBody cov9)).toReal ≤
      (207162732006069 : ℝ) / 2 ^ 160 := by
  rw [mean_covDen_eq_avg posD hpos (le_trans (by unfold M_PR; norm_num) hN)]
  exact occ_e32_pr hN hn

end Model

end ShrincsGolfCandidate.Bgs4.Ext2899.Ext12
