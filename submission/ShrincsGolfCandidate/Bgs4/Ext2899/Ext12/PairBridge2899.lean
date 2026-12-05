import ShrincsGolfCandidate.Bgs4.Ext2899.Ext12.OccCap2899
import ShrincsGolfCandidate.RhoB2.PairD180

/-!
# EXT-12 · `PairBridge2899`: RHO-B2's `exactPairCover` **is** RHO-B3's `pairCover` for the 2,883 B (`9L5`) digest

RHO-B3's `var_covDen_le_*` consume Bridge 2 as
`hB2 : ∀ q, 1 ≤ q → q ≤ 104 → pairCoverR bd cov q ≤ pairNum q / pairDen q`, with
`pairCover bd cov q = E_{l ← sampleList bd q}[(E_{b ← bd}[ind (cov l b)])²]` (a `ProbComp` expectation).
RHO-B2 proves `exactPairCover dig 16 q ≤ pairNum q / pairDen q`, where
`exactPairCover dig U q = pairCount dig U q / |Body U C|^(q+2)` is a flat count over `(priors, t₁, t₂)` with
RHO-B2's `coveredBy`.

`pairCoverR_eq` proves, for the concrete 2,883 B body sampler (`sampleBgsBody`, EXT-9) and coverage predicate
(`cov9` = EXT-9's `bgsDigestCovered` on bodies), with `C = Fin 2300`, `dig9 c i = (d180Unrank c i).val`:

  `pairCoverR sampleBgsBody cov9 q = exactPairCover dig9 16 q`   (every `q`, exact; `U = BGS_O = 16`).

The two models agree because (i) `sampleList` of a uniform body is uniform on `Fin q → BgsBody` (weights
`(2^49 · 2300^9)^-q`), (ii) `cov9 (List.ofFn v) t ↔ coveredBy dig9 v t` (`bodyOwnerNat` matches
RHO-B2's Butterfly `openOwnerNat`, and EXT-4's `priorCoversReq` on `d180Unrank` digits matches
RHO-B2's `req dig9`), and (iii) `|Body 16 (Fin 2300)| = 16 · (32 · 2300)^9 = 2^49 · 2300^9`.

So `hB2` reduces to RHO-B2's remaining hypothesis, `TKSound dig9` (or RHO-B1's `TablesSound` + `KernelFold`):
`hB2_of_TKSound`, `hB2_of_tables`.  No `sorry`, no `admit`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.Ext12

open OracleComp OracleComp.EvalDist
open ShrincsGolfCandidate.Ext2899.RhoB3
open ShrincsGolfCandidate.Ext2899.RhoB3.VarDecomp (sampleList pairCover pairCoverR cfun ev_sampleList_zero
  ev_sampleList_succ)
open ShrincsGolfCandidate.Fable.T1.PairDP (pairNum pairDen)
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Ext2899.Occ2899
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ2899 (BgsBody sampleBgsBody sampleVec probOutput_sampleVec
  probOutput_sampleBgsBody)
open scoped ENNReal BigOperators

/-- RHO-B2's digit map for the 2,883 B (`9L5`) codebook: `C = Fin 2300`, `6` digits of the unranked codeword. -/
def dig9 (c : Fin BGS_NK) (i : Fin 6) : ℕ := (d180Unrank c i).val

/-! ### 1. Uniform sums -/

/-- The weight of one uniform body: `(2^49 · 2300^9)⁻¹`. -/
noncomputable def wB : ℝ≥0∞ := ((2 ^ 49 : ℝ≥0∞) * (BGS_NK : ℝ≥0∞) ^ 9)⁻¹

theorem ev_bgsBody_eq_sum (G : BgsBody → ℝ≥0∞) :
    expectedValue sampleBgsBody G = ∑ b : BgsBody, wB * G b := by
  rw [expectedValue_def, tsum_fintype]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [probOutput_sampleBgsBody]; rfl

theorem ev_sampleList_eq_vec {α : Type} (bd : ProbComp α) :
    ∀ (q : ℕ) (F : List α → ℝ≥0∞),
      expectedValue (sampleList bd q) F = expectedValue (sampleVec bd q) (fun v => F (List.ofFn v))
  | 0, F => by simp [sampleList, sampleVec, expectedValue_pure]
  | q + 1, F => by
      simp only [sampleList, sampleVec, expectedValue_bind, expectedValue_pure]
      refine congrArg (expectedValue bd) (funext fun x => ?_)
      rw [ev_sampleList_eq_vec bd q (fun xs => F (x :: xs))]
      refine congrArg (expectedValue (sampleVec bd q)) (funext fun v => ?_)
      rw [List.ofFn_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]

theorem ev_sampleList_eq_sum (q : ℕ) (F : List BgsBody → ℝ≥0∞) :
    expectedValue (sampleList sampleBgsBody q) F = ∑ v : Fin q → BgsBody, wB ^ q * F (List.ofFn v) := by
  rw [ev_sampleList_eq_vec, expectedValue_def, tsum_fintype]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [probOutput_sampleVec]
  simp only [probOutput_sampleBgsBody, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

/-! ### 2. `cov9` on a vector of priors is RHO-B2's `coveredBy dig9` -/

theorem bodyOwnerNat_eq_openOwnerNat (b : BgsBody) :
    ∀ k : ℕ, D180.Occ2899.bodyOwnerNat b k = RhoB2.openOwnerNat (U := 16) b k
  | 0 => rfl
  | k + 1 => by
      simp only [D180.Occ2899.bodyOwnerNat, RhoB2.openOwnerNat]
      change (if h : k < BGS_R then (b.2.1 ⟨k, h⟩).val + 32 * (D180.Occ2899.bodyOwnerNat b k % 4) else 0) =
        (if h : k < 9 then (b.2.1 ⟨k, h⟩).val + 32 * (RhoB2.openOwnerNat (U := 16) b k % 4) else 0)
      rw [bodyOwnerNat_eq_openOwnerNat b k]
      rfl

theorem ownerOf_eq_iff (h t : BgsBody) (s : Fin BGS_R) :
    ownerOf h s = ownerOf t s ↔
      RhoB2.openOwnerNat (U := 16) h s.val = RhoB2.openOwnerNat (U := 16) t s.val := by
  unfold ownerOf D180.Occ2899.bodyOwner
  simp only [Fin.ext_iff, bodyOwnerNat_eq_openOwnerNat]

theorem priorCoversReq_iff_req (t h : BgsBody) (s : Fin BGS_R) (i : Fin 6) :
    D180.BgsLocal.priorCoversReq (t.2.1 s, d180Unrank (t.2.2 s)) (h.2.1 s, d180Unrank (h.2.2 s)) i ↔
      RhoB2.req dig9 (t.2.1 s, t.2.2 s) (h.2.1 s, h.2.2 s) i := by
  simp only [D180.BgsLocal.priorCoversReq, D180.BgsLocal.divergesAt, D180.BgsLocal.sharesPrefix,
    RhoB2.req, RhoB2.reqV, RhoB2.divergesAt, RhoB2.sharesPrefix, dig9]

theorem mem_ofFn_iff {α : Type} {q : ℕ} (v : Fin q → α) (h : α) : h ∈ List.ofFn v ↔ ∃ a, v a = h := by
  simp [List.mem_ofFn]

theorem cov9_ofFn_iff {q : ℕ} (v : Fin q → BgsBody) (t : BgsBody) :
    cov9 (List.ofFn v) t ↔ RhoB2.coveredBy dig9 (U := 16) v t := by
  unfold cov9 RhoB2.coveredBy RhoB2.coveredAtLayer
  refine forall_congr' fun s => forall_congr' fun i => ?_
  constructor
  · rintro ⟨h, hh, ho, hc⟩
    obtain ⟨a, rfl⟩ := (mem_ofFn_iff v h).mp hh
    exact ⟨a, (ownerOf_eq_iff _ _ _).mp ho, (priorCoversReq_iff_req _ _ _ _).mp hc⟩
  · rintro ⟨a, ho, hc⟩
    exact ⟨v a, (mem_ofFn_iff v (v a)).mpr ⟨a, rfl⟩,
      (ownerOf_eq_iff _ _ _).mpr ho, (priorCoversReq_iff_req _ _ _ _).mpr hc⟩

/-! ### 3. The identity -/

theorem ind_mul_ind (A B : Prop) :
    VarDecomp.ind A * VarDecomp.ind B = VarDecomp.ind (A ∧ B) := by
  unfold VarDecomp.ind
  by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]

theorem sq_sum_eq (f : BgsBody → ℝ≥0∞) :
    (∑ b : BgsBody, wB * f b) ^ 2 = wB ^ 2 * ∑ t1 : BgsBody, ∑ t2 : BgsBody, f t1 * f t2 := by
  rw [← Finset.mul_sum, mul_pow, sq (∑ b : BgsBody, f b), Finset.sum_mul_sum]

theorem pairCount_cast (q : ℕ) :
    (RhoB2.pairCount dig9 16 q : ℝ≥0∞) = ∑ v : Fin q → BgsBody, ∑ t1 : BgsBody, ∑ t2 : BgsBody,
      VarDecomp.ind (cov9 (List.ofFn v) t1) * VarDecomp.ind (cov9 (List.ofFn v) t2) := by
  unfold RhoB2.pairCount
  push_cast
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun t1 _ => Finset.sum_congr rfl fun t2 _ => ?_
  rw [ind_mul_ind]
  unfold VarDecomp.ind
  have hiff := and_congr (cov9_ofFn_iff v t1) (cov9_ofFn_iff v t2)
  by_cases h : RhoB2.coveredBy dig9 (U := 16) v t1 ∧ RhoB2.coveredBy dig9 (U := 16) v t2
  · rw [if_pos h, if_pos (hiff.mpr h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mp h'))]

theorem pairCover_eq_count (q : ℕ) :
    pairCover sampleBgsBody cov9 q = wB ^ (q + 2) * (RhoB2.pairCount dig9 16 q : ℝ≥0∞) := by
  unfold pairCover cfun
  rw [ev_sampleList_eq_sum]
  simp only [ev_bgsBody_eq_sum, sq_sum_eq]
  rw [pairCount_cast q, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← mul_assoc, ← pow_add]

instance : Nonempty (Fin BGS_NK) := ⟨⟨0, by unfold BGS_NK BGS_NP; norm_num⟩⟩

theorem card_bgsBody : Fintype.card (RhoB2.Body 16 (Fin BGS_NK)) = 2 ^ 49 * BGS_NK ^ 9 := by
  rw [RhoB2.card_body, Fintype.card_fin]; unfold BGS_NK BGS_NP; norm_num

theorem wB_toReal : wB.toReal = ((2 : ℝ) ^ 49 * (BGS_NK : ℝ) ^ 9)⁻¹ := by
  unfold wB
  rw [ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_natCast]
  norm_num

/-- **Bridge 2 identification.** -/
theorem pairCoverR_eq (q : ℕ) : pairCoverR sampleBgsBody cov9 q = RhoB2.exactPairCover dig9 16 q := by
  unfold pairCoverR RhoB2.exactPairCover RhoB2.pairCoverQ
  rw [pairCover_eq_count, ENNReal.toReal_mul, ENNReal.toReal_pow, wB_toReal, ENNReal.toReal_natCast,
    card_bgsBody]
  push_cast
  rw [div_eq_mul_inv, inv_pow, mul_comm]
  norm_num

/-- **`hB2` from RHO-B2's kernel soundness.** -/
theorem hB2_of_TKSound (hT : RhoB2.TKSound dig9) :
    ∀ q, 1 ≤ q → q ≤ 104 →
      pairCoverR sampleBgsBody cov9 q ≤ (pairNum q : ℝ) / pairDen q := by
  intro q _ _
  rw [pairCoverR_eq]
  exact RhoB2.exactPairCover_le_tkD180 dig9 hT q

/-- **`hB2` from RHO-B1's certified tables** (`TablesSound` + `KernelFold`, RHO-B2's table form). -/
theorem hB2_of_tables (fUb f2Ub : ℕ → ℕ → ℕ) (JUb F3Ub : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hTS : RhoB2.TablesSound dig9 96 fUb f2Ub JUb F3Ub)
    (hKF : RhoB2.KernelFold fUb f2Ub JUb F3Ub) :
    ∀ q, 1 ≤ q → q ≤ 104 →
      pairCoverR sampleBgsBody cov9 q ≤ (pairNum q : ℝ) / pairDen q := by
  intro q _ _
  rw [pairCoverR_eq]
  exact RhoB2.exactPairCover_le_tkD180_tables dig9 fUb f2Ub JUb F3Ub hTS hKF q

end ShrincsGolfCandidate.Bgs4.Ext2899.Ext12
