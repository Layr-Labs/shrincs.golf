import ShrincsGolfCandidate.Bgs4.Ext2899.Ext12.OccCap2899
import ShrincsGolfCandidate.Bgs4.Ext2899.Ext12.PairGridV5

/-! The two-target coverage probability is the normalized count of covered ordered pairs. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.Ext12

open OracleComp OracleComp.EvalDist
open ShrincsGolfCandidate.Ext2899.RhoB3
open ShrincsGolfCandidate.Ext2899.RhoB3.VarDecomp (sampleList pairCover pairCoverR cfun ev_sampleList_zero
  ev_sampleList_succ)
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Ext2899.Occ2899
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ2899 (BgsBody sampleBgsBody sampleVec probOutput_sampleVec
  probOutput_sampleBgsBody)
open scoped ENNReal BigOperators

/-- The weight of one uniform body: `(2^49 · 1120^9)⁻¹`. -/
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

theorem ind_mul_ind (A B : Prop) :
    VarDecomp.ind A * VarDecomp.ind B = VarDecomp.ind (A ∧ B) := by
  unfold VarDecomp.ind
  by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]

theorem sq_sum_eq (f : BgsBody → ℝ≥0∞) :
    (∑ b : BgsBody, wB * f b) ^ 2 = wB ^ 2 * ∑ t1 : BgsBody, ∑ t2 : BgsBody, f t1 * f t2 := by
  rw [← Finset.mul_sum, mul_pow, sq (∑ b : BgsBody, f b), Finset.sum_mul_sum]


/-- The number of prior tapes and target pairs for which both targets are covered. -/
noncomputable def pairCountV5 (q : ℕ) : ℕ := by
  classical
  exact ∑ v : Fin q → BgsBody, ∑ t1 : BgsBody, ∑ t2 : BgsBody,
    if cov9 (List.ofFn v) t1 ∧ cov9 (List.ofFn v) t2 then 1 else 0

theorem pairCount_cast (q : ℕ) :
    (pairCountV5 q : ℝ≥0∞) = ∑ v : Fin q → BgsBody, ∑ t1 : BgsBody, ∑ t2 : BgsBody,
      VarDecomp.ind (cov9 (List.ofFn v) t1) * VarDecomp.ind (cov9 (List.ofFn v) t2) := by
  classical
  unfold pairCountV5
  push_cast
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun t1 _ => Finset.sum_congr rfl fun t2 _ => ?_
  rw [ind_mul_ind]
  unfold VarDecomp.ind
  split_ifs <;> simp

theorem pairCover_eq_count (q : ℕ) :
    pairCover sampleBgsBody cov9 q = wB ^ (q + 2) * (pairCountV5 q : ℝ≥0∞) := by
  unfold pairCover cfun
  rw [ev_sampleList_eq_sum]
  simp only [ev_bgsBody_eq_sum, sq_sum_eq]
  rw [pairCount_cast q, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← mul_assoc, ← pow_add]

theorem wB_toReal : wB.toReal = ((2 : ℝ) ^ 49 * (BGS_NK : ℝ) ^ 9)⁻¹ := by
  rw [wB, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_natCast]
  norm_num

theorem pairCoverR_eq (q : ℕ) :
    pairCoverR sampleBgsBody cov9 q = (pairCountV5 q : ℝ) / ((2 : ℝ) ^ 49 * BGS_NK ^ 9) ^ (q + 2) := by
  unfold pairCoverR
  rw [pairCover_eq_count, ENNReal.toReal_mul, ENNReal.toReal_pow, wB_toReal, ENNReal.toReal_natCast,
    div_eq_mul_inv, inv_pow, mul_comm]

/-- At each load in the grid, both targets are covered with probability
    at most the corresponding fixed-point upper bound. -/
abbrev HB2Hyp : Prop :=
  ∀ q ∈ V5PairGrid.grid, pairCoverR sampleBgsBody cov9 q ≤
    (V5PairGrid.numerator q : ℝ) / Fable.T1.PairDP.V5.scale

end ShrincsGolfCandidate.Bgs4.Ext2899.Ext12
