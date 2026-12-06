import ShrincsGolfCandidate.Bgs4.Ext2899.OccBody2899
import ShrincsGolfCandidate.RhoB2.DeBruijnCoverage

/-! Identification of the exact owner trace with the scheme's accepted body experiment. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ2899

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.RhoB2.DeBruijn
open ShrincsGolfCandidate.Bgs4.Ext2899.Occ2899 (kr9)
open TransitionAverage
open scoped ENNReal BigOperators
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

def bodyDigits (k : Fin BGS_NK) : Codebook.BgsDigits := Codebook.bgsUnrank (kr9 k)

theorem ownerAt_eq (b : BgsBody) (s : ℕ) :
    ownerAt b.1.val (fun j : Fin 9 => (b.2.1 j,b.2.2 j)) s =
      Bgs4.Codebook.bgsOwnerAt b.1.val b.2.1 s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [ownerAt, Bgs4.Codebook.bgsOwnerAt, ih]
    by_cases h : s < 9 <;> simp [OwnerTransition.next, OwnerTransition.tag, BGS_R, BGS_F, BGS_T, h]

theorem coversBodies_iff {q k : ℕ} (priors : Fin q → BgsBody) (targets : Fin k → BgsBody) :
    coversBodies bodyDigits priors targets ↔
      ∀ t : Fin k, ∀ s : Fin BGS_R, ∀ i : Fin 6, ∃ a : Fin q,
        (Bgs4.Codebook.bgsOwnerAt (priors a).1.val (priors a).2.1 s.val =
          Bgs4.Codebook.bgsOwnerAt (targets t).1.val (targets t).2.1 s.val) ∧
        BgsLocal.priorCoversReq ((targets t).2.1 s, bodyDigits ((targets t).2.2 s))
          ((priors a).2.1 s, bodyDigits ((priors a).2.2 s)) i := by
  unfold coversBodies
  rw [coversTrace_iff]
  simp only [coversLayer, bodyLayers, ownerAt_eq]
  exact forall_comm

theorem uniformBody_mass (b : BgsBody) :
    ratToENNReal (uniformMass Body b) = Pr[= b | sampleBgsBody] := by
  have hcard : Fintype.card Body = 2 ^ 49 * BGS_NK ^ 9 := by
    simp only [Body, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    norm_num [BGS_O, BGS_T, BGS_R]
    ring
  have hpos : (0 : ℝ) < (Fintype.card Body : ℝ) := by rw [hcard]; unfold BGS_NK; positivity
  rw [probOutput_sampleBgsBody]
  unfold ratToENNReal uniformMass
  rw [Rat.cast_inv, Rat.cast_natCast, ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_natCast, hcard]
  push_cast
  norm_num

theorem body_product_expected (q : ℕ) (f : (Fin q → Body) → ℚ) (hf : ∀ v, 0 ≤ f v) :
    ratToENNReal (productMean (fun _ : Fin q => uniformMass Body) f) =
      expectedValue (sampleVec sampleBgsBody q) (fun v => ratToENNReal (f v)) := by
  classical
  have hp : ∀ b : BgsBody, 0 ≤ uniformMass Body b := by intro b; unfold uniformMass; positivity
  have hwt (v : Fin q → BgsBody) : 0 ≤ ∏ i : Fin q, uniformMass Body (v i) :=
    Finset.prod_nonneg fun _ _ => hp _
  unfold productMean
  rw [ratToENNReal_sum _ _ (fun v _ => mul_nonneg (hwt v) (hf v)), expectedValue_def, tsum_fintype]
  apply Finset.sum_congr rfl
  intro v _
  rw [ratToENNReal_mul (hwt v), probOutput_sampleVec]
  congr 1
  have hprod : ∀ s : Finset (Fin q),
      ratToENNReal (∏ i ∈ s, uniformMass Body (v i)) = ∏ i ∈ s, Pr[= v i | sampleBgsBody] := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [ratToENNReal]
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi,
        ratToENNReal_mul (hp _), uniformBody_mass, ih]
  exact hprod _

theorem productBody_nonneg {q : ℕ} (f : (Fin q → Body) → ℚ) (hf : ∀ v, 0 ≤ f v) :
    0 ≤ productMean (fun _ : Fin q => uniformMass Body) f := by
  apply Finset.sum_nonneg
  intro v _
  exact mul_nonneg (Finset.prod_nonneg fun _ _ => by unfold uniformMass; positivity) (hf _)

theorem exactBgsCover_eq_initialRun (q : ℕ) :
    exactBgsCover q = ratToENNReal (initialRun q 1 bodyDigits) := by
  classical
  rw [initialRun_eq_bodyMean,
    body_product_expected 1 _ (fun t => productBody_nonneg _ (fun _ => by positivity))]
  have hg (t : Fin 1 → Body) (v : Fin q → Body) :
      0 ≤ (if coversBodies bodyDigits v t then (1 : ℚ) else 0) := by
    split_ifs <;> norm_num
  simp_rw [body_product_expected q _ (hg _)]
  simp only [sampleVec, expectedValue_bind, expectedValue_pure]
  unfold exactBgsCover
  rw [expectedValue_comm']
  apply expectedValue_congr_fun
  intro b
  apply expectedValue_congr_fun
  intro v
  have htarget : (Fin.cons b Fin.elim0 : Fin 1 → Body) = fun _ => b := by
    funext j
    rw [Fin.eq_zero j]
    rfl
  rw [htarget]
  simp only [coversBodies_iff, Fin.forall_fin_one, bodyDigits]
  split_ifs <;> simp [ratToENNReal]

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ2899
