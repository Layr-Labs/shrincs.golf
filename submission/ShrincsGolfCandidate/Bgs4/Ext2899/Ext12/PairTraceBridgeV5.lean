import ShrincsGolfCandidate.Bgs4.Ext2899.Ext12.PairBridge2899
import ShrincsGolfCandidate.Bgs4.Ext2899.OccTraceBridgeV5

/-! The two-target exact recurrence agrees with the second-moment experiment. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.Ext12

open OracleComp OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ2899
open ShrincsGolfCandidate.Bgs4.Ext2899.Occ2899 (d180Unrank_eq_kr9)
open ShrincsGolfCandidate.RhoB2.DeBruijn
open ShrincsGolfCandidate.Ext2899.RhoB3.VarDecomp
open scoped ENNReal BigOperators
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
attribute [local irreducible] d180Unrank bodyDigits

theorem coversBodies_cov9 {q k : ℕ} (v : Fin q → BgsBody) (targets : Fin k → BgsBody) :
    coversBodies bodyDigits v targets ↔ ∀ t : Fin k, cov9 (List.ofFn v) (targets t) := by
  rw [coversBodies_iff]
  unfold cov9
  apply forall_congr' fun t => forall_congr' fun s => forall_congr' fun i => ?_
  have hr (b : BgsBody) : d180Unrank (b.2.2 s) = bodyDigits (b.2.2 s) := by
    unfold bodyDigits
    exact d180Unrank_eq_kr9 _
  constructor
  · rintro ⟨a, hown, hc⟩
    refine ⟨v a, List.mem_ofFn.mpr ⟨a, rfl⟩, Fin.ext hown, ?_⟩
    rwa [hr, hr]
  · rintro ⟨b, hb, hown, hc⟩
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hb
    refine ⟨a, congrArg Fin.val hown, ?_⟩
    rwa [hr, hr] at hc

theorem pairCover_eq_initialRun (q : ℕ) :
    pairCover sampleBgsBody cov9 q = ratToENNReal (initialRun q 2 bodyDigits) := by
  classical
  rw [pairCover_eq_both, ev_sampleList_eq_vec, initialRun_eq_bodyMean,
    body_product_expected 2 _ (fun t => productBody_nonneg _ (fun _ => by positivity))]
  have hg (t : Fin 2 → Body) (v : Fin q → Body) :
      0 ≤ (if coversBodies bodyDigits v t then (1 : ℚ) else 0) := by
    split_ifs <;> norm_num
  simp_rw [body_product_expected q _ (hg _)]
  simp only [sampleVec, expectedValue_bind, expectedValue_pure]
  rw [expectedValue_comm' (sampleVec sampleBgsBody q) sampleBgsBody]
  apply expectedValue_congr_fun
  intro t₁
  rw [expectedValue_comm' (sampleVec sampleBgsBody q) sampleBgsBody]
  apply expectedValue_congr_fun
  intro t₂
  apply expectedValue_congr_fun
  intro v
  simp only [coversBodies_cov9, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.forall_fin_zero, and_true, ind]
  by_cases h₁ : cov9 (List.ofFn v) t₁ <;> by_cases h₂ : cov9 (List.ofFn v) t₂ <;>
    simp [ratToENNReal, h₁, h₂]

theorem pairCoverR_eq_initialRun (q : ℕ) :
    pairCoverR sampleBgsBody cov9 q = (initialRun q 2 bodyDigits : ℝ) := by
  unfold pairCoverR
  rw [pairCover_eq_initialRun, ratToENNReal, ENNReal.toReal_ofReal]
  exact_mod_cast (show 0 ≤ initialRun q 2 bodyDigits by
    rw [initialRun_eq_bodyMean]
    exact productBody_nonneg _ (fun _ => productBody_nonneg _ (fun _ => by positivity)))

end ShrincsGolfCandidate.Bgs4.Ext2899.Ext12
