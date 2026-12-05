import ShrincsGolfCandidate.Bgs4.CarryGame.CapTransport
import ShrincsGolfCandidate.Bgs4.CarryGame.Sign

namespace ShrincsGolfCandidate.Bgs4.CarryGame.CapReduce
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4 Scheme Wire Budgets Security.FiniteTable
open Ext2899.BlindGame2899
open scoped ENNReal BigOperators
set_option maxHeartbeats 1200000
set_option maxRecDepth 65536
attribute [local irreducible] Security.FiniteTable.footprint Budgets.footprint Security.FiniteTable.tableDraw Budgets.tableDraw Security.FiniteTable.extend Budgets.extend CarryScheme.signIdeal CarryScheme.signIdealPlain CapTransport.oldSigns

theorem trimmed_ideal_le_plain (adv : Adversary bgs4Sizes) (Q : Nat) :
    Pr[= true | (simulateQ shared (gameTrimmed CarryScheme.idealProgram Q adv)).run' ∅] ≤
      Pr[= true | (simulateQ shared (gameTrimmed (progWith signPlain) Q adv)).run' ∅] +
        ENNReal.ofReal ((1 / 2 : ℝ) ^ 135) := by
  have hsplit : ∀ (progs : Programs bgs4Sizes),
      Pr[= true | (simulateQ shared (gameTrimmed progs Q adv)).run' ∅] =
        ∑' sk : SecretKey, Pr[= sk | ($ᵗ SecretKey : ProbComp SecretKey)] *
          Pr[fun b => b = true | (simulateQ shared (gameTrimmedWithSk progs Q adv sk)).run' ∅] := by
    intro progs
    rw [← probEvent_eq_eq_probOutput]
    unfold gameTrimmed
    rw [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
    have hsk : (simulateQ shared (liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp World SecretKey)).run ∅ =
        (fun sk => (sk, ∅)) <$> ($ᵗ SecretKey : ProbComp SecretKey) := by
      rfl
    rw [hsk, map_eq_pure_bind, bind_assoc]
    simp only [pure_bind, probEvent_bind_eq_tsum]
    rfl
  rw [hsplit CarryScheme.idealProgram, hsplit (progWith signPlain)]
  have hper : ∀ sk : SecretKey,
      Pr[fun b => b = true | (simulateQ shared (gameTrimmedWithSk CarryScheme.idealProgram Q adv sk)).run' ∅] ≤
        Pr[fun b => b = true | (simulateQ shared (gameTrimmedWithSk (progWith signPlain) Q adv sk)).run' ∅] +
          ENNReal.ofReal ((1 / 2 : ℝ) ^ 135) := by
    intro sk
    let D := Security.FiniteTable.footprint (gameTrimmedWithSk CarryScheme.idealProgram Q adv sk) ∪
             Security.FiniteTable.footprint (gameTrimmedWithSk (progWith signPlain) Q adv sk) ∪
             (Q_fts ∪ Q_ht ∪ CapTransport.oldSigns sk)
    have h1 : Security.FiniteTable.footprint (gameTrimmedWithSk CarryScheme.idealProgram Q adv sk) ⊆ D := by
      intro q hq; exact Finset.mem_union_left _ (Finset.mem_union_left _ hq)
    have h2 : Security.FiniteTable.footprint (gameTrimmedWithSk (progWith signPlain) Q adv sk) ⊆ D := by
      intro q hq; exact Finset.mem_union_left _ (Finset.mem_union_right _ hq)
    have hFts : Q_fts ⊆ D := fun q hq => Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ hq))
    have hHt : Q_ht ⊆ D := fun q hq => Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ hq))
    have hOld : CapTransport.oldSigns sk ⊆ D := fun q hq => Finset.mem_union_right _ (Finset.mem_union_right _ hq)
    refine (_root_.ShrincsGolfCandidate.Bgs4.Ext2899.CapReduce.shared_event_add_le _ _ (fun b => b = true) D h1 h2
      (fun g => ∃ msg, evalWithAnswerFn (Security.FiniteTable.extend D ∅ g) (CarryScheme.signIdeal (sk, msg)) ≠
        evalWithAnswerFn (Security.FiniteTable.extend D ∅ g) (CarryScheme.signIdealPlain (sk, msg)))
      (fun g hnot => by
        apply _root_.ShrincsGolfCandidate.Bgs4.Ext2899.CapReduce.gameTrimmedWithSk_eq_of_sign_agree CarryScheme.idealProgram (progWith signPlain)
        · unfold CarryScheme.idealProgram progWith; rfl
        · unfold CarryScheme.idealProgram progWith; rfl
        · intro msg; by_contra hne; exact hnot ⟨msg, hne⟩)).trans ?_
    exact add_le_add le_rfl (CapTransport.prob_exists_ne sk D hFts hHt hOld)
  calc ∑' sk : SecretKey, Pr[= sk | ($ᵗ SecretKey : ProbComp SecretKey)] *
          Pr[fun b => b = true | (simulateQ shared (gameTrimmedWithSk CarryScheme.idealProgram Q adv sk)).run' ∅]
      ≤ ∑' sk : SecretKey, Pr[= sk | ($ᵗ SecretKey : ProbComp SecretKey)] *
          (Pr[fun b => b = true | (simulateQ shared (gameTrimmedWithSk (progWith signPlain) Q adv sk)).run' ∅] +
            ENNReal.ofReal ((1 / 2 : ℝ) ^ 135)) :=
        ENNReal.tsum_le_tsum fun sk => mul_le_mul' le_rfl (hper sk)
    _ = (∑' sk : SecretKey, Pr[= sk | ($ᵗ SecretKey : ProbComp SecretKey)] *
          Pr[fun b => b = true | (simulateQ shared (gameTrimmedWithSk (progWith signPlain) Q adv sk)).run' ∅]) +
        (∑' sk : SecretKey, Pr[= sk | ($ᵗ SecretKey : ProbComp SecretKey)]) * ENNReal.ofReal ((1 / 2 : ℝ) ^ 135) := by
        simp_rw [mul_add]; rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
    _ ≤ _ := by
        gcongr
        exact mul_le_of_le_one_left (by simp) tsum_probOutput_le_one

end ShrincsGolfCandidate.Bgs4.CarryGame.CapReduce
