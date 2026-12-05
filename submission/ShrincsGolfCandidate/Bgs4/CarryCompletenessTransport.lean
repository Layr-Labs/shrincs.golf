import ShrincsGolfCandidate.Bgs4.CarryCompletenessBound
import ShrincsGolfCandidate.Bgs4.CarryGame.CapTransport

namespace ShrincsGolfCandidate.Bgs4.CarryCompleteness
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4 Scheme Wire
open CarryGame.CapTransport
open Security.FiniteTable
open scoped ENNReal BigOperators
set_option maxRecDepth 4000
set_option maxHeartbeats 400000
attribute [local irreducible] Budgets.extend Budgets.tableDraw Security.FiniteTable.extend
  Security.FiniteTable.tableDraw Scheme.signIdeal CarryScheme.signIdeal

/-- The strict carry is a permutation of the finite H_MSG table, even after
fixing the key-dependent top tree. Thus all-message failure has the old bound. -/
theorem prob_exists_carry_none (sk : SecretKey) (Dbase : Finset Query)
    (hold : oldSigns sk ⊆ Dc sk Dbase) :
    Pr[fun g : Dc sk Dbase → BitVec 256 => ∃ msg,
      evalWithAnswerFn (extend (Dc sk Dbase) ∅ g) (CarryScheme.signIdeal (sk,msg)) = none |
      tableDraw (Dc sk Dbase)] ≤ FAILURE := by
  classical
  let D := Dc sk Dbase
  let Bad := fun g : D → BitVec 256 => ∃ msg,
    evalWithAnswerFn (extend D ∅ g) (Scheme.signIdeal (sk,msg)) = none
  have hm : Pr[fun g : D → BitVec 256 => ∃ msg,
      evalWithAnswerFn (extend D ∅ g) (CarryScheme.signIdeal (sk,msg)) = none | tableDraw D] ≤
      Pr[fun g => Bad (trans D (skSeedOf sk) g) | tableDraw D] := by
    apply probEvent_mono
    rintro g _ ⟨msg, hf⟩
    refine ⟨msg, ?_⟩
    rw [eval_trans D (skSeedOf sk) g _ ((old_signs_sub sk msg).1.trans hold)]
    rw [CarrySignTop.eval_sign, Option.map_eq_none_iff] at hf
    exact hf
  rw [prob_trans] at hm
  apply hm.trans
  have he (g : D → BitVec 256) : Budgets.extend D ∅ g = Security.FiniteTable.extend D ∅ g := by
    unfold Budgets.extend Security.FiniteTable.extend
    rfl
  have hb := prob_exists_sign_none sk Dbase
  change Pr[fun g : D → BitVec 256 => ∃ msg, evalWithAnswerFn (Budgets.extend D ∅ g)
    (Scheme.signIdeal (sk,msg)) = none | Budgets.tableDraw D] ≤ FAILURE at hb
  simp_rw [he] at hb
  simpa only [D, Bad,
    Budgets.tableDraw, Security.FiniteTable.tableDraw, Budgets.tableSampler, Security.FiniteTable.tableSampler]
    using hb

end ShrincsGolfCandidate.Bgs4.CarryCompleteness
