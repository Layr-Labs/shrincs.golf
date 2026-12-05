import ShrincsGolfCandidate.Bgs4.CarryCompletenessFiber

namespace ShrincsGolfCandidate.Bgs4.CarryCompleteness
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4 Scheme Wire Budgets
open scoped BigOperators ENNReal
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
attribute [local irreducible] Budgets.extend Budgets.tableDraw Scheme.signIdeal

private theorem card_pair_le {α β : Type} [Fintype α] [Fintype β]
    (P : α × β → Prop) [DecidablePred P] (ε : ENNReal)
    (hb : ∀ a, (Fintype.card {b : β // P (a,b)} : ENNReal) ≤ ε * Fintype.card β) :
    (Fintype.card {p : α × β // P p} : ENNReal) ≤ ε * Fintype.card (α × β) := by
  classical
  let e : {p : α × β // P p} ≃ (a : α) × {b : β // P (a,b)} := {
    toFun := fun p => ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
    invFun := fun p => ⟨(p.1,p.2.1),p.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma, Nat.cast_sum]
  calc ∑ a : α, (Fintype.card {b : β // P (a,b)} : ENNReal)
      ≤ ∑ _ : α, ε * Fintype.card β := Finset.sum_le_sum fun a _ => hb a
    _ = ε * Fintype.card (α × β) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Nat.cast_mul]
      ring

theorem prob_exists_sign_none (sk : SecretKey) (Dbase : Finset Query) :
    Pr[fun g : Dc sk Dbase → BitVec 256 => ∃ msg,
      evalWithAnswerFn (extend (Dc sk Dbase) ∅ g) (signIdeal (sk,msg)) = none |
      tableDraw (Dc sk Dbase)] ≤ FAILURE := by
  classical
  let P := fun (p : (Dlo sk Dbase → BitVec 256) ×
      ((Dm sk Dbase → BitVec 256) × (Dw sk Dbase → BitVec 256))) =>
    ∃ msg, evalWithAnswerFn (hOf sk Dbase p.1 p.2.1 p.2.2) (signIdeal (sk,msg)) = none
  let e := (splitD sk Dbase).trans (Equiv.prodCongr (Equiv.refl _) (splitH sk Dbase))
  have hc : Fintype.card {g : Dc sk Dbase → BitVec 256 // ∃ msg,
      evalWithAnswerFn (extend (Dc sk Dbase) ∅ g) (signIdeal (sk,msg)) = none} =
      Fintype.card {p // P p} := by
    apply Fintype.card_congr
    exact e.subtypeEquiv (fun g => by
      simp only [e, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map, P, hOf, Prod.mk.eta,
        Equiv.symm_apply_apply])
  have hb : (Fintype.card {p // P p} : ENNReal) ≤ FAILURE *
      Fintype.card ((Dlo sk Dbase → BitVec 256) ×
        ((Dm sk Dbase → BitVec 256) × (Dw sk Dbase → BitVec 256))) := by
    apply card_pair_le P FAILURE
    intro glo
    simpa only [Fintype.card_prod, Nat.cast_mul] using fiber_bound sk Dbase glo
  conv at hb => rhs; rw [← Fintype.card_congr e]
  unfold tableDraw
  rw [probEvent_uniformSample, ← Fintype.card_subtype, hc]
  exact ENNReal.div_le_of_le_mul hb

end ShrincsGolfCandidate.Bgs4.CarryCompleteness
