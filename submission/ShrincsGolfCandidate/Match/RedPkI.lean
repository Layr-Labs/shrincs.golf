import ShrincsGolfCandidate.Match.RedBillDet2
import ShrincsGolfCandidate.Match.RedPkI1

/-! # Package I: search failure on the streams of a uniform table (`PkI.lean`). `trees_fail` is F2 -/

namespace ShrincsGolfCandidate.S2769.Red.PkI

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2795.BudF (pr pr_mono pr_or_le pr_exists_le pr_equiv pr_prod sum_div_card_le)
open ShrincsGolfCandidate.S2795.Security (ofQ)
open scoped ENNReal BigOperators

/-- A bound for every value of the rest is a bound. -/
theorem pr_side {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [Nonempty B] (e : A ≃ C × B) (P : B → Prop) {w : ℝ≥0∞} (h : pr P ≤ w) :
    pr (fun a => P (e a).2) ≤ w := by
  rw [pr_equiv e fun x => P x.2, pr_prod]
  exact sum_div_card_le _ _ fun _ => h

theorem finite_tree : Finite STree :=
  Finite.of_injective (β := (Σ l : Fin 4, TreeN l.val) ⊕ PosN) (fun t => match t with | .ht l tr => .inl ⟨l, tr⟩ | .fts pos => .inr pos) fun a b e => by
    cases a <;> cases b <;> simp at e ⊢
    all_goals exact e

/-- Failure of tree `t`, over uniform secrets. -/
theorem plant_fail [Fintype Plant] (t : STree) : pr (fun w : Plant => pairOf (w.sr t) t = none) ≤ ENNReal.ofReal (wT t) := by
  classical
  have : Finite STree := finite_tree
  -- everything but the stream of `t`
  let e : Plant ≃ ({x : Plant // x.sr t = fun _ => 0}) × (TimeN → BitVec 256) :=
    { toFun := fun w => (⟨{ w with sr := Function.update w.sr t fun _ => 0 }, by simp⟩, w.sr t)
      invFun := fun x => { x.1.1 with sr := Function.update x.1.1.sr t x.2 }
      left_inv := fun w => by simp
      right_inv := fun x => by
        obtain ⟨⟨w, hw⟩, f⟩ := x
        have : Function.update w.sr t (fun _ => 0) = w.sr := by rw [← hw]; exact Function.update_eq_self t w.sr
        refine Prod.ext (Subtype.ext ?_) (Function.update_self ..)
        simp only [Function.update_idem]
        rw [this] }
  let _ : Fintype {x : Plant // x.sr t = fun _ => 0} := Subtype.fintype _
  exact pr_side e (fun f => pairOf f t = none) (pair_fail t)

theorem many {Ω : Type} [Fintype Ω] {n : Nat} (P : Fin n → Ω → Prop) (w : ℝ) (h : ∀ i, pr (P i) ≤ ENNReal.ofReal w) :
    pr (fun x => ∃ i, P i x) ≤ ENNReal.ofReal (n * w) := by
  refine (pr_mono fun x ⟨i, hi⟩ => ⟨i, Finset.mem_univ i, hi⟩).trans ((pr_exists_le Finset.univ P).trans ((Finset.sum_le_sum fun i _ => h i).trans ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- F2 as a share of the plants. -/
theorem trees_share [Fintype Plant] : pr (fun w : Plant => ¬ TreesOk w.sr) ≤ ofQ (33 / 10 / 2 ^ 130) := by
  let T : Plant → Prop := fun w => ∃ tr : TreeN (3 : Fin 4).val, pairOf (w.sr (.ht 3 tr)) (.ht 3 tr) = none
  let S : Plant → Prop := fun w => ∃ pos : PosN, pairOf (w.sr (.fts pos)) (.fts pos) = none
  have cov : ∀ w : Plant, ¬ TreesOk w.sr → T w ∨ S w := by
    intro w hw
    by_contra hc
    simp only [not_or] at hc
    exact hw ⟨Option.isSome_iff_ne_none.2 fun e => hc.1 ⟨_, e⟩, fun p => Option.isSome_iff_ne_none.2 fun e => hc.2 ⟨_, e⟩⟩
  have hT : pr T ≤ ENNReal.ofReal ((2 ^ htTreeBits 3 : Nat) * wHt 3) := many _ _ fun tr => plant_fail (.ht 3 tr)
  have hS : pr S ≤ ENNReal.ofReal ((2 ^ 37 : Nat) * (1 / 2 ^ 167)) := many _ _ fun pos => plant_fail (.fts pos)
  refine (pr_mono cov).trans ((pr_or_le _ _).trans ((add_le_add hT hS).trans ?_))
  rw [← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) (by norm_num [wHt])) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [htTreeBits]
  push_cast
  norm_num [wHt]

/-- F2. **Search failure**. -/
theorem trees_fail : Pr[fun w : Plant => ¬ TreesOk w.sr | $ᵗ Plant] ≤ ofQ (33 / 10 / 2 ^ 130) := by
  let _ : Fintype Plant := Fintype.ofFinite _
  exact (@probEvent_uniformSample _ _ _ _ fun _ => Classical.propDecidable _).trans_le trees_share

end ShrincsGolfCandidate.S2769.Red.PkI
