import ShrincsGolfCandidate.Bgs4.CarryScheme
import ShrincsGolfCandidate.Bgs4.CarryOracle

namespace ShrincsGolfCandidate.Bgs4.CarrySignEval

open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.Bgs4
open Scheme Wire Codebook CarryOracle

set_option maxHeartbeats 1200000
set_option maxRecDepth 65536

variable (h : Hash) (seed : BitVec 128) (cache : TopCache.Table)
variable (hc : TopCacheScheme.Correct h seed cache)
include hc

attribute [local irreducible] bgsSignFtsM htLayerSignM Scheme.signHtLoop Scheme.signHtLoopE
attribute [local irreducible] CarryScheme.signHtLoop CarryScheme.signHtLoopE
attribute [local irreducible] resSearch decodeHMsg htVf

theorem eval_layer (l tree leaf : Nat) (vf : Nat → Nat) :
    evalWithAnswerFn h (CarryScheme.layerSignM cache seed l tree leaf vf) =
      evalWithAnswerFn h (htLayerSignM seed l tree leaf vf) := by
  unfold CarryScheme.layerSignM
  split_ifs with hh
  · rcases hh with ⟨rfl, rfl, hl⟩
    exact TopCacheScheme.eval_cachedLayerM h seed cache hc leaf hl vf
  · rfl

theorem eval_signHtLoop : ∀ rem pos cur s1s oths auths ctrs,
    evalWithAnswerFn h (CarryScheme.signHtLoop cache seed rem pos cur s1s oths auths ctrs) =
      evalWithAnswerFn h (signHtLoop seed rem pos cur s1s oths auths ctrs) := by
  intro rem
  induction rem with
  | zero => intros; simp only [CarryScheme.signHtLoop, signHtLoop, CarryScheme.signHtLoopE, signHtLoopE]
  | succ rem ih =>
    intro pos cur s1s oths auths ctrs
    simp only [CarryScheme.signHtLoop, signHtLoop, evalWithAnswerFn_bind]
    cases hf : evalWithAnswerFn h
      (resSearch (fun c => wireHWots (D_LAYERS - (rem + 1))
        (pos / 2 ^ htHeight (D_LAYERS - (rem + 1)))
        (pos % 2 ^ htHeight (D_LAYERS - (rem + 1))) c cur.1 cur.2) (decodeHWotsCarry (D_LAYERS - (rem + 1))) (auth0Carry (D_LAYERS - (rem + 1)) (merkleNodeOf
            (evalWithAnswerFn h (sibLeafM seed (D_LAYERS - (rem + 1))
              (pos / 2 ^ htHeight (D_LAYERS - (rem + 1)))
              ((pos % 2 ^ htHeight (D_LAYERS - (rem + 1))) ^^^ 1))).1)) (htWireRadix (D_LAYERS - (rem + 1))) HT_CANDS (htMaxCtr (D_LAYERS - (rem + 1))) 0 0) with
    | none => rfl
    | some hit =>
      rcases hit with ⟨ctr, digits⟩
      simp only [evalWithAnswerFn_bind]
      rw [eval_layer h seed cache hc]
      rcases evalWithAnswerFn h (htLayerSignM seed (D_LAYERS - (rem + 1))
        (pos / 2 ^ htHeight (D_LAYERS - (rem + 1)))
        (pos % 2 ^ htHeight (D_LAYERS - (rem + 1))) (htVf digits)) with ⟨next, auth, chains⟩
      exact ih _ _ _ _ _ _

theorem eval_signHtLoopE : ∀ rem pos cur s1s oths auths ctrs,
    evalWithAnswerFn h (CarryScheme.signHtLoopE cache seed rem pos cur s1s oths auths ctrs) =
      evalWithAnswerFn h (signHtLoopE seed rem pos cur s1s oths auths ctrs) := by
  intro rem
  induction rem with
  | zero => intros; simp only [CarryScheme.signHtLoop, signHtLoop, CarryScheme.signHtLoopE, signHtLoopE]
  | succ rem ih =>
    intro pos cur s1s oths auths ctrs
    simp only [CarryScheme.signHtLoopE, signHtLoopE, evalWithAnswerFn_bind]
    cases hf : evalWithAnswerFn h
      (resSearch (fun c => wireHWots (D_LAYERS - (rem + 1))
        (pos / 2 ^ htHeight (D_LAYERS - (rem + 1)))
        (pos % 2 ^ htHeight (D_LAYERS - (rem + 1))) c cur.1 cur.2) (decodeHWotsCarry (D_LAYERS - (rem + 1))) (auth0Carry (D_LAYERS - (rem + 1)) (merkleNodeOf
            (evalWithAnswerFn h (sibLeafM seed (D_LAYERS - (rem + 1))
              (pos / 2 ^ htHeight (D_LAYERS - (rem + 1)))
              ((pos % 2 ^ htHeight (D_LAYERS - (rem + 1))) ^^^ 1))).1)) (htWireRadix (D_LAYERS - (rem + 1))) HT_CANDS (htMaxCtr (D_LAYERS - (rem + 1))) 0 0) with
    | none => rfl
    | some hit =>
      rcases hit with ⟨ctr, digits⟩
      simp only [evalWithAnswerFn_bind]
      rw [eval_layer h seed cache hc]
      rcases evalWithAnswerFn h (htLayerSignM seed (D_LAYERS - (rem + 1))
        (pos / 2 ^ htHeight (D_LAYERS - (rem + 1)))
        (pos % 2 ^ htHeight (D_LAYERS - (rem + 1))) (htVf digits)) with ⟨next, auth, chains⟩
      exact ih _ _ _ _ _ _


omit hc in
/-- Pointwise continuation congruence avoids unfolding a concrete full forest. -/
theorem eval_bind_congr {α β : Type} {h₁ h₂ : Hash}
    {p₁ p₂ : OracleComp HashSpec α} {k₁ k₂ : α → OracleComp HashSpec β}
    (hp : evalWithAnswerFn h₁ p₁ = evalWithAnswerFn h₂ p₂)
    (hk : ∀ a, evalWithAnswerFn h₁ (k₁ a) = evalWithAnswerFn h₂ (k₂ a)) :
    evalWithAnswerFn h₁ (p₁ >>= k₁) = evalWithAnswerFn h₂ (p₂ >>= k₂) := by
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, hp]
  exact hk _

theorem eval_signTryLoop (r0 : RVal) (msg : Message) : ∀ fuel i,
    evalWithAnswerFn h (CarryScheme.signTryLoop cache seed r0 msg fuel i) =
      evalWithAnswerFn (twistHash (TopCache.halves cache) h) (signTryLoop seed r0 msg fuel i) := by
  intro fuel
  induction fuel with
  | zero => intro i; rfl
  | succ fuel ih =>
    intro i
    rw [CarryScheme.signTryLoop, signTryLoop, evalWithAnswerFn_bind,
      evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_hQuery, twistHash_hmsg]
    simp only [HMsgCarry.strict]
    cases hd : decodeHMsg (HMsgCarry.twist (TopCache.halves cache) (h (wireHMsg (rAt r0 i) msg))) with
    | none => exact ih (i + 1)
    | some gd =>
      dsimp only
      apply eval_bind_congr (CarryOracle.eval_bgsSignFtsM (TopCache.halves cache) h seed gd).symm
      rintro ⟨children, fts⟩
      apply eval_bind_congr
        ((eval_signHtLoop h seed cache hc D_LAYERS gd.pos.toNat children [] [] [] []).trans
          (eval_other (TopCache.halves cache) h _
            (only_signHtLoop seed D_LAYERS gd.pos.toNat children [] [] [] [])).symm)
      intro res
      cases res with
      | none => exact ih (i + 1)
      | some res => rfl

theorem eval_signTryLoopMemo (r0 : RVal) (msg : Message) : ∀ fuel i m k,
    evalWithAnswerFn h (CarryScheme.signTryLoopMemo cache seed r0 msg fuel i m k) =
      evalWithAnswerFn (twistHash (TopCache.halves cache) h) (signTryLoopMemo seed r0 msg fuel i m k) := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro i m k
    rw [CarryScheme.signTryLoopMemo, signTryLoopMemo, evalWithAnswerFn_bind,
      evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_hQuery, twistHash_hmsg]
    simp only [HMsgCarry.strict]
    cases hd : decodeHMsg (HMsgCarry.twist (TopCache.halves cache) (h (wireHMsg (rAt r0 i) msg))) with
    | none => exact ih (i + 1) m k
    | some gd =>
      dsimp only
      by_cases hs : memoSkip m gd.pos.toNat = true
      · rw [if_pos hs, if_pos hs]; exact ih (i + 1) m k
      · rw [if_neg hs, if_neg hs]
        apply eval_bind_congr (CarryOracle.eval_bgsSignFtsM (TopCache.halves cache) h seed gd).symm
        rintro ⟨children, fts⟩
        apply eval_bind_congr
          ((eval_signHtLoopE h seed cache hc D_LAYERS gd.pos.toNat children [] [] [] []).trans
            (eval_other (TopCache.halves cache) h _
              (only_signHtLoopE seed D_LAYERS gd.pos.toNat children [] [] [] [])).symm)
        intro res
        cases res with
        | inl l =>
          dsimp only
          split_ifs with hk
          · rfl
          · exact ih (i + 1) (memoAdd m l gd.pos.toNat) (k + 1)
        | inr res => rfl

end ShrincsGolfCandidate.Bgs4.CarrySignEval
