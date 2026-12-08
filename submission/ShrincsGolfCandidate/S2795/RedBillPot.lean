import ShrincsGolfCandidate.S2795.RedBillRep

/-!
# The bill of a whole run, step by step (`RedBillPot.lean`)

`pot` is the mean number of bad calls so far, over the secrets that are still hidden, plus the potential of the doubled nodes.
* `pot_nil`: it starts at 0.
* `pot_query`: a fresh call raises its mean by at most `cE + cE * surcharge sd`.
* `pot_reveal`: a signature does not change its mean.
* `bad_le_pot`: at the end it bounds the probability that any call was bad.
* `repWin_of_strike`: a strike at a doubled node is a win there. With `queryBad_of_strike` this covers every strike.

The run of the game itself (induction over the attacker) is not here.
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Security (cE)
open ShrincsGolfCandidate.M167_2832
open scoped ENNReal

/-- The check `ch` was bad when it was made. -/
def Check.bad (tgt : Words) (ch : Check) (w : Plant) : Prop := queryBad tgt ch.1 ch.2.1 ch.2.2.1 ch.2.2.2 w

noncomputable def pot (tgt : Words) (sd : List GoodDigest) (sw : Words) (w0 : Plant) (checks : List Check) : ℝ≥0∞ :=
  (checks.map fun ch => Pr[ch.bad tgt | rem sd sw w0]).sum + expectedValue (rem sd sw w0) fun w => repPot w.vals checks

variable {tgt : Words} {sd : List GoodDigest} {sw : Words} {w0 : Plant} {checks : List Check}

theorem pot_nil : pot tgt sd sw w0 [] = 0 := by
  unfold pot; simp only [repPot_nil, List.map_nil, List.sum_nil, zero_add]
  simp [expectedValue_def]

theorem prob_rem_fail : Pr[⊥ | rem sd sw w0] = 0 := Gen.probFailure_unif _ _

/-- **A fresh call.** -/
theorem pot_query (hk : SkipOk sw) (hc : SignedConsistent sd sw) (q : Query) (hfresh : ∀ ch ∈ checks, ch.2.2.1 ≠ q) :
    expectedValue ($ᵗ BitVec 256) (fun y => pot tgt sd sw w0 ((sd, sw, q, y) :: checks)) ≤ pot tgt sd sw w0 checks + (cE + cE * surcharge sd) := by
  have h1 : expectedValue ($ᵗ BitVec 256) (fun y => Pr[Check.bad tgt (sd, sw, q, y) | rem sd sw w0]) =
      Pr[fun x : BitVec 256 × Plant => queryBad tgt sd sw q x.1 x.2 | Gen.call (BitVec 256) (rem sd sw w0)] :=
    (Gen.call_eq (rem sd sw w0) fun x : BitVec 256 × Plant => queryBad tgt sd sw q x.1 x.2).symm
  have h2 : expectedValue ($ᵗ BitVec 256) (fun y => expectedValue (rem sd sw w0) fun w => repPot w.vals ((sd, sw, q, y) :: checks)) ≤
      expectedValue (rem sd sw w0) (fun w => repPot w.vals checks) + repCost q := by
    have hs : expectedValue ($ᵗ BitVec 256) (fun y => expectedValue (rem sd sw w0) fun w => repPot w.vals ((sd, sw, q, y) :: checks)) =
        expectedValue (rem sd sw w0) fun w => expectedValue ($ᵗ BitVec 256) fun y => repPot w.vals ((sd, sw, q, y) :: checks) := by
      simp only [expectedValue_def, ← ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_comm]
      exact tsum_congr fun w => tsum_congr fun y => mul_left_comm _ _ _
    rw [hs]
    have hm : ∀ w : Plant, expectedValue ($ᵗ BitVec 256) (fun y => repPot w.vals ((sd, sw, q, y) :: checks)) ≤ repPot w.vals checks + repCost q :=
      fun w => repPot_step_le w.vals checks sd sw q hfresh
    refine (expectedValue_mono (rem sd sw w0) hm).trans (le_of_eq ?_)
    rw [expectedValue_add, expectedValue_const prob_rem_fail]
  unfold pot
  simp only [List.map_cons, List.sum_cons]
  rw [expectedValue_add, expectedValue_add, h1, expectedValue_const (probFailure_uniformSample _)]
  have h3 := query_price tgt hk hc w0 q
  set A := Pr[fun x : BitVec 256 × Plant => queryBad tgt sd sw q x.1 x.2 | Gen.call (BitVec 256) (rem sd sw w0)]
  calc _ ≤ A + (checks.map fun ch => Pr[ch.bad tgt | rem sd sw w0]).sum + (expectedValue (rem sd sw w0) (fun w => repPot w.vals checks) + repCost q) :=
        add_le_add le_rfl h2
    _ = (checks.map fun ch => Pr[ch.bad tgt | rem sd sw w0]).sum + expectedValue (rem sd sw w0) (fun w => repPot w.vals checks) + (A + repCost q) := by ring
    _ ≤ _ := add_le_add le_rfl h3

theorem prob_eq_ev (m : ProbComp Plant) (P : Plant → Prop) [DecidablePred P] : Pr[P | m] = expectedValue m fun w => if P w then 1 else 0 := by
  rw [probEvent_eq_tsum_ite, expectedValue_def]; exact tsum_congr fun w => by split_ifs <;> simp

/-- **A signature**: draw the hidden secrets `w`, show what the signature shows. The mean of `pot` stays. -/
theorem pot_reveal {sd' : List GoodDigest} {sw' : Words} (hm : ∀ u, Disclosed sd sw u → Disclosed sd' sw' u) :
    expectedValue (rem sd sw w0) (fun w => pot tgt sd' sw' w checks) = pot tgt sd sw w0 checks := by
  classical
  have key : ∀ f : Plant → ℝ≥0∞, expectedValue (rem sd sw w0) (fun w => expectedValue (rem sd' sw' w) f) = expectedValue (rem sd sw w0) f :=
    fun f => rem_reveal hm (fun _ => f) fun _ _ _ => rfl
  unfold pot
  rw [expectedValue_add, key]
  congr 1
  induction checks with
  | nil => simp [expectedValue_def]
  | cons ch l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [expectedValue_add, ih, prob_eq_ev (rem sd sw w0)]
    simp only [prob_eq_ev (rem sd' sw' _) (ch.bad tgt)]
    rw [key]

/-- **At the end.** -/
theorem bad_le_pot : Pr[fun w => (∃ ch ∈ checks, ch.bad tgt w) ∨ ∃ s, RepWin w.vals (repFirstOf checks) (repMidOf checks) s | rem sd sw w0] ≤
    pot tgt sd sw w0 checks := by
  classical
  refine (probEvent_or_le _ _ _).trans (add_le_add ?_ ?_)
  · induction checks with
    | nil => rw [probEvent_eq_zero_iff.2 fun w _ h => by obtain ⟨_, h, _⟩ := h; cases h]; exact bot_le
    | cons ch l ih =>
      refine le_trans ((probEvent_mono fun w _ h => ?_).trans (probEvent_or_le _ (ch.bad tgt) fun w => ∃ ch ∈ l, ch.bad tgt w)) (add_le_add le_rfl ih)
      obtain ⟨c, hc, h⟩ := h
      rcases List.mem_cons.1 hc with rfl | hc
      exacts [.inl h, .inr ⟨c, hc, h⟩]
  · rw [prob_eq_ev]
    refine expectedValue_mono _ fun w => ?_
    split_ifs with h
    · exact one_le_repPot_of_repWin h.choose_spec
    · exact bot_le

/-- **A strike at a doubled node is a win there**, once its calls are recorded. -/
theorem repWin_of_strike {h : Hash} {v : CircuitVals} {Q : Query → Prop} {s : Site} {xs : List Node} (h1 : siteExtra s = 1) (a : IsStrike h v sd sw Q s xs)
    {rf : List (Site × BitVec 256)} {rm : List (Site × Nat × BitVec 256 × BitVec 256)} (hf : (s, h (siteQuery s xs)) ∈ rf)
    (hr : ∀ x, x ≠ callAns v s 0 → Q (siteRepQuery s 0 x) → repLookup rm s 0 x = some (h (siteRepQuery s 0 x))) : RepWin v rf rm s := by
  have e0 : siteExtra s - 1 - 0 = 0 := by omega
  by_cases hx : h (siteQuery s xs) = callAns v s 0
  · refine ⟨_, hf, v.av s, ?_, rfl⟩
    have hm : midOf v rm s 0 (h (siteQuery s xs)) = some (v.av s) := by
      unfold midOf; rw [if_pos (by omega), e0, if_pos hx, Nat.zero_add, ← h1, callAns_last]
    rw [h1, RepeatCore.endOf_some hm]; rfl
  · have b := a.hit
    rw [h1, matchesSite, if_neg (ne_topRootSite_of_extra (by omega))] at b
    refine ⟨_, hf, _, ?_, b⟩
    have hm : midOf v rm s 0 (h (siteQuery s xs)) = some (h (siteRepQuery s 0 (h (siteQuery s xs)))) := by
      unfold midOf; rw [if_pos (by omega), e0, if_neg hx]; exact hr _ hx (a.rep 0 (by omega))
    rw [h1, RepeatCore.endOf_some hm]; rfl

end ShrincsGolfCandidate.S2795.Red
