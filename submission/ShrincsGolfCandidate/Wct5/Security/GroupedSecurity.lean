import ShrincsGolfCandidate.Wct5.Security.GroupedGame

namespace GroupedTransfer
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5.Security.FiniteTable
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
variable {L S : Sizes}

/-- Constraints on accepted expansions only. Signing/expansion failures have no obligation. -/
structure Refinement (p : Programs L) (pack : Quotient L S) (exp : Expand S L) (B : Nat) : Prop where
  packed : ∀ h m pk s l, evalWithAnswerFn h (exp m pk s) = some l → pack l = some s
  verified : ∀ h m pk s l, evalWithAnswerFn h (exp m pk s) = some l →
    (evalWithAnswerFn h (p .verify (m,pk,l))).isSome
  bounded : ∀ h m pk s l, evalWithAnswerFn h (exp m pk s) = some l →
    calls h (p .verify (m,pk,l)) ≤ B

theorem final_transfer (p : Programs L) (pack : Quotient L S) (exp : Expand S L) (B : Nat)
    (refineSig : Refinement p pack exp B) (h : Hash) (ctx : Context L S)
    (ok : evalWithAnswerFn h (shortEnd p pack exp ctx) = true) :
    evalWithAnswerFn h (longEnd p exp ctx) = true ∧
      calls h (longEnd p exp ctx) ≤ calls h (shortEnd p pack exp ctx)+B := by
  classical
  rcases ctx with _ | ⟨pk,(_|f),log⟩
  · simp [shortEnd,evalWithAnswerFn_pure] at ok
  · simp [shortEnd,evalWithAnswerFn_pure] at ok
  cases he : evalWithAnswerFn h (exp f.message pk f.signature) with
  | none => simp [shortEnd,checkForgery,grouped,evalWithAnswerFn_bind,evalWithAnswerFn_pure,evalWithAnswerFn_map,he] at ok
  | some l =>
    have hov := refineSig.verified h _ _ _ _ he
    have hr := refineSig.packed h _ _ _ _ he
    have hc := refineSig.bounded h _ _ _ _ he
    have htrue : (projectLog pack log).WithinLifetime ∧ ¬ (projectLog pack log).Contains f.message f.signature := by
      simpa [shortEnd,checkForgery,grouped,evalWithAnswerFn_bind,evalWithAnswerFn_pure,evalWithAnswerFn_map,he] using ok
    have hlen : log.WithinLifetime := by simpa [SigningLog.WithinLifetime] using htrue.1
    have hfresh : ¬ log.Contains f.message l := fun hv => htrue.2 (projectLog_contains pack log _ _ _ hr hv)
    have hmem : (⟨f.message,some l⟩ : (m : Message) × (SigningSpec L).Range m) ∉ log :=
      fun hm => hfresh ⟨_,hm,rfl,rfl⟩
    constructor
    · simp [longEnd,expandFinal,checkForgery,evalWithAnswerFn_bind,evalWithAnswerFn_pure,evalWithAnswerFn_map,he,hov,hlen,hfresh,hmem]
    · simp [longEnd,shortEnd,expandFinal,checkForgery,grouped,calls_bind,evalWithAnswerFn_bind,evalWithAnswerFn_pure,evalWithAnswerFn_map,he,hc]

abbrev winAt (Q : Nat) (r : Bool × Nat) : Prop := r.1=true ∧ r.2≤Q

/-- Exact public expansion cost is already charged in the short game. Only the long program's
    final verification is added, once, regardless of the number of adaptive signing queries. -/
theorem adaptive_transfer (p : Programs L) (pack : Quotient L S) (exp : Expand S L)
    (B : Nat) (refineSig : Refinement p pack exp B) (adv : Adversary S) (Q : Nat) :
    Pr[winAt Q | experiment (grouped p pack exp) adv] ≤
    Pr[winAt (Q+B) | experiment p (reduceAdv pack exp adv)] := by
  apply counted_event_le
  intro h
  change Pr[winAt Q | runFixed h (game (grouped p pack exp) adv) 0] ≤
    Pr[winAt (Q+B) | runFixed h (game p (reduceAdv pack exp adv)) 0]
  rw [short_game,long_game,runFixed_bind,runFixed_bind]
  simp only [probEvent_bind_eq_tsum]
  apply ENNReal.tsum_le_tsum
  rintro ⟨ctx,u⟩
  apply mul_le_mul' le_rfl
  simp only [runFixed_liftM,probEvent_pure]
  by_cases hs : winAt Q (evalWithAnswerFn h (shortEnd p pack exp ctx),u+calls h (shortEnd p pack exp ctx))
  · obtain ⟨ok,cost⟩ := final_transfer p pack exp B refineSig h ctx hs.1
    have ht : winAt (Q+B) (evalWithAnswerFn h (longEnd p exp ctx),u+calls h (longEnd p exp ctx)) :=
      ⟨ok,by have := hs.2; dsimp at this; omega⟩
    split_ifs
    exact le_rfl
  · simp [hs]

theorem used_le {α : Type} (h : Hash) (p : OracleComp World α) (u : Nat)
    (r : α × Nat) (hr : r ∈ support (runFixed h p u)) : u ≤ r.2 := by
  induction p using OracleComp.inductionOn generalizing u with
  | pure a =>
    simp only [runFixed_pure,support_pure,Set.mem_singleton_iff] at hr
    subst hr; exact le_rfl
  | query_bind q k ih =>
    rw [runFixed_query,mem_support_bind_iff] at hr
    obtain ⟨v,_,hv⟩ := hr
    exact (Nat.le_add_right u _).trans (ih v (u+hashCost q) hv)

/-- A keygen call floor rules out every winning run at smaller budgets, including adaptive runs. -/
theorem short_below_floor (p : Programs L) (pack : Quotient L S) (exp : Expand S L)
    (adv : Adversary S) (Q K : Nat) (small : Q<K)
    (floor : ∀ h sk pk, evalWithAnswerFn h (p .keygen sk) = some pk → K ≤ calls h (p .keygen sk)) :
    Pr[winAt Q | experiment (grouped p pack exp) adv] ≤ 0 := by
  apply counted_event_bound
  intro h
  rw [le_zero_iff]
  apply probEvent_eq_zero_iff.2
  rintro ⟨won,n⟩ hr hw
  obtain ⟨rfl,hn⟩ := hw
  change (true,n) ∈ support (runFixed h (game (grouped p pack exp) adv) 0) at hr
  unfold game at hr
  rw [runFixed_bind,mem_support_bind_iff] at hr
  obtain ⟨⟨sk,u⟩,_,hr⟩ := hr
  rw [runFixed_bind,runFixed_liftM,pure_bind] at hr
  have hg : grouped p pack exp .keygen sk = p .keygen sk := rfl
  rw [hg] at hr
  cases hk : evalWithAnswerFn h (p .keygen sk) with
  | none => simp [hk,runFixed_pure] at hr
  | some pk =>
    rw [hk] at hr
    have hu := used_le h _ _ _ hr
    dsimp at hu hn
    have hf := floor h sk pk hk
    omega

/-- Composes an adaptive long-signature bound, a call floor and an allowance calculation. -/
theorem secure_of_allowance (p : Programs L) (pack : Quotient L S) (exp : Expand S L)
    (B K : Nat) (refineSig : Refinement p pack exp B)
    (floor : ∀ h sk pk, evalWithAnswerFn h (p .keygen sk) = some pk → K ≤ calls h (p .keygen sk))
    (f : Nat → ENNReal)
    (sharp : ∀ adv Q, 1 ≤ Q → Pr[winAt Q | experiment p adv] ≤ f Q)
    (margin : ∀ Q, K ≤ Q → f (Q+B) ≤ (Q : ENNReal) / 2 ^ SECURITY_BITS) :
    IdealSecure (grouped p pack exp) := by
  intro adv Q hQ
  by_cases small : Q < K
  · exact (short_below_floor p pack exp adv Q K small floor).trans (by positivity)
  · exact ((adaptive_transfer p pack exp B refineSig adv Q).trans
      (sharp _ _ (by omega))).trans (margin Q (by omega))

end GroupedTransfer
