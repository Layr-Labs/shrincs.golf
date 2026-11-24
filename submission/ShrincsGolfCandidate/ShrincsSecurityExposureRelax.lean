import ShrincsGolfCandidate.ShrincsSecurityDisclosureReceipt

/-! A cutoff based on public charges and a single key-generation call
dominates the exact contracted cutoff even on paths with earlier flags. -/
namespace ShrincsGolfCandidate.ShrincsSecurityExposureRelax
open ShrincsGolf OracleComp OracleSpec ShrincsSecurityDigestGame ShrincsSecurityExposure
open ShrincsSecurityMeteredExposure (Receipt exposed)
open ShrincsSecurityDigestBudget (charge)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option linter.constructorNameAsVariable false

variable {σ : Type} (impl : QueryImpl Marked (StateT σ ProbComp)) (flag : σ → Prop)

def Event {α : Type} (found : α → Prop) (out : Option (α × Nat) × σ) : Prop :=
  (∃ v rem, out.1=some (v,rem) ∧ found v) ∨ flag out.2

private theorem kept {α : Type} (receipt : Receipt) (p : ExposedProgram α) (s : σ) (Q : Nat) (hs : flag s)
    (sticky : ∀ q s, flag s → ∀ st ∈ support ((impl q).run s), flag st.2) :
    ∀ out ∈ support (exposed impl receipt p Q s), flag out.2 := by
  induction p using OracleComp.inductionOn generalizing s Q with
  | pure a => simpa [exposed] using hs
  | query_bind q k ih =>
    cases q with
    | inl q =>
      change ∀ out ∈ support (if charge q≤Q then (impl q).run s >>= fun x => exposed impl receipt (k x.1) (Q-charge q) x.2 else pure (none,s)), _
      by_cases h : charge q≤Q
      · simp only [if_pos h,mem_support_bind_iff]; intro r hmem; obtain ⟨x,hx,hr⟩ := hmem
        exact ih x.1 _ _ (sticky q s hs x hx) r hr
      · simpa [h] using hs
    | inr d =>
      change ∀ out ∈ support (if (receipt d).2≤Q then exposed impl receipt (k (receipt d).1) (Q-(receipt d).2) s else pure (none,s)), _
      by_cases h : (receipt d).2 ≤ Q
      · rw [if_pos h]; exact ih _ _ _ hs
      · simpa [h] using hs

/-- Every event on a contracted run also occurs on a run using cheaper
receipts, or its already-raised flag persists to the relaxed run's end. -/
theorem dominates {α : Type} (r r' : Receipt) (p : ExposedProgram α) (s : σ) (b b' : Nat) (hb : b≤b')
    (same : ∀ d, (r d).1 = (r' d).1) (cheaper : ∀ d, (r' d).2 ≤ (r d).2)
    (sticky : ∀ q s, flag s → ∀ st ∈ support ((impl q).run s), flag st.2) (found : α → Prop) :
    Pr[Event flag found | exposed impl r p b s] ≤ Pr[Event flag found | exposed impl r' p b' s] := by
  classical
  have stopped (p : ExposedProgram α) (s : σ) (n : Nat) :
      Pr[Event flag found | (pure (none,s) : ProbComp _)] ≤ Pr[Event flag found | exposed impl r' p n s] := by
    by_cases h : flag s
    · apply probEvent_le_one.trans_eq; symm; apply probEvent_eq_one
      exact ⟨probFailure_eq_zero,fun out ho => Or.inr (kept impl flag r' p s n h sticky out ho)⟩
    · simp [Event,h]
  induction p using OracleComp.inductionOn generalizing s b b' with
  | pure a => simp [exposed,Event]
  | query_bind q k ih =>
    cases q with
    | inl q =>
      by_cases h : charge q ≤ b
      · have h' := h.trans hb
        change Pr[_ | (if charge q≤b then (impl q).run s >>= _ else _)] ≤ Pr[_ | (if charge q≤b' then (impl q).run s >>= _ else _)]
        rw [if_pos h,if_pos h',probEvent_bind_eq_tsum,probEvent_bind_eq_tsum]
        apply ENNReal.tsum_le_tsum; intro x; apply mul_le_mul' le_rfl
        exact ih x.1 x.2 _ _ (Nat.sub_le_sub_right hb _)
      · change Pr[_ | (if charge q≤b then _ else pure (none,s))] ≤ _
        rw [if_neg h]; exact stopped _ _ _
    | inr d =>
      by_cases h : (r d).2 ≤ b
      · have h' := (cheaper d).trans (h.trans hb)
        change Pr[_ | (if (r d).2≤b then exposed impl r (k (r d).1) (b-(r d).2) s else _)] ≤
          Pr[_ | (if (r' d).2≤b' then exposed impl r' (k (r' d).1) (b'-(r' d).2) s else _)]
        rw [if_pos h,if_pos h',same]
        have hc := cheaper d
        exact ih _ _ _ _ (by omega)
      · change Pr[_ | (if (r d).2≤b then _ else pure (none,s))] ≤ _
        rw [if_neg h]; exact stopped _ _ _

def chargeDisclosure : Disclosure → Nat
  | .keygen => 1
  | _ => 0

def cheap (r : Receipt) : Receipt := fun d => ((r d).1,chargeDisclosure d)

/-- The exact fixed-query receipt for the candidate keygen is nonzero,
uniformly over the table, including budgets that die inside keygen. -/
theorem keygen_cost (f : ShrincsSecurityDisclosureReceipt.Answer) :
    1 ≤ (ShrincsSecurityDisclosureReceipt.receipt f .keygen).2 := by
  obtain ⟨q,hq,k,he⟩ := ShrincsSecurityKeygenHead.keygen
  unfold ShrincsSecurityDisclosureReceipt.receipt ShrincsSecurityDisclosureReceipt.source
  generalize hp : ShrincsPrivateSigning.keygen = p at *
  induction p using OracleComp.inductionOn with
  | pure a =>
    have hfalse : (pure a : Program _) ≠ ((liftM (Marked.query q) : Program _) >>= k) := by intro eq; cases eq
    exact (hfalse he).elim
  | query_bind w nxt ih => change 1 ≤ (ShrincsSecurityDisclosureReceipt.fixed f (nxt (f w))).2 + 1; omega

theorem candidate {α : Type} (f : ShrincsSecurityDisclosureReceipt.Answer) (p : ExposedProgram α) (s : σ) (Q : Nat)
    (sticky : ∀ q s, flag s → ∀ st ∈ support ((impl q).run s), flag st.2) (found : α → Prop) :
    Pr[Event flag found | exposed impl (ShrincsSecurityDisclosureReceipt.receipt f) p Q s] ≤
    Pr[Event flag found | exposed impl (cheap (ShrincsSecurityDisclosureReceipt.receipt f)) p Q s] := by
  apply dominates impl flag (ShrincsSecurityDisclosureReceipt.receipt f) (cheap (ShrincsSecurityDisclosureReceipt.receipt f)) p s Q Q le_rfl (fun _ => rfl) _ sticky found
  intro d; cases d with
  | keygen => exact keygen_cost f
  | root => exact Nat.zero_le _
  | signature _ _ => exact Nat.zero_le _

end ShrincsGolfCandidate.ShrincsSecurityExposureRelax
#print axioms ShrincsGolfCandidate.ShrincsSecurityExposureRelax.candidate
