import ShrincsGolfCandidate.ShrincsSecurityPublicBudget
import ShrincsGolfCandidate.ShrincsSecurityExposure

/-! Contract trusted phases of a cut program once preplanted labels make
those phases deterministic. The exact number of underlying hashes is preserved. -/
namespace ShrincsGolfCandidate.ShrincsSecurityMeteredExposure
open ShrincsGolf OracleComp OracleSpec ShrincsPrivateCoupling ShrincsSecurityDigestGame ShrincsSecurityExposure
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option linter.constructorNameAsVariable false

variable {σ : Type} (impl : QueryImpl Marked (StateT σ ProbComp))

/-- An exact budgeted execution. A missing result carries the state at the
first disallowed instruction, so proof monitors can retain earlier events. -/
noncomputable def meter {α : Type} (p : Program α) : Nat → σ → ProbComp (Option (α × Nat) × σ) :=
  OracleComp.construct (fun a b s => pure (some (a,b),s)) (fun q _ rec b s =>
    if ShrincsSecurityDigestBudget.charge q ≤ b then (impl q).run s >>= fun st => rec st.1 (b-ShrincsSecurityDigestBudget.charge q) st.2
    else pure (none,s)) p

theorem bind {α β : Type} (p : Program α) (k : α → Program β) (b : Nat) (s : σ) :
    meter impl (p >>= k) b s = (meter impl p b s >>= fun st => match st.1 with
      | none => pure (none,st.2)
      | some (x,rem) => meter impl (k x) rem st.2) := by
  induction p using OracleComp.inductionOn generalizing b s with
  | pure a => simp [meter]
  | query_bind q next ih =>
    rw [bind_assoc]
    change (if ShrincsSecurityDigestBudget.charge q ≤ b then (impl q).run s >>= fun x => meter impl (next x.1 >>= k) (b-ShrincsSecurityDigestBudget.charge q) x.2 else pure (none,s)) =
      ((if ShrincsSecurityDigestBudget.charge q ≤ b then (impl q).run s >>= fun x => meter impl (next x.1) (b-ShrincsSecurityDigestBudget.charge q) x.2 else pure (none,s)) >>= _)
    by_cases hb : ShrincsSecurityDigestBudget.charge q ≤ b
    · simp only [hb,if_true,bind_assoc]; apply bind_congr; intro st; exact ih st.1 _ st.2
    · simp [hb]

theorem erase {α : Type} (p : Program α) (b : Nat) (s : σ) :
    (fun st => (st.1.map Prod.fst,st.2)) <$> meter impl p b s =
      (simulateQ impl (ShrincsQueryCutoff.cut ShrincsSecurityDigestBudget.charge p b)).run s := by
  induction p using OracleComp.inductionOn generalizing s b with
  | pure x => rfl
  | query_bind q k ih =>
    rw [ShrincsQueryCutoff.cut_query]
    change (fun st => (st.1.map Prod.fst,st.2)) <$>
      (if ShrincsSecurityDigestBudget.charge q≤b then (impl q).run s >>= fun x => meter impl (k x.1) (b-ShrincsSecurityDigestBudget.charge q) x.2 else pure (none,s)) = _
    by_cases hb : ShrincsSecurityDigestBudget.charge q≤b
    · rw [if_pos hb,if_pos hb,map_bind,simulateQ_query_bind,StateT.run_bind]; apply bind_congr; intro x; exact ih x.1 _ x.2
    · simp [hb]

/-- Per-disclosure receipt computed from fixed table labels: the honest
answer and the measured number of internal hash calls before returning it. -/
abbrev Receipt := (q : Disclosure) → HonestSpec.Range q × Nat

noncomputable def exposed {α : Type} (receipt : Receipt) (p : ExposedProgram α) : Nat → σ → ProbComp (Option (α × Nat) × σ) :=
  OracleComp.construct (fun a b s => pure (some (a,b),s)) (fun q _ rec b s => match q with
    | .inl q => if ShrincsSecurityDigestBudget.charge q≤b then (impl q).run s >>= fun x => rec x.1 (b-ShrincsSecurityDigestBudget.charge q) x.2 else pure (none,s)
    | .inr d => let (a,cost) := receipt d
      if cost≤b then rec a (b-cost) s else pure (none,s)) p

/-- True even when the budget is exhausted in the middle of a disclosure.
All previously raised monitor flags and earlier external caches survive. -/
theorem contract {α : Type} (receipt : Receipt) (s : σ) (p : ExposedProgram α) (Q : Nat)
    (fixed : ∀ d b s, meter impl (honest d) b s = pure (if (receipt d).2≤b then some ((receipt d).1,b-(receipt d).2) else none,s)) :
    meter impl (simulateQ expand p) Q s = exposed impl receipt p Q s := by
  induction p using OracleComp.inductionOn generalizing s Q with
  | pure a => rfl
  | query_bind q k ih =>
    rw [simulateQ_query_bind]
    cases q with
    | inl q =>
      change (if ShrincsSecurityDigestBudget.charge q≤Q then (impl q).run s >>= fun x => meter impl (simulateQ expand (k x.1)) (Q-ShrincsSecurityDigestBudget.charge q) x.2 else pure (none,s)) =
        (if ShrincsSecurityDigestBudget.charge q≤Q then (impl q).run s >>= fun x => exposed impl receipt (k x.1) (Q-ShrincsSecurityDigestBudget.charge q) x.2 else pure (none,s))
      by_cases h : ShrincsSecurityDigestBudget.charge q≤Q <;> simp only [h,if_true,if_false]
      apply bind_congr; intro x; exact ih x.1 _ _
    | inr d =>
      change meter impl (honest d >>= fun a => simulateQ expand (k a)) Q s = _
      rw [bind,fixed,pure_bind]
      change _ = if (receipt d).2≤Q then exposed impl receipt (k (receipt d).1) (Q-(receipt d).2) s else pure (none,s)
      by_cases h : (receipt d).2≤Q <;> simp only [h,if_true,if_false]
      exact ih _ _ _

theorem game (receipt : Receipt) (s : σ) (a : Adversary ShrincsPrivateGame.sizes) (Q : Nat)
    (fixed : ∀ d b s, meter impl (honest d) b s = pure (if (receipt d).2≤b then some ((receipt d).1,b-(receipt d).2) else none,s)) :
    (simulateQ impl (ShrincsQueryCutoff.cut ShrincsSecurityDigestBudget.charge (ShrincsSecurityDigestGame.game a) Q)).run s =
      (fun st => (st.1.map Prod.fst,st.2)) <$> exposed impl receipt (ShrincsSecurityExposure.game a) Q s := by
  rw [←erase,←expand_game,contract impl receipt s _ Q fixed]

end ShrincsGolfCandidate.ShrincsSecurityMeteredExposure
#print axioms ShrincsGolfCandidate.ShrincsSecurityMeteredExposure.game
