import ShrincsGolfCandidate.ShrincsSecurityMarkedTransfer
import ShrincsGolfCandidate.ShrincsSecurityAdaptiveRates

/-! Add conditional hazards along one adaptive run without replacing realized
domain counts by independent expectations. -/
namespace ShrincsGolfCandidate.ShrincsSecurityQueryRisk
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsSecurityDigestGame
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option linter.constructorNameAsVariable false

variable {σ : Type} (impl : QueryImpl Marked (StateT σ ProbComp))
variable (bad : (q : Marked.Domain) → σ → Marked.Range q → Bool)
variable (cost : Marked.Domain → σ → ENNReal)

noncomputable def mon : QueryImpl Marked (StateT (σ × Bool) ProbComp) := fun q st =>
  (fun x => (x.1,x.2,st.2 || bad q st.1 x.1)) <$> (impl q).run st.1

/-- Expected sum incurred by this exact interpreter, with costs allowed to
inspect the complete cache or other proof-only state before each call. -/
noncomputable def sumRisk {α : Type} (p : Program α) (st : σ) : ENNReal :=
  OracleComp.construct (fun _ _ => 0) (fun q _ rec st => cost q st +
    expectedValue ((impl q).run st) (fun x => rec x.1 x.2)) p st

private theorem sum_pure {α : Type} (a : α) (st : σ) : sumRisk impl cost (pure a) st = 0 := rfl
private theorem sum_query {α : Type} (q : Marked.Domain) (k : Marked.Range q → Program α) (st : σ) :
    sumRisk impl cost ((liftM (Marked.query q) : Program _) >>= k) st = cost q st +
      expectedValue ((impl q).run st) (fun x => sumRisk impl cost (k x.1) x.2) := rfl

theorem union {α : Type} (p : Program α) (st : σ) (valid : σ → Prop) (hv : valid st)
    (next : ∀ q st, valid st → ∀ x ∈ support ((impl q).run st), valid x.2)
    (rate : ∀ q st, valid st → Pr[fun x => bad q st x.1 = true | (impl q).run st] ≤ cost q st) :
    Pr[fun x => x.2.2=true | (simulateQ (mon impl bad) p).run (st,false)] ≤ sumRisk impl cost p st := by
  classical
  induction p using OracleComp.inductionOn generalizing st with
  | pure a => simp [sum_pure]
  | query_bind q k ih =>
    rw [sum_query,simulateQ_query_bind,StateT.run_bind]
    change Pr[(fun out : α × σ × Bool => out.2.2=true) | (((fun x => (x.1,x.2,false || bad q st x.1)) <$> (impl q).run st) >>= fun x => (simulateQ (mon impl bad) (k x.1)).run x.2)] ≤ _
    rw [bind_map_left,probEvent_bind_eq_expectedValue]
    refine le_trans ?_ (add_le_add (rate q st hv) le_rfl)
    rw [← expectedValue_ite_one,← expectedValue_add]
    apply expectedValue_mono_of_support
    intro s hs
    cases hh : bad q st s.1 with
    | true => simp only [Function.comp_def,if_true]; exact probEvent_le_one.trans le_self_add
    | false =>
      simp only [Function.comp_def,Bool.false_or,hh,Bool.false_eq_true,if_false,zero_add]
      exact ih s.1 s.2 (next q st hv s hs)

/-- Amortize a conditional charge through a nonnegative pending balance.
Both sums follow the same adaptive computation. -/
theorem amortize {α : Type} (p : Program α) (st : σ) (other : Marked.Domain → σ → ENNReal)
    (balance : σ → ENNReal) (step : ∀ q s, cost q s + expectedValue ((impl q).run s) (fun x => balance x.2) ≤ other q s + balance s) :
    sumRisk impl cost p st ≤ sumRisk impl other p st + balance st := by
  induction p using OracleComp.inductionOn generalizing st with
  | pure a => simp [sum_pure]
  | query_bind q k ih =>
    rw [sum_query,sum_query]
    refine (add_le_add le_rfl (expectedValue_mono ((impl q).run st) (fun x : Marked.Range q × σ => ih x.1 x.2))).trans ?_
    rw [expectedValue_add]
    exact (add_left_comm _ _ _).le.trans ((add_le_add le_rfl (step q st)).trans_eq (by ac_rfl))

end ShrincsGolfCandidate.ShrincsSecurityQueryRisk
#print axioms ShrincsGolfCandidate.ShrincsSecurityQueryRisk.union
