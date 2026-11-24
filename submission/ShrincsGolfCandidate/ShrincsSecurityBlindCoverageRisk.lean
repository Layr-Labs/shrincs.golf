import ShrincsGolfCandidate.ShrincsSecurityBlindDigestStep
import ShrincsGolfCandidate.ShrincsSecurityBlindRisk

/-! Coverage risk for adaptive public digest queries, conditional on the complete signing tape. -/
namespace ShrincsGolfCandidate.ShrincsSecurityBlindCoverageRisk
open ShrincsGolf OracleSpec OracleComp OracleComp.EvalDist
open ShrincsSecurityBlindCoverage (event)
open ShrincsSecurityBlindExposure (State handle initial)
open ShrincsSecurityBlindDigestCache (Valid handle_valid)
open ShrincsSecurityBlindDigestStep (price projected)
open ShrincsSecurityCircuitLabels (Half)
open ShrincsSecurityBlindBilling (answer)
open ShrincsSecurityDigestCoverage (History)
open ShrincsSecurityCoverageTrace (perQuery)
open ShrincsSecurityExposure (Exposed ExposedProgram game)
open ShrincsSecurityExposureBudget (extend probe)
open ShrincsSecurityLifetimeTape (Row)
open ShrincsSecurityBlindRisk (visible law)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000

variable (g hi : Half) (key : SecretKey)

noncomputable def step (q : Exposed.Domain) (s : State) : ProbComp (Exposed.Range q × State) :=
  simulateQ (answer g) ((handle hi key q).run s)

noncomputable def eval {α : Type} (p : ExposedProgram α) (s : State) : ProbComp (α × State) :=
  simulateQ (answer g) ((simulateQ (handle hi key) p).run s)

noncomputable def cost {α : Type} (h : History) (p : ExposedProgram α) (s : State) : ENNReal :=
  OracleComp.construct (fun _ _ => 0) (fun q _ rec s => price h q + expectedValue (step g hi key q s) (fun x => rec x.1 x.2)) p s

private theorem recurse {α : Type} (q : Exposed.Domain) (k : Exposed.Range q → ExposedProgram α) (s : State) :
    eval g hi key ((liftM (Exposed.query q) : ExposedProgram _) >>= k) s =
    step g hi key q s >>= fun x => eval g hi key (k x.1) x.2 := by
  unfold eval step; rw [run_simulateQ_query_bind,simulateQ_bind]

private theorem cost_query {α : Type} (h : History) (q : Exposed.Domain) (k : Exposed.Range q → ExposedProgram α) (s : State) :
    cost g hi key h ((liftM (Exposed.query q) : ExposedProgram _) >>= k) s =
    price h q + expectedValue (step g hi key q s) (fun x => cost g hi key h (k x.1) x.2) := rfl

private theorem accumulated {α : Type} (h : History) (p : ExposedProgram α) (s : State) :
    expectedValue (eval g hi key p s) (fun r => (r.2.probes.map (perQuery h)).sum) = cost g hi key h p s + (s.probes.map (perQuery h)).sum := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure a => simp [eval,cost,OracleComp.construct_pure]
  | query_bind q k ih =>
    rw [recurse,cost_query,expectedValue_bind]
    simp only [ih,expectedValue_add]
    have balance (z : Exposed.Range q × State) (hz : z∈support (step g hi key q s)) :
        (z.2.probes.map (perQuery h)).sum = price h q + (s.probes.map (perQuery h)).sum := by
      rw [(ShrincsSecurityBlindPublicBudget.trace hi key).step q s z (projected g _ z hz)]
      unfold extend price; cases probe q <;> simp
    have eq : expectedValue (step g hi key q s) (fun x => (x.2.probes.map (perQuery h)).sum) = price h q + (s.probes.map (perQuery h)).sum := by
      calc
        _ = expectedValue (step g hi key q s) (fun _ => price h q + (s.probes.map (perQuery h)).sum) := expectedValue_congr_of_support balance
        _ = _ := expectedValue_const probFailure_eq_zero _
    rw [eq]; ac_rfl

private theorem bounded {α : Type} (h : History) (p : ExposedProgram α) (s : State) (hv : Valid s) (clear : ¬event h s) :
    Pr[fun z => event h z.2 | eval g hi key p s] ≤ cost g hi key h p s := by
  classical
  induction p using OracleComp.inductionOn generalizing s with
  | pure a => simp [eval,cost,OracleComp.construct_pure,clear]
  | query_bind q k ih =>
    rw [recurse,cost_query,probEvent_bind_eq_expectedValue]
    refine le_trans ?_ (add_le_add (ShrincsSecurityBlindDigestStep.bound g hi key h q s hv clear) le_rfl)
    change _ ≤ Pr[fun z => event h z.2 | step g hi key q s] + expectedValue (step g hi key q s) _
    rw [←expectedValue_ite_one,←expectedValue_add]
    apply expectedValue_mono_of_support
    intro z hz; by_cases e : event h z.2
    · simp only [e,if_true]; exact probEvent_le_one.trans le_self_add
    · simp only [e,if_false,zero_add]; exact ih z.1 z.2 (handle_valid hi key q s hv z (projected g _ z hz)) e

theorem visible_bound (h : History) (a : Adversary ShrincsPrivateGame.sizes) (Q : Nat) (t : List Row) :
    Pr[fun z => event h z.2 | visible hi key a Q t] ≤ expectedValue (visible hi key a Q t) (fun z => (z.2.probes.map (perQuery h)).sum) := by
  rw [visible,probEvent_bind_eq_expectedValue,expectedValue_bind]
  apply expectedValue_mono; intro g
  let p := ShrincsQueryCutoff.cut ShrincsSecurityBlindExposure.charge (game a) Q
  change Pr[fun z => event h z.2 | eval g hi key p (initial t)] ≤ expectedValue (eval g hi key p (initial t)) _
  rw [accumulated]
  simpa only [initial,List.map_nil,List.sum_nil,add_zero] using bounded g hi key h p (initial t) (ShrincsSecurityBlindDigestCache.initial t) (ShrincsSecurityBlindCoverage.initial_clear h t)

theorem law_bound (a : Adversary ShrincsPrivateGame.sizes) (Q : Nat) (t : List Row) :
    Pr[fun z => event (ShrincsSecurityProgrammedCoverage.history t) z.2 | law a Q t] ≤ expectedValue (law a Q t)
      (fun z => (z.2.probes.map (perQuery (ShrincsSecurityProgrammedCoverage.history t))).sum) := by
  rw [law,probEvent_bind_eq_expectedValue,expectedValue_bind]; apply expectedValue_mono; intro key
  rw [probEvent_bind_eq_expectedValue,expectedValue_bind]; apply expectedValue_mono; intro hi
  exact visible_bound hi key _ a Q t

end ShrincsGolfCandidate.ShrincsSecurityBlindCoverageRisk
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindCoverageRisk.law_bound
