/- Adapted from public V3 SecCoverage and SecFinishBase. Each marker uses the
   sparse physical tag and the 54 literal registered route coordinates. -/
import ShrincsGolfCandidate.Sparse2928.Proof.SparseTapeDensity
namespace ShrincsGolfCandidate.V3.SparseCoverageMonitor
open ShrincsGolf Requests OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Sparse2928
open ShrincsGolfCandidate.Sparse2928.SampleTape
open SecCoverage (mean_bind mean_const mean_indicator mean_pure)
open scoped ENNReal
open SparseAdvance (Row)
set_option maxHeartbeats 600000
set_option maxRecDepth 7000

abbrev TapeState := SparseAdvance.State × List SparseAdvance.Row

noncomputable def rate (h : List Fields) (q : Query) : ENNReal :=
  if _root_.Sparse2928.tag q = 3 then density h else 0

def probes : SparseAdvance.TapeSpec.Domain → List Query
  | .inl (.inr q) => [q]
  | _ => []

noncomputable def step (q : SparseAdvance.TapeSpec.Domain) (s : TapeState) :
    ProbComp (SparseAdvance.TapeSpec.Range q × TapeState) :=
  match q with
  | .inl q => (fun z => (z.1, z.2, s.2)) <$> (SparseAdvance.ordinary q).run s.1
  | .inr m => SparseAdvance.signFrom s.1 m s.2

def marked (h : List Fields) (s : TapeState) :
    (q : SparseAdvance.TapeSpec.Domain) → SparseAdvance.TapeSpec.Range q → Prop
  | .inl (.inr q), x => _root_.Sparse2928.tag q = 3 ∧ s.1.cache q = none ∧ (listed h x)
  | _, _ => False

theorem raw_coverage_charge (h : List Fields) (s : SparseAdvance.State) (q : Query) :
    Pr[fun x => s.cache q = none ∧ (listed h x.1) | SparseAdvance.raw q s] ≤ density h := by
  rw [SparseAdvance.raw, probEvent_map, randomOracle.run_eq]
  cases hc : s.cache q with
  | some _ => simp
  | none =>
    simp only [true_and, ← map_eq_pure_bind, probEvent_map, Function.comp_def]
    exact le_rfl

theorem step_charge (h : List Fields) (q : SparseAdvance.TapeSpec.Domain) (s : TapeState) :
    Pr[fun z => marked h s q z.1 | step q s] ≤ ((probes q).map (rate h)).sum := by
  cases q with
  | inr m => simp [marked, probes]
  | inl w =>
    cases w with
    | inl n => simp [marked, probes]
    | inr q =>
      by_cases ht : _root_.Sparse2928.tag q = 3
      swap
      · simp [marked, probes, rate, ht]
      simp only [step, SparseAdvance.ordinary, StateT.run,
        probEvent_map, marked, probes, rate, ht, true_and, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, if_true, Function.comp_def]
      exact raw_coverage_charge h s.1 q

structure Observed (α : Type) where
  value : α
  state : TapeState
  calls : List Query
  hit : Bool

noncomputable def record {α : Type} (h : List Fields) (s : TapeState)
    (q : SparseAdvance.TapeSpec.Domain) (v : SparseAdvance.TapeSpec.Range q) (z : Observed α) : Observed α := by
  classical
  exact {z with calls := probes q ++ z.calls, hit := decide (marked h s q v) || z.hit}

/-- The monitor records whether a fresh raw digest was covered, including a
    digest first read during the verifier. Its flags do not affect its choices. -/
noncomputable def observe {α : Type} (h : List Fields) (p : OracleComp SparseAdvance.TapeSpec α) :
    TapeState → ProbComp (Observed α) :=
  OracleComp.construct (fun a s => pure ⟨a, s, [], false⟩) (fun q _ rec s => do
    let (v, s') ← step q s
    record h s q v <$> rec v s') p

/-- Forgetting the monitor restores the programmed experiment with the same
    tape and public cache. -/
theorem observe_projection {α : Type} (h : List Fields) (p : OracleComp SparseAdvance.TapeSpec α)
    (s : TapeState) :
    (fun z => (z.value, z.state.1)) <$> observe h p s = SparseAdvance.digestRun p s.1 s.2 := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure a => simp [observe, SparseAdvance.digestRun, construct_pure]
  | query_bind q k ih =>
    simp only [observe, SparseAdvance.digestRun, construct_query_bind, map_bind, Functor.map_map]
    change (step q s >>= fun x => (fun z => (z.value, z.state.1)) <$> observe h (k x.1) x.2) = _
    simp only [ih]
    cases q with
    | inl w => simp only [step, bind_map_left]; rfl
    | inr m => rfl

theorem coverage_charge {α : Type} (h : List Fields) (p : OracleComp SparseAdvance.TapeSpec α)
    (s : TapeState) :
    Pr[fun z => z.hit = true | observe h p s] ≤
      expectedValue (observe h p s) (fun z => (z.calls.map (rate h)).sum) := by
  classical
  induction p using OracleComp.inductionOn generalizing s with
  | pure a => simp [observe, construct_pure]
  | query_bind q k ih =>
    simp only [observe, construct_query_bind]
    change Pr[fun z : Observed α => z.hit = true | step q s >>= fun x =>
      record h s q x.1 <$> observe h (k x.1) x.2] ≤
        expectedValue (step q s >>= fun x => record h s q x.1 <$> observe h (k x.1) x.2)
          (fun z => (z.calls.map (rate h)).sum)
    rw [probEvent_bind_eq_expectedValue, mean_bind]
    have he (x : SparseAdvance.TapeSpec.Range q × TapeState) :
        expectedValue (record h s q x.1 <$> observe h (k x.1) x.2) (fun z => (z.calls.map (rate h)).sum) =
          ((probes q).map (rate h)).sum + expectedValue (observe h (k x.1) x.2) (fun z => (z.calls.map (rate h)).sum) := by
      simp only [map_eq_pure_bind, mean_bind, mean_pure, record, List.map_append, List.sum_append,
        expectedValue_add, mean_const]
    simp only [he, expectedValue_add, mean_const]
    refine le_trans ?_ (add_le_add (step_charge h q s) le_rfl)
    rw [← mean_indicator, ← expectedValue_add]
    apply expectedValue_mono
    intro x
    rw [probEvent_map]
    by_cases hx : marked h s q x.1
    · simp only [hx, if_true]
      exact probEvent_le_one.trans le_self_add
    · simp only [Function.comp_def, record, hx, decide_false, Bool.false_or, if_false, zero_add]
      exact ih x.1 x.2

theorem tapeCoverage_budget {α : Type} (Q : Nat)
    (run : List Row → ProbComp α) (covered : α → Prop)
    (charge : ∀ t, Pr[covered | run t] ≤
      (Q : ENNReal) * density (signingHistory t)) :
    Pr[covered | SparseAdvance.sample life >>= run] ≤ (Q : ENNReal) * BlindCore.risk := by
  rw [probEvent_bind_eq_expectedValue]
  refine (expectedValue_mono _ charge).trans ?_
  have factor :
      expectedValue (SparseAdvance.sample life) (fun t => (Q : ENNReal) *
        density (signingHistory t)) =
      (Q : ENNReal) *
        expectedValue (SparseAdvance.sample life) (fun t => density (signingHistory t)) := by
    simp only [expectedValue, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun t => mul_left_comm _ _ _
  rw [factor]
  exact mul_le_mul' le_rfl mean_physical_tape

theorem adaptiveTapeCoverage {α : Type} (Q : Nat)
    (program : List Row → OracleComp SparseAdvance.TapeSpec α)
    (bounded : ∀ t z, z ∈ support (observe (signingHistory t) (program t)
      (SparseAdvance.initial, t)) → z.calls.length ≤ Q) :
    Pr[fun z => z.hit = true | SparseAdvance.sample life >>= fun t =>
      observe (signingHistory t) (program t) (SparseAdvance.initial, t)] ≤
      (Q : ENNReal) * BlindCore.risk := by
  apply tapeCoverage_budget Q
  intro t
  let history := signingHistory t
  have sum_le (qs : List Query) :
      (qs.map (rate history)).sum ≤ (qs.length : ENNReal) * density history := by
    induction qs with
    | nil => simp
    | cons q qs ih =>
      have step : rate history q ≤ density history := by
        unfold rate
        split <;> simp
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
      rw [add_comm ((qs.length : ENNReal) * density history)]
      exact add_le_add step ih
  refine (coverage_charge history (program t) _).trans ?_
  refine (expectedValue_mono_of_support (fun z hz => (sum_le z.calls).trans ?_)).trans_eq
    (mean_const _ _)
  exact mul_le_mul' (by exact_mod_cast bounded t z hz) le_rfl


end ShrincsGolfCandidate.V3.SparseCoverageMonitor
#print axioms ShrincsGolfCandidate.V3.SparseCoverageMonitor.adaptiveTapeCoverage
