import ShrincsGolfCandidate.S2795.Infra
import ShrincsGolfCandidate.S2795.Counts
import VCVio.OracleComp.QueryTracking.QueryBound

/-!
# From the machine game to the ideal game, and the keygen floor (`Transfer.lean`)

Port of sections 1 to 6 of `SecTransfer.lean` of the 2,803 entry. `submission_security_of_ideal` reduces the contest's security
statement to `IdealSecure idealProgram`; `security_below_keygen` settles every budget below `KEYGEN_COMPS / 6`.
-/

namespace ShrincsGolfCandidate.S2795.Transfer

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.S2795.Budgets
  (Sizes95 sub95 idealProgram OutputRefines CompRefines OnlyQueries
   onlyQueries_pure onlyQueries_hQuery onlyQueries_bind onlyQueries_mono
   extend extend_update tableSampler tableDraw absorb)
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

/-! ### 1. Functional Security Game and Machine Boundary -/

abbrev Programs (sizes : Sizes) :=
  (p : Program) → Input sizes p → OracleComp HashSpec (Option (Output sizes p))

def machinePrograms (sub : Submission) : Programs sub.sizes :=
  fun p input => (·.output) <$> sub.run p input

def signingOracle {sizes : Sizes} (programs : Programs sizes) (sk : SecretKey) :
    QueryImpl (SigningSpec sizes) (WriterT (SigningLog sizes) (OracleComp World)) :=
  QueryImpl.withLogging fun msg => liftM (programs .sign (sk, msg))

def interact {sizes : Sizes} (programs : Programs sizes) (sk : SecretKey)
    (adv : Adversary sizes) (pk : PublicKey) :
    OracleComp World (Option (Forgery sizes) × SigningLog sizes) :=
  (simulateQ (QueryImpl.ofLift World (WriterT (SigningLog sizes) (OracleComp World)) +
    signingOracle programs sk) (adv pk)).run

def checkForgery {sizes : Sizes} (programs : Programs sizes) (pk : PublicKey)
    (log : SigningLog sizes) (forgery : Forgery sizes) : OracleComp HashSpec Bool := do
  let accepted ← programs .verify (forgery.message, pk, forgery.signature)
  return accepted.isSome && decide (¬ log.Contains forgery.message forgery.signature)

def game {sizes : Sizes} (programs : Programs sizes) (adv : Adversary sizes) :
    OracleComp World Bool := do
  let sk ← liftM ($ᵗ SecretKey : ProbComp SecretKey)
  let some pk ← liftM (programs .keygen sk) | return false
  let (final, log) ← interact programs sk adv pk
  let some forgery := final | return false
  let forged ← liftM (checkForgery programs pk log forgery)
  return decide log.WithinLifetime && forged

def experiment {sizes : Sizes} (programs : Programs sizes) (adv : Adversary sizes) :
    ProbComp (Bool × Nat) :=
  (simulateQ countedOracle (game programs adv)).run.run' ∅

def IdealSecure {sizes : Sizes} (programs : Programs sizes) : Prop :=
  ∀ (adv : Adversary sizes) (Q : Nat), 1 ≤ Q →
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment programs adv] ≤
      (Q : ENNReal) / 2 ^ SECURITY_BITS

theorem signingOracle_run {sizes : Sizes} (programs : Programs sizes)
    (sk : SecretKey) (msg : Message) :
    (signingOracle programs sk msg).run =
      (do let answer ← liftM (programs .sign (sk, msg))
          pure (answer, [⟨msg, answer⟩])) :=
  QueryImpl.run_withLogging_apply _ _

theorem machine_signingOracle (sub : Submission) (sk : SecretKey) :
    signingOracle (machinePrograms sub) sk = sub.signingOracle sk := by
  unfold signingOracle Submission.signingOracle
  congr 1; funext msg
  simp only [machinePrograms, map_eq_pure_bind, liftM_bind, liftM_pure]

theorem machine_interact (sub : Submission) (sk : SecretKey)
    (adv : Adversary sub.sizes) (pk : PublicKey) :
    interact (machinePrograms sub) sk adv pk = sub.interact sk adv pk := by
  simp only [interact, Submission.interact, machine_signingOracle]

theorem machine_checkForgery (sub : Submission) (pk : PublicKey)
    (log : SigningLog sub.sizes) (forgery : Forgery sub.sizes) :
    checkForgery (machinePrograms sub) pk log forgery = sub.checkForgery pk log forgery := by
  simp only [checkForgery, Submission.checkForgery, machinePrograms, bind_map_left]

theorem machine_game (sub : Submission) (adv : Adversary sub.sizes) :
    game (machinePrograms sub) adv = sub.game adv := by
  simp only [game, Submission.game, machine_interact, machine_checkForgery,
    machinePrograms, liftM_map, bind_map_left]
  congr 1; funext sk; congr 1; funext run
  cases run.output with
  | none => rfl
  | some pk =>
      dsimp only; congr 1; funext result
      rcases result with ⟨final, log⟩
      cases final <;> rfl

theorem machine_experiment (sub : Submission) (adv : Adversary sub.sizes) :
    experiment (machinePrograms sub) adv = sub.securityExperiment adv := by
  simp only [experiment, Submission.securityExperiment, machine_game]

/-! ### 2. Shared Random Oracle and Query Cutoff -/

def shared : QueryImpl World (StateT (QueryCache HashSpec) ProbComp) :=
  unifFwdImpl HashSpec + HashSpec.randomOracle

def cut {ι α : Type} {spec : OracleSpec ι} (charge : spec.Domain → Nat)
    (program : OracleComp spec α) : Nat → OracleComp spec (Option α) :=
  OracleComp.construct
    (fun value _ => pure (some value))
    (fun q _ recur budget =>
      if charge q ≤ budget then
        (liftM (OracleSpec.query q) : OracleComp spec (spec.Range q)) >>= fun answer =>
          recur answer (budget - charge q)
      else pure none) program

@[simp] theorem cut_pure {ι α : Type} {spec : OracleSpec ι} (charge : spec.Domain → Nat)
    (value : α) (budget : Nat) :
    cut charge (pure value) budget = pure (some value) := rfl

theorem cut_query {ι α : Type} {spec : OracleSpec ι} (charge : spec.Domain → Nat)
    (q : spec.Domain) (next : spec.Range q → OracleComp spec α) (budget : Nat) :
    cut charge ((liftM (OracleSpec.query q) : OracleComp spec (spec.Range q)) >>= next) budget =
      if charge q ≤ budget then
        (liftM (OracleSpec.query q) : OracleComp spec (spec.Range q)) >>= fun answer =>
          cut charge (next answer) (budget - charge q)
      else pure none := rfl

def runWithState {ι α σ : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT σ ProbComp)) (charge : spec.Domain → Nat)
    (program : OracleComp spec α) (state : σ) : ProbComp (α × Nat × σ) :=
  (fun result => (result.1.1, Multiplicative.toAdd result.1.2, result.2)) <$>
    ((simulateQ (impl.withAddCost charge) program).run).run state

@[simp] theorem runWithState_pure {ι α σ : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT σ ProbComp)) (charge : spec.Domain → Nat)
    (value : α) (state : σ) :
    runWithState impl charge (pure value) state = pure (value, 0, state) := by
  simp [runWithState]

theorem runWithState_query {ι α σ : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT σ ProbComp)) (charge : spec.Domain → Nat)
    (q : spec.Domain) (next : spec.Range q → OracleComp spec α) (state : σ) :
    runWithState impl charge
        ((liftM (OracleSpec.query q) : OracleComp spec (spec.Range q)) >>= next) state =
      ((impl q).run state >>= fun step =>
        (fun result => (result.1, charge q + result.2.1, result.2.2)) <$>
          runWithState impl charge (next step.1) step.2) := by
  simp [runWithState, QueryImpl.withAddCost_apply,
    WriterT.run_bind, AddWriterT.run_addTell,
    WriterT.run_liftM, StateT.run_bind, StateT.run_map,
    bind_assoc, map_bind, Functor.map_map]

theorem runWithState_counted {α : Type} (program : OracleComp World α)
    (cache : QueryCache HashSpec) :
    (fun result => (result.1, result.2.1)) <$> runWithState shared hashCost program cache =
      (simulateQ countedOracle program).run.run' cache := by
  simp only [runWithState, countedOracle, shared, StateT.run'_eq, Functor.map_map]
  rfl

/-! ### 3. Finite-Table Lazy-to-Eager Equivalence on `OracleComp World` -/

noncomputable def footprint {α : Type} (program : OracleComp World α) : Finset Query := by
  classical
  letI : DecidableEq Query := Classical.decEq Query
  exact OracleComp.construct (fun _ => ∅) (fun q _ tails =>
    let rest := Finset.univ.biUnion tails
    match q with
    | .inl _ => rest
    | .inr r => insert r rest) program

@[simp] theorem footprint_pure {α : Type} (a : α) : footprint (pure a) = ∅ := rfl

theorem mem_footprint_query_inl {α : Type} (coin : unifSpec.Domain)
    (k : World.Range (.inl coin) → OracleComp World α) (r : Query) :
    r ∈ footprint ((liftM (World.query (.inl coin)) : OracleComp World _) >>= k) ↔
      ∃ x, r ∈ footprint (k x) := by
  classical
  change r ∈ @Finset.biUnion _ _ (Classical.decEq Query) Finset.univ (fun v => footprint (k v)) ↔ _
  simp [Finset.mem_biUnion]

theorem mem_footprint_query_inr {α : Type} (q : Query)
    (k : World.Range (.inr q) → OracleComp World α) (r : Query) :
    r ∈ footprint ((liftM (World.query (.inr q)) : OracleComp World _) >>= k) ↔
      r = q ∨ ∃ x, r ∈ footprint (k x) := by
  classical
  change r ∈ @Insert.insert _ _ (@Finset.instInsert _ (Classical.decEq Query)) q
    (@Finset.biUnion _ _ (Classical.decEq Query) Finset.univ (fun v => footprint (k v))) ↔ _
  simp [Finset.mem_insert, Finset.mem_biUnion]

attribute [local irreducible] footprint

private theorem tail_mem {α : Type} (q : World.Domain) (k : World.Range q → OracleComp World α)
    (x : World.Range q) :
    footprint (k x) ⊆ footprint ((liftM (World.query q) : OracleComp World _) >>= k) := by
  intro r hr
  cases q with
  | inl coin => exact (mem_footprint_query_inl coin k r).mpr ⟨x, hr⟩
  | inr q => exact (mem_footprint_query_inr q k r).mpr (Or.inr ⟨x, hr⟩)

private theorem head_mem {α : Type} (q : Query) (k : World.Range (.inr q) → OracleComp World α) :
    q ∈ footprint ((liftM (World.query (.inr q)) : OracleComp World _) >>= k) :=
  (mem_footprint_query_inr q k q).mpr (Or.inl rfl)

def fixed (hash : Hash) : QueryImpl World ProbComp
  | .inl coin => query (spec := unifSpec) coin
  | .inr q => pure (hash q)

@[simp] theorem probFailure_tableDraw (D : Finset Query) :
    Pr[⊥ | tableDraw D] = 0 := by
  unfold tableDraw; simp

theorem tsum_probOutput_tableDraw (D : Finset Query) :
    ∑' g, Pr[= g | tableDraw D] = 1 := by
  rw [tsum_probOutput_eq_sub, probFailure_tableDraw, tsub_zero]

section FiniteTableProofs

attribute [local irreducible] tableDraw extend

theorem shared_eager {α : Type} (program : OracleComp World α) (D : Finset Query)
    (all : footprint program ⊆ D) (c : QueryCache HashSpec) :
    𝒮[(simulateQ shared program).run' c] =
      𝒮[do let g ← tableDraw D; simulateQ (fixed (extend D c g)) program] := by
  classical
  induction program using OracleComp.inductionOn generalizing c with
  | pure a =>
      apply evalSPMF_ext; intro y
      simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure,
        probOutput_bind_eq_tsum, ENNReal.tsum_mul_right, tsum_probOutput_tableDraw, one_mul]
  | query_bind q k ih =>
      have htail (x : World.Range q) := (tail_mem q k x).trans all
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, map_bind]
      change 𝒮[(shared q).run c >>= fun u => (simulateQ shared (k u.1)).run' u.2] = _
      cases q with
      | inl coin =>
          change 𝒮[((do let v ← query (spec := unifSpec) coin; pure (v, c)) : ProbComp _) >>= _] = _
          simp only [bind_assoc, pure_bind]
          trans 𝒮[do let v ← query (spec := unifSpec) coin; let g ← tableDraw D; simulateQ (fixed (extend D c g)) (k v)]
          · apply evalSPMF_bind_congr' _; intro v; exact ih v (htail v) c
          · rw [evalSPMF_bind_bind_swap]
            apply evalSPMF_bind_congr' _; intro g
            rw [simulateQ_bind, simulateQ_spec_query]; rfl
      | inr q =>
          have hq : q ∈ D := all (head_mem q k)
          change 𝒮[(HashSpec.randomOracle q).run c >>= _] = _
          rw [randomOracle.run_eq]
          simp only [simulateQ_bind, simulateQ_spec_query, fixed, pure_bind]
          cases hc : c q with
          | some v =>
              simp only [pure_bind]
              have h (g : D → BitVec 256) : extend D c g q = v := by simp [extend, hc]
              simp_rw [h]
              exact ih v (htail v) c
          | none =>
              simp only [bind_assoc, pure_bind]
              let f : (D → BitVec 256) → ProbComp α :=
                fun g => simulateQ (fixed (extend D c g)) (k (extend D c g q))
              trans 𝒮[do let v ← $ᵗ BitVec 256; let g ← tableDraw D; f (Function.update g ⟨q, hq⟩ v)]
              · apply evalSPMF_bind_congr' _; intro v
                rw [ih v (htail v) (c.cacheQuery q v)]
                apply evalSPMF_bind_congr' _; intro g
                have hval : extend D c (Function.update g ⟨q, hq⟩ v) q = v := by simp [extend, hc, hq]
                simp only [f, hval, extend_update D c g q hq hc v]
              · unfold tableDraw
                exact @absorb D _ _ (tableSampler D) α ⟨q, hq⟩ f

theorem shared_ext {α : Type} (p q : OracleComp World α)
    (heq : ∀ hash, 𝒮[simulateQ (fixed hash) p] = 𝒮[simulateQ (fixed hash) q]) :
    𝒮[(simulateQ shared p).run' ∅] = 𝒮[(simulateQ shared q).run' ∅] := by
  classical
  let D := footprint p ∪ footprint q
  rw [shared_eager p D Finset.subset_union_left, shared_eager q D Finset.subset_union_right]
  exact evalSPMF_bind_congr' _ fun g => heq _

theorem shared_event_le {α β : Type} (p : OracleComp World α) (q : OracleComp World β)
    (ep : α → Prop) (eq : β → Prop)
    (hle : ∀ h, Pr[ep | simulateQ (fixed h) p] ≤ Pr[eq | simulateQ (fixed h) q]) :
    Pr[ep | (simulateQ shared p).run' ∅] ≤ Pr[eq | (simulateQ shared q).run' ∅] := by
  classical
  let D := footprint p ∪ footprint q
  rw [← probEvent_evalSPMF, ← probEvent_evalSPMF (p := eq),
    shared_eager p D Finset.subset_union_left,
    shared_eager q D Finset.subset_union_right,
    probEvent_evalSPMF, probEvent_evalSPMF, probEvent_bind_eq_tsum, probEvent_bind_eq_tsum]
  exact ENNReal.tsum_le_tsum fun g => mul_le_mul' le_rfl (hle _)

theorem shared_event_bound {α : Type} (p : OracleComp World α) (ep : α → Prop) (b : ENNReal)
    (hb : ∀ h, Pr[ep | simulateQ (fixed h) p] ≤ b) :
    Pr[ep | (simulateQ shared p).run' ∅] ≤ b := by
  classical
  let D := footprint p
  rw [← probEvent_evalSPMF, shared_eager p D (Finset.Subset.refl _), probEvent_evalSPMF,
    probEvent_bind_eq_tsum]
  calc
    ∑' g, Pr[= g | tableDraw D] * Pr[ep | simulateQ (fixed (extend D ∅ g)) p]
        ≤ ∑' g, Pr[= g | tableDraw D] * b :=
          ENNReal.tsum_le_tsum fun g => mul_le_mul' le_rfl (hb _)
    _ = (∑' g, Pr[= g | tableDraw D]) * b := ENNReal.tsum_mul_right
    _ ≤ 1 * b := mul_le_mul' tsum_probOutput_le_one le_rfl
    _ = b := one_mul b

end FiniteTableProofs

/-! ### 4. Exact Query-Count Instrumentation -/

def count {α : Type} (program : OracleComp World α) : Nat → OracleComp World (α × Nat) :=
  OracleComp.construct (fun value used => pure (value, used)) (fun q _ recur used =>
    (liftM (World.query q) : OracleComp World (World.Range q)) >>= fun answer =>
      recur answer (used + hashCost q)) program

@[simp] theorem count_pure {α : Type} (value : α) (used : Nat) :
    count (pure value) used = pure (value, used) := rfl

theorem count_query {α : Type} (q : World.Domain) (next : World.Range q → OracleComp World α)
    (used : Nat) :
    count ((liftM (World.query q) : OracleComp World (World.Range q)) >>= next) used =
      (liftM (World.query q) : OracleComp World (World.Range q)) >>= fun answer =>
        count (next answer) (used + hashCost q) := rfl

theorem project_count {α : Type} (program : OracleComp World α) (cache : QueryCache HashSpec)
    (used : Nat) :
    (simulateQ shared (count program used)).run' cache =
      (fun result : α × Nat × QueryCache HashSpec => (result.1, used + result.2.1)) <$>
        runWithState shared hashCost program cache := by
  induction program using OracleComp.inductionOn generalizing cache used with
  | pure value => simp [count]
  | query_bind q next ih =>
      rw [count_query, simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind,
        map_bind, runWithState_query, map_bind]
      apply bind_congr; intro step
      rw [Functor.map_map]
      change (simulateQ shared (count (next step.1) (used + hashCost q))).run' step.2 = _
      simpa only [Function.comp_apply, Nat.add_assoc] using ih step.1 step.2 (used + hashCost q)

theorem shared_count_eq_counted {α : Type} (program : OracleComp World α)
    (cache : QueryCache HashSpec) :
    (simulateQ shared (count program 0)).run' cache =
      (simulateQ countedOracle program).run.run' cache := by
  simpa only [project_count, Nat.zero_add] using runWithState_counted program cache

theorem counted_event_le {α β : Type} (p : OracleComp World α) (q : OracleComp World β)
    (ep : α × Nat → Prop) (eq : β × Nat → Prop)
    (hle : ∀ h, Pr[ep | simulateQ (fixed h) (count p 0)] ≤
      Pr[eq | simulateQ (fixed h) (count q 0)]) :
    Pr[ep | (simulateQ countedOracle p).run.run' ∅] ≤
      Pr[eq | (simulateQ countedOracle q).run.run' ∅] := by
  rw [← shared_count_eq_counted p ∅, ← shared_count_eq_counted q ∅]
  exact shared_event_le (count p 0) (count q 0) ep eq hle

theorem counted_event_bound {α : Type} (p : OracleComp World α)
    (ep : α × Nat → Prop) (b : ENNReal)
    (hb : ∀ h, Pr[ep | simulateQ (fixed h) (count p 0)] ≤ b) :
    Pr[ep | (simulateQ countedOracle p).run.run' ∅] ≤ b := by
  rw [← shared_count_eq_counted p ∅]
  exact shared_event_bound (count p 0) ep b hb

/-! ### 5. Fixed-Oracle Evaluation, Raw Call Count (`calls`), and Cost Domination -/

abbrev runFixed {α : Type} (h : Hash) (p : OracleComp World α) (u : Nat) : ProbComp (α × Nat) :=
  simulateQ (fixed h) (count p u)

@[simp] theorem runFixed_pure {α : Type} (h : Hash) (a : α) (u : Nat) :
    runFixed h (pure a) u = pure (a, u) := rfl

theorem runFixed_query {α : Type} (h : Hash) (q : World.Domain)
    (k : World.Range q → OracleComp World α) (u : Nat) :
    runFixed h ((liftM (World.query q) : OracleComp World _) >>= k) u =
      fixed h q >>= fun v => runFixed h (k v) (u + hashCost q) := by
  change simulateQ (fixed h) ((liftM (World.query q) : OracleComp World _) >>= _) = _
  rw [simulateQ_bind, simulateQ_spec_query]; rfl

theorem runFixed_bind {α β : Type} (h : Hash) (p : OracleComp World α)
    (k : α → OracleComp World β) (u : Nat) :
    runFixed h (p >>= k) u = runFixed h p u >>= fun r => runFixed h (k r.1) r.2 := by
  induction p using OracleComp.inductionOn generalizing u with
  | pure a => simp [runFixed_pure]
  | query_bind q f ih =>
      rw [bind_assoc, runFixed_query, runFixed_query, bind_assoc]
      exact bind_congr fun v => ih v _

def calls {α : Type} (h : Hash) (p : OracleComp HashSpec α) : Nat :=
  OracleComp.construct (fun _ => 0) (fun q _ next => 1 + next (h q)) p

@[simp] theorem calls_pure {α : Type} (h : Hash) (a : α) : calls h (pure a) = 0 := rfl
@[simp] theorem calls_query (h : Hash) (q : Query) : calls h (HashSpec.query q) = 1 := rfl
@[simp] theorem calls_hQuery (h : Hash) (q : Query) : calls h (hQuery q) = 1 := rfl

theorem calls_bind {α β : Type} (h : Hash) (p : OracleComp HashSpec α)
    (k : α → OracleComp HashSpec β) :
    calls h (p >>= k) = calls h p + calls h (k (evalWithAnswerFn h p)) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [calls]
  | query_bind q f ih =>
      rw [bind_assoc, evalWithAnswerFn_bind]
      change 1 + calls h (f (h q) >>= k) =
        (1 + calls h (f (h q))) + calls h (k (evalWithAnswerFn h (f (h q))))
      rw [ih, Nat.add_assoc]

@[simp] theorem calls_map {α β : Type} (h : Hash) (f : α → β) (p : OracleComp HashSpec α) :
    calls h (f <$> p) = calls h p := by
  rw [map_eq_pure_bind, calls_bind]; simp [calls_pure]

theorem runFixed_liftM {α : Type} (h : Hash) (p : OracleComp HashSpec α) (u : Nat) :
    runFixed h (liftM p : OracleComp World α) u = pure (evalWithAnswerFn h p, u + calls h p) := by
  induction p using OracleComp.inductionOn generalizing u with
  | pure a => simp [calls, runFixed_pure]
  | query_bind q k ih =>
      rw [liftM_bind, evalWithAnswerFn_bind]
      change runFixed h ((liftM (World.query (.inr q)) : OracleComp World _) >>= _) u =
        pure (_, u + (1 + calls h (k (h q))))
      rw [runFixed_query]
      change (pure (h q) >>= _) = _
      rw [pure_bind, ih]
      simp [hashCost, Nat.add_assoc]; rfl

theorem runFixed_mono_cost {α : Type} (h : Hash) (p : OracleComp World α)
    (u : Nat) {r : α × Nat} (hr : r ∈ support (runFixed h p u)) : u ≤ r.2 := by
  induction p using OracleComp.inductionOn generalizing u with
  | pure a =>
    simp only [runFixed_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr; exact le_rfl
  | query_bind q k ih =>
    rw [runFixed_query, mem_support_bind_iff] at hr
    rcases hr with ⟨v, _, hv⟩
    exact le_trans (Nat.le_add_right u (hashCost q)) (ih v (u + hashCost q) hv)

def Dominates {α : Type} (h : Hash) (machine ideal : OracleComp World α) : Prop :=
  ∀ (u v : Nat), v ≤ u → ∀ (km ki : α × Nat → ProbComp Bool),
    (∀ (x : α) (i j : Nat), j ≤ i → Pr[= true | km (x, i)] ≤ Pr[= true | ki (x, j)]) →
    Pr[= true | runFixed h machine u >>= km] ≤ Pr[= true | runFixed h ideal v >>= ki]

theorem pure_dom {α : Type} (h : Hash) (x : α) : Dominates h (pure x) (pure x) := by
  intro u v huv km ki hcont
  simpa only [runFixed_pure, pure_bind] using hcont x u v huv

theorem bind_dom {α β : Type} (h : Hash) {p q : OracleComp World α}
    {f g : α → OracleComp World β}
    (head : Dominates h p q) (tail : ∀ x, Dominates h (f x) (g x)) :
    Dominates h (p >>= f) (q >>= g) := by
  intro u v huv km ki hcont
  simp only [runFixed_bind, bind_assoc]
  apply head u v huv
  intro x i j hji; exact tail x i j hji km ki hcont

theorem refl_dom {α : Type} (h : Hash) (p : OracleComp World α) : Dominates h p p := by
  induction p using OracleComp.inductionOn with
  | pure x => exact pure_dom h x
  | query_bind q k ih =>
      intro u v huv km ki hcont
      simp only [runFixed_query, bind_assoc, probOutput_bind_eq_tsum]
      apply ENNReal.tsum_le_tsum; intro a
      apply mul_le_mul' le_rfl
      simpa only [probOutput_bind_eq_tsum] using
        ih a (u + hashCost q) (v + hashCost q) (Nat.add_le_add_right huv _) km ki hcont

theorem map_dom {α β : Type} (h : Hash) (f : α → β) {p q : OracleComp World α}
    (hle : Dominates h p q) : Dominates h (f <$> p) (f <$> q) := by
  simp only [map_eq_pure_bind]
  exact bind_dom h hle (fun x => pure_dom h (f x))

theorem raw_dom {α : Type} (h : Hash) (p q : OracleComp HashSpec α)
    (hout : evalWithAnswerFn h p = evalWithAnswerFn h q)
    (hcost : calls h q ≤ calls h p) :
    Dominates h (liftM p) (liftM q) := by
  intro u v huv km ki hcont
  simp only [runFixed_liftM, pure_bind, hout]
  exact hcont _ _ _ (Nat.add_le_add huv hcost)

theorem budget_dom {α : Type} (h : Hash) (p q : OracleComp World α)
    (hle : Dominates h p q) (win : α → Prop) (Q : Nat) :
    Pr[fun r => win r.1 ∧ r.2 ≤ Q | runFixed h p 0] ≤
      Pr[fun r => win r.1 ∧ r.2 ≤ Q | runFixed h q 0] := by
  classical
  let done : α × Nat → ProbComp Bool := fun r => pure (decide (win r.1 ∧ r.2 ≤ Q))
  have hcont (x : α) (i j : Nat) (hji : j ≤ i) :
      Pr[= true | done (x, i)] ≤ Pr[= true | done (x, j)] := by
    by_cases hx : win x ∧ i ≤ Q
    · have hx' : win x ∧ j ≤ Q := ⟨hx.1, hji.trans hx.2⟩
      simp [done, hx, hx']
    · simp [done, hx]
  have hr := hle 0 0 le_rfl done done hcont
  have hproj (r : ProbComp (α × Nat)) :
      Pr[= true | r >>= done] = Pr[fun z => win z.1 ∧ z.2 ≤ Q | r] := by
    rw [probOutput_bind_eq_tsum, probEvent_eq_tsum_ite]
    apply tsum_congr; intro x
    by_cases hx : win x.1 ∧ x.2 ≤ Q <;> simp [done, hx]
  simpa only [hproj] using hr

def Entries {sizes : Sizes} (h : Hash) (machine ideal : Programs sizes) : Prop :=
  ∀ p (input : Input sizes p), Dominates h (liftM (machine p input)) (liftM (ideal p input))

private abbrev gameHandlers {sizes : Sizes} (programs : Programs sizes) (sk : SecretKey) :=
  QueryImpl.ofLift World (WriterT (SigningLog sizes) (OracleComp World)) +
    signingOracle programs sk

theorem handler_dom {sizes : Sizes} (h : Hash) (machine ideal : Programs sizes)
    (entry : Entries h machine ideal) (sk : SecretKey) (q : (World + SigningSpec sizes).Domain) :
    Dominates h ((gameHandlers machine sk q).run) ((gameHandlers ideal sk q).run) := by
  cases q with
  | inl q => exact refl_dom h _
  | inr msg =>
      change Dominates h ((signingOracle machine sk msg).run) ((signingOracle ideal sk msg).run)
      rw [signingOracle_run, signingOracle_run]
      exact bind_dom h (entry .sign (sk, msg)) (fun _ => pure_dom h _)

theorem interaction_dom {sizes : Sizes} {α : Type} (h : Hash) (machine ideal : Programs sizes)
    (entry : Entries h machine ideal) (sk : SecretKey)
    (a : OracleComp (World + SigningSpec sizes) α) :
    Dominates h ((simulateQ (gameHandlers machine sk) a).run)
      ((simulateQ (gameHandlers ideal sk) a).run) := by
  induction a using OracleComp.inductionOn with
  | pure x => simp only [simulateQ_pure]; exact pure_dom h _
  | query_bind q k ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind]
      exact bind_dom h (handler_dom h machine ideal entry sk q) (fun v => map_dom h _ (ih v.1))

theorem verify_dom {sizes : Sizes} (h : Hash) (machine ideal : Programs sizes)
    (entry : Entries h machine ideal) (pk : PublicKey) (log : SigningLog sizes)
    (forgery : Forgery sizes) :
    Dominates h (liftM (checkForgery machine pk log forgery))
      (liftM (checkForgery ideal pk log forgery)) := by
  simp only [checkForgery, liftM_bind, liftM_pure]
  exact bind_dom h (entry .verify (forgery.message, pk, forgery.signature))
    (fun _ => pure_dom h _)

theorem game_dom {sizes : Sizes} (h : Hash) (machine ideal : Programs sizes)
    (entry : Entries h machine ideal) (adv : Adversary sizes) :
    Dominates h (game machine adv) (game ideal adv) := by
  unfold game
  apply bind_dom h (refl_dom h _)
  intro sk
  apply bind_dom h (entry .keygen sk)
  rintro (_ | pk)
  · exact pure_dom h false
  · apply bind_dom h (interaction_dom h machine ideal entry sk (adv pk))
    rintro ⟨(_ | forgery), log⟩
    · exact pure_dom h false
    · exact bind_dom h (verify_dom h machine ideal entry pk log forgery) (fun _ => pure_dom h _)

/-- Machine hash-call lower bound contract for S = 2,790. -/
def CallsDom (layout : Layout) (image : Program → Riscv.Image) : Prop :=
  ∀ (h : Hash) (p : Program) (input : Input Sizes95 p),
    calls h (idealProgram p input) ≤ calls h ((sub95 layout image).run p input)

theorem security_of_ideal {sub : Submission} {ideal : Programs sub.sizes}
    (hsec : IdealSecure ideal)
    (hout : ∀ (h : Hash) (p : Program) (input : Input sub.sizes p),
      (evalWithAnswerFn h (sub.run p input)).output = evalWithAnswerFn h (ideal p input))
    (hcalls : ∀ (h : Hash) (p : Program) (input : Input sub.sizes p),
      calls h (ideal p input) ≤ calls h (sub.run p input)) :
    sub.Security := by
  intro adv Q hQ
  refine (counted_event_le (sub.game adv) (game ideal adv)
    (fun r => r.1 = true ∧ r.2 ≤ Q) (fun r => r.1 = true ∧ r.2 ≤ Q) ?_).trans (hsec adv Q hQ)
  intro h
  rw [← machine_game sub adv]
  apply budget_dom h (game (machinePrograms sub) adv) (game ideal adv) _ (fun r => r = true) Q
  apply game_dom h (machinePrograms sub) ideal
  intro p input
  apply raw_dom h (machinePrograms sub p input) (ideal p input)
  · rw [machinePrograms, evalWithAnswerFn_map]; exact hout h p input
  · rw [machinePrograms, calls_map]; exact hcalls h p input

theorem submission_security_of_ideal (layout : Layout) (image : Program → Riscv.Image)
    (hsec : IdealSecure (sizes := Sizes95) idealProgram)
    (hout : OutputRefines layout image)
    (hcalls : CallsDom layout image) :
    (sub95 layout image).Security :=
  security_of_ideal (sub := sub95 layout image) (ideal := idealProgram) hsec hout hcalls

/-! ### 6. Keygen makes at least `KEYGEN_COMPS / 6` calls -/

theorem compBlocks_le_mul_calls (h : Hash) (B : Nat) {α : Type} (oa : OracleComp HashSpec α)
    (hB : OnlyQueries (fun q => q.blocks ≤ B) oa) :
    compBlocks h oa ≤ B * calls h oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [compBlocks, calls]
  | query_bind q k ih =>
    have h1 : q.blocks ≤ B := hB.1
    have h2 : compBlocks h (k (h q)) ≤ B * calls h (k (h q)) := ih (h q) (hB.2 (h q))
    change q.blocks + compBlocks h (k (h q)) ≤ B * (1 + calls h (k (h q)))
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add h1 h2


/-- Every query has at most 6 blocks. -/
abbrev Le6 {α : Type} (oa : OracleComp HashSpec α) : Prop := OnlyQueries (fun q => q.blocks ≤ 6) oa

theorem le6_hQuery {q : Query} (hq : q.blocks ≤ 6) : Le6 (hQuery q) := (onlyQueries_hQuery _ q).mpr hq

theorem le6_seqM {α : Type} {f : Nat → OracleComp HashSpec α} (hf : ∀ j, Le6 (f j)) : ∀ n i, Le6 (seqM f n i)
  | 0, _ => onlyQueries_pure _ _
  | n + 1, i => onlyQueries_bind (hf i) fun _ => onlyQueries_bind (le6_seqM hf n (i + 1)) fun _ => onlyQueries_pure _ _

theorem le6_htNodeHashM (l tree idx k : Nat) (a b : Node) : Le6 (htNodeHashM l tree idx k a b) := by
  have hs : ∀ n j x, Le6 (repStepsM (wireHRep l tree idx k) n j x) := by
    intro n; induction n with
    | zero => intro j x; exact onlyQueries_pure _ _
    | succ n ih => intro j x; exact onlyQueries_bind (le6_hQuery (by rw [blocks_wireHRep]; omega)) fun _ => ih _ _
  exact onlyQueries_bind (le6_hQuery (by rw [blocks_wireH]; omega)) fun _ => hs _ _ _

theorem le6_coefsM (seed : BitVec 128) (l tree g : Nat) : Le6 (coefsM seed l tree g) :=
  onlyQueries_bind (le6_seqM (fun _ => le6_hQuery (by rw [blocks_wirePrfHt]; omega)) _ _) fun _ => onlyQueries_pure _ _

theorem le6_htChainM (l tree lf ch : Nat) : ∀ steps st nd, Le6 (htChainM l tree lf ch st steps nd) := by
  intro steps; induction steps with
  | zero => intro st nd; exact onlyQueries_pure _ _
  | succ n ih => intro st nd; exact onlyQueries_bind (le6_hQuery (by rw [blocks_wireF]; omega)) fun _ => ih _ _

theorem le6_htLeafM (l tree lf : Nat) (coefs ds : List Nat) : Le6 (htLeafM l tree lf coefs ds) :=
  onlyQueries_bind (le6_seqM (fun _ => onlyQueries_bind (le6_htChainM _ _ _ _ _ _ _) fun _ =>
      onlyQueries_bind (le6_htChainM _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _) _ _) fun _ =>
    onlyQueries_bind (le6_hQuery (by rw [blocks_wireWotsLeaf])) fun _ => onlyQueries_pure _ _

theorem le6_htLeavesM (seed : BitVec 128) (l tree : Nat) (pre : Option Pre) (ds : List Nat) : Le6 (htLeavesM seed l tree pre ds) := by
  refine onlyQueries_bind (le6_seqM (fun g => ?_) _ _) fun _ => onlyQueries_pure _ _
  have hj : ∀ co, Le6 (seqM (fun j => match pre with
      | some p => if p.lf = 4 * g + j then pure (p.nd, []) else htLeafM l tree (4 * g + j) co ds
      | none => htLeafM l tree (4 * g + j) co ds) (grpLeaves l g) 0) := by
    refine fun co => le6_seqM (fun j => ?_) _ _
    cases pre with
    | none => exact le6_htLeafM _ _ _ _ _
    | some p => dsimp only; split_ifs; exacts [onlyQueries_pure _ _, le6_htLeafM _ _ _ _ _]
  cases pre with
  | none => exact onlyQueries_bind (le6_coefsM _ _ _ _) hj
  | some p => dsimp only; split_ifs; exacts [onlyQueries_bind (onlyQueries_pure _ _) hj, onlyQueries_bind (le6_coefsM _ _ _ _) hj]

theorem le6_htLevelsM (l tree : Nat) (sh : List Node) : ∀ n k cur, Le6 (htLevelsM l tree sh n k cur) := by
  intro n; induction n with
  | zero => intro k cur; exact onlyQueries_pure _ _
  | succ n ih =>
    intro k cur
    exact onlyQueries_bind (le6_seqM (fun _ => onlyQueries_bind (le6_htNodeHashM _ _ _ _ _ _) fun _ => onlyQueries_pure _ _) _ _) fun _ =>
      onlyQueries_bind (ih _ _) fun _ => onlyQueries_pure _ _

theorem le6_htTreeM (seed : BitVec 128) (l tree : Nat) (pre : Option Pre) (ds : List Nat) : Le6 (htTreeM seed l tree pre ds) :=
  onlyQueries_bind (le6_htLeavesM _ _ _ _ _) fun _ => onlyQueries_bind (le6_htLevelsM _ _ _ _ _ _) fun _ => onlyQueries_pure _ _

theorem le6_keygenIdeal (sk : SecretKey) : Le6 (keygenIdeal sk) :=
  onlyQueries_bind (le6_htTreeM _ _ _ _ _) fun _ => onlyQueries_bind (le6_htNodeHashM _ _ _ _ _ _) fun _ => onlyQueries_pure _ _

theorem calls_keygenIdeal_ge (h : Hash) (sk : SecretKey) : KEYGEN_COMPS / 6 ≤ calls h (keygenIdeal sk) := by
  have hle := compBlocks_le_mul_calls h 6 (keygenIdeal sk) (le6_keygenIdeal sk)
  rw [compBlocks_keygenIdeal] at hle
  exact Nat.div_le_of_le_mul hle

/-- Generic keygen call-floor theorem: if every keygen call costs `≥ K` raw hash calls,
    no adversary wins within budget `Q < K`. -/
theorem security_below_keygen_of {sizes : Sizes} (programs : Programs sizes) (K : Nat)
    (hkg : ∀ h sk, K ≤ calls h (programs .keygen sk))
    (adv : Adversary sizes) (Q : Nat) (hQ : Q < K) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment programs adv] = 0 := by
  apply le_antisymm _ zero_le
  refine counted_event_bound (game programs adv) (fun r => r.1 = true ∧ r.2 ≤ Q) 0 fun h => ?_
  apply le_of_eq
  rw [probEvent_eq_zero_iff]
  intro r hr hwin
  change r ∈ support (runFixed h (game programs adv) 0) at hr
  unfold game at hr
  rw [runFixed_bind, mem_support_bind_iff] at hr
  obtain ⟨⟨sk, u0⟩, _, hr1⟩ := hr
  rw [runFixed_bind, runFixed_liftM, pure_bind] at hr1
  have h1 : K ≤ calls h (programs .keygen sk) := hkg h sk
  have hmono := runFixed_mono_cost h _ (u0 + calls h (programs .keygen sk)) hr1
  omega

/-- A budget below `KEYGEN_COMPS / 6` does not even pay for keygen, so the winning probability is 0. -/
theorem security_below_keygen (adv : Adversary Sizes95) (Q : Nat) (hQ : Q < KEYGEN_COMPS / 6) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] = 0 :=
  security_below_keygen_of idealProgram (KEYGEN_COMPS / 6)
    (fun h sk => by change KEYGEN_COMPS / 6 ≤ calls h (some <$> keygenIdeal sk); rw [calls_map]; exact calls_keygenIdeal_ge h sk)
    adv Q hQ

end ShrincsGolfCandidate.S2795.Transfer
