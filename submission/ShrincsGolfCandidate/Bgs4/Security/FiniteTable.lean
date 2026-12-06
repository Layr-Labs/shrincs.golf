import ShrincsGolfCandidate.Bgs4.Scheme
import VCVio.OracleComp.QueryTracking.QueryBound

/-!
# Finite-Table Equivalence and Fixed-Cost Security Transfer for Bgs4-S1

Ports the lazy-to-eager finite-table equivalence, exact query counting, query cutoff,
and fixed-oracle cost-domination transfer directly onto `ShrincsGolf`, specialized to
the `S = 2,899 B` `Bgs4.Scheme.idealProgram` (EXT-8 port of the Wave D file). The machine side is
kept abstract (`submission_security_of_ideal` takes any `layout`/`image` of size `bgs4Sizes`), so this
module does not import `Machine.Images` (EXT-5's 2,899 B images land there).

Key reusable pieces (including for `BlindGame.lean`):
- Functional security game (`Programs`, `machinePrograms`, `signingOracle`, `interact`,
  `checkForgery`, `game`, `experiment`, `IdealSecure`) and exact machine boundary
  (`machine_game`, `machine_experiment`).
- Query cutoff (`cut`, `cut_bound`, `cut_cost`, `cut_event`, `win_within_budget`).
- Finite-table equivalence (`footprint`, `extend`, `fixed`, `tableDraw`, `shared_eager`,
  `shared_ext`, `shared_event_le`, `shared_event_bound`).
- Exact hash-call instrumentation (`count`, `counted_ext`, `counted_event_le`).
- Fixed-oracle raw call counting (`calls`, `calls_pure`, `calls_query`, `calls_bind`,
  `calls_map`) and cost-domination transfer (`Dominates`, `game_dom`, `security_of_ideal`,
  `submission_security_of_ideal`).
-/

namespace ShrincsGolfCandidate.Bgs4.Security.FiniteTable

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Scheme
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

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

theorem replay_fails {sizes : Sizes} (programs : Programs sizes) (pk : PublicKey)
    (log : SigningLog sizes) (msg : Message) (sig : Bytes sizes.signature)
    (replayed : log.Contains msg sig) :
    checkForgery programs pk log ⟨msg, sig⟩ =
      (fun _ => false) <$> programs .verify (msg, pk, sig) := by
  simp only [checkForgery, replayed, not_true_eq_false, decide_false, Bool.and_false,
    map_eq_pure_bind]

theorem machine_signingOracle (sub : Submission) (sk : SecretKey) :
    signingOracle (machinePrograms sub) sk = sub.signingOracle sk := by
  unfold signingOracle Submission.signingOracle
  congr 1
  funext msg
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
  congr 1
  funext sk
  congr 1
  funext run
  cases run.output with
  | none => rfl
  | some pk =>
      dsimp only
      congr 1
      funext result
      rcases result with ⟨final, log⟩
      cases final <;> rfl

theorem machine_experiment (sub : Submission) (adv : Adversary sub.sizes) :
    experiment (machinePrograms sub) adv = sub.securityExperiment adv := by
  simp only [experiment, Submission.securityExperiment, machine_game]

/-! ### 2. Shared Random Oracle and Query Cutoff -/

/-- The shared random-oracle cache handler used by the competition contract. -/
def shared : QueryImpl World (StateT (QueryCache HashSpec) ProbComp) :=
  unifFwdImpl HashSpec + HashSpec.randomOracle

/-- Stop before the first query whose charge exceeds the remaining budget. -/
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

theorem cut_bound {ι α : Type} {spec : OracleSpec ι} (charge : spec.Domain → Nat)
    (program : OracleComp spec α) (budget : Nat) :
    IsQueryBound (cut charge program budget) budget
      (fun q b => charge q ≤ b) (fun q b => b - charge q) := by
  induction program using OracleComp.inductionOn generalizing budget with
  | pure value => simp
  | query_bind q next ih =>
      rw [cut_query]
      split
      · exact ⟨‹charge q ≤ budget›, fun answer => ih answer _⟩
      · simp

/-- Unwrap the additive writer while retaining the handler state. -/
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

theorem cut_cost {ι α σ : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT σ ProbComp)) (charge : spec.Domain → Nat)
    (program : OracleComp spec α) (budget : Nat) (state : σ) :
    ∀ result ∈ support (runWithState impl charge (cut charge program budget) state),
      result.2.1 ≤ budget := by
  induction program using OracleComp.inductionOn generalizing budget state with
  | pure value =>
      simp only [cut_pure, runWithState_pure, support_pure, Set.mem_singleton_iff]
      intro result hr
      subst result
      exact Nat.zero_le _
  | query_bind q next ih =>
      rw [cut_query]
      split
      · rename_i hc
        rw [runWithState_query]
        intro result hr
        rw [mem_support_bind_iff] at hr
        obtain ⟨step, _, hrest⟩ := hr
        rw [support_map, Set.mem_image] at hrest
        obtain ⟨suffix, hs, he⟩ := hrest
        have hn := ih step.1 (budget - charge q) step.2 suffix hs
        subst result
        dsimp only
        omega
      · simp only [runWithState_pure, support_pure, Set.mem_singleton_iff]
        intro result hr
        subst result
        exact Nat.zero_le _

theorem cut_event {ι α σ : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT σ ProbComp)) (charge : spec.Domain → Nat)
    (program : OracleComp spec α) (budget : Nat) (state : σ) (event : α → Nat → σ → Prop) :
    Pr[(fun result => match result.1 with
        | none => False
        | some value => event value result.2.1 result.2.2) |
      runWithState impl charge (cut charge program budget) state] =
    Pr[fun result => event result.1 result.2.1 result.2.2 ∧ result.2.1 ≤ budget |
      runWithState impl charge program state] := by
  classical
  induction program using OracleComp.inductionOn generalizing budget state event with
  | pure value => simp [runWithState_pure]
  | query_bind q next ih =>
      rw [cut_query]
      split
      · rename_i hc
        rw [runWithState_query, runWithState_query, probEvent_bind_eq_tsum, probEvent_bind_eq_tsum]
        apply tsum_congr
        intro step
        congr 1
        simp only [probEvent_map]
        have h := ih step.1 (budget - charge q) step.2
          (fun value cost finalState => event value (charge q + cost) finalState)
        convert h using 1
        · congr 1
        · congr 1
          funext result
          apply propext
          constructor <;> rintro ⟨he, hn⟩ <;> refine ⟨he, ?_⟩ <;>
            simp only at hn ⊢ <;> omega
      · rename_i hc
        rw [runWithState_pure, runWithState_query]
        simp only [probEvent_pure, if_false]
        symm
        apply probEvent_eq_zero
        intro result hr he
        rw [mem_support_bind_iff] at hr
        obtain ⟨step, _, hs⟩ := hr
        rw [support_map, Set.mem_image] at hs
        obtain ⟨suffix, _, rfl⟩ := hs
        dsimp only at he
        omega

theorem runWithState_counted {α : Type} (program : OracleComp World α)
    (cache : QueryCache HashSpec) :
    (fun result => (result.1, result.2.1)) <$> runWithState shared hashCost program cache =
      (simulateQ countedOracle program).run.run' cache := by
  simp only [runWithState, countedOracle, shared, StateT.run'_eq, Functor.map_map]
  rfl

theorem win_within_budget (program : OracleComp World Bool) (budget : Nat)
    (cache : QueryCache HashSpec) :
    Pr[fun result => result.1 = some true |
      runWithState shared hashCost (cut hashCost program budget) cache] =
    Pr[fun result => result.1 = true ∧ result.2 ≤ budget |
      (simulateQ countedOracle program).run.run' cache] := by
  rw [← runWithState_counted, probEvent_map]
  have h := cut_event shared hashCost program budget cache (fun won _ _ => won = true)
  convert h using 1
  · congr 1
    funext result
    cases result.1 <;> simp
  · rfl

/-! ### 3. Finite-Table Lazy-to-Eager Equivalence -/

/-- All hash requests reachable on any branch of `program`, including branches chosen by coins. -/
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

/-- Fill unanswered coordinates in a finite domain `D` from the eager table `g`. -/
noncomputable def extend (D : Finset Query) (c : QueryCache HashSpec) (g : D → BitVec 256) :
    Hash :=
  fun r => (c r).getD (if h : r ∈ D then g ⟨r, h⟩ else 0)

private theorem extend_update (D : Finset Query) (c : QueryCache HashSpec) (g : D → BitVec 256)
    (q : Query) (hq : q ∈ D) (hc : c q = none) (v : BitVec 256) :
    extend D (c.cacheQuery q v) g = extend D c (Function.update g ⟨q, hq⟩ v) := by
  classical
  funext r
  by_cases e : q = r
  · subst r
    simp [extend, QueryCache.cacheQuery, hc, hq]
  · by_cases hr : r ∈ D
    · have hn : (⟨r, hr⟩ : D) ≠ ⟨q, hq⟩ := fun he => e (congrArg Subtype.val he).symm
      simp [extend, QueryCache.cacheQuery, Function.update_of_ne (Ne.symm e), hr,
        Function.update_of_ne hn]
    · simp [extend, QueryCache.cacheQuery, Function.update_of_ne (Ne.symm e), hr]

/-- Keep private coin semantics and install one fixed deterministic hash `hash`. -/
def fixed (hash : Hash) : QueryImpl World ProbComp
  | .inl coin => query (spec := unifSpec) coin
  | .inr q => pure (hash q)

private theorem absorb {D : Type} [Fintype D] [DecidableEq D]
    [SampleableType (D → BitVec 256)] {α : Type}
    (q : D) (f : (D → BitVec 256) → ProbComp α) :
    𝒮[do let v ← $ᵗ BitVec 256; let g ← $ᵗ (D → BitVec 256); f (Function.update g q v)] =
      𝒮[($ᵗ (D → BitVec 256)) >>= f] := by
  have h := evalSPMF_uniformSample_bind_update (R := BitVec 256) q
  have he := congrArg (fun m => m >>= fun t => 𝒮[f t]) h
  simpa only [evalSPMF_bind, evalSPMF_pure, bind_assoc, pure_bind] using he

@[instance_reducible]
noncomputable def tableSampler (D : Finset Query) : SampleableType (D → BitVec 256) :=
  inferInstance

noncomputable def tableDraw (D : Finset Query) : ProbComp (D → BitVec 256) :=
  @uniformSample _ (tableSampler D)

@[simp] theorem probFailure_tableDraw (D : Finset Query) :
    Pr[⊥ | tableDraw D] = 0 := by
  unfold tableDraw
  simp

theorem tsum_probOutput_tableDraw (D : Finset Query) :
    ∑' g, Pr[= g | tableDraw D] = 1 := by
  rw [tsum_probOutput_eq_sub, probFailure_tableDraw, tsub_zero]

section FiniteTableProofs

attribute [local irreducible] tableDraw extend

/-- A lazy random-oracle world execution has the exact law of an eager finite table sampled
before execution on any finite superset `D` of the program's footprint. -/
theorem shared_eager {α : Type} (program : OracleComp World α) (D : Finset Query)
    (all : footprint program ⊆ D) (c : QueryCache HashSpec) :
    𝒮[(simulateQ shared program).run' c] =
      𝒮[do let g ← tableDraw D; simulateQ (fixed (extend D c g)) program] := by
  classical
  induction program using OracleComp.inductionOn generalizing c with
  | pure a =>
      apply evalSPMF_ext
      intro y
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
          · apply evalSPMF_bind_congr' _
            intro v
            exact ih v (htail v) c
          · rw [evalSPMF_bind_bind_swap]
            apply evalSPMF_bind_congr' _
            intro g
            rw [simulateQ_bind, simulateQ_spec_query]
            rfl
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
              · apply evalSPMF_bind_congr' _
                intro v
                rw [ih v (htail v) (c.cacheQuery q v)]
                apply evalSPMF_bind_congr' _
                intro g
                have hval : extend D c (Function.update g ⟨q, hq⟩ v) q = v := by
                  simp [extend, hc, hq]
                simp only [f, hval, extend_update D c g q hq hc v]
              · unfold tableDraw
                exact @absorb D _ _ (tableSampler D) α ⟨q, hq⟩ f

/-- Equality of laws under every fixed hash transfers to the shared lazy random oracle. -/
theorem shared_ext {α : Type} (p q : OracleComp World α)
    (heq : ∀ hash, 𝒮[simulateQ (fixed hash) p] = 𝒮[simulateQ (fixed hash) q]) :
    𝒮[(simulateQ shared p).run' ∅] = 𝒮[(simulateQ shared q).run' ∅] := by
  classical
  let D := footprint p ∪ footprint q
  rw [shared_eager p D Finset.subset_union_left, shared_eager q D Finset.subset_union_right]
  exact evalSPMF_bind_congr' _ fun g => heq _

/-- Pointwise fixed-hash event domination transfers to the shared lazy random oracle. -/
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

/-- A uniform bound over all fixed hashes transfers to the shared lazy random oracle. -/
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

/-- Instrument a `World` program to track the exact number of hash calls made so far. -/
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
      apply bind_congr
      intro step
      rw [Functor.map_map]
      change (simulateQ shared (count (next step.1) (used + hashCost q))).run' step.2 = _
      simpa only [Function.comp_apply, Nat.add_assoc] using ih step.1 step.2 (used + hashCost q)

theorem shared_count_eq_counted {α : Type} (program : OracleComp World α)
    (cache : QueryCache HashSpec) :
    (simulateQ shared (count program 0)).run' cache =
      (simulateQ countedOracle program).run.run' cache := by
  simpa only [project_count, Nat.zero_add] using runWithState_counted program cache

theorem footprint_count {α : Type} (program : OracleComp World α) (used : Nat) :
    footprint (count program used) = footprint program := by
  induction program using OracleComp.inductionOn generalizing used with
  | pure value => simp [count_pure]
  | query_bind q next ih =>
      rw [count_query]
      ext r
      cases q with
      | inl coin =>
          rw [mem_footprint_query_inl, mem_footprint_query_inl]
          simp [ih]
      | inr q =>
          rw [mem_footprint_query_inr, mem_footprint_query_inr]
          simp [ih]

/-- Eager finite-table form of `countedOracle` on any finite superset `D` of `footprint program`. -/
theorem counted_eager {α : Type} (program : OracleComp World α) (D : Finset Query)
    (all : footprint program ⊆ D) :
    𝒮[(simulateQ countedOracle program).run.run' ∅] =
      𝒮[do let g ← tableDraw D; simulateQ (fixed (extend D ∅ g)) (count program 0)] := by
  rw [← shared_count_eq_counted program ∅]
  exact shared_eager (count program 0) D (by rwa [footprint_count]) ∅

/-- Pointwise fixed-hash equality of counted laws transfers to `countedOracle`. -/
theorem counted_ext {α : Type} (p q : OracleComp World α)
    (heq : ∀ h, 𝒮[simulateQ (fixed h) (count p 0)] = 𝒮[simulateQ (fixed h) (count q 0)]) :
    𝒮[(simulateQ countedOracle p).run.run' ∅] = 𝒮[(simulateQ countedOracle q).run.run' ∅] := by
  rw [← shared_count_eq_counted p ∅, ← shared_count_eq_counted q ∅]
  exact shared_ext _ _ heq

/-- Pointwise fixed-hash event domination on counted runs transfers to `countedOracle`. -/
theorem counted_event_le {α β : Type} (p : OracleComp World α) (q : OracleComp World β)
    (ep : α × Nat → Prop) (eq : β × Nat → Prop)
    (hle : ∀ h, Pr[ep | simulateQ (fixed h) (count p 0)] ≤
      Pr[eq | simulateQ (fixed h) (count q 0)]) :
    Pr[ep | (simulateQ countedOracle p).run.run' ∅] ≤
      Pr[eq | (simulateQ countedOracle q).run.run' ∅] := by
  rw [← shared_count_eq_counted p ∅, ← shared_count_eq_counted q ∅]
  exact shared_event_le (count p 0) (count q 0) ep eq hle

/-- A uniform bound over all fixed hashes on counted runs transfers to `countedOracle`. -/
theorem counted_event_bound {α : Type} (p : OracleComp World α)
    (ep : α × Nat → Prop) (b : ENNReal)
    (hb : ∀ h, Pr[ep | simulateQ (fixed h) (count p 0)] ≤ b) :
    Pr[ep | (simulateQ countedOracle p).run.run' ∅] ≤ b := by
  rw [← shared_count_eq_counted p ∅]
  exact shared_event_bound (count p 0) ep b hb

/-! ### 5. Fixed-Oracle Evaluation and Raw Call Count (`calls`) -/

/-- Evaluate a `World` program with exact hash-call accounting under a fixed hash `h`,
retaining independent private coins. -/
abbrev runFixed {α : Type} (h : Hash) (p : OracleComp World α) (u : Nat) : ProbComp (α × Nat) :=
  simulateQ (fixed h) (count p u)

@[simp] theorem runFixed_pure {α : Type} (h : Hash) (a : α) (u : Nat) :
    runFixed h (pure a) u = pure (a, u) := rfl

theorem runFixed_query {α : Type} (h : Hash) (q : World.Domain)
    (k : World.Range q → OracleComp World α) (u : Nat) :
    runFixed h ((liftM (World.query q) : OracleComp World _) >>= k) u =
      fixed h q >>= fun v => runFixed h (k v) (u + hashCost q) := by
  change simulateQ (fixed h) ((liftM (World.query q) : OracleComp World _) >>= _) = _
  rw [simulateQ_bind, simulateQ_spec_query]
  rfl

theorem runFixed_bind {α β : Type} (h : Hash) (p : OracleComp World α)
    (k : α → OracleComp World β) (u : Nat) :
    runFixed h (p >>= k) u = runFixed h p u >>= fun r => runFixed h (k r.1) r.2 := by
  induction p using OracleComp.inductionOn generalizing u with
  | pure a => simp [runFixed_pure]
  | query_bind q f ih =>
      rw [bind_assoc, runFixed_query, runFixed_query, bind_assoc]
      exact bind_congr fun v => ih v _

/-- Count every raw hash call reached along the fixed-answer execution path, including repeats. -/
def calls {α : Type} (h : Hash) (p : OracleComp HashSpec α) : Nat :=
  OracleComp.construct (fun _ => 0) (fun q _ next => 1 + next (h q)) p

@[simp] theorem calls_pure {α : Type} (h : Hash) (a : α) :
    calls h (pure a) = 0 := rfl

@[simp] theorem calls_query (h : Hash) (q : Query) :
    calls h (HashSpec.query q) = 1 := rfl

@[simp] theorem calls_hQuery (h : Hash) (q : Query) :
    calls h (hQuery q) = 1 := rfl

theorem calls_query_bind {α : Type} (h : Hash) (q : Query)
    (k : BitVec 256 → OracleComp HashSpec α) :
    calls h (HashSpec.query q >>= k) = 1 + calls h (k (h q)) := rfl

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
  rw [map_eq_pure_bind, calls_bind]
  simp [calls_pure]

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
      simp [hashCost, Nat.add_assoc]
      rfl

/-! ### 6. Fixed-Cost Domination and Adaptive Game Transfer -/

/-- `machine` is dominated by `ideal` under fixed hash `h` if every monotone winning
continuation has at most the winning probability when run after `machine` (which spends
at least as many hash calls) as when run after `ideal`. -/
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
  intro x i j hji
  exact tail x i j hji km ki hcont

theorem refl_dom {α : Type} (h : Hash) (p : OracleComp World α) : Dominates h p p := by
  induction p using OracleComp.inductionOn with
  | pure x => exact pure_dom h x
  | query_bind q k ih =>
      intro u v huv km ki hcont
      simp only [runFixed_query, bind_assoc, probOutput_bind_eq_tsum]
      apply ENNReal.tsum_le_tsum
      intro a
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
    apply tsum_congr
    intro x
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
  | pure x =>
      simp only [simulateQ_pure]
      exact pure_dom h _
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

/-- General security transfer from an ideal `Programs` specification to any `Submission`
whose per-entry outputs agree with `ideal` under every fixed hash and whose raw hash-call
count is at least that of `ideal`. -/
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
  · rw [machinePrograms, evalWithAnswerFn_map]
    exact hout h p input
  · rw [machinePrograms, calls_map]
    exact hcalls h p input

/-- Main security transfer theorem from the 2,899 B `idealProgram` to any compiled RV64IM submission
with `sizes = bgs4Sizes` (instantiate with EXT-5's `Machine.Images.submission`, whose fields are
`⟨bgs4Sizes, layout, image⟩` by definition). -/
theorem submission_security_of_ideal (layout : Layout) (image : Program → Riscv.Image)
    (hsec : IdealSecure (sizes := bgs4Sizes) idealProgram)
    (hout : ∀ (h : Hash) (p : Program) (input : Input bgs4Sizes p),
      (evalWithAnswerFn h ((⟨bgs4Sizes, layout, image⟩ : Submission).run p input)).output =
        evalWithAnswerFn h (idealProgram p input))
    (hcalls : ∀ (h : Hash) (p : Program) (input : Input bgs4Sizes p),
      calls h (idealProgram p input) ≤ calls h ((⟨bgs4Sizes, layout, image⟩ : Submission).run p input)) :
    (⟨bgs4Sizes, layout, image⟩ : Submission).Security :=
  security_of_ideal (sub := ⟨bgs4Sizes, layout, image⟩) (ideal := idealProgram) hsec hout hcalls

end ShrincsGolfCandidate.Bgs4.Security.FiniteTable
