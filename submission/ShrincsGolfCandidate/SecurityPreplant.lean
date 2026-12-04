import ShrincsGolfCandidate.SecurityOccupancy
import ShrincsGolfCandidate.SecurityContradiction

/-!
# Security Pre-Planting Infrastructure (`SecurityPreplant.lean`)

Provides the core probabilistic building blocks for the EUF-CMA proof:
1. `SpecRefines` transport: exact equality `sub.securityExperiment adv = specSecurityExperiment adv`.
2. Exact hash-call budget cutoff (`cutWorld`) and signing-oracle lifetime cap (`capSign`), reducing
   `Pr[won ∧ calls ≤ Q | specSecurityExperiment adv]` to a plain `unifFwdImpl + HashSpec.randomOracle`
   experiment with at most `Q - 2` post-keygen hash calls and at most `LIFETIME` signing calls.
3. Generic lazy-oracle pre-planting (`presample_query_cache`, `presample_dag_hashCache`), stated
   via `SameDist` (pointwise equality of `Pr[= x | ·]`, needing no `MeasurableSpace` instances).
4. Exact bit-field equivalence `digestEquiv : BitVec 256 ≃ Fin (2^17) × TapeRow × Fin (2^79)`,
   `patchRow` tape coupling, and `prob_tapeCovers_le_forsDensity`.
-/

namespace ShrincsGolfCandidate.SecurityPreplant

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
  ShrincsGolfCandidate.Params ShrincsGolfCandidate.Queries ShrincsGolfCandidate.Spec
  ShrincsGolfCandidate.SpecCorrectness ShrincsGolfCandidate.SpecCounts
  ShrincsGolfCandidate.FiniteTable ShrincsGolfCandidate.Completeness
  ShrincsGolfCandidate.SecurityOccupancy ShrincsGolfCandidate.SecurityContradiction

/-! ### 0. Pointwise distribution equality (`SameDist`) -/

/-- Two `ProbComp` computations have the same distribution iff they assign the same probability to
every output. Requires no `MeasurableSpace` instances. -/
def SameDist {α : Type} (ma mb : ProbComp α) : Prop :=
  ∀ x : α, Pr[= x | ma] = Pr[= x | mb]

theorem SameDist.refl {α : Type} (ma : ProbComp α) : SameDist ma ma :=
  fun _ => rfl

theorem SameDist.symm {α : Type} {ma mb : ProbComp α} (h : SameDist ma mb) : SameDist mb ma :=
  fun x => (h x).symm

theorem SameDist.trans {α : Type} {ma mb mc : ProbComp α}
    (h1 : SameDist ma mb) (h2 : SameDist mb mc) : SameDist ma mc :=
  fun x => (h1 x).trans (h2 x)

theorem SameDist.probEvent_eq {α : Type} {ma mb : ProbComp α} (h : SameDist ma mb) (P : α → Prop) :
    Pr[P | ma] = Pr[P | mb] := by
  classical
  rw [probEvent_eq_tsum_ite, probEvent_eq_tsum_ite]
  congr 1; funext x; rw [h x]

theorem SameDist.expectedValue_eq {α : Type} {ma mb : ProbComp α} (h : SameDist ma mb)
    (f : α → ENNReal) : expectedValue ma f = expectedValue mb f := by
  rw [expectedValue_def, expectedValue_def]
  congr 1; funext x; rw [h x]

theorem SameDist.bind_left {α β : Type} {ma mb : ProbComp α} (h : SameDist ma mb)
    (k : α → ProbComp β) : SameDist (ma >>= k) (mb >>= k) := by
  intro y
  rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
  congr 1; funext x; rw [h x]

theorem SameDist.bind_right {α β : Type} (ma : ProbComp α) {k1 k2 : α → ProbComp β}
    (h : ∀ x, SameDist (k1 x) (k2 x)) : SameDist (ma >>= k1) (ma >>= k2) := by
  intro y
  rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
  congr 1; funext x; rw [h x y]

theorem SameDist.bind_comm {α β γ : Type} (ma : ProbComp α) (mb : ProbComp β)
    (f : α → β → ProbComp γ) :
    SameDist (ma >>= fun a => mb >>= fun b => f a b)
             (mb >>= fun b => ma >>= fun a => f a b) := by
  intro z
  simp_rw [probOutput_bind_eq_tsum, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  congr 1; funext b; congr 1; funext a; ring

theorem SameDist.bind_const {α β : Type} (ma : ProbComp α) [NeverFail ma] (mb : ProbComp β) :
    SameDist (ma >>= fun _ => mb) mb := by
  intro y
  rw [probOutput_bind_eq_tsum, ENNReal.tsum_mul_right]
  have h1 : (∑' a : α, Pr[= a | ma]) = 1 := by
    have htrue : Pr[fun _ => True | ma] = 1 := by simp
    rw [probEvent_eq_tsum_ite] at htrue
    simp only [↓reduceIte] at htrue
    exact htrue
  rw [h1, one_mul]

/-! ### 1. `SpecRefines` and exact `specGame` / `specSecurityExperiment` transport -/

/-- Exact `OracleComp HashSpec` output refinement between a `Submission` and `specProgram`. -/
def SpecRefines (layout : Layout) (image : Program → Riscv.Image) : Prop :=
  let sub : Submission := ⟨Params.sizes, layout, image⟩
  ∀ (p : Program) (input : Input Params.sizes p),
    (fun r => r.output) <$> sub.run p input = specProgram p input

theorem specRefines_outputRefines {layout : Layout} {image : Program → Riscv.Image}
    (h : SpecRefines layout image) : OutputRefines layout image := by
  intro hash p input
  have h1 := congrArg (evalWithAnswerFn hash) (h p input)
  simpa [evalWithAnswerFn_map] using h1

/-- Signing oracle driven directly by `specProgram .sign`. -/
def specSigningOracle (sk : SecretKey) :
    QueryImpl (SigningSpec Params.sizes)
      (WriterT (SigningLog Params.sizes) (OracleComp World)) :=
  QueryImpl.withLogging fun request =>
    liftM (specProgram .sign (sk, request))

/-- Adversary interaction against `specSigningOracle`. -/
def specInteract (sk : SecretKey) (adversary : Adversary Params.sizes) (pk : PublicKey) :
    OracleComp World (Option (Forgery Params.sizes) × SigningLog Params.sizes) :=
  (simulateQ (QueryImpl.ofLift World (WriterT (SigningLog Params.sizes) (OracleComp World)) +
    specSigningOracle sk) (adversary pk)).run

/-- Forgery check driven directly by `specProgram .verify`. -/
def specCheckForgery (pk : PublicKey) (log : SigningLog Params.sizes)
    (forgery : Forgery Params.sizes) : OracleComp HashSpec Bool := do
  let ok ← verifySpec forgery.message pk (decodeSig forgery.signature)
  return ok && decide (¬ log.Contains forgery.message forgery.signature)

/-- Spec-level strong-unforgeability game. -/
def specGame (adversary : Adversary Params.sizes) : OracleComp World Bool := do
  let sk ← liftM ($ᵗ SecretKey : ProbComp SecretKey)
  let pk ← liftM (keygenSpec sk)
  let (final, log) ← specInteract sk adversary pk
  let some forgery := final | return false
  let forged ← liftM (specCheckForgery pk log forgery)
  return decide log.WithinLifetime && forged

/-- Spec-level counted security experiment. -/
def specSecurityExperiment (adversary : Adversary Params.sizes) : ProbComp (Bool × Nat) :=
  (simulateQ countedOracle (specGame adversary)).run.run' ∅

private theorem liftM_map_eq {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
    [MonadLiftT m n] [LawfulMonadLiftT m n] {α β : Type} (f : α → β) (oa : m α) :
    (do let x ← (liftM oa : n α); pure (f x)) = (liftM (f <$> oa) : n β) := by
  rw [map_eq_bind_pure_comp, liftM_bind]
  simp

theorem specRefines_signingOracle_eq {layout : Layout} {image : Program → Riscv.Image}
    (href : SpecRefines layout image) (sk : SecretKey) :
    (Submission.mk Params.sizes layout image).signingOracle sk = specSigningOracle sk := by
  unfold Submission.signingOracle specSigningOracle
  congr 1
  funext request
  have h1 := href .sign (sk, request)
  exact (liftM_map_eq (m := OracleComp HashSpec) (n := OracleComp World)
    (fun r => r.output) ((Submission.mk Params.sizes layout image).run .sign (sk, request))).trans
    (congrArg liftM h1)

theorem specRefines_checkForgery_eq {layout : Layout} {image : Program → Riscv.Image}
    (href : SpecRefines layout image) (pk : PublicKey) (log : SigningLog Params.sizes)
    (forgery : Forgery Params.sizes) :
    (Submission.mk Params.sizes layout image).checkForgery pk log forgery =
      specCheckForgery pk log forgery := by
  unfold Submission.checkForgery specCheckForgery
  have hv := href .verify (forgery.message, pk, forgery.signature)
  have hstep : (do
      let verify ← (Submission.mk Params.sizes layout image).run .verify
        (forgery.message, pk, forgery.signature)
      return verify.output.isSome && decide (¬ log.Contains forgery.message forgery.signature)) =
      (do
        let out ← (fun r => r.output) <$> (Submission.mk Params.sizes layout image).run .verify
          (forgery.message, pk, forgery.signature)
        return out.isSome && decide (¬ log.Contains forgery.message forgery.signature)) := by
    simp [map_eq_bind_pure_comp]
  rw [hstep, hv]
  change (do
    let out ← (fun ok => if ok = true then some () else none) <$>
      verifySpec forgery.message pk (decodeSig forgery.signature)
    return out.isSome && decide (¬ log.Contains forgery.message forgery.signature)) = _
  rw [map_eq_bind_pure_comp, bind_assoc]
  congr 1; funext ok; cases ok <;> simp

private theorem bind_runResult_output {α β : Type}
    (oa : OracleComp HashSpec (RunResult α)) (f : Option α → OracleComp World β) :
    ((liftM oa : OracleComp World _) >>= fun r => f r.output) =
      ((liftM ((fun r => r.output) <$> oa) : OracleComp World _) >>= f) := by
  have hm := liftM_map_eq (m := OracleComp HashSpec) (n := OracleComp World) (fun r => r.output) oa
  rw [← hm, bind_assoc]
  simp only [pure_bind]

theorem specRefines_game_eq {layout : Layout} {image : Program → Riscv.Image}
    (href : SpecRefines layout image) (adversary : Adversary Params.sizes) :
    (Submission.mk Params.sizes layout image).game adversary = specGame adversary := by
  unfold Submission.game specGame
  refine bind_congr fun sk => ?_
  have hi_eq : ∀ pk : PublicKey,
      (Submission.mk Params.sizes layout image).interact sk adversary pk =
        specInteract sk adversary pk := by
    intro pk; unfold Submission.interact specInteract
    rw [specRefines_signingOracle_eq href sk]
  have hcf_eq : ∀ (pk : PublicKey) (log : SigningLog Params.sizes) (forgery : Forgery Params.sizes),
      (Submission.mk Params.sizes layout image).checkForgery pk log forgery =
        specCheckForgery pk log forgery :=
    fun pk log forgery => specRefines_checkForgery_eq href pk log forgery
  let postSpec : Option PublicKey → OracleComp World Bool := fun pkOpt => do
    let some pk := pkOpt | return false
    let (final, log) ← specInteract sk adversary pk
    let some forgery := final | return false
    let forged ← liftM (specCheckForgery pk log forgery)
    return decide log.WithinLifetime && forged
  refine @Eq.trans _ _
    ((liftM ((Submission.mk Params.sizes layout image).run .keygen sk) : OracleComp World _) >>=
      fun keygen => postSpec keygen.output) _ ?_ ?_
  · refine bind_congr fun keygen => ?_
    cases keygen.output with
    | none => rfl
    | some pk =>
      dsimp only [postSpec]
      rw [hi_eq pk]
      refine bind_congr fun ⟨final, log⟩ => ?_
      cases final with
      | none => rfl
      | some forgery => dsimp only; rw [hcf_eq pk log forgery]
  · refine Eq.trans (bind_runResult_output ((Submission.mk Params.sizes layout image).run .keygen sk) postSpec) ?_
    have hkg : (liftM ((fun r => r.output) <$> (Submission.mk Params.sizes layout image).run .keygen sk) :
        OracleComp World _) = (liftM (specProgram .keygen sk) : OracleComp World _) :=
      congrArg liftM (href .keygen sk)
    refine Eq.trans (congrArg (· >>= postSpec) hkg) ?_
    change ((liftM (some <$> keygenSpec sk) : OracleComp World _) >>= postSpec) = _
    have hm := liftM_map_eq (m := OracleComp HashSpec) (n := OracleComp World) some (keygenSpec sk)
    rw [← hm, bind_assoc]
    simp [postSpec]

theorem specRefines_securityExperiment_eq {layout : Layout} {image : Program → Riscv.Image}
    (href : SpecRefines layout image) (adversary : Adversary Params.sizes) :
    (Submission.mk Params.sizes layout image).securityExperiment adversary =
      specSecurityExperiment adversary := by
  unfold Submission.securityExperiment specSecurityExperiment
  rw [specRefines_game_eq href adversary]

/-! ### 2. Exact hash-call budget cutoff (`cutWorld`) and signing cap (`capSign`) -/

/-- Helper: lift a `World` query into `OracleComp World`. -/
abbrev worldQuery (q : World.Domain) : OracleComp World (World.Range q) :=
  liftM (OracleSpec.query (spec := World) q)

/-- Truncate a `World` computation returning `Bool` to at most `B` hash queries; coins are free,
and attempting a hash query when `B = 0` immediately aborts to `false`. -/
def cutWorldAux : OracleComp World Bool → (Nat → OracleComp World Bool) :=
  OracleComp.construct
    (fun b _ => pure b)
    (fun q _ k B =>
      match q with
      | Sum.inl u => worldQuery (Sum.inl u) >>= fun r => k r B
      | Sum.inr h =>
        match B with
        | 0 => pure false
        | B' + 1 => worldQuery (Sum.inr h) >>= fun r => k r B')

def cutWorld (B : Nat) (oa : OracleComp World Bool) : OracleComp World Bool :=
  cutWorldAux oa B

@[simp] theorem cutWorld_pure (B : Nat) (b : Bool) : cutWorld B (pure b) = pure b := rfl

theorem cutWorld_query_inl (B : Nat) (u : unifSpec.Domain) (k : unifSpec.Range u → OracleComp World Bool) :
    cutWorld B (worldQuery (Sum.inl u) >>= k) =
      worldQuery (Sum.inl u) >>= fun r => cutWorld B (k r) := rfl

theorem cutWorld_query_inr_zero (h : HashSpec.Domain) (k : HashSpec.Range h → OracleComp World Bool) :
    cutWorld 0 (worldQuery (Sum.inr h) >>= k) = pure false := rfl

theorem cutWorld_query_inr_succ (B : Nat) (h : HashSpec.Domain)
    (k : HashSpec.Range h → OracleComp World Bool) :
    cutWorld (B + 1) (worldQuery (Sum.inr h) >>= k) =
      worldQuery (Sum.inr h) >>= fun r => cutWorld B (k r) := rfl

/-- Running `unifFwdImpl + HashSpec.randomOracle` on `World` starting from `cache`. -/
abbrev runWorld {α : Type} (cache : QueryCache HashSpec) (oa : OracleComp World α) : ProbComp α :=
  (simulateQ (unifFwdImpl HashSpec + HashSpec.randomOracle) oa).run' cache

lemma runWorld_pure {α : Type} (cache : QueryCache HashSpec) (a : α) :
    runWorld cache (pure a) = pure a := by
  unfold runWorld
  change Prod.fst <$> ((simulateQ (unifFwdImpl HashSpec + HashSpec.randomOracle) (pure a)).run cache) = _
  simp

private lemma simulateQ_lift_query {ι : Type} {spec : OracleSpec ι} {m : Type → Type}
    [Monad m] [LawfulMonad m] (impl : QueryImpl spec m) (q : spec.Domain) :
    simulateQ impl (liftM (OracleSpec.query (spec := spec) q) : OracleComp spec (spec.Range q)) =
      impl q := by
  rw [simulateQ_query]
  exact id_map (impl q)

lemma runWorld_query_inl {α : Type} (cache : QueryCache HashSpec) (u : unifSpec.Domain)
    (k : unifSpec.Range u → OracleComp World α) :
    runWorld cache (worldQuery (Sum.inl u) >>= k) =
      (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun r => runWorld cache (k r) := by
  unfold runWorld worldQuery
  change Prod.fst <$> ((simulateQ (unifFwdImpl HashSpec + HashSpec.randomOracle)
    (liftM (OracleSpec.query (spec := World) (Sum.inl u)) >>= k)).run cache) = _
  rw [simulateQ_bind, StateT.run_bind, simulateQ_lift_query, QueryImpl.add_apply_inl]
  have hst : (unifFwdImpl HashSpec u).run cache =
      (fun r => (r, cache)) <$> (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) := rfl
  rw [hst]
  simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
  refine bind_congr fun r => ?_
  rw [← map_eq_bind_pure_comp]; rfl

lemma runWorld_query_inr {α : Type} (cache : QueryCache HashSpec) (h : HashSpec.Domain)
    (k : HashSpec.Range h → OracleComp World α) :
    runWorld cache (worldQuery (Sum.inr h) >>= k) =
      match cache h with
      | some v => runWorld cache (k v)
      | none => ($ᵗ BitVec 256) >>= fun v => runWorld (cache.cacheQuery h v) (k v) := by
  unfold runWorld worldQuery
  change Prod.fst <$> ((simulateQ (unifFwdImpl HashSpec + HashSpec.randomOracle)
    (liftM (OracleSpec.query (spec := World) (Sum.inr h)) >>= k)).run cache) = _
  rw [simulateQ_bind, StateT.run_bind, simulateQ_lift_query, QueryImpl.add_apply_inr,
    randomOracle.run_eq]
  cases hc : cache h with
  | some v => simp
  | none => simp only [bind_assoc, pure_bind, map_bind]; rfl

/-- Running `countedOracle` on `World` starting from `cache`. -/
abbrev runCounted {α : Type} (cache : QueryCache HashSpec) (oa : OracleComp World α) :
    ProbComp (α × Nat) :=
  (simulateQ countedOracle oa).run.run' cache

private lemma runCounted_pure {α : Type} (cache : QueryCache HashSpec) (a : α) :
    runCounted cache (pure a) = pure (a, 0) := by
  unfold runCounted
  change Prod.fst <$> ((WriterT.run (simulateQ countedOracle (pure a))).run cache) = _
  simp only [simulateQ_pure, WriterT.run_pure, StateT.run_pure, map_pure]
  rfl

private lemma runCounted_query_inl {α : Type} (cache : QueryCache HashSpec) (u : unifSpec.Domain)
    (k : unifSpec.Range u → OracleComp World α) :
    runCounted cache (worldQuery (Sum.inl u) >>= k) =
      (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun r => runCounted cache (k r) := by
  unfold runCounted countedOracle worldQuery
  change Prod.fst <$> ((WriterT.run (simulateQ
    ((unifFwdImpl HashSpec + HashSpec.randomOracle).withAddCost hashCost)
    (liftM (OracleSpec.query (spec := World) (Sum.inl u)) >>= k))).run cache) = _
  rw [simulateQ_bind, WriterT.run_bind, StateT.run_bind, simulateQ_lift_query,
    QueryImpl.withAddCost_apply_inl]
  have hst : (unifFwdImpl HashSpec u).run cache =
      (fun r => (r, cache)) <$> (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) := rfl
  simp only [hashCost, AddWriterT.addTell, QueryImpl.restrictLeft_apply, QueryImpl.add_apply_inl,
    WriterT.run_bind, WriterT.run_tell, WriterT.run_monadLift, StateT.run_bind, StateT.run_pure,
    hst, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
  refine bind_congr fun r => ?_
  have h0 : Multiplicative.ofAdd (0 : Nat) * 1 = 1 := by simp
  simp_rw [h0, one_mul, Prod.eta]
  change (WriterT.run (simulateQ countedOracle (k r))).run cache >>= pure ∘ Prod.fst = _
  rw [← map_eq_bind_pure_comp]; rfl

private lemma runCounted_query_inr {α : Type} (cache : QueryCache HashSpec) (h : HashSpec.Domain)
    (k : HashSpec.Range h → OracleComp World α) :
    runCounted cache (worldQuery (Sum.inr h) >>= k) =
      match cache h with
      | some v => (fun p => (p.1, p.2 + 1)) <$> runCounted cache (k v)
      | none => ($ᵗ BitVec 256) >>= fun v =>
          (fun p => (p.1, p.2 + 1)) <$> runCounted (cache.cacheQuery h v) (k v) := by
  have hstep : (WriterT.run (simulateQ countedOracle (worldQuery (Sum.inr h) >>= k))).run cache =
      match cache h with
      | some v =>
          (fun x => ((x.1.1, Multiplicative.ofAdd 1 * x.1.2), x.2)) <$>
            (WriterT.run (simulateQ countedOracle (k v))).run cache
      | none => ($ᵗ BitVec 256) >>= fun v =>
          (fun x => ((x.1.1, Multiplicative.ofAdd 1 * x.1.2), x.2)) <$>
            (WriterT.run (simulateQ countedOracle (k v))).run (cache.cacheQuery h v) := by
    unfold countedOracle worldQuery
    rw [simulateQ_bind, WriterT.run_bind, StateT.run_bind, simulateQ_lift_query,
      QueryImpl.withAddCost_apply_inr]
    simp only [hashCost, AddWriterT.addTell, QueryImpl.restrictRight_apply, QueryImpl.add_apply_inr,
      WriterT.run_bind, WriterT.run_tell, WriterT.run_monadLift, pure_bind,
      StateT.run_map, randomOracle.run_eq]
    cases cache h with
    | some v =>
      simp only [pure_bind, mul_one, map_eq_bind_pure_comp, Function.comp_apply]
    | none =>
      simp only [bind_assoc, pure_bind, mul_one, map_eq_bind_pure_comp, Function.comp_apply]
  have hproj : ∀ {β : Type} (ma : ProbComp ((β × Multiplicative Nat) × QueryCache HashSpec)),
      (fun x : (β × Multiplicative Nat) × QueryCache HashSpec => (x.1.1, Multiplicative.toAdd x.1.2)) <$>
        ((fun x : (β × Multiplicative Nat) × QueryCache HashSpec =>
          ((x.1.1, Multiplicative.ofAdd 1 * x.1.2), x.2)) <$> ma) =
      (fun p : β × Nat => (p.1, p.2 + 1)) <$>
        ((fun x : (β × Multiplicative Nat) × QueryCache HashSpec => (x.1.1, Multiplicative.toAdd x.1.2)) <$> ma) := by
    intro β ma
    rw [← comp_map, ← comp_map]
    congr 1; funext x
    simp only [Function.comp_apply, Prod.mk.injEq, true_and]
    rw [toAdd_mul, toAdd_ofAdd, Nat.add_comm]
  change (fun x : (α × Multiplicative Nat) × QueryCache HashSpec =>
      (x.1.1, Multiplicative.toAdd x.1.2)) <$>
    ((WriterT.run (simulateQ countedOracle (worldQuery (Sum.inr h) >>= k))).run cache) = _
  rw [hstep]
  cases cache h with
  | some v => exact hproj _
  | none =>
    dsimp only
    rw [map_bind]
    exact bind_congr fun v => hproj _

/-- Exact equivalence between bounded counted execution and `cutWorld`. -/
theorem prob_runCounted_eq_cutWorld (oa : OracleComp World Bool) :
    ∀ (B : Nat) (cache : QueryCache HashSpec),
      Pr[fun p => p.1 = true ∧ p.2 ≤ B | runCounted cache oa] =
        Pr[= true | runWorld cache (cutWorld B oa)] := by
  induction oa using OracleComp.inductionOn with
  | pure b =>
    intro B cache
    rw [runCounted_pure, cutWorld_pure, runWorld_pure]
    cases b <;> simp
  | query_bind q k ih =>
    intro B cache
    cases q with
    | inl u =>
      change Pr[fun p => p.1 = true ∧ p.2 ≤ B | runCounted cache (worldQuery (Sum.inl u) >>= k)] =
        Pr[= true | runWorld cache (cutWorld B (worldQuery (Sum.inl u) >>= k))]
      rw [runCounted_query_inl, cutWorld_query_inl, runWorld_query_inl]
      rw [probEvent_bind_eq_tsum, probOutput_bind_eq_tsum]
      congr 1; funext r
      rw [ih r B cache]
    | inr h =>
      change Pr[fun p => p.1 = true ∧ p.2 ≤ B | runCounted cache (worldQuery (Sum.inr h) >>= k)] =
        Pr[= true | runWorld cache (cutWorld B (worldQuery (Sum.inr h) >>= k))]
      cases B with
      | zero =>
        rw [runCounted_query_inr, cutWorld_query_inr_zero, runWorld_pure]
        simp only [probOutput_pure, Bool.true_eq_false, ↓reduceIte]
        cases hc : cache h with
        | some v =>
          rw [probEvent_map]
          have hfalse : ((fun p : Bool × Nat => p.1 = true ∧ p.2 ≤ 0) ∘
              fun p : Bool × Nat => (p.1, p.2 + 1)) = fun _ => False := by
            funext p; simp
          rw [hfalse, probEvent_const]; simp
        | none =>
          rw [probEvent_bind_eq_tsum]
          refine ENNReal.tsum_eq_zero.mpr fun v => ?_
          rw [probEvent_map]
          have hfalse : ((fun p : Bool × Nat => p.1 = true ∧ p.2 ≤ 0) ∘
              fun p : Bool × Nat => (p.1, p.2 + 1)) = fun _ => False := by
            funext p; simp
          rw [hfalse, probEvent_const]; simp
      | succ B' =>
        rw [runCounted_query_inr, cutWorld_query_inr_succ, runWorld_query_inr]
        cases hc : cache h with
        | some v =>
          rw [probEvent_map]
          have hpred : (fun p : Bool × Nat => p.1 = true ∧ p.2 + 1 ≤ B' + 1) =
              (fun p : Bool × Nat => p.1 = true ∧ p.2 ≤ B') := by
            funext ⟨b, c⟩; simp
          change Pr[fun p => p.1 = true ∧ p.2 + 1 ≤ B' + 1 | runCounted cache (k v)] = _
          rw [hpred, ih v B' cache]
        | none =>
          rw [probEvent_bind_eq_tsum, probOutput_bind_eq_tsum]
          congr 1; funext v
          rw [probEvent_map]
          have hpred : (fun p : Bool × Nat => p.1 = true ∧ p.2 + 1 ≤ B' + 1) =
              (fun p : Bool × Nat => p.1 = true ∧ p.2 ≤ B') := by
            funext ⟨b, c⟩; simp
          change _ * Pr[fun p => p.1 = true ∧ p.2 + 1 ≤ B' + 1 | runCounted (cache.cacheQuery h v) (k v)] = _
          rw [hpred, ih v B' (cache.cacheQuery h v)]

/-- Monotonicity of `cutWorld` in the budget `B`. -/
theorem prob_cutWorld_mono (oa : OracleComp World Bool) :
    ∀ {B₁ B₂ : Nat} (_hB : B₁ ≤ B₂) (cache : QueryCache HashSpec),
      Pr[= true | runWorld cache (cutWorld B₁ oa)] ≤
        Pr[= true | runWorld cache (cutWorld B₂ oa)] := by
  intro B₁ B₂ hB cache
  rw [← prob_runCounted_eq_cutWorld, ← prob_runCounted_eq_cutWorld]
  refine probEvent_mono (fun _ _ hp => ⟨hp.1, le_trans hp.2 hB⟩)

/-- Syntactic lower bound on the number of hash queries made along EVERY branch of `oa`. -/
def CallsAtLeast {α : Type} : OracleComp HashSpec α → Nat → Prop :=
  OracleComp.construct
    (fun _ k => k = 0)
    (fun _ _ ih k => match k with | 0 => True | k' + 1 => ∀ v, ih v k')

@[simp] theorem callsAtLeast_zero {α : Type} (oa : OracleComp HashSpec α) :
    CallsAtLeast oa 0 := by
  induction oa using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind _ _ _ => trivial

theorem callsAtLeast_mono {α : Type} (oa : OracleComp HashSpec α) :
    ∀ {k₁ k₂ : Nat}, k₁ ≤ k₂ → CallsAtLeast oa k₂ → CallsAtLeast oa k₁ := by
  induction oa using OracleComp.inductionOn with
  | pure _ =>
    intro k₁ k₂ hle h2
    change k₂ = 0 at h2; change k₁ = 0; omega
  | query_bind _ _ ih =>
    intro k₁ k₂ hle h2
    cases k₁ with
    | zero => trivial
    | succ k₁' =>
      cases k₂ with
      | zero => omega
      | succ k₂' => intro v; exact ih v (by omega) (h2 v)

theorem callsAtLeast_bind_left {α β : Type} (ma : OracleComp HashSpec α)
    (f : α → OracleComp HashSpec β) :
    ∀ k : Nat, CallsAtLeast ma k → CallsAtLeast (ma >>= f) k := by
  induction ma using OracleComp.inductionOn with
  | pure _ =>
    intro k hk; change k = 0 at hk; subst hk; exact callsAtLeast_zero _
  | query_bind _ _ ih =>
    intro k hk; rw [bind_assoc]
    cases k with
    | zero => trivial
    | succ k' => intro v; exact ih v k' (hk v)

theorem callsAtLeast_bind_add {α β : Type} (ma : OracleComp HashSpec α)
    (f : α → OracleComp HashSpec β) :
    ∀ k₁ k₂ : Nat, CallsAtLeast ma k₁ → (∀ a, CallsAtLeast (f a) k₂) →
      CallsAtLeast (ma >>= f) (k₁ + k₂) := by
  induction ma using OracleComp.inductionOn with
  | pure a =>
    intro k₁ k₂ h1 h2; change k₁ = 0 at h1; subst h1
    simpa only [pure_bind, Nat.zero_add] using h2 a
  | query_bind _ _ ih =>
    intro k₁ k₂ h1 h2; rw [bind_assoc]
    cases k₁ with
    | zero =>
      rw [Nat.zero_add]
      cases k₂ with
      | zero => trivial
      | succ k₂' =>
        intro v
        exact callsAtLeast_mono _ (by omega : k₂' ≤ 0 + (k₂' + 1))
          (ih v 0 (k₂' + 1) (callsAtLeast_zero _) h2)
    | succ k₁' =>
      rw [Nat.succ_add]; intro v; exact ih v k₁' k₂ (h1 v) h2

theorem callsAtLeast_queryH (q : Query) : CallsAtLeast (queryH q) 1 := by
  intro _; rfl

theorem callsAtLeast_hashNode (q : Query) : CallsAtLeast (hashNode q) 1 := by
  unfold hashNode
  rw [map_eq_bind_pure_comp]
  exact callsAtLeast_bind_left (queryH q) _ 1 (callsAtLeast_queryH q)

/-- `keygenSpec sk` ALWAYS makes at least 2 hash calls on every execution branch. -/
theorem keygenSpec_callsAtLeast_two (sk : SecretKey) : CallsAtLeast (keygenSpec sk) 2 := by
  unfold keygenSpec
  apply callsAtLeast_bind_left
  unfold xmssTreeSign
  apply callsAtLeast_bind_left
  have hstep2 : xmssLeavesLoop 4 0 0 0 sk (2 ^ layerHp 4) 0 (fun _ => 0) (fun _ => 0) =
      (do
        let cap : Fin WOTS_LEN → Nat := fun j => wotsDigit 0 j.val
        let wres ← wotsLeafGen 4 0 0 sk cap
        xmssLeavesLoop 4 0 0 0 sk 127 1
          (Function.update (fun _ => 0) ⟨0, by decide⟩ wres.1) wres.2) := by
    change xmssLeavesLoop 4 0 0 0 sk (127 + 1) 0 (fun _ => 0) (fun _ => 0) = _
    rw [xmssLeavesLoop, dif_pos (by decide : 0 < 2 ^ layerHp 4)]
    simp
  rw [hstep2]
  apply callsAtLeast_bind_left
  unfold wotsLeafGen
  apply callsAtLeast_bind_left
  rw [wotsLeafPairs, dif_pos (by decide : 0 < 11)]
  apply callsAtLeast_bind_add _ _ 1 1 (callsAtLeast_queryH _)
  intro _pairHash
  change CallsAtLeast ((wotsChain 4 0 0 0 0 0 (hashLoNode _pairHash) >>= fun mid =>
    wotsChain 4 0 0 0 0 (126 + 1) mid >>= _) ) 1
  rw [wotsChain, pure_bind]
  apply callsAtLeast_bind_left
  rw [wotsChain]
  apply callsAtLeast_bind_left
  exact callsAtLeast_hashNode _

/-- If every branch of `oa : OracleComp HashSpec α` makes `≥ k` hash calls, then in `cutWorld B`:
- if `B < k`, `Pr[= true] = 0`;
- if `k ≤ B`, we can run `oa` uncut and cap the continuation at `B - k`! -/
theorem prob_cutWorld_liftHash_le {α : Type} (oa : OracleComp HashSpec α)
    (rest : α → OracleComp World Bool) :
    ∀ (k B : Nat) (cache : QueryCache HashSpec),
      CallsAtLeast oa k →
      Pr[= true | runWorld cache (cutWorld B (liftM oa >>= rest))] ≤
        if B < k then 0 else
          Pr[= true | runWorld cache (liftM oa >>= fun a => cutWorld (B - k) (rest a))] := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro k B cache hk
    change k = 0 at hk; subst hk; simp
  | query_bind q cont ih =>
    intro k B cache hk
    have hbind : (liftM (liftM (OracleSpec.query q) >>= cont) : OracleComp World α) >>= rest =
        worldQuery (Sum.inr q) >>= fun v => (liftM (cont v) : OracleComp World α) >>= rest := by
      rw [liftM_bind, bind_assoc]; rfl
    have hbind2 : ∀ m, (liftM (liftM (OracleSpec.query q) >>= cont) : OracleComp World α) >>=
        (fun a => cutWorld m (rest a)) =
        worldQuery (Sum.inr q) >>= fun v =>
          (liftM (cont v) : OracleComp World α) >>= (fun a => cutWorld m (rest a)) := by
      intro m; rw [liftM_bind, bind_assoc]; rfl
    rw [hbind]
    cases B with
    | zero =>
      rw [cutWorld_query_inr_zero, runWorld_pure]
      simp only [probOutput_pure, Bool.true_eq_false, ↓reduceIte, zero_le]
    | succ B' =>
      rw [cutWorld_query_inr_succ, runWorld_query_inr]
      cases k with
      | zero =>
        simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
        rw [hbind2, runWorld_query_inr]
        have hmono : ∀ (ob : OracleComp HashSpec α) (c : QueryCache HashSpec),
            Pr[= true | runWorld c (liftM ob >>= fun a => cutWorld B' (rest a))] ≤
              Pr[= true | runWorld c (liftM ob >>= fun a => cutWorld (B' + 1) (rest a))] := by
          intro ob
          induction ob using OracleComp.inductionOn with
          | pure a =>
            intro c; simp only [liftM_pure, pure_bind]
            exact prob_cutWorld_mono (rest a) (Nat.le_succ B') c
          | query_bind q2 cont2 ih2 =>
            intro c
            have hb : ∀ m, (liftM (liftM (OracleSpec.query q2) >>= cont2) : OracleComp World α) >>=
                (fun a => cutWorld m (rest a)) =
                worldQuery (Sum.inr q2) >>= fun u =>
                  (liftM (cont2 u) : OracleComp World α) >>= (fun a => cutWorld m (rest a)) :=
              fun m => by rw [liftM_bind, bind_assoc]; rfl
            rw [hb B', hb (B' + 1), runWorld_query_inr, runWorld_query_inr]
            cases c q2 with
            | some u => exact ih2 u c
            | none =>
              rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
              exact ENNReal.tsum_le_tsum fun u => mul_le_mul_right (ih2 u _) _
        cases cache q with
        | some v =>
          have h1 := ih v 0 B' cache (callsAtLeast_zero _)
          simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at h1
          exact le_trans h1 (hmono (cont v) cache)
        | none =>
          rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
          refine ENNReal.tsum_le_tsum fun v => mul_le_mul_right ?_ _
          have h1 := ih v 0 B' (cache.cacheQuery q v) (callsAtLeast_zero _)
          simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at h1
          exact le_trans h1 (hmono (cont v) (cache.cacheQuery q v))
      | succ k' =>
        by_cases hlt : B' + 1 < k' + 1
        · have hlt' : B' < k' := by omega
          rw [if_pos hlt]
          cases cache q with
          | some v =>
            have h1 := ih v k' B' cache (hk v)
            rwa [if_pos hlt'] at h1
          | none =>
            rw [probOutput_bind_eq_tsum]
            have h0 : ∀ v : BitVec 256,
                Pr[= true | runWorld (cache.cacheQuery q v) (cutWorld B' (liftM (cont v) >>= rest))] = 0 := by
              intro v
              have h1 := ih v k' B' (cache.cacheQuery q v) (hk v)
              rw [if_pos hlt'] at h1
              exact le_antisymm h1 zero_le
            exact le_of_eq (ENNReal.tsum_eq_zero.mpr fun v => by rw [h0 v, mul_zero])
        · have hlt' : ¬ B' < k' := by omega
          rw [if_neg hlt, Nat.succ_sub_succ, hbind2, runWorld_query_inr]
          cases cache q with
          | some v =>
            have h1 := ih v k' B' cache (hk v)
            rwa [if_neg hlt'] at h1
          | none =>
            rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
            refine ENNReal.tsum_le_tsum fun v => mul_le_mul_right ?_ _
            have h1 := ih v k' B' (cache.cacheQuery q v) (hk v)
            rwa [if_neg hlt'] at h1

/-! ### 3. Signing-oracle lifetime cap (`capSign`) -/

abbrev advQuery (q : (World + SigningSpec Params.sizes).Domain) :
    OracleComp (World + SigningSpec Params.sizes) ((World + SigningSpec Params.sizes).Range q) :=
  liftM (OracleSpec.query (spec := World + SigningSpec Params.sizes) q)

/-- Cap the adversary's signing-oracle calls at `L`; attempting the `(L + 1)`-th signing call
immediately gives up with `pure none`. -/
def capSignAux :
    OracleComp (World + SigningSpec Params.sizes) (Option (Forgery Params.sizes)) →
      (Nat → OracleComp (World + SigningSpec Params.sizes) (Option (Forgery Params.sizes))) :=
  OracleComp.construct
    (fun r _ => pure r)
    (fun q _ k L =>
      match q with
      | Sum.inl w => advQuery (Sum.inl w) >>= fun r => k r L
      | Sum.inr m =>
        match L with
        | 0 => pure none
        | L' + 1 => advQuery (Sum.inr m) >>= fun r => k r L')

def capSign (L : Nat)
    (oa : OracleComp (World + SigningSpec Params.sizes) (Option (Forgery Params.sizes))) :
    OracleComp (World + SigningSpec Params.sizes) (Option (Forgery Params.sizes)) :=
  capSignAux oa L

private theorem prob_cutWorld_always_false {α : Type} (oa : OracleComp World α)
    (post : α → OracleComp World Bool)
    (hfalse : ∀ a B cache, Pr[= true | runWorld cache (cutWorld B (post a))] = 0) :
    ∀ B cache, Pr[= true | runWorld cache (cutWorld B (oa >>= post))] = 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro B cache; simp only [pure_bind]; exact hfalse a B cache
  | query_bind q cont ih =>
    intro B cache
    rw [bind_assoc]
    cases q with
    | inl u =>
      change Pr[= true | runWorld cache (cutWorld B (worldQuery (Sum.inl u) >>= fun r => cont r >>= post))] = 0
      rw [cutWorld_query_inl, runWorld_query_inl, probOutput_bind_eq_tsum]
      exact ENNReal.tsum_eq_zero.mpr fun r => by rw [ih r B cache, mul_zero]
    | inr h =>
      change Pr[= true | runWorld cache (cutWorld B (worldQuery (Sum.inr h) >>= fun r => cont r >>= post))] = 0
      cases B with
      | zero => rw [cutWorld_query_inr_zero, runWorld_pure]; simp
      | succ B' =>
        rw [cutWorld_query_inr_succ, runWorld_query_inr]
        cases cache h with
        | some v => exact ih v B' cache
        | none =>
          rw [probOutput_bind_eq_tsum]
          exact ENNReal.tsum_eq_zero.mpr fun v => by rw [ih v B' (cache.cacheQuery h v), mul_zero]

/-- Generic logging signing oracle driven by an arbitrary `signFn`. -/
def loggingSignOracle (signFn : Message → OracleComp World (Option (Bytes Params.sizes.signature))) :
    QueryImpl (SigningSpec Params.sizes)
      (WriterT (SigningLog Params.sizes) (OracleComp World)) :=
  QueryImpl.withLogging signFn

private theorem simulateQ_interact_inl
    (signFn : Message → OracleComp World (Option (Bytes Params.sizes.signature)))
    (w : World.Domain)
    (cont : World.Range w → OracleComp (World + SigningSpec Params.sizes) (Option (Forgery Params.sizes))) :
    (simulateQ
      (QueryImpl.ofLift World (WriterT (SigningLog Params.sizes) (OracleComp World)) +
        loggingSignOracle signFn) (advQuery (Sum.inl w) >>= cont)).run =
      worldQuery w >>= fun r =>
        (simulateQ
          (QueryImpl.ofLift World (WriterT (SigningLog Params.sizes) (OracleComp World)) +
            loggingSignOracle signFn) (cont r)).run := by
  unfold advQuery worldQuery
  rw [simulateQ_bind, WriterT.run_bind, simulateQ_lift_query, QueryImpl.add_apply_inl,
    QueryImpl.ofLift_apply]
  have hlift : (liftM (OracleSpec.query (spec := World) w) :
      WriterT (SigningLog Params.sizes) (OracleComp World) (World.Range w)).run =
      (fun r => (r, ([] : SigningLog Params.sizes))) <$>
        (liftM (OracleSpec.query (spec := World) w) : OracleComp World (World.Range w)) := rfl
  rw [hlift]
  simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind, List.nil_append]
  refine bind_congr fun r => ?_
  have hmap : ∀ {β : Type} (ma : OracleComp World (β × SigningLog Params.sizes)),
      (ma >>= fun x => pure (x.1, x.2)) = ma := fun ma => by simp
  exact hmap _

private theorem simulateQ_interact_inr
    (signFn : Message → OracleComp World (Option (Bytes Params.sizes.signature)))
    (m : Message)
    (cont : Option (Bytes Params.sizes.signature) →
      OracleComp (World + SigningSpec Params.sizes) (Option (Forgery Params.sizes))) :
    (simulateQ
      (QueryImpl.ofLift World (WriterT (SigningLog Params.sizes) (OracleComp World)) +
        loggingSignOracle signFn) (advQuery (Sum.inr m) >>= cont)).run =
      signFn m >>= fun r =>
        (fun p => (p.1, (⟨m, r⟩ : Sigma (SigningSpec Params.sizes).Range) :: p.2)) <$>
          (simulateQ
            (QueryImpl.ofLift World (WriterT (SigningLog Params.sizes) (OracleComp World)) +
              loggingSignOracle signFn) (cont r)).run := by
  unfold advQuery loggingSignOracle
  rw [simulateQ_bind, WriterT.run_bind, simulateQ_lift_query, QueryImpl.add_apply_inr,
    QueryImpl.withLogging_apply, WriterT.run_bind]
  have hlift : (WriterT.run (liftM (signFn m) :
      WriterT (SigningLog Params.sizes) (OracleComp World) _)) =
      (fun r => (r, ([] : SigningLog Params.sizes))) <$> signFn m := rfl
  change ((WriterT.run (liftM (signFn m) :
      WriterT (SigningLog Params.sizes) (OracleComp World) _) >>= _) >>= _) = _
  rw [hlift]
  simp only [WriterT.run_bind, WriterT.run_tell, WriterT.run_pure, map_eq_bind_pure_comp,
    bind_assoc, Function.comp_apply, pure_bind, List.nil_append, List.singleton_append]
  refine bind_congr fun r => ?_
  change _ >>= (fun x : Option (Forgery Params.sizes) × SigningLog Params.sizes =>
    pure (x.1, (⟨m, r⟩ : Sigma (SigningSpec Params.sizes).Range) :: ([] ++ x.2))) = _
  simp only [List.nil_append]
  rfl

/-- Replacing `adv pk` by `capSign LIFETIME (adv pk)` leaves `Pr[= true]` under `runWorld cache (cutWorld B ...)`
identically equal whenever `post` returns `false` on `none` or on `log.length > prefixLog.length + L`! -/
theorem prob_cutWorld_capSign_eq
    (signFn : Message → OracleComp World (Option (Bytes Params.sizes.signature)))
    (oa : OracleComp (World + SigningSpec Params.sizes) (Option (Forgery Params.sizes))) :
    ∀ (L B : Nat) (cache : QueryCache HashSpec) (prefixLog : SigningLog Params.sizes)
      (post : Option (Forgery Params.sizes) → SigningLog Params.sizes → OracleComp World Bool),
      (∀ log, post none log = pure false) →
      (∀ f log B c, prefixLog.length + L < log.length →
        Pr[= true | runWorld c (cutWorld B (post f log))] = 0) →
      Pr[= true | runWorld cache (cutWorld B (do
        let (final, log) ← (simulateQ
          (QueryImpl.ofLift World (WriterT (SigningLog Params.sizes) (OracleComp World)) +
            loggingSignOracle signFn) oa).run
        post final (prefixLog ++ log)))] =
      Pr[= true | runWorld cache (cutWorld B (do
        let (final, log) ← (simulateQ
          (QueryImpl.ofLift World (WriterT (SigningLog Params.sizes) (OracleComp World)) +
            loggingSignOracle signFn) (capSign L oa)).run
        post final (prefixLog ++ log)))] := by
  induction oa using OracleComp.inductionOn with
  | pure r => intro L B cache prefixLog post _ _; rfl
  | query_bind q cont ih =>
    intro L B cache prefixLog post hnone hgt
    cases q with
    | inl w =>
      have hcap : capSign L (advQuery (Sum.inl w) >>= cont) =
          advQuery (Sum.inl w) >>= fun r => capSign L (cont r) := rfl
      change Pr[= true | runWorld cache (cutWorld B (do
        let (final, log) ← (simulateQ
          (QueryImpl.ofLift World (WriterT (SigningLog Params.sizes) (OracleComp World)) +
            loggingSignOracle signFn) (advQuery (Sum.inl w) >>= cont)).run
        post final (prefixLog ++ log)))] =
        Pr[= true | runWorld cache (cutWorld B (do
          let (final, log) ← (simulateQ
            (QueryImpl.ofLift World (WriterT (SigningLog Params.sizes) (OracleComp World)) +
              loggingSignOracle signFn) (capSign L (advQuery (Sum.inl w) >>= cont))).run
          post final (prefixLog ++ log)))]
      rw [hcap, simulateQ_interact_inl, simulateQ_interact_inl, bind_assoc, bind_assoc]
      cases w with
      | inl u =>
        rw [cutWorld_query_inl, cutWorld_query_inl, runWorld_query_inl, runWorld_query_inl,
          probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
        congr 1; funext r
        exact congrArg (_ * ·) (ih r L B cache prefixLog post hnone hgt)
      | inr h =>
        cases B with
        | zero => rw [cutWorld_query_inr_zero, cutWorld_query_inr_zero]
        | succ B' =>
          rw [cutWorld_query_inr_succ, cutWorld_query_inr_succ, runWorld_query_inr, runWorld_query_inr]
          cases cache h with
          | some v => exact ih v L B' cache prefixLog post hnone hgt
          | none =>
            rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
            congr 1; funext v
            exact congrArg (_ * ·) (ih v L B' (cache.cacheQuery h v) prefixLog post hnone hgt)
    | inr m =>
      change Pr[= true | runWorld cache (cutWorld B (do
        let (final, log) ← (simulateQ
          (QueryImpl.ofLift World (WriterT (SigningLog Params.sizes) (OracleComp World)) +
            loggingSignOracle signFn) (advQuery (Sum.inr m) >>= cont)).run
        post final (prefixLog ++ log)))] =
        Pr[= true | runWorld cache (cutWorld B (do
          let (final, log) ← (simulateQ
            (QueryImpl.ofLift World (WriterT (SigningLog Params.sizes) (OracleComp World)) +
              loggingSignOracle signFn) (capSign L (advQuery (Sum.inr m) >>= cont))).run
          post final (prefixLog ++ log)))]
      cases L with
      | zero =>
        have hcap : capSign 0 (advQuery (Sum.inr m) >>= cont) = pure none := rfl
        rw [hcap]
        simp only [simulateQ_pure, WriterT.run_pure, pure_bind]
        rw [hnone, cutWorld_pure, runWorld_pure, probOutput_pure]
        simp only [Bool.true_eq_false, ↓reduceIte]
        rw [simulateQ_interact_inr, bind_assoc]
        apply prob_cutWorld_always_false
        intro r B1 c1
        rw [map_eq_bind_pure_comp, bind_assoc]
        apply prob_cutWorld_always_false
        intro p B2 c2
        simp only [Function.comp_apply, pure_bind]
        have hlen : prefixLog.length + 0 <
            (prefixLog ++ ((⟨m, r⟩ : Sigma (SigningSpec Params.sizes).Range) :: p.2)).length := by
          simp
        exact hgt p.1 _ B2 c2 hlen
      | succ L' =>
        have hcap : capSign (L' + 1) (advQuery (Sum.inr m) >>= cont) =
            advQuery (Sum.inr m) >>= fun r => capSign L' (cont r) := rfl
        rw [hcap, simulateQ_interact_inr, simulateQ_interact_inr, bind_assoc, bind_assoc]
        have hlift : ∀ (oa1 : OracleComp World (Option (Bytes Params.sizes.signature)))
            (k1 k2 : Option (Bytes Params.sizes.signature) → OracleComp World Bool)
            (B0 : Nat) (c0 : QueryCache HashSpec),
            (∀ r B' c', Pr[= true | runWorld c' (cutWorld B' (k1 r))] =
              Pr[= true | runWorld c' (cutWorld B' (k2 r))]) →
            Pr[= true | runWorld c0 (cutWorld B0 (oa1 >>= k1))] =
              Pr[= true | runWorld c0 (cutWorld B0 (oa1 >>= k2))] := by
          intro oa1
          induction oa1 using OracleComp.inductionOn with
          | pure r => intro k1 k2 B0 c0 hk; simp only [pure_bind]; exact hk r B0 c0
          | query_bind q1 cont1 ih1 =>
            intro k1 k2 B0 c0 hk
            rw [bind_assoc, bind_assoc]
            cases q1 with
            | inl u1 =>
              change Pr[= true | runWorld c0 (cutWorld B0 (worldQuery (Sum.inl u1) >>= _))] =
                Pr[= true | runWorld c0 (cutWorld B0 (worldQuery (Sum.inl u1) >>= _))]
              rw [cutWorld_query_inl, cutWorld_query_inl, runWorld_query_inl, runWorld_query_inl,
                probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
              congr 1; funext r; exact congrArg (_ * ·) (ih1 r k1 k2 B0 c0 hk)
            | inr h1 =>
              change Pr[= true | runWorld c0 (cutWorld B0 (worldQuery (Sum.inr h1) >>= _))] =
                Pr[= true | runWorld c0 (cutWorld B0 (worldQuery (Sum.inr h1) >>= _))]
              cases B0 with
              | zero => rw [cutWorld_query_inr_zero, cutWorld_query_inr_zero]
              | succ B0' =>
                rw [cutWorld_query_inr_succ, cutWorld_query_inr_succ, runWorld_query_inr, runWorld_query_inr]
                cases c0 h1 with
                | some v => exact ih1 v k1 k2 B0' c0 hk
                | none =>
                  rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
                  congr 1; funext v; exact congrArg (_ * ·) (ih1 v k1 k2 B0' (c0.cacheQuery h1 v) hk)
        apply hlift
        intro r B' c'
        simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
        have h1 := ih r L' B' c' (prefixLog ++ [(⟨m, r⟩ : Sigma (SigningSpec Params.sizes).Range)]) post hnone
          (fun f log B0 c0 hlen => hgt f log B0 c0 (by simp at hlen ⊢; omega))
        have hfn : (fun p : Option (Forgery Params.sizes) × SigningLog Params.sizes =>
            post p.1 (prefixLog ++ ((⟨m, r⟩ : Sigma (SigningSpec Params.sizes).Range) :: p.2))) =
            (fun p => post p.1 ((prefixLog ++ [(⟨m, r⟩ : Sigma (SigningSpec Params.sizes).Range)]) ++ p.2)) :=
          funext fun p => congrArg (post p.1) (by simp)
        rw [hfn]
        exact h1

/-- Combined cutoff + signing-cap reduction for `specSecurityExperiment`:
for `2 ≤ Q`, `Pr[won ∧ calls ≤ Q | specSecurityExperiment adv]` is bounded by running `keygenSpec`
uncut and running the post-keygen interaction (capped at `LIFETIME` signing calls) under `cutWorld (Q - 2)`. -/
theorem prob_specSecurityExperiment_le_cut_cap (adversary : Adversary Params.sizes)
    (Q : Nat) (hQ : 2 ≤ Q) :
    Pr[fun (won, calls) => won = true ∧ calls ≤ Q | specSecurityExperiment adversary] ≤
      Pr[= true | runWorld ∅ (do
        let sk ← liftM ($ᵗ SecretKey : ProbComp SecretKey)
        let pk ← liftM (keygenSpec sk)
        cutWorld (Q - 2) (do
          let (final, log) ← specInteract sk (fun pk' => capSign LIFETIME (adversary pk')) pk
          let some forgery := final | return false
          let forged ← liftM (specCheckForgery pk log forgery)
          return decide log.WithinLifetime && forged))] := by
  unfold specSecurityExperiment
  change Pr[fun p => p.1 = true ∧ p.2 ≤ Q | runCounted ∅ (specGame adversary)] ≤ _
  rw [prob_runCounted_eq_cutWorld]
  unfold specGame
  have hsk : ∀ (f : SecretKey → OracleComp World Bool) (B : Nat),
      cutWorld B (liftM ($ᵗ SecretKey : ProbComp SecretKey) >>= f) =
        liftM ($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk => cutWorld B (f sk) := by
    intro f B
    have hq : ∀ (oa : ProbComp SecretKey) (g : SecretKey → OracleComp World Bool),
        cutWorld B (liftM oa >>= g) = liftM oa >>= fun sk => cutWorld B (g sk) := by
      intro oa
      induction oa using OracleComp.inductionOn with
      | pure sk => intro g; simp
      | query_bind u cont ih =>
        intro g
        have hb : (liftM (liftM (OracleSpec.query u) >>= cont) : OracleComp World SecretKey) >>= g =
            worldQuery (Sum.inl u) >>= fun r => (liftM (cont r) : OracleComp World SecretKey) >>= g := by
          rw [liftM_bind, bind_assoc]; rfl
        have hb2 : (liftM (liftM (OracleSpec.query u) >>= cont) : OracleComp World SecretKey) >>=
            (fun sk => cutWorld B (g sk)) =
            worldQuery (Sum.inl u) >>= fun r =>
              (liftM (cont r) : OracleComp World SecretKey) >>= (fun sk => cutWorld B (g sk)) := by
          rw [liftM_bind, bind_assoc]; rfl
        rw [hb, cutWorld_query_inl, hb2]
        congr 1; funext r; exact ih r g
    exact hq _ f
  rw [hsk]
  have hrun_sk : ∀ (g : SecretKey → OracleComp World Bool),
      runWorld ∅ (liftM ($ᵗ SecretKey : ProbComp SecretKey) >>= g) =
        ($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk => runWorld ∅ (g sk) := by
    intro g; unfold runWorld
    rw [simulateQ_bind]
    exact roSim.run'_liftM_bind HashSpec.randomOracle ($ᵗ SecretKey) _ ∅
  rw [hrun_sk, hrun_sk, probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
  refine ENNReal.tsum_le_tsum fun sk => mul_le_mul_right ?_ _
  have hcut := prob_cutWorld_liftHash_le (keygenSpec sk)
    (fun pk => do
      let (final, log) ← specInteract sk adversary pk
      let some forgery := final | return false
      let forged ← liftM (specCheckForgery pk log forgery)
      return decide log.WithinLifetime && forged)
    2 Q ∅ (keygenSpec_callsAtLeast_two sk)
  rw [if_neg (by omega : ¬ Q < 2)] at hcut
  refine le_trans hcut (le_of_eq ?_)
  have hlift_eq : ∀ (oa : OracleComp HashSpec PublicKey)
      (k1 k2 : PublicKey → OracleComp World Bool) (c : QueryCache HashSpec),
      (∀ pk c', Pr[= true | runWorld c' (k1 pk)] = Pr[= true | runWorld c' (k2 pk)]) →
      Pr[= true | runWorld c (liftM oa >>= k1)] = Pr[= true | runWorld c (liftM oa >>= k2)] := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure pk => intro k1 k2 c hk; simp only [liftM_pure, pure_bind]; exact hk pk c
    | query_bind q cont ih =>
      intro k1 k2 c hk
      have hb : ∀ (k : PublicKey → OracleComp World Bool),
          (liftM (liftM (OracleSpec.query q) >>= cont) : OracleComp World PublicKey) >>= k =
          worldQuery (Sum.inr q) >>= fun v => (liftM (cont v) : OracleComp World PublicKey) >>= k :=
        fun k => by rw [liftM_bind, bind_assoc]; rfl
      rw [hb k1, hb k2, runWorld_query_inr, runWorld_query_inr]
      cases c q with
      | some v => exact ih v k1 k2 c hk
      | none =>
        rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
        congr 1; funext v; exact congrArg (_ * ·) (ih v k1 k2 (c.cacheQuery q v) hk)
  apply hlift_eq
  intro pk c'
  unfold specInteract
  have hcap := prob_cutWorld_capSign_eq (fun req => liftM (specProgram .sign (sk, req)))
    (adversary pk) LIFETIME (Q - 2) c' []
    (fun final log => do
      let some forgery := final | return false
      let forged ← liftM (specCheckForgery pk log forgery)
      return decide log.WithinLifetime && forged)
    (fun _ => rfl)
    (fun f log B0 c0 hlen => by
      cases f with
      | none => rw [cutWorld_pure, runWorld_pure, probOutput_pure]; simp
      | some forgery =>
        have hnot : ¬ log.WithinLifetime := by
          unfold SigningLog.WithinLifetime; simp at hlen; omega
        apply prob_cutWorld_always_false
        intro forged B1 c1
        simp only [hnot, decide_false, Bool.false_and, cutWorld_pure, runWorld_pure, probOutput_pure]
        simp)
  exact hcap

/-! ### 4. Generic lazy-oracle pre-planting (`presample_query_cache` & `presample_dag_hashCache`) -/

private lemma cacheQuery_apply_same' {ι : Type} [DecidableEq ι] {spec : OracleSpec ι}
    (cache : spec.QueryCache) (q : spec.Domain) (v : spec.Range q) :
    (cache.cacheQuery q v) q = some v := by
  simp [QueryCache.cacheQuery]

private lemma cacheQuery_apply_ne' {ι : Type} [DecidableEq ι] {spec : OracleSpec ι}
    (cache : spec.QueryCache) {q q' : spec.Domain} (v : spec.Range q) (hne : q' ≠ q) :
    (cache.cacheQuery q v) q' = cache q' := by
  simp [QueryCache.cacheQuery, hne]

/-- Pre-sampling a single uncached query `q` into `cache` before running `unifFwdImpl + randomOracle`
on any `OracleComp (unifSpec + spec) α` preserves `SameDist` identically! -/
theorem presample_query_cache {ι : Type} [DecidableEq ι] {spec : OracleSpec ι}
    [∀ t : spec.Domain, SampleableType (spec.Range t)] {α : Type}
    (oa : OracleComp (unifSpec + spec) α) (q : spec.Domain) :
    ∀ (cache : spec.QueryCache), cache q = none →
      SameDist
        (($ᵗ spec.Range q : ProbComp (spec.Range q)) >>= fun v =>
          (simulateQ (unifFwdImpl spec + spec.randomOracle) oa).run' (cache.cacheQuery q v))
        ((simulateQ (unifFwdImpl spec + spec.randomOracle) oa).run' cache) := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    intro cache _
    have hp : ∀ c : spec.QueryCache,
        (simulateQ (unifFwdImpl spec + spec.randomOracle) (pure x)).run' c = pure x := fun c => by
      change Prod.fst <$> ((simulateQ (unifFwdImpl spec + spec.randomOracle) (pure x)).run c) = _
      simp
    simp_rw [hp]
    exact SameDist.bind_const ($ᵗ spec.Range q) (pure x)
  | query_bind t k ih =>
    intro cache hq
    cases t with
    | inl u =>
      have hstep : ∀ c : spec.QueryCache,
          (simulateQ (unifFwdImpl spec + spec.randomOracle)
            (liftM (OracleSpec.query (spec := unifSpec + spec) (Sum.inl u)) >>= k)).run' c =
            (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun r =>
              (simulateQ (unifFwdImpl spec + spec.randomOracle) (k r)).run' c := by
        intro c
        change Prod.fst <$> ((simulateQ (unifFwdImpl spec + spec.randomOracle)
          (liftM (OracleSpec.query (spec := unifSpec + spec) (Sum.inl u)) >>= k)).run c) = _
        rw [simulateQ_bind, StateT.run_bind, simulateQ_lift_query, QueryImpl.add_apply_inl]
        have hst : (unifFwdImpl spec u).run c =
            (fun r => (r, c)) <$> (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) := rfl
        rw [hst]
        simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
        refine bind_congr fun r => ?_
        rw [← map_eq_bind_pure_comp]; rfl
      simp_rw [hstep]
      refine (SameDist.bind_comm ($ᵗ spec.Range q) _ _).trans ?_
      exact SameDist.bind_right _ fun r => ih r cache hq
    | inr q' =>
      have hstep : ∀ c : spec.QueryCache,
          (simulateQ (unifFwdImpl spec + spec.randomOracle)
            (liftM (OracleSpec.query (spec := unifSpec + spec) (Sum.inr q')) >>= k)).run' c =
            match c q' with
            | some u => (simulateQ (unifFwdImpl spec + spec.randomOracle) (k u)).run' c
            | none => ($ᵗ spec.Range q') >>= fun u =>
                (simulateQ (unifFwdImpl spec + spec.randomOracle) (k u)).run' (c.cacheQuery q' u) := by
        intro c
        change Prod.fst <$> ((simulateQ (unifFwdImpl spec + spec.randomOracle)
          (liftM (OracleSpec.query (Sum.inr q')) >>= k)).run c) = _
        rw [simulateQ_bind, StateT.run_bind, simulateQ_lift_query, QueryImpl.add_apply_inr,
          randomOracle.run_eq]
        cases hc : c q' with
        | some u => simp
        | none => simp only [bind_assoc, pure_bind, map_bind]; rfl
      simp_rw [hstep]
      by_cases heq : q' = q
      · subst heq
        simp only [hq, cacheQuery_apply_same']
        exact SameDist.refl _
      · have hne : ∀ v : spec.Range q, (cache.cacheQuery q v) q' = cache q' := fun v =>
          cacheQuery_apply_ne' cache v heq
        cases hc : cache q' with
        | some u =>
          simp only [hne, hc]
          exact ih u cache hq
        | none =>
          simp only [hne, hc]
          refine (SameDist.bind_comm ($ᵗ spec.Range q) ($ᵗ spec.Range q') _).trans ?_
          refine SameDist.bind_right ($ᵗ spec.Range q') fun u => ?_
          have hcomm : ∀ v : spec.Range q,
              (cache.cacheQuery q v).cacheQuery q' u = (cache.cacheQuery q' u).cacheQuery q v := by
            intro v
            ext t
            by_cases htq' : t = q'
            · subst htq'
              rw [cacheQuery_apply_same', cacheQuery_apply_ne' _ _ heq, cacheQuery_apply_same']
            · rw [cacheQuery_apply_ne' _ _ htq']
              by_cases htq : t = q
              · subst htq
                rw [cacheQuery_apply_same', cacheQuery_apply_same']
              · rw [cacheQuery_apply_ne' _ _ htq, cacheQuery_apply_ne' _ _ htq,
                  cacheQuery_apply_ne' _ _ htq']
          simp_rw [hcomm]
          have hq' : (cache.cacheQuery q' u) q = none := by
            rw [cacheQuery_apply_ne' _ _ (Ne.symm heq)]; exact hq
          exact ih u (cache.cacheQuery q' u) hq'

/-- Specialized `HashSpec` cache population along a list `L` of addresses. -/
def populateHashCache {A : Type} (L : List A)
    (qOf : (A → BitVec 256) → A → Query) (f : A → BitVec 256)
    (init : QueryCache HashSpec) : QueryCache HashSpec :=
  L.foldl (fun c a => c.cacheQuery (qOf f a) (f a)) init

private theorem populateHashCache_congr {A : Type} (L : List A)
    (qOf : (A → BitVec 256) → A → Query) (f g : A → BitVec 256)
    (init : QueryCache HashSpec)
    (hf : ∀ a ∈ L, f a = g a)
    (hq : ∀ a ∈ L, qOf f a = qOf g a) :
    populateHashCache L qOf f init = populateHashCache L qOf g init := by
  induction L generalizing init with
  | nil => rfl
  | cons a rest ih =>
    simp only [populateHashCache, List.foldl_cons] at ih ⊢
    rw [hf a (List.mem_cons_self ..), hq a (List.mem_cons_self ..)]
    exact ih (init.cacheQuery (qOf g a) (g a))
      (fun b hb => hf b (List.mem_cons_of_mem _ hb))
      (fun b hb => hq b (List.mem_cons_of_mem _ hb))

private theorem populateHashCache_apply_none {A : Type} (L : List A)
    (qOf : (A → BitVec 256) → A → Query) (f : A → BitVec 256)
    (init : QueryCache HashSpec) (q : Query)
    (hinit : init q = none) (hnot : ∀ a ∈ L, qOf f a ≠ q) :
    populateHashCache L qOf f init q = none := by
  induction L generalizing init with
  | nil => exact hinit
  | cons a rest ih =>
    simp only [populateHashCache, List.foldl_cons]
    refine ih (init.cacheQuery (qOf f a) (f a)) ?_ (fun b hb => hnot b (List.mem_cons_of_mem _ hb))
    rw [cacheQuery_apply_ne' _ _ (Ne.symm (hnot a (List.mem_cons_self ..)))]
    exact hinit

/-- **DAG Multi-Query Pre-Planting for `HashSpec`:**
Given a finite index type `A` with topological list `L` (`L.Nodup`), query map `qOf` that is
injective on `A` and acyclic with respect to `rank : A → Nat`, pre-sampling
`f ← $ᵗ (A → BitVec 256)` and populating `populateHashCache L qOf f init` preserves `SameDist`! -/
theorem presample_dag_hashCache {A α : Type} [Fintype A] [DecidableEq A]
    (oa : OracleComp World α)
    (qOf : (A → BitVec 256) → A → Query)
    (rank : A → Nat)
    (hdep : ∀ (f g : A → BitVec 256) (a : A),
      (∀ b, rank b < rank a → f b = g b) → qOf f a = qOf g a)
    (hinj : ∀ (f : A → BitVec 256) (a b : A), qOf f a = qOf f b → a = b)
    (init : QueryCache HashSpec)
    (hinit : ∀ (f : A → BitVec 256) (a : A), init (qOf f a) = none) :
    ∀ (L : List A), L.Nodup → L.Pairwise (fun a b => rank a ≤ rank b) →
      SameDist
        (($ᵗ (A → BitVec 256) : ProbComp (A → BitVec 256)) >>= fun f =>
          runWorld (populateHashCache L qOf f init) oa)
        (runWorld init oa) := by
  intro L
  induction L using List.reverseRecOn with
  | nil =>
    intro _ _
    simp only [populateHashCache, List.foldl_nil]
    exact SameDist.bind_const ($ᵗ (A → BitVec 256)) (runWorld init oa)
  | append_singleton L' a_last ih =>
    intro hnodup hpair
    have hnodup' : L'.Nodup := (List.nodup_append.mp hnodup).1
    have hnotmem : a_last ∉ L' := by
      have hdisj := (List.nodup_append.mp hnodup).2.2
      exact fun h => hdisj a_last h a_last (List.mem_singleton_self _) rfl
    have hpair_split := List.pairwise_append.mp hpair
    have hpair' : L'.Pairwise (fun a b => rank a ≤ rank b) := hpair_split.1
    have hrank_le : ∀ b ∈ L', rank b ≤ rank a_last := fun b hb =>
      hpair_split.2.2 b hb a_last (List.mem_singleton_self _)
    have hupdate_dist :
        SameDist
          (($ᵗ (A → BitVec 256) : ProbComp (A → BitVec 256)) >>= fun f =>
            ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v =>
              pure (Function.update f a_last v))
          ($ᵗ (A → BitVec 256) : ProbComp (A → BitVec 256)) := by
      intro g
      rw [probOutput_bind_eq_tsum]
      simp only [probOutput_bind_eq_tsum, probOutput_uniformSample, probOutput_pure]
      have hcard256 : (Fintype.card (BitVec 256) : ENNReal) = 2 ^ 256 := by
        rw [card_bitvec 256]; norm_cast
      rw [hcard256]
      have hinner : ∀ f : A → BitVec 256,
          (∑' v : BitVec 256, (2 ^ 256 : ENNReal)⁻¹ * if g = Function.update f a_last v then 1 else 0) =
          if (∀ x, x ≠ a_last → f x = g x) then (2 ^ 256 : ENNReal)⁻¹ else 0 := by
        intro f
        by_cases hagree : ∀ x, x ≠ a_last → f x = g x
        · rw [if_pos hagree]
          have hiff : ∀ v : BitVec 256, (g = Function.update f a_last v) ↔ v = g a_last := by
            intro v
            constructor
            · intro h; have := congrFun h a_last; simpa using this.symm
            · intro h; subst h; funext x
              by_cases hx : x = a_last
              · subst hx; simp
              · simp [hx, (hagree x hx).symm]
          simp_rw [hiff]
          rw [tsum_eq_single (g a_last) (fun v hv => by simp [hv])]
          simp
        · rw [if_neg hagree]
          refine ENNReal.tsum_eq_zero.mpr fun v => ?_
          have hne : g ≠ Function.update f a_last v := by
            intro heq; apply hagree; intro x hx
            have := congrFun heq x; simpa [hx] using this.symm
          simp [hne]
      simp_rw [hinner, ENNReal.tsum_mul_left]
      classical
      rw [tsum_fintype, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard_agree : (Finset.univ.filter fun f : A → BitVec 256 =>
          ∀ x, x ≠ a_last → f x = g x).card = 2 ^ 256 := by
        have heq : Fintype.card {f : A → BitVec 256 // ∀ x, x ≠ a_last → f x = g x} =
            Fintype.card (BitVec 256) := by
          refine Fintype.card_congr
            { toFun := fun ⟨f, _⟩ => f a_last
              invFun := fun v => ⟨Function.update g a_last v, fun x hx => by simp [hx]⟩
              left_inv := fun ⟨f, hf⟩ => Subtype.ext (funext fun x => by
                by_cases hx : x = a_last
                · subst hx; simp
                · simp [hx, hf x hx])
              right_inv := fun v => by simp }
        rw [Fintype.card_subtype, card_bitvec 256] at heq
        exact heq
      rw [hcard_agree, Nat.cast_pow, Nat.cast_ofNat,
        ENNReal.mul_inv_cancel (pow_ne_zero 256 (by norm_num)) (ENNReal.pow_ne_top (by norm_num)),
        mul_one]
    have hstep1 :
        SameDist
          (($ᵗ (A → BitVec 256) : ProbComp (A → BitVec 256)) >>= fun f =>
            runWorld (populateHashCache (L' ++ [a_last]) qOf f init) oa)
          (($ᵗ (A → BitVec 256) : ProbComp (A → BitVec 256)) >>= fun f =>
            ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v =>
              runWorld (populateHashCache (L' ++ [a_last]) qOf (Function.update f a_last v) init) oa) := by
      have h := hupdate_dist.symm.bind_left
        (fun f => runWorld (populateHashCache (L' ++ [a_last]) qOf f init) oa)
      simpa only [bind_assoc, pure_bind] using h
    refine hstep1.trans ?_
    have hfold : ∀ (f : A → BitVec 256) (v : BitVec 256),
        populateHashCache (L' ++ [a_last]) qOf (Function.update f a_last v) init =
          (populateHashCache L' qOf f init).cacheQuery (qOf f a_last) v := by
      intro f v
      unfold populateHashCache
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, Function.update_self]
      have hq_last : qOf (Function.update f a_last v) a_last = qOf f a_last := by
        apply hdep; intro b hlt
        have hne : b ≠ a_last := fun h => by subst h; exact Nat.lt_irrefl _ hlt
        simp [hne]
      have hL' : populateHashCache L' qOf (Function.update f a_last v) init =
          populateHashCache L' qOf f init := by
        apply populateHashCache_congr
        · intro b hb
          have hne : b ≠ a_last := fun h => hnotmem (h ▸ hb)
          simp [hne]
        · intro b hb
          apply hdep; intro c hlt
          have hcb : rank c < rank a_last := lt_of_lt_of_le hlt (hrank_le b hb)
          have hne : c ≠ a_last := fun h => by subst h; exact Nat.lt_irrefl _ hcb
          simp [hne]
      rw [hq_last]
      exact congrArg (fun c => c.cacheQuery (qOf f a_last) v) hL'
    simp_rw [hfold]
    refine (SameDist.bind_right _ fun f => ?_).trans (ih hnodup' hpair')
    apply presample_query_cache oa (qOf f a_last) (populateHashCache L' qOf f init)
    apply populateHashCache_apply_none L' qOf f init (qOf f a_last) (hinit f a_last)
    intro b hb heq
    exact hnotmem ((hinj f b a_last heq) ▸ hb)

/-! ### 5. Exact 4-way digest equivalence, `patchRow`, and FORS coverage bound -/

/-- Pack 9 FORS 13-bit indices into a `Nat < 2^117`. -/
def packForsIndices (f : Fin FORS_TREES → Fin (2 ^ FORS_HEIGHT)) : Nat :=
  ∑ t : Fin FORS_TREES, (f t).val * 2 ^ (FORS_HEIGHT * t.val)

private theorem packForsIndices_prefix_lt (f : Fin FORS_TREES → Fin (2 ^ FORS_HEIGHT)) :
    ∀ n : Nat,
      (∑ t ∈ Finset.univ.filter (fun t : Fin FORS_TREES => t.val < n),
        (f t).val * 2 ^ (FORS_HEIGHT * t.val)) < 2 ^ (FORS_HEIGHT * n) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : n < FORS_TREES
    · have hsplit : Finset.univ.filter (fun t : Fin FORS_TREES => t.val < n + 1) =
          insert ⟨n, hn⟩ (Finset.univ.filter (fun t : Fin FORS_TREES => t.val < n)) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnm : (⟨n, hn⟩ : Fin FORS_TREES) ∉ Finset.univ.filter (fun t : Fin FORS_TREES => t.val < n) := by
        simp
      rw [hsplit, Finset.sum_insert hnm]
      have hle : (f ⟨n, hn⟩).val + 1 ≤ 2 ^ FORS_HEIGHT := (f ⟨n, hn⟩).isLt
      have hpow : 2 ^ (FORS_HEIGHT * (n + 1)) = 2 ^ FORS_HEIGHT * 2 ^ (FORS_HEIGHT * n) := by
        rw [← Nat.pow_add]; congr 1; ring
      have hmul : ((f ⟨n, hn⟩).val + 1) * 2 ^ (FORS_HEIGHT * n) ≤
          2 ^ FORS_HEIGHT * 2 ^ (FORS_HEIGHT * n) := Nat.mul_le_mul_right _ hle
      rw [hpow]
      have hstep : (f ⟨n, hn⟩).val * 2 ^ (FORS_HEIGHT * n) + 2 ^ (FORS_HEIGHT * n) =
          ((f ⟨n, hn⟩).val + 1) * 2 ^ (FORS_HEIGHT * n) := by ring
      linarith
    · have hf : Finset.univ.filter (fun t : Fin FORS_TREES => t.val < n + 1) =
          Finset.univ.filter (fun t : Fin FORS_TREES => t.val < n) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := t.isLt; omega
      rw [hf]
      exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by dsimp [FORS_HEIGHT]; omega))

private theorem packForsIndices_lt (f : Fin FORS_TREES → Fin (2 ^ FORS_HEIGHT)) :
    packForsIndices f < 2 ^ 117 := by
  have h := packForsIndices_prefix_lt f FORS_TREES
  have hall : Finset.univ.filter (fun t : Fin FORS_TREES => t.val < FORS_TREES) = Finset.univ := by
    ext t; simp
  rw [hall] at h
  exact h

private theorem packForsIndices_get_digit (f : Fin FORS_TREES → Fin (2 ^ FORS_HEIGHT))
    (t : Fin FORS_TREES) :
    (packForsIndices f / 2 ^ (FORS_HEIGHT * t.val)) % 2 ^ FORS_HEIGHT = (f t).val := by
  unfold packForsIndices
  have hsplit : (∑ i : Fin FORS_TREES, (f i).val * 2 ^ (FORS_HEIGHT * i.val)) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin FORS_TREES => i.val < t.val), (f i).val * 2 ^ (FORS_HEIGHT * i.val)) +
      (f t).val * 2 ^ (FORS_HEIGHT * t.val) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin FORS_TREES => t.val < i.val), (f i).val * 2 ^ (FORS_HEIGHT * i.val)) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin FORS_TREES))
      (fun i => i.val < t.val) (fun i => (f i).val * 2 ^ (FORS_HEIGHT * i.val))).symm
    have h2 : Finset.univ.filter (fun i : Fin FORS_TREES => ¬ i.val < t.val) =
        insert t (Finset.univ.filter (fun i : Fin FORS_TREES => t.val < i.val)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnm : t ∉ Finset.univ.filter (fun i : Fin FORS_TREES => t.val < i.val) := by simp
    rw [h1, h2, Finset.sum_insert hnm, Nat.add_assoc]
  set lo := ∑ i ∈ Finset.univ.filter (fun i : Fin FORS_TREES => i.val < t.val), (f i).val * 2 ^ (FORS_HEIGHT * i.val)
  set hi := ∑ i ∈ Finset.univ.filter (fun i : Fin FORS_TREES => t.val < i.val), (f i).val * 2 ^ (FORS_HEIGHT * i.val)
  have hlo : lo < 2 ^ (FORS_HEIGHT * t.val) := packForsIndices_prefix_lt f t.val
  have hhi_dvd : 2 ^ (FORS_HEIGHT * (t.val + 1)) ∣ hi := by
    dsimp only [hi]
    apply Finset.dvd_sum
    intro i hi_mem
    have hlt : t.val < i.val := (Finset.mem_filter.mp hi_mem).2
    have hdvd : 2 ^ (FORS_HEIGHT * (t.val + 1)) ∣ 2 ^ (FORS_HEIGHT * i.val) :=
      Nat.pow_dvd_pow 2 (Nat.mul_le_mul_left FORS_HEIGHT (by omega))
    exact dvd_mul_of_dvd_right hdvd _
  obtain ⟨q, hq⟩ := hhi_dvd
  have hpow_split : 2 ^ (FORS_HEIGHT * (t.val + 1)) = 2 ^ (FORS_HEIGHT * t.val) * 2 ^ FORS_HEIGHT := by
    rw [← Nat.pow_add, Nat.mul_add, Nat.mul_one]
  rw [hsplit, hq, hpow_split]
  have hrew : lo + (f t).val * 2 ^ (FORS_HEIGHT * t.val) +
      2 ^ (FORS_HEIGHT * t.val) * 2 ^ FORS_HEIGHT * q =
      lo + ((f t).val + 2 ^ FORS_HEIGHT * q) * 2 ^ (FORS_HEIGHT * t.val) := by ring
  rw [hrew, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f t).isLt]

private theorem packed_lt_256 {p pos f hi : Nat}
    (hp : p < 2 ^ 17) (hpos : pos < 2 ^ 43) (hf : f < 2 ^ 117) (hhi : hi < 2 ^ 79) :
    p + pos * 2 ^ 17 + f * 2 ^ 60 + hi * 2 ^ 177 < 2 ^ 256 := by
  have h1 : p + pos * 2 ^ 17 < 2 ^ 60 := by
    have hle : pos + 1 ≤ 2 ^ 43 := hpos
    have hmul : (pos + 1) * 2 ^ 17 ≤ 2 ^ 43 * 2 ^ 17 := Nat.mul_le_mul_right _ hle
    have hpow : 2 ^ 43 * 2 ^ 17 = 2 ^ 60 := by rw [← Nat.pow_add]
    linarith
  have h2 : p + pos * 2 ^ 17 + f * 2 ^ 60 < 2 ^ 177 := by
    have hle : f + 1 ≤ 2 ^ 117 := hf
    have hmul : (f + 1) * 2 ^ 60 ≤ 2 ^ 117 * 2 ^ 60 := Nat.mul_le_mul_right _ hle
    have hpow : 2 ^ 117 * 2 ^ 60 = 2 ^ 177 := by rw [← Nat.pow_add]
    linarith
  have hle : hi + 1 ≤ 2 ^ 79 := hhi
  have hmul : (hi + 1) * 2 ^ 177 ≤ 2 ^ 79 * 2 ^ 177 := Nat.mul_le_mul_right _ hle
  have hpow : 2 ^ 79 * 2 ^ 177 = 2 ^ 256 := by rw [← Nat.pow_add]
  linarith

/-- Bijection `BitVec 256 ≃ Fin (2^17) × TapeRow × Fin (2^79)` splitting a message digest into
`(powBits, (pos, forsIndices), topBits)`. -/
def digestEquiv : BitVec 256 ≃ Fin (2 ^ 17) × TapeRow × Fin (2 ^ 79) where
  toFun v :=
    (⟨v.toNat % 2 ^ 17, Nat.mod_lt _ (by positivity)⟩,
     (⟨digestPos v, digestPos_lt v⟩, fun t => ⟨digestForsIdx v t.val, digestForsIdx_lt v t.val⟩),
     ⟨v.toNat / 2 ^ 177, by
       have hv : v.toNat < 2 ^ 79 * 2 ^ 177 := by
         rw [← Nat.pow_add]; exact v.isLt
       exact Nat.div_lt_of_lt_mul hv⟩)
  invFun x :=
    BitVec.ofNat 256
      (x.1.val + x.2.1.1.val * 2 ^ 17 + packForsIndices x.2.1.2 * 2 ^ 60 + x.2.2.val * 2 ^ 177)
  left_inv v := by
    apply BitVec.eq_of_toNat_eq
    have hv79 : v.toNat / 2 ^ 177 < 2 ^ 79 := by
      have hv : v.toNat < 2 ^ 79 * 2 ^ 177 := by rw [← Nat.pow_add]; exact v.isLt
      exact Nat.div_lt_of_lt_mul hv
    let fv : Fin FORS_TREES → Fin (2 ^ FORS_HEIGHT) :=
      fun t => ⟨digestForsIdx v t.val, digestForsIdx_lt v t.val⟩
    have hlt := packed_lt_256 (Nat.mod_lt v.toNat (by positivity))
      (digestPos_lt v) (packForsIndices_lt fv) hv79
    change (BitVec.ofNat 256 (v.toNat % 2 ^ 17 + digestPos v * 2 ^ 17 +
      packForsIndices fv * 2 ^ 60 + (v.toNat / 2 ^ 177) * 2 ^ 177)).toNat = v.toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    apply Nat.eq_of_testBit_eq
    intro i
    set pf := packForsIndices fv
    set n := v.toNat % 2 ^ 17 + digestPos v * 2 ^ 17 + pf * 2 ^ 60 + (v.toNat / 2 ^ 177) * 2 ^ 177
    have hpow60 : 2 ^ 60 = 2 ^ 43 * 2 ^ 17 := by rw [← Nat.pow_add]
    have hpow177 : 2 ^ 177 = 2 ^ 160 * 2 ^ 17 := by rw [← Nat.pow_add]
    have hpow160 : 2 ^ 160 = 2 ^ 117 * 2 ^ 43 := by rw [← Nat.pow_add]
    have hmod17 : n % 2 ^ 17 = v.toNat % 2 ^ 17 := by
      have h1 : n = v.toNat % 2 ^ 17 + (digestPos v + pf * 2 ^ 43 + v.toNat / 2 ^ 177 * 2 ^ 160) * 2 ^ 17 := by
        dsimp only [n]; rw [hpow60, hpow177]; ring
      rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))]
    have hdiv17 : n / 2 ^ 17 = digestPos v + pf * 2 ^ 43 + v.toNat / 2 ^ 177 * 2 ^ 160 := by
      have h1 : n = v.toNat % 2 ^ 17 + (digestPos v + pf * 2 ^ 43 + v.toNat / 2 ^ 177 * 2 ^ 160) * 2 ^ 17 := by
        dsimp only [n]; rw [hpow60, hpow177]; ring
      rw [h1, Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)), Nat.zero_add]
    have hdiv60 : n / 2 ^ 60 = pf + v.toNat / 2 ^ 177 * 2 ^ 117 := by
      have h60 : 2 ^ 60 = 2 ^ 17 * 2 ^ 43 := by rw [← Nat.pow_add]
      rw [h60, ← Nat.div_div_eq_div_mul, hdiv17]
      have h1 : digestPos v + pf * 2 ^ 43 + v.toNat / 2 ^ 177 * 2 ^ 160 =
          digestPos v + (pf + v.toNat / 2 ^ 177 * 2 ^ 117) * 2 ^ 43 := by
        rw [hpow160]; ring
      rw [h1, Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt (by simpa [HT_HEIGHT] using digestPos_lt v), Nat.zero_add]
    have hdiv177 : n / 2 ^ 177 = v.toNat / 2 ^ 177 := by
      have h177 : 2 ^ 177 = 2 ^ 60 * 2 ^ 117 := by rw [← Nat.pow_add]
      conv_lhs => rw [h177]
      rw [← Nat.div_div_eq_div_mul, hdiv60,
        Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (packForsIndices_lt fv), Nat.zero_add]
    by_cases hi17 : i < 17
    · have h := congrArg (fun m => m.testBit i) hmod17
      rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at h
      simpa [hi17] using h
    · by_cases hi60 : i < 60
      · have hmod43 : (n / 2 ^ 17) % 2 ^ 43 = digestPos v := by
          rw [hdiv17]
          have h1 : digestPos v + pf * 2 ^ 43 + v.toNat / 2 ^ 177 * 2 ^ 160 =
              digestPos v + (pf + v.toNat / 2 ^ 177 * 2 ^ 117) * 2 ^ 43 := by
            rw [hpow160]; ring
          rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by simpa [HT_HEIGHT] using digestPos_lt v)]
        have h := congrArg (fun m => m.testBit (i - 17)) hmod43
        simp only [digestPos, POW_BITS, HT_HEIGHT, Nat.shiftRight_eq_div_pow,
          Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow] at h
        have hlt43 : i - 17 < 43 := by omega
        have hadd : i - 17 + 17 = i := by omega
        simpa [hlt43, hadd] using h
      · by_cases hi177 : i < 177
        · let t : Fin FORS_TREES := ⟨(i - 60) / 13, by dsimp [FORS_TREES]; omega⟩
          have hmod117 : (n / 2 ^ 60) % 2 ^ 117 = pf := by
            rw [hdiv60, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (packForsIndices_lt fv)]
          have hd := packForsIndices_get_digit fv t
          change (pf / 2 ^ (13 * t.val)) % 2 ^ 13 = digestForsIdx v t.val at hd
          rw [← hmod117] at hd
          have hdiv_mod : (((n / 2 ^ 60) % 2 ^ 117) / 2 ^ (13 * t.val)) % 2 ^ 13 =
              (n / 2 ^ (60 + 13 * t.val)) % 2 ^ 13 := by
            apply Nat.eq_of_testBit_eq
            intro b
            simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
            by_cases hb : b < 13
            · have hb117 : b + 13 * t.val < 117 := by have := t.isLt; dsimp [FORS_TREES] at this; omega
              have hadd : b + 13 * t.val + 60 = b + (60 + 13 * t.val) := by omega
              simp [hb, hb117, hadd]
            · simp [hb]
          rw [hdiv_mod] at hd
          have h := congrArg (fun m => m.testBit ((i - 60) % 13)) hd
          simp only [digestForsIdx, FORS_HEIGHT, Nat.shiftRight_eq_div_pow,
            Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow] at h
          have hlt13 : (i - 60) % 13 < 13 := by omega
          have hadd : (i - 60) % 13 + (60 + 13 * t.val) = i := by dsimp [t]; omega
          simpa [hlt13, hadd] using h
        · have h := congrArg (fun m => m.testBit (i - 177)) hdiv177
          simp only [Nat.testBit_div_two_pow] at h
          have hadd : i - 177 + 177 = i := by omega
          simpa [hadd] using h
  right_inv x := by
    rcases x with ⟨⟨p, hp⟩, ⟨⟨pos, hpos⟩, f⟩, ⟨hi, hhi⟩⟩
    have hf := packForsIndices_lt f
    have hlt := packed_lt_256 hp hpos hf hhi
    set w := BitVec.ofNat 256 (p + pos * 2 ^ 17 + packForsIndices f * 2 ^ 60 + hi * 2 ^ 177)
    have hnat : w.toNat = p + pos * 2 ^ 17 + packForsIndices f * 2 ^ 60 + hi * 2 ^ 177 := by
      dsimp only [w]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have hpow60 : 2 ^ 60 = 2 ^ 43 * 2 ^ 17 := by rw [← Nat.pow_add]
    have hpow177 : 2 ^ 177 = 2 ^ 160 * 2 ^ 17 := by rw [← Nat.pow_add]
    have hpow177_60 : 2 ^ 177 = 2 ^ 117 * 2 ^ 60 := by rw [← Nat.pow_add]
    have hpow160 : 2 ^ 160 = 2 ^ 117 * 2 ^ 43 := by rw [← Nat.pow_add]
    have h1_lt60 : p + pos * 2 ^ 17 < 2 ^ 60 := by
      have hle : pos + 1 ≤ 2 ^ 43 := hpos
      have hmul : (pos + 1) * 2 ^ 17 ≤ 2 ^ 43 * 2 ^ 17 := Nat.mul_le_mul_right _ hle
      linarith
    have h2_lt177 : p + pos * 2 ^ 17 + packForsIndices f * 2 ^ 60 < 2 ^ 177 := by
      have hle : packForsIndices f + 1 ≤ 2 ^ 117 := hf
      have hmul : (packForsIndices f + 1) * 2 ^ 60 ≤ 2 ^ 117 * 2 ^ 60 := Nat.mul_le_mul_right _ hle
      linarith
    refine Prod.ext (Fin.ext ?_) (Prod.ext (Prod.ext (Fin.ext ?_) (funext fun t => Fin.ext ?_)) (Fin.ext ?_))
    · change w.toNat % 2 ^ 17 = p
      rw [hnat]
      have h1 : p + pos * 2 ^ 17 + packForsIndices f * 2 ^ 60 + hi * 2 ^ 177 =
          p + (pos + packForsIndices f * 2 ^ 43 + hi * 2 ^ 160) * 2 ^ 17 := by
        rw [hpow60, hpow177]; ring
      rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]
    · change digestPos w = pos
      unfold digestPos POW_BITS HT_HEIGHT
      rw [hnat, Nat.shiftRight_eq_div_pow]
      have h1 : p + pos * 2 ^ 17 + packForsIndices f * 2 ^ 60 + hi * 2 ^ 177 =
          p + (pos + (packForsIndices f + hi * 2 ^ 117) * 2 ^ 43) * 2 ^ 17 := by
        rw [hpow60, hpow177, hpow160]; ring
      rw [h1, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hp, Nat.zero_add,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by simpa [HT_HEIGHT] using hpos)]
    · change digestForsIdx w t.val = (f t).val
      unfold digestForsIdx FORS_HEIGHT
      rw [hnat, Nat.shiftRight_eq_div_pow]
      have hdiv60 : (p + pos * 2 ^ 17 + packForsIndices f * 2 ^ 60 + hi * 2 ^ 177) / 2 ^ 60 =
          packForsIndices f + hi * 2 ^ 117 := by
        have h1 : p + pos * 2 ^ 17 + packForsIndices f * 2 ^ 60 + hi * 2 ^ 177 =
            (p + pos * 2 ^ 17) + (packForsIndices f + hi * 2 ^ 117) * 2 ^ 60 := by
          rw [hpow177_60]; ring
        rw [h1, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt h1_lt60, Nat.zero_add]
      rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, hdiv60]
      have hpow117 : 2 ^ 117 = 2 ^ (13 * t.val) * 2 ^ (117 - 13 * t.val) := by
        rw [← Nat.pow_add]; congr 1; have := t.isLt; dsimp [FORS_TREES] at this; omega
      have hge13 : 13 ≤ 117 - 13 * t.val := by have := t.isLt; dsimp [FORS_TREES] at this; omega
      have hdvd13 : 2 ^ 13 ∣ hi * 2 ^ (117 - 13 * t.val) :=
        dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 hge13) hi
      rw [hpow117, show hi * (2 ^ (13 * t.val) * 2 ^ (117 - 13 * t.val)) =
          (hi * 2 ^ (117 - 13 * t.val)) * 2 ^ (13 * t.val) by ring,
        Nat.add_mul_div_right _ _ (by positivity)]
      obtain ⟨q, hq⟩ := hdvd13
      rw [hq, Nat.add_mul_mod_self_left]
      exact packForsIndices_get_digit f t
    · change w.toNat / 2 ^ 177 = hi
      rw [hnat, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt h2_lt177, Nat.zero_add]

/-- Replace bits `17..176` of a 256-bit digest with a pre-sampled `TapeRow`, keeping the 17 PoW
bits and the top 79 bits unchanged. -/
def patchRow (v : BitVec 256) (row : TapeRow) : BitVec 256 :=
  digestEquiv.symm ((digestEquiv v).1, row, (digestEquiv v).2.2)

theorem patchRow_powOk (v : BitVec 256) (row : TapeRow) :
    powOk (patchRow v row) = powOk v := by
  have h1 := congrArg (fun x => x.1.val)
    (digestEquiv.apply_symm_apply ((digestEquiv v).1, row, (digestEquiv v).2.2))
  simpa [patchRow, digestEquiv, powOk, POW_BITS] using congrArg (· == 0) h1

theorem patchRow_digestPos (v : BitVec 256) (row : TapeRow) :
    digestPos (patchRow v row) = row.1.val := by
  have h1 := congrArg (fun x => x.2.1.1.val)
    (digestEquiv.apply_symm_apply ((digestEquiv v).1, row, (digestEquiv v).2.2))
  simpa [patchRow, digestEquiv] using h1

theorem patchRow_digestForsIdx (v : BitVec 256) (row : TapeRow) (t : Fin FORS_TREES) :
    digestForsIdx (patchRow v row) t.val = (row.2 t).val := by
  have h1 := congrArg (fun x => (x.2.1.2 t).val)
    (digestEquiv.apply_symm_apply ((digestEquiv v).1, row, (digestEquiv v).2.2))
  simpa [patchRow, digestEquiv] using h1

/-- Exact `SameDist` invariance of conditional `patchRow` on a fresh uniform digest and tape row. -/
theorem sameDist_patchRow_uniform :
    SameDist
      (do
        let v ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
        let row ← ($ᵗ TapeRow : ProbComp TapeRow)
        pure (if powOk v then patchRow v row else v))
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) := by
  intro w
  rw [probOutput_bind_eq_tsum]
  have hcard256 : (Fintype.card (BitVec 256) : ENNReal) = 2 ^ 256 := by
    rw [card_bitvec 256]; norm_cast
  have hcardRow : (Fintype.card TapeRow : ENNReal) = 2 ^ 160 := by
    unfold TapeRow Pos HT_HEIGHT FORS_TREES FORS_HEIGHT
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    norm_cast
  simp only [probOutput_uniformSample, probOutput_bind_eq_tsum, probOutput_pure, hcard256, hcardRow]
  by_cases hpow : powOk w = true
  · have hinner : ∀ v : BitVec 256,
        (∑' row : TapeRow, (2 ^ 160 : ENNReal)⁻¹ *
          if w = (if powOk v then patchRow v row else v) then 1 else 0) =
        if (digestEquiv v).1 = (digestEquiv w).1 ∧ (digestEquiv v).2.2 = (digestEquiv w).2.2 then
          (2 ^ 160 : ENNReal)⁻¹
        else 0 := by
      intro v
      by_cases hv : powOk v = true
      · simp only [hv, ↓reduceIte]
        by_cases hmatch : (digestEquiv v).1 = (digestEquiv w).1 ∧ (digestEquiv v).2.2 = (digestEquiv w).2.2
        · rw [if_pos hmatch]
          have hiff : ∀ row : TapeRow, (w = patchRow v row) ↔ row = (digestEquiv w).2.1 := by
            intro row
            constructor
            · intro h; subst h; simp [patchRow]
            · intro h; subst h; unfold patchRow
              rw [hmatch.1, hmatch.2]; exact (digestEquiv.symm_apply_apply w).symm
          simp_rw [hiff]
          rw [tsum_eq_single (digestEquiv w).2.1 (fun r hr => by simp [hr])]
          simp
        · rw [if_neg hmatch]
          refine ENNReal.tsum_eq_zero.mpr fun row => ?_
          have hne : w ≠ patchRow v row := by
            intro heq
            have h1 := congrArg (fun x => (digestEquiv x).1) heq
            have h2 := congrArg (fun x => (digestEquiv x).2.2) heq
            simp only [patchRow, Equiv.apply_symm_apply] at h1 h2
            exact hmatch ⟨h1.symm, h2.symm⟩
          simp [hne]
      · simp only [hv, Bool.false_eq_true, ↓reduceIte]
        have hne : w ≠ v := fun h => hv (h ▸ hpow)
        have hnm : ¬ ((digestEquiv v).1 = (digestEquiv w).1 ∧ (digestEquiv v).2.2 = (digestEquiv w).2.2) := by
          intro ⟨h1, _⟩
          have hp : powOk v = powOk w := by
            simp only [powOk, POW_BITS]
            have h1' := congrArg Fin.val h1
            simpa [digestEquiv] using congrArg (· == 0) h1'
          exact hv (hp.trans hpow)
        rw [if_neg hnm]
        simp [hne]
    simp_rw [hinner, ENNReal.tsum_mul_left]
    rw [← Equiv.tsum_eq digestEquiv.symm]
    simp only [Equiv.apply_symm_apply]
    rw [ENNReal.tsum_prod', tsum_eq_single (digestEquiv w).1 (fun p hp => by simp [hp])]
    simp only [true_and]
    rw [ENNReal.tsum_prod']
    have hsum_hi :
        (∑' hi : Fin (2 ^ 79), if hi = (digestEquiv w).2.2 then (2 ^ 160 : ENNReal)⁻¹ else 0) =
          (2 ^ 160 : ENNReal)⁻¹ := by
      rw [tsum_eq_single (digestEquiv w).2.2 (fun h hh => by simp [hh])]
      simp only [↓reduceIte]
    simp_rw [hsum_hi]
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardRow,
      ENNReal.mul_inv_cancel (pow_ne_zero 160 (by norm_num)) (ENNReal.pow_ne_top (by norm_num)),
      mul_one]
  · have hinner : ∀ v : BitVec 256,
        (∑' row : TapeRow, (2 ^ 160 : ENNReal)⁻¹ *
          if w = (if powOk v then patchRow v row else v) then 1 else 0) =
        if w = v then 1 else 0 := by
      intro v
      by_cases hv : powOk v = true
      · simp only [hv, ↓reduceIte]
        have hne1 : w ≠ v := fun h => hpow (h ▸ hv)
        rw [if_neg hne1]
        refine ENNReal.tsum_eq_zero.mpr fun row => ?_
        have hne2 : w ≠ patchRow v row := fun h => hpow (by rw [h, patchRow_powOk, hv])
        simp [hne2]
      · simp only [hv, Bool.false_eq_true, ↓reduceIte]
        by_cases hwv : w = v
        · simp only [hwv, ↓reduceIte, mul_one]
          rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardRow]
          exact ENNReal.mul_inv_cancel (pow_ne_zero 160 (by norm_num)) (ENNReal.pow_ne_top (by norm_num))
        · simp [hwv]
    simp_rw [hinner]
    rw [tsum_eq_single w (fun v hv => by simp [Ne.symm hv])]
    simp

/-- A tape `t` covers a `(pos, forsIdx)` if every `i ∈ Fin 9` appears in some slot at `pos`. -/
def tapeCovers {n : Nat} (t : Fin n → TapeRow) (v : BitVec 256) : Prop :=
  powOk v = true ∧
    ∀ k : Fin FORS_TREES, ∃ i : Fin n,
      (t i).1.val = digestPos v ∧ ((t i).2 k).val = digestForsIdx v k.val

/-- For any fixed tape `t`, the probability that a uniform 256-bit digest satisfies `tapeCovers t`
is at most `forsDensity t ≤ 1 / 2^128 + surplus t`! -/
theorem prob_tapeCovers_le_forsDensity {n : Nat} (t : Fin n → TapeRow) :
    Pr[tapeCovers t | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤ forsDensity t := by
  classical
  have hcard256 : (Fintype.card (BitVec 256) : ENNReal) = 2 ^ 256 := by
    rw [card_bitvec 256]; norm_cast
  have hcard79 : (Fintype.card (Fin (2 ^ 79)) : ENNReal) = 2 ^ 79 := by
    rw [Fintype.card_fin]; norm_cast
  rw [probEvent_eq_tsum_ite]
  simp only [probOutput_uniformSample, hcard256]
  rw [← Equiv.tsum_eq digestEquiv.symm, ENNReal.tsum_prod']
  have hcov_iff : ∀ (p : Fin (2 ^ 17)) (r : TapeRow) (hi : Fin (2 ^ 79)),
      tapeCovers t (digestEquiv.symm (p, r, hi)) ↔
        p.val = 0 ∧ ∀ k : Fin FORS_TREES, ∃ i : Fin n, (t i).1 = r.1 ∧ (t i).2 k = r.2 k := by
    intro p r hi
    have h1 := congrArg (fun y => y.1.val) (digestEquiv.apply_symm_apply (p, r, hi))
    have h2 := congrArg (fun y => y.2.1.1.val) (digestEquiv.apply_symm_apply (p, r, hi))
    have h3 : ∀ k : Fin FORS_TREES,
        digestForsIdx (digestEquiv.symm (p, r, hi)) k.val = (r.2 k).val := fun k =>
      congrArg (fun y => (y.2.1.2 k).val) (digestEquiv.apply_symm_apply (p, r, hi))
    unfold tapeCovers powOk POW_BITS
    change ((digestEquiv.symm (p, r, hi)).toNat % 2 ^ 17 == 0) = true ∧ _ ↔ _
    change (digestEquiv.symm (p, r, hi)).toNat % 2 ^ 17 = p.val at h1
    change digestPos (digestEquiv.symm (p, r, hi)) = r.1.val at h2
    simp only [h1, h2, h3, beq_iff_eq, Fin.ext_iff]
  simp_rw [ENNReal.tsum_prod', hcov_iff]
  rw [tsum_eq_single (⟨0, by positivity⟩ : Fin (2 ^ 17)) (fun p hp => by
    have hne : p.val ≠ 0 := fun h => hp (Fin.ext h)
    simp [hne])]
  have hhi_sum : ∀ (a : Pos) (b : Fin FORS_TREES → Fin (2 ^ FORS_HEIGHT)),
      (∑' _hi : Fin (2 ^ 79),
        if (⟨0, by positivity⟩ : Fin (2 ^ 17)).val = 0 ∧
            ∀ k : Fin FORS_TREES, ∃ i : Fin n, (t i).1 = a ∧ (t i).2 k = b k then
          (2 ^ 256 : ENNReal)⁻¹
        else 0) =
      if ∀ k : Fin FORS_TREES, ∃ i : Fin n, (t i).1 = a ∧ (t i).2 k = b k then
        (2 ^ 79 : ENNReal) * (2 ^ 256 : ENNReal)⁻¹
      else 0 := by
    intro a b
    by_cases hr : ∀ k : Fin FORS_TREES, ∃ i : Fin n, (t i).1 = a ∧ (t i).2 k = b k
    · have h1 : (⟨0, by positivity⟩ : Fin (2 ^ 17)).val = 0 ∧
          ∀ k : Fin FORS_TREES, ∃ i : Fin n, (t i).1 = a ∧ (t i).2 k = b k := ⟨rfl, hr⟩
      rw [if_pos hr]
      have hcongr_hi : (∑' _hi : Fin (2 ^ 79),
          if (⟨0, by positivity⟩ : Fin (2 ^ 17)).val = 0 ∧
              ∀ k : Fin FORS_TREES, ∃ i : Fin n, (t i).1 = a ∧ (t i).2 k = b k then
            (2 ^ 256 : ENNReal)⁻¹
          else 0) = ∑' _hi : Fin (2 ^ 79), (2 ^ 256 : ENNReal)⁻¹ :=
        tsum_congr fun _ => if_pos h1
      rw [hcongr_hi, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard79]
    · have h1 : ¬ ((⟨0, by positivity⟩ : Fin (2 ^ 17)).val = 0 ∧
          ∀ k : Fin FORS_TREES, ∃ i : Fin n, (t i).1 = a ∧ (t i).2 k = b k) := fun h => hr h.2
      rw [if_neg hr]
      exact ENNReal.tsum_eq_zero.mpr fun _ => if_neg h1
  have hcongr : (∑' a : Pos, ∑' b : Fin FORS_TREES → Fin (2 ^ FORS_HEIGHT), ∑' _hi : Fin (2 ^ 79),
        if (⟨0, by positivity⟩ : Fin (2 ^ 17)).val = 0 ∧
            ∀ k : Fin FORS_TREES, ∃ i : Fin n, (t i).1 = a ∧ (t i).2 k = b k then
          (2 ^ 256 : ENNReal)⁻¹
        else 0) =
      ∑' a : Pos, ∑' b : Fin FORS_TREES → Fin (2 ^ FORS_HEIGHT),
        if ∀ k : Fin FORS_TREES, ∃ i : Fin n, (t i).1 = a ∧ (t i).2 k = b k then
          (2 ^ 79 : ENNReal) * (2 ^ 256 : ENNReal)⁻¹
        else 0 := tsum_congr fun a => tsum_congr fun b => hhi_sum a b
  rw [hcongr]
  have hpos_le : ∀ pos : Pos,
      (∑' f : Fin FORS_TREES → Fin (2 ^ FORS_HEIGHT),
        if ∀ k : Fin FORS_TREES, ∃ i : Fin n, (t i).1 = pos ∧ (t i).2 k = f k then
          (2 ^ 79 : ENNReal) * (2 ^ 256 : ENNReal)⁻¹
        else 0) ≤
      (occCount t pos : ENNReal) ^ FORS_TREES * ((2 ^ 79 : ENNReal) * (2 ^ 256 : ENNReal)⁻¹) := by
    intro pos
    let slotsP : Finset (Fin n) := Finset.univ.filter fun i : Fin n => (t i).1 = pos
    let A : Fin FORS_TREES → Finset (Fin (2 ^ FORS_HEIGHT)) :=
      fun k => slotsP.image fun i => (t i).2 k
    have hle_ind : ∀ f : Fin FORS_TREES → Fin (2 ^ FORS_HEIGHT),
        (if ∀ k : Fin FORS_TREES, ∃ i : Fin n, (t i).1 = pos ∧ (t i).2 k = f k then
          (2 ^ 79 : ENNReal) * (2 ^ 256 : ENNReal)⁻¹
        else 0) ≤
        if f ∈ Fintype.piFinset A then (2 ^ 79 : ENNReal) * (2 ^ 256 : ENNReal)⁻¹ else 0 := by
      intro f
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2
        rw [Fintype.mem_piFinset]
        intro k
        obtain ⟨i, hpos, hk⟩ := h1 k
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩, hk⟩
      · exact zero_le
      · exact le_rfl
    refine le_trans (ENNReal.tsum_le_tsum hle_ind) ?_
    rw [tsum_fintype, ← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun f => f ∈ Fintype.piFinset A) = Fintype.piFinset A := by
      ext f; simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, Fintype.card_piFinset]
    refine mul_le_mul_left ?_ _
    have hprod : ∏ k : Fin FORS_TREES, (A k).card ≤ occCount t pos ^ FORS_TREES := by
      calc ∏ k : Fin FORS_TREES, (A k).card
          ≤ ∏ _k : Fin FORS_TREES, slotsP.card :=
            Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun k _ => Finset.card_image_le)
        _ = occCount t pos ^ FORS_TREES := by simp [slotsP, occCount]
    exact_mod_cast hprod
  refine le_trans (ENNReal.tsum_le_tsum hpos_le) ?_
  rw [ENNReal.tsum_mul_right, tsum_fintype]
  unfold forsDensity
  have hsum_cast : (∑ pos : Pos, (occCount t pos : ENNReal) ^ FORS_TREES) =
      ((∑ pos : Pos, occCount t pos ^ FORS_TREES : Nat) : ENNReal) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun pos _ => ?_
    rw [Nat.cast_pow]
  rw [hsum_cast]
  have hfrac : (2 ^ 79 : ENNReal) * (2 ^ 256 : ENNReal)⁻¹ = ((2 : ENNReal) ^ 177)⁻¹ := by
    have h256 : (2 : ENNReal) ^ 256 = 2 ^ 79 * 2 ^ 177 := by rw [← pow_add]
    rw [h256, ENNReal.mul_inv (Or.inl (pow_ne_zero 79 (by norm_num)))
        (Or.inl (ENNReal.pow_ne_top (by norm_num))), ← mul_assoc,
      ENNReal.mul_inv_cancel (pow_ne_zero 79 (by norm_num)) (ENNReal.pow_ne_top (by norm_num)),
      one_mul]
  rw [hfrac, div_eq_mul_inv]

end ShrincsGolfCandidate.SecurityPreplant
