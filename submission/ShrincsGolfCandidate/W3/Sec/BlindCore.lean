import ShrincsGolf.Oracle
import VCVio.EvalDist.Expectation
import VCVio.OracleComp.QueryTracking.QueryBound

/-!
# Generic Blind Selective-Disclosure, Coupled Kernel, and Query Cutoff Engine

Clean-room, parameter-free VCVio core for Wave 2 adaptive strong unforgeability:
1. `cut` / `cut_bound` / `counted_le_cut`: truncates any `OracleComp World α` at `Q` hash queries
   and relates `ShrincsGolf.countedOracle` directly to the truncated lazy-RO execution.
2. `CoupledKernel` (`Lifts`, `lifts_program`, `lifts_event`): query-by-query coupling of
   a real `StateT` oracle against an ideal `StateT` oracle with an absorbing `bad` flag.
3. `BlindSpec D` / `blind_charged`: adaptive selective-disclosure oracle over a uniform
   table `g : D → BitVec 128`, supporting:
   - zero-cost `disclose d` (adaptive reveal),
   - `2^-128`-charged `guess d x` (hidden-input guess),
   - `2^-128`-charged `freshTableTest` (fresh 256-bit output hitting `g d` via any balanced
     128-bit projection),
   - `2^-128`-charged `freshFixedTest` (fresh 256-bit output hitting a fixed 128-bit target
     via any balanced 128-bit projection, e.g., WOTS+C `b0 = 0 ∧ digits = honest_d`).
4. `prob_guess_sk` / `keyRate_le_127`: 256-bit secret-key guess bound (`2^-256`).
-/

namespace ShrincsGolfCandidate.W3.Sec.BlindCore

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
set_option linter.constructorNameAsVariable false

/-! ### 1. Query Cutoff and `countedOracle` Reduction -/

/-- Truncate an `OracleComp spec α` so it returns `none` whenever the next query's cost
would exceed the remaining budget `b`. -/
def cut {I α : Type} {spec : OracleSpec I} (cost : I → Nat)
    (program : OracleComp spec α) : Nat → OracleComp spec (Option α) :=
  OracleComp.construct
    (fun a _ => pure (some a))
    (fun q _ rec b =>
      if cost q ≤ b then
        (liftM (OracleSpec.query q) : OracleComp spec (spec.Range q)) >>= fun y => rec y (b - cost q)
      else
        pure none) program

@[simp] theorem cut_pure {I α : Type} {spec : OracleSpec I} (cost : I → Nat) (a : α) (b : Nat) :
    cut cost (pure a : OracleComp spec α) b = pure (some a) := rfl

theorem cut_query_bind {I α : Type} {spec : OracleSpec I} (cost : I → Nat)
    (q : I) (k : spec.Range q → OracleComp spec α) (b : Nat) :
    cut cost ((liftM (OracleSpec.query q) : OracleComp spec (spec.Range q)) >>= k) b =
      if cost q ≤ b then
        (liftM (OracleSpec.query q) : OracleComp spec (spec.Range q)) >>= fun y => cut cost (k y) (b - cost q)
      else pure none := rfl

theorem cut_bound {I α : Type} {spec : OracleSpec I} (cost : I → Nat)
    (program : OracleComp spec α) (budget : Nat) :
    IsQueryBound (cut cost program budget) budget
      (fun q b => cost q ≤ b) (fun q b => b - cost q) := by
  induction program using OracleComp.inductionOn generalizing budget with
  | pure value => simp
  | query_bind q next ih =>
      rw [cut_query_bind]
      split
      · exact ⟨‹cost q ≤ budget›, fun answer => ih answer _⟩
      · simp

/-- The raw lazy-RO + forwarded-coins implementation on `World` (without cost counter). -/
def worldOracle : QueryImpl World (StateT (QueryCache HashSpec) ProbComp) :=
  unifFwdImpl HashSpec + HashSpec.randomOracle

private def runCounted {α : Type} (p : OracleComp World α) (σ : QueryCache HashSpec) :
    ProbComp (α × Nat) :=
  (fun x => (x.1.1, Multiplicative.toAdd x.1.2)) <$> ((simulateQ countedOracle p).run).run σ

private theorem runCounted_eq {α : Type} (p : OracleComp World α) (σ : QueryCache HashSpec) :
    (simulateQ countedOracle p).run.run' σ = runCounted p σ := rfl

private theorem runCounted_pure {α : Type} (a : α) (σ : QueryCache HashSpec) :
    runCounted (pure a) σ = pure (a, 0) := by
  simp [runCounted]

private theorem runCounted_query {α : Type} (q : World.Domain)
    (k : World.Range q → OracleComp World α) (σ : QueryCache HashSpec) :
    runCounted ((liftM (OracleSpec.query q) : OracleComp World (World.Range q)) >>= k) σ =
      ((worldOracle q).run σ) >>= fun step =>
        (fun x : α × Nat => (x.1, hashCost q + x.2)) <$> runCounted (k step.1) step.2 := by
  simp [runCounted, countedOracle, worldOracle, QueryImpl.withAddCost_apply,
    WriterT.run_bind, AddWriterT.run_addTell, WriterT.run_liftM,
    StateT.run_bind, StateT.run_map, bind_assoc, map_bind, Functor.map_map]

private theorem runCounted_le_cut {α : Type} (p : OracleComp World α) (P : α → Prop) :
    ∀ (Q : Nat) (σ : QueryCache HashSpec),
      Pr[fun x : α × Nat => P x.1 ∧ x.2 ≤ Q | runCounted p σ] ≤
      Pr[fun z => ∃ a, z.1 = some a ∧ P a | (simulateQ worldOracle (cut hashCost p Q)).run σ] := by
  classical
  induction p using OracleComp.inductionOn with
  | pure a =>
      intro Q σ
      simp only [cut_pure, runCounted_pure, simulateQ_pure, StateT.run_pure, probEvent_pure]
      by_cases hP : P a
      · simp [hP]
      · simp [hP]
  | query_bind q k ih =>
      intro Q σ
      rw [cut_query_bind, runCounted_query, probEvent_bind_eq_expectedValue]
      by_cases hle : hashCost q ≤ Q
      · rw [if_pos hle, run_simulateQ_query_bind, probEvent_bind_eq_expectedValue]
        refine expectedValue_mono _ fun step => ?_
        rw [probEvent_map]
        have hpred : (fun x : α × Nat => P x.1 ∧ hashCost q + x.2 ≤ Q) =
            (fun x : α × Nat => P x.1 ∧ x.2 ≤ Q - hashCost q) := by
          funext ⟨a, c⟩
          exact propext ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
        change Pr[fun x : α × Nat => P x.1 ∧ hashCost q + x.2 ≤ Q | _] ≤ _
        rw [hpred]
        exact ih step.1 (Q - hashCost q) step.2
      · rw [if_neg hle, simulateQ_pure, StateT.run_pure]
        have hzero : ∀ step : World.Range q × QueryCache HashSpec,
            Pr[fun x : α × Nat => P x.1 ∧ x.2 ≤ Q |
              (fun x : α × Nat => (x.1, hashCost q + x.2)) <$> runCounted (k step.1) step.2] = 0 := by
          intro step
          rw [probEvent_map, probEvent_eq_zero]
          rintro ⟨a, c⟩ _ ⟨_, hle'⟩
          dsimp only at hle'
          omega
        simp_rw [hzero]
        rw [expectedValue_const probFailure_eq_zero]
        exact zero_le

/-- Direct reduction from `countedOracle` with `calls ≤ Q` to `worldOracle` on `cut hashCost p Q`. -/
theorem counted_le_cut {α : Type} (p : OracleComp World α) (P : α → Prop)
    (Q : Nat) (σ : QueryCache HashSpec) :
    Pr[fun (a, calls) => P a ∧ calls ≤ Q | (simulateQ countedOracle p).run.run' σ] ≤
    Pr[fun z => ∃ a, z.1 = some a ∧ P a | (simulateQ worldOracle (cut hashCost p Q)).run σ] :=
  runCounted_le_cut p P Q σ

/-! ### 2. Coupled Kernel (Query-by-Query Coupling with Absorbing Bad Flag) -/

section CoupledKernel
variable {I S T : Type} {spec : OracleSpec I}
variable (real : QueryImpl spec (StateT S ProbComp))
variable (ideal : QueryImpl spec (StateT T ProbComp))
variable (rel : S → T → Prop) (bad : T → Prop)

def Lifts {α : Type} (mx : ProbComp (α × S)) (my : ProbComp (α × T)) : Prop :=
  ∀ (f : α × S → ENNReal) (g : α × T → ENNReal),
    (∀ x, f x ≤ 1) →
    (∀ x, bad x.2 → g x = 1) →
    (∀ a s t, rel s t → f (a, s) ≤ g (a, t)) →
    expectedValue mx f ≤ expectedValue my g

theorem lifts_pure_good {α : Type} (v : α) (s : S) (my : ProbComp (α × T))
    (good : ∀ y ∈ support my, ¬ bad y.2 → y.1 = v ∧ rel s y.2) :
    Lifts rel bad (pure (v, s)) my := by
  classical
  intro f g hf hg comp
  rw [expectedValue_pure, ← expectedValue_const (mx := my) probFailure_eq_zero (f (v, s))]
  apply expectedValue_mono_of_support
  intro y hy
  by_cases h : bad y.2
  · rw [hg y h]; exact hf _
  · obtain ⟨hv, hr⟩ := good y hy h
    rcases y with ⟨w, t⟩
    subst hv
    exact comp w s t hr

theorem lifts_mapped {α γ : Type} (mx : ProbComp γ) (l : γ → α × S) (r : γ → α × T)
    (good : ∀ z, ¬ bad (r z).2 → (l z).1 = (r z).1 ∧ rel (l z).2 (r z).2) :
    Lifts rel bad (l <$> mx) (r <$> mx) := by
  classical
  intro f g hf hg comp
  rw [expectedValue_map, expectedValue_map]
  apply expectedValue_mono
  intro z
  by_cases h : bad (r z).2
  · rw [hg _ h]; exact hf _
  · obtain ⟨heq, hr⟩ := good z h
    have hh := comp (l z).1 (l z).2 (r z).2 hr
    calc f (l z) ≤ g ((l z).1, (r z).2) := hh
      _ = g (r z) := by rw [heq]

private theorem bad_persists {α : Type} (p : OracleComp spec α) (s : T) (hs : bad s)
    (sticky : ∀ q s, bad s → ∀ z ∈ support ((ideal q).run s), bad z.2) :
    ∀ z ∈ support ((simulateQ ideal p).run s), bad z.2 := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure a => simpa using hs
  | query_bind q next ih =>
      rw [run_simulateQ_query_bind]
      intro z hz
      rw [mem_support_bind_iff] at hz
      obtain ⟨y, hy, hz⟩ := hz
      exact ih y.1 y.2 (sticky q s hs y hy) z hz

theorem lifts_program {α : Type} (p : OracleComp spec α) (sr : S) (si : T)
    (initial : rel sr si)
    (sticky : ∀ q s, bad s → ∀ z ∈ support ((ideal q).run s), bad z.2)
    (one : ∀ q x y, rel x y → Lifts rel bad ((real q).run x) ((ideal q).run y)) :
    Lifts rel bad ((simulateQ real p).run sr) ((simulateQ ideal p).run si) := by
  classical
  induction p using OracleComp.inductionOn generalizing sr si with
  | pure v =>
      intro f g hf hg comp
      simp only [simulateQ_pure, StateT.run_pure, expectedValue_pure]
      exact comp v sr si initial
  | query_bind q next ih =>
      intro f g hf hg comp
      rw [run_simulateQ_query_bind, run_simulateQ_query_bind, expectedValue_bind, expectedValue_bind]
      apply one q sr si initial
      · intro z
        have h := expectedValue_mono ((simulateQ real (next z.1)).run z.2) hf
        simpa only [expectedValue_const probFailure_eq_zero] using h
      · intro z hz
        have hp := bad_persists ideal bad (next z.1) z.2 hz sticky
        rw [← expectedValue_const (mx := (simulateQ ideal (next z.1)).run z.2) probFailure_eq_zero 1]
        apply le_antisymm <;> apply expectedValue_mono_of_support <;> intro x hx <;> rw [hg x (hp x hx)]
      · intro a x y hr
        exact ih a x y hr f g hf hg comp

theorem lifts_event {α : Type} {mx : ProbComp (α × S)} {my : ProbComp (α × T)}
    (lift : Lifts rel bad mx my)
    (e : α × S → Prop) (event : α × T → Prop)
    (flags : ∀ x, bad x.2 → event x)
    (closed : ∀ a s t, rel s t → e (a, s) → event (a, t)) :
    Pr[e | mx] ≤ Pr[event | my] := by
  classical
  have ind {X : Type} (mu : ProbComp X) (E : X → Prop) :
      Pr[E | mu] = expectedValue mu (fun x => if E x then 1 else 0) := by
    rw [probEvent_eq_tsum_ite, expectedValue_def]
    apply tsum_congr; intro x; by_cases h : E x <;> simp [h]
  rw [ind, ind]
  apply lift
  · intro x; by_cases h : e x <;> simp [h]
  · intro x h; simp [flags x h]
  · intro a s t h
    by_cases he : e (a, s)
    · simp [he, closed a s t h he]
    · simp [he]

end CoupledKernel

/-! ### 3. Unified Blind Selective-Disclosure + Target-Hit Oracle (`2^-128` per unit) -/

/-- A balanced 128-bit projection out of `BitVec 256` (e.g., `low128` or `b0 || digits`). -/
structure BalancedProj where
  proj : BitVec 256 → BitVec 128
  uniform : ∀ tgt : BitVec 128,
    Pr[fun y : BitVec 256 => proj y = tgt | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      ((2 : ENNReal) ^ 128)⁻¹

/-- Low 128 bits of a 256-bit hash answer (used for chain/leaf/node/wotsPk/forsRoot targets). -/
def low128Proj : BalancedProj where
  proj y := y.extractLsb' 0 128
  uniform tgt := by
    let split : BitVec 256 ≃ BitVec 128 × BitVec 128 :=
      { toFun := fun y => (y.extractLsb' 0 128, y.extractLsb' 128 128)
        invFun := fun (lo, hi) => BitVec.cast (by norm_num) (hi ++ lo)
        left_inv := fun y => by
          apply BitVec.eq_of_getLsbD_eq
          intro i
          simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
          by_cases h : i < 128
          · simp [h]
          · by_cases h2 : i < 256
            · have hsub : i - 128 < 128 := by omega
              have hadd : 128 + (i - 128) = i := by omega
              simp [h, hsub, hadd]
            · have hge : ¬ (i - 128 < 128) := by omega
              simp [h, hge, h2]
        right_inv := fun (lo, hi) => by
          refine Prod.ext ?_ ?_
          · apply BitVec.eq_of_getLsbD_eq
            intro i
            simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
            by_cases h : i < 128 <;> simp [h]
          · apply BitVec.eq_of_getLsbD_eq
            intro i
            simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
            by_cases h : i < 128
            · have hge : ¬ (128 + i < 128) := by omega
              have hsub : 128 + i - 128 = i := by omega
              simp [h, hge, hsub]
            · simp [h] }
    have hmap : Pr[fun y : BitVec 256 => (split y).1 = tgt | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
        Pr[fun z : BitVec 128 × BitVec 128 => z.1 = tgt | ($ᵗ (BitVec 128 × BitVec 128) : ProbComp _)] := by
      change Pr[(fun z : BitVec 128 × BitVec 128 => z.1 = tgt) ∘ split | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = _
      rw [← probEvent_map ($ᵗ BitVec 256) split (fun z => z.1 = tgt)]
      rw [probEvent_def, evalSPMF_map_bijective_uniform_cross (α := BitVec 256) split split.bijective, ← probEvent_def]
    change Pr[fun y : BitVec 256 => (split y).1 = tgt | _] = _
    rw [hmap]
    trans Pr[(· = tgt) | Prod.fst <$> ($ᵗ (BitVec 128 × BitVec 128) : ProbComp _)]
    · simpa only [Function.comp_def] using
        (probEvent_map ($ᵗ (BitVec 128 × BitVec 128) : ProbComp _) Prod.fst (· = tgt)).symm
    rw [probEvent_eq_eq_probOutput, probOutput_def, evalSPMF_map_fst_uniformSample_prod]
    change Pr[= tgt | ($ᵗ BitVec 128 : ProbComp (BitVec 128))] = _
    rw [probOutput_uniformSample]
    have hcard : Fintype.card (BitVec 128) = 2 ^ 128 := by simp
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat]

section BlindOracle
variable {D : Type} [Fintype D] [DecidableEq D] [SampleableType (D → BitVec 128)]

abbrev Table (D : Type) := D → BitVec 128
abbrev Record (D : Type) := D → Option (BitVec 128)

noncomputable abbrev risk128 : ENNReal := ((2 : ENNReal) ^ 128)⁻¹

/-- Operations of the unified blind selective-disclosure oracle. -/
abbrev BlindSpec (D : Type) :=
  (World + ((D →ₒ BitVec 128) + ((D × BitVec 128) →ₒ Unit))) +
  (((BalancedProj × D) ⊕ (BalancedProj × BitVec 128)) →ₒ BitVec 256)

def observeWorld : (q : World.Domain) → ProbComp (World.Range q)
  | .inl n => liftM (OracleSpec.query (spec := unifSpec) n)
  | .inr _ => ($ᵗ BitVec 256 : ProbComp (BitVec 256))

def tableOf (seen : Record D) (raw : Table D) : Table D :=
  fun d => (seen d).getD (raw d)

theorem resample_table {α : Type} (d : D) (k : Table D → ProbComp α) :
    𝒮[do let v ← ($ᵗ BitVec 128 : ProbComp (BitVec 128))
         let g ← ($ᵗ Table D : ProbComp (Table D))
         k (Function.update g d v)] =
    𝒮[($ᵗ Table D : ProbComp (Table D)) >>= k] := by
  have h := evalSPMF_uniformSample_bind_update (R := BitVec 128) d
  have he := congrArg (fun m => m >>= fun t => 𝒮[k t]) h
  simpa only [evalSPMF_bind, evalSPMF_pure, bind_assoc, pure_bind] using he

omit [Fintype D] [SampleableType (D → BitVec 128)] in
theorem tableOf_update (seen : Record D) (g : Table D) (d : D) (v : BitVec 128)
    (fresh : seen d = none) :
    tableOf seen (Function.update g d v) = tableOf (Function.update seen d (some v)) g := by
  funext e
  by_cases h : e = d
  · subst e; simp [tableOf, fresh]
  · simp [tableOf, Function.update_of_ne h]

theorem prob_table_coord (d : D) (x : BitVec 128) :
    Pr[fun g : Table D => g d = x | ($ᵗ Table D : ProbComp (Table D))] = risk128 := by
  have he := resample_table d (fun g : Table D => pure (g d))
  simp only [Function.update_self] at he
  have h := congrArg (fun dist => dist x) he
  simp only [← probOutput_def] at h
  rw [← probOutput_map]
  change Pr[= x | (fun g : Table D => g d) <$> ($ᵗ Table D : ProbComp (Table D))] = _
  rw [map_eq_bind_pure_comp]
  change Pr[= x | ($ᵗ Table D : ProbComp (Table D)) >>= fun g => pure (g d)] = _
  rw [← h, probOutput_bind_bind_swap]
  simp only [bind_pure, probOutput_bind_const, probFailure_eq_zero, tsub_zero, one_mul,
    probOutput_uniformSample, risk128]
  have hcard : Fintype.card (BitVec 128) = 2 ^ 128 := by simp
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat]

/-- Silent monitor: tracks disclosed entries and raises the Bool flag on any hidden-input guess
or fresh target hit (table-valued or fixed-valued). -/
def blindMonitor (g : Table D) : QueryImpl (BlindSpec D) (StateT (Record D × Bool) ProbComp)
  | .inl (.inl w) => fun (st, b) => (fun y => (y, st, b)) <$> observeWorld w
  | .inl (.inr (.inl d)) => fun (st, b) => pure (g d, Function.update st d (some (g d)), b)
  | .inl (.inr (.inr (d, x))) => fun (st, b) =>
      pure ((), st, b || ((st d).isNone && decide (g d = x)))
  | .inr (.inl (bp, d)) => fun (st, b) =>
      (fun y : BitVec 256 => (y, st, b || decide (bp.proj y = g d))) <$> ($ᵗ BitVec 256)
  | .inr (.inr (bp, tgt)) => fun (st, b) =>
      (fun y : BitVec 256 => (y, st, b || decide (bp.proj y = tgt))) <$> ($ᵗ BitVec 256)

/-- Count the charged units on the exact same observable execution (ignoring the silent flag). -/
def blindBilled {α : Type} (g : Table D) (p : OracleComp (BlindSpec D) α) : ProbComp (α × Nat) :=
  OracleComp.construct (fun a => pure (a, 0)) (fun q _ tail =>
    match q with
    | .inl (.inl w) => observeWorld w >>= tail
    | .inl (.inr (.inl d)) => tail (g d)
    | .inl (.inr (.inr _)) => (fun z => (z.1, z.2 + 1)) <$> tail ()
    | .inr _ => do
        let y ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
        (fun z => (z.1, z.2 + 1)) <$> tail y) p

noncomputable def blindInvoice {α : Type} (out : α × Nat) : ENNReal :=
  (out.2 : ENNReal) * risk128

private theorem same_mean {α : Type} {p q : ProbComp α} (e : 𝒮[p] = 𝒮[q]) (f : α → ENNReal) :
    expectedValue p f = expectedValue q f :=
  expectedValue_congr (evalSPMF_ext_iff.mp e) f

private theorem fresh_proj_step {α : Type} (bp : BalancedProj) (target : BitVec 128)
    (k : BitVec 256 → Bool → ProbComp α) (ev : α → Prop) :
    Pr[ev | (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => k y (decide (bp.proj y = target)))] ≤
      risk128 + Pr[ev | (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => k y false)] := by
  classical
  rw [risk128, ← bp.uniform target, probEvent_bind_eq_tsum, probEvent_bind_eq_tsum,
    probEvent_eq_tsum_ite, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro y
  by_cases hit : bp.proj y = target
  · simp only [hit, if_true, decide_true]
    exact (mul_le_of_le_one_right zero_le probEvent_le_one).trans le_self_add
  · simp only [hit, if_false, decide_false, zero_add]; exact le_rfl

/-- **Main Blind-Oracle Adaptive Charging Theorem.**
For any adaptive `p : OracleComp (BlindSpec D) α` and any initial disclosure record `st`,
the probability of raising the bad flag is at most the expected invoice (`units * 2^-128`)
on the exact same execution. -/
theorem blind_charged {α : Type} (p : OracleComp (BlindSpec D) α) (st : Record D) :
    Pr[fun z => z.2.2 = true |
        (($ᵗ Table D : ProbComp (Table D)) >>= fun g =>
          (simulateQ (blindMonitor (tableOf st g)) p).run (st, false))] ≤
    expectedValue (($ᵗ Table D : ProbComp (Table D)) >>= fun g => blindBilled (tableOf st g) p)
      blindInvoice := by
  classical
  induction p using OracleComp.inductionOn generalizing st with
  | pure a =>
      change _ ≤ expectedValue (($ᵗ Table D) >>= fun _ => pure (a, 0)) blindInvoice
      simp [blindInvoice]
  | query_bind q k ih =>
      simp only [simulateQ_query_bind, StateT.run_bind]
      cases q with
      | inl op =>
          cases op with
          | inl w =>
              change Pr[(fun z : α × Record D × Bool => z.2.2 = true) |
                  (($ᵗ Table D) >>= fun g =>
                    ((fun y => (y, st, false)) <$> observeWorld w) >>= fun s =>
                      (simulateQ (blindMonitor (tableOf st g)) (k s.1)).run s.2)] ≤
                expectedValue (($ᵗ Table D) >>= fun g => observeWorld w >>= fun y =>
                  blindBilled (tableOf st g) (k y)) blindInvoice
              simp only [bind_map_left]
              rw [probEvent_bind_bind_swap, probEvent_bind_eq_expectedValue,
                same_mean (evalSPMF_bind_bind_swap _ _ _) blindInvoice, expectedValue_bind]
              exact expectedValue_mono _ fun y => ih y st
          | inr op2 =>
              cases op2 with
              | inl d =>
                  change Pr[(fun z : α × Record D × Bool => z.2.2 = true) |
                      (($ᵗ Table D) >>= fun g =>
                        pure (tableOf st g d, Function.update st d (some (tableOf st g d)), false) >>= fun s =>
                          (simulateQ (blindMonitor (tableOf st g)) (k s.1)).run s.2)] ≤
                    expectedValue (($ᵗ Table D) >>= fun g =>
                      blindBilled (tableOf st g) (k (tableOf st g d))) blindInvoice
                  simp only [pure_bind]
                  cases hd : st d with
                  | some v =>
                      have hv (g : Table D) : tableOf st g d = v := by simp [tableOf, hd]
                      have hu : Function.update st d (some v) = st := by
                        funext e; by_cases he : e = d <;> simp [he, hd, Function.update_of_ne]
                      simp only [hv, hu]
                      exact ih v st
                  | none =>
                      let K := fun g : Table D =>
                        (simulateQ (blindMonitor (tableOf st g)) (k (tableOf st g d))).run
                          (Function.update st d (some (tableOf st g d)), false)
                      let L := fun g : Table D => blindBilled (tableOf st g) (k (tableOf st g d))
                      change Pr[(fun z => z.2.2 = true) | (($ᵗ Table D) >>= K)] ≤
                        expectedValue (($ᵗ Table D) >>= L) blindInvoice
                      rw [probEvent_def, ← resample_table d K, ← probEvent_def,
                        ← same_mean (resample_table d L) blindInvoice,
                        probEvent_bind_eq_expectedValue, expectedValue_bind]
                      apply expectedValue_mono
                      intro v
                      have hv (g : Table D) : tableOf st (Function.update g d v) d = v := by
                        simp [tableOf, hd]
                      simp only [K, L, hv, tableOf_update _ _ _ _ hd]
                      exact ih v (Function.update st d (some v))
              | inr guess =>
                  obtain ⟨d, x⟩ := guess
                  let miss (g : Table D) := (simulateQ (blindMonitor (tableOf st g)) (k ())).run (st, false)
                  change Pr[(fun z : α × Record D × Bool => z.2.2 = true) |
                      (($ᵗ Table D) >>= fun g =>
                        pure ((), st, false || ((st d).isNone && decide (tableOf st g d = x))) >>= fun s =>
                          (simulateQ (blindMonitor (tableOf st g)) (k s.1)).run s.2)] ≤
                    expectedValue (($ᵗ Table D) >>= fun g =>
                      (fun z : α × Nat => (z.1, z.2 + 1)) <$> blindBilled (tableOf st g) (k ())) blindInvoice
                  simp only [pure_bind, Bool.false_or]
                  rw [← map_bind, expectedValue_map]
                  have hplus (z : α × Nat) : blindInvoice (z.1, z.2 + 1) = risk128 + blindInvoice z := by
                    simp [blindInvoice, add_mul, add_comm]
                  simp only [hplus, expectedValue_add, expectedValue_const probFailure_eq_zero]
                  cases hd : st d with
                  | some v =>
                      simp only [Option.isNone_some, Bool.false_and]
                      exact (ih () st).trans le_add_self
                  | none =>
                      simp only [Option.isNone_none, Bool.true_and, tableOf, hd, Option.getD_none]
                      calc _ ≤ Pr[fun g : Table D => g d = x | ($ᵗ Table D)] +
                                Pr[(fun z => z.2.2 = true) | (($ᵗ Table D) >>= miss)] := by
                              rw [probEvent_bind_eq_tsum, probEvent_bind_eq_tsum, probEvent_eq_tsum_ite,
                                ← ENNReal.tsum_add]
                              apply ENNReal.tsum_le_tsum
                              intro g
                              by_cases hit : g d = x
                              · simp only [hit, if_true, decide_true]
                                exact (mul_le_of_le_one_right zero_le probEvent_le_one).trans le_self_add
                              · simp only [hit, if_false, decide_false, zero_add, miss]
                                exact le_rfl
                        _ ≤ risk128 + expectedValue (($ᵗ Table D) >>= fun g => blindBilled (tableOf st g) (k ())) blindInvoice :=
                              add_le_add (prob_table_coord d x).le (ih () st)
      | inr test =>
          let ev := fun z : α × Record D × Bool => z.2.2 = true
          let rest (g : Table D) (y : BitVec 256) (b : Bool) :=
            (simulateQ (blindMonitor (tableOf st g)) (k y)).run (st, b)
          cases test with
          | inl pair =>
              obtain ⟨bp, d⟩ := pair
              change Pr[ev | (($ᵗ Table D) >>= fun g =>
                  ((fun y : BitVec 256 => (y, st, false || decide (bp.proj y = tableOf st g d))) <$> ($ᵗ BitVec 256)) >>=
                    fun s => (simulateQ (blindMonitor (tableOf st g)) (k s.1)).run s.2)] ≤
                expectedValue (($ᵗ Table D) >>= fun g => ($ᵗ BitVec 256) >>= fun y =>
                  (fun z : α × Nat => (z.1, z.2 + 1)) <$> blindBilled (tableOf st g) (k y)) blindInvoice
              simp only [bind_map_left, Bool.false_or]
              rw [probEvent_bind_eq_expectedValue, same_mean (evalSPMF_bind_bind_swap _ _ _) blindInvoice,
                expectedValue_bind]
              calc _ ≤ expectedValue ($ᵗ Table D) (fun g =>
                        risk128 + Pr[ev | (($ᵗ BitVec 256) >>= fun y => rest g y false)]) := by
                      apply expectedValue_mono; intro g
                      exact fresh_proj_step bp (tableOf st g d) (rest g) ev
                _ = risk128 + expectedValue ($ᵗ BitVec 256) (fun y =>
                      Pr[ev | (($ᵗ Table D) >>= fun g => rest g y false)]) := by
                      rw [expectedValue_add, expectedValue_const probFailure_eq_zero,
                        ← probEvent_bind_eq_expectedValue, probEvent_bind_bind_swap,
                        probEvent_bind_eq_expectedValue]
                _ ≤ risk128 + expectedValue ($ᵗ BitVec 256) (fun y =>
                      expectedValue (($ᵗ Table D) >>= fun g => blindBilled (tableOf st g) (k y)) blindInvoice) :=
                      add_le_add le_rfl (expectedValue_mono _ fun y => ih y st)
                _ = _ := by
                      have hplus (z : α × Nat) : blindInvoice (z.1, z.2 + 1) = risk128 + blindInvoice z := by
                        simp [blindInvoice, add_mul, add_comm]
                      conv_rhs =>
                        arg 2; ext y
                        rw [← map_bind, expectedValue_map]
                        simp only [hplus, expectedValue_add, expectedValue_const probFailure_eq_zero]
                      rw [expectedValue_add, expectedValue_const probFailure_eq_zero]
          | inr pair =>
              obtain ⟨bp, tgt⟩ := pair
              change Pr[ev | (($ᵗ Table D) >>= fun g =>
                  ((fun y : BitVec 256 => (y, st, false || decide (bp.proj y = tgt))) <$> ($ᵗ BitVec 256)) >>=
                    fun s => (simulateQ (blindMonitor (tableOf st g)) (k s.1)).run s.2)] ≤
                expectedValue (($ᵗ Table D) >>= fun g => ($ᵗ BitVec 256) >>= fun y =>
                  (fun z : α × Nat => (z.1, z.2 + 1)) <$> blindBilled (tableOf st g) (k y)) blindInvoice
              simp only [bind_map_left, Bool.false_or]
              rw [probEvent_bind_eq_expectedValue, same_mean (evalSPMF_bind_bind_swap _ _ _) blindInvoice,
                expectedValue_bind]
              calc _ ≤ expectedValue ($ᵗ Table D) (fun g =>
                        risk128 + Pr[ev | (($ᵗ BitVec 256) >>= fun y => rest g y false)]) := by
                      apply expectedValue_mono; intro g
                      exact fresh_proj_step bp tgt (rest g) ev
                _ = risk128 + expectedValue ($ᵗ BitVec 256) (fun y =>
                      Pr[ev | (($ᵗ Table D) >>= fun g => rest g y false)]) := by
                      rw [expectedValue_add, expectedValue_const probFailure_eq_zero,
                        ← probEvent_bind_eq_expectedValue, probEvent_bind_bind_swap,
                        probEvent_bind_eq_expectedValue]
                _ ≤ risk128 + expectedValue ($ᵗ BitVec 256) (fun y =>
                      expectedValue (($ᵗ Table D) >>= fun g => blindBilled (tableOf st g) (k y)) blindInvoice) :=
                      add_le_add le_rfl (expectedValue_mono _ fun y => ih y st)
                _ = _ := by
                      have hplus (z : α × Nat) : blindInvoice (z.1, z.2 + 1) = risk128 + blindInvoice z := by
                        simp [blindInvoice, add_mul, add_comm]
                      conv_rhs =>
                        arg 2; ext y
                        rw [← map_bind, expectedValue_map]
                        simp only [hplus, expectedValue_add, expectedValue_const probFailure_eq_zero]
                      rw [expectedValue_add, expectedValue_const probFailure_eq_zero]

theorem blind_charged_empty {α : Type} (p : OracleComp (BlindSpec D) α) :
    Pr[fun z => z.2.2 = true |
        (($ᵗ Table D : ProbComp (Table D)) >>= fun g =>
          (simulateQ (blindMonitor g) p).run (fun _ => none, false))] ≤
    expectedValue (($ᵗ Table D : ProbComp (Table D)) >>= fun g => blindBilled g p) blindInvoice :=
  blind_charged p (fun _ => none)

end BlindOracle

/-! ### 4. Secret-Key Guess Bound (`2^-256` per probe) -/

/-- A 256-bit secret-key guess hits `sk ← $ᵗ SecretKey` with probability `2^-256`. -/
theorem prob_guess_sk (x : SecretKey) :
    Pr[fun sk : SecretKey => sk = x | ($ᵗ SecretKey : ProbComp SecretKey)] =
      ((2 : ENNReal) ^ 256)⁻¹ := by
  rw [probEvent_eq_eq_probOutput, probOutput_uniformSample]
  have hcard : Fintype.card SecretKey = 2 ^ 256 := by simp [SecretKey, Bytes]
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat]

/-- `2^-256 ≤ 2^-127`. -/
theorem keyRate_le_127 : ((2 : ENNReal) ^ 256)⁻¹ ≤ ((2 : ENNReal) ^ 127)⁻¹ := by
  apply ENNReal.inv_le_inv.mpr
  exact pow_le_pow_right₀ (by norm_num : (1 : ENNReal) ≤ 2) (by omega)

end ShrincsGolfCandidate.W3.Sec.BlindCore

#print axioms ShrincsGolfCandidate.W3.Sec.BlindCore.counted_le_cut
#print axioms ShrincsGolfCandidate.W3.Sec.BlindCore.lifts_program
#print axioms ShrincsGolfCandidate.W3.Sec.BlindCore.blind_charged_empty
#print axioms ShrincsGolfCandidate.W3.Sec.BlindCore.prob_guess_sk
