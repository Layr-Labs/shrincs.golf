import ShrincsGolf.Statements
import ShrincsGolfCandidate.S2795.Scheme
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Contracts, block counting, moment and eager tables (`Infra.lean`)

Generic parts of `BudgetsInfra.lean` of the 2,803 entry. `OutputRefines` and `CompRefines` are what the RISC-V images must satisfy.
-/

namespace ShrincsGolfCandidate.S2795.Budgets

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Scheme
open scoped BigOperators ENNReal

set_option maxHeartbeats 800000

section ExpectedValueHelpers
variable {α β : Type}

@[simp] theorem ev_pure (x : α) (g : α → ENNReal) :
    expectedValue (pure x : ProbComp α) g = g x := by
  let _ : DecidableEq α := Classical.decEq α
  simp [expectedValue_def]

theorem ev_bind (mx : ProbComp α) (my : α → ProbComp β) (g : β → ENNReal) :
    expectedValue (mx >>= my) g = expectedValue mx fun x => expectedValue (my x) g := by
  simp only [expectedValue_def, probOutput_bind_eq_tsum, ← ENNReal.tsum_mul_right,
    ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm

@[simp] theorem ev_map (mx : ProbComp α) (f : α → β) (g : β → ENNReal) :
    expectedValue (f <$> mx) g = expectedValue mx fun x => g (f x) := by
  simp only [map_eq_bind_pure_comp, ev_bind, Function.comp_apply, ev_pure]

theorem ev_congr {mx my : ProbComp α} (h : ∀ x, Pr[= x | mx] = Pr[= x | my])
    (g : α → ENNReal) : expectedValue mx g = expectedValue my g :=
  tsum_congr fun x => by rw [h x]

end ExpectedValueHelpers

/-! ### 1. Submission Interface & Machine Refinement Contracts -/

abbrev Sizes95 : Sizes := { signature := S_BYTES }

def sub95 (layout : Layout) (image : Program → Riscv.Image) : Submission :=
  { sizes := Sizes95, layout := layout, image := image }

def idealProgram : (p : Program) → Input Sizes95 p → OracleComp HashSpec (Option (Output Sizes95 p))
  | .keygen, sk => some <$> keygenIdeal sk
  | .sign, (sk, msg) => signIdeal sk msg
  | .verify, (msg, pk, sig) => (fun ok => if ok then some () else none) <$> verifyIdeal pk msg sig

/-- The compiled RV64IM images return the same `Option` outputs as `idealProgram` on every oracle. -/
def OutputRefines (layout : Layout) (image : Program → Riscv.Image) : Prop :=
  ∀ (h : Hash) (p : Program) (input : Input Sizes95 p),
    (evalWithAnswerFn h ((sub95 layout image).run p input)).output =
      evalWithAnswerFn h (idealProgram p input)

/-- The compiled RV64IM images spend the exact same compression blocks as `idealProgram`. -/
def CompRefines (layout : Layout) (image : Program → Riscv.Image) : Prop :=
  ∀ (h : Hash) (p : Program) (input : Input Sizes95 p),
    (evalWithAnswerFn h ((sub95 layout image).run p input)).compressions =
      compBlocks h (idealProgram p input)

theorem compBlocks_map (h : Hash) {α β : Type} (f : α → β) (oa : OracleComp HashSpec α) :
    compBlocks h (f <$> oa) = compBlocks h oa := by
  rw [map_eq_bind_pure_comp, compBlocks_bind]
  simp

/-! ### 2. `OnlyQueries`, Block-Counting, `roRun`, and Exponential Moment `V` -/

abbrev RCache := QueryCache HashSpec

/-- Every query on every branch of `oa` satisfies predicate `P`. -/
def OnlyQueries (P : Query → Prop) {α : Type} (oa : OracleComp HashSpec α) : Prop :=
  OracleComp.construct (fun _ => True) (fun q _ next => P q ∧ ∀ u, next u) oa

@[simp] theorem onlyQueries_pure (P : Query → Prop) {α : Type} (a : α) :
    OnlyQueries P (pure a : OracleComp HashSpec α) := trivial

theorem onlyQueries_hQuery (P : Query → Prop) (q : Query) :
    OnlyQueries P (hQuery q) ↔ P q := by
  change (P q ∧ ∀ _ : BitVec 256, True) ↔ P q
  simp

theorem onlyQueries_bind {P : Query → Prop} {α β : Type} {oa : OracleComp HashSpec α}
    {f : α → OracleComp HashSpec β}
    (hoa : OnlyQueries P oa) (hf : ∀ a, OnlyQueries P (f a)) :
    OnlyQueries P (oa >>= f) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa using hf a
  | query_bind q k ih =>
    rw [bind_assoc]
    exact ⟨hoa.1, fun u => ih u (hoa.2 u)⟩

theorem onlyQueries_mono {P Q : Query → Prop} {α : Type} {oa : OracleComp HashSpec α}
    (hPQ : ∀ q, P q → Q q) (h : OnlyQueries P oa) : OnlyQueries Q oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q k ih => exact ⟨hPQ q h.1, fun u => ih u (h.2 u)⟩

theorem evalWithAnswerFn_congr_of_onlyQueries {P : Query → Prop} {α : Type}
    {oa : OracleComp HashSpec α} (hoa : OnlyQueries P oa)
    {h1 h2 : Hash} (heq : ∀ q, P q → h1 q = h2 q) :
    evalWithAnswerFn h1 oa = evalWithAnswerFn h2 oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change evalWithAnswerFn h1 (k (h1 q)) = evalWithAnswerFn h2 (k (h2 q))
    rw [heq q hoa.1]
    exact ih (h2 q) (hoa.2 (h2 q))

/-- Query-weight accumulator on `OracleComp HashSpec`. -/
def countImpl (wt : Query → Nat) : QueryImpl HashSpec (StateT Nat (OracleComp HashSpec)) :=
  fun q => do
    modify (· + wt q)
    liftM (HashSpec.query q)

def countWith (wt : Query → Nat) {α : Type} (oa : OracleComp HashSpec α) :
    OracleComp HashSpec (α × Nat) :=
  (simulateQ (countImpl wt) oa).run 0

def countBlocks {α : Type} (oa : OracleComp HashSpec α) : OracleComp HashSpec (α × Nat) :=
  countWith Query.blocks oa

theorem countImpl_run (wt : Query → Nat) {α : Type} (oa : OracleComp HashSpec α) (n : Nat) :
    (simulateQ (countImpl wt) oa).run n = (fun p => (p.1, n + p.2)) <$> countWith wt oa := by
  unfold countWith
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => simp
  | query_bind q f ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, countImpl,
      StateT.run_modify, pure_bind, map_bind]
    have hl : ∀ s, (liftM (OracleSpec.query q) : StateT Nat (OracleComp HashSpec) _).run s =
        (fun a => (a, s)) <$> (liftM (OracleSpec.query q) : OracleComp HashSpec _) := fun _ => rfl
    simp only [hl, bind_map_left, ih _ (n + wt q), ih _ (0 + wt q), Functor.map_map]
    congr 1; funext a; congr 1; funext p
    simp only [Prod.mk.injEq, true_and]; omega

@[simp] theorem countWith_pure (wt : Query → Nat) {α : Type} (a : α) :
    countWith wt (pure a : OracleComp HashSpec α) = pure (a, 0) := rfl

theorem countWith_bind (wt : Query → Nat) {α β : Type} (oa : OracleComp HashSpec α)
    (f : α → OracleComp HashSpec β) :
    countWith wt (oa >>= f) =
      countWith wt oa >>= fun p => (fun r => (r.1, p.2 + r.2)) <$> countWith wt (f p.1) := by
  conv_lhs => unfold countWith
  rw [simulateQ_bind, StateT.run_bind]
  exact congrArg _ (funext fun p => countImpl_run wt (f p.1) p.2)

@[simp] theorem countWith_hQuery (wt : Query → Nat) (q : Query) :
    countWith wt (hQuery q) = (fun a => (a, wt q)) <$> hQuery q := by
  unfold countWith hQuery
  rw [simulateQ_spec_query]
  simp only [countImpl, StateT.run_bind, StateT.run_modify, pure_bind, Nat.zero_add]
  rfl

@[simp] theorem fst_countWith (wt : Query → Nat) {α : Type} (oa : OracleComp HashSpec α) :
    Prod.fst <$> countWith wt oa = oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q f ih =>
    change Prod.fst <$> countWith wt (hQuery q >>= f) = hQuery q >>= f
    rw [countWith_bind, countWith_hQuery]
    simp only [map_bind, bind_map_left, Functor.map_map]
    congr 1; funext a
    exact ih a

theorem evalWithAnswerFn_countBlocks {α : Type} (h : Hash) (oa : OracleComp HashSpec α) :
    evalWithAnswerFn h (countBlocks oa) = (evalWithAnswerFn h oa, compBlocks h oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q f ih =>
    change evalWithAnswerFn h (countBlocks (hQuery q >>= f)) =
      (evalWithAnswerFn h (hQuery q >>= f), compBlocks h (hQuery q >>= f))
    unfold countBlocks at *
    rw [countWith_bind, countWith_hQuery]
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_map, evalWithAnswerFn_hQuery,
      ih (h q), compBlocks_bind, compBlocks_hQuery]

def roRun {α : Type} (oa : OracleComp HashSpec α) (c : RCache) : ProbComp (α × RCache) :=
  (simulateQ HashSpec.randomOracle oa).run c

@[simp] theorem roRun_pure {α : Type} (a : α) (c : RCache) :
    roRun (pure a : OracleComp HashSpec α) c = pure (a, c) := by
  simp [roRun]

theorem roRun_bind {α β : Type} (oa : OracleComp HashSpec α) (f : α → OracleComp HashSpec β)
    (c : RCache) :
    roRun (oa >>= f) c = roRun oa c >>= fun x => roRun (f x.1) x.2 := by
  simp only [roRun, simulateQ_bind, StateT.run_bind]

theorem roRun_map {α β : Type} (g : α → β) (oa : OracleComp HashSpec α) (c : RCache) :
    roRun (g <$> oa) c = (fun x => (g x.1, x.2)) <$> roRun oa c := by
  simp only [roRun, simulateQ_map, StateT.run_map]

theorem roRun_hQuery (q : Query) (c : RCache) :
    roRun (hQuery q) c = (HashSpec.randomOracle q).run c := by
  simp [roRun, hQuery]

theorem mem_support_ro (q : Query) (c : RCache) (y : BitVec 256 × RCache)
    (hy : y ∈ support ((HashSpec.randomOracle q).run c)) :
    (c q = some y.1 ∧ y.2 = c) ∨ (c q = none ∧ y.2 = c.cacheQuery q y.1) := by
  rw [randomOracle.run_eq] at hy
  cases hq : c q with
  | some u =>
    rw [hq] at hy
    simp only [support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact Or.inl ⟨rfl, rfl⟩
  | none =>
    rw [hq] at hy
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
      exists_prop] at hy
    obtain ⟨u, _, rfl⟩ := hy
    exact Or.inr ⟨rfl, rfl⟩

theorem mem_support_roRun_of_count {α : Type} (wt : Query → Nat) (oa : OracleComp HashSpec α)
    (c : RCache) (x : (α × Nat) × RCache) (hx : x ∈ support (roRun (countWith wt oa) c)) :
    (x.1.1, x.2) ∈ support (roRun oa c) := by
  have h : roRun oa c = (fun p => (p.1.1, p.2)) <$> roRun (countWith wt oa) c := by
    conv_lhs => rw [← fst_countWith wt oa]
    rw [roRun_map]
  rw [h, support_map]
  exact ⟨x, hx, rfl⟩

theorem roRun_preserves_fresh {P : Query → Prop} {α : Type} {oa : OracleComp HashSpec α}
    (hoa : OnlyQueries P oa) {q : Query} (hnot : ¬ P q) :
    ∀ (c : RCache), c q = none → ∀ x ∈ support (roRun oa c), x.2 q = none := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro c hc x hx
    rw [roRun_pure, support_pure, Set.mem_singleton_iff] at hx
    subst hx; exact hc
  | query_bind q0 k ih =>
    intro c hc x hx
    change x ∈ support (roRun (hQuery q0 >>= k) c) at hx
    rw [roRun_bind, support_bind] at hx
    simp only [Set.mem_iUnion, exists_prop] at hx
    obtain ⟨y, hy, hx'⟩ := hx
    rw [roRun_hQuery] at hy
    refine ih y.1 (hoa.2 y.1) y.2 ?_ x hx'
    rcases mem_support_ro q0 c y hy with ⟨_, h2⟩ | ⟨_, h2⟩
    · rw [h2]; exact hc
    · rw [h2, QueryCache.cacheQuery_of_ne]
      · exact hc
      · intro heq; subst heq; exact hnot hoa.1

attribute [local irreducible] OnlyQueries

theorem expectedValue_ro_fresh (q : Query) (c : RCache) (hq : c q = none)
    (g : BitVec 256 × RCache → ENNReal) :
    expectedValue ((HashSpec.randomOracle q).run c) g =
      expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (fun u => g (u, c.cacheQuery q u)) := by
  rw [randomOracle.run_eq, hq]
  simp only
  rw [ev_bind]
  simp

theorem ev_const_mul {γ : Type} (mx : ProbComp γ) (g : γ → ENNReal) (a : ENNReal) :
    expectedValue mx (fun x => a * g x) = a * expectedValue mx g := by
  simp only [mul_comm a]
  exact expectedValue_mul_const mx g a

/-- Exponential moment `E[z^(blocks spent)]` of `oa` under `randomOracle` starting at cache `c`. -/
noncomputable def V (z : ENNReal) {α : Type} (oa : OracleComp HashSpec α) (c : RCache) : ENNReal :=
  expectedValue (roRun (countBlocks oa) c) (fun x => z ^ x.1.2)

@[simp] theorem V_pure (z : ENNReal) {α : Type} (a : α) (c : RCache) :
    V z (pure a : OracleComp HashSpec α) c = 1 := by
  simp [V, countBlocks]

theorem V_bind_eq (z : ENNReal) {α β : Type} (oa : OracleComp HashSpec α)
    (f : α → OracleComp HashSpec β) (c : RCache) :
    V z (oa >>= f) c =
      expectedValue (roRun (countBlocks oa) c) (fun x => z ^ x.1.2 * V z (f x.1.1) x.2) := by
  unfold V countBlocks
  rw [countWith_bind, roRun_bind, ev_bind]
  congr 1; funext x
  rw [roRun_map, ev_map]
  simp only [pow_add]
  exact ev_const_mul _ _ _

theorem V_bind_le (z : ENNReal) {α β : Type} (oa : OracleComp HashSpec α)
    (f : α → OracleComp HashSpec β) (c : RCache) (b : ENNReal)
    (h : ∀ x ∈ support (roRun oa c), V z (f x.1) x.2 ≤ b) :
    V z (oa >>= f) c ≤ V z oa c * b := by
  rw [V_bind_eq]
  unfold V
  rw [← expectedValue_mul_const]
  refine expectedValue_mono_of_support fun x hx => ?_
  exact mul_le_mul' le_rfl (h (x.1.1, x.2) (mem_support_roRun_of_count _ oa c x hx))

theorem V_map (z : ENNReal) {α β : Type} (g : α → β) (oa : OracleComp HashSpec α) (c : RCache) :
    V z (g <$> oa) c = V z oa c := by
  rw [map_eq_bind_pure_comp, V_bind_eq, V]
  simp

theorem V_query (z : ENNReal) {α : Type} (q : Query) (f : BitVec 256 → OracleComp HashSpec α)
    (c : RCache) :
    V z (hQuery q >>= f) c =
      z ^ q.blocks * expectedValue ((HashSpec.randomOracle q).run c) (fun y => V z (f y.1) y.2) := by
  rw [V_bind_eq]
  unfold countBlocks
  rw [countWith_hQuery, roRun_map, ev_map, roRun_hQuery]
  exact ev_const_mul ((HashSpec.randomOracle q).run c) (fun y => V z (f y.1) y.2) (z ^ q.blocks)

theorem V_of_compBlocks_le (z : ENNReal) (hz : 1 ≤ z) {α : Type}
    (oa : OracleComp HashSpec α) (B : Nat) (hB : ∀ h : Hash, compBlocks h oa ≤ B)
    (c : RCache) : V z oa c ≤ z ^ B := by
  unfold V
  apply expectedValue_le_of_support
  intro x hx
  have hmem : ∃ cache', (x.1, cache') ∈ support ((simulateQ HashSpec.randomOracle (countBlocks oa)).run c) :=
    ⟨x.2, hx⟩
  obtain ⟨h, _, hh⟩ := (exists_agreesWithFn_evalWithAnswerFn_eq_iff_mem_support (countBlocks oa) c x.1).mpr hmem
  have hle : x.1.2 ≤ B := by
    rw [← hh, evalWithAnswerFn_countBlocks]
    exact hB h
  exact pow_le_pow_right₀ hz hle

/-! ### 3. Uniform answers -/

theorem card_bitVec_any (w : Nat) : Fintype.card (BitVec w) = 2 ^ w := Fintype.card_bitVec w

theorem ev_ite_le (P : BitVec 256 → Prop) [DecidablePred P] (x y : ENNReal)
    (g : BitVec 256 → ENNReal) (hg : ∀ u, g u ≤ if P u then x else y) :
    expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) g ≤
      Pr[P | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] * x +
        Pr[fun u => ¬ P u | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] * y := by
  calc expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) g
      ≤ expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256))
          (fun u => (if P u then 1 else 0) * x + (if ¬ P u then 1 else 0) * y) :=
        expectedValue_mono _ fun u => (hg u).trans (by by_cases h : P u <;> simp [h])
    _ = _ := by
        rw [expectedValue_add, expectedValue_mul_const, expectedValue_mul_const,
          expectedValue_ite_one, expectedValue_ite_one]

theorem probEvent_not_uniform (P : BitVec 256 → Prop) [DecidablePred P] :
    Pr[fun u => ¬ P u | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      1 - Pr[P | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
  have hc := probEvent_compl ($ᵗ BitVec 256 : ProbComp (BitVec 256)) P
  have hfail : Pr[⊥ | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = 0 := by simp
  rw [hfail, tsub_zero] at hc
  exact ENNReal.eq_sub_of_add_eq probEvent_ne_top ((add_comm _ _).trans hc)

/-! ### 4. Finite-Table Eager Sampling & Exact Function Counts -/

noncomputable def footprint {α : Type} (oa : OracleComp HashSpec α) : Finset Query := by
  classical
  exact OracleComp.construct (fun _ => ∅)
    (fun q _ tails => insert q (Finset.univ.biUnion tails)) oa

theorem footprint_head_mem {α : Type} (q : Query) (k : BitVec 256 → OracleComp HashSpec α) :
    q ∈ footprint (hQuery q >>= k) := by
  classical
  change q ∈ insert q (Finset.univ.biUnion fun v => footprint (k v))
  simp

theorem footprint_tail_sub {α : Type} (q : Query) (k : BitVec 256 → OracleComp HashSpec α)
    (u : BitVec 256) : footprint (k u) ⊆ footprint (hQuery q >>= k) := by
  classical
  change footprint (k u) ⊆ insert q (Finset.univ.biUnion fun v => footprint (k v))
  intro r hr
  simp only [Finset.mem_insert, Finset.mem_biUnion]
  exact Or.inr ⟨u, Finset.mem_univ _, hr⟩

noncomputable def extend (D : Finset Query) (c : RCache) (g : D → BitVec 256) : Hash :=
  fun r => (c r).getD (if h : r ∈ D then g ⟨r, h⟩ else 0)

theorem extend_update (D : Finset Query) (c : RCache) (g : D → BitVec 256)
    (q : Query) (hq : q ∈ D) (hc : c q = none) (v : BitVec 256) :
    extend D (c.cacheQuery q v) g = extend D c (Function.update g ⟨q, hq⟩ v) := by
  classical
  funext r
  by_cases e : q = r
  · subst r; simp [extend, QueryCache.cacheQuery, hc, hq]
  · by_cases hr : r ∈ D
    · have hn : (⟨r, hr⟩ : D) ≠ ⟨q, hq⟩ := fun he => e (congrArg Subtype.val he).symm
      simp [extend, QueryCache.cacheQuery, Function.update_of_ne (Ne.symm e), hr,
        Function.update_of_ne hn]
    · simp [extend, QueryCache.cacheQuery, Function.update_of_ne (Ne.symm e), hr]

@[instance_reducible]
noncomputable def tableSampler (D : Finset Query) : SampleableType (D → BitVec 256) := by
  classical exact inferInstance

noncomputable def tableDraw (D : Finset Query) : ProbComp (D → BitVec 256) :=
  @uniformSample _ (tableSampler D)

theorem absorb {D : Type} [Fintype D] [DecidableEq D] [SampleableType (D → BitVec 256)]
    {α : Type} (q : D) (f : (D → BitVec 256) → ProbComp α) :
    𝒮[do let v ← $ᵗ BitVec 256; let g ← $ᵗ (D → BitVec 256); f (Function.update g q v)] =
      𝒮[($ᵗ (D → BitVec 256)) >>= f] := by
  have h := evalSPMF_uniformSample_bind_update (R := BitVec 256) q
  have he := congrArg (fun m => m >>= fun t => 𝒮[f t]) h
  simpa only [evalSPMF_bind, evalSPMF_pure, bind_assoc, pure_bind] using he

attribute [local irreducible] footprint tableDraw extend

theorem hashEager {α : Type} (oa : OracleComp HashSpec α) (D : Finset Query)
    (hsub : footprint oa ⊆ D) (c : RCache) :
    𝒮[(simulateQ HashSpec.randomOracle oa).run' c] =
      𝒮[do let g ← tableDraw D; pure (evalWithAnswerFn (extend D c g) oa)] := by
  classical
  let _ : DecidableEq α := Classical.decEq α
  induction oa using OracleComp.inductionOn generalizing c with
  | pure a =>
    apply evalSPMF_ext; intro y; simp [simulateQ_pure, tableDraw]
  | query_bind q k ih =>
    have hq : q ∈ D := hsub (footprint_head_mem q k)
    have htail : ∀ u, footprint (k u) ⊆ D := fun u => (footprint_tail_sub q k u).trans hsub
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, map_bind]
    change 𝒮[(HashSpec.randomOracle q).run c >>= fun u =>
      (simulateQ HashSpec.randomOracle (k u.1)).run' u.2] = _
    rw [randomOracle.run_eq]
    have heval : ∀ g : D → BitVec 256,
        evalWithAnswerFn (extend D c g) (liftM (HashSpec.query q) >>= k) =
          evalWithAnswerFn (extend D c g) (k (extend D c g q)) := by
      intro g; rw [evalWithAnswerFn_bind]; rfl
    simp_rw [heval]
    cases hc : c q with
    | some v =>
      simp only [pure_bind]
      have hv : ∀ g : D → BitVec 256, extend D c g q = v := by intro g; unfold extend; simp [hc]
      simp_rw [hv]
      exact ih v (htail v) c
    | none =>
      simp only [bind_assoc, pure_bind]
      let f : (D → BitVec 256) → ProbComp α :=
        fun g => pure (evalWithAnswerFn (extend D c g) (k (extend D c g q)))
      trans 𝒮[do let v ← $ᵗ BitVec 256; let g ← tableDraw D; f (Function.update g ⟨q, hq⟩ v)]
      · apply evalSPMF_bind_congr' _
        intro v
        rw [ih v (htail v) (c.cacheQuery q v)]
        apply evalSPMF_bind_congr' _
        intro g
        have hval : extend D c (Function.update g ⟨q, hq⟩ v) q = v := by unfold extend; simp [hc, hq]
        simp only [f, hval, extend_update D c g q hq hc v]
      · let _ : SampleableType (D → BitVec 256) := tableSampler D
        unfold tableDraw
        exact @absorb D _ _ (tableSampler D) α ⟨q, hq⟩ f

theorem withRandomOracle_ext {α : Type} (p q : OracleComp HashSpec α)
    (heq : ∀ h : Hash, evalWithAnswerFn h p = evalWithAnswerFn h q) :
    𝒮[withRandomOracle p] = 𝒮[withRandomOracle q] := by
  classical
  let D := footprint p ∪ footprint q
  unfold withRandomOracle
  rw [hashEager p D Finset.subset_union_left, hashEager q D Finset.subset_union_right]
  exact evalSPMF_bind_congr' _ fun g => by simp [heq]

theorem expectedValue_withRandomOracle_congr {α : Type} (p q : OracleComp HashSpec α)
    (heq : ∀ h : Hash, evalWithAnswerFn h p = evalWithAnswerFn h q) (g : α → ENNReal) :
    expectedValue (withRandomOracle p) g = expectedValue (withRandomOracle q) g := by
  apply ev_congr; intro x
  rw [probOutput_def, probOutput_def, withRandomOracle_ext p q heq]
/-- A random-oracle run is a run on a uniform table over any finite query set `D` that holds its queries. -/
theorem probEvent_eager {α : Type} (p : OracleComp HashSpec α) (P : α → Prop) (D : Finset Query) (hD : footprint p ⊆ D) :
    Pr[P | withRandomOracle p] = Pr[fun g => P (evalWithAnswerFn (extend D ∅ g) p) | tableDraw D] := by
  have h1 : Pr[P | withRandomOracle p] = Pr[P | (fun g => evalWithAnswerFn (extend D ∅ g) p) <$> tableDraw D] :=
    probEvent_congr' (fun _ _ => Iff.rfl) ((hashEager p D hD ∅).trans (by rw [map_eq_bind_pure_comp]; rfl))
  rw [h1, probEvent_map]; rfl

/-- Compare events of two programs oracle by oracle. -/
theorem withRandomOracle_event_le {α β : Type} (p : OracleComp HashSpec α) (q : OracleComp HashSpec β)
    (P : α → Prop) (Q : β → Prop) (hPQ : ∀ h : Hash, P (evalWithAnswerFn h p) → Q (evalWithAnswerFn h q)) :
    Pr[P | withRandomOracle p] ≤ Pr[Q | withRandomOracle q] := by
  classical
  rw [probEvent_eager p P (footprint p ∪ footprint q) Finset.subset_union_left,
    probEvent_eager q Q (footprint p ∪ footprint q) Finset.subset_union_right]
  exact probEvent_mono fun g _ => hPQ _

theorem card_fun_forall {α : Type} [Fintype α] [DecidableEq α]
    (S : Finset α) (Bad : BitVec 256 → Prop) [DecidablePred Bad] :
    Fintype.card {g : α → BitVec 256 // ∀ x ∈ S, Bad (g x)} =
      (Fintype.card {u : BitVec 256 // Bad u}) ^ S.card * (2 ^ 256) ^ (Fintype.card α - S.card) := by
  let e : {g : α → BitVec 256 // ∀ x ∈ S, Bad (g x)} ≃
      ({x : α // x ∈ S} → {u : BitVec 256 // Bad u}) × ({x : α // x ∉ S} → BitVec 256) := {
    toFun := fun ⟨g, hg⟩ => (fun ⟨x, hx⟩ => ⟨g x, hg x hx⟩, fun ⟨x, _⟩ => g x)
    invFun := fun ⟨f1, f2⟩ =>
      ⟨fun x => if h : x ∈ S then (f1 ⟨x, h⟩).1 else f2 ⟨x, h⟩,
       fun x hx => by simp only [hx, ↓reduceDIte]; exact (f1 ⟨x, hx⟩).2⟩
    left_inv := fun ⟨g, _⟩ => by
      apply Subtype.ext; funext x; by_cases hx : x ∈ S <;> simp [hx]
    right_inv := fun ⟨f1, f2⟩ => by
      apply Prod.ext
      · funext ⟨x, hx⟩; apply Subtype.ext; simp [hx]
      · funext ⟨x, hx⟩; simp [hx]
  }
  have h1 : Fintype.card {x : α // x ∈ S} = S.card := Fintype.card_coe S
  have h2 : Fintype.card {x : α // x ∉ S} = Fintype.card α - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    card_bitVec_any, h1, h2]

theorem ratio_fun_forall {α : Type} [Fintype α] [DecidableEq α]
    (S : Finset α) (Bad : BitVec 256 → Prop) [DecidablePred Bad] :
    (Fintype.card {g : α → BitVec 256 // ∀ x ∈ S, Bad (g x)} : ENNReal) /
        (Fintype.card (α → BitVec 256) : ENNReal) =
      ((Fintype.card {u : BitVec 256 // Bad u} : ENNReal) / 2 ^ 256) ^ S.card := by
  rw [card_fun_forall, Fintype.card_fun, card_bitVec_any]
  have hle : S.card ≤ Fintype.card α := Finset.card_le_univ S
  have hsplit : (2 ^ 256) ^ Fintype.card α =
      (2 ^ 256) ^ S.card * (2 ^ 256) ^ (Fintype.card α - S.card) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  rw [hsplit]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [ENNReal.mul_div_mul_right _ _
    (ENNReal.pow_ne_zero (ENNReal.pow_ne_zero (by norm_num) _) _)
    (ENNReal.pow_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)),
    ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_pow, ENNReal.inv_pow]

/-! ### 5. Sign Moment Base `zSign = 2^(16 / BUDGET_SIGN)` & Rational Power Bounds -/

noncomputable def zSign : ENNReal :=
  (2 : ENNReal) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) / BUDGET_SIGN)

theorem one_le_zSign : 1 ≤ zSign := by
  unfold zSign
  calc (1 : ENNReal) = (2 : ENNReal) ^ (0 : ℝ) := by simp
    _ ≤ (2 : ENNReal) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) / BUDGET_SIGN) :=
        ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
          (by unfold COMPRESSION_TAIL_PARAMETER BUDGET_SIGN; positivity)

theorem zSign_eq_ofReal : zSign = ENNReal.ofReal ((2 : ℝ) ^ ((16 : ℝ) / BUDGET_SIGN)) := by
  unfold zSign COMPRESSION_TAIL_PARAMETER
  rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
  simp

theorem zSign_pow_le (n ip fa : Nat) (sn sd : Nat) (hsd : 0 < sd)
    (hexp : 16 * n * 1024 ≤ (1024 * ip + fa) * BUDGET_SIGN)
    (hroot : 2 ^ fa * sd ^ 1024 ≤ sn ^ 1024) :
    zSign ^ n ≤ ENNReal.ofReal (((sn : ℝ) / (sd : ℝ)) * 2 ^ ip) := by
  have hsdR : (0 : ℝ) < sd := by exact_mod_cast hsd
  have hs0 : (0 : ℝ) ≤ (sn : ℝ) / (sd : ℝ) := by positivity
  have h1 : zSign ^ n = ENNReal.ofReal ((2 : ℝ) ^ ((16 : ℝ) / BUDGET_SIGN * n)) := by
    rw [zSign_eq_ofReal, ← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
  rw [h1]
  apply ENNReal.ofReal_le_ofReal
  have hrootR : (2 : ℝ) ^ fa ≤ ((sn : ℝ) / (sd : ℝ)) ^ 1024 := by
    rw [div_pow, le_div_iff₀ (pow_pos hsdR 1024)]
    exact_mod_cast hroot
  have hfrac : (2 : ℝ) ^ ((fa : ℝ) / 1024) ≤ (sn : ℝ) / (sd : ℝ) := by
    have hx : 0 ≤ (2 : ℝ) ^ ((fa : ℝ) / 1024) := by positivity
    rw [← pow_le_pow_iff_left₀ hx hs0 (by norm_num : (1024 : ℕ) ≠ 0),
      ← Real.rpow_natCast ((2 : ℝ) ^ ((fa : ℝ) / 1024)) 1024, ← Real.rpow_mul (by norm_num),
      show (fa : ℝ) / 1024 * ((1024 : ℕ) : ℝ) = (fa : ℝ) by push_cast; ring, Real.rpow_natCast]
    exact hrootR
  calc (2 : ℝ) ^ ((16 : ℝ) / BUDGET_SIGN * n) ≤ (2 : ℝ) ^ ((ip : ℝ) + (fa : ℝ) / 1024) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hc : ((16 * n * 1024 : ℕ) : ℝ) ≤ (((1024 * ip + fa) * BUDGET_SIGN : ℕ) : ℝ) := by
          exact_mod_cast hexp
        unfold BUDGET_SIGN at hc ⊢
        push_cast at hc ⊢
        rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
        linarith
    _ = (2 : ℝ) ^ ip * (2 : ℝ) ^ ((fa : ℝ) / 1024) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ ip * ((sn : ℝ) / (sd : ℝ)) := mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = ((sn : ℝ) / (sd : ℝ)) * 2 ^ ip := mul_comm _ _

end ShrincsGolfCandidate.S2795.Budgets
