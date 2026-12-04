import ShrincsGolfCandidate.Wct5.Scheme
import ShrincsGolfCandidate.Wct5.Machine.Images
import ShrincsGolfCandidate.Wct5.GridBudgets

/-!
# WCT5-H42 Completeness and Compression-Budget Certificates

Proves `submission.Completeness` (failure probability `≤ 2^-128` over all `2^256` messages)
and `submission.CompressionBudgets` (`E[2^(16 * N_P / B_P)] ≤ 2^16` for `.keygen` and `.sign`)
directly against `ShrincsGolf`, parameterized only by the RV64IM refinement hypotheses
`OutputRefines` and `CompRefines`.
-/

namespace ShrincsGolfCandidate.Wct5.Budgets

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Wct5
open ShrincsGolfCandidate.Wct5.Wire
open ShrincsGolfCandidate.Wct5.Codebook
open ShrincsGolfCandidate.Wct5.Scheme
open ShrincsGolfCandidate.Wct5.Machine.Images (submission)
open scoped BigOperators ENNReal

set_option maxHeartbeats 800000

section ExpectedValueHelpers
variable {α β : Type}

@[simp] private theorem expectedValue_pure (x : α) (g : α → ENNReal) :
    expectedValue (pure x : ProbComp α) g = g x := by
  let _ : DecidableEq α := Classical.decEq α
  simp [expectedValue_def]

private theorem expectedValue_bind (mx : ProbComp α) (my : α → ProbComp β) (g : β → ENNReal) :
    expectedValue (mx >>= my) g = expectedValue mx fun x => expectedValue (my x) g := by
  simp only [expectedValue_def, probOutput_bind_eq_tsum, ← ENNReal.tsum_mul_right,
    ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm

@[simp] private theorem expectedValue_map (mx : ProbComp α) (f : α → β) (g : β → ENNReal) :
    expectedValue (f <$> mx) g = expectedValue mx fun x => g (f x) := by
  simp only [map_eq_bind_pure_comp, expectedValue_bind, Function.comp_apply, expectedValue_pure]

private theorem expectedValue_congr {mx my : ProbComp α} (h : ∀ x, Pr[= x | mx] = Pr[= x | my])
    (g : α → ENNReal) : expectedValue mx g = expectedValue my g :=
  tsum_congr fun x => by rw [h x]

end ExpectedValueHelpers

/-! ### 1. Machine Refinement Contracts -/

/-- The compiled RV64IM images return the same `Option` outputs as `idealProgram` on every oracle. -/
def OutputRefines : Prop :=
  ∀ (h : Hash) (p : Program) (input : Input submission.sizes p),
    (evalWithAnswerFn h (submission.run p input)).output =
      evalWithAnswerFn h (idealProgram p input)

/-- The compiled RV64IM images spend the exact same compression blocks as `idealProgram`. -/
def CompRefines : Prop :=
  ∀ (h : Hash) (p : Program) (input : Input submission.sizes p),
    (evalWithAnswerFn h (submission.run p input)).compressions =
      compBlocks h (idealProgram p input)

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
  rw [expectedValue_bind]
  simp

private theorem ev_const_mul {γ : Type} (mx : ProbComp γ) (g : γ → ENNReal) (a : ENNReal) :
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
  rw [countWith_bind, roRun_bind, expectedValue_bind]
  congr 1; funext x
  rw [roRun_map, expectedValue_map]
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
  rw [countWith_hQuery, roRun_map, expectedValue_map, roRun_hQuery]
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

/-! ### 3. `failMass`, `probEvent_searchLoop`, and `V_searchLoop` -/

private instance decidableEqNone {β : Type} (o : Option β) : Decidable (o = none) :=
  match o with
  | none => isTrue rfl
  | some _ => isFalse (by simp)

/-- Probability that a uniform 256-bit oracle output fails `decode`. -/
noncomputable def failMass {β : Type} (decode : BitVec 256 → Option β) : ENNReal :=
  ((Finset.univ.filter fun u : BitVec 256 => decode u = none).card : ENNReal) / 2 ^ 256

theorem failMass_eq_card_subtype {β : Type} (decode : BitVec 256 → Option β)
    [inst : Fintype {u : BitVec 256 // decode u = none}] :
    failMass decode = (@Fintype.card _ inst : ENNReal) / 2 ^ 256 := by
  have h : (Finset.univ.filter fun u : BitVec 256 => decode u = none).card =
      @Fintype.card _ inst := by
    rw [← Fintype.card_subtype]
    try exact Fintype.card_congr (Equiv.refl _)
  unfold failMass
  rw [h]

theorem failMass_eq_probEvent {β : Type} (decode : BitVec 256 → Option β) :
    failMass decode =
      Pr[fun u : BitVec 256 => decode u = none | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
  rw [probEvent_uniformSample, card_bitVec_any, failMass, Nat.cast_pow, Nat.cast_ofNat]

private theorem card_decode_none_add_some {β : Type} (decode : BitVec 256 → Option β) :
    Fintype.card {u : BitVec 256 // decode u = none} +
      Fintype.card {u : BitVec 256 // (decode u).isSome = true} = 2 ^ 256 := by
  let e : BitVec 256 ≃ {u : BitVec 256 // decode u = none} ⊕
      {u : BitVec 256 // (decode u).isSome = true} := {
    toFun := fun u =>
      if h : decode u = none then Sum.inl ⟨u, h⟩
      else Sum.inr ⟨u, Option.isSome_iff_ne_none.mpr h⟩
    invFun := fun s => match s with | Sum.inl x => x.1 | Sum.inr x => x.1
    left_inv := fun u => by dsimp only; split_ifs <;> rfl
    right_inv := fun s => by
      cases s with
      | inl x => simp [x.2]
      | inr x =>
        have hne : decode x.1 ≠ none := Option.isSome_iff_ne_none.mp x.2
        simp [hne]
  }
  have hcard := Fintype.card_congr e
  rw [card_bitVec_any, Fintype.card_sum] at hcard
  exact hcard.symm

theorem failMass_decodeHMsg :
    failMass decodeHMsg = ((2 ^ 99 - WCT_M ^ 5 : Nat) : ENNReal) / 2 ^ 99 := by
  have hcard : Fintype.card {u : BitVec 256 // decodeHMsg u = none} =
      (2 ^ 99 - WCT_M ^ 5) * 2 ^ 157 := by
    have hadd := card_decode_none_add_some decodeHMsg
    have hsome : Fintype.card {u : BitVec 256 // (decodeHMsg u).isSome = true} =
        2 ^ 157 * WCT_M ^ 5 := by
      have h0 := card_decodeHMsg_some
      rw [← Fintype.card_subtype] at h0
      exact (Fintype.card_congr (Equiv.refl _)).trans h0
    rw [hsome] at hadd
    have hle : WCT_M ^ 5 ≤ 2 ^ 99 := by unfold WCT_M; norm_num
    have hmul : (2 ^ 99 - WCT_M ^ 5) * 2 ^ 157 + 2 ^ 157 * WCT_M ^ 5 = 2 ^ 256 := by
      rw [Nat.mul_comm (2 ^ 157) (WCT_M ^ 5), ← Nat.add_mul, Nat.sub_add_cancel hle, ← pow_add]
    exact Nat.add_right_cancel (hadd.trans hmul.symm)
  rw [failMass_eq_card_subtype, hcard, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (2 : ENNReal) ^ 256 = (2 : ENNReal) ^ 99 * (2 : ENNReal) ^ 157 := by
    rw [← pow_add]
  rw [h2, ENNReal.mul_div_mul_right _ _ (ENNReal.pow_ne_zero (by norm_num) _)
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]

theorem failMass_decodeWots :
    failMass decodeWots = ((2 ^ 128 - N_HT : Nat) : ENNReal) / 2 ^ 128 := by
  have hcard : Fintype.card {u : BitVec 256 // decodeWots u = none} =
      (2 ^ 128 - N_HT) * 2 ^ 128 := by
    have hadd := card_decode_none_add_some decodeWots
    have hsome : Fintype.card {u : BitVec 256 // (decodeWots u).isSome = true} =
        N_HT * 2 ^ 128 := by
      have h0 := card_decodeWots_some
      rw [← Fintype.card_subtype] at h0
      exact (Fintype.card_congr (Equiv.refl _)).trans h0
    rw [hsome] at hadd
    have hle : N_HT ≤ 2 ^ 128 := by unfold N_HT; norm_num
    have hmul : (2 ^ 128 - N_HT) * 2 ^ 128 + N_HT * 2 ^ 128 = 2 ^ 256 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hle, ← pow_add]
    exact Nat.add_right_cancel (hadd.trans hmul.symm)
  rw [failMass_eq_card_subtype, hcard, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (2 : ENNReal) ^ 256 = (2 : ENNReal) ^ 128 * (2 : ENNReal) ^ 128 := by
    rw [← pow_add]
  rw [h2, ENNReal.mul_div_mul_right _ _ (ENNReal.pow_ne_zero (by norm_num) _)
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]

private theorem fresh_run (input : Query) (cache : RCache) (hfresh : cache input = none)
    {δ : Type} (next : BitVec 256 × RCache → ProbComp δ) (p : δ → Prop) :
    Pr[p | (HashSpec.randomOracle input).run cache >>= next] =
      ∑' u : BitVec 256, ((2 : ENNReal) ^ 256)⁻¹ *
        Pr[p | next (u, cache.cacheQuery input u)] := by
  rw [randomOracle.run_eq, hfresh]
  simp only [bind_assoc, pure_bind]
  rw [probEvent_bind_eq_tsum]
  refine tsum_congr fun u => ?_
  rw [probOutput_uniformSample, card_bitVec_any, Nat.cast_pow, Nat.cast_ofNat]

theorem probEvent_searchLoop {β : Type} (inputs : Nat → Query) (decode : BitVec 256 → Option β)
    (bound : Nat) (hinj : ∀ s s', s < bound → s' < bound → inputs s = inputs s' → s = s') :
    ∀ (fuel ctr0 : Nat), ctr0 + fuel ≤ bound → ∀ cache : RCache,
      (∀ s, ctr0 ≤ s → s < bound → cache (inputs s) = none) →
      Pr[fun r => r.1 = none |
        (simulateQ HashSpec.randomOracle (searchLoop inputs decode fuel ctr0)).run cache] ≤
        failMass decode ^ fuel := by
  intro fuel
  induction fuel with
  | zero => intro ctr0 _ cache _; simp [searchLoop]
  | succ fuel ih =>
    intro ctr0 hbound cache hfresh
    rw [searchLoop]
    simp only [hQuery, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [fresh_run (inputs ctr0) cache (hfresh ctr0 le_rfl (by omega))]
    have hterm : ∀ u : BitVec 256,
        Pr[fun r => r.1 = none | (simulateQ HashSpec.randomOracle
            (match decode u with
              | some v => pure (some (ctr0, v))
              | none => searchLoop inputs decode fuel (ctr0 + 1))).run
            (cache.cacheQuery (inputs ctr0) u)] ≤
          (if decode u = none then failMass decode ^ fuel else 0) := by
      intro u
      cases hu : decode u with
      | some v => simp
      | none =>
        simp only [if_true]
        refine ih (ctr0 + 1) (by omega) _ fun s hs hsb => ?_
        have hne : inputs s ≠ inputs ctr0 := fun hcon => by
          have := hinj s ctr0 hsb (by omega) hcon
          omega
        exact (QueryCache.cacheQuery_of_ne cache u hne).trans (hfresh s (by omega) hsb)
    refine le_trans (ENNReal.tsum_le_tsum fun u => mul_le_mul_right (hterm u) _) ?_
    rw [tsum_fintype, Finset.sum_congr rfl (fun u _ => by rw [mul_ite, mul_zero]),
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      pow_succ', failMass, div_eq_mul_inv, ← mul_assoc]
    have hcard : (Finset.univ.filter (fun u : BitVec 256 => decode u = none)).card =
        (Finset.univ.filter (fun u : BitVec 256 => decode u = none)).card := rfl
    ring_nf; rfl

private theorem ev_ite_le (P : BitVec 256 → Prop) [DecidablePred P] (x y : ENNReal)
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

private theorem probEvent_not_uniform (P : BitVec 256 → Prop) [DecidablePred P] :
    Pr[fun u => ¬ P u | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      1 - Pr[P | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
  have hc := probEvent_compl ($ᵗ BitVec 256 : ProbComp (BitVec 256)) P
  have hfail : Pr[⊥ | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = 0 := by simp
  rw [hfail, tsub_zero] at hc
  exact ENNReal.eq_sub_of_add_eq probEvent_ne_top ((add_comm _ _).trans hc)

theorem V_searchLoop {β : Type} (z b : ENNReal) (blk : Nat) (_hz : 1 ≤ z) (hb : 1 ≤ b)
    (inputs : Nat → Query) (decode : BitVec 256 → Option β) (bound : Nat)
    (hblk : ∀ c, c < bound → (inputs c).blocks = blk)
    (hinj : ∀ s s', s < bound → s' < bound → inputs s = inputs s' → s = s')
    (hstep : z ^ blk * (failMass decode * b + (1 - failMass decode)) ≤ b) :
    ∀ (fuel ctr0 : Nat), ctr0 + fuel ≤ bound → ∀ cache : RCache,
      (∀ s, ctr0 ≤ s → s < bound → cache (inputs s) = none) →
      V z (searchLoop inputs decode fuel ctr0) cache ≤ b := by
  intro fuel
  induction fuel with
  | zero => intro ctr0 _ cache _; simp [searchLoop, hb]
  | succ fuel ih =>
    intro ctr0 hbound cache hfresh
    unfold searchLoop
    rw [V_query, hblk ctr0 (by omega), expectedValue_ro_fresh _ _ (hfresh ctr0 le_rfl (by omega))]
    refine le_trans (mul_le_mul' le_rfl (ev_ite_le (fun u => decode u = none) b 1 _ fun u => ?_)) ?_
    · dsimp only
      cases hd : decode u with
      | some v => simp
      | none =>
        simp only [if_true]
        refine ih (ctr0 + 1) (by omega) _ fun s hs hsb => ?_
        rw [QueryCache.cacheQuery_of_ne]
        · exact hfresh s (by omega) hsb
        · intro heq; have := hinj s ctr0 hsb (by omega) heq; omega
    · rw [probEvent_not_uniform, ← failMass_eq_probEvent, mul_one]
      exact hstep

/-! ### 4. Finite-Table Eager Sampling for `OracleComp HashSpec` -/

/-- All hash queries reachable along any branch of a finite `OracleComp HashSpec` program. -/
noncomputable def footprint {α : Type} (oa : OracleComp HashSpec α) : Finset Query := by
  classical
  exact OracleComp.construct (fun _ => ∅)
    (fun q _ tails => insert q (Finset.univ.biUnion tails)) oa

private theorem footprint_head_mem {α : Type} (q : Query) (k : BitVec 256 → OracleComp HashSpec α) :
    q ∈ footprint (hQuery q >>= k) := by
  classical
  change q ∈ insert q (Finset.univ.biUnion fun v => footprint (k v))
  simp

private theorem footprint_tail_sub {α : Type} (q : Query) (k : BitVec 256 → OracleComp HashSpec α)
    (u : BitVec 256) : footprint (k u) ⊆ footprint (hQuery q >>= k) := by
  classical
  change footprint (k u) ⊆ insert q (Finset.univ.biUnion fun v => footprint (k v))
  intro r hr
  simp only [Finset.mem_insert, Finset.mem_biUnion]
  exact Or.inr ⟨u, Finset.mem_univ _, hr⟩

/-- Extend a cache `c` and a finite eager table `g : D → BitVec 256` to a total `Hash`. -/
noncomputable def extend (D : Finset Query) (c : RCache) (g : D → BitVec 256) : Hash :=
  fun r => (c r).getD (if h : r ∈ D then g ⟨r, h⟩ else 0)

private theorem extend_update (D : Finset Query) (c : RCache) (g : D → BitVec 256)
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

@[instance_reducible]
private noncomputable def tableSampler (D : Finset Query) : SampleableType (D → BitVec 256) := by
  classical exact inferInstance

private noncomputable def tableDraw (D : Finset Query) : ProbComp (D → BitVec 256) :=
  @uniformSample _ (tableSampler D)

private theorem absorb {D : Type} [Fintype D] [DecidableEq D] [SampleableType (D → BitVec 256)]
    {α : Type} (q : D) (f : (D → BitVec 256) → ProbComp α) :
    𝒮[do let v ← $ᵗ BitVec 256; let g ← $ᵗ (D → BitVec 256); f (Function.update g q v)] =
      𝒮[($ᵗ (D → BitVec 256)) >>= f] := by
  have h := evalSPMF_uniformSample_bind_update (R := BitVec 256) q
  have he := congrArg (fun m => m >>= fun t => 𝒮[f t]) h
  simpa only [evalSPMF_bind, evalSPMF_pure, bind_assoc, pure_bind] using he

attribute [local irreducible] footprint tableDraw extend

/-- Running `oa` under the lazy random oracle equals sampling a uniform table on any finite
superset `D` of `footprint oa` and evaluating `oa` deterministically. -/
theorem hashEager {α : Type} (oa : OracleComp HashSpec α) (D : Finset Query)
    (hsub : footprint oa ⊆ D) (c : RCache) :
    𝒮[(simulateQ HashSpec.randomOracle oa).run' c] =
      𝒮[do let g ← tableDraw D; pure (evalWithAnswerFn (extend D c g) oa)] := by
  classical
  let _ : DecidableEq α := Classical.decEq α
  induction oa using OracleComp.inductionOn generalizing c with
  | pure a =>
    apply evalSPMF_ext; intro y
    simp [simulateQ_pure, tableDraw]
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
      have hv : ∀ g : D → BitVec 256, extend D c g q = v := by
        intro g; unfold extend; simp [hc]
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
        have hval : extend D c (Function.update g ⟨q, hq⟩ v) q = v := by
          unfold extend; simp [hc, hq]
        simp only [f, hval, extend_update D c g q hq hc v]
      · let _ : SampleableType (D → BitVec 256) := tableSampler D
        unfold tableDraw
        exact @absorb D _ _ (tableSampler D) α ⟨q, hq⟩ f

/-- Fixed-hash pointwise equality transfers to equality of output laws under `withRandomOracle`. -/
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
  apply expectedValue_congr
  intro x
  rw [probOutput_def, probOutput_def, withRandomOracle_ext p q heq]

/-! ### 5. Elementary Numerical Bounds (Pure `norm_num` + Bernoulli) -/

/-- Bernoulli lower bound `(1 + u)^n ≥ 1 + n * u` specialized to `ℝ` with `0 ≤ u`. -/
private theorem real_bernoulli (u : ℝ) (hu : 0 ≤ u) (n : Nat) :
    1 + (n : ℝ) * u ≤ (1 + u) ^ n :=
  one_add_mul_le_pow (by linarith) n

/-- Upper bound `((A - B) / A)^N ≤ (1/2)^K` whenever `m * B * 256 ≥ A - B` and `178 * m * K ≤ N`. -/
private theorem pow_one_sub_le_half_pow {A B : ℝ} (hB : 0 < B) (hAB : B < A)
    {m K N : Nat} (hm : A - B ≤ 256 * (m : ℝ) * B) (hN : 178 * m * K ≤ N) :
    ((A - B) / A) ^ N ≤ ((1 : ℝ) / 2) ^ K := by
  have hApos : 0 < A := lt_trans hB hAB
  have hABpos : 0 < A - B := sub_pos.mpr hAB
  have hrat_pos : 0 ≤ (A - B) / A := div_nonneg (le_of_lt hABpos) (le_of_lt hApos)
  have hrat_le1 : (A - B) / A ≤ 1 := (div_le_one hApos).mpr (by linarith)
  -- Step 1: (A / (A - B))^m = (1 + B/(A - B))^m ≥ 1 + m * B / (A - B) ≥ 257/256
  have hstep1 : (257 : ℝ) / 256 ≤ (A / (A - B)) ^ m := by
    have heq : A / (A - B) = 1 + B / (A - B) := by field_simp; ring
    rw [heq]
    have hbern := real_bernoulli (B / (A - B)) (div_nonneg (le_of_lt hB) (le_of_lt hABpos)) m
    have h18 : (1 : ℝ) / 256 ≤ (m : ℝ) * (B / (A - B)) := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by norm_num) hABpos]
      linarith
    linarith
  -- Step 2: (A / (A - B))^(178 * m) ≥ (257/256)^178 ≥ 2
  have hstep2 : (2 : ℝ) ≤ (A / (A - B)) ^ (178 * m) := by
    rw [mul_comm 178 m, pow_mul]
    have h98 : (2 : ℝ) ≤ ((257 : ℝ) / 256) ^ 178 := by norm_num
    exact le_trans h98 (pow_le_pow_left₀ (by norm_num) hstep1 178)
  -- Step 3: ((A - B) / A)^(178 * m) ≤ 1/2
  have hstep3 : ((A - B) / A) ^ (178 * m) ≤ (1 : ℝ) / 2 := by
    have hinv : ((A - B) / A) ^ (178 * m) = ((A / (A - B)) ^ (178 * m))⁻¹ := by
      rw [← inv_pow, inv_div]
    rw [hinv, one_div]
    exact inv_anti₀ (by norm_num) hstep2
  -- Step 4: raise to K and use monotonicity in exponent N ≥ 178 * m * K
  calc ((A - B) / A) ^ N
      ≤ ((A - B) / A) ^ (178 * m * K) := pow_le_pow_of_le_one hrat_pos hrat_le1 hN
    _ = (((A - B) / A) ^ (178 * m)) ^ K := by rw [pow_mul]
    _ ≤ ((1 : ℝ) / 2) ^ K := pow_le_pow_left₀ (pow_nonneg hrat_pos _) hstep3 K

private theorem fts_fail_bound :
    ((2 : ENNReal) ^ 256) * failMass decodeHMsg ^ M_FTS ≤ (1 : ENNReal) / 2 ^ 129 := by
  have hr : ((2 : ℝ) ^ 256) * ((((2 ^ 99 - WCT_M ^ 5 : Nat) : ℝ) / 2 ^ 99) ^ M_FTS) ≤
      (1 : ℝ) / 2 ^ 129 := by
    have hcast : (((2 ^ 99 - WCT_M ^ 5 : Nat) : ℝ)) = (2 : ℝ) ^ 99 - ((WCT_M : ℝ) ^ 5) := by
      rw [Nat.cast_sub (by unfold WCT_M; norm_num)]
      norm_num
    rw [hcast]
    have hpow : (((2 : ℝ) ^ 99 - (WCT_M : ℝ) ^ 5) / (2 : ℝ) ^ 99) ^ M_FTS ≤ ((1 : ℝ) / 2) ^ 385 :=
      pow_one_sub_le_half_pow (A := (2 : ℝ) ^ 99) (B := (WCT_M : ℝ) ^ 5)
        (m := 665) (K := 385) (N := M_FTS)
        (by unfold WCT_M; norm_num) (by unfold WCT_M; norm_num)
        (by unfold WCT_M; norm_num) (by unfold M_FTS; norm_num)
    have h2 : ((2 : ℝ) ^ 256) * ((1 : ℝ) / 2) ^ 385 = (1 : ℝ) / 2 ^ 129 := by
      rw [one_div, inv_pow, show (385 : Nat) = 256 + 129 by norm_num, pow_add]
      field_simp
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := h2
  have hof := ENNReal.ofReal_le_ofReal hr
  rw [failMass_decodeHMsg]
  have hlhs : ENNReal.ofReal (((2 : ℝ) ^ 256) * ((((2 ^ 99 - WCT_M ^ 5 : Nat) : ℝ) / 2 ^ 99) ^ M_FTS)) =
      ((2 : ENNReal) ^ 256) * (((2 ^ 99 - WCT_M ^ 5 : Nat) : ENNReal) / 2 ^ 99) ^ M_FTS := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have hrhs : ENNReal.ofReal ((1 : ℝ) / 2 ^ 129) = (1 : ENNReal) / 2 ^ 129 := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  rwa [hlhs, hrhs] at hof

private theorem ht_fail_bound :
    ((2 : ENNReal) ^ 43) * failMass decodeWots ^ M_WOTS ≤ (1 : ENNReal) / 2 ^ 129 := by
  have hr : ((2 : ℝ) ^ 43) * ((((2 ^ 128 - N_HT : Nat) : ℝ) / 2 ^ 128) ^ M_WOTS) ≤
      (1 : ℝ) / 2 ^ 129 := by
    have hcast : (((2 ^ 128 - N_HT : Nat) : ℝ)) = (2 : ℝ) ^ 128 - (N_HT : ℝ) := by
      rw [Nat.cast_sub (by unfold N_HT; norm_num)]
      norm_num
    rw [hcast]
    have hpow : (((2 : ℝ) ^ 128 - (N_HT : ℝ)) / (2 : ℝ) ^ 128) ^ M_WOTS ≤ ((1 : ℝ) / 2) ^ 172 :=
      pow_one_sub_le_half_pow (A := (2 : ℝ) ^ 128) (B := (N_HT : ℝ))
        (m := 186) (K := 172) (N := M_WOTS)
        (by unfold N_HT; norm_num) (by unfold N_HT; norm_num)
        (by unfold N_HT; norm_num) (by unfold M_WOTS; norm_num)
    have h2 : ((2 : ℝ) ^ 43) * ((1 : ℝ) / 2) ^ 172 = (1 : ℝ) / 2 ^ 129 := by
      rw [one_div, inv_pow, show (172 : Nat) = 43 + 129 by norm_num, pow_add]
      field_simp
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := h2
  have hof := ENNReal.ofReal_le_ofReal hr
  rw [failMass_decodeWots]
  have hlhs : ENNReal.ofReal (((2 : ℝ) ^ 43) * ((((2 ^ 128 - N_HT : Nat) : ℝ) / 2 ^ 128) ^ M_WOTS)) =
      ((2 : ENNReal) ^ 43) * (((2 ^ 128 - N_HT : Nat) : ENNReal) / 2 ^ 128) ^ M_WOTS := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have hrhs : ENNReal.ofReal ((1 : ℝ) / 2 ^ 129) = (1 : ENNReal) / 2 ^ 129 := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  rwa [hlhs, hrhs] at hof

private theorem ht_grid_fail_bound :
    ((2 : ENNReal) ^ 42 * 102^4) * failMass decodeWots ^ 6619136 ≤ (1 : ENNReal) / 2 ^ 129 := by
  have hr : ((2 : ℝ) ^ 42 * 102^4) * ((((2 ^ 128 - N_HT : Nat) : ℝ) / 2 ^ 128) ^ 6619136) ≤
      (1 : ℝ) / 2 ^ 129 := by
    have hcast : (((2 ^ 128 - N_HT : Nat) : ℝ)) = (2 : ℝ) ^ 128 - (N_HT : ℝ) := by
      rw [Nat.cast_sub (by unfold N_HT; norm_num)]
      norm_num
    rw [hcast]
    have hpow : (((2 : ℝ) ^ 128 - (N_HT : ℝ)) / (2 : ℝ) ^ 128) ^ 6619136 ≤ ((1 : ℝ) / 2) ^ 198 :=
      pow_one_sub_le_half_pow (A := (2 : ℝ) ^ 128) (B := (N_HT : ℝ))
        (m := 186) (K := 198) (N := 6619136)
        (by unfold N_HT; norm_num) (by unfold N_HT; norm_num)
        (by unfold N_HT; norm_num) (by norm_num)
    have h2 : ((2 : ℝ) ^ 42 * 102^4) * ((1 : ℝ) / 2) ^ 198 ≤ (1 : ℝ) / 2 ^ 129 := by norm_num
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ _ := h2
  have hof := ENNReal.ofReal_le_ofReal hr
  rw [failMass_decodeWots]
  have hlhs : ENNReal.ofReal (((2 : ℝ) ^ 42 * 102^4) * ((((2 ^ 128 - N_HT : Nat) : ℝ) / 2 ^ 128) ^ 6619136)) =
      ((2 : ENNReal) ^ 42 * 102^4) * (((2 ^ 128 - N_HT : Nat) : ENNReal) / 2 ^ 128) ^ 6619136 := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_ofNat,
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    all_goals simp only [ENNReal.ofReal_ofNat]
  have hrhs : ENNReal.ofReal ((1 : ℝ) / 2 ^ 129) = (1 : ENNReal) / 2 ^ 129 := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  rwa [hlhs, hrhs] at hof

/-- Base exponential-moment factor `z = 2^(16 / BUDGET_SIGN)` for `.sign` compression budgets. -/
private noncomputable def zSign : ENNReal :=
  (2 : ENNReal) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) / BUDGET_SIGN)

private theorem one_le_zSign : 1 ≤ zSign := by
  unfold zSign
  calc (1 : ENNReal) = (2 : ENNReal) ^ (0 : ℝ) := by simp
    _ ≤ (2 : ENNReal) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) / BUDGET_SIGN) :=
        ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by unfold COMPRESSION_TAIL_PARAMETER BUDGET_SIGN; positivity)

private theorem zSign_le_ub : zSign ≤ (1000003 : ENNReal) / 1000000 := by
  -- Prove (2 : ℝ)^(16 / 3744996) ≤ 1000003 / 1000000 via 5-step squaring of Bernoulli lower bound
  have hbase : (2 : ℝ) ≤ ((1000003 : ℝ) / 1000000) ^ (32 * 7314) := by
    have hb0 : (102194 : ℝ) / 100000 ≤ ((1000003 : ℝ) / 1000000) ^ 7314 := by
      have heq : (1000003 : ℝ) / 1000000 = 1 + 3 / 1000000 := by norm_num
      rw [heq]
      have hbern := real_bernoulli ((3 : ℝ) / 1000000) (by norm_num) 7314
      exact le_trans (by norm_num : (102194 : ℝ) / 100000 ≤ 1 + (7314 : Nat) * (3 / 1000000)) hbern
    have hsq1 : (104436 : ℝ) / 100000 ≤ ((102194 : ℝ) / 100000) ^ 2 := by norm_num
    have hsq2 : (109068 : ℝ) / 100000 ≤ ((104436 : ℝ) / 100000) ^ 2 := by norm_num
    have hsq3 : (11895 : ℝ) / 10000 ≤ ((109068 : ℝ) / 100000) ^ 2 := by norm_num
    have hsq4 : (14149 : ℝ) / 10000 ≤ ((11895 : ℝ) / 10000) ^ 2 := by norm_num
    have hsq5 : (2 : ℝ) ≤ ((14149 : ℝ) / 10000) ^ 2 := by norm_num
    have hpow32 : (2 : ℝ) ≤ ((102194 : ℝ) / 100000) ^ 32 := by
      calc (2 : ℝ)
          ≤ ((14149 : ℝ) / 10000) ^ 2 := hsq5
        _ ≤ (((11895 : ℝ) / 10000) ^ 2) ^ 2 := pow_le_pow_left₀ (by norm_num) hsq4 2
        _ ≤ ((((109068 : ℝ) / 100000) ^ 2) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hsq3 2) 2
        _ ≤ (((((104436 : ℝ) / 100000) ^ 2) ^ 2) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity)
              (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hsq2 2) 2) 2
        _ ≤ ((((((102194 : ℝ) / 100000) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity)
              (pow_le_pow_left₀ (by positivity)
                (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hsq1 2) 2) 2) 2
        _ = ((102194 : ℝ) / 100000) ^ 32 := by ring
    calc (2 : ℝ)
        ≤ ((102194 : ℝ) / 100000) ^ 32 := hpow32
      _ ≤ (((1000003 : ℝ) / 1000000) ^ 7314) ^ 32 := pow_le_pow_left₀ (by norm_num) hb0 32
      _ = ((1000003 : ℝ) / 1000000) ^ (32 * 7314) := by rw [← pow_mul, mul_comm]
  have hpowB : (2 : ℝ) ^ COMPRESSION_TAIL_PARAMETER ≤ ((1000003 : ℝ) / 1000000) ^ BUDGET_SIGN := by
    have hexp : 32 * 7314 * COMPRESSION_TAIL_PARAMETER ≤ BUDGET_SIGN := by
      unfold COMPRESSION_TAIL_PARAMETER BUDGET_SIGN; norm_num
    calc (2 : ℝ) ^ COMPRESSION_TAIL_PARAMETER
        ≤ (((1000003 : ℝ) / 1000000) ^ (32 * 7314)) ^ COMPRESSION_TAIL_PARAMETER :=
          pow_le_pow_left₀ (by norm_num) hbase _
      _ = ((1000003 : ℝ) / 1000000) ^ (32 * 7314 * COMPRESSION_TAIL_PARAMETER) := by rw [← pow_mul]
      _ ≤ ((1000003 : ℝ) / 1000000) ^ BUDGET_SIGN := pow_le_pow_right₀ (by norm_num) hexp
  have hr : (2 : ℝ) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) / BUDGET_SIGN) ≤ (1000003 : ℝ) / 1000000 := by
    have hBpos : (0 : ℝ) < BUDGET_SIGN := by unfold BUDGET_SIGN; norm_num
    have h1 := Real.rpow_le_rpow (by positivity) hpowB (by positivity : (0 : ℝ) ≤ (BUDGET_SIGN : ℝ)⁻¹)
    rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((1000003 : ℝ) / 1000000), ← Real.rpow_mul (by norm_num),
        mul_inv_cancel₀ (ne_of_gt hBpos), Real.rpow_one, div_eq_mul_inv] at h1
    exact h1
  have hof := ENNReal.ofReal_le_ofReal hr
  rw [← ENNReal.ofReal_rpow_of_pos (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)] at hof
  simpa [zSign] using hof

private theorem fts_mgf_step :
    zSign ^ 1 * (failMass decodeHMsg * (11 / 5 : ENNReal) + (1 - failMass decodeHMsg)) ≤
      (11 / 5 : ENNReal) := by
  have hle : WCT_M ^ 5 ≤ 2 ^ 99 := by unfold WCT_M; norm_num
  have h1sub : 1 - failMass decodeHMsg = ((WCT_M ^ 5 : Nat) : ENNReal) / 2 ^ 99 := by
    rw [failMass_decodeHMsg]
    refine (ENNReal.eq_sub_of_add_eq ?_ ?_).symm
    · exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_zero (by norm_num) _)
    · rw [← ENNReal.add_div, ← Nat.cast_add, Nat.add_comm, Nat.sub_add_cancel hle]
      rw [Nat.cast_pow, Nat.cast_ofNat,
        ENNReal.div_self (ENNReal.pow_ne_zero (by norm_num) _) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]
  rw [pow_one, h1sub, failMass_decodeHMsg]
  refine le_trans (mul_le_mul' zSign_le_ub le_rfl) ?_
  have hr : ((1000003 : ℝ) / 1000000) *
      ((((2 ^ 99 - WCT_M ^ 5 : Nat) : ℝ) / 2 ^ 99) * (11 / 5) + ((WCT_M ^ 5 : Nat) : ℝ) / 2 ^ 99) ≤ 11 / 5 := by
    rw [Nat.cast_sub hle]; unfold WCT_M; norm_num
  have hof := ENNReal.ofReal_le_ofReal hr
  have hlhs : ENNReal.ofReal (((1000003 : ℝ) / 1000000) *
      ((((2 ^ 99 - WCT_M ^ 5 : Nat) : ℝ) / 2 ^ 99) * (11 / 5) + ((WCT_M ^ 5 : Nat) : ℝ) / 2 ^ 99)) =
      ((1000003 : ENNReal) / 1000000) *
      ((((2 ^ 99 - WCT_M ^ 5 : Nat) : ENNReal) / 2 ^ 99) * (11 / 5) + ((WCT_M ^ 5 : Nat) : ENNReal) / 2 ^ 99) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos (by norm_num),
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_div_of_pos (by norm_num),
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by norm_num)]
    simp only [ENNReal.ofReal_ofNat]
  have hrhs : ENNReal.ofReal ((11 : ℝ) / 5) = (11 : ENNReal) / 5 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  rwa [hlhs, hrhs] at hof

private theorem ht_mgf_step :
    zSign ^ 1 * (failMass decodeWots * (6 / 5 : ENNReal) + (1 - failMass decodeWots)) ≤
      (6 / 5 : ENNReal) := by
  have hle : N_HT ≤ 2 ^ 128 := by unfold N_HT; norm_num
  have h1sub : 1 - failMass decodeWots = (N_HT : ENNReal) / 2 ^ 128 := by
    rw [failMass_decodeWots]
    refine (ENNReal.eq_sub_of_add_eq ?_ ?_).symm
    · exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_zero (by norm_num) _)
    · rw [← ENNReal.add_div, ← Nat.cast_add, Nat.add_comm, Nat.sub_add_cancel hle]
      rw [Nat.cast_pow, Nat.cast_ofNat,
        ENNReal.div_self (ENNReal.pow_ne_zero (by norm_num) _) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]
  rw [pow_one, h1sub, failMass_decodeWots]
  refine le_trans (mul_le_mul' zSign_le_ub le_rfl) ?_
  have hr : ((1000003 : ℝ) / 1000000) *
      ((((2 ^ 128 - N_HT : Nat) : ℝ) / 2 ^ 128) * (6 / 5) + (N_HT : ℝ) / 2 ^ 128) ≤ 6 / 5 := by
    rw [Nat.cast_sub hle]; unfold N_HT; norm_num
  have hof := ENNReal.ofReal_le_ofReal hr
  have hlhs : ENNReal.ofReal (((1000003 : ℝ) / 1000000) *
      ((((2 ^ 128 - N_HT : Nat) : ℝ) / 2 ^ 128) * (6 / 5) + (N_HT : ℝ) / 2 ^ 128)) =
      ((1000003 : ENNReal) / 1000000) *
      ((((2 ^ 128 - N_HT : Nat) : ENNReal) / 2 ^ 128) * (6 / 5) + (N_HT : ENNReal) / 2 ^ 128) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos (by norm_num),
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_div_of_pos (by norm_num),
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by norm_num)]
    simp only [ENNReal.ofReal_ofNat]
  have hrhs : ENNReal.ofReal ((6 : ℝ) / 5) = (6 : ENNReal) / 5 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  rwa [hlhs, hrhs] at hof

private theorem zSign_fixed_sq_le :
    (zSign ^ SIGN_FIXED_BLOCKS)^2 ≤ (2 : ENNReal)^27 := by
  rw [← pow_mul]
  unfold zSign
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast (2 : ENNReal) 27]
  apply ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
  unfold COMPRESSION_TAIL_PARAMETER BUDGET_SIGN SIGN_FIXED_BLOCKS
  norm_num

private theorem fixed_mgf_product_le :
    zSign ^ SIGN_FIXED_BLOCKS * ((11/5 : ENNReal) * (6/5 : ENNReal)^5) ≤ (2:ENNReal)^16 := by
  have hf : ((11/5 : ENNReal) * (6/5 : ENNReal)^5)^2 ≤ (2:ENNReal)^5 := by
    have hr : ((11/5 : ℝ) * (6/5 : ℝ)^5)^2 ≤ (2:ℝ)^5 := by norm_num
    have hh := ENNReal.ofReal_le_ofReal hr
    have hl : ENNReal.ofReal (((11/5 : ℝ) * (6/5 : ℝ)^5)^2) = ((11/5 : ENNReal) * (6/5 : ENNReal)^5)^2 := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
        ENNReal.ofReal_div_of_pos (by positivity)]
      norm_num
    have hr' : ENNReal.ofReal ((2:ℝ)^5) = (2:ENNReal)^5 := by norm_num
    rwa [hl, hr'] at hh
  have hs := mul_le_mul' zSign_fixed_sq_le hf
  rw [← mul_pow, ← pow_add] at hs
  have hex : (27+5 : Nat) = 16*2 := by decide
  rw [hex, pow_mul] at hs
  have twice (x : ENNReal) : x ^ (2:ℝ) = x ^ (2:Nat) := ENNReal.rpow_natCast x 2
  exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ)<2)).mp (by rw [twice, twice]; exact hs)


/-! ### 6. Query-Tag Invariants for `Scheme` Primitives -/

theorem onlyQueries_chainM (isWct : Bool) (layer tree leaf chain : Nat) :
    ∀ steps start nd,
      OnlyQueries (fun q => queryTag q = TAG_CIRCUIT)
        (chainM isWct layer tree leaf chain start steps nd) := by
  intro steps
  induction steps with
  | zero => intro _ _; simp [chainM]
  | succ steps ih =>
    intro start nd
    unfold chainM
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery]; exact queryTag_wireCircuit _ _ _ _ _ _ _ _ _
    · intro ans; exact ih (start + 1) (ansNode ans)

theorem onlyQueries_chainWithSave (isWct : Bool) (layer tree leaf ci maxStep : Nat)
    (saveV : Option (Nat → Nat)) (s : Node) :
    OnlyQueries (fun q => queryTag q = TAG_CIRCUIT)
      (chainWithSave isWct layer tree leaf ci maxStep saveV s) := by
  unfold chainWithSave
  cases saveV with
  | none =>
    exact onlyQueries_bind (onlyQueries_chainM _ _ _ _ _ _ _ _) (fun _ => onlyQueries_pure _ _)
  | some vf =>
    exact onlyQueries_bind (onlyQueries_chainM _ _ _ _ _ _ _ _) fun _ =>
      onlyQueries_bind (onlyQueries_chainM _ _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _

theorem onlyQueries_leafM (isWct : Bool) (skSeed : BitVec 128) (layer tree leaf : Nat)
    (saveV : Option (Nat → Nat)) :
    OnlyQueries (fun q => queryTag q < 2) (leafM isWct skSeed layer tree leaf saveV) := by
  unfold leafM
  dsimp only
  have hgo : ∀ rem pair ends saved,
      OnlyQueries (fun q => queryTag q < 2)
        (leafM.goPairs isWct skSeed layer tree leaf saveV
          (if isWct then WCT_LC else HT_L) (if isWct then WCT_WC - 1 else HT_W - 1)
          pair rem ends saved) := by
    intro rem
    induction rem with
    | zero => intro _ _ _; simp [leafM.goPairs]
    | succ rem ih =>
      intro pair ends saved
      unfold leafM.goPairs
      apply onlyQueries_bind
      · rw [onlyQueries_hQuery, queryTag_wirePrf]; decide
      · intro ans
        apply onlyQueries_bind
        · exact onlyQueries_mono (fun q hq => by rw [hq]; decide)
            (onlyQueries_chainWithSave _ _ _ _ _ _ _ _)
        · intro r0
          rcases r0 with ⟨e0, sv0⟩
          by_cases hci : 2 * pair + 1 < (if isWct then WCT_LC else HT_L)
          · simp only [hci, ↓reduceIte]
            apply onlyQueries_bind
            · exact onlyQueries_mono (fun q hq => by rw [hq]; decide)
                (onlyQueries_chainWithSave _ _ _ _ _ _ _ _)
            · intro r1
              rcases r1 with ⟨e1, sv1⟩
              exact ih _ _ _
          · simp only [hci, ↓reduceIte]
            exact ih _ _ _
  apply onlyQueries_bind (hgo _ _ _ _)
  intro res
  apply onlyQueries_bind
  · rw [onlyQueries_hQuery]
    cases isWct <;> simp only [ite_true, Bool.false_eq_true, ite_false, wireWctLeaf, wireWotsLeaf,
      queryTag_wireCircuit, TAG_CIRCUIT] <;> decide
  · intro _; exact onlyQueries_pure _ _

theorem onlyQueries_treehashM (isWct : Bool) (skSeed : BitVec 128) (layer tree : Nat)
    (targetLeaf : Option Nat) (saveV : Option (Nat → Nat)) :
    ∀ height base,
      OnlyQueries (fun q => queryTag q < 2)
        (treehashM isWct skSeed layer tree targetLeaf saveV height base) := by
  intro height
  induction height with
  | zero =>
    intro base
    unfold treehashM
    exact onlyQueries_bind (onlyQueries_leafM _ _ _ _ _ _) (fun _ => onlyQueries_pure _ _)
  | succ height ih =>
    intro base
    unfold treehashM
    apply onlyQueries_bind (ih _)
    intro rL
    apply onlyQueries_bind (ih _)
    intro rR
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery, wireH, queryTag_wireCircuit]; decide
    · intro _
      cases targetLeaf with
      | none => exact onlyQueries_pure _ _
      | some _ => dsimp only; split_ifs <;> exact onlyQueries_pure _ _

theorem onlyQueries_signWctLoop (skSeed : BitVec 128) (pos : Nat)
    (coords : Fin 5 → Fin 512 × Fin WCT_M) :
    ∀ rem roots sigNodes,
      OnlyQueries (fun q => queryTag q < 2) (signWctLoop skSeed pos coords rem roots sigNodes) := by
  intro rem
  induction rem with
  | zero => intro _ _; simp [signWctLoop]
  | succ rem ih =>
    intro roots sigNodes
    unfold signWctLoop
    dsimp only
    exact onlyQueries_bind (onlyQueries_treehashM _ _ _ _ _ _ _ _) fun _ => ih _ _

theorem onlyQueries_searchLoop {β : Type} {P : Query → Prop}
    (inputs : Nat → Query) (decode : BitVec 256 → Option β)
    (hP : ∀ c, P (inputs c)) :
    ∀ fuel ctr0, OnlyQueries P (searchLoop inputs decode fuel ctr0) := by
  intro fuel
  induction fuel with
  | zero => intro _; simp [searchLoop]
  | succ fuel ih =>
    intro ctr0
    unfold searchLoop
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery]; exact hP ctr0
    · intro ans
      cases decode ans with
      | some _ => exact onlyQueries_pure _ _
      | none => exact ih (ctr0 + 1)

/-! ### 7. Completeness (`submission_completeness`) -/

/-- Exact upper bound on `remPos` at hypertree layer `l`. -/
def htRemPosBound : Nat → Nat
  | 0 => 2 ^ 42
  | 1 => 2 ^ 33
  | 2 => 2 ^ 24
  | 3 => 2 ^ 16
  | 4 => 2 ^ 8
  | _ => 1

private theorem htRemPosBound_step (l : Nat) (hl : l < D_LAYERS) :
    htRemPosBound l = 2 ^ htHeight l * htRemPosBound (l + 1) := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
    (simp only [htRemPosBound, htHeight]; norm_num)

/-- All valid `(layer, remPos)` indices across the 5 hypertree layers. -/
abbrev HtPos := (l : Fin 5) × Fin (htRemPosBound l.val)

private theorem card_htPos_le : Fintype.card HtPos ≤ 2 ^ 43 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, Fin.sum_univ_five]
  change htRemPosBound 0 + htRemPosBound 1 + htRemPosBound 2 + htRemPosBound 3 + htRemPosBound 4 ≤ 2 ^ 43
  simp only [htRemPosBound]
  norm_num

/-- Generic treehash root (parameterized by `height` so `treehashM` stays opaque in kernel WHNF). -/
def treehashRoot (h : Hash) (isWct : Bool) (skSeed : BitVec 128) (layer tree height : Nat) : Node :=
  (evalWithAnswerFn h (treehashM isWct skSeed layer tree none none height 0)).1

private theorem treehashRoot_congr {h1 h2 : Hash}
    (heq : ∀ q, queryTag q < 3 → h1 q = h2 q)
    (isWct : Bool) (skSeed : BitVec 128) (layer tree height : Nat) :
    treehashRoot h1 isWct skSeed layer tree height =
      treehashRoot h2 isWct skSeed layer tree height := by
  unfold treehashRoot
  have hq : OnlyQueries (fun q => queryTag q < 3)
      (treehashM isWct skSeed layer tree none none height 0) :=
    onlyQueries_mono (fun q hq => by omega)
      (onlyQueries_treehashM isWct skSeed layer tree none none height 0)
  exact congrArg Prod.fst (evalWithAnswerFn_congr_of_onlyQueries hq heq)

private theorem evalWithAnswerFn_treehashM_fst_eq_root (h : Hash) (isWct : Bool)
    (skSeed : BitVec 128) (layer tree : Nat) (targetLeaf : Option Nat)
    (saveV : Option (Nat → Nat)) (hsv : validSaveV isWct saveV) (height : Nat) :
    (evalWithAnswerFn h (treehashM isWct skSeed layer tree targetLeaf saveV height 0)).1 =
      treehashRoot h isWct skSeed layer tree height :=
  (evalWithAnswerFn_treehashM_spec h isWct skSeed layer tree targetLeaf saveV hsv height 0).1

/-- Canonical root of WCT tree `j` at global position `pos` (depends only on tags 0, 1). -/
def canonWctRoot (h : Hash) (skSeed : BitVec 128) (j pos : Nat) : Node :=
  treehashRoot h true skSeed j pos WCT_HC

/-- Canonical WCT-forest root at global position `pos` (depends only on tags 0, 1). -/
def canonForestRoot (h : Hash) (skSeed : BitVec 128) (pos : Nat) : Node :=
  ansNode (h (wireForestRoot pos ((List.range WCT_K).map fun j => canonWctRoot h skSeed j pos)))

/-- Canonical root of HT tree `(l, tree)` (depends only on tags 0, 1). -/
def canonHtTreeRoot (h : Hash) (skSeed : BitVec 128) (l tree : Nat) : Node :=
  treehashRoot h false skSeed l tree (htHeight l)

/-- Canonical `curRoot` signed at HT layer `l` and `remPos` (depends only on tags 0, 1). -/
def canonHtCurRoot (h : Hash) (skSeed : BitVec 128) (l remPos : Nat) : Node :=
  if l = 0 then canonForestRoot h skSeed remPos
  else canonHtTreeRoot h skSeed (l - 1) remPos

private theorem canonHtCurRoot_congr {h1 h2 : Hash}
    (heq : ∀ q, queryTag q < 3 → h1 q = h2 q) (skSeed : BitVec 128) (l remPos : Nat) :
    canonHtCurRoot h1 skSeed l remPos = canonHtCurRoot h2 skSeed l remPos := by
  have hwct : ∀ j pos, canonWctRoot h1 skSeed j pos = canonWctRoot h2 skSeed j pos :=
    fun j pos => treehashRoot_congr heq true skSeed j pos WCT_HC
  have hfr : ∀ pos, canonForestRoot h1 skSeed pos = canonForestRoot h2 skSeed pos := by
    intro pos
    unfold canonForestRoot
    have hroots : ((List.range WCT_K).map fun j => canonWctRoot h1 skSeed j pos) =
        ((List.range WCT_K).map fun j => canonWctRoot h2 skSeed j pos) :=
      List.map_congr_left fun j _ => hwct j pos
    rw [hroots, heq _ (by rw [wireForestRoot, queryTag_wireCircuit]; decide)]
  have hht : ∀ l' tr, canonHtTreeRoot h1 skSeed l' tr = canonHtTreeRoot h2 skSeed l' tr :=
    fun l' tr => treehashRoot_congr heq false skSeed l' tr (htHeight l')
  unfold canonHtCurRoot
  split_ifs
  · exact hfr remPos
  · exact hht (l - 1) remPos

/-- Remaining Merkle position at each successive hypertree layer. -/
def pathRem (pos : Fin (2^42)) : Nat → Nat
  | 0 => pos.val
  | l+1 => pathRem pos l / 2 ^ htHeight l

theorem pathRem_lt (pos : Fin (2^42)) (l : Nat) (hl : l ≤ 5) :
    pathRem pos l < htRemPosBound l := by
  induction l with
  | zero => exact pos.isLt
  | succ l ih =>
    rw [pathRem]
    apply Nat.div_lt_of_lt_mul
    rw [← htRemPosBound_step l (by unfold D_LAYERS; omega)]
    exact ih (by omega)

def pathIndex (pos : Fin (2^42)) (l : Fin 5) : HtPos :=
  ⟨l, ⟨pathRem pos l.val, pathRem_lt pos _ (Nat.le_of_lt l.isLt)⟩⟩

def pathQuery (h : Hash) (skSeed : BitVec 128) (pos : Fin (2^42)) (l : Fin 5) (c : Nat) : Query :=
  wireHWots l.val (pathRem pos l.val / 2 ^ htHeight l.val)
    (pathRem pos l.val % 2 ^ htHeight l.val) c
    (canonHtCurRoot h skSeed l.val (pathRem pos l.val))

/-- Every layer admits a successful search counter, with the five high halfwords fitting jointly. -/
def GoodPath (h : Hash) (skSeed : BitVec 128) (pos : Fin (2^42)) : Prop :=
  ∃ w : Fin 5 → Nat, (∀ l, w l < M_WOTS ∧ (decodeWots (h (pathQuery h skSeed pos l (w l)))).isSome) ∧
    ∑ l, w l / 65536 ≤ 100

abbrev GridIndex := Fin (2^42) × GridBudgets.Grid

private theorem gridTrial_lt_cap (g : GridBudgets.Grid) (x : GridBudgets.Trials g) :
    x.2.val < M_WOTS := by
  have h := x.2.isLt
  have hd := GridBudgets.digit_le g x.1
  unfold M_WOTS; omega

private theorem gridQuery_injective (h : Hash) (skSeed : BitVec 128) (idx : GridIndex) :
    Function.Injective (fun x : GridBudgets.Trials idx.2 => pathQuery h skSeed idx.1 x.1 x.2.val) := by
  have ht (l : Fin 5) : pathRem idx.1 l.val / 2 ^ htHeight l.val < 2^64 := by
    have hb : htRemPosBound l.val ≤ 2^42 := by fin_cases l <;> decide
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_lt_of_le (pathRem_lt _ _ (Nat.le_of_lt l.isLt))
      (le_trans hb (by decide)))
  have hf (l : Fin 5) : pathRem idx.1 l.val % 2 ^ htHeight l.val < 4096 := by
    exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
      (by unfold htHeight; split <;> decide)
  rintro ⟨l,c⟩ ⟨l',c'⟩ heq
  have hn (j : Fin 5) : j.val < 16 := by have := j.isLt; omega
  have hc (x : GridBudgets.Trials idx.2) : x.2.val < 2^24 :=
    lt_trans (gridTrial_lt_cap _ x) (by decide)
  have he := wireHWots_inj (hn l) (hn l') (ht l) (ht l') (hf l) (hf l')
    (hc ⟨l,c⟩) (hc ⟨l',c'⟩) heq
  have hl : l = l' := Fin.ext he.1
  subst l'
  have heqC : c = c' := Fin.ext he.2.2.2.1
  subst c'; rfl

private theorem evalWithAnswerFn_searchLoop_isSome_of_exists {β : Type} (h : Hash)
    (inputs : Nat → Query) (decode : BitVec 256 → Option β) :
    ∀ fuel ctr0,
      (∃ c, ctr0 ≤ c ∧ c < ctr0 + fuel ∧ (decode (h (inputs c))).isSome) →
      (evalWithAnswerFn h (searchLoop inputs decode fuel ctr0)).isSome := by
  intro fuel
  induction fuel with
  | zero => rintro ctr0 ⟨c, h1, h2, _⟩; omega
  | succ fuel ih =>
    rintro ctr0 ⟨c, h1, h2, hdec⟩
    unfold searchLoop
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    cases hd : decode (h (inputs ctr0)) with
    | some v => simp
    | none =>
      have hne : c ≠ ctr0 := by
        intro heq; subst heq; simp [hd] at hdec
      exact ih (ctr0 + 1) ⟨c, by omega, by omega, hdec⟩

private theorem onlyQueries_searchLoop_lt {β : Type} {P : Query → Prop}
    (inputs : Nat → Query) (decode : BitVec 256 → Option β) (bound : Nat)
    (hP : ∀ c < bound, P (inputs c)) :
    ∀ fuel ctr0, ctr0 + fuel ≤ bound → OnlyQueries P (searchLoop inputs decode fuel ctr0) := by
  intro fuel
  induction fuel with
  | zero => intro _ _; simp [searchLoop]
  | succ fuel ih =>
    intro ctr0 hb
    unfold searchLoop
    apply onlyQueries_bind
    · rw [onlyQueries_hQuery]; exact hP ctr0 (by omega)
    · intro ans
      cases decode ans with
      | some _ => exact onlyQueries_pure _ _
      | none => exact ih (ctr0 + 1) (by omega)

private theorem canonWctRoot_eq (h : Hash) (skSeed : BitVec 128) (j pos : Nat) :
    canonWctRoot h skSeed j pos = treehashRoot h true skSeed j pos WCT_HC := rfl

private theorem canonForestRoot_eq (h : Hash) (skSeed : BitVec 128) (pos : Nat) :
    canonForestRoot h skSeed pos =
      ansNode (h (wireForestRoot pos ((List.range WCT_K).map fun j => canonWctRoot h skSeed j pos))) := rfl

private theorem canonHtTreeRoot_eq (h : Hash) (skSeed : BitVec 128) (l tree : Nat) :
    canonHtTreeRoot h skSeed l tree = treehashRoot h false skSeed l tree (htHeight l) := rfl

private theorem canonHtCurRoot_zero (h : Hash) (skSeed : BitVec 128) (pos : Nat) :
    canonHtCurRoot h skSeed 0 pos = canonForestRoot h skSeed pos := rfl

private theorem canonHtCurRoot_succ (h : Hash) (skSeed : BitVec 128) (l remPos : Nat) :
    canonHtCurRoot h skSeed (l + 1) remPos = canonHtTreeRoot h skSeed l remPos := rfl

attribute [local irreducible] treehashM searchLoop treehashRoot
  canonWctRoot canonForestRoot canonHtTreeRoot canonHtCurRoot

private theorem list_step_helper {α : Type} (f : Nat → α) (roots : List α) (K rem : Nat)
    (hrem : rem + 1 ≤ K) :
    (f (K - (rem + 1)) :: roots).reverse ++ (List.range rem).map (fun i => f (K - rem + i)) =
    roots.reverse ++ (List.range (rem + 1)).map (fun i => f (K - (rem + 1) + i)) := by
  rw [List.reverse_cons, List.append_assoc, List.singleton_append,
    List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1; congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_def, Nat.succ_eq_add_one]
  congr 1; omega

private theorem evalWithAnswerFn_bind_treehash {α : Type} {h : Hash} {isWct : Bool}
    {skSeed : BitVec 128} {layer tree : Nat} {targetLeaf : Option Nat}
    {saveV : Option (Nat → Nat)} {height : Nat}
    {k : Node × List Node × List Node → OracleComp HashSpec α}
    (hsv : validSaveV isWct saveV) :
    evalWithAnswerFn h (treehashM isWct skSeed layer tree targetLeaf saveV height 0 >>= k) =
    let res := evalWithAnswerFn h (treehashM isWct skSeed layer tree targetLeaf saveV height 0)
    evalWithAnswerFn h (k (treehashRoot h isWct skSeed layer tree height, res.2.1, res.2.2)) := by
  rw [evalWithAnswerFn_bind]
  have hfst := evalWithAnswerFn_treehashM_fst_eq_root h isWct skSeed layer tree targetLeaf saveV hsv height
  generalize evalWithAnswerFn h (treehashM isWct skSeed layer tree targetLeaf saveV height 0) = res at hfst ⊢
  rcases res with ⟨r, a, c⟩
  dsimp only at hfst ⊢
  rw [hfst]

private theorem evalWithAnswerFn_signWctLoop_roots (h : Hash) (skSeed : BitVec 128) (pos : Nat)
    (coords : Fin 5 → Fin 512 × Fin WCT_M) :
    ∀ rem roots sigNodes, rem ≤ WCT_K →
      (evalWithAnswerFn h (signWctLoop skSeed pos coords rem roots sigNodes)).1 =
        roots.reverse ++ (List.range rem).map (fun i => canonWctRoot h skSeed (WCT_K - rem + i) pos) := by
  intro rem
  induction rem with
  | zero => intro roots _ _; simp [signWctLoop]
  | succ rem ih =>
    intro roots sigNodes hrem
    unfold signWctLoop
    dsimp only
    rw [evalWithAnswerFn_bind_treehash]
    · dsimp only
      rw [ih _ _ (by omega), ← canonWctRoot_eq]
      exact list_step_helper (fun j => canonWctRoot h skSeed j pos) roots WCT_K rem hrem
    · intro ci hci; simp only [ite_true] at hci ⊢
      simp only [hci, ↓reduceDIte]
      have := (wctUnrank (coords ⟨WCT_K - (rem + 1), by unfold WCT_K; omega⟩).2 ⟨ci, hci⟩).isLt
      simp only [WCT_WC]; omega

private theorem evalWithAnswerFn_bind_prod {α β γ : Type} (h : Hash)
    (m : OracleComp HashSpec (α × β)) (a : α) (ha : (evalWithAnswerFn h m).1 = a)
    (k : α × β → OracleComp HashSpec γ) :
    evalWithAnswerFn h (m >>= k) = evalWithAnswerFn h (k (a, (evalWithAnswerFn h m).2)) := by
  rw [evalWithAnswerFn_bind]
  generalize evalWithAnswerFn h m = res at ha ⊢
  rcases res with ⟨x, y⟩
  dsimp only at ha ⊢
  rw [ha]

private theorem isSome_evalWithAnswerFn_bind_option {α β : Type} {h : Hash}
    {m : OracleComp HashSpec (Option α)} {k : Option α → OracleComp HashSpec (Option β)}
    (hm : (evalWithAnswerFn h m).isSome) (hk : ∀ a, (evalWithAnswerFn h (k (some a))).isSome) :
    (evalWithAnswerFn h (m >>= k)).isSome := by
  rw [evalWithAnswerFn_bind]
  cases hres : evalWithAnswerFn h m with
  | none => simp [hres] at hm
  | some a => exact hk a

private theorem evalWithAnswerFn_keygenIdeal_exists (h : Hash) (sk : SecretKey) :
    ∃ pk, evalWithAnswerFn h (keygenIdeal sk) = some pk := by
  have aux : ∀ (m : OracleComp HashSpec (Node × List Node × List Node)),
      ∃ pk, evalWithAnswerFn h (do let (root, _, _) ← m; pure (some (nodeLo root))) = some pk := by
    intro m
    rw [evalWithAnswerFn_bind]
    rcases evalWithAnswerFn h m with ⟨root, a, s⟩
    exact ⟨nodeLo root, rfl⟩
  exact aux _

private theorem evalWithAnswerFn_bind_searchLoop_isSome {β γ : Type} {h : Hash}
    {inputs : Nat → Query} {decode : BitVec 256 → Option β} {fuel ctr0 : Nat}
    {k : Option (Nat × β) → OracleComp HashSpec (Option γ)}
    (hex : ∃ c, ctr0 ≤ c ∧ c < ctr0 + fuel ∧ (decode (h (inputs c))).isSome)
    (hk : ∀ ctr v, (evalWithAnswerFn h (k (some (ctr, v)))).isSome) :
    (evalWithAnswerFn h (searchLoop inputs decode fuel ctr0 >>= k)).isSome := by
  rw [evalWithAnswerFn_bind]
  have hsome := evalWithAnswerFn_searchLoop_isSome_of_exists h inputs decode fuel ctr0 hex
  cases hres : evalWithAnswerFn h (searchLoop inputs decode fuel ctr0) with
  | none => simp [hres] at hsome
  | some p => exact hk p.1 p.2

/-- An exhibited success bounds the counter actually returned by the first-success search. -/
private theorem searchLoop_le_witness {β : Type} (h : Hash)
    (inputs : Nat → Query) (decode : BitVec 256 → Option β) (witness : Nat) :
    ∀ fuel ctr0, ctr0 ≤ witness → witness < ctr0 + fuel →
      (decode (h (inputs witness))).isSome →
      ∃ c v, c ≤ witness ∧ evalWithAnswerFn h (searchLoop inputs decode fuel ctr0) = some (c, v) := by
  intro fuel
  induction fuel with
  | zero => intro ctr0 hlo hhi; omega
  | succ fuel ih =>
    intro ctr0 hlo hhi hs
    unfold searchLoop
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    cases hd : decode (h (inputs ctr0)) with
    | some v => exact ⟨ctr0, v, hlo, rfl⟩
    | none =>
      have hne : ctr0 ≠ witness := by rintro rfl; simp [hd] at hs
      exact ih (ctr0 + 1) (by omega) (by omega) hs

/-- Extending the reverse counter accumulator preserves all previously established bounds. -/
private theorem pathCtrs_cons (w : Fin 5 → Nat) (ctrs : List (BitVec 24))
    (l : Fin 5) (hlen : ctrs.length = l.val) (c : Nat) (hc : c ≤ w l)
    (hb : ∀ j : Fin 5, j.val < ctrs.length → (ctrs.reverse.getD j.val 0).toNat ≤ w j) :
    ∀ j : Fin 5, j.val < (BitVec.ofNat 24 c :: ctrs).length →
      ((BitVec.ofNat 24 c :: ctrs).reverse.getD j.val 0).toNat ≤ w j := by
  intro j hj
  rw [List.reverse_cons]
  by_cases hprev : j.val < ctrs.length
  · simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simpa only [List.length_reverse] using hprev : j.val < ctrs.reverse.length)]
      using hb j hprev
  · have heq : j = l := Fin.ext (by simp only [List.length_cons] at hj; omega)
    subst j
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hlen]), List.length_reverse, hlen,
      Nat.sub_self]
    exact le_trans (Nat.mod_le _ _) hc

private theorem evalWithAnswerFn_signHtLoop_path (h : Hash) (skSeed : BitVec 128)
    (pos : Fin (2^42)) (w : Fin 5 → Nat)
    (hw : ∀ l, w l < M_WOTS ∧ (decodeWots (h (pathQuery h skSeed pos l (w l)))).isSome) :
    ∀ rem curRoot sigNodes ctrs,
      rem ≤ D_LAYERS →
      (0 < rem → curRoot = canonHtCurRoot h skSeed (D_LAYERS-rem) (pathRem pos (D_LAYERS-rem))) →
      ctrs.length = D_LAYERS-rem →
      (∀ l : Fin 5, l.val < ctrs.length → (ctrs.reverse.getD l.val 0).toNat ≤ w l) →
      ∃ ns cs, evalWithAnswerFn h
        (signHtLoop skSeed rem (pathRem pos (D_LAYERS-rem)) curRoot sigNodes ctrs) = some (ns,cs) ∧
        ∀ l : Fin 5, (cs.getD l.val 0).toNat ≤ w l := by
  intro rem
  induction rem with
  | zero =>
    intro curRoot sigNodes ctrs hrem hcur hlen hb
    exact ⟨sigNodes, ctrs.reverse, rfl, fun l => hb l (by simpa only [hlen, Nat.sub_zero, D_LAYERS] using l.isLt)⟩
  | succ rem ih =>
    intro curRoot sigNodes ctrs hrem hcur hlen hb
    let l : Fin 5 := ⟨D_LAYERS-(rem+1), by unfold D_LAYERS at *; omega⟩
    have hl : D_LAYERS-rem = l.val+1 := by dsimp only [l]; omega
    have htree : pathRem pos (D_LAYERS-rem) = pathRem pos l.val / 2 ^ htHeight l.val := by
      rw [hl]; rfl
    have hq := (hw l).2
    unfold pathQuery at hq
    rw [← hcur (by omega)] at hq
    obtain ⟨c, v, hcw, hsearch⟩ := searchLoop_le_witness h
      (fun c => wireHWots l.val (pathRem pos l.val / 2 ^ htHeight l.val)
        (pathRem pos l.val % 2 ^ htHeight l.val) c curRoot) decodeWots (w l)
      M_WOTS 0 (Nat.zero_le _) (by simpa using (hw l).1) hq
    dsimp only [l] at hsearch
    unfold signHtLoop
    rw [evalWithAnswerFn_bind, hsearch]
    rw [evalWithAnswerFn_bind_treehash]
    · dsimp only
      rw [← htree]
      apply ih _ _ _ (by omega)
      · intro _
        rw [hl, canonHtCurRoot_succ, canonHtTreeRoot_eq]
      · simpa only [List.length_cons, hlen] using hl.symm
      · exact pathCtrs_cons w ctrs l hlen c hcw hb
    · intro ci hci
      simp only [Bool.false_eq_true, ↓reduceIte] at hci ⊢
      simp only [hci, ↓reduceDIte]
      have hv := (v ⟨ci,hci⟩).isLt
      simp only [HT_W]
      omega

private theorem evalWithAnswerFn_signIdeal_isSome_of_good (h : Hash) (sk : SecretKey)
    (msg : Message)
    (hfts : ∃ c < M_FTS,
      (decodeHMsg (h (wireHMsg c ((h (wirePrfMsg (skPrfOf sk) msg)).extractLsb' 0 128) msg))).isSome)
    (hht : ∀ pos, GoodPath h (skSeedOf sk) pos) :
    (evalWithAnswerFn h (signIdeal (sk, msg))).isSome := by
  unfold signIdeal
  dsimp only
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
  obtain ⟨fts, hftsLt, hftsGood⟩ := hfts
  obtain ⟨ctrFts, ⟨posBv, coords⟩, hctr, hsearch⟩ := searchLoop_le_witness h
    (fun c => wireHMsg c ((h (wirePrfMsg (skPrfOf sk) msg)).extractLsb' 0 128) msg)
    decodeHMsg fts M_FTS 0 (Nat.zero_le _) (by simpa using hftsLt) hftsGood
  rw [evalWithAnswerFn_bind, hsearch]
  dsimp only
  have hwctRoots : (evalWithAnswerFn h (signWctLoop (skSeedOf sk) posBv.toNat coords WCT_K [] [])).1 =
      (List.range WCT_K).map (fun j => canonWctRoot h (skSeedOf sk) j posBv.toNat) := by
    simpa using evalWithAnswerFn_signWctLoop_roots h (skSeedOf sk) posBv.toNat coords WCT_K [] [] le_rfl
  rw [evalWithAnswerFn_bind_prod h _ _ hwctRoots]
  dsimp only
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
  have hfrEq : ansNode (h (wireForestRoot posBv.toNat
      ((List.range WCT_K).map (fun j => canonWctRoot h (skSeedOf sk) j posBv.toNat)))) =
      canonHtCurRoot h (skSeedOf sk) 0 posBv.toNat := by
    rw [canonHtCurRoot_zero, canonForestRoot_eq]
  rw [hfrEq]
  let pos : Fin (2^42) := ⟨posBv.toNat, posBv.isLt⟩
  obtain ⟨w, hw, hsum⟩ := hht pos
  obtain ⟨ns, cs, heval, hb⟩ := evalWithAnswerFn_signHtLoop_path h (skSeedOf sk) pos w hw
    D_LAYERS (canonHtCurRoot h (skSeedOf sk) 0 posBv.toNat)
    (evalWithAnswerFn h (signWctLoop (skSeedOf sk) posBv.toNat coords WCT_K [] [])).2 []
    le_rfl (fun _ => rfl) rfl (by simp)
  change evalWithAnswerFn h (signHtLoop (skSeedOf sk) D_LAYERS posBv.toNat _ _ []) = some _ at heval
  rw [evalWithAnswerFn_bind, heval]
  dsimp only [evalWithAnswerFn_pure]
  rw [if_pos]
  · rfl
  · constructor
    · exact lt_of_le_of_lt (Nat.mod_le _ _) (lt_of_le_of_lt hctr hftsLt)
    · exact le_trans (Finset.sum_le_sum fun j _ => Nat.div_le_div_right (hb j)) hsum

private theorem evalWithAnswerFn_honest_success_of_sign (href : OutputRefines)
    (h : Hash) (sk : SecretKey) (msg : Message)
    (hsign : (evalWithAnswerFn h (signIdeal (sk, msg))).isSome) :
    (evalWithAnswerFn h (submission.honest sk msg)).success = true := by
  have hkg : (evalWithAnswerFn h (submission.run .keygen sk)).output =
      evalWithAnswerFn h (keygenIdeal sk) := href h .keygen sk
  rcases evalWithAnswerFn_keygenIdeal_exists h sk with ⟨pk, hpk⟩
  have hsg : (evalWithAnswerFn h (submission.run .sign (sk, msg))).output =
      evalWithAnswerFn h (signIdeal (sk, msg)) := href h .sign (sk, msg)
  cases hsig : evalWithAnswerFn h (signIdeal (sk, msg)) with
  | none => simp [hsig] at hsign
  | some sig =>
    simp only [Submission.honest, evalWithAnswerFn_bind, hkg, hpk, hsg, hsig, evalWithAnswerFn_pure]
    change (evalWithAnswerFn h (submission.run .verify (msg, pk, sig))).output.isSome = true
    rw [href h .verify (msg, pk, sig)]
    change (evalWithAnswerFn h (verifyIdeal (msg, pk, sig))).isSome = true
    rw [Scheme.honest_correct h sk msg pk sig hpk hsig]
    rfl

private theorem evalWithAnswerFn_everyMessageSucceeds_of_good (href : OutputRefines)
    (h : Hash) (sk : SecretKey)
    (hfts : ∀ msg : Message, ∃ c < M_FTS,
      (decodeHMsg (h (wireHMsg c ((h (wirePrfMsg (skPrfOf sk) msg)).extractLsb' 0 128) msg))).isSome)
    (hht : ∀ pos, GoodPath h (skSeedOf sk) pos) :
    evalWithAnswerFn h (submission.everyMessageSucceeds sk) = true := by
  have hhon : ∀ msg : Message, (evalWithAnswerFn h (submission.honest sk msg)).success = true :=
    fun msg => evalWithAnswerFn_honest_success_of_sign href h sk msg
      (evalWithAnswerFn_signIdeal_isSome_of_good h sk msg (hfts msg) hht)
  have loop : ∀ (messages : List Message),
      evalWithAnswerFn h
        (forIn messages true fun msg ok => do
          let result ← submission.honest sk msg
          pure (ForInStep.yield (ok && result.success))) = true := by
    intro messages
    induction messages with
    | nil => simp only [List.forIn_nil, evalWithAnswerFn_pure]
    | cons msg rest ih =>
      rw [List.forIn_cons]
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, hhon, Bool.and_true]
      exact ih
  simpa only [Submission.everyMessageSucceeds, bind_pure] using loop Finset.univ.toList


/-- Exact count of functions `α → BitVec 256` whose values on `S` all satisfy `Bad`. -/
private theorem card_fun_forall {α : Type} [Fintype α] [DecidableEq α]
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
      apply Subtype.ext; funext x
      by_cases hx : x ∈ S <;> simp [hx]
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

private theorem ratio_fun_forall {α : Type} [Fintype α] [DecidableEq α]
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

/-- Finite set of all `H_msg` search queries for all counters `< M_FTS`, `R`, and messages. -/
private noncomputable def Q_fts : Finset Query :=
  (Set.finite_range (fun x : Fin M_FTS × BitVec 128 × Message =>
    wireHMsg x.1.val x.2.1 x.2.2)).toFinset

/-- Finite set of all `H_wots` search queries for all HT positions, counters `< M_WOTS`, and roots. -/
private noncomputable def Q_ht : Finset Query :=
  (Set.finite_range (fun x : HtPos × Fin M_WOTS × Node =>
    wireHWots x.1.1.val (x.1.2.val / 2 ^ htHeight x.1.1.val)
      (x.1.2.val % 2 ^ htHeight x.1.1.val) x.2.1.val x.2.2)).toFinset

private theorem mem_Q_fts {c : Nat} (hc : c < M_FTS) (r : BitVec 128) (msg : Message) :
    wireHMsg c r msg ∈ Q_fts := by
  unfold Q_fts
  exact (Set.Finite.mem_toFinset _).mpr ⟨(⟨c, hc⟩, r, msg), rfl⟩

private theorem mem_Q_ht (idx : HtPos) {c : Nat} (hc : c < M_WOTS) (nd : Node) :
    wireHWots idx.1.val (idx.2.val / 2 ^ htHeight idx.1.val)
      (idx.2.val % 2 ^ htHeight idx.1.val) c nd ∈ Q_ht := by
  unfold Q_ht
  exact (Set.Finite.mem_toFinset _).mpr ⟨(idx, ⟨c, hc⟩, nd), rfl⟩

attribute [local irreducible] Q_fts Q_ht

/-- **Completeness**: over a random oracle, all `2^256` messages succeed with probability
at least `1 - FAILURE = 1 - 2^-128`, for every secret key. -/
theorem submission_completeness (href : OutputRefines) : submission.Completeness := by
  classical
  intro sk
  -- Step 1: reduce `1 - FAILURE ≤ Pr[= true | c]` to `Pr[= false | c] ≤ FAILURE`
  have hsum : Pr[= true | withRandomOracle (submission.everyMessageSucceeds sk)] +
      Pr[= false | withRandomOracle (submission.everyMessageSucceeds sk)] = 1 := by
    have hc := probEvent_compl (withRandomOracle (submission.everyMessageSucceeds sk))
      (fun b : Bool => b = true)
    have hfail : Pr[⊥ | withRandomOracle (submission.everyMessageSucceeds sk)] = 0 := by simp
    have hne : (fun b : Bool => ¬ (b = true)) = (fun b : Bool => b = false) := by
      funext b; cases b <;> simp
    rw [hfail, tsub_zero, hne, probEvent_eq_eq_probOutput, probEvent_eq_eq_probOutput] at hc
    exact hc
  suffices hfailBound : Pr[= false | withRandomOracle (submission.everyMessageSucceeds sk)] ≤ FAILURE by
    exact tsub_le_iff_right.mpr (by rw [← hsum]; exact add_le_add le_rfl hfailBound)
  -- Step 2: pass to eager finite table on D = footprint ∪ Q_fts ∪ Q_ht
  let D : Finset Query := footprint (submission.everyMessageSucceeds sk) ∪ Q_fts ∪ Q_ht
  have hfoot : footprint (submission.everyMessageSucceeds sk) ⊆ D :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have hQfts : Q_fts ⊆ D := Finset.subset_union_right.trans Finset.subset_union_left
  have hQht : Q_ht ⊆ D := Finset.subset_union_right
  have heager := hashEager (submission.everyMessageSucceeds sk) D hfoot ∅
  have hprobEq : Pr[= false | withRandomOracle (submission.everyMessageSucceeds sk)] =
      ((Fintype.card {g : D → BitVec 256 //
          evalWithAnswerFn (extend D ∅ g) (submission.everyMessageSucceeds sk) = false} : ENNReal) /
        (Fintype.card (D → BitVec 256) : ENNReal)) := by
    rw [probOutput_def, withRandomOracle, heager, ← probOutput_def,
      ← probEvent_eq_eq_probOutput, probEvent_bind_eq_tsum]
    have hstep : ∀ g : D → BitVec 256,
        Pr[fun b => b = false | (pure (evalWithAnswerFn (extend D ∅ g)
            (submission.everyMessageSucceeds sk)) : ProbComp Bool)] =
          if evalWithAnswerFn (extend D ∅ g) (submission.everyMessageSucceeds sk) = false then 1 else 0 := by
      intro g; by_cases hb : evalWithAnswerFn (extend D ∅ g) (submission.everyMessageSucceeds sk) = false
      · simp [hb]
      · simp [hb]
    simp_rw [hstep]
    let _ : SampleableType (D → BitVec 256) := tableSampler D
    have hprobUnif : ∀ g : D → BitVec 256,
        Pr[= g | tableDraw D] = (Fintype.card (D → BitVec 256) : ENNReal)⁻¹ := by
      intro g
      unfold tableDraw
      rw [probOutput_uniformSample]
    simp_rw [hprobUnif]
    rw [tsum_fintype, Finset.sum_congr rfl (fun g _ => by rw [mul_ite, mul_one, mul_zero]),
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      div_eq_mul_inv, ← Fintype.card_subtype]
  rw [hprobEq]
  -- Step 3: partition D into D_lo (tag < 3) and D_hi (tag ≥ 3)
  let D_lo : Finset Query := D.filter (fun q => queryTag q < 3)
  let D_hi : Finset Query := D.filter (fun q => ¬ queryTag q < 3)
  let splitD : (D → BitVec 256) ≃ (D_lo → BitVec 256) × (D_hi → BitVec 256) := {
    toFun := fun g =>
      (fun q => g ⟨q.1, (Finset.mem_filter.mp q.2).1⟩,
       fun q => g ⟨q.1, (Finset.mem_filter.mp q.2).1⟩)
    invFun := fun ⟨glo, ghi⟩ q =>
      if h : queryTag q.1 < 3 then glo ⟨q.1, Finset.mem_filter.mpr ⟨q.2, h⟩⟩
      else ghi ⟨q.1, Finset.mem_filter.mpr ⟨q.2, h⟩⟩
    left_inv := fun g => by
      funext ⟨q, hq⟩; dsimp only; split_ifs <;> rfl
    right_inv := fun ⟨glo, ghi⟩ => by
      apply Prod.ext
      · funext ⟨q, hq⟩; dsimp only; rw [dif_pos (Finset.mem_filter.mp hq).2]
      · funext ⟨q, hq⟩; dsimp only; rw [dif_neg (Finset.mem_filter.mp hq).2]
  }
  -- Fiber-wise bound for each fixed glo : D_lo → BitVec 256
  have hfiber : ∀ glo : D_lo → BitVec 256,
      (Fintype.card {ghi : D_hi → BitVec 256 //
          evalWithAnswerFn (extend D ∅ (splitD.symm (glo, ghi)))
            (submission.everyMessageSucceeds sk) = false} : ENNReal) /
        (Fintype.card (D_hi → BitVec 256) : ENNReal) ≤ FAILURE := by
    intro glo
    let hLo : Hash := fun q => if h : q ∈ D_lo then glo ⟨q, h⟩ else 0
    have hagree : ∀ ghi q, queryTag q < 3 →
        extend D ∅ (splitD.symm (glo, ghi)) q = hLo q := by
      intro ghi q hlt
      unfold extend
      simp only [Option.getD, QueryCache.empty_apply]
      by_cases hqD : q ∈ D
      · have hqLo : q ∈ D_lo := Finset.mem_filter.mpr ⟨hqD, hlt⟩
        simp only [hqD, ↓reduceDIte, hLo, hqLo, splitD, Equiv.coe_fn_symm_mk, hlt]
      · have hqLo : q ∉ D_lo := fun hm => hqD (Finset.mem_filter.mp hm).1
        simp only [hqD, ↓reduceDIte, hLo, hqLo]
    have hhiVal : ∀ ghi (q : Query) (hq : q ∈ D_hi),
        extend D ∅ (splitD.symm (glo, ghi)) q = ghi ⟨q, hq⟩ := by
      intro ghi q hq
      have hqD : q ∈ D := (Finset.mem_filter.mp hq).1
      have hqGe : ¬ queryTag q < 3 := (Finset.mem_filter.mp hq).2
      unfold extend
      simp only [Option.getD, QueryCache.empty_apply, hqD, ↓reduceDIte, splitD,
        Equiv.coe_fn_symm_mk, hqGe]
    -- Fixed tag-0/1/2 values independent of ghi
    let rFix : Message → BitVec 128 := fun msg => (hLo (wirePrfMsg (skPrfOf sk) msg)).extractLsb' 0 128
    -- Bad event inclusion: failure ⇒ (∃ msg, all M_FTS fail) ∨ (∃ path and grid, all selected layer prefixes fail)
    let S_fts (msg : Message) : Finset D_hi :=
      (Finset.range M_FTS).attach.image fun ⟨c, hc⟩ =>
        ⟨wireHMsg c (rFix msg) msg,
          Finset.mem_filter.mpr ⟨hQfts (mem_Q_fts (Finset.mem_range.mp hc) _ _),
            by rw [queryTag_wireHMsg]; decide⟩⟩
    let trialAddr (idx : GridIndex) (x : GridBudgets.Trials idx.2) : D_hi :=
      ⟨pathQuery hLo (skSeedOf sk) idx.1 x.1 x.2.val,
       Finset.mem_filter.mpr ⟨hQht (mem_Q_ht (pathIndex idx.1 x.1) (gridTrial_lt_cap _ x) _),
         by unfold pathQuery; rw [queryTag_wireHWots]; decide⟩⟩
    let S_ht (idx : GridIndex) : Finset D_hi := Finset.univ.image (trialAddr idx)
    have hcard_Sfts : ∀ msg, (S_fts msg).card = M_FTS := by
      intro msg
      unfold S_fts
      rw [Finset.card_image_of_injective]
      · simp
      · rintro ⟨c1, hc1⟩ ⟨c2, hc2⟩ heq
        have hq := congrArg Subtype.val heq
        dsimp only at hq
        have hc1' : c1 < 2 ^ 32 := lt_trans (Finset.mem_range.mp hc1) (by unfold M_FTS; norm_num)
        have hc2' : c2 < 2 ^ 32 := lt_trans (Finset.mem_range.mp hc2) (by unfold M_FTS; norm_num)
        exact Subtype.ext (wireHMsg_inj hc1' hc2' hq).1
    have hcard_Sht : ∀ idx, (S_ht idx).card = 6619136 := by
      intro idx
      unfold S_ht
      rw [Finset.card_image_of_injective, Finset.card_univ, GridBudgets.cardTrials]
      intro x y heq
      exact gridQuery_injective hLo (skSeedOf sk) idx (congrArg Subtype.val heq)
    -- Inclusion of failing tables into the union over messages and HT path grids
    have hsubFail :
        (Finset.univ.filter fun ghi : D_hi → BitVec 256 =>
            evalWithAnswerFn (extend D ∅ (splitD.symm (glo, ghi)))
              (submission.everyMessageSucceeds sk) = false) ⊆
        ((Finset.univ : Finset Message).biUnion fun msg =>
            Finset.univ.filter fun ghi : D_hi → BitVec 256 => ∀ x ∈ S_fts msg, decodeHMsg (ghi x) = none) ∪
        ((Finset.univ : Finset GridIndex).biUnion fun idx =>
            Finset.univ.filter fun ghi : D_hi → BitVec 256 => ∀ x ∈ S_ht idx, decodeWots (ghi x) = none) := by
      intro ghi hghi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hghi
      by_contra hnot
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, not_or, not_exists, not_forall] at hnot
      rcases hnot with ⟨hgoodFts, hgoodHt⟩
      have htrue := evalWithAnswerFn_everyMessageSucceeds_of_good href
        (extend D ∅ (splitD.symm (glo, ghi))) sk
        (fun msg => by
          rcases hgoodFts msg with ⟨x, hx, hne⟩
          simp only [S_fts, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hx
          rcases hx with ⟨c, hc, rfl⟩
          have hc' : c < M_FTS := Finset.mem_range.mp hc
          have hrEq : (extend D ∅ (splitD.symm (glo, ghi)) (wirePrfMsg (skPrfOf sk) msg)).extractLsb' 0 128 =
              rFix msg := by
            rw [hagree ghi _ (by rw [queryTag_wirePrfMsg]; decide)]
          refine ⟨c, hc', ?_⟩
          have hmem : wireHMsg c (rFix msg) msg ∈ D_hi :=
            Finset.mem_filter.mpr ⟨hQfts (mem_Q_fts hc' _ _), by rw [queryTag_wireHMsg]; decide⟩
          rw [hrEq, hhiVal ghi _ hmem]
          cases hd : decodeHMsg (ghi _) with
          | none => exact absurd hd hne
          | some _ => rfl)
        (fun pos => by
          unfold GoodPath
          apply GridBudgets.good_of_grid (fun l c => (decodeWots
            (extend D ∅ (splitD.symm (glo, ghi))
              (pathQuery (extend D ∅ (splitD.symm (glo, ghi))) (skSeedOf sk) pos l c))).isSome)
          intro g
          obtain ⟨x, hx, hvalid⟩ := hgoodHt (pos, g)
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
          refine ⟨a.1, a.2.val, a.2.isLt, ?_⟩
          have hr := canonHtCurRoot_congr (fun q hq => hagree ghi q hq) (skSeedOf sk)
            a.1.val (pathRem pos a.1.val)
          change (decodeWots (extend D ∅ (splitD.symm (glo, ghi))
             (wireHWots _ _ _ _ (canonHtCurRoot _ _ _ _)))).isSome
          rw [hr]
          change (decodeWots (extend D ∅ (splitD.symm (glo, ghi)) (trialAddr (pos,g) a).val)).isSome
          rw [hhiVal ghi _ (trialAddr (pos,g) a).property]
          exact Option.isSome_iff_ne_none.mpr hvalid)
      rw [htrue] at hghi; cases hghi
    -- Turn Finset inclusion into ENNReal union bound
    have hcardLe :
        Fintype.card {ghi : D_hi → BitVec 256 //
          evalWithAnswerFn (extend D ∅ (splitD.symm (glo, ghi)))
            (submission.everyMessageSucceeds sk) = false} ≤
        (∑ msg : Message, Fintype.card {ghi : D_hi → BitVec 256 //
          ∀ x ∈ S_fts msg, decodeHMsg (ghi x) = none}) +
        (∑ idx : GridIndex, Fintype.card {ghi : D_hi → BitVec 256 //
          ∀ x ∈ S_ht idx, decodeWots (ghi x) = none}) := by
      rw [Fintype.card_subtype]
      refine le_trans (Finset.card_le_card hsubFail) ?_
      refine le_trans (Finset.card_union_le _ _) ?_
      refine add_le_add (le_trans Finset.card_biUnion_le ?_) (le_trans Finset.card_biUnion_le ?_)
      · exact le_of_eq (Finset.sum_congr rfl fun _ _ => (Fintype.card_subtype _).symm)
      · exact le_of_eq (Finset.sum_congr rfl fun _ _ => (Fintype.card_subtype _).symm)
    have hcast :
        (Fintype.card {ghi : D_hi → BitVec 256 //
            evalWithAnswerFn (extend D ∅ (splitD.symm (glo, ghi)))
              (submission.everyMessageSucceeds sk) = false} : ENNReal) /
          (Fintype.card (D_hi → BitVec 256) : ENNReal) ≤
        (∑ msg : Message,
          (Fintype.card {ghi : D_hi → BitVec 256 //
            ∀ x ∈ S_fts msg, decodeHMsg (ghi x) = none} : ENNReal) /
          (Fintype.card (D_hi → BitVec 256) : ENNReal)) +
        (∑ idx : GridIndex,
          (Fintype.card {ghi : D_hi → BitVec 256 //
            ∀ x ∈ S_ht idx, decodeWots (ghi x) = none} : ENNReal) /
          (Fintype.card (D_hi → BitVec 256) : ENNReal)) := by
      calc _ ≤ (((∑ msg : Message, Fintype.card {ghi : D_hi → BitVec 256 //
                  ∀ x ∈ S_fts msg, decodeHMsg (ghi x) = none}) +
                (∑ idx : GridIndex, Fintype.card {ghi : D_hi → BitVec 256 //
                  ∀ x ∈ S_ht idx, decodeWots (ghi x) = none}) : Nat) : ENNReal) /
                (Fintype.card (D_hi → BitVec 256) : ENNReal) :=
            ENNReal.div_le_div_right (Nat.cast_le.mpr hcardLe) _
        _ = _ := by
            rw [Nat.cast_add, ENNReal.add_div, Nat.cast_sum, Nat.cast_sum]
            simp_rw [ENNReal.div_eq_inv_mul, Finset.mul_sum]
    refine le_trans hcast ?_
    have hsum1 : (∑ msg : Message,
        (Fintype.card {ghi : D_hi → BitVec 256 //
          ∀ x ∈ S_fts msg, decodeHMsg (ghi x) = none} : ENNReal) /
        (Fintype.card (D_hi → BitVec 256) : ENNReal)) =
        ((2 : ENNReal) ^ 256) * failMass decodeHMsg ^ M_FTS := by
      have hterm : ∀ msg : Message,
          (Fintype.card {ghi : D_hi → BitVec 256 //
            ∀ x ∈ S_fts msg, decodeHMsg (ghi x) = none} : ENNReal) /
          (Fintype.card (D_hi → BitVec 256) : ENNReal) = failMass decodeHMsg ^ M_FTS := by
        intro msg
        rw [ratio_fun_forall (S_fts msg) (fun u => decodeHMsg u = none),
          hcard_Sfts msg, ← failMass_eq_card_subtype]
      simp_rw [hterm]
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_bitVec_any,
        Nat.cast_pow, Nat.cast_ofNat]
    have hsum2 : (∑ idx : GridIndex,
        (Fintype.card {ghi : D_hi → BitVec 256 //
          ∀ x ∈ S_ht idx, decodeWots (ghi x) = none} : ENNReal) /
        (Fintype.card (D_hi → BitVec 256) : ENNReal)) ≤
        ((2 : ENNReal) ^ 42 * 102 ^ 4) * failMass decodeWots ^ 6619136 := by
      have hterm : ∀ idx : GridIndex,
          (Fintype.card {ghi : D_hi → BitVec 256 //
            ∀ x ∈ S_ht idx, decodeWots (ghi x) = none} : ENNReal) /
          (Fintype.card (D_hi → BitVec 256) : ENNReal) = failMass decodeWots ^ 6619136 := by
        intro idx
        rw [ratio_fun_forall (S_ht idx) (fun u => decodeWots u = none),
          hcard_Sht idx, ← failMass_eq_card_subtype]
      simp_rw [hterm]
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      have hcard : Fintype.card GridIndex ≤ 2^42 * 102^4 := by
        rw [Fintype.card_prod, Fintype.card_fin]
        exact Nat.mul_le_mul_left _ GridBudgets.gridCard
      exact mul_le_mul' (by exact_mod_cast hcard) le_rfl
    rw [hsum1]
    calc ((2 : ENNReal) ^ 256) * failMass decodeHMsg ^ M_FTS +
          (∑ idx : GridIndex,
            (Fintype.card {ghi : D_hi → BitVec 256 //
              ∀ x ∈ S_ht idx, decodeWots (ghi x) = none} : ENNReal) /
            (Fintype.card (D_hi → BitVec 256) : ENNReal))
        ≤ (1 : ENNReal) / 2 ^ 129 + ((2 : ENNReal) ^ 42 * 102 ^ 4) * failMass decodeWots ^ 6619136 :=
          add_le_add fts_fail_bound hsum2
      _ ≤ (1 : ENNReal) / 2 ^ 129 + (1 : ENNReal) / 2 ^ 129 :=
          add_le_add le_rfl ht_grid_fail_bound
      _ = FAILURE := by
          rw [← ENNReal.add_div, one_add_one_eq_two, FAILURE]
          have h129 : (2 : ENNReal) ^ 129 = 2 * 2 ^ 128 := by rw [pow_succ']
          rw [h129, show (2 : ENNReal) / (2 * 2 ^ 128) = (2 * 1) / (2 * 2 ^ 128) by rw [mul_one],
            ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]
  -- Step 4: average fiber-wise bound over glo : D_lo → BitVec 256
  let eAll : {g : D → BitVec 256 //
      evalWithAnswerFn (extend D ∅ g) (submission.everyMessageSucceeds sk) = false} ≃
      (glo : D_lo → BitVec 256) × {ghi : D_hi → BitVec 256 //
        evalWithAnswerFn (extend D ∅ (splitD.symm (glo, ghi)))
          (submission.everyMessageSucceeds sk) = false} := {
    toFun := fun ⟨g, hg⟩ =>
      ⟨(splitD g).1, ⟨(splitD g).2, by simpa [splitD.symm_apply_apply] using hg⟩⟩
    invFun := fun ⟨glo, ⟨ghi, hgh⟩⟩ => ⟨splitD.symm (glo, ghi), hgh⟩
    left_inv := fun ⟨g, _⟩ => by apply Subtype.ext; exact splitD.symm_apply_apply g
    right_inv := fun ⟨glo, ⟨ghi, hgh⟩⟩ => by
      have h1 : (splitD (splitD.symm (glo, ghi))).1 = glo :=
        congrArg Prod.fst (splitD.apply_symm_apply (glo, ghi))
      have h2 : (splitD (splitD.symm (glo, ghi))).2 = ghi :=
        congrArg Prod.snd (splitD.apply_symm_apply (glo, ghi))
      exact Sigma.ext h1 ((Subtype.heq_iff_coe_eq (fun _ => by dsimp only; rw [h1])).mpr h2)
  }
  have hcardAll :
      (Fintype.card {g : D → BitVec 256 //
          evalWithAnswerFn (extend D ∅ g) (submission.everyMessageSucceeds sk) = false} : ENNReal) =
      ∑ glo : D_lo → BitVec 256,
        (Fintype.card {ghi : D_hi → BitVec 256 //
          evalWithAnswerFn (extend D ∅ (splitD.symm (glo, ghi)))
            (submission.everyMessageSucceeds sk) = false} : ENNReal) := by
    rw [Fintype.card_congr eAll, Fintype.card_sigma, Nat.cast_sum]
  have hcardDenom :
      (Fintype.card (D → BitVec 256) : ENNReal) =
        (Fintype.card (D_lo → BitVec 256) : ENNReal) *
        (Fintype.card (D_hi → BitVec 256) : ENNReal) := by
    rw [Fintype.card_congr splitD, Fintype.card_prod, Nat.cast_mul]
  have hloPos : (Fintype.card (D_lo → BitVec 256) : ENNReal) ≠ 0 := by
    rw [Fintype.card_fun, card_bitVec_any, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    exact ENNReal.pow_ne_zero (ENNReal.pow_ne_zero (by norm_num) _) _
  have hloTop : (Fintype.card (D_lo → BitVec 256) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hhiPos : (Fintype.card (D_hi → BitVec 256) : ENNReal) ≠ 0 := by
    rw [Fintype.card_fun, card_bitVec_any, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    exact ENNReal.pow_ne_zero (ENNReal.pow_ne_zero (by norm_num) _) _
  have hhiTop : (Fintype.card (D_hi → BitVec 256) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [hcardAll, hcardDenom]
  have hsumDiv : (∑ glo : D_lo → BitVec 256,
        (Fintype.card {ghi : D_hi → BitVec 256 //
          evalWithAnswerFn (extend D ∅ (splitD.symm (glo, ghi)))
            (submission.everyMessageSucceeds sk) = false} : ENNReal)) /
        ((Fintype.card (D_lo → BitVec 256) : ENNReal) *
          (Fintype.card (D_hi → BitVec 256) : ENNReal)) =
      ∑ glo : D_lo → BitVec 256,
        (Fintype.card {ghi : D_hi → BitVec 256 //
          evalWithAnswerFn (extend D ∅ (splitD.symm (glo, ghi)))
            (submission.everyMessageSucceeds sk) = false} : ENNReal) /
        ((Fintype.card (D_lo → BitVec 256) : ENNReal) *
          (Fintype.card (D_hi → BitVec 256) : ENNReal)) := by
    rw [ENNReal.div_eq_inv_mul, Finset.mul_sum]
    simp_rw [← ENNReal.div_eq_inv_mul]
  rw [hsumDiv]
  calc ∑ glo : D_lo → BitVec 256,
        (Fintype.card {ghi : D_hi → BitVec 256 //
          evalWithAnswerFn (extend D ∅ (splitD.symm (glo, ghi)))
            (submission.everyMessageSucceeds sk) = false} : ENNReal) /
        ((Fintype.card (D_lo → BitVec 256) : ENNReal) *
          (Fintype.card (D_hi → BitVec 256) : ENNReal))
      = ∑ glo : D_lo → BitVec 256,
        ((Fintype.card {ghi : D_hi → BitVec 256 //
          evalWithAnswerFn (extend D ∅ (splitD.symm (glo, ghi)))
            (submission.everyMessageSucceeds sk) = false} : ENNReal) /
          (Fintype.card (D_hi → BitVec 256) : ENNReal)) /
        (Fintype.card (D_lo → BitVec 256) : ENNReal) := by
          apply Finset.sum_congr rfl; intro glo _
          rw [mul_comm, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hhiPos) (Or.inl hhiTop)]
          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
    _ ≤ ∑ _glo : D_lo → BitVec 256, FAILURE / (Fintype.card (D_lo → BitVec 256) : ENNReal) :=
        Finset.sum_le_sum fun glo _ => ENNReal.div_le_div_right (hfiber glo) _
    _ = FAILURE := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
          ENNReal.div_eq_inv_mul, ← mul_assoc, ENNReal.mul_inv_cancel hloPos hloTop, one_mul]

/-! ### 8. Compression Budgets (`submission_compressionBudgets`) -/

/-- Query predicate excluding all `wireHWots` queries at layers `l' ≥ l`. -/
private def notLayerGe (l : Nat) (q : Query) : Prop :=
  ∀ l' tr lf ctr nd, l ≤ l' → l' < 16 → tr < 2 ^ 64 → lf < 4096 → ctr < 2 ^ 24 →
    q ≠ wireHWots l' tr lf ctr nd

private theorem notLayerGe_of_tag_ne {l : Nat} {q : Query} (h : queryTag q ≠ TAG_H_WOTS) :
    notLayerGe l q := by
  intro l' tr lf ctr nd _ _ _ _ _ heq
  subst heq
  exact h (queryTag_wireHWots l' tr lf ctr nd)

private theorem notLayerGe_of_lt {l l0 tr0 lf0 c0 : Nat} {nd0 : Node}
    (hlt : l0 < l) (hl0 : l0 < 16) (htr0 : tr0 < 2 ^ 64) (hlf0 : lf0 < 4096) (hc0 : c0 < 2 ^ 24) :
    notLayerGe l (wireHWots l0 tr0 lf0 c0 nd0) := by
  intro l' tr lf ctr nd hge hl' htr' hlf' hc' heq
  have hinj := wireHWots_inj hl0 hl' htr0 htr' hlf0 hlf' hc0 hc' heq
  omega

/-- Deterministic compression blocks spent by `signHtLoop` across the remaining `rem` layers. -/
private def htFixedBlocks : Nat → Nat
  | 0 => 0
  | rem + 1 => (if D_LAYERS - (rem + 1) < 2 then 776703 else 388351) + htFixedBlocks rem

private theorem htFixedBlocks_5 : htFixedBlocks D_LAYERS = 2718459 := by decide

private theorem one_le_ht_factor : (1 : ENNReal) ≤ (6 : ENNReal) / 5 :=
  (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr (by norm_num)

private theorem one_le_fts_factor : (1 : ENNReal) ≤ (11 : ENNReal) / 5 :=
  (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr (by norm_num)

private theorem V_signHtLoop (skSeed : BitVec 128) :
    ∀ rem remPos curRoot sigNodes ctrs (c : RCache),
      rem ≤ D_LAYERS →
      remPos < htRemPosBound (D_LAYERS - rem) →
      (∀ l' tr lf ctr nd, D_LAYERS - rem ≤ l' → l' < 16 → tr < 2 ^ 64 → lf < 4096 →
        ctr < 2 ^ 24 → c (wireHWots l' tr lf ctr nd) = none) →
      V zSign (signHtLoop skSeed rem remPos curRoot sigNodes ctrs) c ≤
        zSign ^ htFixedBlocks rem * ((6 : ENNReal) / 5) ^ rem := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ _ _; simp [signHtLoop, htFixedBlocks]
  | succ rem ih =>
    intro remPos curRoot sigNodes ctrs c hrem hposB hfresh
    unfold signHtLoop
    set l := D_LAYERS - (rem + 1)
    set hl := htHeight l
    set leaf := remPos % 2 ^ hl
    set tree := remPos / 2 ^ hl
    have hlLt : l < 5 := by dsimp only [l]; unfold D_LAYERS at *; omega
    have hl16 : l < 16 := by omega
    have hremPos42 : remPos < 2 ^ 42 := by
      have hb : htRemPosBound l ≤ 2 ^ 42 := by
        have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by omega
        rcases hcases with h | h | h | h | h <;> simp [h, htRemPosBound]
      omega
    have htree64 : tree < 2 ^ 64 :=
      lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans hremPos42 (by norm_num))
    have hleaf4096 : leaf < 4096 := by
      have hm := Nat.mod_lt remPos (by positivity : 0 < 2 ^ hl)
      have h2 : 2 ^ hl ≤ 512 := by simp only [hl, htHeight]; split_ifs <;> norm_num
      omega
    have hsrchV : V zSign (searchLoop (fun ctr => wireHWots l tree leaf ctr curRoot) decodeWots M_WOTS 0) c ≤
        (6 : ENNReal) / 5 := by
      apply V_searchLoop zSign (6 / 5) 1 one_le_zSign one_le_ht_factor
        (fun ctr => wireHWots l tree leaf ctr curRoot) decodeWots M_WOTS
        (fun ctr _ => blocks_wireHWots l tree leaf ctr curRoot)
        (fun s1 s2 hs1 hs2 heq =>
          (wireHWots_inj hl16 hl16 htree64 htree64 hleaf4096 hleaf4096
            (lt_trans hs1 (by unfold M_WOTS; norm_num))
            (lt_trans hs2 (by unfold M_WOTS; norm_num)) heq).2.2.2.1)
        ht_mgf_step M_WOTS 0 (by omega) c
      intro s _ hs
      exact hfresh l tree leaf s curRoot le_rfl hl16 htree64 hleaf4096
        (lt_trans hs (by unfold M_WOTS; norm_num))
    have hsrchOnly : OnlyQueries (notLayerGe (l + 1))
        (searchLoop (fun ctr => wireHWots l tree leaf ctr curRoot) decodeWots M_WOTS 0) :=
      onlyQueries_searchLoop_lt _ decodeWots M_WOTS
        (fun ctr hctr => notLayerGe_of_lt (Nat.lt_succ_self l) hl16 htree64 hleaf4096
          (lt_trans hctr (by unfold M_WOTS; norm_num)))
        M_WOTS 0 (by omega)
    have hcont : ∀ x ∈ support (roRun
        (searchLoop (fun ctr => wireHWots l tree leaf ctr curRoot) decodeWots M_WOTS 0) c),
        V zSign (match x.1 with
          | none => pure none
          | some (ctrL, vHt) => do
              let vf : Nat → Nat := fun ci => if hi : ci < HT_L then (vHt ⟨ci, hi⟩).val else 0
              let (nextRoot, authL, chainsL) ← treehashM false skSeed l tree (some leaf) (some vf) hl 0
              signHtLoop skSeed rem tree nextRoot (sigNodes ++ chainsL ++ authL)
                (BitVec.ofNat 24 ctrL :: ctrs)) x.2 ≤
          zSign ^ htFixedBlocks (rem + 1) * ((6 : ENNReal) / 5) ^ rem := by
      intro x hx
      cases hx1 : x.1 with
      | none =>
        simp only [V_pure]
        exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_zSign)
          (one_le_pow₀ one_le_ht_factor)
      | some pWots =>
        rcases pWots with ⟨ctrL, vHt⟩
        dsimp only
        set vf : Nat → Nat := fun ci => if hi : ci < HT_L then (vHt ⟨ci, hi⟩).val else 0
        have hsv : validSaveV false (some vf) := by
          intro ci hci; simp only [Bool.false_eq_true, ↓reduceIte] at hci ⊢
          simp only [vf, hci, ↓reduceDIte]
          have := (vHt ⟨ci, hci⟩).isLt; simp only [HT_W]; omega
        have hstepBlk : ∀ h : Hash,
            compBlocks h (treehashM false skSeed l tree (some leaf) (some vf) hl 0) ≤
              (if l < 2 then 776703 else 388351) := by
          intro h
          rw [compBlocks_treehashM h false skSeed l tree (some leaf) (some vf) hsv hl 0]
          simp only [Bool.false_eq_true, ↓reduceIte, hl, htHeight]
          split_ifs <;> norm_num
        have hthV : V zSign (treehashM false skSeed l tree (some leaf) (some vf) hl 0) x.2 ≤
            zSign ^ (if l < 2 then 776703 else 388351) :=
          V_of_compBlocks_le zSign one_le_zSign _ _ hstepBlk x.2
        have hfresh1 : ∀ l' tr lf ctr nd, D_LAYERS - rem ≤ l' → l' < 16 → tr < 2 ^ 64 →
            lf < 4096 → ctr < 2 ^ 24 → x.2 (wireHWots l' tr lf ctr nd) = none := by
          intro l' tr lf ctr nd hge hl' htr' hlf' hc'
          have hge' : l + 1 ≤ l' := by dsimp only [l]; unfold D_LAYERS at *; omega
          refine roRun_preserves_fresh hsrchOnly ?_ c ?_ x hx
          · intro hnot; exact hnot l' tr lf ctr nd hge' hl' htr' hlf' hc' rfl
          · exact hfresh l' tr lf ctr nd (by omega) hl' htr' hlf' hc'
        have hthOnly : OnlyQueries (notLayerGe (l + 1))
            (treehashM false skSeed l tree (some leaf) (some vf) hl 0) :=
          onlyQueries_mono (fun q hq => notLayerGe_of_tag_ne (by unfold TAG_H_WOTS; omega))
            (onlyQueries_treehashM false skSeed l tree (some leaf) (some vf) hl 0)
        have htreeB : tree < htRemPosBound (D_LAYERS - rem) := by
          have hlSucc : D_LAYERS - rem = l + 1 := by dsimp only [l]; unfold D_LAYERS at *; omega
          rw [hlSucc]
          have hstep := htRemPosBound_step l (by unfold D_LAYERS; omega)
          exact Nat.div_lt_of_lt_mul (by rw [← hstep]; exact hposB)
        refine le_trans (V_bind_le zSign _ _ x.2 (zSign ^ htFixedBlocks rem * ((6 : ENNReal) / 5) ^ rem) ?_) ?_
        · intro y hy
          rcases y with ⟨⟨nextRoot, authL, chainsL⟩, c2⟩
          refine ih tree nextRoot _ _ c2 (by omega) htreeB ?_
          intro l' tr lf ctr nd hge hl' htr' hlf' hc'
          have hge' : l + 1 ≤ l' := by dsimp only [l]; unfold D_LAYERS at *; omega
          refine roRun_preserves_fresh hthOnly ?_ x.2 ?_ _ hy
          · intro hnot; exact hnot l' tr lf ctr nd hge' hl' htr' hlf' hc' rfl
          · exact hfresh1 l' tr lf ctr nd hge hl' htr' hlf' hc'
        · calc V zSign (treehashM false skSeed l tree (some leaf) (some vf) hl 0) x.2 *
                (zSign ^ htFixedBlocks rem * ((6 : ENNReal) / 5) ^ rem)
              ≤ zSign ^ (if l < 2 then 776703 else 388351) *
                (zSign ^ htFixedBlocks rem * ((6 : ENNReal) / 5) ^ rem) :=
                mul_le_mul' hthV le_rfl
            _ = zSign ^ htFixedBlocks (rem + 1) * ((6 : ENNReal) / 5) ^ rem := by
                simp only [htFixedBlocks, l, pow_add, mul_assoc]
    refine le_trans (V_bind_le zSign _ _ c _ hcont) ?_
    calc V zSign (searchLoop (fun ctr => wireHWots l tree leaf ctr curRoot) decodeWots M_WOTS 0) c *
          (zSign ^ htFixedBlocks (rem + 1) * ((6 : ENNReal) / 5) ^ rem)
        ≤ ((6 : ENNReal) / 5) * (zSign ^ htFixedBlocks (rem + 1) * ((6 : ENNReal) / 5) ^ rem) :=
          mul_le_mul' hsrchV le_rfl
      _ = zSign ^ htFixedBlocks (rem + 1) * ((6 : ENNReal) / 5) ^ (rem + 1) := by
          rw [pow_succ']; ring

private theorem V_signIdeal (sk : SecretKey) (msg : Message) :
    V zSign (signIdeal (sk, msg)) ∅ ≤ (2 : ENNReal) ^ COMPRESSION_TAIL_PARAMETER := by
  unfold signIdeal
  dsimp only
  -- Step 1: wirePrfMsg (1 block, tag 2)
  have hprfV : V zSign (hQuery (wirePrfMsg (skPrfOf sk) msg)) ∅ ≤ zSign ^ 1 := by
    apply V_of_compBlocks_le zSign one_le_zSign _ 1
    intro h; rw [compBlocks_hQuery, blocks_wirePrfMsg]
  have hprfOnly : OnlyQueries (fun q => queryTag q = TAG_PRF_MSG)
      (hQuery (wirePrfMsg (skPrfOf sk) msg)) := by
    rw [onlyQueries_hQuery]; exact queryTag_wirePrfMsg _ _
  -- Bound the continuation after the message randomizer, including both public formatter outcomes.
  have hcont1 : ∀ x ∈ support (roRun (hQuery (wirePrfMsg (skPrfOf sk) msg)) ∅),
      V zSign (do
          let r := x.1.extractLsb' 0 128
          let found ← searchLoop (fun c => wireHMsg c r msg) decodeHMsg M_FTS 0
          match found with
          | none => pure none
          | some (ctrFts, (posBv, coords)) => do
              let pos := posBv.toNat
              let (treeRoots, wctSigNodes) ← signWctLoop (skSeedOf sk) pos coords WCT_K [] []
              let frAns ← hQuery (wireForestRoot pos treeRoots)
              let frRoot := ansNode frAns
              let htRes ← signHtLoop (skSeedOf sk) D_LAYERS pos frRoot wctSigNodes []
              match htRes with
              | none => pure none
              | some (allNodes, ctrsHt) =>
                  let p : ParsedSig := {
                    r := r
                    nodes := fun k => allNodes.getD k.val 0
                    ctrFts := BitVec.ofNat 28 ctrFts
                    ctrsHt := fun l => ctrsHt.getD l.val 0
                  }
                  pure (if R117CounterCodec.Fits p.ctrFts p.ctrsHt then some (encodeSig p) else none)) x.2 ≤
        ((11 : ENNReal) / 5) * (zSign ^ 3130616 * ((6 : ENNReal) / 5) ^ 5) := by
    intro x hx
    set r := x.1.extractLsb' 0 128
    have hfreshTag : ∀ q, queryTag q ≠ TAG_PRF_MSG → x.2 q = none := by
      intro q hne
      exact roRun_preserves_fresh hprfOnly hne ∅ rfl x hx
    -- Step 2: searchLoop wireHMsg (tag 3)
    have hftsV : V zSign (searchLoop (fun c => wireHMsg c r msg) decodeHMsg M_FTS 0) x.2 ≤
        (11 : ENNReal) / 5 := by
      apply V_searchLoop zSign (11 / 5) 1 one_le_zSign one_le_fts_factor
        (fun c => wireHMsg c r msg) decodeHMsg M_FTS
        (fun c _ => blocks_wireHMsg c r msg)
        (fun s1 s2 hs1 hs2 heq =>
          (wireHMsg_inj (lt_trans hs1 (by unfold M_FTS; norm_num))
            (lt_trans hs2 (by unfold M_FTS; norm_num)) heq).1)
        fts_mgf_step M_FTS 0 (by omega) x.2
      intro s _ _
      exact hfreshTag _ (by rw [queryTag_wireHMsg]; decide)
    have hftsOnly : OnlyQueries (fun q => queryTag q = TAG_H_MSG)
        (searchLoop (fun c => wireHMsg c r msg) decodeHMsg M_FTS 0) :=
      onlyQueries_searchLoop (fun c => wireHMsg c r msg) decodeHMsg
        (fun c => queryTag_wireHMsg c r msg) M_FTS 0
    refine le_trans (V_bind_le zSign _ _ x.2 (zSign ^ 3130616 * ((6 : ENNReal) / 5) ^ 5) ?_)
      (mul_le_mul' hftsV le_rfl)
    intro y hy
    cases hy1 : y.1 with
    | none =>
      simp only [V_pure]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_zSign)
        (one_le_pow₀ one_le_ht_factor)
    | some pFts =>
      rcases pFts with ⟨ctrFts, posBv, coords⟩
      dsimp only
      have hfresh2 : ∀ q, queryTag q = TAG_H_WOTS → y.2 q = none := by
        intro q hq
        exact roRun_preserves_fresh hftsOnly (by rw [hq]; decide) x.2
          (hfreshTag q (by rw [hq]; decide)) y hy
      -- Step 3: signWctLoop (412155 blocks, tags 0/1)
      have hwctV : V zSign (signWctLoop (skSeedOf sk) posBv.toNat coords WCT_K [] []) y.2 ≤
          zSign ^ 412155 := by
        apply V_of_compBlocks_le zSign one_le_zSign _ 412155
        intro h; rw [compBlocks_signWctLoop]; unfold WCT_K; norm_num
      have hwctOnly : OnlyQueries (fun q => queryTag q < 2)
          (signWctLoop (skSeedOf sk) posBv.toNat coords WCT_K [] []) :=
        onlyQueries_signWctLoop (skSeedOf sk) posBv.toNat coords WCT_K [] []
      refine le_trans (V_bind_le zSign _ _ y.2 (zSign ^ 2718461 * ((6 : ENNReal) / 5) ^ 5) ?_) ?_
      · intro w hw
        rcases w with ⟨⟨treeRoots, wctSigNodes⟩, c3⟩
        have hfresh3 : ∀ q, queryTag q = TAG_H_WOTS → c3 q = none := by
          intro q hq
          exact roRun_preserves_fresh hwctOnly (by rw [hq]; decide) y.2 (hfresh2 q hq) _ hw
        -- Step 4: wireForestRoot (2 blocks, tag 0)
        have hfrV : V zSign (hQuery (wireForestRoot posBv.toNat treeRoots)) c3 ≤ zSign ^ 2 := by
          apply V_of_compBlocks_le zSign one_le_zSign _ 2
          intro h; rw [compBlocks_hQuery, blocks_wireForestRoot]
        have hfrOnly : OnlyQueries (fun q => queryTag q = TAG_CIRCUIT)
            (hQuery (wireForestRoot posBv.toNat treeRoots)) := by
          rw [onlyQueries_hQuery, wireForestRoot, queryTag_wireCircuit]
        refine le_trans (V_bind_le zSign _ _ c3 (zSign ^ 2718459 * ((6 : ENNReal) / 5) ^ 5) ?_) ?_
        · intro u hu
          have hfresh4 : ∀ q, queryTag q = TAG_H_WOTS → u.2 q = none := by
            intro q hq
            exact roRun_preserves_fresh hfrOnly (by rw [hq]; decide) c3 (hfresh3 q hq) u hu
          -- Step 5: signHtLoop (2718459 fixed blocks + 5 searches)
          refine le_trans (V_bind_le zSign _ _ u.2 1 (fun v _ => by cases v.1 <;> simp)) ?_
          rw [mul_one]
          have hhtV := V_signHtLoop (skSeedOf sk) D_LAYERS posBv.toNat (ansNode u.1) wctSigNodes []
            u.2 le_rfl (by simpa [htRemPosBound] using posBv.isLt)
            (fun l' tr lf ctr nd _ _ _ _ _ => hfresh4 _ (queryTag_wireHWots l' tr lf ctr nd))
          rw [htFixedBlocks_5] at hhtV
          exact hhtV
        · calc V zSign (hQuery (wireForestRoot posBv.toNat treeRoots)) c3 *
                (zSign ^ 2718459 * ((6 : ENNReal) / 5) ^ 5)
              ≤ zSign ^ 2 * (zSign ^ 2718459 * ((6 : ENNReal) / 5) ^ 5) :=
                mul_le_mul' hfrV le_rfl
            _ = zSign ^ 2718461 * ((6 : ENNReal) / 5) ^ 5 := by
                rw [← mul_assoc, ← pow_add]
      · calc V zSign (signWctLoop (skSeedOf sk) posBv.toNat coords WCT_K [] []) y.2 *
              (zSign ^ 2718461 * ((6 : ENNReal) / 5) ^ 5)
            ≤ zSign ^ 412155 * (zSign ^ 2718461 * ((6 : ENNReal) / 5) ^ 5) :=
              mul_le_mul' hwctV le_rfl
          _ = zSign ^ 3130616 * ((6 : ENNReal) / 5) ^ 5 := by
              rw [← mul_assoc, ← pow_add]
  refine le_trans (V_bind_le zSign _ _ ∅ _ hcont1) ?_
  calc V zSign (hQuery (wirePrfMsg (skPrfOf sk) msg)) ∅ *
        (((11 : ENNReal) / 5) * (zSign ^ 3130616 * ((6 : ENNReal) / 5) ^ 5))
      ≤ zSign ^ 1 * (((11 : ENNReal) / 5) * (zSign ^ 3130616 * ((6 : ENNReal) / 5) ^ 5)) :=
        mul_le_mul' hprfV le_rfl
    _ = zSign ^ SIGN_FIXED_BLOCKS * ((11 / 5 : ENNReal) * (6 / 5 : ENNReal) ^ 5) := by
        have hsum : 1 + 3130616 = SIGN_FIXED_BLOCKS := by unfold SIGN_FIXED_BLOCKS; norm_num
        rw [← hsum, pow_add]; ac_rfl
    _ ≤ (2 : ENNReal) ^ 16 := fixed_mgf_product_le

private theorem evalWithAnswerFn_honest_keygen_comp_aux (sub : Submission)
    (h : Hash) (sk : SecretKey) (msg : Message) (n : Nat)
    (hk : (evalWithAnswerFn h (sub.run .keygen sk)).compressions = n) :
    (evalWithAnswerFn h (sub.honest sk msg)).compressions .keygen = n := by
  unfold Submission.honest
  rw [evalWithAnswerFn_bind]
  generalize hkg : evalWithAnswerFn h (sub.run .keygen sk) = kgRes
  rw [hkg] at hk
  cases hkgOut : kgRes.output with
  | none =>
    simp only [evalWithAnswerFn_pure, Function.update_apply, ↓reduceIte, hk]
  | some pk =>
    dsimp only
    rw [evalWithAnswerFn_bind]
    generalize hsg : evalWithAnswerFn h (sub.run .sign (sk, msg)) = sgRes
    cases hsgOut : sgRes.output with
    | none =>
      simp only [evalWithAnswerFn_pure, Function.update_apply, reduceCtorEq, ↓reduceIte, hk]
    | some sig =>
      dsimp only
      rw [evalWithAnswerFn_bind]
      generalize evalWithAnswerFn h (sub.run .verify (msg, pk, sig)) = vrRes
      simp only [evalWithAnswerFn_pure, Function.update_apply, reduceCtorEq, ↓reduceIte, hk]

private theorem evalWithAnswerFn_honest_keygen_comp (hcomp : CompRefines)
    (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h (submission.honest sk msg)).compressions .keygen = KEYGEN_BLOCKS :=
  evalWithAnswerFn_honest_keygen_comp_aux submission h sk msg KEYGEN_BLOCKS
    ((hcomp h .keygen sk).trans (compBlocks_keygenIdeal h sk))

private theorem evalWithAnswerFn_honest_sign_comp_aux (sub : Submission)
    (h : Hash) (sk : SecretKey) (msg : Message) (n : Nat)
    (hkg : (evalWithAnswerFn h (sub.run .keygen sk)).output.isSome)
    (hsg : (evalWithAnswerFn h (sub.run .sign (sk, msg))).compressions = n) :
    (evalWithAnswerFn h (sub.honest sk msg)).compressions .sign = n := by
  unfold Submission.honest
  rw [evalWithAnswerFn_bind]
  generalize hkgRun : evalWithAnswerFn h (sub.run .keygen sk) = kgRes
  rw [hkgRun] at hkg
  cases hkgOut : kgRes.output with
  | none => simp [hkgOut] at hkg
  | some pk =>
    dsimp only
    rw [evalWithAnswerFn_bind]
    generalize hsgRun : evalWithAnswerFn h (sub.run .sign (sk, msg)) = sgRes
    rw [hsgRun] at hsg
    cases hsgOut : sgRes.output with
    | none =>
      simp only [evalWithAnswerFn_pure, Function.update_apply, ↓reduceIte, hsg]
    | some sig =>
      dsimp only
      rw [evalWithAnswerFn_bind]
      generalize evalWithAnswerFn h (sub.run .verify (msg, pk, sig)) = vrRes
      simp only [evalWithAnswerFn_pure, Function.update_apply, reduceCtorEq, ↓reduceIte, hsg]

private theorem evalWithAnswerFn_honest_sign_comp (href : OutputRefines) (hcomp : CompRefines)
    (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h (submission.honest sk msg)).compressions .sign =
      compBlocks h (signIdeal (sk, msg)) := by
  have hkg : (evalWithAnswerFn h (submission.run .keygen sk)).output.isSome := by
    rw [href h .keygen sk]
    change (evalWithAnswerFn h (keygenIdeal sk)).isSome = true
    rcases evalWithAnswerFn_keygenIdeal_exists h sk with ⟨pk, hpk⟩
    rw [hpk]; rfl
  exact evalWithAnswerFn_honest_sign_comp_aux submission h sk msg _ hkg (hcomp h .sign (sk, msg))

private theorem withRandomOracle_map {α β : Type} (f : α → β) (oa : OracleComp HashSpec α) :
    withRandomOracle (f <$> oa) = f <$> withRandomOracle oa := by
  simp only [withRandomOracle, simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map]

private theorem moment_of_bound (lambda budget count : Nat) (hpos : 0 < budget)
    (hle : count ≤ budget) :
    (2 : ENNReal) ^ ((lambda : ℝ) * count / budget) ≤ (2 : ENNReal) ^ lambda := by
  rw [← ENNReal.rpow_natCast]
  apply ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
  apply (div_le_iff₀ (by exact_mod_cast hpos : (0 : ℝ) < budget)).mpr
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (Nat.cast_nonneg lambda)

/-- **Compression budgets**: `E[2^(16 * N_P / B_P)] ≤ 2^16` for `.keygen` and `.sign`,
separately for every secret key. -/
theorem submission_compressionBudgets (href : OutputRefines) (hcomp : CompRefines) :
    submission.CompressionBudgets := by
  intro sk program budget hbudget
  rw [expectedValue_bind]
  apply expectedValue_le_of_le
  intro msg
  cases program with
  | verify => simp [Program.budget] at hbudget
  | keygen =>
    simp only [Program.budget, Option.some.injEq] at hbudget
    subst hbudget
    apply expectedValue_le_of_support
    intro result hr
    rw [withRandomOracle, StateT.run'_eq, support_map] at hr
    obtain ⟨⟨value, cache⟩, hc, heq⟩ := hr
    dsimp only at heq; subst heq
    obtain ⟨h, _, hh⟩ :=
      (exists_agreesWithFn_evalWithAnswerFn_eq_iff_mem_support
        (submission.honest sk msg) ∅ value).mpr ⟨cache, hc⟩
    rw [← hh, evalWithAnswerFn_honest_keygen_comp hcomp h sk msg]
    exact moment_of_bound COMPRESSION_TAIL_PARAMETER BUDGET_KEYGEN KEYGEN_BLOCKS
      (by unfold BUDGET_KEYGEN; norm_num) keygen_blocks_le
  | sign =>
    simp only [Program.budget, Option.some.injEq] at hbudget
    subst hbudget
    have hpowEq : ∀ n : Nat,
        (2 : ENNReal) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) * (n : ℝ) / BUDGET_SIGN) =
          zSign ^ n := by
      intro n
      unfold zSign
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, div_mul_eq_mul_div]
    simp_rw [hpowEq]
    have hmap1 : expectedValue (withRandomOracle (submission.honest sk msg))
          (fun r => zSign ^ (r.compressions .sign)) =
        expectedValue (withRandomOracle ((fun r => r.compressions .sign) <$> submission.honest sk msg))
          (fun n => zSign ^ n) := by
      rw [withRandomOracle_map, expectedValue_map]
    rw [hmap1]
    rw [expectedValue_withRandomOracle_congr
      ((fun r => r.compressions .sign) <$> submission.honest sk msg)
      (Prod.snd <$> countBlocks (signIdeal (sk, msg)))
      (fun h => by
        rw [evalWithAnswerFn_map, evalWithAnswerFn_map, evalWithAnswerFn_countBlocks]
        exact evalWithAnswerFn_honest_sign_comp href hcomp h sk msg)]
    have hmap2 : expectedValue (withRandomOracle (Prod.snd <$> countBlocks (signIdeal (sk, msg))))
          (fun n => zSign ^ n) = V zSign (signIdeal (sk, msg)) ∅ := by
      rw [withRandomOracle_map, expectedValue_map, withRandomOracle, StateT.run'_eq,
        expectedValue_map]
      rfl
    rw [hmap2]
    exact V_signIdeal sk msg

end ShrincsGolfCandidate.Wct5.Budgets
