import ShrincsGolfCandidate.W3.Spec.Scheme
import VCVio.EvalDist.Expectation

/-!
# Geometric Retry Stages & Lazy-RO Cache Properties

Hardened Wave 3 probability layer:
* **Astra P0 catch #1 fixed:** `InjOnRange inp T c` replaces global `Function.Injective inp`,
  matching fixed-width 3-byte WOTS+C (`< 2^24`) and 4-byte PoW (`< 2^32`) wire counters.
* `grind_mgf`, `grind_fail`, `grind_cache_frame` all proved under `InjOnRange`.
* Exact trace-projection bridges from `Spec.powGrindLoop` and `Spec.wotsGrindLoop` to `grind`.
* Universal lazy-RO theorems: `simulateQ_randomOracle_extends`, `simulateQ_randomOracle_replay`,
  `simulateQ_randomOracle_evalWithAnswerFn`, and `AvoidsQuery`.
-/

namespace ShrincsGolfCandidate.W3.Prob
open OracleComp OracleSpec ShrincsGolf OracleComp.EvalDist ShrincsGolfCandidate.W3.Spec
open scoped ENNReal

/-! ### Acceptance & rejection probabilities -/

/-- Probability that a uniform 256-bit oracle answer is accepted by `good`. -/
noncomputable def goodProb (good : BitVec 256 → Bool) : ℝ≥0∞ :=
  Pr[fun a => good a = true | ($ᵗ BitVec 256 : ProbComp (BitVec 256))]

/-- Probability that a uniform 256-bit oracle answer is rejected by `good`. -/
noncomputable def badProb (good : BitVec 256 → Bool) : ℝ≥0∞ :=
  Pr[fun a => good a = false | ($ᵗ BitVec 256 : ProbComp (BitVec 256))]

theorem goodProb_add_badProb (good : BitVec 256 → Bool) : goodProb good + badProb good = 1 := by
  have hnf : NeverFail (good <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))) := inferInstance
  have h := probOutput_true_add_false_of_neverFail
    (mx := (good <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))))
  rw [← probEvent_eq_eq_probOutput, ← probEvent_eq_eq_probOutput, probEvent_map,
    probEvent_map] at h
  exact h

/-- Averaging a two-valued functional splits by the event. -/
theorem expectedValue_ite_bool {α : Type} (mx : ProbComp α) (f : α → Bool) (a b : ℝ≥0∞) :
    expectedValue mx (fun x => if f x then a else b) =
      Pr[fun x => f x = true | mx] * a + Pr[fun x => f x = false | mx] * b := by
  rw [expectedValue_def, probEvent_eq_tsum_ite, probEvent_eq_tsum_ite,
    ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_add]
  refine tsum_congr fun x => ?_
  cases f x <;> simp

/-! ### Bounded-interval injectivity and freshness (Astra P0 catch #1) -/

/-- `inp` is injective on the retry interval `[c, c + T)`. -/
def InjOnRange (inp : ℕ → Query) (T c : ℕ) : Prop :=
  ∀ i < T, ∀ j < T, inp (c + i) = inp (c + j) → i = j

theorem InjOnRange.tail {inp : ℕ → Query} {T c : ℕ} (h : InjOnRange inp (T + 1) c) :
    InjOnRange inp T (c + 1) := by
  intro i hi j hj heq
  have h1 : c + 1 + i = c + (i + 1) := by omega
  have h2 : c + 1 + j = c + (j + 1) := by omega
  rw [h1, h2] at heq
  have := h (i + 1) (by omega) (j + 1) (by omega) heq
  omega

/-- None of the `T` inputs starting at position `c` is cached. -/
def Fresh (inp : ℕ → Query) (T c : ℕ) (σ : QueryCache HashSpec) : Prop :=
  ∀ i < T, σ (inp (c + i)) = none

theorem Fresh.head {inp : ℕ → Query} {T c : ℕ} {σ : QueryCache HashSpec}
    (h : Fresh inp (T + 1) c σ) : σ (inp c) = none := by
  simpa using h 0 (Nat.succ_pos T)

theorem Fresh.tail {inp : ℕ → Query} {T c : ℕ} (hinj : InjOnRange inp (T + 1) c)
    {σ : QueryCache HashSpec} (h : Fresh inp (T + 1) c σ) (u : BitVec 256) :
    Fresh inp T (c + 1) (σ.cacheQuery (inp c) u) := by
  intro i hi
  have hne : inp (c + 1 + i) ≠ inp c := by
    intro heq
    have h1 : c + 1 + i = c + (i + 1) := by omega
    rw [h1] at heq
    have := hinj (i + 1) (by omega) 0 (Nat.succ_pos T) (by simpa using heq)
    omega
  rw [QueryCache.cacheQuery_of_ne σ u hne]
  have h1 := h (i + 1) (by omega)
  have e : c + 1 + i = c + (i + 1) := by omega
  rw [e]; exact h1

/-! ### Bounded retry combinator `grind` -/

/-- Bounded retry: query `inp c, inp (c+1), …` for at most `T` trials. -/
def grind (inp : ℕ → Query) (good : BitVec 256 → Bool) : ℕ → ℕ → OracleComp HashSpec (Bool × ℕ)
  | 0, _ => pure (false, 0)
  | T + 1, c => do
      let a ← HashSpec.query (inp c)
      if good a then pure (true, 1) else do
        let r ← grind inp good T (c + 1)
        pure (r.1, r.2 + 1)

theorem run_grind_succ (inp : ℕ → Query) (good : BitVec 256 → Bool) (T c : ℕ)
    (σ : QueryCache HashSpec) (h : σ (inp c) = none) :
    (simulateQ HashSpec.randomOracle (grind inp good (T + 1) c)).run σ =
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun u =>
        if good u then pure ((true, 1), σ.cacheQuery (inp c) u)
        else (fun r => ((r.1.1, r.1.2 + 1), r.2)) <$>
          (simulateQ HashSpec.randomOracle (grind inp good T (c + 1))).run
            (σ.cacheQuery (inp c) u) := by
  simp [grind, StateT.run_bind, h]
  refine bind_congr fun u => ?_
  split <;> simp

/-- **Geometric moment bound (finite-interval injectivity).** -/
theorem grind_mgf (inp : ℕ → Query) (good : BitVec 256 → Bool)
    (z G : ℝ≥0∞) (hG1 : 1 ≤ G) (hG : goodProb good * z + badProb good * (z * G) ≤ G) :
    ∀ (T c : ℕ) (σ : QueryCache HashSpec),
      InjOnRange inp T c → Fresh inp T c σ →
      expectedValue ((simulateQ HashSpec.randomOracle (grind inp good T c)).run σ)
        (fun r => z ^ r.1.2) ≤ G := by
  intro T
  induction T with
  | zero =>
      intro c σ _ _
      simpa [grind] using hG1
  | succ T ih =>
      intro c σ hinj hf
      rw [run_grind_succ inp good T c σ hf.head, expectedValue_bind]
      calc expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (fun u =>
              expectedValue (if good u then pure ((true, 1), σ.cacheQuery (inp c) u)
                else (fun r => ((r.1.1, r.1.2 + 1), r.2)) <$>
                  (simulateQ HashSpec.randomOracle (grind inp good T (c + 1))).run
                    (σ.cacheQuery (inp c) u)) (fun r => z ^ r.1.2))
          ≤ expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256))
              (fun u => if good u then z else z * G) := by
            refine expectedValue_mono _ fun u => ?_
            cases hg : good u
            · simp only [Bool.false_eq_true, if_false, expectedValue_map, pow_succ]
              calc expectedValue ((simulateQ HashSpec.randomOracle (grind inp good T (c + 1))).run
                      (σ.cacheQuery (inp c) u)) (fun x => z ^ x.1.2 * z)
                  = expectedValue ((simulateQ HashSpec.randomOracle (grind inp good T (c + 1))).run
                      (σ.cacheQuery (inp c) u)) (fun x => z ^ x.1.2) * z := by
                    rw [expectedValue_def, expectedValue_def, ← ENNReal.tsum_mul_right]
                    exact tsum_congr fun x => by ring
                _ ≤ G * z := by gcongr; exact ih (c + 1) _ hinj.tail (hf.tail hinj u)
                _ = z * G := mul_comm _ _
            · simp
        _ = goodProb good * z + badProb good * (z * G) := by
            rw [expectedValue_ite_bool]; rfl
        _ ≤ G := hG

/-- **Exact failure probability (finite-interval injectivity).** -/
theorem grind_fail (inp : ℕ → Query) (good : BitVec 256 → Bool) :
    ∀ (T c : ℕ) (σ : QueryCache HashSpec),
      InjOnRange inp T c → Fresh inp T c σ →
      Pr[fun r => r.1.1 = false | (simulateQ HashSpec.randomOracle (grind inp good T c)).run σ]
        = badProb good ^ T := by
  intro T
  induction T with
  | zero => intro c σ _ _; simp [grind]
  | succ T ih =>
      intro c σ hinj hf
      rw [run_grind_succ inp good T c σ hf.head, probEvent_bind_eq_expectedValue]
      have : (fun u => Pr[fun r => r.1.1 = false |
            (if good u then pure ((true, 1), σ.cacheQuery (inp c) u)
              else (fun r => ((r.1.1, r.1.2 + 1), r.2)) <$>
                (simulateQ HashSpec.randomOracle (grind inp good T (c + 1))).run
                  (σ.cacheQuery (inp c) u))]) =
          fun u => if good u then 0 else badProb good ^ T := by
        funext u
        cases hg : good u
        · simp only [Bool.false_eq_true, if_false, probEvent_map]
          exact ih (c + 1) _ hinj.tail (hf.tail hinj u)
        · simp
      rw [this, expectedValue_ite_bool, pow_succ, mul_zero, zero_add, mul_comm]
      rfl

/-- A fresh stage modifies the cache only at its own inputs. -/
theorem grind_cache_frame (inp : ℕ → Query) (good : BitVec 256 → Bool) :
    ∀ (T c : ℕ) (σ : QueryCache HashSpec),
      InjOnRange inp T c → Fresh inp T c σ →
      ∀ r ∈ support ((simulateQ HashSpec.randomOracle (grind inp good T c)).run σ),
        ∀ t, (∀ i < T, t ≠ inp (c + i)) → r.2 t = σ t := by
  intro T
  induction T with
  | zero => intro c σ _ _ r hr t _; simp [grind] at hr; subst hr; rfl
  | succ T ih =>
      intro c σ hinj hf r hr t ht
      rw [run_grind_succ inp good T c σ hf.head] at hr
      simp only [support_bind, Set.mem_iUnion] at hr
      obtain ⟨u, -, hr⟩ := hr
      have hne : t ≠ inp c := by simpa using ht 0 (Nat.succ_pos T)
      have hcache : (σ.cacheQuery (inp c) u) t = σ t := QueryCache.cacheQuery_of_ne σ u hne
      cases hg : good u
      · simp only [hg, Bool.false_eq_true, if_false, support_map, Set.mem_image] at hr
        obtain ⟨r', hr', rfl⟩ := hr
        rw [ih (c + 1) _ hinj.tail (hf.tail hinj u) r' hr' t (fun i hi => by
          have := ht (i + 1) (by omega)
          rwa [show c + (i + 1) = c + 1 + i by omega] at this), hcache]
      · simp only [hg, if_true, support_pure, Set.mem_singleton_iff] at hr
        subst hr; exact hcache

/-! ### Exact bridges from `Spec.hmsgGrindLoop` and `Spec.wotsGrindLoop` to `grind` -/

theorem hmsgGrindLoop_map_eq_grind (msg : Message) (rlo : Bytes 16) (rhi : BitVec 4) (T : ℕ) :
    ∀ c : ℕ,
      (fun x : Option (ℕ × BitVec 256) × ℕ => (x.1.isSome, x.2)) <$>
        hmsgGrindLoop msg rlo rhi T c =
      grind (fun k => qHmsg rlo (rhcOf rhi k) msg) cpAccept T c := by
  induction T with
  | zero => intro c; simp [hmsgGrindLoop, grind]
  | succ T ih =>
      intro c
      simp only [hmsgGrindLoop, grind, hashHmsg, map_bind]
      refine bind_congr fun d => ?_
      split_ifs
      · simp
      · simp only [map_bind, map_pure]
        have h := ih (c + 1)
        rw [← h, map_eq_bind_pure_comp, bind_assoc]
        simp only [Function.comp_def, pure_bind]

theorem wotsGrindLoop_map_eq_grind (layer : Fin 5) (treeIdx leafIdx : ℕ) (msgRoot : Bytes 16)
    (T : ℕ) :
    ∀ c : ℕ,
      (fun x : Option (Bytes 3 × BitVec 256) × ℕ => (x.1.isSome, x.2)) <$>
        wotsGrindLoop layer treeIdx leafIdx msgRoot T c =
      grind (fun k => qDigestC (layerByte layer) (addr48 treeIdx) (addr16 leafIdx) msgRoot
        (BitVec.ofNat 24 k)) wotsDigestGood T c := by
  induction T with
  | zero => intro c; simp [wotsGrindLoop, grind]
  | succ T ih =>
      intro c
      simp only [wotsGrindLoop, grind, hashDigestC, map_bind]
      refine bind_congr fun d => ?_
      split_ifs
      · simp
      · simp only [map_bind, map_pure]
        have h := ih (c + 1)
        rw [← h, map_eq_bind_pure_comp, bind_assoc]
        simp only [Function.comp_def, pure_bind]

theorem injOnRange_qHmsg (msg : Message) (rlo : Bytes 16) (rhi : BitVec 4) :
    InjOnRange (fun k => qHmsg rlo (rhcOf rhi k) msg) T_CPORS 0 := by
  intro i hi j hj heq
  have hT : T_CPORS < 2 ^ 28 := Nat.lt_of_lt_of_le t_cpors_lt_ctr.1 t_cpors_lt_ctr.2
  have hi' : i < 2 ^ 28 := Nat.lt_trans (by simpa using hi) hT
  have hj' : j < 2 ^ 28 := Nat.lt_trans (by simpa using hj) hT
  have h0 := (qHmsg_inj.mp heq).2.1
  simp only [Nat.zero_add] at h0
  exact rhcOf_ctr_inj hi' hj' h0

theorem injOnRange_qDigestC (layer : Fin 5) (treeIdx leafIdx : ℕ) (msgRoot : Bytes 16) :
    InjOnRange (fun k => qDigestC (layerByte layer) (addr48 treeIdx) (addr16 leafIdx) msgRoot
      (BitVec.ofNat 24 k)) T_WOTS 0 := by
  intro i hi j hj heq
  have hT : T_WOTS < 2 ^ 24 := Nat.lt_trans t_wots_lt_u23 (by decide)
  have hi' : 0 + i < 2 ^ 24 := Nat.lt_trans (by simpa using hi) hT
  have hj' : 0 + j < 2 ^ 24 := Nat.lt_trans (by simpa using hj) hT
  have := (qDigestC_ctr_inj hi' hj' heq).2.2.2.2
  omega

/-! ### Universal lazy-RO cache monotonicity, frame, replay, and `evalWithAnswerFn` soundness -/

/-- `σ₂` agrees with `σ₁` on every query cached in `σ₁`. -/
def CacheExtends (σ₁ σ₂ : QueryCache HashSpec) : Prop :=
  ∀ q u, σ₁ q = some u → σ₂ q = some u

theorem CacheExtends.refl (σ : QueryCache HashSpec) : CacheExtends σ σ :=
  fun _ _ h => h

theorem CacheExtends.trans {σ₁ σ₂ σ₃ : QueryCache HashSpec}
    (h12 : CacheExtends σ₁ σ₂) (h23 : CacheExtends σ₂ σ₃) : CacheExtends σ₁ σ₃ :=
  fun q u h => h23 q u (h12 q u h)

theorem CacheExtends.cacheQuery {σ : QueryCache HashSpec} {t : Query} (hnone : σ t = none)
    (u : BitVec 256) : CacheExtends σ (σ.cacheQuery t u) := by
  intro q v hq
  have hne : q ≠ t := by intro heq; subst heq; simp [hnone] at hq
  rw [QueryCache.cacheQuery_of_ne σ u hne]; exact hq

/-- Running any `OracleComp HashSpec` under `HashSpec.randomOracle` extends the cache monotonically. -/
theorem simulateQ_randomOracle_extends {α : Type} (c : OracleComp HashSpec α) :
    ∀ (σ : QueryCache HashSpec) (r : α × QueryCache HashSpec),
      r ∈ support ((simulateQ HashSpec.randomOracle c).run σ) →
      CacheExtends σ r.2 := by
  induction c using OracleComp.inductionOn with
  | pure x =>
      intro σ r hr
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
      subst hr
      exact CacheExtends.refl σ
  | query_bind t k ih =>
      intro σ r hr
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at hr
      cases hσ : σ t with
      | some u =>
          rw [QueryImpl.withCaching_run_some _ hσ, pure_bind] at hr
          exact ih u σ r hr
      | none =>
          rw [randomOracle.run_eq, hσ, bind_assoc] at hr
          simp only [pure_bind, support_bind, Set.mem_iUnion] at hr
          obtain ⟨u, -, hr'⟩ := hr
          exact (CacheExtends.cacheQuery hσ u).trans (ih u _ r hr')

/-- **Deterministic replay under cache extension:** once `(a, σ₁)` is realized in the support of
running `c` from `σ₀`, running `c` from ANY cache `σ'` extending `σ₁` returns `pure (a, σ')`
deterministically (zero fresh randomness, zero cache writes). -/
theorem simulateQ_randomOracle_replay {α : Type} (c : OracleComp HashSpec α) :
    ∀ (σ₀ : QueryCache HashSpec) (a : α) (σ₁ : QueryCache HashSpec),
      (a, σ₁) ∈ support ((simulateQ HashSpec.randomOracle c).run σ₀) →
      ∀ (σ' : QueryCache HashSpec), CacheExtends σ₁ σ' →
      (simulateQ HashSpec.randomOracle c).run σ' = pure (a, σ') := by
  induction c using OracleComp.inductionOn with
  | pure x =>
      intro σ₀ a σ₁ hr σ' _
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at hr
      rcases hr with ⟨rfl, rfl⟩
      simp [simulateQ_pure, StateT.run_pure]
  | query_bind t k ih =>
      intro σ₀ a σ₁ hr σ' hext
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at hr ⊢
      cases hσ : σ₀ t with
      | some u =>
          rw [QueryImpl.withCaching_run_some _ hσ, pure_bind] at hr
          have hσ₁ : σ₁ t = some u := simulateQ_randomOracle_extends (k u) σ₀ (a, σ₁) hr t u hσ
          have hσ' : σ' t = some u := hext t u hσ₁
          rw [QueryImpl.withCaching_run_some _ hσ', pure_bind]
          exact ih u σ₀ a σ₁ hr σ' hext
      | none =>
          rw [randomOracle.run_eq, hσ, bind_assoc] at hr
          simp only [pure_bind, support_bind, Set.mem_iUnion] at hr
          obtain ⟨u, -, hr'⟩ := hr
          have hcached : (σ₀.cacheQuery t u) t = some u := QueryCache.cacheQuery_self σ₀ t u
          have hσ₁ : σ₁ t = some u :=
            simulateQ_randomOracle_extends (k u) (σ₀.cacheQuery t u) (a, σ₁) hr' t u hcached
          have hσ' : σ' t = some u := hext t u hσ₁
          rw [QueryImpl.withCaching_run_some _ hσ', pure_bind]
          exact ih u (σ₀.cacheQuery t u) a σ₁ hr' σ' hext

/-- **Soundness against total `Hash`:** if `(a, σ₁)` is realized in the support of running `c`
from `σ₀`, then for ANY total oracle `H : Hash` agreeing with `σ₁`, `evalWithAnswerFn H c = a`. -/
theorem simulateQ_randomOracle_evalWithAnswerFn {α : Type} (c : OracleComp HashSpec α) :
    ∀ (σ₀ : QueryCache HashSpec) (a : α) (σ₁ : QueryCache HashSpec),
      (a, σ₁) ∈ support ((simulateQ HashSpec.randomOracle c).run σ₀) →
      ∀ (H : Hash), (∀ q u, σ₁ q = some u → H q = u) →
      evalWithAnswerFn H c = a := by
  induction c using OracleComp.inductionOn with
  | pure x =>
      intro σ₀ a σ₁ hr _ _
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at hr
      rcases hr with ⟨rfl, rfl⟩
      simp [evalWithAnswerFn_pure]
  | query_bind t k ih =>
      intro σ₀ a σ₁ hr H hH
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at hr
      rw [evalWithAnswerFn_bind,
        show evalWithAnswerFn H (liftM (HashSpec.query t)) = H t from simulateQ_spec_query H t]
      cases hσ : σ₀ t with
      | some u =>
          rw [QueryImpl.withCaching_run_some _ hσ, pure_bind] at hr
          have hσ₁ : σ₁ t = some u := simulateQ_randomOracle_extends (k u) σ₀ (a, σ₁) hr t u hσ
          have hHt : H t = u := hH t u hσ₁
          rw [hHt]
          exact ih u σ₀ a σ₁ hr H hH
      | none =>
          rw [randomOracle.run_eq, hσ, bind_assoc] at hr
          simp only [pure_bind, support_bind, Set.mem_iUnion] at hr
          obtain ⟨u, -, hr'⟩ := hr
          have hcached : (σ₀.cacheQuery t u) t = some u := QueryCache.cacheQuery_self σ₀ t u
          have hσ₁ : σ₁ t = some u :=
            simulateQ_randomOracle_extends (k u) (σ₀.cacheQuery t u) (a, σ₁) hr' t u hcached
          have hHt : H t = u := hH t u hσ₁
          rw [hHt]
          exact ih u (σ₀.cacheQuery t u) a σ₁ hr' H hH

/-- A computation whose queries never equal `q` preserves `σ q`. -/
def AvoidsQuery (q : Query) {α : Type} (c : OracleComp HashSpec α) : Prop :=
  ∀ (σ : QueryCache HashSpec) (r : α × QueryCache HashSpec),
    r ∈ support ((simulateQ HashSpec.randomOracle c).run σ) → r.2 q = σ q

theorem avoidsQuery_pure (q : Query) {α : Type} (x : α) : AvoidsQuery q (pure x) := by
  intro σ r hr
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
  subst hr; rfl

theorem avoidsQuery_query {q t : Query} (hne : q ≠ t) :
    AvoidsQuery q (HashSpec.query t) := by
  intro σ r hr
  rw [simulateQ_spec_query] at hr
  cases hσ : σ t with
  | some u =>
      rw [QueryImpl.withCaching_run_some _ hσ, support_pure, Set.mem_singleton_iff] at hr
      subst hr; rfl
  | none =>
      rw [randomOracle.run_eq, hσ] at hr
      simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hr
      obtain ⟨u, -, rfl⟩ := hr
      exact QueryCache.cacheQuery_of_ne σ u hne

theorem avoidsQuery_bind {q : Query} {α β : Type} {c : OracleComp HashSpec α}
    {f : α → OracleComp HashSpec β}
    (hc : AvoidsQuery q c) (hf : ∀ a, AvoidsQuery q (f a)) :
    AvoidsQuery q (c >>= f) := by
  intro σ r hr
  simp only [simulateQ_bind, StateT.run_bind, support_bind, Set.mem_iUnion] at hr
  obtain ⟨⟨a, σ₁⟩, h1, h2⟩ := hr
  exact (hf a σ₁ r h2).trans (hc σ (a, σ₁) h1)

theorem avoidsQuery_map {q : Query} {α β : Type} {c : OracleComp HashSpec α} (g : α → β)
    (hc : AvoidsQuery q c) : AvoidsQuery q (g <$> c) := by
  rw [map_eq_bind_pure_comp]
  exact avoidsQuery_bind hc fun _ => avoidsQuery_pure q _

theorem avoidsQuery_of_tag_ne {q t : Query} (hne : queryTag q ≠ queryTag t) :
    AvoidsQuery q (HashSpec.query t) :=
  avoidsQuery_query (query_ne_of_tag_ne hne)

end ShrincsGolfCandidate.W3.Prob
