import ShrincsGolfCandidate.Lib.FiniteTable
import ShrincsGolfCandidate.Lib.R97ProbBase

/-!
# EXT-15C-H · `BlindProjHGen2899.lean`: generic sampling tools for the `(H)` projection

* `sampleFnD`: an iid table with a key-dependent law, and its single-key absorb `sampleFnD_absorb`.
* `shared_eager_abs`: EXT-6's `shared_eager` for **any** hash sampler that absorbs a fresh uniform answer at each
  point of a finite superset of the footprint (not only `tableDraw`).
* `unif_fiber_split`: a uniform answer is its image under any `f` followed by a uniform point of that fiber.
-/

namespace ShrincsGolfCandidate.Lib.ProjHGen

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Lib.FiniteTable
open scoped ENNReal

set_option maxHeartbeats 1000000
set_option maxRecDepth 65536
attribute [local irreducible] footprint tableDraw extend

/-! ### 1. Key-dependent iid tables -/

def sampleFnD {α β : Type} [DecidableEq α] (L : List α) (dflt : β) (m : α → ProbComp β) : ProbComp (α → β) :=
  match L with
  | [] => pure (fun _ => dflt)
  | a :: rest => do
      let v ← m a
      let f ← sampleFnD rest dflt m
      return Function.update f a v

theorem sampleFnD_erase {α β : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup) (dflt : β)
    (m : α → ProbComp β) (a : α) (ha : a ∈ L) :
    𝒮[sampleFnD L dflt m] =
      𝒮[m a >>= fun v => sampleFnD (L.erase a) dflt m >>= fun f => pure (Function.update f a v)] := by
  induction L with
  | nil => cases ha
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hxNot, hndRest⟩
    by_cases hax : a = x
    · subst hax
      simp [sampleFnD, List.erase_cons_head]
    · have haRest : a ∈ rest := by
        rcases List.mem_cons.mp ha with rfl | hr
        · exact absurd rfl hax
        · exact hr
      have herase : (x :: rest).erase a = x :: rest.erase a := List.erase_cons_tail (by simp [Ne.symm hax])
      rw [herase]
      simp only [sampleFnD, bind_assoc, pure_bind]
      trans 𝒮[m x >>= fun vx => m a >>= fun va => sampleFnD (rest.erase a) dflt m >>= fun f =>
          pure (Function.update (Function.update f a va) x vx)]
      · apply evalSPMF_bind_congr' _; intro vx
        simpa only [bind_assoc, pure_bind] using
          ShrincsGolfCandidate.Lib.R97ProbBase.evalSPMF_bind_left (ih hndRest haRest) (fun f => pure (Function.update f x vx))
      · rw [evalSPMF_bind_bind_swap]
        apply evalSPMF_bind_congr' _; intro va
        apply evalSPMF_bind_congr' _; intro vx
        apply evalSPMF_bind_congr' _; intro f
        rw [Function.update_comm hax]

theorem sampleFnD_absorb {α β γ : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup)
    (dflt : β) (m : α → ProbComp β) (a : α) (ha : a ∈ L)
    (k : (α → β) → ProbComp γ) :
    𝒮[m a >>= fun v => sampleFnD L dflt m >>= fun f => k (Function.update f a v)] =
      𝒮[sampleFnD L dflt m >>= k] := by
  rw [ShrincsGolfCandidate.Lib.R97ProbBase.evalSPMF_bind_left (sampleFnD_erase L hnd dflt m a ha) k]
  simp only [bind_assoc, pure_bind]
  trans 𝒮[m a >>= fun v => m a >>= fun v0 => sampleFnD (L.erase a) dflt m >>= fun f =>
      k (Function.update (Function.update f a v0) a v)]
  · apply evalSPMF_bind_congr' _; intro v
    simpa only [bind_assoc, pure_bind] using
      ShrincsGolfCandidate.Lib.R97ProbBase.evalSPMF_bind_left (sampleFnD_erase L hnd dflt m a ha) (fun f => k (Function.update f a v))
  · apply evalSPMF_bind_congr' _; intro v
    have hupd : ∀ (v0 : β) (f : α → β), Function.update (Function.update f a v0) a v = Function.update f a v :=
      fun v0 f => Function.update_idem (f := f) (a := a) v0 v
    simp_rw [hupd]
    exact ShrincsGolfCandidate.Lib.R97ProbBase.evalSPMF_bind_const_of_probFailure_zero (m a) (by simp) _

/-! ### 2. `shared_eager` for any absorbing hash sampler -/

/-- `SH` absorbs a fresh uniform answer at every point of `D`. -/
def HashAbsorbs (D : Finset Query) (SH : ProbComp Hash) : Prop :=
  ∀ q ∈ D, ∀ (γ : Type) (k : Hash → ProbComp γ),
    𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun u => SH >>= fun h => k (Function.update h q u)] =
      𝒮[SH >>= k]

/-- Answer from the cache, else from `h`. -/
def overlayC (c : QueryCache HashSpec) (h : Hash) : Hash := fun r => (c r).getD (h r)

theorem overlayC_empty (h : Hash) : overlayC ∅ h = h := by
  funext r; rfl

private theorem overlayC_update (c : QueryCache HashSpec) (h : Hash) (q : Query) (hc : c q = none)
    (v : BitVec 256) : overlayC (c.cacheQuery q v) h = overlayC c (Function.update h q v) := by
  funext r
  by_cases e : r = q
  · subst e; simp [overlayC, QueryCache.cacheQuery, hc]
  · simp [overlayC, QueryCache.cacheQuery, Function.update_of_ne e]

private theorem tail_mem' {α : Type} (q : World.Domain) (k : World.Range q → OracleComp World α)
    (x : World.Range q) :
    footprint (k x) ⊆ footprint ((liftM (World.query q) : OracleComp World _) >>= k) := by
  intro r hr
  cases q with
  | inl coin => exact (mem_footprint_query_inl coin k r).mpr ⟨x, hr⟩
  | inr q => exact (mem_footprint_query_inr q k r).mpr (Or.inr ⟨x, hr⟩)

theorem shared_eager_abs {α : Type} (program : OracleComp World α) (D : Finset Query)
    (all : footprint program ⊆ D) (SH : ProbComp Hash) (hSH : HashAbsorbs D SH) (c : QueryCache HashSpec) :
    𝒮[(simulateQ shared program).run' c] = 𝒮[SH >>= fun h => simulateQ (fixed (overlayC c h)) program] := by
  classical
  induction program using OracleComp.inductionOn generalizing c with
  | pure a =>
      simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure]
      exact (ShrincsGolfCandidate.Lib.R97ProbBase.evalSPMF_bind_const_of_probFailure_zero SH (by simp) _).symm
  | query_bind q k ih =>
      have htail (x : World.Range q) := (tail_mem' q k x).trans all
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, map_bind]
      change 𝒮[(shared q).run c >>= fun u => (simulateQ shared (k u.1)).run' u.2] = _
      cases q with
      | inl coin =>
          change 𝒮[((do let v ← query (spec := unifSpec) coin; pure (v, c)) : ProbComp _) >>= _] = _
          simp only [bind_assoc, pure_bind]
          trans 𝒮[(query (spec := unifSpec) coin : ProbComp _) >>= fun v => SH >>= fun h =>
              simulateQ (fixed (overlayC c h)) (k v)]
          · apply evalSPMF_bind_congr' _
            intro v
            exact ih v (htail v) c
          · rw [evalSPMF_bind_bind_swap]
            apply evalSPMF_bind_congr' _
            intro h
            rw [simulateQ_bind, simulateQ_spec_query]
            rfl
      | inr q =>
          have hq : q ∈ D := all ((mem_footprint_query_inr q k q).mpr (Or.inl rfl))
          change 𝒮[(HashSpec.randomOracle q).run c >>= _] = _
          rw [randomOracle.run_eq]
          simp only [simulateQ_bind, simulateQ_spec_query, fixed, pure_bind]
          cases hc : c q with
          | some v =>
              simp only [pure_bind]
              have h (h0 : Hash) : overlayC c h0 q = v := by simp [overlayC, hc]
              simp_rw [h]
              exact ih v (htail v) c
          | none =>
              simp only [bind_assoc, pure_bind]
              let f : Hash → ProbComp α := fun h => simulateQ (fixed (overlayC c h)) (k (overlayC c h q))
              trans 𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v => SH >>= fun h => f (Function.update h q v)]
              · apply evalSPMF_bind_congr' _
                intro v
                rw [ih v (htail v) (c.cacheQuery q v)]
                apply evalSPMF_bind_congr' _
                intro h
                have hval : overlayC c (Function.update h q v) q = v := by simp [overlayC, hc]
                simp only [f, hval, overlayC_update c h q hc v]
              · exact hSH q hq α f

/-! ### 3. Uniform = image, then a uniform point of the fiber -/

/-- A uniform point of the fiber `f⁻¹ b` (junk `$ᵗ α` if the fiber is empty). -/
noncomputable def unifFiber {α β : Type} [Fintype α] [DecidableEq β] [SampleableType α] (f : α → β) (b : β) :
    ProbComp α := by
  classical
  exact if h : ∃ a, f a = b then
    haveI : Nonempty {a // f a = b} := ⟨⟨h.choose, h.choose_spec⟩⟩
    Subtype.val <$> @uniformSample {a // f a = b} (SampleableType.ofFintype {a // f a = b})
  else ($ᵗ α : ProbComp α)

theorem probOutput_unifFiber_self {α β : Type} [Fintype α] [DecidableEq β] [SampleableType α] (f : α → β)
    (a : α) : Pr[= a | unifFiber f (f a)] = ((Finset.univ.filter fun a' => f a' = f a).card : ℝ≥0∞)⁻¹ := by
  classical
  unfold unifFiber
  have h : ∃ a', f a' = f a := ⟨a, rfl⟩
  rw [dif_pos h]
  haveI : Nonempty {a' // f a' = f a} := ⟨⟨a, rfl⟩⟩
  have hinj := probOutput_map_injective
    (@uniformSample {a' // f a' = f a} (SampleableType.ofFintype {a' // f a' = f a}))
    (Subtype.val_injective) (⟨a, rfl⟩ : {a' // f a' = f a})
  refine hinj.trans ?_
  rw [@probOutput_uniformSample {a' // f a' = f a} (SampleableType.ofFintype {a' // f a' = f a})]
  congr 2
  rw [Fintype.card_subtype]

theorem probOutput_unifFiber_ne {α β : Type} [Fintype α] [DecidableEq β] [SampleableType α] (f : α → β)
    {a : α} {b : β} (hb : ∃ a', f a' = b) (hne : f a ≠ b) : Pr[= a | unifFiber f b] = 0 := by
  classical
  unfold unifFiber
  rw [dif_pos hb]
  rw [probOutput_map_eq_tsum_ite]
  refine ENNReal.tsum_eq_zero.mpr fun x => ?_
  rw [if_neg]
  rintro rfl
  exact hne x.2

/-- **Uniform = image, then a uniform point of its fiber.** -/
theorem unif_fiber_split {α β : Type} [Fintype α] [DecidableEq β] [SampleableType α] (f : α → β) :
    𝒮[($ᵗ α : ProbComp α)] = 𝒮[(f <$> ($ᵗ α : ProbComp α)) >>= unifFiber f] := by
  classical
  apply evalSPMF_ext; intro a
  rw [probOutput_bind_eq_tsum, tsum_eq_single (f a)]
  · rw [probOutput_unifFiber_self, probOutput_map, probEvent_uniformSample,
      probOutput_uniformSample]
    have hF : ((Finset.univ.filter fun a' => f a' = f a).card : ℝ≥0∞) ≠ 0 := by
      have : 0 < (Finset.univ.filter fun a' => f a' = f a).card :=
        Finset.card_pos.mpr ⟨a, by simp⟩
      exact_mod_cast this.ne'
    rw [div_eq_mul_inv, mul_comm ((Finset.univ.filter fun a' => f a' = f a).card : ℝ≥0∞), mul_assoc,
      ENNReal.mul_inv_cancel hF (ENNReal.natCast_ne_top _), mul_one]
  · intro b hb
    by_cases hex : ∃ a', f a' = b
    · rw [probOutput_unifFiber_ne f hex (Ne.symm hb), mul_zero]
    · rw [probOutput_map_eq_tsum_ite]
      have : ∀ x : α, (if b = f x then Pr[= x | ($ᵗ α : ProbComp α)] else 0) = 0 := by
        intro x; rw [if_neg]; rintro rfl; exact hex ⟨x, rfl⟩
      simp only [this, tsum_zero, zero_mul]

theorem unif_fiber_split_bind {α β γ : Type} [Fintype α] [DecidableEq β] [SampleableType α] (f : α → β)
    (k : α → ProbComp γ) :
    𝒮[($ᵗ α : ProbComp α) >>= k] = 𝒮[(f <$> ($ᵗ α : ProbComp α)) >>= fun b => unifFiber f b >>= k] := by
  rw [ShrincsGolfCandidate.Lib.R97ProbBase.evalSPMF_bind_left (unif_fiber_split f) k, bind_assoc]

end ShrincsGolfCandidate.Lib.ProjHGen
