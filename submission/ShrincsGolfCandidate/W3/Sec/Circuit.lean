import ShrincsGolfCandidate.W3.Sec.Events

/-!
# Wave 3 Lazy-RO DAG Pre-Planting, Conditional CPORS Tape Coupling, and Trace Risk Bounds

Clean-room VCVio primitives connecting a concrete Wave 3 (`B2`) specification's lazy random
oracle execution to the blind / pre-sampled-tape distribution in `Events`:

1. `preplant_one_query` / `PlantPlan` / `preplant_plan_eq`:
   Pre-sampling any adaptive DAG of uncached `HashSpec` queries preserves the exact `evalSPMF`
   distribution of `worldOracle`.
2. `condIdxDist` / `condIdx_resample_eq` / `splitHmsg_sample_eq` / `condHmsg_sample_eq`:
   Exact factoring of uniform `BitVec 256` into `(pos, powBits, idx, h, rest)` AND exact
   conditional-index resampling through `powOk pv && idxAccept idxRaw` — enabling exact
   pre-sampling of `sampleDigestTape (condIdxDist idxAccept hne) N_LIFE` with zero
   approximation error and zero dependence on `octSize` combinatorics.
3. `step_flag_le` / `probe_flag_le`:
   Direct adaptive trace fee bounds via `Advance.amortized_flag_le` with zero potential.
4. `cacheOfTable` / `preplant_table_eq` / `splitTableEquiv` / `uniform_splitTable`:
   Topological full-table pre-planting for acyclic circuit DAGs.
-/

namespace ShrincsGolfCandidate.W3.Sec.Circuit

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.W3.Sec.FtsCoverage
open ShrincsGolfCandidate.W3.Sec.Occupancy
open ShrincsGolfCandidate.W3.Sec.Advance
open ShrincsGolfCandidate.W3.Sec.BlindCore
open ShrincsGolfCandidate.W3.Sec.Events
open scoped ENNReal
set_option linter.constructorNameAsVariable false

/-! ### 1. Lazy-RO Adaptive DAG Pre-Planting (`preplant_one_query` & `PlantPlan`) -/

private theorem evalSPMF_bind_ignore {β γ : Type} (p : ProbComp β) [NeverFail p] (q : ProbComp γ) :
    𝒮[p >>= fun _ => q] = 𝒮[q] := by
  rw [evalSPMF_ext_iff]
  intro z
  simp [probOutput_bind_const]

private theorem evalSPMF_bind_congr {α β : Type} (p : ProbComp α) (k₁ k₂ : α → ProbComp β)
    (h : ∀ x, 𝒮[k₁ x] = 𝒮[k₂ x]) :
    𝒮[p >>= k₁] = 𝒮[p >>= k₂] := by
  rw [evalSPMF_bind, evalSPMF_bind]; congr 1; funext x; exact h x

private theorem evalSPMF_bind_congr_left {α β : Type} {p₁ p₂ : ProbComp α}
    (hp : 𝒮[p₁] = 𝒮[p₂]) (k : α → ProbComp β) :
    𝒮[p₁ >>= k] = 𝒮[p₂ >>= k] := by
  rw [evalSPMF_bind, hp, ← evalSPMF_bind]

private theorem cacheQuery_comm (σ : QueryCache HashSpec) {q₁ q₂ : Query} (hne : q₁ ≠ q₂)
    (y₁ y₂ : BitVec 256) :
    (σ.cacheQuery q₁ y₁).cacheQuery q₂ y₂ = (σ.cacheQuery q₂ y₂).cacheQuery q₁ y₁ := by
  funext r
  by_cases h2 : r = q₂
  · subst h2
    simp [QueryCache.cacheQuery_of_ne _ _ hne.symm]
  · by_cases h1 : r = q₁
    · subst h1
      simp [QueryCache.cacheQuery_of_ne _ _ hne]
    · simp [QueryCache.cacheQuery_of_ne _ _ h1, QueryCache.cacheQuery_of_ne _ _ h2]

theorem preplant_one_query {α : Type} (p : OracleComp World α) :
    ∀ (σ : QueryCache HashSpec) (q : Query), σ q = none →
      𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
          Prod.fst <$> (simulateQ worldOracle p).run (σ.cacheQuery q y)] =
      𝒮[Prod.fst <$> (simulateQ worldOracle p).run σ] := by
  induction p using OracleComp.inductionOn with
  | pure a =>
      intro σ q _
      simp only [simulateQ_pure, StateT.run_pure, map_pure]
      exact evalSPMF_bind_ignore ($ᵗ BitVec 256) (pure a)
  | query_bind w k ih =>
      intro σ q hf
      simp only [run_simulateQ_query_bind, map_bind]
      cases w with
      | inl n =>
          have hstep (s : QueryCache HashSpec) :
              (worldOracle (.inl n)).run s =
                (fun u => (u, s)) <$> (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp _) := rfl
          simp_rw [hstep, bind_map_left]
          rw [evalSPMF_bind_bind_swap]
          simp only [evalSPMF_bind]
          congr 1; funext u
          simpa only [evalSPMF_bind] using ih u σ q hf
      | inr r =>
          have hstep (s : QueryCache HashSpec) :
              (worldOracle (.inr r)).run s = (HashSpec.randomOracle r).run s := rfl
          simp_rw [hstep, randomOracle.run_eq]
          by_cases heq : r = q
          · subst heq
            have hhit (y : BitVec 256) : (σ.cacheQuery r y) r = some y := by simp
            simp only [hhit, hf, pure_bind, bind_assoc]
          · cases hr : σ r with
            | some v =>
                have hsome (y : BitVec 256) : (σ.cacheQuery q y) r = some v := by
                  rw [QueryCache.cacheQuery_of_ne σ y heq, hr]
                simp_rw [hsome, pure_bind]
                exact ih v σ q hf
            | none =>
                have hnone (y : BitVec 256) : (σ.cacheQuery q y) r = none := by
                  rw [QueryCache.cacheQuery_of_ne σ y heq, hr]
                simp_rw [hnone, bind_assoc, pure_bind]
                rw [evalSPMF_bind_bind_swap]
                simp only [evalSPMF_bind]
                congr 1; funext v
                have hcomm (y : BitVec 256) :
                    (σ.cacheQuery q y).cacheQuery r v = (σ.cacheQuery r v).cacheQuery q y :=
                  cacheQuery_comm σ (Ne.symm heq) y v
                simp_rw [hcomm]
                have hf' : (σ.cacheQuery r v) q = none := by
                  rw [QueryCache.cacheQuery_of_ne σ v (Ne.symm heq), hf]
                simpa only [evalSPMF_bind] using ih v (σ.cacheQuery r v) q hf'

inductive PlantPlan : QueryCache HashSpec → Type where
  | done {σ : QueryCache HashSpec} : PlantPlan σ
  | plant {σ : QueryCache HashSpec} (q : Query) (hf : σ q = none)
      (next : (y : BitVec 256) → PlantPlan (σ.cacheQuery q y)) : PlantPlan σ

def PlantPlan.sample : {σ : QueryCache HashSpec} → PlantPlan σ → ProbComp (QueryCache HashSpec)
  | σ, .done => pure σ
  | _, .plant _ _ next => ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => (next y).sample

theorem preplant_plan_eq {α : Type} (p : OracleComp World α) :
    ∀ {σ : QueryCache HashSpec} (plan : PlantPlan σ),
      𝒮[plan.sample >>= fun σ' => Prod.fst <$> (simulateQ worldOracle p).run σ'] =
      𝒮[Prod.fst <$> (simulateQ worldOracle p).run σ] := by
  intro σ plan
  induction plan with
  | done =>
      simp [PlantPlan.sample]
  | @plant σ₀ q hf next ih =>
      simp only [PlantPlan.sample, bind_assoc]
      have hstep :
          𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
              (next y).sample >>= fun σ' => Prod.fst <$> (simulateQ worldOracle p).run σ'] =
          𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
              Prod.fst <$> (simulateQ worldOracle p).run (σ₀.cacheQuery q y)] := by
        simp only [evalSPMF_bind]
        congr 1; funext y
        simpa only [evalSPMF_bind] using ih y
      exact hstep.trans (preplant_one_query p σ₀ q hf)

/-! ### 2. Conditional CPORS Index Distribution & Exact `H_msg` Field Factoring -/

private theorem evalSPMF_prod_uniform {α β : Type} [Fintype α] [Fintype β]
    [SampleableType α] [SampleableType β] [SampleableType (α × β)] :
    𝒮[do let a ← ($ᵗ α : ProbComp α); let b ← ($ᵗ β : ProbComp β); pure (a, b)] =
    𝒮[($ᵗ (α × β) : ProbComp (α × β))] := by
  classical
  rw [evalSPMF_ext_iff]; intro ⟨a, b⟩
  simp only [probOutput_bind_eq_tsum, probOutput_pure, probOutput_uniformSample,
    Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) (Or.inl (ENNReal.natCast_ne_top _))]
  rw [tsum_eq_single a]
  · rw [tsum_eq_single b]
    · simp
    · intro y hy; simp [hy.symm]
  · intro x hx
    have h0 : ∀ y : β, ((Fintype.card β : ENNReal)⁻¹ *
        if (a, b) = (x, y) then (1 : ENNReal) else 0) = 0 := by
      intro y
      have hne : (a, b) ≠ (x, y) := fun h => hx (Prod.mk.inj h).1.symm
      simp [hne]
    simp_rw [h0]
    simp

private theorem tsum_ite_const {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] (c : ENNReal) :
    (∑' x : α, if P x then c else 0) = (Fintype.card {x : α // P x} : ENNReal) * c := by
  rw [tsum_fintype, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Fintype.card_subtype]

/-- Polymorphic conditional uniform distribution over `{s : α // accept s = true}`. -/
noncomputable def condUniform {α : Type} [Fintype α] (accept : α → Bool)
    (hne : ∃ s, accept s = true) : ProbComp α := by
  classical
  let β := {s : α // accept s = true}
  have hpos : 0 < Fintype.card β := Fintype.card_pos_iff.mpr ⟨⟨hne.choose, hne.choose_spec⟩⟩
  let e : β ≃ Fin ((Fintype.card β - 1) + 1) :=
    (Fintype.equivFin β).trans (finCongr (Nat.sub_add_cancel hpos).symm)
  exact (fun i => (e.symm i).1) <$> ($ᵗ Fin ((Fintype.card β - 1) + 1) : ProbComp _)

instance condUniform_neverFail {α : Type} [Fintype α] (accept : α → Bool)
    (hne : ∃ s, accept s = true) : NeverFail (condUniform accept hne) := by
  classical
  unfold condUniform
  infer_instance

private theorem probOutput_condUniform {α : Type} [Fintype α] [DecidableEq α] (accept : α → Bool)
    (hne : ∃ s, accept s = true) (s : α) :
    Pr[= s | condUniform accept hne] =
      if accept s then
        (Fintype.card {x : α // accept x = true} : ENNReal)⁻¹
      else 0 := by
  classical
  let β := {x : α // accept x = true}
  have hpos : 0 < Fintype.card β := Fintype.card_pos_iff.mpr ⟨⟨hne.choose, hne.choose_spec⟩⟩
  let e : β ≃ Fin ((Fintype.card β - 1) + 1) :=
    (Fintype.equivFin β).trans (finCongr (Nat.sub_add_cancel hpos).symm)
  have hdef : condUniform accept hne =
      (fun i => (e.symm i).1) <$> ($ᵗ Fin ((Fintype.card β - 1) + 1) : ProbComp _) := rfl
  rw [hdef, probOutput_map_eq_tsum_ite]
  by_cases hs : accept s = true
  · rw [if_pos hs]
    rw [tsum_eq_single (e ⟨s, hs⟩)]
    · rw [Equiv.symm_apply_apply, if_pos rfl, probOutput_uniformSample, Fintype.card_fin,
        Nat.sub_add_cancel hpos]
    · intro i hi
      have hne' : s ≠ (e.symm i).1 := by
        intro h
        apply hi
        have hsub : (⟨s, hs⟩ : β) = e.symm i := Subtype.ext h
        exact (e.eq_symm_apply.mp hsub).symm
      rw [if_neg hne']
  · rw [if_neg hs]
    have hz : ∀ i : Fin ((Fintype.card β - 1) + 1),
        (if s = (e.symm i).1 then Pr[= i | ($ᵗ Fin ((Fintype.card β - 1) + 1) : ProbComp _)] else 0) = 0 := by
      intro i
      have hne' : s ≠ (e.symm i).1 := fun h => hs (h ▸ (e.symm i).2)
      rw [if_neg hne']
    simp_rw [hz]
    exact tsum_zero

private theorem condUniform_resample_eq {α : Type} [Fintype α] [DecidableEq α] [SampleableType α]
    (accept : α → Bool) (hne : ∃ s, accept s = true) (b : Bool) :
    𝒮[do let x ← ($ᵗ α : ProbComp α)
         if b && accept x then
           condUniform accept hne
         else
           pure x] =
    𝒮[($ᵗ α : ProbComp α)] := by
  cases b with
  | false =>
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_pure]
  | true =>
      simp only [Bool.true_and]
      rw [evalSPMF_ext_iff]
      intro s
      rw [probOutput_bind_eq_tsum, probOutput_uniformSample]
      have hSpos : 0 < Fintype.card {x : α // accept x = true} :=
        Fintype.card_pos_iff.mpr ⟨⟨hne.choose, hne.choose_spec⟩⟩
      have hSne : (Fintype.card {x : α // accept x = true} : ENNReal) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt hSpos)
      have hStop : (Fintype.card {x : α // accept x = true} : ENNReal) ≠ ⊤ :=
        ENNReal.natCast_ne_top _
      by_cases hs : accept s = true
      · have hterm : ∀ x : α,
            Pr[= x | ($ᵗ α : ProbComp α)] *
              Pr[= s | if accept x = true then condUniform accept hne else pure x] =
            if accept x = true then
              (Fintype.card α : ENNReal)⁻¹ * (Fintype.card {x : α // accept x = true} : ENNReal)⁻¹
            else 0 := by
          intro x
          rw [probOutput_uniformSample]
          by_cases hx : accept x = true
          · rw [if_pos hx, if_pos hx, probOutput_condUniform, if_pos hs]
          · have hne' : s ≠ x := fun h => hx (h ▸ hs)
            rw [if_neg hx, if_neg hx, probOutput_pure, if_neg hne', mul_zero]
        simp_rw [hterm]
        rw [tsum_ite_const, ← mul_assoc, mul_comm (Fintype.card {x : α // accept x = true} : ENNReal),
          mul_assoc, ENNReal.mul_inv_cancel hSne hStop, mul_one]
      · have hterm : ∀ x : α,
            Pr[= x | ($ᵗ α : ProbComp α)] *
              Pr[= s | if accept x = true then condUniform accept hne else pure x] =
            if x = s then (Fintype.card α : ENNReal)⁻¹ else 0 := by
          intro x
          rw [probOutput_uniformSample]
          by_cases hx : accept x = true
          · have hne' : x ≠ s := fun h => hs (h ▸ hx)
            rw [if_pos hx, if_neg hne', probOutput_condUniform, if_neg hs, mul_zero]
          · rw [if_neg hx, probOutput_pure]
            by_cases hxs : x = s
            · subst hxs; rw [if_pos rfl, if_pos rfl, mul_one]
            · rw [if_neg (Ne.symm hxs), if_neg hxs, mul_zero]
        simp_rw [hterm]
        rw [tsum_eq_single s]
        · rw [if_pos rfl]
        · intro x hx; rw [if_neg hx]

/-- Uniform distribution over accepting `CporsIdx` tuples `{s // idxAccept s = true}`. -/
noncomputable def condIdxDist (idxAccept : CporsIdx → Bool)
    (hne : ∃ s, idxAccept s = true) : ProbComp CporsIdx :=
  condUniform idxAccept hne

instance condIdxDist_neverFail (idxAccept : CporsIdx → Bool)
    (hne : ∃ s, idxAccept s = true) : NeverFail (condIdxDist idxAccept hne) :=
  condUniform_neverFail idxAccept hne

/-- **Exact conditional-index resampling identity** for `CporsIdx`. -/
theorem condIdx_resample_eq (idxAccept : CporsIdx → Bool)
    (hne : ∃ s, idxAccept s = true) (b : Bool) :
    𝒮[do let idxRaw ← ($ᵗ CporsIdx : ProbComp CporsIdx)
         if b && idxAccept idxRaw then
           condIdxDist idxAccept hne
         else
           pure idxRaw] =
    𝒮[($ᵗ CporsIdx : ProbComp CporsIdx)] :=
  condUniform_resample_eq idxAccept hne b

/-- Independent 5-field uniform factoring of `BitVec 256` via any `split`. -/
theorem splitHmsg_sample_eq
    (split : BitVec 256 ≃ Pos × BitVec 16 × CporsIdx × CporsH × BitVec 35) :
    𝒮[do let pv ← ($ᵗ BitVec 16 : ProbComp (BitVec 16))
         let idx ← ($ᵗ CporsIdx : ProbComp CporsIdx)
         let rest ← ($ᵗ BitVec 35 : ProbComp (BitVec 35))
         let pos ← ($ᵗ Pos : ProbComp Pos)
         let h ← ($ᵗ CporsH : ProbComp CporsH)
         pure (split.symm (pos, pv, idx, h, rest))] =
    𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
  let Ord := BitVec 16 × (CporsIdx × (BitVec 35 × (Pos × CporsH)))
  let reorg : Ord ≃ Pos × BitVec 16 × CporsIdx × CporsH × BitVec 35 :=
    { toFun := fun (pv, idx, rest, pos, h) => (pos, pv, idx, h, rest)
      invFun := fun (pos, pv, idx, h, rest) => (pv, idx, rest, pos, h)
      left_inv := fun ⟨_, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
  let equiv : Ord ≃ BitVec 256 := reorg.trans split.symm
  have hprod :
      𝒮[do let pv ← ($ᵗ BitVec 16 : ProbComp (BitVec 16))
           let idx ← ($ᵗ CporsIdx : ProbComp CporsIdx)
           let rest ← ($ᵗ BitVec 35 : ProbComp (BitVec 35))
           let pos ← ($ᵗ Pos : ProbComp Pos)
           let h ← ($ᵗ CporsH : ProbComp CporsH)
           pure ((pv, idx, rest, pos, h) : Ord)] =
      𝒮[($ᵗ Ord : ProbComp Ord)] := by
    have h4 : 𝒮[do let pos ← ($ᵗ Pos : ProbComp Pos); let h ← ($ᵗ CporsH : ProbComp CporsH); pure (pos, h)] =
        𝒮[($ᵗ (Pos × CporsH) : ProbComp _)] := evalSPMF_prod_uniform
    have h3 : 𝒮[do let rest ← ($ᵗ BitVec 35 : ProbComp (BitVec 35)); let ph ← ($ᵗ (Pos × CporsH) : ProbComp _); pure (rest, ph)] =
        𝒮[($ᵗ (BitVec 35 × (Pos × CporsH)) : ProbComp _)] := evalSPMF_prod_uniform
    have h2 : 𝒮[do let idx ← ($ᵗ CporsIdx : ProbComp CporsIdx); let rph ← ($ᵗ (BitVec 35 × (Pos × CporsH)) : ProbComp _); pure (idx, rph)] =
        𝒮[($ᵗ (CporsIdx × (BitVec 35 × (Pos × CporsH))) : ProbComp _)] := evalSPMF_prod_uniform
    have h1 : 𝒮[do let pv ← ($ᵗ BitVec 16 : ProbComp (BitVec 16)); let irph ← ($ᵗ (CporsIdx × (BitVec 35 × (Pos × CporsH))) : ProbComp _); pure (pv, irph)] =
        𝒮[($ᵗ Ord : ProbComp Ord)] := evalSPMF_prod_uniform
    calc
      𝒮[do let pv ← ($ᵗ BitVec 16 : ProbComp (BitVec 16))
           let idx ← ($ᵗ CporsIdx : ProbComp CporsIdx)
           let rest ← ($ᵗ BitVec 35 : ProbComp (BitVec 35))
           let pos ← ($ᵗ Pos : ProbComp Pos)
           let h ← ($ᵗ CporsH : ProbComp CporsH)
           pure ((pv, idx, rest, pos, h) : Ord)]
          = 𝒮[do let pv ← ($ᵗ BitVec 16 : ProbComp (BitVec 16))
                 let idx ← ($ᵗ CporsIdx : ProbComp CporsIdx)
                 let rest ← ($ᵗ BitVec 35 : ProbComp (BitVec 35))
                 let ph ← ($ᵗ (Pos × CporsH) : ProbComp _)
                 pure ((pv, idx, rest, ph) : Ord)] := by
              refine evalSPMF_bind_congr _ _ _ fun pv =>
                evalSPMF_bind_congr _ _ _ fun idx =>
                evalSPMF_bind_congr _ _ _ fun rest => ?_
              have h4' := evalSPMF_bind_congr_left h4 (fun ph => pure ((pv, idx, rest, ph) : Ord))
              simpa only [bind_assoc, pure_bind] using h4'
      _ = 𝒮[do let pv ← ($ᵗ BitVec 16 : ProbComp (BitVec 16))
               let idx ← ($ᵗ CporsIdx : ProbComp CporsIdx)
               let rph ← ($ᵗ (BitVec 35 × (Pos × CporsH)) : ProbComp _)
               pure ((pv, idx, rph) : Ord)] := by
              refine evalSPMF_bind_congr _ _ _ fun pv =>
                evalSPMF_bind_congr _ _ _ fun idx => ?_
              have h3' := evalSPMF_bind_congr_left h3 (fun rph => pure ((pv, idx, rph) : Ord))
              simpa only [bind_assoc, pure_bind] using h3'
      _ = 𝒮[do let pv ← ($ᵗ BitVec 16 : ProbComp (BitVec 16))
               let irph ← ($ᵗ (CporsIdx × (BitVec 35 × (Pos × CporsH))) : ProbComp _)
               pure ((pv, irph) : Ord)] := by
              refine evalSPMF_bind_congr _ _ _ fun pv => ?_
              have h2' := evalSPMF_bind_congr_left h2 (fun irph => pure ((pv, irph) : Ord))
              simpa only [bind_assoc, pure_bind] using h2'
      _ = 𝒮[($ᵗ Ord : ProbComp Ord)] := h1
  have hmap :
      𝒮[do let pv ← ($ᵗ BitVec 16 : ProbComp (BitVec 16))
           let idx ← ($ᵗ CporsIdx : ProbComp CporsIdx)
           let rest ← ($ᵗ BitVec 35 : ProbComp (BitVec 35))
           let pos ← ($ᵗ Pos : ProbComp Pos)
           let h ← ($ᵗ CporsH : ProbComp CporsH)
           pure (split.symm (pos, pv, idx, h, rest))] =
      𝒮[equiv <$> (do let pv ← ($ᵗ BitVec 16 : ProbComp (BitVec 16))
                      let idx ← ($ᵗ CporsIdx : ProbComp CporsIdx)
                      let rest ← ($ᵗ BitVec 35 : ProbComp (BitVec 35))
                      let pos ← ($ᵗ Pos : ProbComp Pos)
                      let h ← ($ᵗ CporsH : ProbComp CporsH)
                      pure ((pv, idx, rest, pos, h) : Ord))] := by
    simp [map_bind, equiv, reorg]
  rw [hmap, evalSPMF_map, hprod, ← evalSPMF_map]
  exact evalSPMF_map_bijective_uniform_cross (α := Ord) equiv equiv.bijective

/-- **Exact conditional-CPORS `H_msg` tape coupling identity.**
On accepting draws (`powOk pv && idxAccept idxRaw`), substituting a fresh `sampleDigestRow`
from `condIdxDist idxAccept hne` preserves the exact uniform `BitVec 256` law. -/
theorem condHmsg_sample_eq
    (split : BitVec 256 ≃ Pos × BitVec 16 × CporsIdx × CporsH × BitVec 35)
    (idxAccept : CporsIdx → Bool) (hne : ∃ s, idxAccept s = true) :
    𝒮[do let pv ← ($ᵗ BitVec 16 : ProbComp (BitVec 16))
         let idxRaw ← ($ᵗ CporsIdx : ProbComp CporsIdx)
         let rest ← ($ᵗ BitVec 35 : ProbComp (BitVec 35))
         if powOk pv && idxAccept idxRaw then do
           let row ← sampleDigestRow (condIdxDist idxAccept hne)
           pure (split.symm (row.1, pv, row.2.1, row.2.2, rest))
         else do
           let pos ← ($ᵗ Pos : ProbComp Pos)
           let h ← ($ᵗ CporsH : ProbComp CporsH)
           pure (split.symm (pos, pv, idxRaw, h, rest))] =
    𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
  rw [← splitHmsg_sample_eq split]
  refine evalSPMF_bind_congr _ _ _ fun pv => ?_
  have hrow_swap : ∀ (rest : BitVec 35),
      𝒮[do let row ← sampleDigestRow (condIdxDist idxAccept hne)
           pure (split.symm (row.1, pv, row.2.1, row.2.2, rest))] =
      𝒮[do let idx ← condIdxDist idxAccept hne
           let pos ← ($ᵗ Pos : ProbComp Pos)
           let h ← ($ᵗ CporsH : ProbComp CporsH)
           pure (split.symm (pos, pv, idx, h, rest))] := by
    intro rest
    unfold sampleDigestRow
    simp only [bind_assoc, pure_bind]
    exact evalSPMF_bind_bind_swap ($ᵗ Pos) (condIdxDist idxAccept hne) _
  have h1 :
      𝒮[do let idxRaw ← ($ᵗ CporsIdx : ProbComp CporsIdx)
           let rest ← ($ᵗ BitVec 35 : ProbComp (BitVec 35))
           if powOk pv && idxAccept idxRaw then do
             let row ← sampleDigestRow (condIdxDist idxAccept hne)
             pure (split.symm (row.1, pv, row.2.1, row.2.2, rest))
           else do
             let pos ← ($ᵗ Pos : ProbComp Pos)
             let h ← ($ᵗ CporsH : ProbComp CporsH)
             pure (split.symm (pos, pv, idxRaw, h, rest))] =
      𝒮[do let rest ← ($ᵗ BitVec 35 : ProbComp (BitVec 35))
           let idx ← (do let idxRaw ← ($ᵗ CporsIdx : ProbComp CporsIdx)
                         if powOk pv && idxAccept idxRaw then condIdxDist idxAccept hne else pure idxRaw)
           let pos ← ($ᵗ Pos : ProbComp Pos)
           let h ← ($ᵗ CporsH : ProbComp CporsH)
           pure (split.symm (pos, pv, idx, h, rest))] := by
    rw [evalSPMF_bind_bind_swap ($ᵗ CporsIdx) ($ᵗ BitVec 35) _]
    refine evalSPMF_bind_congr _ _ _ fun rest => ?_
    simp only [bind_assoc]
    refine evalSPMF_bind_congr _ _ _ fun idxRaw => ?_
    by_cases hacc : (powOk pv && idxAccept idxRaw) = true
    · rw [if_pos hacc, if_pos hacc]
      exact hrow_swap rest
    · rw [if_neg hacc, if_neg hacc, pure_bind]
  have h2 :
      𝒮[do let rest ← ($ᵗ BitVec 35 : ProbComp (BitVec 35))
           let idx ← (do let idxRaw ← ($ᵗ CporsIdx : ProbComp CporsIdx)
                         if powOk pv && idxAccept idxRaw then condIdxDist idxAccept hne else pure idxRaw)
           let pos ← ($ᵗ Pos : ProbComp Pos)
           let h ← ($ᵗ CporsH : ProbComp CporsH)
           pure (split.symm (pos, pv, idx, h, rest))] =
      𝒮[do let idx ← ($ᵗ CporsIdx : ProbComp CporsIdx)
           let rest ← ($ᵗ BitVec 35 : ProbComp (BitVec 35))
           let pos ← ($ᵗ Pos : ProbComp Pos)
           let h ← ($ᵗ CporsH : ProbComp CporsH)
           pure (split.symm (pos, pv, idx, h, rest))] := by
    have hmid :
        𝒮[do let rest ← ($ᵗ BitVec 35 : ProbComp (BitVec 35))
             let idx ← (do let idxRaw ← ($ᵗ CporsIdx : ProbComp CporsIdx)
                           if powOk pv && idxAccept idxRaw then condIdxDist idxAccept hne else pure idxRaw)
             let pos ← ($ᵗ Pos : ProbComp Pos)
             let h ← ($ᵗ CporsH : ProbComp CporsH)
             pure (split.symm (pos, pv, idx, h, rest))] =
        𝒮[do let rest ← ($ᵗ BitVec 35 : ProbComp (BitVec 35))
             let idx ← ($ᵗ CporsIdx : ProbComp CporsIdx)
             let pos ← ($ᵗ Pos : ProbComp Pos)
             let h ← ($ᵗ CporsH : ProbComp CporsH)
             pure (split.symm (pos, pv, idx, h, rest))] := by
      refine evalSPMF_bind_congr _ _ _ fun rest => ?_
      exact evalSPMF_bind_congr_left (condIdx_resample_eq idxAccept hne (powOk pv)) _
    exact hmid.trans (evalSPMF_bind_bind_swap ($ᵗ BitVec 35) ($ᵗ CporsIdx) _)
  exact h1.trans h2

/-! ### 3. Generic Zero-Potential Adaptive Flag Bounds (for `Coverage` and `KeyHit`) -/

theorem step_flag_le {I S : Type} {spec : OracleSpec I}
    (step : QueryImpl spec (StateT S ProbComp))
    (flag : S → Bool) (fee : S → ENNReal) (paid : I → ENNReal)
    (hstep_hit : (q : I) → S → spec.Range q → Bool)
    (hloss : ∀ q s, Pr[fun x => hstep_hit q s x.1 = true | (step q).run s] ≤ paid q)
    (hkeeps : ∀ q s, ∀ z ∈ support ((step q).run s), flag z.2 = (flag s || hstep_hit q s z.1))
    (hfee : ∀ q s, ∀ z ∈ support ((step q).run s), fee z.2 = paid q + fee s)
    {α : Type} (p : OracleComp spec α) (s₀ : S)
    (hclean₀ : flag s₀ = false) (hfee₀ : fee s₀ = 0) :
    Pr[fun z => flag z.2 = true | (simulateQ step p).run s₀] ≤
      expectedValue ((simulateQ step p).run s₀) (fun z => fee z.2) := by
  exact Advance.amortized_flag_le step flag fee (fun _ (_ : Unit) => True) (fun _ _ => ())
    (fun _ => 0) (fun q _ => paid q) paid hstep_hit
    (fun q s _ _ => hloss q s)
    (fun q s _ _ z hz => ⟨trivial, hkeeps q s z hz⟩)
    (fun q _ => by simp)
    hfee p s₀ () trivial hclean₀ rfl hfee₀

theorem probe_flag_le {I S : Type} {spec : OracleSpec I}
    (step : QueryImpl spec (StateT S ProbComp))
    (flag : S → Bool) (probes : S → List DomainTag) (tagOf : I → Option DomainTag)
    (rate : DomainTag → ENNReal)
    (hstep_hit : (q : I) → S → spec.Range q → Bool)
    (hloss : ∀ q s, Pr[fun x => hstep_hit q s x.1 = true | (step q).run s] ≤
      match tagOf q with | some d => rate d | none => 0)
    (hkeeps : ∀ q s, ∀ z ∈ support ((step q).run s), flag z.2 = (flag s || hstep_hit q s z.1))
    (hprobes : ∀ q s, ∀ z ∈ support ((step q).run s),
      probes z.2 = match tagOf q with | some d => d :: probes s | none => probes s)
    {α : Type} (p : OracleComp spec α) (s₀ : S)
    (hclean₀ : flag s₀ = false) (hprobes₀ : probes s₀ = []) :
    Pr[fun z => flag z.2 = true | (simulateQ step p).run s₀] ≤
      expectedValue ((simulateQ step p).run s₀) (fun z => ((probes z.2).map rate).sum) := by
  apply step_flag_le step flag (fun s => ((probes s).map rate).sum)
    (fun q => match tagOf q with | some d => rate d | none => 0)
    hstep_hit hloss hkeeps
  · intro q s z hz
    rw [hprobes q s z hz]
    cases tagOf q with
    | none => simp
    | some d => simp
  · exact hclean₀
  · simp [hprobes₀]

end ShrincsGolfCandidate.W3.Sec.Circuit

#print axioms ShrincsGolfCandidate.W3.Sec.Circuit.preplant_one_query
#print axioms ShrincsGolfCandidate.W3.Sec.Circuit.preplant_plan_eq
#print axioms ShrincsGolfCandidate.W3.Sec.Circuit.condIdx_resample_eq
#print axioms ShrincsGolfCandidate.W3.Sec.Circuit.splitHmsg_sample_eq
#print axioms ShrincsGolfCandidate.W3.Sec.Circuit.condHmsg_sample_eq
#print axioms ShrincsGolfCandidate.W3.Sec.Circuit.probe_flag_le

/-! ### 4. Topological Table Pre-Planting (`$ᵗ (D → BitVec 256)` → `worldOracle`) -/

namespace ShrincsGolfCandidate.W3.Sec.Circuit

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.W3.Sec.BlindCore

/-- Insert entries of a table `f : D → BitVec 256` along an ordered list `ord : List D`
into an initial cache `σ`, where `mkQ d f` builds the query for node `d`. -/
def cacheOfTable {D : Type} (mkQ : D → (D → BitVec 256) → Query) (f : D → BitVec 256) :
    List D → QueryCache HashSpec → QueryCache HashSpec
  | [], σ => σ
  | d :: ds, σ => cacheOfTable mkQ f ds (σ.cacheQuery (mkQ d f) (f d))

private def override {D : Type} [DecidableEq D] (ord : List D) (base f : D → BitVec 256) :
    D → BitVec 256 :=
  fun x => if x ∈ ord then f x else base x

private theorem override_cons_update {D : Type} [DecidableEq D] {d : D} {ds : List D}
    (hnd : d ∉ ds) (base f : D → BitVec 256) (v : BitVec 256) :
    override (d :: ds) base (Function.update f d v) =
      override ds (Function.update base d v) f := by
  funext x
  by_cases hxd : x = d
  · subst hxd
    simp [override, hnd]
  · simp [override, hxd]

private theorem preplant_table_aux {D α : Type} [Fintype D] [DecidableEq D]
    [SampleableType (D → BitVec 256)]
    (p : OracleComp World α) (mkQ : D → (D → BitVec 256) → Query)
    (hdisj : ∀ d₁ d₂ f₁ f₂, d₁ ≠ d₂ → mkQ d₁ f₁ ≠ mkQ d₂ f₂) :
    ∀ (ord : List D) (base : D → BitVec 256) (σ : QueryCache HashSpec),
      ord.Nodup →
      (∀ d ∈ ord, ∀ f, σ (mkQ d f) = none) →
      (∀ (d : D) (pre suf : List D), ord = pre ++ d :: suf →
        ∀ (f₁ f₂ : D → BitVec 256), (∀ x, x ∉ d :: suf → f₁ x = f₂ x) → mkQ d f₁ = mkQ d f₂) →
      𝒮[($ᵗ (D → BitVec 256) : ProbComp (D → BitVec 256)) >>= fun f =>
          Prod.fst <$> (simulateQ worldOracle p).run (cacheOfTable mkQ (override ord base f) ord σ)] =
      𝒮[Prod.fst <$> (simulateQ worldOracle p).run σ] := by
  intro ord
  induction ord with
  | nil =>
      intro base σ _ _ _
      simp only [cacheOfTable]
      exact evalSPMF_bind_ignore ($ᵗ (D → BitVec 256)) _
  | cons d ds ih =>
      intro base σ hnd hfresh hindep
      obtain ⟨hd_notmem, hds_nd⟩ := List.nodup_cons.mp hnd
      have hres :
          𝒮[($ᵗ (D → BitVec 256) : ProbComp (D → BitVec 256)) >>= fun f =>
              Prod.fst <$> (simulateQ worldOracle p).run
                (cacheOfTable mkQ (override (d :: ds) base f) (d :: ds) σ)] =
          𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v =>
              ($ᵗ (D → BitVec 256) : ProbComp (D → BitVec 256)) >>= fun f =>
                Prod.fst <$> (simulateQ worldOracle p).run
                  (cacheOfTable mkQ (override (d :: ds) base (Function.update f d v)) (d :: ds) σ)] := by
        have h := evalSPMF_uniformSample_bind_update (D := D) (R := BitVec 256) d
        have he := congrArg (fun m => m >>= fun f =>
          𝒮[Prod.fst <$> (simulateQ worldOracle p).run
            (cacheOfTable mkQ (override (d :: ds) base f) (d :: ds) σ)]) h
        symm
        simpa only [evalSPMF_bind, evalSPMF_pure, bind_assoc, pure_bind] using he
      rw [hres]
      have hq_const : ∀ (v : BitVec 256) (f : D → BitVec 256),
          mkQ d (override ds (Function.update base d v) f) = mkQ d base := by
        intro v f
        apply hindep d [] ds rfl
        intro x hx
        have hne : x ≠ d := fun h => hx (h ▸ List.mem_cons_self ..)
        have hnds : x ∉ ds := fun h => hx (List.mem_cons_of_mem d h)
        simp [override, hnds, Function.update_of_ne hne]
      have hstep :
          𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v =>
              ($ᵗ (D → BitVec 256) : ProbComp (D → BitVec 256)) >>= fun f =>
                Prod.fst <$> (simulateQ worldOracle p).run
                  (cacheOfTable mkQ (override (d :: ds) base (Function.update f d v)) (d :: ds) σ)] =
          𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v =>
              Prod.fst <$> (simulateQ worldOracle p).run (σ.cacheQuery (mkQ d base) v)] := by
        simp only [evalSPMF_bind]
        congr 1; funext v
        have hrew : ∀ f : D → BitVec 256,
            cacheOfTable mkQ (override (d :: ds) base (Function.update f d v)) (d :: ds) σ =
            cacheOfTable mkQ (override ds (Function.update base d v) f) ds
              (σ.cacheQuery (mkQ d base) v) := by
          intro f
          rw [override_cons_update hd_notmem base f v]
          simp only [cacheOfTable]
          rw [hq_const v f]
          simp only [override, hd_notmem, if_false, Function.update_self]
        simp_rw [hrew]
        have hfresh' : ∀ d' ∈ ds, ∀ f, (σ.cacheQuery (mkQ d base) v) (mkQ d' f) = none := by
          intro d' hd' f
          have hne : d' ≠ d := fun h => hd_notmem (h ▸ hd')
          rw [QueryCache.cacheQuery_of_ne σ v (hdisj d' d f base hne)]
          exact hfresh d' (List.mem_cons_of_mem d hd') f
        have hindep' : ∀ (d' : D) (pre suf : List D), ds = pre ++ d' :: suf →
            ∀ (f₁ f₂ : D → BitVec 256), (∀ x, x ∉ d' :: suf → f₁ x = f₂ x) → mkQ d' f₁ = mkQ d' f₂ := by
          intro d' pre suf heq f₁ f₂ hag
          exact hindep d' (d :: pre) suf (by simp [heq]) f₁ f₂ hag
        simpa only [evalSPMF_bind] using
          ih (Function.update base d v) (σ.cacheQuery (mkQ d base) v) hds_nd hfresh' hindep'
      exact hstep.trans (preplant_one_query p σ (mkQ d base) (hfresh d (List.mem_cons_self ..) base))

/-- **Topological Table Pre-Planting Equivalence (Full Table).**
Pre-sampling a uniform table `f ← $ᵗ (D → BitVec 256)` over any finite acyclic DAG
(`ord` covers all of `D` with `Nodup`, each `mkQ d` depends only on strictly earlier nodes,
and distinct `d₁ ≠ d₂` always yield distinct queries) preserves the exact output `evalSPMF`
of `worldOracle`. -/
theorem preplant_table_eq {D α : Type} [Fintype D] [DecidableEq D]
    [SampleableType (D → BitVec 256)]
    (p : OracleComp World α) (mkQ : D → (D → BitVec 256) → Query)
    (hdisj : ∀ d₁ d₂ f₁ f₂, d₁ ≠ d₂ → mkQ d₁ f₁ ≠ mkQ d₂ f₂)
    (ord : List D) (hnd : ord.Nodup) (hmem : ∀ x : D, x ∈ ord)
    (σ : QueryCache HashSpec)
    (hfresh : ∀ d ∈ ord, ∀ f, σ (mkQ d f) = none)
    (hindep : ∀ (d : D) (pre suf : List D), ord = pre ++ d :: suf →
      ∀ (f₁ f₂ : D → BitVec 256), (∀ x, x ∉ d :: suf → f₁ x = f₂ x) → mkQ d f₁ = mkQ d f₂) :
    𝒮[($ᵗ (D → BitVec 256) : ProbComp (D → BitVec 256)) >>= fun f =>
        Prod.fst <$> (simulateQ worldOracle p).run (cacheOfTable mkQ f ord σ)] =
    𝒮[Prod.fst <$> (simulateQ worldOracle p).run σ] := by
  have hov : ∀ f : D → BitVec 256, override ord (fun _ => 0) f = f := by
    intro f; funext x; simp [override, hmem x]
  simpa only [hov] using preplant_table_aux p mkQ hdisj ord (fun _ => 0) σ hnd hfresh hindep

/-- Equivalence splitting a 256-bit table `D → BitVec 256` into independent low/high 128-bit
tables `(D → BitVec 128) × (D → BitVec 128)`. -/
def splitTableEquiv (D : Type) : (D → BitVec 256) ≃ (D → BitVec 128) × (D → BitVec 128) where
  toFun f := (fun d => (f d).extractLsb' 0 128, fun d => (f d).extractLsb' 128 128)
  invFun p d := BitVec.cast (by norm_num) (p.2 d ++ p.1 d)
  left_inv f := by
    funext d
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
  right_inv p := by
    refine Prod.ext ?_ ?_
    · funext d
      apply BitVec.eq_of_getLsbD_eq
      intro i
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
      by_cases h : i < 128 <;> simp [h]
    · funext d
      apply BitVec.eq_of_getLsbD_eq
      intro i
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
      by_cases h : i < 128
      · have hge : ¬ (128 + i < 128) := by omega
        have hsub : 128 + i - 128 = i := by omega
        simp [h, hge, hsub]
      · simp [h]

theorem uniform_splitTable {D α : Type} [Fintype D] [DecidableEq D]
    [SampleableType (D → BitVec 256)] [SampleableType ((D → BitVec 128) × (D → BitVec 128))]
    (k : (D → BitVec 256) → ProbComp α) :
    𝒮[($ᵗ (D → BitVec 256) : ProbComp (D → BitVec 256)) >>= k] =
    𝒮[($ᵗ ((D → BitVec 128) × (D → BitVec 128)) : ProbComp _) >>= fun p =>
        k ((splitTableEquiv D).symm p)] := by
  have h : 𝒮[(splitTableEquiv D).symm <$> ($ᵗ ((D → BitVec 128) × (D → BitVec 128)) : ProbComp _)] =
      𝒮[($ᵗ (D → BitVec 256) : ProbComp (D → BitVec 256))] :=
    evalSPMF_map_bijective_uniform_cross (α := (D → BitVec 128) × (D → BitVec 128))
      (splitTableEquiv D).symm (splitTableEquiv D).symm.bijective
  rw [evalSPMF_bind, ← h, ← evalSPMF_bind, bind_map_left]

end ShrincsGolfCandidate.W3.Sec.Circuit

#print axioms ShrincsGolfCandidate.W3.Sec.Circuit.preplant_table_eq
#print axioms ShrincsGolfCandidate.W3.Sec.Circuit.uniform_splitTable
