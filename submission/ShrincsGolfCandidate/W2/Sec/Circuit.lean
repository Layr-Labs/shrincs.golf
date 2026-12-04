import ShrincsGolfCandidate.W2.Sec.Events
import ShrincsGolfCandidate.W2.Sec.FtsCoverage

/-!
# Adaptive Lazy-RO DAG Pre-Planting, PoW Tape Coupling, and Trace Risk Bounds

Clean-room VCVio primitives connecting a concrete Wave 2 specification's lazy random
oracle execution to the blind / pre-sampled-tape distribution in `Events`:

1. `preplant_one_query` / `PlantPlan` / `preplant_plan_eq`:
   Pre-sampling any adaptive DAG of uncached `HashSpec` queries (including `PRF2` secret
   seeds, acyclic hypertree + FORS circuit nodes in topological order, AND WOTS+C grinding
   stopping prefixes!) preserves the exact `evalSPMF` distribution of `worldOracle`.
2. `splitHmsg_sample_eq`:
   Equivalence between sampling `y ← $ᵗ BitVec 256` and sampling `(pow, pos, idx, rest)`
   independently via `splitHmsg.symm`, enabling exact pre-sampling of the `2^40`-entry
   `DigestTape` through PoW grinding (`powOk pow = true`).
3. `coverage_flag_le` and `keyHit_flag_le`:
   Direct adaptive trace fee bounds via `Advance.amortized_flag_le` with zero potential:
   - `Pr[covFlag = true] ≤ E[(probes.map (coverageRate t)).sum]`
   - `Pr[keyHitFlag = true] ≤ E[(probes.map keyRate).sum]`
-/

namespace ShrincsGolfCandidate.W2.Sec.Circuit

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.W2.Spec
open ShrincsGolfCandidate.W2.Sec.Occupancy
open ShrincsGolfCandidate.W2.Sec.FtsCoverage
open ShrincsGolfCandidate.W2.Sec.Advance
open ShrincsGolfCandidate.W2.Sec.BlindCore
open ShrincsGolfCandidate.W2.Sec.Events
open scoped ENNReal
set_option linter.constructorNameAsVariable false

/-! ### 1. Lazy-RO Adaptive DAG Pre-Planting (`preplant_one_query` & `PlantPlan`) -/

private theorem evalSPMF_bind_ignore {β γ : Type} (p : ProbComp β) [NeverFail p] (q : ProbComp γ) :
    𝒮[p >>= fun _ => q] = 𝒮[q] := by
  rw [evalSPMF_ext_iff]
  intro z
  simp [probOutput_bind_const]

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

/-- **Single-query lazy-RO pre-planting.**
For any `p : OracleComp World α`, any cache `σ`, and any uncached query `q` (`σ q = none`),
pre-sampling `y ← $ᵗ BitVec 256` into `σ.cacheQuery q y` produces the exact same output
distribution as running `worldOracle` directly from `σ`. -/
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
          -- Private coin query: does not touch the hash cache.
          have hstep (s : QueryCache HashSpec) :
              (worldOracle (.inl n)).run s =
                (fun u => (u, s)) <$> (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp _) := rfl
          simp_rw [hstep, bind_map_left]
          rw [evalSPMF_bind_bind_swap]
          simp only [evalSPMF_bind]
          congr 1; funext u
          simpa only [evalSPMF_bind] using ih u σ q hf
      | inr r =>
          -- Hash query `r`.
          have hstep (s : QueryCache HashSpec) :
              (worldOracle (.inr r)).run s = (HashSpec.randomOracle r).run s := rfl
          simp_rw [hstep, randomOracle.run_eq]
          by_cases heq : r = q
          · subst heq
            -- `r = q`: LHS reads the pre-planted `y`, RHS draws `y` fresh and caches it!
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

/-- An adaptive, acyclic pre-planting plan starting from cache `σ`: each step chooses a
query `q` guaranteed uncached in `σ`, samples its uniform 256-bit answer `y`, caches
`(q, y)`, and branches arbitrarily on `y` (covering PRF2 seeds, topological circuit DAGs,
and WOTS+C stopping-time grinding prefixes!). -/
inductive PlantPlan : QueryCache HashSpec → Type where
  | done {σ : QueryCache HashSpec} : PlantPlan σ
  | plant {σ : QueryCache HashSpec} (q : Query) (hf : σ q = none)
      (next : (y : BitVec 256) → PlantPlan (σ.cacheQuery q y)) : PlantPlan σ

/-- Execute a `PlantPlan`, returning the populated cache. -/
def PlantPlan.sample : {σ : QueryCache HashSpec} → PlantPlan σ → ProbComp (QueryCache HashSpec)
  | σ, .done => pure σ
  | _, .plant _ _ next => ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => (next y).sample

/-- **Adaptive DAG Pre-Planting Equivalence.**
Running any `PlantPlan σ` to pre-populate the cache preserves the exact `evalSPMF` output
distribution of `worldOracle` on any adaptive `p : OracleComp World α`. -/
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

/-! ### 2. PoW + PORS+FP Conditional Field Sampling -/

/-- Generic conditional resampling invariance: drawing `(b, iRaw, r)` uniformly and, whenever
`pB b && pI iRaw`, replacing `(p, iRaw)` with an independent draw from `P × {i | pI i = true}`
(otherwise drawing `p ← $ᵗ P` and keeping `iRaw`) yields the exact uniform distribution on
`B × P × I × R`. Keeping `(B, P, I, R)` polymorphic keeps kernel typechecking instantaneous. -/
private theorem cond_resample_uniform_eq
    {B P I R : Type} [Fintype B] [Fintype P] [Fintype I] [Fintype R]
    [DecidableEq B] [DecidableEq P] [DecidableEq I] [DecidableEq R]
    [SampleableType B] [SampleableType P] [SampleableType I] [SampleableType R]
    [SampleableType (B × P × I × R)]
    (pB : B → Bool) (pI : I → Bool)
    (rowDist : ProbComp (P × I))
    (hrow : ∀ p i, Pr[= (p, i) | rowDist] =
      if pI i = true then
        (Fintype.card P : ENNReal)⁻¹ *
          ((Finset.univ.filter (fun x : I => pI x = true)).card : ENNReal)⁻¹
      else 0)
    (hne : 0 < (Finset.univ.filter (fun x : I => pI x = true)).card) :
    𝒮[do let b ← ($ᵗ B : ProbComp B)
         let iRaw ← ($ᵗ I : ProbComp I)
         let r ← ($ᵗ R : ProbComp R)
         if pB b && pI iRaw then
           let row ← rowDist
           pure (b, row.1, row.2, r)
         else
           let p ← ($ᵗ P : ProbComp P)
           pure (b, p, iRaw, r)] =
    𝒮[($ᵗ (B × P × I × R) : ProbComp (B × P × I × R))] := by
  rw [evalSPMF_ext_iff]
  intro ⟨b, pos, idx, r⟩
  have hposB : (Fintype.card B : ENNReal) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨b⟩))
  have hposP : (Fintype.card P : ENNReal) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨pos⟩))
  have hposI : (Fintype.card I : ENNReal) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨idx⟩))
  have hposR : (Fintype.card R : ENNReal) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨r⟩))
  have hcard_all : (Fintype.card (B × P × I × R) : ENNReal)⁻¹ =
      (Fintype.card B : ENNReal)⁻¹ * ((Fintype.card I : ENNReal)⁻¹ *
        ((Fintype.card R : ENNReal)⁻¹ * (Fintype.card P : ENNReal)⁻¹)) := by
    simp only [Fintype.card_prod, Nat.cast_mul]
    rw [ENNReal.mul_inv (Or.inl hposB) (Or.inl (ENNReal.natCast_ne_top _)),
      ENNReal.mul_inv (Or.inl hposP) (Or.inl (ENNReal.natCast_ne_top _)),
      ENNReal.mul_inv (Or.inl hposI) (Or.inl (ENNReal.natCast_ne_top _))]
    ring
  rw [probOutput_uniformSample, hcard_all]
  simp only [probOutput_bind_eq_tsum]
  have hstep_b : ∀ b' : B,
      (∑' iRaw : I, Pr[= iRaw | $ᵗ I] *
        ∑' r' : R, Pr[= r' | $ᵗ R] *
          Pr[= (b, pos, idx, r) |
            if pB b' && pI iRaw then
              rowDist >>= fun row => pure (b', row.1, row.2, r')
            else
              ($ᵗ P : ProbComp P) >>= fun p' => pure (b', p', iRaw, r')]) =
      if b = b' then
        ∑' iRaw : I, (Fintype.card I : ENNReal)⁻¹ *
          ((Fintype.card R : ENNReal)⁻¹ *
            (if pB b && pI iRaw then
              Pr[= (pos, idx) | rowDist]
            else
              if idx = iRaw then (Fintype.card P : ENNReal)⁻¹ else 0))
      else 0 := by
    intro b'
    by_cases hb : b = b'
    · subst hb
      rw [if_pos rfl]
      refine tsum_congr fun iRaw => ?_
      rw [probOutput_uniformSample]
      refine congrArg _ ?_
      have hstep_r : ∀ r' : R,
          Pr[= (b, pos, idx, r) |
            if pB b && pI iRaw then
              rowDist >>= fun row => pure (b, row.1, row.2, r')
            else
              ($ᵗ P : ProbComp P) >>= fun p' => pure (b, p', iRaw, r')] =
          if r = r' then
            (if pB b && pI iRaw then Pr[= (pos, idx) | rowDist]
             else if idx = iRaw then (Fintype.card P : ENNReal)⁻¹ else 0)
          else 0 := by
        intro r'
        by_cases hr : r = r'
        · subst hr
          rw [if_pos rfl]
          split
          · rw [probOutput_bind_eq_tsum, tsum_eq_single (pos, idx)]
            · simp
            · intro row hne'
              have : (b, pos, idx, r) ≠ (b, row.1, row.2, r) := fun heq => by
                apply hne'; rcases row with ⟨p', i'⟩
                simp only [Prod.mk.injEq] at heq
                exact Prod.ext heq.2.1.symm heq.2.2.1.symm
              simp [this]
          · by_cases hi : idx = iRaw
            · subst hi
              rw [if_pos rfl, probOutput_bind_eq_tsum, tsum_eq_single pos]
              · simp [probOutput_uniformSample]
              · intro p' hne'; simp [Ne.symm hne']
            · rw [if_neg hi, probOutput_bind_eq_tsum]
              refine (tsum_congr fun p' => ?_).trans tsum_zero
              have : (b, pos, idx, r) ≠ (b, p', iRaw, r) := fun heq =>
                hi (by simpa using congrArg (fun z => z.2.2.1) heq)
              simp [this]
        · rw [if_neg hr]
          split
          · rw [probOutput_bind_eq_tsum]
            refine (tsum_congr fun row => ?_).trans tsum_zero
            have : (b, pos, idx, r) ≠ (b, row.1, row.2, r') := fun heq =>
              hr (by simpa using congrArg (fun z => z.2.2.2) heq)
            simp [this]
          · rw [probOutput_bind_eq_tsum]
            refine (tsum_congr fun p' => ?_).trans tsum_zero
            have : (b, pos, idx, r) ≠ (b, p', iRaw, r') := fun heq =>
              hr (by simpa using congrArg (fun z => z.2.2.2) heq)
            simp [this]
      simp_rw [hstep_r]
      rw [tsum_eq_single r]
      · simp [probOutput_uniformSample]
      · intro r' hne'; simp [Ne.symm hne']
    · rw [if_neg hb]
      refine (tsum_congr fun iRaw => ?_).trans tsum_zero
      have h0r : ∀ r' : R,
          Pr[= (b, pos, idx, r) |
            if pB b' && pI iRaw then
              rowDist >>= fun row => pure (b', row.1, row.2, r')
            else
              ($ᵗ P : ProbComp P) >>= fun p' => pure (b', p', iRaw, r')] = 0 := by
        intro r'
        split
        · rw [probOutput_bind_eq_tsum]
          refine (tsum_congr fun row => ?_).trans tsum_zero
          have : (b, pos, idx, r) ≠ (b', row.1, row.2, r') := fun heq =>
            hb (by simpa using congrArg Prod.fst heq)
          simp [this]
        · rw [probOutput_bind_eq_tsum]
          refine (tsum_congr fun p' => ?_).trans tsum_zero
          have : (b, pos, idx, r) ≠ (b', p', iRaw, r') := fun heq =>
            hb (by simpa using congrArg Prod.fst heq)
          simp [this]
      simp_rw [h0r, mul_zero, tsum_zero, mul_zero]
  simp_rw [hstep_b]
  rw [tsum_eq_single b]
  · rw [if_pos rfl, probOutput_uniformSample]
    refine congrArg _ ?_
    by_cases hbi : pB b = true ∧ pI idx = true
    · rcases hbi with ⟨hb, hi⟩
      have hterm : ∀ iRaw : I,
          (Fintype.card I : ENNReal)⁻¹ *
            ((Fintype.card R : ENNReal)⁻¹ *
              (if pB b && pI iRaw then Pr[= (pos, idx) | rowDist]
               else if idx = iRaw then (Fintype.card P : ENNReal)⁻¹ else 0)) =
          if pI iRaw = true then
            (Fintype.card I : ENNReal)⁻¹ * ((Fintype.card R : ENNReal)⁻¹ *
              ((Fintype.card P : ENNReal)⁻¹ *
                ((Finset.univ.filter (fun x : I => pI x = true)).card : ENNReal)⁻¹))
          else 0 := by
        intro iRaw
        by_cases hg : pI iRaw = true
        · simp [hb, hg, hi, hrow]
        · have hne' : idx ≠ iRaw := fun h => hg (h ▸ hi)
          simp [hb, hg, hne']
      rw [tsum_congr hterm, tsum_fintype, Finset.sum_ite, Finset.sum_const,
        Finset.sum_const_zero, add_zero, nsmul_eq_mul]
      have hne0 : ((Finset.univ.filter (fun x : I => pI x = true)).card : ENNReal) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt hne)
      have hnet : ((Finset.univ.filter (fun x : I => pI x = true)).card : ENNReal) ≠ ⊤ :=
        ENNReal.natCast_ne_top _
      calc ((Finset.univ.filter (fun x : I => pI x = true)).card : ENNReal) *
            ((Fintype.card I : ENNReal)⁻¹ * ((Fintype.card R : ENNReal)⁻¹ *
              ((Fintype.card P : ENNReal)⁻¹ *
                ((Finset.univ.filter (fun x : I => pI x = true)).card : ENNReal)⁻¹)))
          = (((Finset.univ.filter (fun x : I => pI x = true)).card : ENNReal) *
              ((Finset.univ.filter (fun x : I => pI x = true)).card : ENNReal)⁻¹) *
            ((Fintype.card I : ENNReal)⁻¹ *
              ((Fintype.card R : ENNReal)⁻¹ * (Fintype.card P : ENNReal)⁻¹)) := by ring
        _ = (Fintype.card I : ENNReal)⁻¹ *
              ((Fintype.card R : ENNReal)⁻¹ * (Fintype.card P : ENNReal)⁻¹) := by
              rw [ENNReal.mul_inv_cancel hne0 hnet, one_mul]
    · have hterm : ∀ iRaw : I,
          (Fintype.card I : ENNReal)⁻¹ *
            ((Fintype.card R : ENNReal)⁻¹ *
              (if pB b && pI iRaw then Pr[= (pos, idx) | rowDist]
               else if idx = iRaw then (Fintype.card P : ENNReal)⁻¹ else 0)) =
          if idx = iRaw then
            (Fintype.card I : ENNReal)⁻¹ *
              ((Fintype.card R : ENNReal)⁻¹ * (Fintype.card P : ENNReal)⁻¹)
          else 0 := by
        intro iRaw
        by_cases hcond : (pB b && pI iRaw) = true
        · rw [if_pos hcond, hrow]
          rw [Bool.and_eq_true] at hcond
          have hni : pI idx ≠ true := fun hi => hbi ⟨hcond.1, hi⟩
          have hne' : idx ≠ iRaw := fun h => hni (h ▸ hcond.2)
          rw [if_neg hni, if_neg hne', mul_zero, mul_zero]
        · rw [if_neg hcond]
          by_cases heq : idx = iRaw
          · rw [if_pos heq, if_pos heq]
          · rw [if_neg heq, if_neg heq, mul_zero, mul_zero]
      rw [tsum_congr hterm, tsum_eq_single idx]
      · rw [if_pos rfl]
      · intro iRaw hne'; rw [if_neg (Ne.symm hne')]
  · intro b' hne'; simp [Ne.symm hne']

/-- Factoring a uniform `BitVec 256` draw into a PoW+PORS conditional draw:
draw `(b, idxRaw, r)` uniformly; if `powOk b && porsIdxGood idxRaw`, discard `idxRaw`
and draw `(pos, idx) ← sampleDigestRow` (uniform `Pos` × uniform `GoodForsIdx`);
otherwise draw `pos ← $ᵗ Pos` and keep `idxRaw`. The resulting distribution is identically
uniform on `BitVec 256`. -/
theorem splitHmsg_cond_sample_eq
    (split : BitVec 256 ≃ BitVec 8 × Pos × ForsIdx × BitVec 51) :
    𝒮[do let b ← ($ᵗ BitVec 8 : ProbComp (BitVec 8))
         let idxRaw ← ($ᵗ ForsIdx : ProbComp ForsIdx)
         let r ← ($ᵗ BitVec 51 : ProbComp (BitVec 51))
         if powOk b && porsIdxGood idxRaw then
           let row ← sampleDigestRow
           pure (split.symm (b, row.1, row.2, r))
         else
           let pos ← ($ᵗ Pos : ProbComp Pos)
           pure (split.symm (b, pos, idxRaw, r))] =
    𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
  let core : ProbComp (BitVec 8 × Pos × ForsIdx × BitVec 51) := do
    let b ← ($ᵗ BitVec 8 : ProbComp (BitVec 8))
    let idxRaw ← ($ᵗ ForsIdx : ProbComp ForsIdx)
    let r ← ($ᵗ BitVec 51 : ProbComp (BitVec 51))
    if powOk b && porsIdxGood idxRaw then
      let row ← sampleDigestRow
      pure (b, row.1, row.2, r)
    else
      let pos ← ($ᵗ Pos : ProbComp Pos)
      pure (b, pos, idxRaw, r)
  have hmap :
      𝒮[do let b ← ($ᵗ BitVec 8 : ProbComp (BitVec 8))
           let idxRaw ← ($ᵗ ForsIdx : ProbComp ForsIdx)
           let r ← ($ᵗ BitVec 51 : ProbComp (BitVec 51))
           if powOk b && porsIdxGood idxRaw then
             let row ← sampleDigestRow
             pure (split.symm (b, row.1, row.2, r))
           else
             let pos ← ($ᵗ Pos : ProbComp Pos)
             pure (split.symm (b, pos, idxRaw, r))] =
      𝒮[split.symm <$> core] := by
    simp only [core, map_bind]
    exact congrArg evalSPMF <| bind_congr fun b => bind_congr fun idxRaw => bind_congr fun r => by
      split <;> simp
  have hcard_good : (Finset.univ.filter (fun x : ForsIdx => porsIdxGood x = true)).card =
      Fintype.card GoodForsIdx :=
    (Fintype.card_subtype (fun x : ForsIdx => porsIdxGood x = true)).symm
  have hcore : 𝒮[core] = 𝒮[($ᵗ (BitVec 8 × Pos × ForsIdx × BitVec 51) : ProbComp _)] :=
    cond_resample_uniform_eq powOk porsIdxGood sampleDigestRow
      (fun p i => by
        rw [probOutput_sampleDigestRow, hcard_good]
        have hP : Fintype.card Pos = 2 ^ 44 := by simp
        rw [hP, Nat.cast_pow, Nat.cast_ofNat])
      (by rw [hcard_good]; exact Fintype.card_pos_iff.mpr goodForsIdx_nonempty)
  rw [hmap, evalSPMF_map, hcore, ← evalSPMF_map]
  exact evalSPMF_map_bijective_uniform_cross (α := BitVec 8 × Pos × ForsIdx × BitVec 51)
    split.symm split.symm.bijective

/-! ### 3. Generic Zero-Potential Adaptive Flag Bounds (for `Coverage` and `KeyHit`) -/

/-- Generic zero-potential adaptive flag bound: if each step `q` flips `flag` from `false`
to `true` with probability at most `paid q`, then `Pr[flag = true]` is at most the expected
accumulated fee along the exact same run. -/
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

/-- Specialization of `step_flag_le` to probe lists with an arbitrary per-domain rate `rate`. -/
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

end ShrincsGolfCandidate.W2.Sec.Circuit

#print axioms ShrincsGolfCandidate.W2.Sec.Circuit.preplant_one_query
#print axioms ShrincsGolfCandidate.W2.Sec.Circuit.preplant_plan_eq
#print axioms ShrincsGolfCandidate.W2.Sec.Circuit.splitHmsg_cond_sample_eq
#print axioms ShrincsGolfCandidate.W2.Sec.Circuit.probe_flag_le

/-! ### 4. Topological Table Pre-Planting (`$ᵗ (D → BitVec 256)` → `worldOracle`) -/

namespace ShrincsGolfCandidate.W2.Sec.Circuit

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.W2.Sec.BlindCore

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

end ShrincsGolfCandidate.W2.Sec.Circuit

#print axioms ShrincsGolfCandidate.W2.Sec.Circuit.preplant_table_eq
#print axioms ShrincsGolfCandidate.W2.Sec.Circuit.uniform_splitTable
