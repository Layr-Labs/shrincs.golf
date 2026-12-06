import ShrincsGolfCandidate.Cubic3S.Security.Proj.BlindProjH

/-!
# EXT-15C-H · `BlindProjHClose2899.lean`: closing `BlindProjHFam`

Completes the §5c `(H)` projection assembly from the seven building-block modules:
1. `footprint_detachedFinal_subset_allDomain`: `footprint (detachedFinal …) ⊆ allDomain …`.
2. `sampleSecNoPm` / `sampleEnv` / `sampleFullSecrets_split`: splits `sampleFullSecrets` into the outer mixture
   `E = (e, gN, fib, tp)` (independent of `prfMsg`) and the inner R97 draws `(pm, T)`.
3. `hdec_of_support`: on the support of `SF` and `ST`, every fiber value decodes back to `T`.
4. `detachedWinSt_eq_env`: chains `shared_eager_abs` (with `SH`), `detachedFinal_tape` (with `K = cb (adv pk)`),
   and `sampleFullSecrets_split`.
5. `detGame_detBadH_eq_eager` and `detGameO_other_eq_eager`: applies `runO_eager` (with `SR` and `ext_empty`)
   to convert the eager R97 run back to `detGame` / `detGameO`.
6. **`detached_projH_explicit`**, **`blindProjHFam_of_complete`**, **`blindProjHFam_plain`**,
   **`blindProjHFam_memo`**, and **`detached_le_family_of_complete`**: closes `BlindProjHFam sgn` for every
   `SignComplete` signer (`signPlain` and `Memo.signIdealMemo`).
7. **`Pfam` ↔ EXT-16B `prmPR` bridge**: exact field equalities, per-digest law `probOutput_distF`, and
   `sampleEnv_wotsRaw_law` (the `wotsRaw` marginal under `sampleEnv` is uniform iid on `listWots D`).
8. **`SignSubPlain` / `detachedFinal_eq_of_noDrop`**: pointwise reduction for a rejection-capped signer (`K = 14`)
   that returns `none ∨ signPlain` — identical to `signPlain` on any run where no sign call drops.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Proj.ProjH

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Wire
open ShrincsGolfCandidate.Cubic3S.Codebook
open ShrincsGolfCandidate.Cubic3S.Scheme
open ShrincsGolfCandidate.Lib.FiniteTable
open ShrincsGolfCandidate.Cubic3S.Security.Circuit
open ShrincsGolfCandidate.Cubic3S.Security.Sim (sampleVec)
open ShrincsGolfCandidate.Cubic3S.Security.Sim hiding detBadH
open ShrincsGolfCandidate.Cubic3S.Security.Proj.BB
open ShrincsGolfCandidate.Lib.ProjHGen
open ShrincsGolfCandidate.Lib.R97
  (Prm Core Adv detGame ind ind_of ind_of_not probEvent_eq_ev_ind probEvent_bind_eq_ev' ev_congr_S ev_const)
open ShrincsGolfCandidate.Lib.R97.Eager
open ShrincsGolfCandidate.Lib.R97.Refined (r97Cost detBadH detGameO)
open scoped BigOperators ENNReal

set_option maxHeartbeats 1000000
set_option maxRecDepth 65536
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
attribute [local irreducible] footprint tableDraw extend unifFiber
attribute [local irreducible] keygenIdeal signIdeal verifyIdeal M_FTS M_WOTS

/-! ### 1. Footprint of `detachedFinal` -/

theorem footprint_map {α β : Type} (f : α → β) (p : OracleComp World α) :
    footprint (f <$> p) = footprint p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [footprint_pure]
  | query_bind q k ih =>
    ext r
    cases q with
    | inl coin =>
      rw [map_eq_bind_pure_comp, bind_assoc, mem_footprint_query_inl, mem_footprint_query_inl]
      exact exists_congr fun x => by rw [← map_eq_bind_pure_comp, ih x]
    | inr hq =>
      rw [map_eq_bind_pure_comp, bind_assoc, mem_footprint_query_inr, mem_footprint_query_inr]
      exact or_congr_right (exists_congr fun x => by rw [← map_eq_bind_pure_comp, ih x])

theorem footprint_detachedFinal_subset_allDomain (sgn : SignProg) (ω : Sec) (Q : ℕ) (adv : Adversary cubicSizes) :
    footprint (detachedFinal sgn ω Q adv) ⊆ allDomain sgn Q adv := by
  rw [← footprint_map finalBad (detachedFinal sgn ω Q adv), ← detachedGame_eq_map]
  exact footprint_detachedGame_subset_allDomain sgn ω Q adv

/-! ### 2. Expectation and support helpers -/

theorem ev_bind {α β : Type} (mx : ProbComp α) (my : α → ProbComp β) (F : β → ℝ≥0∞) :
    expectedValue (mx >>= my) F = expectedValue mx (fun x => expectedValue (my x) F) := by
  simp only [expectedValue_def, probOutput_bind_eq_tsum]
  calc ∑' b, (∑' a, Pr[= a | mx] * Pr[= b | my a]) * F b
      = ∑' b, ∑' a, Pr[= a | mx] * (Pr[= b | my a] * F b) := by
          refine tsum_congr fun b => ?_
          rw [← ENNReal.tsum_mul_right]
          exact tsum_congr fun a => mul_assoc _ _ _
    _ = ∑' a, ∑' b, Pr[= a | mx] * (Pr[= b | my a] * F b) := ENNReal.tsum_comm
    _ = ∑' a, Pr[= a | mx] * ∑' b, Pr[= b | my a] * F b :=
          tsum_congr fun a => ENNReal.tsum_mul_left

theorem ev_congr_support {α : Type} (mx : ProbComp α) {f g : α → ℝ≥0∞}
    (h : ∀ x ∈ support mx, f x = g x) : expectedValue mx f = expectedValue mx g := by
  simp only [expectedValue_def]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ support mx
  · rw [h x hx]
  · rw [probOutput_eq_zero_of_not_mem_support hx, zero_mul, zero_mul]

theorem ev_le_support {α : Type} (mx : ProbComp α) {f g : α → ℝ≥0∞}
    (h : ∀ x ∈ support mx, f x ≤ g x) : expectedValue mx f ≤ expectedValue mx g := by
  simp only [expectedValue_def]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ support mx
  · gcongr; exact h x hx
  · rw [probOutput_eq_zero_of_not_mem_support hx, zero_mul, zero_mul]

theorem probEvent_congr_S {α : Type} {mx my : ProbComp α} (h : 𝒮[mx] = 𝒮[my]) (q : α → Prop) :
    Pr[q | mx] = Pr[q | my] := by
  rw [probEvent_eq_ev_ind, probEvent_eq_ev_ind]
  exact ev_congr_S h _

theorem mem_support_of_evalSPMF_eq {α : Type} {m1 m2 : ProbComp α} (h : 𝒮[m1] = 𝒮[m2]) {x : α} :
    x ∈ support m1 ↔ x ∈ support m2 := by
  have hpo : Pr[= x | m1] = Pr[= x | m2] := by
    rw [probOutput_def, probOutput_def, h]
  rw [← not_iff_not, ← probOutput_eq_zero_iff, ← probOutput_eq_zero_iff, hpo]

theorem mem_support_sampleFn {α β : Type} [DecidableEq α] (L : List α) (dflt : β) (m : ProbComp β)
    {f : α → β} (hf : f ∈ support (sampleFn L dflt m)) : ∀ x ∈ L, f x ∈ support m := by
  induction L generalizing f with
  | nil => intro x hx; cases hx
  | cons a rest ih =>
    simp only [sampleFn, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hf
    obtain ⟨v, hv, f0, hf0, rfl⟩ := hf
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxr
    · simpa using hv
    · by_cases hxa : x = a
      · subst hxa; simpa using hv
      · rw [Function.update_of_ne hxa]; exact ih hf0 x hxr

theorem mem_support_unifFiber' {α β : Type} {instF : Fintype α} {instD : DecidableEq β} {instS : SampleableType α}
    (f : α → β) {b : β} (hb : ∃ a', f a' = b) {a : α} (ha : a ∈ support (@unifFiber α β instF instD instS f b)) :
    f a = b :=
  @mem_support_unifFiber α β instF instD instS f b hb a ha

/-- Support lemma: for `fib ∈ support (SF ω)` and `T ∈ support (ST ω)`, every fiber decodes back to `T`. -/
theorem hdec_of_support (ω : Sec) {fib : (RVal × Message) × Option HMsgOut → BitVec 256}
    {T : G97 × Message → Option HMsgOut} (hfib : fib ∈ support (SF ω)) (hT : T ∈ support (ST ω)) :
    ∀ r m, decFam ω (fib ((r, m), T (ofR r, m))) = T (ofR r, m) := by
  intro r m
  unfold ST at hT
  have hTmem : T (ofR r, m) ∈ support (accDist (Pfam ω)) :=
    mem_support_sampleFn _ _ _ hT (ofR r, m) (mem_listT _)
  have hdecMem : T (ofR r, m) ∈ support (decFam ω <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))) :=
    (mem_support_of_evalSPMF_eq (accDist_Pfam ω)).mp hTmem
  rw [support_map] at hdecMem
  obtain ⟨a0, _, ha0⟩ := hdecMem
  unfold SF at hfib
  rw [mem_support_of_evalSPMF_eq (sampleFnD_erase _ listF_nodup _ _ ((r, m), T (ofR r, m)) (mem_listF _))] at hfib
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hfib
  obtain ⟨v, hv, f0, _, rfl⟩ := hfib
  rw [Function.update_self]
  exact mem_support_unifFiber' (decFam ω) ⟨a0, ha0⟩ hv

/-! ### 3. Reordering `sampleFullSecrets` into `sampleEnv` and the inner `(pm, T)` draws -/

theorem accOK_with_prfMsg (e : Sec) (pm : Message → BitVec 256) (gd : HMsgOut) :
    accOK { e with prfMsg := pm } gd = accOK e gd := by
  unfold accOK; rw [plantedWots_congr (ω1 := { e with prfMsg := pm }) (ω2 := e) rfl]

theorem decFam_with_prfMsg (e : Sec) (pm : Message → BitVec 256) :
    decFam { e with prfMsg := pm } = decFam e := by
  funext a; unfold decFam; cases decodeHMsg a with
  | none => rfl
  | some gd => simp only [accOK_with_prfMsg]

theorem accF_with_prfMsg (e : Sec) (pm : Message → BitVec 256) :
    accF { e with prfMsg := pm } = accF e := by
  funext a; unfold accF; rw [decFam_with_prfMsg]

theorem Pfam_with_prfMsg (e : Sec) (pm : Message → BitVec 256) :
    Pfam { e with prfMsg := pm } = Pfam e := by
  unfold Pfam distF; rw [accF_with_prfMsg, decFam_with_prfMsg]

theorem SF_with_prfMsg (e : Sec) (pm : Message → BitVec 256) :
    SF { e with prfMsg := pm } = SF e := by
  unfold SF; rw [decFam_with_prfMsg]

theorem ST_with_prfMsg (e : Sec) (pm : Message → BitVec 256) :
    ST { e with prfMsg := pm } = ST e := by
  unfold ST; rw [Pfam_with_prfMsg]

theorem SH_with_prfMsg (D : Finset Query) (e : Sec) (pm : Message → BitVec 256) :
    SH D { e with prfMsg := pm } = SH D e := by
  unfold SH; rw [SF_with_prfMsg, ST_with_prfMsg]

/-- All secrets except `prfMsg` (dummy `0` in `prfMsg`). -/
noncomputable def sampleSecNoPm (D : Finset Query) : ProbComp Sec := do
  let sk ← ($ᵗ SecretKey : ProbComp SecretKey)
  let sv ← sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128))
  let av ← sampleFn (listSite D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256))
  let wotsRaw ← sampleFn (listWots D) (fun _ => 0) (sampleVec M_WOTS)
  pure { sk, v := ⟨sv, av⟩, prfMsg := fun _ => 0, wotsRaw }

theorem sampleFullSecrets_split (D : Finset Query) :
    𝒮[sampleFullSecrets M_FTS M_WOTS D] =
      𝒮[sampleSecNoPm D >>= fun e =>
          sampleFn (listMsg D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun pm =>
            pure { e with prfMsg := pm }] := by
  unfold sampleFullSecrets sampleFullSecretsForSk sampleSecNoPm
  simp only [bind_assoc, pure_bind]
  apply evalSPMF_bind_congr'; intro sk
  apply evalSPMF_bind_congr'; intro sv
  apply evalSPMF_bind_congr'; intro av
  exact evalSPMF_bind_bind_swap _ _ _

/-- The outer mixture law on `Env`: secrets (without `prfMsg`), non-`H_msg` table, fibers, and coin tape. -/
noncomputable def sampleEnv (D : Finset Query) (adv : Adversary cubicSizes) : ProbComp Env := do
  let e ← sampleSecNoPm D
  let gN ← SN D
  let fib ← SF e
  let tp ← TS (cb (adv (pkRootOf (e.v.av topRootSite))))
  pure ⟨e, gN, fib, tp⟩

theorem mem_support_sampleEnv_fib (D : Finset Query) (adv : Adversary cubicSizes) {E : Env}
    (hE : E ∈ support (sampleEnv D adv)) : E.fib ∈ support (SF E.e) := by
  unfold sampleEnv at hE
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hE
  obtain ⟨e, _, gN, _, fib, hfib, tp, _, rfl⟩ := hE
  exact hfib

/-- The inner R97 draws `(pm, T)` for a fixed mixture point `E`. -/
noncomputable def innerDraw (D : Finset Query) (e : Sec) :
    ProbComp ((Message → BitVec 256) × (G97 × Message → Option HMsgOut)) :=
  sampleFn (listMsg D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun pm =>
    ST e >>= fun T => pure (pm, T)

theorem mem_support_innerDraw_T (D : Finset Query) (e : Sec)
    {p : (Message → BitVec 256) × (G97 × Message → Option HMsgOut)}
    (hp : p ∈ support (innerDraw D e)) : p.2 ∈ support (ST e) := by
  unfold innerDraw at hp
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
  obtain ⟨pm, _, T, hT, rfl⟩ := hp
  exact hT

/-- Chain `shared_eager_abs`, `detachedFinal_tape`, and `sampleFullSecrets_split`. -/
theorem detachedWinSt_eq_env (sgn : SignProg) (Q : ℕ) (adv : Adversary cubicSizes) :
    𝒮[detachedWinSt sgn Q adv] =
      𝒮[sampleEnv (allDomain sgn Q adv) adv >>= fun E =>
          innerDraw (allDomain sgn Q adv) E.e >>= fun p =>
            simulateQ (fixed (Hof E p.2)) (detachedFinal sgn (secOf E p.1) Q (advT E.tp adv))] := by
  set D := allDomain sgn Q adv with hD
  unfold detachedWinSt
  trans 𝒮[sampleFullSecrets M_FTS M_WOTS D >>= fun ω =>
      SH D ω >>= fun H => simulateQ (fixed H) (detachedFinal sgn ω Q adv)]
  · apply evalSPMF_bind_congr'; intro ω
    rw [shared_eager_abs (detachedFinal sgn ω Q adv) D
      (footprint_detachedFinal_subset_allDomain sgn ω Q adv) (SH D ω) (hashAbsorbs_SH D ω) ∅]
    apply evalSPMF_bind_congr'; intro H
    rw [overlayC_empty]
  trans 𝒮[sampleFullSecrets M_FTS M_WOTS D >>= fun ω =>
      SH D ω >>= fun H => TS (cb (adv (pkRootOf (ω.v.av topRootSite)))) >>= fun tp =>
        simulateQ (fixed H) (detachedFinal sgn ω Q (advT tp adv))]
  · apply evalSPMF_bind_congr'; intro ω
    apply evalSPMF_bind_congr'; intro H
    exact detachedFinal_tape sgn ω H Q adv _ le_rfl
  rw [ShrincsGolfCandidate.Lib.R97ProbBase.evalSPMF_bind_left (sampleFullSecrets_split D)]
  unfold sampleEnv innerDraw SH
  simp only [bind_assoc, pure_bind]
  apply evalSPMF_bind_congr'; intro e
  have hsh : ∀ pm, SF { e with prfMsg := pm } = SF e ∧ ST { e with prfMsg := pm } = ST e :=
    fun pm => ⟨SF_with_prfMsg e pm, ST_with_prfMsg e pm⟩
  simp_rw [SF_with_prfMsg, ST_with_prfMsg]
  rw [swap2]
  apply evalSPMF_bind_congr'; intro gN
  rw [swap2]
  apply evalSPMF_bind_congr'; intro fib
  trans 𝒮[sampleFn (listMsg D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun pm =>
      TS (cb (adv (pkRootOf (e.v.av topRootSite)))) >>= fun tp =>
        ST e >>= fun T =>
          simulateQ (fixed (mergeH gN fib T)) (detachedFinal sgn { e with prfMsg := pm } Q (advT tp adv))]
  · apply evalSPMF_bind_congr'; intro pm
    exact swap2 _ _ _
  rw [swap2]
  rfl

/-! ### 4. Eager R97 bridge via `runO_eager` and `ext_empty` -/

theorem detBadH_otherBad (c : Core G97 Message HMsgOut) (b : Bool) :
    detBadH covGT { c with otherBad := b } ↔ detBadH covGT c := Iff.rfl

theorem SR_bind_ignore_Gd {β : Type} (D : Finset Query) (e : Sec)
    (k : (Message → BitVec 256) → (G97 × Message → Option HMsgOut) → ProbComp β) :
    𝒮[SR D e >>= fun t => k (fun m => ansOf (toR (t.r0 m))) t.T] =
      𝒮[innerDraw D e >>= fun p => k (fun m => ansOf (toR (r0Of p.1 m))) p.2] := by
  unfold SR innerDraw
  simp only [bind_assoc, pure_bind]
  apply evalSPMF_bind_congr'; intro pm
  apply evalSPMF_bind_congr'; intro T
  exact ShrincsGolfCandidate.Lib.R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp) _

theorem SR_bind_r0_T {β : Type} (D : Finset Query) (e : Sec)
    (k : (Message → G97) → (G97 × Message → Option HMsgOut) → ProbComp β) :
    𝒮[SR D e >>= fun t => k t.r0 t.T] =
      𝒮[innerDraw D e >>= fun p => k (r0Of p.1) p.2] := by
  unfold SR innerDraw
  simp only [bind_assoc, pure_bind]
  apply evalSPMF_bind_congr'; intro pm
  apply evalSPMF_bind_congr'; intro T
  exact ShrincsGolfCandidate.Lib.R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp) _

theorem detGame_detBadH_eq_eager (sgn : SignProg) (Q : ℕ) (adv : Adversary cubicSizes) (E : Env) :
    Pr[detBadH covGT | detGame (Pfam E.e) (Aof E adv Q) Q L2899] =
      expectedValue (innerDraw (allDomain sgn Q adv) E.e) (fun p =>
        ind (detBadH covGT (erun (Pfam E.e) (r0Of p.1) p.2 (Aof E adv Q) Q L2899 Lib.R97.emptyCore).1)) := by
  classical
  set D := allDomain sgn Q adv
  set OUT : Core G97 Message HMsgOut × ℕ → Bool := fun p => decide (detBadH covGT p.1) with hOUT
  have hOUT_ob : ∀ c b n, OUT ({ c with otherBad := b }, n) = OUT (c, n) := fun _ _ _ => rfl
  have heag := runO_eager (absorbs_SR D E.e (mem_listMsg_allDomain sgn Q adv))
    (Aof E adv Q) Q L2899 Lib.R97.emptyCore OUT hOUT_ob
  have hLHS : Pr[detBadH covGT | detGame (Pfam E.e) (Aof E adv Q) Q L2899] =
      Pr[= true | Lib.R97.Refined.runO (Pfam E.e) (Aof E adv Q) Q L2899 ⟨Lib.R97.emptyCore, [], []⟩ >>=
        fun p => pure (OUT (p.1.core, p.2))] := by
    rw [Lib.R97.Refined.detGame_eq_detGameO]
    unfold detGameO
    simp only [bind_assoc, pure_bind, Lib.R97.initSt]
    rw [← probEvent_eq_eq_probOutput, probEvent_bind_eq_ev', probEvent_bind_eq_ev']
    refine congrArg (expectedValue _) (funext fun p => ?_)
    simp only [probEvent_pure, OUT, decide_eq_true_eq]
  rw [hLHS, ← probEvent_eq_eq_probOutput, probEvent_congr_S heag]
  simp_rw [ext_empty]
  rw [probEvent_congr_S (SR_bind_r0_T D E.e (fun r0 T =>
    pure (OUT (erun (Pfam E.e) r0 T (Aof E adv Q) Q L2899 Lib.R97.emptyCore))))]
  rw [probEvent_bind_eq_ev']
  refine congrArg (expectedValue _) (funext fun p => ?_)
  rw [probEvent_pure]
  by_cases h : detBadH covGT (erun (Pfam E.e) (r0Of p.1) p.2 (Aof E adv Q) Q L2899 Lib.R97.emptyCore).1
  · rw [ind_of h]; simp only [OUT, decide_eq_true h, if_true]
  · rw [ind_of_not h]; simp only [OUT, decide_eq_false h, Bool.false_eq_true, if_false]

theorem detGameO_other_eq_eager (sgn : SignProg) (Q : ℕ) (adv : Adversary cubicSizes) (E : Env) :
    expectedValue (detGameO (Pfam E.e) (Aof E adv Q) Q L2899) (fun p => (p.2 : ℝ≥0∞)) =
      expectedValue (innerDraw (allDomain sgn Q adv) E.e) (fun p =>
        ((erun (Pfam E.e) (r0Of p.1) p.2 (Aof E adv Q) Q L2899 Lib.R97.emptyCore).2 : ℝ≥0∞)) := by
  set D := allDomain sgn Q adv
  have heag := runO_eager (absorbs_SR D E.e (mem_listMsg_allDomain sgn Q adv))
    (Aof E adv Q) Q L2899 Lib.R97.emptyCore (fun p => p.2) (fun _ _ _ => rfl)
  have hLHS : expectedValue (detGameO (Pfam E.e) (Aof E adv Q) Q L2899) (fun p => (p.2 : ℝ≥0∞)) =
      expectedValue (Lib.R97.Refined.runO (Pfam E.e) (Aof E adv Q) Q L2899 ⟨Lib.R97.emptyCore, [], []⟩ >>=
        fun p => pure p.2) (fun n => (n : ℝ≥0∞)) := by
    unfold detGameO
    simp only [Lib.R97.initSt, ev_bind, expectedValue_pure]
  rw [hLHS, ev_congr_S heag]
  simp_rw [ext_empty]
  rw [ev_congr_S (SR_bind_r0_T D E.e (fun r0 T =>
    pure (erun (Pfam E.e) r0 T (Aof E adv Q) Q L2899 Lib.R97.emptyCore).2))]
  rw [ev_bind]
  simp only [expectedValue_pure]

/-! ### 5. Closing `BlindProjHFam` for every `SignComplete` signer -/

theorem good_badH_le {X : ProbComp DetState} {r : Core G97 Message HMsgOut × ℕ} (hG : Good X r 0) :
    Pr[fun st => finalBadH st = true | X] ≤ ind (detBadH covGT r.1) := by
  by_cases h : detBadH covGT r.1
  · rw [ind_of h]; exact probEvent_le_one
  · rw [ind_of_not h, probEvent_eq_ev_ind]
    have hz : expectedValue X (fun st => ind (finalBadH st = true)) = expectedValue X (fun _ => 0) :=
      ev_congr_support X fun s hs => ind_of_not fun hb => h ((hG s hs).1 hb)
    rw [hz, ev_const]

theorem good_otherCount_eq {X : ProbComp DetState} {r : Core G97 Message HMsgOut × ℕ} (hG : Good X r 0) :
    expectedValue X (fun st => (otherCount st : ℝ≥0∞)) = (r.2 : ℝ≥0∞) := by
  have hc : expectedValue X (fun st => (otherCount st : ℝ≥0∞)) = expectedValue X (fun _ => (r.2 : ℝ≥0∞)) :=
    ev_congr_support X fun s hs => by rw [(hG s hs).2.1, zero_add]
  rw [hc, ev_const]

theorem good_monotone_sd_le {X : ProbComp DetState} {r : Core G97 Message HMsgOut × ℕ} (hG : Good X r 0)
    (Bad : List HMsgOut → Prop) (hmono : ∀ {s t : List HMsgOut}, (∀ x ∈ s, x ∈ t) → Bad s → Bad t) :
    Pr[fun st => Bad st.sd | X] ≤ ind (Bad r.1.sd) := by
  by_cases h : Bad r.1.sd
  · rw [ind_of h]; exact probEvent_le_one
  · rw [ind_of_not h, probEvent_eq_ev_ind]
    have hz : expectedValue X (fun st => ind (Bad st.sd)) = expectedValue X (fun _ => 0) :=
      ev_congr_support X fun s hs => ind_of_not fun hb => h (hmono (hG s hs).2.2 hb)
    rw [hz, ev_const]

theorem detGame_sd_pred_eq_eager (sgn : SignProg) (Q : ℕ) (adv : Adversary cubicSizes) (E : Env)
    (Bad : List HMsgOut → Prop) :
    Pr[fun c => Bad c.sd | detGame (Pfam E.e) (Aof E adv Q) Q L2899] =
      expectedValue (innerDraw (allDomain sgn Q adv) E.e) (fun p =>
        ind (Bad (erun (Pfam E.e) (r0Of p.1) p.2 (Aof E adv Q) Q L2899 Lib.R97.emptyCore).1.sd)) := by
  classical
  set D := allDomain sgn Q adv
  let OUT : Core G97 Message HMsgOut × ℕ → Bool := fun p => decide (Bad p.1.sd)
  have heag := runO_eager (absorbs_SR D E.e (mem_listMsg_allDomain sgn Q adv))
    (Aof E adv Q) Q L2899 Lib.R97.emptyCore OUT (fun _ _ _ => rfl)
  have hLHS : Pr[fun c => Bad c.sd | detGame (Pfam E.e) (Aof E adv Q) Q L2899] =
      Pr[= true | Lib.R97.Refined.runO (Pfam E.e) (Aof E adv Q) Q L2899 ⟨Lib.R97.emptyCore, [], []⟩ >>=
        fun p => pure (OUT (p.1.core, p.2))] := by
    rw [Lib.R97.Refined.detGame_eq_detGameO]
    unfold detGameO
    simp only [bind_assoc, pure_bind, Lib.R97.initSt]
    rw [← probEvent_eq_eq_probOutput, probEvent_bind_eq_ev', probEvent_bind_eq_ev']
    refine congrArg (expectedValue _) (funext fun p => ?_)
    simp only [probEvent_pure, OUT, decide_eq_true_eq]
  rw [hLHS, ← probEvent_eq_eq_probOutput, probEvent_congr_S heag]
  simp_rw [ext_empty]
  rw [probEvent_congr_S (SR_bind_r0_T D E.e (fun r0 T =>
    pure (OUT (erun (Pfam E.e) r0 T (Aof E adv Q) Q L2899 Lib.R97.emptyCore))))]
  rw [probEvent_bind_eq_ev']
  refine congrArg (expectedValue _) (funext fun p => ?_)
  rw [probEvent_pure]
  by_cases h : Bad (erun (Pfam E.e) (r0Of p.1) p.2 (Aof E adv Q) Q L2899 Lib.R97.emptyCore).1.sd
  · rw [ind_of h]; simp only [OUT, decide_eq_true h, if_true]
  · rw [ind_of_not h]; simp only [OUT, decide_eq_false h, Bool.false_eq_true, if_false]

/-- Transport of any monotone bad event on `st.sd` from `detachedWinSt` to `detGame` averaged over `sampleEnv`. -/
theorem detached_monotone_sd_le_explicit {sgn : SignProg} (hS : SignComplete sgn)
    (adv : Adversary cubicSizes) (Q : ℕ)
    (Bad : List HMsgOut → Prop) (hmono : ∀ {s t : List HMsgOut}, (∀ x ∈ s, x ∈ t) → Bad s → Bad t) :
    Pr[fun st => Bad st.sd | detachedWinSt sgn Q adv] ≤
      expectedValue (sampleEnv (allDomain sgn Q adv) adv)
        (fun E => Pr[fun c => Bad c.sd | detGame (Pfam E.e) (Aof E adv Q) Q L2899]) := by
  set D := allDomain sgn Q adv
  have hwin := detachedWinSt_eq_env sgn Q adv
  rw [probEvent_congr_S hwin, probEvent_bind_eq_ev']
  refine ev_le_support (sampleEnv D adv) fun E hE => ?_
  rw [probEvent_bind_eq_ev', detGame_sd_pred_eq_eager sgn Q adv E Bad]
  refine ev_le_support (innerDraw D E.e) fun p hp => ?_
  have hdec := hdec_of_support E.e (mem_support_sampleEnv_fib D adv hE) (mem_support_innerDraw_T D E.e hp)
  exact good_monotone_sd_le (lock_final sgn hS E p.1 p.2 hdec adv Q) Bad hmono

/-- **Explicit `(H)` projection + shared-count theorem** (exposes `sampleEnv`, `Pfam`, `Aof` directly for
    downstream assembly with EXT-16 / EXT-16B / EXT-15A). -/
theorem detached_projH_explicit {sgn : SignProg} (hS : SignComplete sgn) (adv : Adversary cubicSizes) (Q : ℕ) :
    Pr[fun st => finalBadH st = true | detachedWinSt sgn Q adv] ≤
      expectedValue (sampleEnv (allDomain sgn Q adv) adv)
        (fun E => Pr[detBadH covGT | detGame (Pfam E.e) (Aof E adv Q) Q L2899]) ∧
    expectedValue (detachedWinSt sgn Q adv) (fun st => (otherCount st : ℝ≥0∞)) =
      expectedValue (sampleEnv (allDomain sgn Q adv) adv)
        (fun E => expectedValue (detGameO (Pfam E.e) (Aof E adv Q) Q L2899) (fun p => (p.2 : ℝ≥0∞))) := by
  set D := allDomain sgn Q adv with hD
  have hwin := detachedWinSt_eq_env sgn Q adv
  constructor
  · rw [probEvent_congr_S hwin, probEvent_bind_eq_ev']
    refine ev_le_support (sampleEnv D adv) fun E hE => ?_
    rw [probEvent_bind_eq_ev', detGame_detBadH_eq_eager sgn Q adv E]
    refine ev_le_support (innerDraw D E.e) fun p hp => ?_
    have hdec := hdec_of_support E.e (mem_support_sampleEnv_fib D adv hE) (mem_support_innerDraw_T D E.e hp)
    exact good_badH_le (lock_final sgn hS E p.1 p.2 hdec adv Q)
  · rw [ev_congr_S hwin, ev_bind]
    refine ev_congr_support (sampleEnv D adv) fun E hE => ?_
    rw [ev_bind, detGameO_other_eq_eager sgn Q adv E]
    refine ev_congr_support (innerDraw D E.e) fun p hp => ?_
    have hdec := hdec_of_support E.e (mem_support_sampleEnv_fib D adv hE) (mem_support_innerDraw_T D E.e hp)
    exact good_otherCount_eq (lock_final sgn hS E p.1 p.2 hdec adv Q)

/-- **`BlindProjHFam` closed for every `SignComplete` signer.** -/
theorem blindProjHFam_of_complete {sgn : SignProg} (hS : SignComplete sgn) : BlindProjHFam sgn :=
  fun adv Q _ _ =>
    ⟨Env, sampleEnv (allDomain sgn Q adv) adv, fun E => Pfam E.e, fun E => Aof E adv Q,
      detached_projH_explicit hS adv Q⟩

/-- **`BlindProjHFam` for `signPlain`.** -/
theorem blindProjHFam_plain : BlindProjHFam signPlain :=
  blindProjHFam_of_complete signComplete_plain


/-- Composition with EXT-15C-O's `BlindProjOCount` into the explicit family R97-cost bound. -/
theorem detached_le_family_explicit {sgn : SignProg} (hS : SignComplete sgn) (hO : BlindProjOCount sgn)
    (adv : Adversary cubicSizes) (Q : ℕ) (h1 : 1 ≤ Q) (h2 : Q ≤ 2 ^ 127) :
    Pr[= true | sampleFullSecrets M_FTS M_WOTS (allDomain sgn Q adv) >>= fun ω =>
        (simulateQ shared (detachedGame sgn ω Q adv)).run' ∅] ≤
      expectedValue (sampleEnv (allDomain sgn Q adv) adv)
        (fun E => r97Cost (Pfam E.e) covGT c2899 (Aof E adv Q) Q L2899) := by
  have ⟨hHle, hcnt⟩ := detached_projH_explicit hS adv Q
  refine (detachedWin_le_split sgn Q adv).trans ?_
  have hsum : expectedValue (sampleEnv (allDomain sgn Q adv) adv)
        (fun E => r97Cost (Pfam E.e) covGT c2899 (Aof E adv Q) Q L2899) =
      expectedValue (sampleEnv (allDomain sgn Q adv) adv)
        (fun E => Pr[detBadH covGT | detGame (Pfam E.e) (Aof E adv Q) Q L2899]) +
      c2899 * expectedValue (sampleEnv (allDomain sgn Q adv) adv)
        (fun E => expectedValue (detGameO (Pfam E.e) (Aof E adv Q) Q L2899) (fun p => (p.2 : ℝ≥0∞))) := by
    rw [← expectedValue_const_mul', ← expectedValue_add]
    rfl
  rw [hsum, add_comm (expectedValue (sampleEnv _ _) _)]
  refine add_le_add ?_ hHle
  rw [← hcnt]
  exact hO adv Q h1 h2

/-! ### 6. `Pfam` ↔ EXT-16B `prmPR` bridge lemmas -/

theorem Pfam_line (ω : Sec) : (Pfam ω).line = P2899.line := rfl
theorem Pfam_T (ω : Sec) : (Pfam ω).T = P2899.T := rfl
theorem Pfam_r0Dist (ω : Sec) : (Pfam ω).r0Dist = P2899.r0Dist := rfl
theorem Pfam_oth (ω : Sec) : (Pfam ω).oth = P2899.oth := rfl
theorem Pfam_acc (ω : Sec) : (Pfam ω).acc = (accF ω <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))) := rfl
theorem Pfam_dist (ω : Sec) : (Pfam ω).dist = distF ω := rfl

theorem card_accF_true (ω : Sec) :
    (Finset.univ.filter fun a : BitVec 256 => accF ω a = true).card =
      HMSG_MULT * (Finset.univ.filter fun gd : HMsgOut => accOK ω gd = true).card := by
  classical
  have hbi : (Finset.univ.filter fun a : BitVec 256 => accF ω a = true) =
      (Finset.univ.filter fun gd : HMsgOut => accOK ω gd = true).biUnion
        (fun gd => Finset.univ.filter fun a : BitVec 256 => decodeHMsg a = some gd) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    simp only [accF, decFam]
    constructor
    · intro h
      cases hd : decodeHMsg a with
      | none => rw [hd] at h; simp at h
      | some gd =>
        rw [hd] at h; dsimp only at h
        have hok : accOK ω gd = true := by
          cases hg : accOK ω gd
          · rw [hg] at h; simp at h
          · rfl
        exact ⟨gd, hok, rfl⟩
    · rintro ⟨gd, hok, hd⟩
      simp [hd, hok]
  rw [hbi, Finset.card_biUnion]
  · simp_rw [card_decodeHMsg_fiber]
    rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  · intro g1 _ g2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2
    exact hne (Option.some.inj (ha1.symm.trans ha2))

theorem tsum_ite_const {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] (c : ℝ≥0∞) :
    (∑' a : α, if P a then c else 0) = ((Finset.univ.filter P).card : ℝ≥0∞) * c := by
  rw [tsum_fintype, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

/-- Exact per-digest law of `(Pfam ω).dist` when at least one digest survives: uniform over `{gd | accOK ω gd}`.
    Identifies `distF ω` with EXT-16B's `prDigest (survivors …)` (uniform position on survivors × uniform body). -/
theorem probOutput_distF (ω : Sec) (gd : HMsgOut) (hne : ∃ gd0 : HMsgOut, accOK ω gd0 = true) :
    Pr[= gd | distF ω] =
      if accOK ω gd = true then
        ((Finset.univ.filter fun gd' : HMsgOut => accOK ω gd' = true).card : ℝ≥0∞)⁻¹
      else 0 := by
  classical
  have ha0 : ∃ a0 : BitVec 256, accF ω a0 = true := by
    obtain ⟨gd0, hgd0⟩ := hne
    have hcard := card_decodeHMsg_fiber gd0
    have hpos : 0 < (Finset.univ.filter fun a : BitVec 256 => decodeHMsg a = some gd0).card := by
      rw [hcard]; unfold HMSG_MULT T_GATE Q2_HMSG Q3_HMSG; decide
    obtain ⟨a0, ha0⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha0
    exact ⟨a0, by simp [accF, decFam, ha0, hgd0]⟩
  unfold distF
  rw [probOutput_bind_eq_tsum]
  set N : ℕ := (Finset.univ.filter fun a' : BitVec 256 => accF ω a' = true).card with hNdef
  have hterm : ∀ a : BitVec 256,
      Pr[= a | unifFiber (accF ω) true] *
        Pr[= gd | match decFam ω a with | some g => pure g | none => distGD] =
      if decodeHMsg a = some gd ∧ accOK ω gd = true then (N : ℝ≥0∞)⁻¹ else 0 := by
    intro a
    by_cases hacc : accF ω a = true
    · have hpo : Pr[= a | unifFiber (accF ω) true] = (N : ℝ≥0∞)⁻¹ := by
        have hself := probOutput_unifFiber_self (accF ω) a
        rw [hacc] at hself
        exact hself
      rw [hpo]
      unfold accF decFam at hacc
      cases hd : decodeHMsg a with
      | none => simp only [hd, Option.isSome_none, Bool.false_eq_true] at hacc
      | some g =>
        simp only [hd] at hacc
        have hok : accOK ω g = true := by
          cases hg : accOK ω g
          · simp only [hg, Bool.false_eq_true, if_false, Option.isSome_none, Bool.false_eq_true] at hacc
          · rfl
        have hdec : decFam ω a = some g := by simp only [decFam, hd, hok, if_true]
        rw [hdec]
        by_cases hge : g = gd
        · subst hge
          rw [probOutput_pure_self, mul_one, if_pos ⟨rfl, hok⟩]
        · rw [probOutput_pure, if_neg (Ne.symm hge), mul_zero, if_neg]
          rintro ⟨hd', _⟩
          exact hge (Option.some.inj hd')
    · rw [probOutput_unifFiber_ne (accF ω) ha0 hacc, zero_mul]
      rw [if_neg]
      rintro ⟨hd, hok⟩
      exact hacc (by simp only [accF, decFam, hd, hok, if_true, Option.isSome_some])
  refine (tsum_congr hterm).trans ?_
  rw [tsum_ite_const (fun a : BitVec 256 => decodeHMsg a = some gd ∧ accOK ω gd = true)]
  by_cases hok : accOK ω gd = true
  · rw [if_pos hok]
    have hfilt : (Finset.univ.filter fun a : BitVec 256 => decodeHMsg a = some gd ∧ accOK ω gd = true) =
        Finset.univ.filter fun a : BitVec 256 => decodeHMsg a = some gd := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hok, and_true]
    rw [hfilt, card_decodeHMsg_fiber gd, hNdef, card_accF_true ω, Nat.cast_mul, ENNReal.mul_inv]
    · have hm0 : (HMSG_MULT : ℝ≥0∞) ≠ 0 := by unfold HMSG_MULT T_GATE Q2_HMSG Q3_HMSG; norm_num
      rw [← mul_assoc, ENNReal.mul_inv_cancel hm0 (ENNReal.natCast_ne_top _), one_mul]
    · left; unfold HMSG_MULT T_GATE Q2_HMSG Q3_HMSG; norm_num
    · left; exact ENNReal.natCast_ne_top _
  · rw [if_neg hok]
    have hemp : (Finset.univ.filter fun a : BitVec 256 => decodeHMsg a = some gd ∧ accOK ω gd = true) = ∅ := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, hok, Bool.false_eq_true, and_false,
        Finset.notMem_empty]
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul]

/-- The marginal law of `E.e.wotsRaw` under `sampleEnv D adv` is the iid uniform WOTS table on `listWots D`. -/
theorem sampleEnv_wotsRaw_law (D : Finset Query) (adv : Adversary cubicSizes) :
    𝒮[(fun E : Env => E.e.wotsRaw) <$> sampleEnv D adv] =
      𝒮[sampleFn (listWots D) (fun _ => 0) (sampleVec M_WOTS)] := by
  unfold sampleEnv sampleSecNoPm
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp]
  trans 𝒮[($ᵗ SecretKey : ProbComp SecretKey) >>= fun _ =>
      sampleFn (listSeed D) 0 ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun _ =>
        sampleFn (listSite D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun _ =>
          sampleFn (listWots D) (fun _ => 0) (sampleVec M_WOTS) >>= fun wotsRaw => pure wotsRaw]
  · apply evalSPMF_bind_congr'; intro sk
    apply evalSPMF_bind_congr'; intro sv
    apply evalSPMF_bind_congr'; intro av
    apply evalSPMF_bind_congr'; intro wotsRaw
    rw [ShrincsGolfCandidate.Lib.R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp)]
    rw [ShrincsGolfCandidate.Lib.R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp)]
    exact ShrincsGolfCandidate.Lib.R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp) _
  · rw [ShrincsGolfCandidate.Lib.R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp)]
    rw [ShrincsGolfCandidate.Lib.R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp)]
    rw [ShrincsGolfCandidate.Lib.R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp)]
    simp

/-! ### 7. Reduction helper for rejection-capped signers (`SignSubPlain`, e.g. EXT-11B's `K = 14` cap) -/

/-- A signer that either returns `none` (e.g. hits the `K = 14` rejection cap) or agrees with `signPlain`. -/
def SignSubPlain (sgn : SignProg) : Prop :=
  ∀ (base : Hash) (ω : Sec) (msg : Message),
    evalWithAnswerFn (fullOverlay base ω) (sgn (ω.sk, msg)) = none ∨
    evalWithAnswerFn (fullOverlay base ω) (sgn (ω.sk, msg)) =
      (evalWithAnswerFn base (prSearch ω msg M_FTS 0)).bind (fun p => plantedSig ω msg p.1 p.2)

theorem signSubPlain_of_complete {sgn : SignProg} (hS : SignComplete sgn) : SignSubPlain sgn :=
  fun base ω msg => Or.inr (hS base ω msg)

/-- Pointwise agreement of `detachedInteract`: if `sgn` agrees with `signPlain` on every message under
    `(ω, H)`, then the detached interactions under `fixed H` are identical. -/
theorem detachedInteract_eq_of_agree (sgn : SignProg) (ω : Sec) (H : Hash)
    (hagree : ∀ msg, evalWithAnswerFn (fullOverlay H ω) (sgn (ω.sk, msg)) =
      evalWithAnswerFn (fullOverlay H ω) (signPlain (ω.sk, msg)))
    {α : Type} (p : OracleComp Spec α) :
    ∀ rem srem st,
      simulateQ (fixed H) (detachedInteract sgn ω p rem srem st) =
        simulateQ (fixed H) (detachedInteract signPlain ω p rem srem st) := by
  induction p using OracleComp.inductionOn with
  | pure a => intro rem srem st; rfl
  | query_bind q k ih =>
    intro rem srem st
    rcases q with (n | hq) | msg
    · simp only [detachedInteract_query, simulateQ_bind, simulateQ_spec_query]
      congr 1; funext x; exact ih x rem srem st
    · simp only [detachedInteract_query]
      by_cases h0 : rem = 0
      · simp only [h0, if_true]
      · simp only [h0, if_false, simulateQ_bind, simulateQ_fixed_detachedQuery, pure_bind]
        exact ih _ (rem - 1) srem _
    · simp only [detachedInteract_query]
      by_cases h0 : rem = 0 ∨ srem = 0
      · simp only [h0, if_true]
      · simp only [h0, if_false, simulateQ_bind, simulateQ_fixed_signStepDet, pure_bind]
        have hstep : signStepDetFixed sgn ω H st msg = signStepDetFixed signPlain ω H st msg := by
          unfold signStepDetFixed; rw [hagree msg]
        rw [hstep]
        exact ih _ (rem - 1) (srem - 1) _

theorem detachedFinal_eq_of_agree (sgn : SignProg) (ω : Sec) (H : Hash) (Q : ℕ) (adv : Adversary cubicSizes)
    (hagree : ∀ msg, evalWithAnswerFn (fullOverlay H ω) (sgn (ω.sk, msg)) =
      evalWithAnswerFn (fullOverlay H ω) (signPlain (ω.sk, msg))) :
    simulateQ (fixed H) (detachedFinal sgn ω Q adv) =
      simulateQ (fixed H) (detachedFinal signPlain ω Q adv) := by
  unfold detachedFinal
  simp only [simulateQ_bind]
  rw [detachedInteract_eq_of_agree sgn ω H hagree]

end ShrincsGolfCandidate.Cubic3S.Security.Proj.ProjH
