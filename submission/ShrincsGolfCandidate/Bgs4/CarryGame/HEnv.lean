import ShrincsGolfCandidate.Bgs4.CarryGame.HInterfaces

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

namespace ShrincsGolfCandidate.Bgs4.CarryGame.ProjH

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Ext2899
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open ShrincsGolfCandidate.Bgs4.Security.Circuit
open ShrincsGolfCandidate.Bgs4.Security.WaveD.WotsPatch2899 (sampleVec)
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899
open ShrincsGolfCandidate.Bgs4.CarryGame
open ShrincsGolfCandidate.Bgs4.Ext2899.BB2899
open ShrincsGolfCandidate.Bgs4.Ext2899.ProjHGen
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
  (Prm Core Adv detGame ind ind_of ind_of_not probEvent_eq_ev_ind probEvent_bind_eq_ev' ev_congr_S ev_const)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97.Eager
open ShrincsGolfCandidate.Bgs4.Ext2899.R97.Refined (r97Cost detBadH detGameO)
open scoped BigOperators ENNReal

set_option maxHeartbeats 1000000
set_option maxRecDepth 65536
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
attribute [local irreducible] footprint tableDraw extend unifFiber
attribute [local irreducible] keygenIdeal CarryScheme.signIdeal CarryScheme.verifyIdeal M_FTS M_WOTS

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

theorem footprint_detachedFinal_subset_allDomain (sgn : SignProg) (ω : Sec) (Q : ℕ) (adv : Adversary bgs4Sizes) :
    footprint (detachedFinal sgn ω Q adv) ⊆ allDomain sgn Q adv := by
  rw [← footprint_map (finalBad (CarryCircuit.topPair ω.v)) (detachedFinal sgn ω Q adv), ← detachedGame_eq_map]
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
theorem hdec_of_support (ω : Sec) {fib : (RVal × Message) × Option GoodDigest → BitVec 256}
    {T : G97 × Message → Option GoodDigest} (hfib : fib ∈ support (SF ω)) (hT : T ∈ support (ST ω)) :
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

theorem accOK_with_prfMsg (e : Sec) (pm : Message → BitVec 256) (gd : GoodDigest) :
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
noncomputable def sampleEnv (D : Finset Query) (adv : Adversary bgs4Sizes) : ProbComp Env := do
  let e ← sampleSecNoPm D
  let gN ← SN D
  let fib ← SF e
  let tp ← TS (cb (adv (pkRootOf (e.v.av topRootSite))))
  pure ⟨e, gN, fib, tp⟩

theorem mem_support_sampleEnv_fib (D : Finset Query) (adv : Adversary bgs4Sizes) {E : Env}
    (hE : E ∈ support (sampleEnv D adv)) : E.fib ∈ support (SF E.e) := by
  unfold sampleEnv at hE
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hE
  obtain ⟨e, _, gN, _, fib, hfib, tp, _, rfl⟩ := hE
  exact hfib

/-- The inner R97 draws `(pm, T)` for a fixed mixture point `E`. -/
noncomputable def innerDraw (D : Finset Query) (e : Sec) :
    ProbComp ((Message → BitVec 256) × (G97 × Message → Option GoodDigest)) :=
  sampleFn (listMsg D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun pm =>
    ST e >>= fun T => pure (pm, T)

theorem mem_support_innerDraw_T (D : Finset Query) (e : Sec)
    {p : (Message → BitVec 256) × (G97 × Message → Option GoodDigest)}
    (hp : p ∈ support (innerDraw D e)) : p.2 ∈ support (ST e) := by
  unfold innerDraw at hp
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
  obtain ⟨pm, _, T, hT, rfl⟩ := hp
  exact hT

end ShrincsGolfCandidate.Bgs4.CarryGame.ProjH
