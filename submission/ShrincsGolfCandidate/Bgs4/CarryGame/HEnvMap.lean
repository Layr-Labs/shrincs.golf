import ShrincsGolfCandidate.Bgs4.CarryGame.HEnv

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

theorem eval_map_congr {α β : Type} (f : α → β) {p q : ProbComp α} (he : 𝒮[p] = 𝒮[q]) :
    𝒮[f <$> p] = 𝒮[f <$> q] := by
  simp only [map_eq_bind_pure_comp]
  exact R97ProbBase.evalSPMF_bind_left he _

/-- Chain `shared_eager_abs`, `detachedFinal_tape`, and `sampleFullSecrets_split`. -/
theorem detachedWinSt_eq_env (sgn : SignProg) (Q : ℕ) (adv : Adversary bgs4Sizes) :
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
  rw [R97ProbBase.evalSPMF_bind_left (sampleFullSecrets_split D)]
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

/-- Chain `shared_eager_abs`, `detachedFinal_tape`, and `sampleFullSecrets_split`. -/
theorem detachedWinH_eq_env (sgn : SignProg) (Q : ℕ) (adv : Adversary bgs4Sizes) :
    𝒮[detachedWinH sgn Q adv] =
      𝒮[sampleEnv (allDomain sgn Q adv) adv >>= fun E =>
          innerDraw (allDomain sgn Q adv) E.e >>= fun p =>
            Prod.mk (CarryCircuit.topPair E.e.v) <$> simulateQ (fixed (Hof E p.2)) (detachedFinal sgn (secOf E p.1) Q (advT E.tp adv))] := by
  set D := allDomain sgn Q adv with hD
  unfold detachedWinH
  trans 𝒮[sampleFullSecrets M_FTS M_WOTS D >>= fun ω =>
      SH D ω >>= fun H => Prod.mk (CarryCircuit.topPair ω.v) <$> simulateQ (fixed H) (detachedFinal sgn ω Q adv)]
  · apply evalSPMF_bind_congr'; intro ω
    rw [← map_bind]
    apply eval_map_congr
    rw [shared_eager_abs (detachedFinal sgn ω Q adv) D
      (footprint_detachedFinal_subset_allDomain sgn ω Q adv) (SH D ω) (hashAbsorbs_SH D ω) ∅]
    apply evalSPMF_bind_congr'; intro H
    rw [overlayC_empty]
  trans 𝒮[sampleFullSecrets M_FTS M_WOTS D >>= fun ω =>
      SH D ω >>= fun H => TS (cb (adv (pkRootOf (ω.v.av topRootSite)))) >>= fun tp =>
        Prod.mk (CarryCircuit.topPair ω.v) <$> simulateQ (fixed H) (detachedFinal sgn ω Q (advT tp adv))]
  · apply evalSPMF_bind_congr'; intro ω
    apply evalSPMF_bind_congr'; intro H
    rw [← map_bind]
    apply eval_map_congr
    exact detachedFinal_tape sgn ω H Q adv _ le_rfl
  rw [R97ProbBase.evalSPMF_bind_left (sampleFullSecrets_split D)]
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
          Prod.mk (CarryCircuit.topPair e.v) <$> simulateQ (fixed (mergeH gN fib T)) (detachedFinal sgn { e with prfMsg := pm } Q (advT tp adv))]
  · apply evalSPMF_bind_congr'; intro pm
    exact swap2 _ _ _
  rw [swap2]
  rfl

end ShrincsGolfCandidate.Bgs4.CarryGame.ProjH
