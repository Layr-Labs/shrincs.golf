import ShrincsGolfCandidate.M167_2832.Pis2Pot
import ShrincsGolfCandidate.M167_2832.SecO5Full

/-!
# PIS-2 (WP4/WP6 lemmas): the H-bill, the 3-way split and the closure for the PIS tables (`Pis2Hop.lean`)

For the PIS planted tables `sampleFullSecretsPIS F` (M167 tables + `pisComplete F`):
* `detached_projH_explicit_PIS`: H-bill, BadHalfCasc and #other projections (replay, support-wise);
* `detachedWin_le_split3_PIS`: the 3-way split (replay);
* `pis_hdet`: the `hdet` bound of `ideal_secure_m167`, from D1 (`detached_finalBadOSafe_le_PIS`);
* `prob_bad_key_sampleEnvPIS_le`: key-failure mass (only `wotsRaw`, unchanged);
* `pis_closure`: if `real ≤ detached_PIS + 2^-145`, the filed `Q / 2^127` follows with the unchanged
  `O5_m167_full` (the PIS change adds no term).
-/

namespace ShrincsGolfCandidate.M167_2832.Pis2

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.OccComplete
open ShrincsGolfCandidate.M167_2832.PRTail (epsPR)
open ShrincsGolfCandidate.M167_2832.Budgets
  (M167Sizes m167Sub idealProgram OutputRefines CompRefines tableDraw extend)
open ShrincsGolfCandidate.M167_2832.SecTransfer
open ShrincsGolfCandidate.M167_2832.SecCircuit hiding M_WOTS htSearchCap htSearchCap_le htSearchCap_M_WOTS M_WOTS_le_pow24
open ShrincsGolfCandidate.M167_2832.SecFrame
open ShrincsGolfCandidate.M167_2832.SecDisclosed
open ShrincsGolfCandidate.M167_2832.SecPatch
open ShrincsGolfCandidate.M167_2832.SecOverlay
open ShrincsGolfCandidate.M167_2832.SecSignSecrets
open ShrincsGolfCandidate.M167_2832.SecDetached
open ShrincsGolfCandidate.M167_2832.SecProjH
open ShrincsGolfCandidate.M167_2832.SecProjO2
open ShrincsGolfCandidate.M167_2832.MaxFormClosure
open ShrincsGolfCandidate.M167_2832.SecFinish
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (detGame ind ind_of ind_of_not probEvent_eq_ev_ind ev_const)
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail (exp_neg255_le)
open scoped BigOperators ENNReal

set_option maxHeartbeats 1200000
set_option maxRecDepth 65536
set_option autoImplicit false
set_option linter.constructorNameAsVariable false

variable (F : PisFamily)

/-- `sampleSecNoPm` with completed starts. -/
noncomputable def sampleSecNoPmPIS (D : Finset Query) : ProbComp Sec :=
  sampleSecNoPm D >>= fun e => pure (pisComplete F e)

/-- `sampleEnv` with completed starts. -/
noncomputable def sampleEnvPIS (D : Finset Query) (adv : Adversary M167Sizes) : ProbComp Env := do
  let e ← sampleSecNoPmPIS F D
  let gN ← SN D
  let fib ← SF e
  let tp ← TS (cb (adv (pkRootOf (e.v.av topRootSite))))
  pure ⟨e, gN, fib, tp⟩

section D2Replay
open ShrincsGolfCandidate.M167_2832.SecR97Eager
open ShrincsGolfCandidate.Bgs4.Ext2899
open ShrincsGolfCandidate.Bgs4.Ext2899.R97

theorem sampleFullSecretsPIS_split (D : Finset Query) :
    𝒮[sampleFullSecretsPIS F D] =
      𝒮[sampleSecNoPmPIS F D >>= fun e =>
          sampleFn (listMsg D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun pm =>
            pure { e with prfMsg := pm }] := by
  unfold sampleFullSecretsPIS sampleSecNoPmPIS
  rw [R97ProbBase.evalSPMF_bind_left (sampleFullSecrets_split D)]
  simp only [bind_assoc, pure_bind]
  rfl

theorem detachedWinStPIS_eq_env (Q : ℕ) (adv : Adversary M167Sizes) :
    𝒮[detachedWinStPIS F Q adv] =
      𝒮[sampleEnvPIS F (allDomain Q adv) adv >>= fun E =>
          innerDraw (allDomain Q adv) E.e >>= fun p =>
            simulateQ (fixed (Hof E p.2)) (detachedFinal (secOf E p.1) Q (advT E.tp adv))] := by
  set D := allDomain Q adv with hD
  unfold detachedWinStPIS
  trans 𝒮[sampleFullSecretsPIS F D >>= fun ω =>
      SH D ω >>= fun H => simulateQ (fixed H) (detachedFinal ω Q adv)]
  · apply evalSPMF_bind_congr'; intro ω
    rw [shared_eager_abs (detachedFinal ω Q adv) D
      (footprint_detachedFinal_subset_allDomain ω Q adv) (SH D ω) (hashAbsorbs_SH D ω) ∅]
    apply evalSPMF_bind_congr'; intro H
    rw [overlayC_empty]
  trans 𝒮[sampleFullSecretsPIS F D >>= fun ω =>
      SH D ω >>= fun H => TS (cb (adv (pkRootOf (ω.v.av topRootSite)))) >>= fun tp =>
        simulateQ (fixed H) (detachedFinal ω Q (advT tp adv))]
  · apply evalSPMF_bind_congr'; intro ω
    apply evalSPMF_bind_congr'; intro H
    exact detachedFinal_tape ω H Q adv _ le_rfl
  rw [R97ProbBase.evalSPMF_bind_left (sampleFullSecretsPIS_split F D)]
  unfold sampleEnvPIS innerDraw SH
  simp only [bind_assoc, pure_bind]
  apply evalSPMF_bind_congr'; intro e
  simp_rw [SF_with_prfMsg, ST_with_prfMsg]
  rw [swap2]
  apply evalSPMF_bind_congr'; intro gN
  rw [swap2]
  apply evalSPMF_bind_congr'; intro fib
  trans 𝒮[sampleFn (listMsg D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun pm =>
      TS (cb (adv (pkRootOf (e.v.av topRootSite)))) >>= fun tp =>
        ST e >>= fun T =>
          simulateQ (fixed (mergeH gN fib T)) (detachedFinal ({ e with prfMsg := pm } : Sec) Q (advT tp adv))]
  · apply evalSPMF_bind_congr'; intro pm; exact swap2 _ _ _
  rw [swap2]; rfl

theorem mem_support_sampleEnvPIS_fib (D : Finset Query) (adv : Adversary M167Sizes) {E : Env}
    (hE : E ∈ support (sampleEnvPIS F D adv)) : E.fib ∈ support (SF E.e) := by
  unfold sampleEnvPIS at hE
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hE
  obtain ⟨e, _, gN, _, fib, hfib, tp, _, rfl⟩ := hE
  exact hfib

/-- **D2.** `detached_projH_explicit` under the PIS sampler: proved by replaying the M167 proof
(support-wise in the secrets: `detachedWinSt_eq_env` + per-`Env` lock-step lemmas). -/
theorem detached_projH_explicit_PIS (adv : Adversary M167Sizes) (Q : ℕ) :
    Pr[fun st => finalBadH st = true | detachedWinStPIS F Q adv] ≤
      expectedValue (sampleEnvPIS F (allDomain Q adv) adv)
        (fun E => Pr[detBadH covBgs | detGame (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)]) ∧
    Pr[fun st => BadHalfCasc st.sd | detachedWinStPIS F Q adv] ≤
      expectedValue (sampleEnvPIS F (allDomain Q adv) adv)
        (fun E => Pr[fun c => BadHalfCasc c.sd | detGame (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)]) ∧
    expectedValue (detachedWinStPIS F Q adv) (fun st => (otherCount st : ℝ≥0∞)) =
      expectedValue (sampleEnvPIS F (allDomain Q adv) adv)
        (fun E => expectedValue (detGameO (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)) (fun p => (p.2 : ℝ≥0∞))) := by
  set D := allDomain Q adv with hD
  have hwin := detachedWinStPIS_eq_env F Q adv
  refine ⟨?_, ?_, ?_⟩
  · rw [probEvent_congr_S hwin, probEvent_bind_eq_ev']
    refine ev_le_support (sampleEnvPIS F D adv) fun E hE => ?_
    rw [probEvent_bind_eq_ev', detGame_pred_eq_eager Q adv E (detBadH covBgs) (fun _ _ => Iff.rfl)]
    refine ev_le_support (innerDraw D E.e) fun p hp => ?_
    have hdec := hdec_of_support E.e (mem_support_sampleEnvPIS_fib F D adv hE) (mem_support_innerDraw_T D E.e hp)
    exact good_badH_le (lock_final E p.1 p.2 hdec adv Q)
  · rw [probEvent_congr_S hwin, probEvent_bind_eq_ev']
    refine ev_le_support (sampleEnvPIS F D adv) fun E hE => ?_
    rw [probEvent_bind_eq_ev', detGame_pred_eq_eager Q adv E (fun c => BadHalfCasc c.sd) (fun _ _ => Iff.rfl)]
    refine ev_le_support (innerDraw D E.e) fun p hp => ?_
    have hdec := hdec_of_support E.e (mem_support_sampleEnvPIS_fib F D adv hE) (mem_support_innerDraw_T D E.e hp)
    exact good_badHalfCasc_le (lock_final E p.1 p.2 hdec adv Q)
  · rw [ev_congr_S hwin, ev_bind]
    refine ev_congr_support (sampleEnvPIS F D adv) fun E hE => ?_
    rw [ev_bind, detGameO_other_eq_eager Q adv E]
    refine ev_congr_support (innerDraw D E.e) fun p hp => ?_
    have hdec := hdec_of_support E.e (mem_support_sampleEnvPIS_fib F D adv hE) (mem_support_innerDraw_T D E.e hp)
    exact good_otherCount_eq (lock_final E p.1 p.2 hdec adv Q)

/-- `wotsRaw` has the same law under `sampleEnvPIS` as under `sampleEnv` (the completion keeps it). -/
theorem sampleEnvPIS_wotsRaw_law (D : Finset Query) (adv : Adversary M167Sizes) :
    𝒮[(fun E : Env => E.e.wotsRaw) <$> sampleEnvPIS F D adv] =
      𝒮[(fun E : Env => E.e.wotsRaw) <$> sampleEnv D adv] := by
  unfold sampleEnvPIS sampleEnv sampleSecNoPmPIS
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp]
  apply evalSPMF_bind_congr'; intro e
  rw [R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp)]
  rw [R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp)]
  rw [R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp)]
  rw [R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp)]
  rw [R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp)]
  rw [R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp)]
  rfl

end D2Replay

theorem survivingPos_congr {e1 e2 : Sec} (h : e1.wotsRaw = e2.wotsRaw) :
    survivingPos e1 = survivingPos e2 := by
  unfold survivingPos posOK
  rw [plantedWots_congr h]

/-! ### D3. 3-way split under the PIS sampler (replay of the M167 proof) -/

theorem detachedWinPIS_eq (Q : Nat) (adv : Adversary M167Sizes) :
    Pr[= true | sampleFullSecretsPIS F (allDomain Q adv) >>= fun ω =>
        (simulateQ shared (detachedGame ω Q adv)).run' ∅] =
      Pr[fun st => finalBad st = true | detachedWinStPIS F Q adv] := by
  unfold detachedWinStPIS detachedGame
  rw [probOutput_bind_eq_tsum, probEvent_bind_eq_tsum]
  refine tsum_congr fun ω => ?_; congr 1
  rw [simulateQ_map, StateT.run'_eq, StateT.run'_eq, StateT.run_map,
    ← probEvent_eq_eq_probOutput, probEvent_map, probEvent_map, probEvent_map]
  rfl

theorem detachedWinStPIS_safeSync (Q : Nat) (adv : Adversary M167Sizes) {st : DetState}
    (hst : st ∈ support (detachedWinStPIS F Q adv)) : SafeSync st := by
  unfold detachedWinStPIS at hst
  rw [mem_support_bind_iff] at hst
  rcases hst with ⟨ω, _, hstω⟩
  have hsup : support ((simulateQ shared (detachedFinal ω Q adv)).run' ∅) =
      support (tableDraw (allDomain Q adv) >>= fun g =>
        simulateQ (fixed (extend (allDomain Q adv) ∅ g)) (detachedFinal ω Q adv)) := by
    ext x
    have hpo : Pr[= x | (simulateQ shared (detachedFinal ω Q adv)).run' ∅] =
        Pr[= x | tableDraw (allDomain Q adv) >>= fun g =>
          simulateQ (fixed (extend (allDomain Q adv) ∅ g)) (detachedFinal ω Q adv)] := by
      rw [← probOutput_evalSPMF,
        shared_eager (detachedFinal ω Q adv) (allDomain Q adv) (footprint_detachedFinal_subset_allDomain ω Q adv) ∅,
        probOutput_evalSPMF]
    rw [← not_iff_not, ← probOutput_eq_zero_iff, ← probOutput_eq_zero_iff, hpo]
  rw [hsup, mem_support_bind_iff] at hstω
  rcases hstω with ⟨g, _, hstg⟩
  exact detachedFinal_fixed_safeSync ω (extend (allDomain Q adv) ∅ g) Q adv hstg

/-- **D3.** `detachedWin_le_split3` under the PIS sampler (proved). -/
theorem detachedWin_le_split3_PIS (Q : Nat) (adv : Adversary M167Sizes) :
    Pr[= true | sampleFullSecretsPIS F (allDomain Q adv) >>= fun ω =>
        (simulateQ shared (detachedGame ω Q adv)).run' ∅] ≤
      Pr[fun st => finalBadOSafe st = true | detachedWinStPIS F Q adv] +
      Pr[fun st => finalBadH st = true | detachedWinStPIS F Q adv] +
      Pr[fun st => BadHalfCasc st.sd | detachedWinStPIS F Q adv] := by
  rw [detachedWinPIS_eq F]
  have h1 : Pr[fun st => finalBad st = true | detachedWinStPIS F Q adv] ≤
      Pr[fun st => (finalBadOSafe st = true ∨ finalBadH st = true) ∨ BadHalfCasc st.sd |
        detachedWinStPIS F Q adv] := by
    refine probEvent_mono fun st hsup hfb => ?_
    by_cases hhc : BadHalfCasc st.sd
    · exact Or.inr hhc
    · left
      have hsync : st.badNow = st.badNowSafe := detachedWinStPIS_safeSync F Q adv hsup hhc
      unfold finalBad at hfb; unfold finalBadOSafe finalBadH
      rw [hsync] at hfb
      cases hb : st.badNowSafe <;> cases ht : st.tag3.any (hmsgBadEntry st) <;> simp [hb, ht] at hfb ⊢
      exact hfb
  exact h1.trans <| (probEvent_or_le _ _ _).trans <| add_le_add (probEvent_or_le _ _ _) le_rfl

private theorem otherCountO_eq_otherCount' (st : DetState) : otherCountO st = otherCount st := rfl

/-- **D4.** The `hdet` bound of `ideal_secure_m167` for the PIS detached game, proved from D1-D3. -/
theorem pis_hdet (hskip : SkipRuleW) (adv : Adversary M167Sizes) (Q : Nat) :
    Pr[= true | sampleFullSecretsPIS F (allDomain Q adv) >>= fun ω =>
        (simulateQ shared (detachedGame ω Q adv)).run' ∅] ≤
      expectedValue (sampleEnvPIS F (allDomain Q adv) adv) (fun E =>
        r97Cost (Pfam E.e) covBgs cMax (Aof E adv Q) Q (2 ^ 40) +
          Pr[fun c => BadHalfCasc c.sd | detGame (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)]) := by
  set D := allDomain Q adv
  obtain ⟨hprojH, hprojHC, hprojO⟩ := detached_projH_explicit_PIS F adv Q
  have hO := detached_finalBadOSafe_le_PIS F hskip adv Q
  have hO' : Pr[fun st => finalBadOSafe st = true | detachedWinStPIS F Q adv] ≤
      cMax * expectedValue (sampleEnvPIS F D adv)
        (fun E => expectedValue (detGameO (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)) (fun p => (p.2 : ℝ≥0∞))) := by
    simpa only [otherCountO_eq_otherCount', hprojO] using hO
  calc Pr[= true | sampleFullSecretsPIS F D >>= fun ω =>
          (simulateQ shared (detachedGame ω Q adv)).run' ∅]
      ≤ Pr[fun st => finalBadOSafe st = true | detachedWinStPIS F Q adv] +
        Pr[fun st => finalBadH st = true | detachedWinStPIS F Q adv] +
        Pr[fun st => BadHalfCasc st.sd | detachedWinStPIS F Q adv] := detachedWin_le_split3_PIS F Q adv
    _ ≤ (cMax * expectedValue (sampleEnvPIS F D adv)
          (fun E => expectedValue (detGameO (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)) (fun p => (p.2 : ℝ≥0∞))) +
        expectedValue (sampleEnvPIS F D adv)
          (fun E => Pr[detBadH covBgs | detGame (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)])) +
        expectedValue (sampleEnvPIS F D adv)
          (fun E => Pr[fun c => BadHalfCasc c.sd | detGame (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)]) :=
        add_le_add (add_le_add hO' hprojH) hprojHC
    _ = expectedValue (sampleEnvPIS F D adv) (fun E =>
          r97Cost (Pfam E.e) covBgs cMax (Aof E adv Q) Q (2 ^ 40) +
            Pr[fun c => BadHalfCasc c.sd | detGame (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)]) := by
        rw [← expectedValue_const_mul', ← expectedValue_add, ← expectedValue_add]
        congr 1; funext E; unfold r97Cost; ring

/-- **D5.** Key-failure mass under `sampleEnvPIS` (depends on `wotsRaw` only, whose law is unchanged). -/
theorem prob_bad_key_sampleEnvPIS_le (Q : Nat) (adv : Adversary M167Sizes) :
    Pr[fun E : Env => (survivingPos E.e).card < M_PR | sampleEnvPIS F (allDomain Q adv) adv] ≤
      ENNReal.ofReal (2 * PRTail.epsPR) := by
  set D := allDomain Q adv
  let mk : (WotsLeaf → Fin M_WOTS → BitVec 256) → Sec := fun wr =>
    { sk := 0, v := ⟨fun _ => 0, fun _ => 0⟩, prfMsg := fun _ => 0, wotsRaw := wr }
  have h1 : Pr[fun E : Env => (survivingPos E.e).card < M_PR | sampleEnvPIS F D adv] =
      Pr[fun wr => (survivingPos (mk wr)).card < M_PR | (fun E : Env => E.e.wotsRaw) <$> sampleEnvPIS F D adv] := by
    rw [probEvent_map]; congr 1
  have h2 : Pr[fun E : Env => (survivingPos E.e).card < M_PR | sampleEnv D adv] =
      Pr[fun wr => (survivingPos (mk wr)).card < M_PR | (fun E : Env => E.e.wotsRaw) <$> sampleEnv D adv] := by
    rw [probEvent_map]; congr 1
  calc Pr[fun E : Env => (survivingPos E.e).card < M_PR | sampleEnvPIS F D adv]
      = Pr[fun wr => (survivingPos (mk wr)).card < M_PR |
          (fun E : Env => E.e.wotsRaw) <$> sampleEnvPIS F D adv] := h1
    _ = Pr[fun wr => (survivingPos (mk wr)).card < M_PR |
          (fun E : Env => E.e.wotsRaw) <$> sampleEnv D adv] :=
        probEvent_congr_S (sampleEnvPIS_wotsRaw_law F D adv) _
    _ = Pr[fun E : Env => (survivingPos E.e).card < M_PR | sampleEnv D adv] := h2.symm
    _ ≤ ENNReal.ofReal (2 * PRTail.epsPR) := prob_bad_key_sampleEnv_le Q adv

/-- **D6 (closure).** If the real experiment of the PIS scheme is within `2^-145` of the PIS
detached game (the PIS analog of `real_le_detached_plus_cap`), the filed bound `Q / 2^127`
follows with the unchanged `O5_m167_full`: the seed hop adds no term to the bill. Proved from
D1-D5 by the `ideal_secure_m167` argument. -/
theorem pis_closure (hskip : SkipRuleW) (hPair : PairLoHyp m2LoCapR) (adv : Adversary M167Sizes) {Q : Nat}
    (hQge : Q_MIN_M167 ≤ Q) (hQhi : Q ≤ 2 ^ 127) (p : ℝ≥0∞)
    (hreal : p ≤ Pr[= true | sampleFullSecretsPIS F (allDomain Q adv) >>= fun ω =>
        (simulateQ shared (detachedGame ω Q adv)).run' ∅] + ENNReal.ofReal ((1 / 2 : ℝ) ^ 145)) :
    p ≤ (Q : ℝ≥0∞) / 2 ^ SECURITY_BITS := by
  set D := allDomain Q adv
  have hdet := pis_hdet F hskip adv Q
  have hpt : ∀ E : Env,
      r97Cost (Pfam E.e) covBgs cMax (Aof E adv Q) Q (2 ^ 40) +
        Pr[fun c => BadHalfCasc c.sd | detGame (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)] ≤
      (betaM167 Q + ENNReal.ofReal (Real.exp (-255)) + ENNReal.ofReal (((2 : ℝ) ^ 132)⁻¹)) +
        (3 : ℝ≥0∞) * ind ((survivingPos E.e).card < M_PR) := by
    intro E
    by_cases hgood : M_PR ≤ (survivingPos E.e).card
    · have h1 := r97Cost_Pfam_le_beta E adv hQhi hgood hPair
      have h2 := prob_badHalfCasc_detGame_le E adv hQhi hgood
      have hadd : r97Cost (Pfam E.e) covBgs cMax (Aof E adv Q) Q (2 ^ 40) +
          Pr[fun c => BadHalfCasc c.sd | detGame (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)] ≤
          betaM167 Q + ENNReal.ofReal (Real.exp (-255)) + ENNReal.ofReal (((2 : ℝ) ^ 132)⁻¹) := by
        rw [add_assoc]; exact add_le_add h1 h2
      exact hadd.trans le_self_add
    · have hlt : (survivingPos E.e).card < M_PR := Nat.lt_of_not_le hgood
      rw [ind_of hlt, mul_one]
      have h1 : r97Cost (Pfam E.e) covBgs cMax (Aof E adv Q) Q (2 ^ 40) ≤ 2 :=
        r97Cost_le_two_of_mul_le_one (Pfam E.e) covBgs (Aof E adv Q) (cMax_mul_le_one hQhi)
      have h2 : Pr[fun c => BadHalfCasc c.sd | detGame (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)] ≤ 1 :=
        probEvent_le_one
      have h3 : r97Cost (Pfam E.e) covBgs cMax (Aof E adv Q) Q (2 ^ 40) +
          Pr[fun c => BadHalfCasc c.sd | detGame (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)] ≤ 3 :=
        (add_le_add h1 h2).trans (by norm_num)
      exact h3.trans le_add_self
  have havg : expectedValue (sampleEnvPIS F D adv) (fun E =>
        r97Cost (Pfam E.e) covBgs cMax (Aof E adv Q) Q (2 ^ 40) +
          Pr[fun c => BadHalfCasc c.sd | detGame (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)]) ≤
      (betaM167 Q + ENNReal.ofReal (Real.exp (-255)) + ENNReal.ofReal (((2 : ℝ) ^ 132)⁻¹)) +
        (3 : ℝ≥0∞) * ENNReal.ofReal (2 * epsPR) := by
    calc expectedValue (sampleEnvPIS F D adv) (fun E =>
          r97Cost (Pfam E.e) covBgs cMax (Aof E adv Q) Q (2 ^ 40) +
            Pr[fun c => BadHalfCasc c.sd | detGame (Pfam E.e) (Aof E adv Q) Q (2 ^ 40)])
        ≤ expectedValue (sampleEnvPIS F D adv) (fun E =>
            (betaM167 Q + ENNReal.ofReal (Real.exp (-255)) + ENNReal.ofReal (((2 : ℝ) ^ 132)⁻¹)) +
              (3 : ℝ≥0∞) * ind ((survivingPos E.e).card < M_PR)) := expectedValue_mono _ hpt
      _ = (betaM167 Q + ENNReal.ofReal (Real.exp (-255)) + ENNReal.ofReal (((2 : ℝ) ^ 132)⁻¹)) +
            (3 : ℝ≥0∞) * Pr[fun E => (survivingPos E.e).card < M_PR | sampleEnvPIS F D adv] := by
          rw [expectedValue_add, ev_const, expectedValue_const_mul', probEvent_eq_ev_ind]
      _ ≤ (betaM167 Q + ENNReal.ofReal (Real.exp (-255)) + ENNReal.ofReal (((2 : ℝ) ^ 132)⁻¹)) +
            (3 : ℝ≥0∞) * ENNReal.ofReal (2 * epsPR) :=
          add_le_add le_rfl (mul_le_mul' le_rfl (prob_bad_key_sampleEnvPIS_le F Q adv))
  calc p ≤ Pr[= true | sampleFullSecretsPIS F D >>= fun ω =>
          (simulateQ shared (detachedGame ω Q adv)).run' ∅] + ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) := hreal
    _ ≤ ((betaM167 Q + ENNReal.ofReal (Real.exp (-255)) + ENNReal.ofReal (((2 : ℝ) ^ 132)⁻¹)) +
          (3 : ℝ≥0∞) * ENNReal.ofReal (2 * epsPR)) + ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) :=
        add_le_add (hdet.trans havg) le_rfl
    _ = betaM167 Q +
          ((3 : ℝ≥0∞) * ENNReal.ofReal (2 * epsPR) + ENNReal.ofReal (Real.exp (-255)) +
           ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) + ENNReal.ofReal (((2 : ℝ) ^ 132)⁻¹)) := by ring
    _ ≤ (Q : ℝ≥0∞) / 2 ^ SECURITY_BITS := O5_m167_full hQge hQhi

/-! ### D7. Real-to-planted transfer with coefficient-valued PRF answers -/


end ShrincsGolfCandidate.M167_2832.Pis2
