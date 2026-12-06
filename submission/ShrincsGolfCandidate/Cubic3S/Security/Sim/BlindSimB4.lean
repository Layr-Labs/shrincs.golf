import ShrincsGolfCandidate.Cubic3S.Security.Sim.BlindSimB3

/-!
# Cubic3S Track S3: `realOnSecrets_le_detached`, `trimmed_le_detached`, `real_le_detached` (`Sim/BlindSimB4.lean`)

Port of `Bgs4/Ext2899/BlindSim2899B4.lean` onto `Cubic3S`:
combines `BlindSimA` (`trimmed_eq_realOnSecrets`) and `BlindSimB3` (`fixed_interact_real_le_detached`)
into `realOnSecrets_le_detached`, `trimmed_le_detached`, `real_le_detached`, and `real_le_detached_ideal`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Sim

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Wire
open ShrincsGolfCandidate.Cubic3S.Codebook
open ShrincsGolfCandidate.Cubic3S.Scheme
open ShrincsGolfCandidate.Cubic3S.Security.Circuit
open ShrincsGolfCandidate.Lib.FiniteTable
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

attribute [local irreducible] keygenIdeal signIdeal signIdealPlain verifyIdeal footprint tableDraw extend
attribute [local irreducible] M_FTS M_WOTS sampleVec firstSome overlaySearchAux patchAt

noncomputable def kReal5b (programs : Programs cubicSizes) (h : Hash) (pk : PublicKey) :
    Option (Option (Forgery cubicSizes) × SigningLog cubicSizes × Nat) → ProbComp Bool := fun res =>
  match res with
  | none => pure false
  | some (none, _, _) => pure false
  | some (some forgery, log, remAfter) => pure (evalWithAnswerFn h (verifyTrimmed programs pk log forgery remAfter))

noncomputable def kDet5b (ω : FullSecrets M_FTS M_WOTS) (base : Hash) (pk : PublicKey) :
    Option (Option (Forgery cubicSizes) × Nat) × DetState → ProbComp Bool := fun r =>
  match r with
  | (some (some forgery, remAfter), st1) =>
      if st1.log.Contains forgery.message forgery.signature then pure (finalBad st1)
      else pure (finalBad (evalDetHash ω base
        (cut (fun _ => 1) (verifyIdeal (forgery.message, pk, forgery.signature)) remAfter) st1).2)
  | (_, st1) => pure (finalBad st1)

theorem real_game_split (programs : Programs cubicSizes) (h : Hash) (sk : SecretKey) (pk : PublicKey)
    (Q : Nat) (adv : Adversary cubicSizes) (hkg : evalWithAnswerFn h (programs .keygen sk) = some pk) :
    simulateQ (fixed h) (gameTrimmedWithSk programs Q adv sk) =
      simulateQ (fixed h) (interactTrimmed programs sk (adv pk) Q (min Q LIFETIME) []) >>=
        kReal5b programs h pk := by
  unfold gameTrimmedWithSk
  rw [simulateQ_bind, simulateQ_fixed_liftM', pure_bind, hkg]
  show simulateQ (fixed h) (interactTrimmed programs sk (adv pk) Q (min Q LIFETIME) [] >>= fun res => _) = _
  rw [simulateQ_bind]
  refine bind_congr fun res => ?_
  rcases res with _ | ⟨_ | forgery, log, remAfter⟩
  · rfl
  · rfl
  · exact simulateQ_fixed_liftM' _ _

theorem det_game_split (sgn : SignProg) (ω : FullSecrets M_FTS M_WOTS) (base : Hash) (Q : Nat)
    (adv : Adversary cubicSizes) :
    simulateQ (fixed base) (detachedGame sgn ω Q adv) =
      simulateQ (fixed base) (detachedInteract sgn ω (adv (pkRootOf (ω.v.av topRootSite))) Q (min Q LIFETIME)
        initDetState) >>= kDet5b ω base (pkRootOf (ω.v.av topRootSite)) := by
  unfold detachedGame
  rw [simulateQ_bind]
  refine bind_congr fun r => ?_
  rcases r with ⟨_ | ⟨_ | forgery, remAfter⟩, st1⟩
  · rfl
  · rfl
  · show simulateQ (fixed base) (if st1.log.Contains forgery.message forgery.signature then pure (finalBad st1)
        else detachedRunHash ω (cut (fun _ => 1) (verifyIdeal (forgery.message, pkRootOf (ω.v.av topRootSite),
          forgery.signature)) remAfter) st1 >>= fun p => pure (finalBad p.2)) = _
    split_ifs with hlog
    · simp only [simulateQ_pure, kDet5b, if_pos hlog]
    · rw [simulateQ_bind, simulateQ_fixed_detachedRunHash, pure_bind, simulateQ_pure]
      simp only [kDet5b, if_neg hlog]

theorem kont5b_bad (ω : FullSecrets M_FTS M_WOTS) (base : Hash) (pk : PublicKey)
    (res : Option (Option (Forgery cubicSizes) × Nat)) (st' : DetState) (hbt' : st'.badNow = true) :
    Pr[= true | kDet5b ω base pk (res, st')] = 1 := by
  have hfb : finalBad st' = true := by unfold finalBad; rw [hbt']; rfl
  rcases res with _ | ⟨_ | forgery, remAfter⟩
  · simp only [kDet5b, probOutput_pure, hfb, ↓reduceIte]
  · simp only [kDet5b, probOutput_pure, hfb, ↓reduceIte]
  · simp only [kDet5b]
    split_ifs
    · simp only [probOutput_pure, hfb, ↓reduceIte]
    · have hstay := evalDetHash_badNow_mono ω base
        (cut (fun _ => 1) (verifyIdeal (forgery.message, pk, forgery.signature)) remAfter) st' hbt'
      have hfb2 : finalBad (evalDetHash ω base
          (cut (fun _ => 1) (verifyIdeal (forgery.message, pk, forgery.signature)) remAfter) st').2 = true := by
        unfold finalBad; rw [hstay]; rfl
      simp only [probOutput_pure, hfb2, ↓reduceIte]

theorem kont5b_good {sgn : SignProg} (ω : FullSecrets M_FTS M_WOTS) (base : Hash)
    (res : Option (Option (Forgery cubicSizes) × Nat)) (st' : DetState)
    (hdi' : DetInv ω base st') (hbi' : BadInv ω base st') :
    Pr[= true | kReal5b (progWith sgn) (fullOverlay base ω) (pkRootOf (ω.v.av topRootSite))
        (res.map fun x => (x.1, st'.log, x.2))] ≤
      Pr[= true | kDet5b ω base (pkRootOf (ω.v.av topRootSite)) (res, st')] := by
  rcases res with _ | ⟨_ | forgery, remAfter⟩
  · simp only [Option.map_none, kReal5b, probOutput_pure]; simp
  · simp only [Option.map_some, kReal5b, probOutput_pure]; simp
  · simp only [Option.map_some, kReal5b, kDet5b]
    by_cases hlog : st'.log.Contains forgery.message forgery.signature
    · rw [if_pos hlog]
      have hvf : evalWithAnswerFn (fullOverlay base ω)
          (verifyTrimmed (progWith sgn) (pkRootOf (ω.v.av topRootSite)) st'.log forgery remAfter) = false := by
        unfold verifyTrimmed; rw [evalWithAnswerFn_bind]
        generalize evalWithAnswerFn (fullOverlay base ω) (cut (fun _ => 1)
          ((progWith sgn) .verify (forgery.message, pkRootOf (ω.v.av topRootSite), forgery.signature)) remAfter) = o
        rcases o with _ | _ | u
        · rfl
        · rfl
        · cases u; simp [hlog]
      rw [hvf, probOutput_pure]
      simp
    · rw [if_neg hlog]
      by_cases hfb : finalBad (evalDetHash ω base (cut (fun _ => 1)
          (verifyIdeal (forgery.message, pkRootOf (ω.v.av topRootSite), forgery.signature)) remAfter) st').2 = true
      · rw [hfb, probOutput_pure, probOutput_pure]
        simp only [↓reduceIte]
        split_ifs <;> simp
      · have hfbF : finalBad (evalDetHash ω base (cut (fun _ => 1)
            (verifyIdeal (forgery.message, pkRootOf (ω.v.av topRootSite), forgery.signature)) remAfter) st').2 =
              false := by
          cases h : finalBad _ <;> simp [h] at hfb ⊢
        have hvf := verify_false_of_finalBad_false ω base st' hdi' hbi' forgery remAfter hlog hfbF
          (progWith sgn) (fun _ => rfl)
        rw [hvf, probOutput_pure]
        simp

/-- Pointwise identical-until-bad: for fixed `base` and `ω`, the real trimmed game on `fullOverlay base ω`
    wins at most as often as the detached game on `base` ends bad. -/
theorem realOnSecrets_le_detached {sgn : SignProg} (hI : SignIface sgn) (ω : FullSecrets M_FTS M_WOTS)
    (base : Hash) (Q : Nat) (adv : Adversary cubicSizes) :
    Pr[= true | simulateQ (fixed (fullOverlay base ω)) (gameTrimmedWithSk (progWith sgn) Q adv ω.sk)] ≤
    Pr[= true | simulateQ (fixed base) (detachedGame sgn ω Q adv)] := by
  have hkg : evalWithAnswerFn (fullOverlay base ω) ((progWith sgn) .keygen ω.sk) =
      some (pkRootOf (ω.v.av topRootSite)) := eval_keygenIdeal_fullOverlay base ω
  rw [real_game_split (progWith sgn) (fullOverlay base ω) ω.sk _ Q adv hkg, det_game_split sgn ω base Q adv]
  exact fixed_interact_real_le_detached hI ω base _ Q (min Q LIFETIME) initDetState
    (detInv_init ω base) (badInv_init ω base) _ _
    (fun res st' hdi' hbi' => ⟨fun _ => kont5b_good ω base res st' hdi' hbi',
      fun hbt' => kont5b_bad ω base _ res st' hbt'⟩)

/-- The trimmed game is dominated by the shared lazy detached game averaged over planted secrets. -/
theorem trimmed_le_detached {sgn : SignProg} (hI : SignIface sgn) (adv : Adversary cubicSizes) (Q : Nat) :
    Pr[= true | (simulateQ shared (gameTrimmed (progWith sgn) Q adv)).run' ∅] ≤
      Pr[= true | sampleFullSecrets M_FTS M_WOTS (allDomain sgn Q adv) >>= fun ω =>
        (simulateQ shared (detachedGame sgn ω Q adv)).run' ∅] := by
  rw [trimmed_eq_realOnSecrets]
  rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
  apply ENNReal.tsum_le_tsum; intro ω
  apply mul_le_mul' le_rfl
  have hsh : Pr[= true | (simulateQ shared (detachedGame sgn ω Q adv)).run' ∅] =
      Pr[= true | tableDraw (allDomain sgn Q adv) >>= fun g =>
        simulateQ (fixed (extend (allDomain sgn Q adv) ∅ g)) (detachedGame sgn ω Q adv)] := by
    rw [← probOutput_evalSPMF, shared_eager (detachedGame sgn ω Q adv) (allDomain sgn Q adv)
      (footprint_detachedGame_subset_allDomain sgn ω Q adv) ∅, probOutput_evalSPMF]
  rw [hsh, probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
  apply ENNReal.tsum_le_tsum; intro g
  exact mul_le_mul' le_rfl (realOnSecrets_le_detached hI ω (extend (allDomain sgn Q adv) ∅ g) Q adv)

/-- The real experiment within `Q` queries is dominated by the detached game. -/
theorem real_le_detached {sgn : SignProg} (hI : SignIface sgn) (adv : Adversary cubicSizes) (Q : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment (progWith sgn) adv] ≤
      Pr[= true | sampleFullSecrets M_FTS M_WOTS (allDomain sgn Q adv) >>= fun ω =>
        (simulateQ shared (detachedGame sgn ω Q adv)).run' ∅] :=
  (real_le_trimmed_with sgn hI adv Q).trans (trimmed_le_detached hI adv Q)

/-- Specialization of `real_le_detached` to `Scheme.idealProgram`. -/
theorem real_le_detached_ideal (adv : Adversary cubicSizes) (Q : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤
      Pr[= true | sampleFullSecrets M_FTS M_WOTS (allDomain signIdeal Q adv) >>= fun ω =>
        (simulateQ shared (detachedGame signIdeal ω Q adv)).run' ∅] := by
  rw [← progWith_signIdeal]
  exact real_le_detached signIface_memo adv Q

end ShrincsGolfCandidate.Cubic3S.Security.Sim
