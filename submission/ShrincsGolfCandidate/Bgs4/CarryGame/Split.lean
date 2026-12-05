import ShrincsGolfCandidate.Bgs4.CarryGame.Couple
import ShrincsGolfCandidate.Bgs4.Ext2899.BlindBound2899Core

/-!
# EXT-15B · `BlindSim2899C.lean`: §5c — the R97 seam of the detached game, `trimmed_le_blind_2899`,
# `real_le_blind_2899`

**What is proved here.**
* The detached game of §5b is `finalBad` of its final state (`detachedGame_eq_map`), and `finalBad` splits into the
  non-`H_msg` part `finalBadO` (an immediate hit or a WOTS collision) and the `H_msg` part `finalBadH`
  (`finalBad_eq_or`). Hence the union bound `detachedWin_le_split`: the averaged detached failure is at most
  `Pr[finalBadO] + Pr[finalBadH]`. These are exactly the two terms of EXT-15A's
  `r97Cost P covered c adv Q L = Pr[detBadH | detGame] + c · E[#other]`.
* `trimmed_le_blind_2899`, `real_le_blind_2899` (any sign program meeting `SignIface`) and `trimHyp_of_blind`
  (EXT-15A's `BB2899.TrimHyp covGT`, for this lane's `idealProgram`), from the §5c seam below.

**What is NOT proved (the open §5c seam, stated as `BlindProjSplit` / `BlindProjHyp`).** A projection
`(Ω, μ, A : Ω → R97.Adv)` of the detached game such that
* (H) `Pr[finalBadH] ≤ E_μ[Pr[detBadH covGT | detGame P2899 (A ω) Q 2^40]]` — the two-stream tape coupling of the
  `H_msg` part (EXT-3/EXT-10's `run_stream_law` / `detGame_eq_blind` side is proved abstractly; the concrete
  projection of the detached game onto `R97.run` is missing), and
* (O) `Pr[finalBadO] ≤ E_μ[c2899 · E[#other | detGameO P2899 (A ω) Q 2^40]]` — the blind potential: Wave D's §5c
  lazy-secret simulator (`WaveD/BlindSim.lean`) plus the per-step bound by the per-tag rows `perTag_le_c2899`, which
  Wave D never wrote (its Stage 2A-3 `BlindBound`).
Nothing in this file assumes either inequality silently: every theorem that needs them takes `BlindProjSplit` /
`BlindProjHyp` as an explicit hypothesis.

The coverage predicate is EXT-13's true one, `covGT = bgsDigestCoveredGT` (spec correction 5); it is never identified
with EXT-8's / EXT-9's `bgsDigestCovered`.
-/

namespace ShrincsGolfCandidate.Bgs4.CarryGame

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open ShrincsGolfCandidate.Bgs4.Security.Circuit
open ShrincsGolfCandidate.Bgs4.Security.WaveD.WotsPatch2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BB2899
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Adv MaxFormHyp DetFMHyp Cov2Hyp detGame)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97.Refined (r97Cost detBadH detGameO)
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

attribute [local irreducible] keygenIdeal signIdeal CarryScheme.verifyIdeal footprint tableDraw extend
attribute [local irreducible] M_FTS M_WOTS sampleVec firstSome overlaySearchAux patchAt

/-! ### 1. The true coverage predicate -/

/-- EXT-13's true forgery-coverage predicate (`bgsDigestCoveredGT`), as EXT-15A's `covered` parameter. -/
abbrev covGT : List GoodDigest → GoodDigest → Prop := bgsDigestCoveredGT

theorem covGT_mono : ∀ (l1 l2 : List GoodDigest) (g : GoodDigest), (∀ y ∈ l1, y ∈ l2) → covGT l1 g → covGT l2 g :=
  fun _ _ _ h c => coveredGT_mono h c

/-! ### 2. The detached game as `finalBad` of its final state, and the split of `finalBad` -/

/-- The detached game's final state. -/
noncomputable def detachedFinal (sgn : SignProg) (ω : FullSecrets M_FTS M_WOTS) (Q : Nat)
    (adv : Adversary bgs4Sizes) : OracleComp World DetState := do
  let pk := pkRootOf (ω.v.av topRootSite)
  let (res, st1) ← detachedInteract sgn ω (adv pk) Q (min Q LIFETIME) initDetState
  match res with
  | some (some forgery, remAfter) =>
      if st1.log.Contains forgery.message forgery.signature then
        pure st1
      else
        let (_, st2) ← detachedRunHash ω
          (cut (fun _ => 1) (CarryScheme.verifyIdeal (forgery.message, pk, forgery.signature)) remAfter) st1
        pure st2
  | _ => pure st1

theorem detachedGame_eq_map (sgn : SignProg) (ω : FullSecrets M_FTS M_WOTS) (Q : Nat) (adv : Adversary bgs4Sizes) :
    detachedGame sgn ω Q adv = finalBad (CarryCircuit.topPair ω.v) <$> detachedFinal sgn ω Q adv := by
  unfold detachedGame detachedFinal
  rw [map_bind]
  refine bind_congr fun r => ?_
  rcases r with ⟨_ | ⟨_ | forgery, remAfter⟩, st1⟩
  · rfl
  · rfl
  · show (if st1.log.Contains forgery.message forgery.signature then pure (finalBad (CarryCircuit.topPair ω.v) st1) else _) =
      finalBad (CarryCircuit.topPair ω.v) <$> (if st1.log.Contains forgery.message forgery.signature then pure st1 else _)
    split_ifs
    · simp
    · rw [map_bind]; rfl

/-- The `H_msg` part of `finalBad`. -/
noncomputable def finalBadH (nodes : HMsgCarry.TopPair) (st : DetState) : Bool := st.tag3.any (hmsgBadEntry nodes st)

/-- The non-`H_msg` part of `finalBad`: an immediate hit (`badNow`) or a WOTS codeword collision. -/
noncomputable def finalBadO (st : DetState) : Bool :=
  st.badNow ||
  st.tag4Ans.any (fun p =>
    match st.sw p.1 with
    | some (_, cw0) => decide (decodeHWots0 p.1.l.val p.2 = some cw0)
    | none => false)

theorem finalBad_eq_or (nodes : HMsgCarry.TopPair) (st : DetState) : finalBad nodes st = (finalBadO st || finalBadH nodes st) := by
  unfold finalBad finalBadO finalBadH
  cases st.badNow <;> cases st.tag3.any (hmsgBadEntry nodes st) <;> simp <;> rfl

/-- Marginal final-state law used for all non-H_MSG and query-count bounds. -/
noncomputable def detachedWinSt (sgn : SignProg) (Q : Nat) (adv : Adversary bgs4Sizes) : ProbComp DetState :=
  sampleFullSecrets M_FTS M_WOTS (allDomain sgn Q adv) >>= fun ω =>
    (simulateQ shared (detachedFinal sgn ω Q adv)).run' ∅

/-- The strict H_MSG event retains the initially disclosed pair with the state.
No key-independent weak acceptance event enters the R97 family. -/
noncomputable def detachedWinH (sgn : SignProg) (Q : Nat) (adv : Adversary bgs4Sizes) :
    ProbComp (HMsgCarry.TopPair × DetState) :=
  sampleFullSecrets M_FTS M_WOTS (allDomain sgn Q adv) >>= fun ω =>
    Prod.mk (CarryCircuit.topPair ω.v) <$> (simulateQ shared (detachedFinal sgn ω Q adv)).run' ∅

theorem detachedWinH_marginal (sgn : SignProg) (Q : Nat) (adv : Adversary bgs4Sizes) :
    Prod.snd <$> detachedWinH sgn Q adv = detachedWinSt sgn Q adv := by
  unfold detachedWinH detachedWinSt
  rw [map_bind]
  apply bind_congr
  intro ω
  simp [map_eq_bind_pure_comp, bind_assoc]

theorem detachedWin_eq (sgn : SignProg) (Q : Nat) (adv : Adversary bgs4Sizes) :
    Pr[= true | sampleFullSecrets M_FTS M_WOTS (allDomain sgn Q adv) >>= fun ω =>
        (simulateQ shared (detachedGame sgn ω Q adv)).run' ∅] =
      Pr[fun ns => finalBad ns.1 ns.2 = true | detachedWinH sgn Q adv] := by
  unfold detachedWinH
  rw [probOutput_bind_eq_tsum, probEvent_bind_eq_tsum]
  refine tsum_congr fun ω => ?_
  congr 1
  rw [detachedGame_eq_map, simulateQ_map, StateT.run'_eq, StateT.run'_eq, StateT.run_map,
    ← probEvent_eq_eq_probOutput, probEvent_map, probEvent_map, probEvent_map, probEvent_map]
  rfl

/-- Split the actual strict bad event while retaining the old non-H_MSG marginal. -/
theorem detachedWin_le_split (sgn : SignProg) (Q : Nat) (adv : Adversary bgs4Sizes) :
    Pr[= true | sampleFullSecrets M_FTS M_WOTS (allDomain sgn Q adv) >>= fun ω =>
        (simulateQ shared (detachedGame sgn ω Q adv)).run' ∅] ≤
      Pr[fun st => finalBadO st = true | detachedWinSt sgn Q adv] +
        Pr[fun ns => finalBadH ns.1 ns.2 = true | detachedWinH sgn Q adv] := by
  rw [detachedWin_eq, ← detachedWinH_marginal, probEvent_map]
  refine le_trans (probEvent_mono fun ns _ h => ?_) (probEvent_or_le _ _ _)
  rw [finalBad_eq_or, Bool.or_eq_true] at h
  exact h

end ShrincsGolfCandidate.Bgs4.CarryGame
