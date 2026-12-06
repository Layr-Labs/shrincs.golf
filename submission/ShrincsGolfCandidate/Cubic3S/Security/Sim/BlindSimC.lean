import ShrincsGolfCandidate.Cubic3S.Security.Sim.BlindSimB
import ShrincsGolfCandidate.Lib.DetachedGameR97

/-!
# Cubic3S Track S3: Detached `finalBad` Split & R97 Seam (`Sim/BlindSimC.lean`)

Port of `Bgs4/Ext2899/BlindSim2899C.lean` onto `Cubic3S` and `Lib.R97`:
- `covGT := ftsDigestCoveredGT` and `covGT_mono`.
- `detachedFinal`, `detachedGame_eq_map`, `finalBadH`, `finalBadO`, `finalBad_eq_or`,
  `detachedWinSt`, `detachedWin_eq`, `detachedWin_le_split`.
- Clean `R97`-parameterized `detBadH`, `BlindProjSplit`, `BlindProjHyp`, `blindProjHyp_of_split`,
  `trimmed_le_blind`, and `real_le_blind` ready for Track S4's `BlindBoundCore` instantiation.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Sim

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Wire
open ShrincsGolfCandidate.Cubic3S.Codebook
open ShrincsGolfCandidate.Cubic3S.Scheme
open ShrincsGolfCandidate.Cubic3S.Security.CoverGT
open ShrincsGolfCandidate.Cubic3S.Security.Circuit
open ShrincsGolfCandidate.Lib.FiniteTable
open ShrincsGolfCandidate.Lib.R97 (Prm Adv Core advSeen isHonestSig detBad detGame)
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

attribute [local irreducible] keygenIdeal signIdeal signIdealPlain verifyIdeal footprint tableDraw extend
attribute [local irreducible] M_FTS M_WOTS sampleVec firstSome overlaySearchAux patchAt

/-! ### 1. True Coverage Predicate (`covGT = ftsDigestCoveredGT`) -/

abbrev covGT : List HMsgOut → HMsgOut → Prop := ftsDigestCoveredGT

theorem covGT_mono : ∀ (l1 l2 : List HMsgOut) (g : HMsgOut),
    (∀ y ∈ l1, y ∈ l2) → covGT l1 g → covGT l2 g :=
  fun _ _ _ h c => ftsDigestCoveredGT_mono h c

/-! ### 2. Detached Final State & Union-Bound Split (`finalBad = finalBadO || finalBadH`) -/

noncomputable def detachedFinal (sgn : SignProg) (ω : FullSecrets M_FTS M_WOTS) (Q : Nat)
    (adv : Adversary cubicSizes) : OracleComp World DetState := do
  let pk := pkRootOf (ω.v.av topRootSite)
  let (res, st1) ← detachedInteract sgn ω (adv pk) Q (min Q LIFETIME) initDetState
  match res with
  | some (some forgery, remAfter) =>
      if st1.log.Contains forgery.message forgery.signature then
        pure st1
      else
        let (_, st2) ← detachedRunHash ω
          (cut (fun _ => 1) (verifyIdeal (forgery.message, pk, forgery.signature)) remAfter) st1
        pure st2
  | _ => pure st1

theorem detachedGame_eq_map (sgn : SignProg) (ω : FullSecrets M_FTS M_WOTS) (Q : Nat)
    (adv : Adversary cubicSizes) :
    detachedGame sgn ω Q adv = finalBad <$> detachedFinal sgn ω Q adv := by
  unfold detachedGame detachedFinal
  rw [map_bind]
  refine bind_congr fun r => ?_
  rcases r with ⟨_ | ⟨_ | forgery, remAfter⟩, st1⟩
  · rfl
  · rfl
  · show (if st1.log.Contains forgery.message forgery.signature then pure (finalBad st1) else _) =
      finalBad <$> (if st1.log.Contains forgery.message forgery.signature then pure st1 else _)
    split_ifs
    · simp
    · rw [map_bind]; rfl

/-- The `H_msg` part of `finalBad`. -/
noncomputable def finalBadH (st : DetState) : Bool := st.tag3.any (hmsgBadEntry st)

/-- The non-`H_msg` part of `finalBad` (immediate hit or WOTS codeword collision). -/
noncomputable def finalBadO (st : DetState) : Bool :=
  st.badNow ||
  st.tag4Ans.any (fun p =>
    match st.sw p.1 with
    | some (_, cw0) => decide (decodeHWots p.1.l.val p.2 = some cw0)
    | none => false)

theorem finalBad_eq_or (st : DetState) : finalBad st = (finalBadO st || finalBadH st) := by
  unfold finalBad finalBadO finalBadH
  cases st.badNow <;> cases st.tag3.any (hmsgBadEntry st) <;> simp <;> rfl

/-- Final-state law of the averaged detached game. -/
noncomputable def detachedWinSt (sgn : SignProg) (Q : Nat) (adv : Adversary cubicSizes) : ProbComp DetState :=
  sampleFullSecrets M_FTS M_WOTS (allDomain sgn Q adv) >>= fun ω =>
    (simulateQ shared (detachedFinal sgn ω Q adv)).run' ∅

theorem detachedWin_eq (sgn : SignProg) (Q : Nat) (adv : Adversary cubicSizes) :
    Pr[= true | sampleFullSecrets M_FTS M_WOTS (allDomain sgn Q adv) >>= fun ω =>
        (simulateQ shared (detachedGame sgn ω Q adv)).run' ∅] =
      Pr[fun st => finalBad st = true | detachedWinSt sgn Q adv] := by
  unfold detachedWinSt
  rw [probOutput_bind_eq_tsum, probEvent_bind_eq_tsum]
  refine tsum_congr fun ω => ?_
  congr 1
  rw [detachedGame_eq_map, simulateQ_map, StateT.run'_eq, StateT.run'_eq, StateT.run_map,
    ← probEvent_eq_eq_probOutput, probEvent_map, probEvent_map, probEvent_map]
  rfl

/-- Union bound splitting the detached failure probability into `finalBadO` + `finalBadH`. -/
theorem detachedWin_le_split (sgn : SignProg) (Q : Nat) (adv : Adversary cubicSizes) :
    Pr[= true | sampleFullSecrets M_FTS M_WOTS (allDomain sgn Q adv) >>= fun ω =>
        (simulateQ shared (detachedGame sgn ω Q adv)).run' ∅] ≤
      Pr[fun st => finalBadO st = true | detachedWinSt sgn Q adv] +
        Pr[fun st => finalBadH st = true | detachedWinSt sgn Q adv] := by
  rw [detachedWin_eq]
  refine le_trans (probEvent_mono fun st _ h => ?_) (probEvent_or_le _ _ _)
  rw [finalBad_eq_or, Bool.or_eq_true] at h
  exact h

/-! ### 3. Parameterized R97 Seam for Track S4 Instantiation -/

/-- The `H_msg` clause of `Lib.R97.detBad`. -/
def detBadH {G Msg D : Type} (covered : List D → D → Prop) (c : Core G Msg D) : Prop :=
  ∃ e ∈ advSeen c, ¬ isHonestSig c e.1 e.2.1 e.2.2 ∧ covered c.sd e.2.2

/-- Single-inequality R97 projection seam for a given `Lib.R97.Prm RVal HMsgOut` and cost function. -/
def BlindProjHyp (sgn : SignProg) (cost : Adv RVal Message HMsgOut → ℕ → ENNReal) : Prop :=
  ∀ (adv : Adversary cubicSizes) (Q : ℕ), 1 ≤ Q → Q ≤ 2 ^ 127 →
    ∃ (Ω : Type) (μ : ProbComp Ω) (A : Ω → Adv RVal Message HMsgOut),
      Pr[= true | sampleFullSecrets M_FTS M_WOTS (allDomain sgn Q adv) >>= fun ω =>
          (simulateQ shared (detachedGame sgn ω Q adv)).run' ∅] ≤
        expectedValue μ (fun ω => cost (A ω) Q)

/-- Split R97 projection seam along `(H_msg, non-H_msg)` costs. -/
def BlindProjSplit (sgn : SignProg)
    (costH costO : Adv RVal Message HMsgOut → ℕ → ENNReal) : Prop :=
  ∀ (adv : Adversary cubicSizes) (Q : ℕ), 1 ≤ Q → Q ≤ 2 ^ 127 →
    ∃ (Ω : Type) (μ : ProbComp Ω) (A : Ω → Adv RVal Message HMsgOut),
      Pr[fun st => finalBadH st = true | detachedWinSt sgn Q adv] ≤
        expectedValue μ (fun ω => costH (A ω) Q) ∧
      Pr[fun st => finalBadO st = true | detachedWinSt sgn Q adv] ≤
        expectedValue μ (fun ω => costO (A ω) Q)

theorem blindProjHyp_of_split {sgn : SignProg}
    {costH costO : Adv RVal Message HMsgOut → ℕ → ENNReal}
    (h : BlindProjSplit sgn costH costO) :
    BlindProjHyp sgn (fun a Q => costH a Q + costO a Q) := by
  intro adv Q h1 h2
  obtain ⟨Ω, μ, A, hH, hO⟩ := h adv Q h1 h2
  refine ⟨Ω, μ, A, (detachedWin_le_split sgn Q adv).trans ?_⟩
  rw [expectedValue_add, add_comm (expectedValue μ _)]
  exact add_le_add hO hH

theorem trimmed_le_blind {sgn : SignProg} {cost : Adv RVal Message HMsgOut → ℕ → ENNReal}
    (hI : SignIface sgn) (hP : BlindProjHyp sgn cost)
    (adv : Adversary cubicSizes) (Q : ℕ) (h1 : 1 ≤ Q) (h2 : Q ≤ 2 ^ 127) :
    ∃ (Ω : Type) (μ : ProbComp Ω) (A : Ω → Adv RVal Message HMsgOut),
      Pr[= true | (simulateQ shared (gameTrimmed (progWith sgn) Q adv)).run' ∅] ≤
        expectedValue μ (fun ω => cost (A ω) Q) := by
  obtain ⟨Ω, μ, A, hle⟩ := hP adv Q h1 h2
  exact ⟨Ω, μ, A, (trimmed_le_detached hI adv Q).trans hle⟩

theorem real_le_blind {sgn : SignProg} {cost : Adv RVal Message HMsgOut → ℕ → ENNReal}
    (hI : SignIface sgn) (hP : BlindProjHyp sgn cost)
    (adv : Adversary cubicSizes) (Q : ℕ) (h1 : 1 ≤ Q) (h2 : Q ≤ 2 ^ 127) :
    ∃ (Ω : Type) (μ : ProbComp Ω) (A : Ω → Adv RVal Message HMsgOut),
      Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment (progWith sgn) adv] ≤
        expectedValue μ (fun ω => cost (A ω) Q) := by
  obtain ⟨Ω, μ, A, hle⟩ := trimmed_le_blind hI hP adv Q h1 h2
  exact ⟨Ω, μ, A, (real_le_trimmed_with sgn hI adv Q).trans hle⟩

end ShrincsGolfCandidate.Cubic3S.Security.Sim
