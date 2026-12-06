import ShrincsGolfCandidate.Cubic3S.Security.Proj.BlindProjHLock

/-!
# EXT-15C-H · `BlindProjH2899.lean`: the §5c `(H)` seam in EXT-15A's per-key family form, the shared `otherCount`,
# and their composition into the family bound

**Proved here (no `sorry`):**
* `otherCount`: the shared non-`H_msg` step count of the detached game, read off its final state: the first-time
  Case-2 queries (`seenCase2`) that are not `H_msg` queries. Signer `overlayRun` queries and the line search's
  `honestRunHash` queries never enter `seenCase2`, so they are not counted.
* `detached_le_family`: from the `(H)` family seam `BlindProjHFam sgn` (the `H_msg` projection plus the
  shared-`otherCount` equality, both at a per-key family `P ω`) and EXT-15C-O's count bound `BlindProjOCount sgn`
  (`Pr[finalBadO] ≤ c2899 · E[otherCount]`), the averaged detached failure is at most
  `E_μ[r97Cost (P ω) covGT c2899 (A ω) Q L2899]`. This is the `winProb ≤ …` conjunct of EXT-15A's
  `TrimHypFamily` on the detached game.

**Not proved here:** `BlindProjHFam sgn` itself (the coupling), see `EXT15CH_REPORT.md`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Proj.ProjH

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Wire
open ShrincsGolfCandidate.Cubic3S.Codebook
open ShrincsGolfCandidate.Cubic3S.Security.Sim hiding detBadH
open ShrincsGolfCandidate.Cubic3S.Scheme
open ShrincsGolfCandidate.Lib.FiniteTable
open ShrincsGolfCandidate.Cubic3S.Security.Proj.BB
open ShrincsGolfCandidate.Lib.R97 (Adv Prm detGame)
open ShrincsGolfCandidate.Lib.R97.Refined (r97Cost detBadH detGameO)
open scoped BigOperators ENNReal

/-- **The `(H)` seam in EXT-15A's per-key family form** (spec items 1–2). For every adversary and `1 ≤ Q ≤ 2^127`
    there are a mixture `μ`, a per-point parameter family `P ω` (intended: `prm2899 (decodeHMsg ∧ pathOK ω) (unif on
    survivors ω)`) and projected R97 adversaries `A ω` such that
    (H) `Pr[finalBadH] ≤ E_μ[Pr[detBadH covGT | detGame (P ω) (A ω) Q L2899]]`, and
    (count) `E[otherCount | detachedWinSt] = E_μ[E[#other | detGameO (P ω) (A ω) Q L2899]]`. -/
def BlindProjHFam (sgn : SignProg) : Prop :=
  ∀ (adv : Adversary cubicSizes) (Q : ℕ), 1 ≤ Q → Q ≤ 2 ^ 127 →
    ∃ (Ω : Type) (μ : ProbComp Ω) (P : Ω → Prm G97 HMsgOut) (A : Ω → Adv G97 Message HMsgOut),
      Pr[fun st => finalBadH st = true | detachedWinSt sgn Q adv] ≤
        expectedValue μ (fun ω => Pr[detBadH covGT | detGame (P ω) (A ω) Q L2899]) ∧
      expectedValue (detachedWinSt sgn Q adv) (fun st => (otherCount st : ℝ≥0∞)) =
        expectedValue μ (fun ω => expectedValue (detGameO (P ω) (A ω) Q L2899) (fun p => (p.2 : ℝ≥0∞)))

/-- **EXT-15C-O's half** (the blind potential, stated on the shared count): the detached non-`H_msg` failure is at
    most `c2899` per counted step. -/
def BlindProjOCount (sgn : SignProg) : Prop :=
  ∀ (adv : Adversary cubicSizes) (Q : ℕ), 1 ≤ Q → Q ≤ 2 ^ 127 →
    Pr[fun st => finalBadO st = true | detachedWinSt sgn Q adv] ≤
      c2899 * expectedValue (detachedWinSt sgn Q adv) (fun st => (otherCount st : ℝ≥0∞))

theorem expectedValue_const_mul' {α : Type} (p : ProbComp α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) :
    expectedValue p (fun x => c * f x) = c * expectedValue p f := by
  unfold expectedValue
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun x => by ring

/-- **Composition** of `(H)` + shared count (`BlindProjHFam`) with EXT-15C-O's `(O)` (`BlindProjOCount`): the
    averaged detached failure is dominated by the family's R97 cost (`TrimHypFamily`'s first conjunct on the
    detached game). -/
theorem detached_le_family {sgn : SignProg} (hH : BlindProjHFam sgn) (hO : BlindProjOCount sgn)
    (adv : Adversary cubicSizes) (Q : ℕ) (h1 : 1 ≤ Q) (h2 : Q ≤ 2 ^ 127) :
    ∃ (Ω : Type) (μ : ProbComp Ω) (P : Ω → Prm G97 HMsgOut) (A : Ω → Adv G97 Message HMsgOut),
      Pr[= true | sampleFullSecrets M_FTS M_WOTS (allDomain sgn Q adv) >>= fun ω =>
          (simulateQ shared (detachedGame sgn ω Q adv)).run' ∅] ≤
        expectedValue μ (fun ω => r97Cost (P ω) covGT c2899 (A ω) Q L2899) := by
  obtain ⟨Ω, μ, P, A, hHle, hcnt⟩ := hH adv Q h1 h2
  refine ⟨Ω, μ, P, A, (detachedWin_le_split sgn Q adv).trans ?_⟩
  have hsum : expectedValue μ (fun ω => r97Cost (P ω) covGT c2899 (A ω) Q L2899) =
      expectedValue μ (fun ω => Pr[detBadH covGT | detGame (P ω) (A ω) Q L2899]) +
        c2899 * expectedValue μ
          (fun ω => expectedValue (detGameO (P ω) (A ω) Q L2899) (fun p => (p.2 : ℝ≥0∞))) := by
    rw [← expectedValue_const_mul', ← expectedValue_add]
    rfl
  rw [hsum, add_comm (expectedValue μ _)]
  refine add_le_add ?_ hHle
  rw [← hcnt]
  exact hO adv Q h1 h2

end ShrincsGolfCandidate.Cubic3S.Security.Proj.ProjH
