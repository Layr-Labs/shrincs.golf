/-
PLANNING SKELETON (ARCH stream). Never submitted. No `sorry` in this file.

From the functional game to the game on the images, against the CURRENT contract (no `LegacyGolf`
interpreter, no bridge). The theorem needs, per program and per fixed hash function, only
(1) equal outputs and (2) at least as many oracle calls in the image as in the functional program.

Everything probabilistic is the reference certificate's machinery, used here unchanged by importing it:
`ShrincsSecurityFixedCount.counted_event_le` (lazy oracle = finite table for the counted game),
`ShrincsSecurityCostComparison.budget` / `raw_dom` and `ShrincsSecurityGameCostTransfer.game_dom`
(domination through the adaptive signing game). The only new text is `machine_game`: the reference
states it for the `LegacyGolf` copy of the game, here it is stated for `ShrincsGolf.Submission.game`.

In the real certificate these four reference modules are re-rooted copies (their import closure in the
reference tree contains the reference scheme; their own text does not use it).
-/
import ShrincsGolfCandidate.ShrincsSecurityGameCostTransfer
import ShrincsGolfCandidate.BigRung.Skeleton.Machine

namespace ShrincsGolfCandidate.BigRung.Skeleton

open ShrincsGolf OracleComp OracleSpec
open ShrincsSecurityGame (Programs)

set_option backward.isDefEq.respectTransparency false

/-- The images as functional programs: run, keep the output. -/
def machinePrograms (submission : Submission) : Programs submission.sizes :=
  fun program input => RunResult.output <$> submission.run program input

theorem machine_signingOracle (submission : Submission) (secret : SecretKey) :
    ShrincsSecurityGame.signingOracle (machinePrograms submission) secret =
      submission.signingOracle secret := by
  unfold ShrincsSecurityGame.signingOracle Submission.signingOracle
  congr 1
  funext message
  simp only [machinePrograms, map_eq_pure_bind, liftM_bind, liftM_pure]

theorem machine_interact (submission : Submission) (secret : SecretKey)
    (adversary : Adversary submission.sizes) (pk : PublicKey) :
    ShrincsSecurityGame.interact (machinePrograms submission) secret adversary pk =
      submission.interact secret adversary pk := by
  simp only [ShrincsSecurityGame.interact, Submission.interact, machine_signingOracle]

theorem machine_checkForgery (submission : Submission) (pk : PublicKey)
    (log : SigningLog submission.sizes) (forgery : Forgery submission.sizes) :
    ShrincsSecurityGame.checkForgery (machinePrograms submission) pk log forgery =
      submission.checkForgery pk log forgery := by
  cases forgery
  simp only [ShrincsSecurityGame.checkForgery, Submission.checkForgery, machinePrograms,
    bind_map_left]

/-- The reference's game over abstract programs, instantiated with the images, IS the contract's game:
an equality of oracle computations, so every hash call of every honest run is preserved. -/
theorem machine_game (submission : Submission) (adversary : Adversary submission.sizes) :
    ShrincsSecurityGame.game (machinePrograms submission) adversary = submission.game adversary := by
  simp only [ShrincsSecurityGame.game, Submission.game, machine_interact, machine_checkForgery,
    machinePrograms, liftM_map, bind_map_left]
  congr 1
  funext secret
  congr 1
  funext run
  cases run.output with
  | none => rfl
  | some pk =>
      dsimp only
      congr 1
      funext result
      rcases result with ⟨final, log⟩
      cases final <;> rfl

theorem callCount_eq {α : Type} (hash : Hash) (prog : OracleComp HashSpec α) :
    callCount hash prog = ShrincsSecurityFixedCosts.calls hash prog := rfl

/-- **Security transfer.** If the functional programs are secure in the contract's game, and each image
returns the functional output and makes at least the functional calls under every fixed hash function,
then the submission satisfies the contract's `Security`. -/
theorem security_transfer (submission : Submission) (ideal : Programs submission.sizes)
    (secure : ShrincsSecurityGame.Secure ideal)
    (output : ∀ (hash : Hash) (p : Program) (input : Input submission.sizes p),
      (evalWithAnswerFn hash (submission.run p input)).output = evalWithAnswerFn hash (ideal p input))
    (calls : ∀ (hash : Hash) (p : Program) (input : Input submission.sizes p),
      callCount hash (ideal p input) ≤ callCount hash (machinePrograms submission p input)) :
    submission.Security := by
  intro adversary Q hQ
  refine le_trans ?_ (secure adversary Q hQ)
  unfold Submission.securityExperiment ShrincsSecurityGame.experiment
  rw [← machine_game]
  apply ShrincsSecurityFixedCount.counted_event_le
  intro h
  apply ShrincsSecurityCostComparison.budget h _ _ _ (fun r => r = true) Q
  apply ShrincsSecurityGameCostTransfer.game_dom
  intro p input
  apply ShrincsSecurityCostComparison.raw_dom
  · rw [machinePrograms, evalWithAnswerFn_map]
    exact output h p input
  · exact calls h p input

end ShrincsGolfCandidate.BigRung.Skeleton

#print axioms ShrincsGolfCandidate.BigRung.Skeleton.security_transfer
