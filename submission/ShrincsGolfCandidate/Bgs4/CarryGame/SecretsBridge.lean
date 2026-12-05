import ShrincsGolfCandidate.Bgs4.CarryGame.SecretsTrialBridge

namespace ShrincsGolfCandidate.Bgs4.CarryGame

open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.Bgs4
open Scheme Wire Codebook Security.Circuit Ext2899.BlindGame2899
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 65536
attribute [local irreducible] M_FTS M_WOTS

theorem signLoop_eq_map {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots) (msg : Message) :
    ∀ fuel i, signLoopFromSecrets base ω msg fuel i =
      (Ext2899.BlindGame2899.signLoopFromSecrets
        (CarryOracle.twistHash (CarryCircuit.topPair ω.v) base) ω msg fuel i).map CarryWire.skeleton := by
  intro fuel
  induction fuel with
  | zero => intro i; rfl
  | succ fuel ih =>
    intro i
    rw [signLoopFromSecrets, Ext2899.BlindGame2899.signLoopFromSecrets, trial_eq_map]
    cases Ext2899.BlindGame2899.trialFromSecrets
      (CarryOracle.twistHash (CarryCircuit.topPair ω.v) base) ω msg i with
    | none => exact ih (i + 1)
    | some sig => rfl

theorem signFrom_eq_map {mFts mWots : Nat} (base : Hash) (ω : FullSecrets mFts mWots) (msg : Message) :
    signFromSecrets base ω msg =
      (Ext2899.BlindGame2899.signFromSecrets
        (CarryOracle.twistHash (CarryCircuit.topPair ω.v) base) ω msg).map CarryWire.skeleton := by
  unfold signFromSecrets Ext2899.BlindGame2899.signFromSecrets
  exact signLoop_eq_map base ω msg M_FTS 0

theorem eval_signIdealPlain_fullOverlay (base : Hash) (ω : FullSecrets M_FTS M_WOTS) (msg : Message) :
    evalWithAnswerFn (fullOverlay base ω) (CarryScheme.signIdealPlain (ω.sk, msg)) =
      signFromSecrets base ω msg :=
  (CarryOverlay.eval_sign_plain_fullOverlay base ω msg).trans (signFrom_eq_map base ω msg).symm

end ShrincsGolfCandidate.Bgs4.CarryGame
