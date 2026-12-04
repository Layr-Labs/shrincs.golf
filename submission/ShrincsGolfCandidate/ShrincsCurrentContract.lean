import ShrincsGolfCandidate.LegacyGolfBridge

/-!
# Transfer to the current trusted contract

The private interpreter changes only the reported cycle count. Its oracle
queries, program outputs, compression counts, and security experiment agree
with the trusted interpreter. The final certificate uses the trusted resource
limits and independently established current verification bounds.
-/

namespace ShrincsGolfCandidate.ShrincsCurrentContract
open ShrincsGolf OracleComp OracleSpec

-- The program-indexed input/output families must unfold while rewriting binds.
set_option backward.isDefEq.respectTransparency false

theorem honest_eq (submission : Submission) (secret : SecretKey) (message : Message) :
    LegacyGolf.Submission.honest submission secret message =
      ShrincsGolf.Submission.honest submission secret message := by
  simp only [LegacyGolf.Submission.honest, ShrincsGolf.Submission.honest,
    LegacyGolf.Submission.run_eq_current, bind_map_left,
    LegacyGolf.inflateRunResult]
  rfl

theorem everyMessageSucceeds_eq (submission : Submission) (secret : SecretKey) :
    LegacyGolf.Submission.everyMessageSucceeds submission secret =
      ShrincsGolf.Submission.everyMessageSucceeds submission secret := by
  simp only [LegacyGolf.Submission.everyMessageSucceeds,
    ShrincsGolf.Submission.everyMessageSucceeds, honest_eq]

theorem signingOracle_eq (submission : Submission) (secret : SecretKey) :
    LegacyGolf.Submission.signingOracle submission secret =
      ShrincsGolf.Submission.signingOracle submission secret := by
  simp only [LegacyGolf.Submission.signingOracle, ShrincsGolf.Submission.signingOracle,
    LegacyGolf.Submission.run_eq_current, liftM_map, bind_map_left,
    LegacyGolf.inflateRunResult]

theorem interact_eq (submission : Submission) (secret : SecretKey)
    (adversary : Adversary submission.sizes) (pk : PublicKey) :
    LegacyGolf.Submission.interact submission secret adversary pk =
      ShrincsGolf.Submission.interact submission secret adversary pk := by
  simp only [LegacyGolf.Submission.interact, ShrincsGolf.Submission.interact,
    signingOracle_eq]

theorem checkForgery_eq (submission : Submission) (pk : PublicKey)
    (log : SigningLog submission.sizes) (forgery : Forgery submission.sizes) :
    LegacyGolf.Submission.checkForgery submission pk log forgery =
      ShrincsGolf.Submission.checkForgery submission pk log forgery := by
  cases forgery
  simp only [LegacyGolf.Submission.checkForgery, ShrincsGolf.Submission.checkForgery,
    LegacyGolf.Submission.run_eq_current, bind_map_left, LegacyGolf.inflateRunResult]

theorem game_eq (submission : Submission) (adversary : Adversary submission.sizes) :
    LegacyGolf.Submission.game submission adversary =
      ShrincsGolf.Submission.game submission adversary := by
  simp only [LegacyGolf.Submission.game, ShrincsGolf.Submission.game,
    LegacyGolf.Submission.run_eq_current, liftM_map, bind_map_left,
    LegacyGolf.inflateRunResult, interact_eq, checkForgery_eq]
  rfl

theorem securityExperiment_eq (submission : Submission)
    (adversary : Adversary submission.sizes) :
    LegacyGolf.Submission.securityExperiment submission adversary =
      ShrincsGolf.Submission.securityExperiment submission adversary := by
  simp only [LegacyGolf.Submission.securityExperiment,
    ShrincsGolf.Submission.securityExperiment, game_eq]

theorem certificate (submission : Submission) (oldCycles cycles : Nat)
    (old : LegacyGolf.Certificate submission oldCycles)
    (verification : ShrincsGolf.Submission.VerificationCycles submission cycles)
    (density : cycles ≤ submission.sizes.signature * ShrincsGolf.VERIFICATION_CYCLES_PER_BYTE)
    (compressions : ShrincsGolf.Submission.VerificationCompressionLimit submission) :
    ShrincsGolf.Certificate submission cycles where
  admission := old.admission
  completeness := by
    simpa only [LegacyGolf.Submission.Completeness, ShrincsGolf.Submission.Completeness,
      everyMessageSucceeds_eq] using old.completeness
  compressionBudgets := by
    simpa only [LegacyGolf.Submission.CompressionBudgets, ShrincsGolf.Submission.CompressionBudgets,
      honest_eq] using old.compressionBudgets
  verificationCycles := verification
  verificationCycleLimit := density
  verificationCompressionLimit := compressions
  security := by
    simpa only [LegacyGolf.Submission.Security, ShrincsGolf.Submission.Security,
      securityExperiment_eq] using old.security
  termination := by
    intro hash program input
    have h := old.termination hash program input
    rw [LegacyGolf.Submission.run_eq_current, evalWithAnswerFn_map] at h
    simp only [LegacyGolf.inflateRunResult] at h
    exact lt_of_le_of_lt (Nat.le_add_right _ _) h

end ShrincsGolfCandidate.ShrincsCurrentContract

#print axioms ShrincsGolfCandidate.ShrincsCurrentContract.certificate
