import ShrincsGolfCandidate.ShrincsSecurityAdaptiveSigningLog
import ShrincsGolfCandidate.ShrincsVerifyRefinement
/-! A fresh, accepted result of the actual adaptive experiment is classified at the verifier's digest and actual signed transcript. -/
namespace ShrincsGolfCandidate.ShrincsSecurityWinningClassification
open ShrincsGolf OracleComp SLHDSA ShrincsSecurityDigestSignature ShrincsSecuritySignedDigestFields ShrincsSecurityExactDigestFresh
open ShrincsSecurityDigestCoverage ShrincsSecurityDigestUniform ShrincsSecurityGame
open ShrincsSecurityFixedCosts (run)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 32768

def Evidence (hash : Hash) (sk : SecretKey) (log : Log) (m : Message) (sig : Bits) : Prop :=
  let p := parts hash sk m sig
  let f := wireForest hash sig
  let s := wireHypertree hash sig
  let f' := honestForest hash sk p
  let s' := honestHypertree hash sk p
  ForestHit hash p f f' ∨ LayerHit hash p (forestKey hash p f) (forestKey hash p f') s s' ∨
  ((∀ e ∈ log, coordinate hash sk m sig ≠ coordinate hash sk e.1 (answer hash sk e.1)) ∧
    (covered (history hash sk log) (parse (hash (coordinate hash sk m sig))) ∨ HiddenLeaf hash sk m sig log))

theorem classify (hash : Hash) (sk : SecretKey) (log : Log) (m : Message) (sig : Bits)
    (consistent : transcript hash sk log) (fresh : ¬ log.Contains m sig)
    (accepted : evalWithAnswerFn hash (ShrincsRawOracle.verify ShrincsMachine.publicSeed m (pk hash sk) sig) = true) :
    Evidence hash sk log m sig := by
  rcases wire hash sk m sig accepted with exactField | forest | layer
  · exact Or.inr (Or.inr (exact_field hash sk log m sig consistent fresh exactField))
  · exact Or.inl forest
  · exact Or.inr (Or.inl layer)

private theorem checked (hash : Hash) (pub : PublicKey) (log : Log) (m : Message) (sig : Bits)
    (win : evalWithAnswerFn hash (checkForgery candidate pub log ⟨m,sig⟩) = true) :
    evalWithAnswerFn hash (ShrincsRawOracle.verify ShrincsMachine.publicSeed m pub sig) = true ∧ ¬ log.Contains m sig := by
  have verdict : evalWithAnswerFn hash (candidate .verify (m,pub,sig)) =
      if evalWithAnswerFn hash (ShrincsRawOracle.verify ShrincsMachine.publicSeed m pub sig) then some () else none :=
    ShrincsContract.verify_output hash ShrincsMachine.publicSeed m pub sig
  simp only [checkForgery,evalWithAnswerFn_bind,evalWithAnswerFn_pure,verdict,Bool.and_eq_true,decide_eq_true_eq] at win
  refine ⟨?_,win.2⟩
  cases hb : evalWithAnswerFn hash (ShrincsRawOracle.verify ShrincsMachine.publicSeed m pub sig) <;> simp_all

/-- For any fixed oracle, adversarial coins, and initial count, every winning functional interaction yields the stated endpoint evidence. -/
theorem candidate_win (hash : Hash) (sk : SecretKey) (a : Adversary ShrincsContract.sizes) (u n : Nat) (log : Log) (m : Message) (sig : Bits)
    (observed : ((some ⟨m,sig⟩,log),n) ∈ support (run hash (interact candidate sk a (pk hash sk)) u))
    (win : evalWithAnswerFn hash (checkForgery candidate (pk hash sk) log ⟨m,sig⟩) = true) : Evidence hash sk log m sig := by
  have h := checked hash (pk hash sk) log m sig win
  exact classify hash sk log m sig (ShrincsSecurityAdaptiveSigningLog.candidate_log hash sk a (pk hash sk) u ((some ⟨m,sig⟩,log),n) observed) h.2 h.1

theorem machine_win (hash : Hash) (sk : SecretKey) (a : Adversary ShrincsContract.sizes) (u n : Nat) (log : Log) (m : Message) (sig : Bits)
    (observed : ((some ⟨m,sig⟩,log),n) ∈ support (run hash (ShrincsMachine.submission.interact sk a (pk hash sk)) u))
    (win : evalWithAnswerFn hash (ShrincsMachine.submission.checkForgery (pk hash sk) log ⟨m,sig⟩) = true) : Evidence hash sk log m sig := by
  have functional : evalWithAnswerFn hash (checkForgery candidate (pk hash sk) log ⟨m,sig⟩) = true := by
    simpa only [Submission.checkForgery,checkForgery,evalWithAnswerFn_bind,evalWithAnswerFn_pure,ShrincsVerifyRefinement.verify_output] using win
  have h := checked hash _ _ _ _ functional
  exact classify hash sk log m sig (ShrincsSecurityAdaptiveSigningLog.machine_log hash sk a (pk hash sk) u ((some ⟨m,sig⟩,log),n) observed) h.2 h.1
end ShrincsGolfCandidate.ShrincsSecurityWinningClassification
#print axioms ShrincsGolfCandidate.ShrincsSecurityWinningClassification.candidate_win
#print axioms ShrincsGolfCandidate.ShrincsSecurityWinningClassification.machine_win
