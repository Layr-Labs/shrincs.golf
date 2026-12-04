import ShrincsGolfCandidate.BigRung.M.Main.TraceFacts
import ShrincsGolfCandidate.BigRung.M.Main.Sign
import ShrincsGolfCandidate.BigRung.M.Main.Verify

namespace ShrincsGolfCandidate.BigRung.M.Main

open ShrincsGolf

theorem verifyFacts : VerifyFacts where
  output := VERIFY.verify_output
  trace := VERIFY.verify_trace
  termination := VERIFY.verify_termination
  cycles := VERIFY.verify_cycles

theorem traceFacts_of_sign (sign : ∀ hash sk msg, SIGN.SignFacts hash sk msg) : Skeleton.TraceFacts :=
  traceFacts_of_programs keygenFacts {
    output := fun hash ⟨sk, msg⟩ => (sign hash sk msg).output
    trace := fun hash ⟨sk, msg⟩ => (sign hash sk msg).trace
    termination := fun hash ⟨sk, msg⟩ => (sign hash sk msg).cycles } verifyFacts

theorem traceFacts_of_trees
    (streef : ∀ (hash : Hash) (sk : SecretKey), SignContracts.StreefSpec hash SignStart.fb.tree sk)
    (stree : ∀ (hash : Hash) (sk : SecretKey), SignContracts.StreeSpec hash Blocks.Sign.layers.tree sk) :
    Skeleton.TraceFacts :=
  traceFacts_of_sign fun hash sk msg =>
    SIGN.signFacts_of_trees hash sk msg (streef hash sk) (stree hash sk)

theorem traceFacts_of_streef
    (streef : ∀ (hash : Hash) (sk : SecretKey), SignContracts.StreefSpec hash SignStart.fb.tree sk) :
    Skeleton.TraceFacts :=
  traceFacts_of_sign fun hash sk msg => SIGN.signFacts_of_streef hash sk msg (streef hash sk)

theorem traceFacts : Skeleton.TraceFacts := traceFacts_of_sign SIGN.signFacts

#print axioms verifyFacts
#print axioms traceFacts_of_sign
#print axioms traceFacts_of_trees
#print axioms traceFacts_of_streef
#print axioms traceFacts

end ShrincsGolfCandidate.BigRung.M.Main
