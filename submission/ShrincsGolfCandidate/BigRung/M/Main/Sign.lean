import ShrincsGolfCandidate.BigRung.M.Main.SignMachine
import ShrincsGolfCandidate.BigRung.M.Tree.STreeFSign
import ShrincsGolfCandidate.BigRung.M.Tree.STreeSign

namespace ShrincsGolfCandidate.BigRung.M.Main.SIGN

open ShrincsGolf

theorem signFacts_of_streef (H : Hash) (sk : SecretKey) (msg : Message)
    (streef : SignContracts.StreefSpec H SignStart.fb.tree sk) : SignFacts H sk msg :=
  signFacts_of_trees H sk msg streef (Tree.STREE.signEntry ▸ Tree.STREE.signSpec H sk)

theorem signFacts (H : Hash) (sk : SecretKey) (msg : Message) : SignFacts H sk msg :=
  signFacts_of_streef H sk msg (Tree.STREEF.signCaller H sk)

theorem sign_output (H : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn H (Image.groupedSubmission.run .sign (sk,msg))).output =
      (evalWithAnswerFn H (Skeleton.Spec.program .sign (sk,msg))).map GroupedWire.pack :=
  (signFacts H sk msg).output

theorem sign_trace (H : Hash) (sk : SecretKey) (msg : Message) :
    Skeleton.queryTrace H (Image.groupedSubmission.run .sign (sk,msg)) =
      Skeleton.queryTrace H (Skeleton.Spec.program .sign (sk,msg)) :=
  (signFacts H sk msg).trace

theorem sign_cycles (H : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn H (Image.groupedSubmission.run .sign (sk,msg))).cycles < CYCLE_LIMIT :=
  (signFacts H sk msg).cycles

end ShrincsGolfCandidate.BigRung.M.Main.SIGN

#print axioms ShrincsGolfCandidate.BigRung.M.Main.SIGN.signFacts_of_streef
#print axioms ShrincsGolfCandidate.BigRung.M.Main.SIGN.signFacts
#print axioms ShrincsGolfCandidate.BigRung.M.Main.SIGN.sign_output
#print axioms ShrincsGolfCandidate.BigRung.M.Main.SIGN.sign_trace
#print axioms ShrincsGolfCandidate.BigRung.M.Main.SIGN.sign_cycles
