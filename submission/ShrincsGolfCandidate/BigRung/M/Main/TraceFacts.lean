import ShrincsGolfCandidate.BigRung.M.Tree.STreeKeygen
import ShrincsGolfCandidate.BigRung.Skeleton.Trace

namespace ShrincsGolfCandidate.BigRung.M.Main

open ShrincsGolf

structure ProgramFacts (program : Program) : Prop where
  output : ∀ (hash : Hash) (input : Input Skeleton.submission.sizes program),
    (evalWithAnswerFn hash (Skeleton.submission.run program input)).output =
      evalWithAnswerFn hash (Skeleton.Spec.program program input)
  trace : ∀ (hash : Hash) (input : Input Skeleton.submission.sizes program),
    Skeleton.queryTrace hash (Skeleton.submission.run program input) =
      Skeleton.queryTrace hash (Skeleton.Spec.program program input)
  termination : ∀ (hash : Hash) (input : Input Skeleton.submission.sizes program),
    (evalWithAnswerFn hash (Skeleton.submission.run program input)).cycles < CYCLE_LIMIT

structure VerifyFacts : Prop extends ProgramFacts .verify where
  cycles : ∀ (hash : Hash) (input : Input Skeleton.submission.sizes .verify),
    (evalWithAnswerFn hash (Skeleton.submission.run .verify input)).cycles ≤ Skeleton.CYCLE_CLAIM

theorem traceFacts_of_programs (keygen : ProgramFacts .keygen) (sign : ProgramFacts .sign)
    (verify : VerifyFacts) : Skeleton.TraceFacts := by
  have facts : ∀ program, ProgramFacts program
    | .keygen => keygen
    | .sign => sign
    | .verify => verify.toProgramFacts
  exact {
    admission := by rw [Skeleton.submission_eq_image]; exact Image.admission
    output := fun hash program => (facts program).output hash
    trace := fun hash program => (facts program).trace hash
    verifyCycles := verify.cycles
    termination := fun hash program => (facts program).termination hash }

theorem keygenFacts : ProgramFacts .keygen where
  output := KEYGEN.keygen_output Tree.STREE.keygenHyp Tree.STREE.keygenEntry
  trace := KEYGEN.keygen_trace Tree.STREE.keygenHyp Tree.STREE.keygenEntry
  termination := KEYGEN.keygen_cycles Tree.STREE.keygenHyp Tree.STREE.keygenEntry

#print axioms traceFacts_of_programs
#print axioms keygenFacts

end ShrincsGolfCandidate.BigRung.M.Main
