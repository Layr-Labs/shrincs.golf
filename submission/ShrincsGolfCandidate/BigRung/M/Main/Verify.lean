import ShrincsGolfCandidate.BigRung.M.Main.VerifyCore
import ShrincsGolfCandidate.BigRung.M.Ver.VTreeCaller

namespace ShrincsGolfCandidate.BigRung.M.Main.VERIFY

open ShrincsGolf ShrincsGolf.Riscv
open Image (verifyImage)
open Ver.Start (Inputs)

theorem verify_start (H : Hash) (v : Inputs) :
    Ver.Start.Finish blocks H v.init 660880 (Spec.verify Spec.frozen v.msg v.pk v.sig) :=
  Ver.Start.contract blocks Ver.VTREE.verifyTreeCall H v (initial_pc v)

theorem verify_exec (H : Hash) (v : Inputs) : ∃ t c,
    evalWithAnswerFn H (Riscv.execute verifyImage CYCLE_LIMIT v.init) =
      { exit := verdictExit (Spec.eval H (Spec.verifyF v.msg v.pk v.sig)), state := t, cycles := c,
        compressions := Base.traceBlocks (Spec.qtrace H (Spec.verifyF v.msg v.pk v.sig)) } ∧
    Base.queryTrace H (Riscv.execute verifyImage CYCLE_LIMIT v.init) = Spec.qtrace H (Spec.verifyF v.msg v.pk v.sig) ∧
    c ≤ 660881 := verify_exec_of_tree Ver.VTREE.verifyTreeCall H v

theorem verify_output (H : Hash) (input : Input Skeleton.submission.sizes .verify) :
    (evalWithAnswerFn H (Skeleton.submission.run .verify input)).output = evalWithAnswerFn H (Skeleton.Spec.program .verify input) :=
  verify_output_of_tree Ver.VTREE.verifyTreeCall H input

theorem verify_trace (H : Hash) (input : Input Skeleton.submission.sizes .verify) :
    Skeleton.queryTrace H (Skeleton.submission.run .verify input) = Skeleton.queryTrace H (Skeleton.Spec.program .verify input) :=
  verify_trace_of_tree Ver.VTREE.verifyTreeCall H input

theorem verify_bound (H : Hash) (input : Input Skeleton.submission.sizes .verify) :
    (evalWithAnswerFn H (Skeleton.submission.run .verify input)).cycles ≤ 660881 :=
  verify_bound_of_tree Ver.VTREE.verifyTreeCall H input

theorem verify_cycles : Skeleton.submission.VerificationCycles Skeleton.CYCLE_CLAIM := verify_cycles_of_tree Ver.VTREE.verifyTreeCall

theorem verify_termination (H : Hash) (input : Input Skeleton.submission.sizes .verify) :
    (evalWithAnswerFn H (Skeleton.submission.run .verify input)).cycles < CYCLE_LIMIT :=
  verify_termination_of_tree Ver.VTREE.verifyTreeCall H input

end ShrincsGolfCandidate.BigRung.M.Main.VERIFY

#print axioms ShrincsGolfCandidate.BigRung.M.Main.VERIFY.verify_start
#print axioms ShrincsGolfCandidate.BigRung.M.Main.VERIFY.verify_exec
#print axioms ShrincsGolfCandidate.BigRung.M.Main.VERIFY.verify_output
#print axioms ShrincsGolfCandidate.BigRung.M.Main.VERIFY.verify_trace
#print axioms ShrincsGolfCandidate.BigRung.M.Main.VERIFY.verify_bound
#print axioms ShrincsGolfCandidate.BigRung.M.Main.VERIFY.verify_cycles
#print axioms ShrincsGolfCandidate.BigRung.M.Main.VERIFY.verify_termination
