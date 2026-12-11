import ShrincsGolfCandidate.Match.Machine.VerifyDone
import ShrincsGolfCandidate.Match.Machine.HtVer

/-!
S=2,758 constants (HI_A 135, HMSG_T 108,200, sig layout) follow altantosun's submission dc167b73 (PR #790).

# The verify program in any submission of this layout

`verify_ok` and `verify_cycles` for all images with `image .verify = verifyImage`. The statement of `verify_ok` unfolds to `ProgOk .verify`
(`SkelSolution.lean`) and to `ProgOkS S layout69 image .verify` (`TopP.lean`), because the ideal verifier does not depend on the tree search.
-/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Top
open ShrincsGolfCandidate.S2769.Red (Sizes69)
open ShrincsGolfCandidate.S2795.Scheme (hQuery compBlocks)
open ShrincsGolfCandidate.S2795.Transfer (calls)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

variable {image : Program → Image}

/-- Output, compressions, calls and termination. -/
theorem verify_ok (hv : image .verify = verifyImage) (h : Hash) (input : Input Sizes69 .verify) :
    let r := evalWithAnswerFn h ((sub69 layout69 image).run .verify input)
    r.output = evalWithAnswerFn h (Red.idealProgram .verify input) ∧ r.compressions = compBlocks h (Red.idealProgram .verify input) ∧
      calls h ((sub69 layout69 image).run .verify input) = calls h (Red.idealProgram .verify input) ∧ r.cycles < CYCLE_LIMIT :=
  verify_ok_of htVerify_iface hv h input

/-- 551,800 = 200 * 2,759. -/
theorem verify_cycles (hv : image .verify = verifyImage) : (sub69 layout69 image).VerificationCycles 551600 := verify_cycles_of htVerify_iface hv

end ShrincsGolfCandidate.S2769.Machine
