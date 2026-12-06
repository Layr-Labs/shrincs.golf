import ShrincsGolfCandidate.Caps2833.Verify.LayerOpening
import ShrincsGolfCandidate.Caps2833.Forest.VerifyForestCall

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.VerifiedProgram
open ShrincsGolfCandidate.Caps2833.Verify
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical OracleComp OracleSpec F5Caps2833
open ShrincsGolfCandidate.F5_2871.Spec ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Machine.CommonSub
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem execution (msg:Message) (pk:PublicKey) (raw:Wire.Raw) :
   ExecSim (fun e ok blocks _=>e.exit=(if ok then .success else .failure) ∧ e.cycles≤566600 ∧ e.compressions=blocks)
    (Riscv.execute verifyImage CYCLE_LIMIT (initialState submission .verify (msg,pk,raw)))
    (OracleProgram.program pk msg raw) :=ForestEndpoint.execution VerifiedPrefix.physical (by decide) (by decide) msg pk raw

theorem output (msg:Message) (pk:PublicKey) (raw:Wire.Raw) (h:Hash) :
    (evalWithAnswerFn h (submission.run .verify (msg,pk,raw))).output=
      (if Logical.verify h pk msg raw then some () else none) :=ForestEndpoint.output VerifiedPrefix.physical (by decide) (by decide) msg pk raw h

theorem counts (msg:Message) (pk:PublicKey) (raw:Wire.Raw) (h:Hash) :
    (evalWithAnswerFn h (submission.run .verify (msg,pk,raw))).compressions≤2323 ∧
    (evalWithAnswerFn h (submission.run .verify (msg,pk,raw))).cycles≤566600 ∧
    hashCalls h (submission.run .verify (msg,pk,raw))=hashCalls h (OracleProgram.program pk msg raw) :=ForestEndpoint.counts VerifiedPrefix.physical (by decide) (by decide) msg pk raw h

theorem queries (msg:Message) (pk:PublicKey) (raw:Wire.Raw) :
    AllQueriesBounded (submission.run .verify (msg,pk,raw)) :=ForestEndpoint.queries VerifiedPrefix.physical (by decide) (by decide) msg pk raw

#print axioms execution
#print axioms output
#print axioms counts
#print axioms queries
end ShrincsGolfCandidate.Caps2833.Forest.Physical.VerifiedProgram
