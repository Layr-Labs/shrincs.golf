import ShrincsGolfCandidate.Caps2833.Logical.MomentTable
import ShrincsGolfCandidate.Caps2833.KG.Finish
import ShrincsGolfCandidate.Caps2833.Signer.KGLayerLeafLength
import ShrincsGolfCandidate.Caps2833.Signer.LimbDivision
import ShrincsGolfCandidate.Caps2833.Verify.DigitStable
import ShrincsGolfCandidate.Caps2833.Security.NarrowTerminal

set_option Elab.async false

section

namespace ShrincsGolfCandidate.Caps2833.PhysicalEndpoints
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.CommonSub
set_option autoImplicit false
set_option maxHeartbeats 1500000

structure Routines : Prop where
  keygen : ∀ sk : SecretKey, KG.Terminal.PhysicalTree sk
  sign : Signer.Reachable.Results.Routines
  verify : Verify.Endpoint.Calls

theorem entries (machine : Routines) : Benchmark.Entries where
  keygen h sk := KG.Terminal.output sk (machine.keygen sk) h
  sign h sk msg := (Signer.Reachable.Results.sign_result machine.sign h sk msg).1
  verify h pk msg raw := by
    rw [Verify.Endpoint.output machine.verify msg pk raw h]
    cases Logical.verify h pk msg raw <;> rfl
  keygen_blocks h sk := (KG.Terminal.blocks sk (machine.keygen sk) h).le
  sign_blocks h sk msg := ((Signer.Reachable.Results.sign_result machine.sign h sk msg).2.1).le.trans
    (Signer.sign_cost_le h sk msg)

theorem bounded (machine : Routines) : ProbabilityBridge.Bounded := by
  intro p inp
  cases p with
  | keygen => exact KG.Terminal.bounded inp (machine.keygen inp)
  | sign => exact Signer.Reachable.Results.sign_bounded machine.sign inp.1 inp.2
  | verify => exact Verify.Endpoint.queries machine.verify inp.1 inp.2.1 inp.2.2

theorem resources (machine : Routines) : Benchmark.Resources where
  verify_cycles h x := (Verify.Endpoint.counts machine.verify x.1 x.2.1 x.2.2 h).2.1
  verify_blocks h x := (Verify.Endpoint.counts machine.verify x.1 x.2.1 x.2.2 h).1
  keygen_term h sk := by
    rw [eval_run_cycles]
    exact ((KG.Terminal.execution sk (machine.keygen sk)).eval h).2.2.2
  sign_term h x := (Signer.Reachable.Results.sign_result machine.sign h x.1 x.2).2.2

theorem certificate (machine : Routines) (security : submission.Security) :
    Certificate submission 566600 :=
  Benchmark.certificate (entries machine) (bounded machine) (resources machine) security

#print axioms certificate
end ShrincsGolfCandidate.Caps2833.PhysicalEndpoints
end

section

namespace ShrincsGolfCandidate.Caps2833.PhysicalEndpoints
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.SecTransfer
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem countedRuns (machine : Routines) : Security.LabelSession.Runs where
  key h sk := KG.Terminal.output sk (machine.keygen sk) h
  sign h sk msg := (Signer.Reachable.Results.sign_result machine.sign h sk msg).1
  verify h msg pk raw := Verify.Endpoint.output machine.verify msg pk raw h
  keyCalls h sk := by
    calc
      calls h (Signer.treeProgram sk false 3 0 none) =
          393497 := (TreeCharges.keygen_cost h sk).1
      _ ≤ calls h (submission.run .keygen sk) := (KG.Terminal.calls sk (machine.keygen sk) h).symm.le
  signCalls h sk msg := (Signer.Reachable.Results.sign_calls machine.sign h sk msg).symm.le
  verifyCalls h msg pk raw := (Verify.Endpoint.counts machine.verify msg pk raw h).2.2.symm.le

#print axioms countedRuns
end ShrincsGolfCandidate.Caps2833.PhysicalEndpoints
end
