import ShrincsGolfCandidate.Caps2833.Forest.VerifyForestJoin
import ShrincsGolfCandidate.Caps2833.Forest.GateBound

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.VerifiedPrefix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833 Logical OracleComp OracleSpec
open F5_2871.Machine.Base F5_2871.Machine.Rv F5_2871.Requests
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
attribute [local irreducible] decode verifyImage

theorem physical : ForestVerifyCallExact 70843 153279 :=by
  intro s raw msg pc ra sp ro wire message
  apply join
  apply (dispatch_counted s raw msg pc ra sp ro wire message).conseq le_rfl
  rintro t x fee ⟨fr,branch⟩ _
  refine ⟨fr,?_⟩
  cases h:decode x with
  | none =>
    rw [h] at branch
    exact branch
  | some d =>
    rw [h] at branch
    obtain ⟨entry,_,price,cb,cc,lo,claim⟩:=branch
    exact ⟨entry,claim,price,cc,cb,lo⟩
#print axioms physical
end ShrincsGolfCandidate.Caps2833.Forest.Physical.VerifiedPrefix
