import ShrincsGolfCandidate.Wct5.BipAssemble
import ShrincsGolfCandidate.Wct5.Machine.BuildTree
import ShrincsGolfCandidate.Wct5.Machine.BipSignProof
import ShrincsGolfCandidate.Wct5.Machine.BipVerifyOuter

namespace ShrincsGolfCandidate.Wct5.BipMachine

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5 Scheme Machine Machine.Images Security.FiniteTable

/-- Certificate for the exact 3,423-byte public wire and its three admitted images. -/
theorem certify (secure : IdealSecure BipIdeal.programs) : ShrincsGolf.Certificate bipSubmission 684600 := by
  apply BipAssemble.assemble secure
  · intro h p input
    cases p with
    | keygen => exact BuildTree.keygen_output h input
    | sign => exact BipSignProof.sign_output h input
    | verify => exact BipVerifyOuter.verify_output h input
  · intro h p input
    cases p with
    | keygen => exact BuildTree.keygen_calls h input
    | sign => exact BipSignProof.sign_calls h input
    | verify => exact BipVerifyOuter.verify_calls h input
  · exact BuildTree.keygen_compressions
  · intro h input
    exact (BipSignProof.sign_compressions h input).trans
      (Helpers.compBlocks_map h _ (signIdeal input))
  · exact BipVerifyOuter.verify_compressionLimit
  · exact BipVerifyOuter.verify_cycles
  · intro h p input
    cases p with
    | keygen => exact BuildTree.keygen_termination h input
    | sign => exact BipSignProof.sign_termination h input
    | verify => exact BipVerifyOuter.verify_termination h input

end ShrincsGolfCandidate.Wct5.BipMachine
