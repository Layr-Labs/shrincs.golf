import ShrincsGolfCandidate.Bgs4.Ext2899.IdealSecure2899
import ShrincsGolfCandidate.Bgs4.Machine.BuildTree
import ShrincsGolfCandidate.Bgs4.Machine.VerifyProof
import ShrincsGolfCandidate.Bgs4.Machine.SignProof

namespace ShrincsGolfCandidate.Bgs4.Ext2899.FinalAssembly

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open ShrincsGolfCandidate.Bgs4.Security.Circuit
open ShrincsGolfCandidate.Bgs4.Security.WaveD.WotsPatch2899 (sampleVec decodeHWots0)
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899.ProjH
open ShrincsGolfCandidate.Bgs4.Ext2899.BB2899
open ShrincsGolfCandidate.Bgs4.Ext2899.Occ2899
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ2899 (BgsBody)
open scoped BigOperators ENNReal

/-! ### 6. Full `ShrincsGolf.Certificate` modulo `BlindProjOCount signPlain` -/

theorem output_refines_2899 : Budgets.OutputRefines := by
  intro h p input
  cases p with
  | keygen => exact Machine.BuildTree.keygen_output h input
  | sign   => exact Machine.SignProof.sign_output h input
  | verify => exact Machine.VerifyProof.verify_output h input

theorem comp_refines_2899 : Budgets.CompRefines := by
  intro h p input
  cases p with
  | keygen => exact Machine.BuildTree.keygen_compressions h input
  | sign   => exact Machine.SignProof.sign_compressions h input
  | verify => exact Machine.VerifyProof.verify_compressions h input

theorem calls_dom_2899 :
    ∀ (h : Hash) (p : Program) (input : Input Machine.Images.submission.sizes p),
      calls h (idealProgram p input) ≤ calls h (Machine.Images.submission.run p input) := by
  intro h p input
  cases p with
  | keygen => exact Machine.BuildTree.keygen_calls h input
  | sign   => exact Machine.SignProof.sign_calls h input
  | verify => exact Machine.VerifyProof.verify_calls h input

theorem termination_2899 : Machine.Images.submission.Termination := by
  intro h p input
  cases p with
  | keygen => exact Machine.BuildTree.keygen_termination h input
  | sign   => exact Machine.SignProof.sign_termination h input
  | verify => exact Machine.VerifyProof.verify_termination h input

theorem certificate_of_O (hO : BlindProjOCount signPlain) :
    ShrincsGolf.Certificate Machine.Images.submission 577400 where
  admission := Machine.Images.admission
  completeness := Budgets.submission_completeness output_refines_2899
  compressionBudgets := Budgets.submission_compressionBudgets output_refines_2899 comp_refines_2899
  verificationCycles := Machine.VerifyProof.verify_cycles
  verificationCycleLimit := by decide
  verificationCompressionLimit := Machine.VerifyProof.verify_compressionLimit
  security := submission_security_of_ideal Machine.Images.submission.layout Machine.Images.submission.image
    (ideal_secure_2899_of_O hO) output_refines_2899 calls_dom_2899
  termination := termination_2899

end ShrincsGolfCandidate.Bgs4.Ext2899.FinalAssembly
