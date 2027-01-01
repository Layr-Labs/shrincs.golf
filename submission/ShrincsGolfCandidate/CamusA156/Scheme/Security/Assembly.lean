-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Security.TopSepCost
import ShrincsGolfCandidate.CamusA156.Scheme.Security.OraclePlan
import ShrincsGolfCandidate.CamusA156.Scheme.Security.MatcherFrozenJoint
import ShrincsGolfCandidate.CamusA156.Scheme.Security.OracleVerification16
import ShrincsGolfCandidate.CamusA156.Scheme.Images.Layout
import ShrincsGolfCandidate.CamusA156.Scheme.Security.ControlSuccs
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.DirectMeter
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.RingLayer
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
section
namespace A156.Assembly
open ShrincsGolf OracleComp A156.Images A156.Yukon A156.DirectMeter
attribute [local irreducible] keygenImage verifyImage A156.Trace.play A156.Port.reference
def installed (s : Riscv.Image):=impl keygenImage s verifyImage
def candidate (s : Riscv.Image):=submitted (installed s)
theorem signature_size (s : Riscv.Image) : (candidate s).sizes.signature=2746:=rfl
def GenSimulation := ∀ sk,Agrees keygenImage (.keygen sk)
def VerifySimulation := ∀ m pk sig,Agrees verifyImage (.verify m pk sig)
def SignSimulation (s : Riscv.Image) := ∀ sk m,Agrees s (.sign sk m)
def SignTime (s : Riscv.Image) := ∀ sk m,Fast s (.sign sk m)
theorem match_all {s : Riscv.Image} (g : GenSimulation) (v : VerifySimulation) (q : SignSimulation s) :
    Matches (installed s):=by
  intro h r
  cases r with
  | keygen sk=>exact g sk h
  | sign sk m=>exact q sk m h
  | verify m pk sig=>exact v m pk sig h
end A156.Assembly
end

