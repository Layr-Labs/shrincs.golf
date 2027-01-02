-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.RankCalc
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.RankSteps
set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000
set_option maxRecDepth 110000
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
theorem pick4 (s : MachineState) (q : Payload) : (before4 s q).getReg .x15=u83 s:=rfl
theorem pick5 (s : MachineState) (q : Payload) : (before5 s q).getReg .x29=u96 s:=rfl
theorem pick6 (s : MachineState) (q : Payload) : (before6 s q).getReg .x15=u109 s:=rfl
theorem pick7 (s : MachineState) (q : Payload) : (before7 s q).getReg .x17=u122 s:=rfl
theorem pick8 (s : MachineState) (q : Payload) : (before8 s q).getReg .x15=u130 s:=rfl
end A156.VerifyWalk.Ranks
end
