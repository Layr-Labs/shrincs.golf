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
theorem pick9 (s : MachineState) (q : Payload) : (before9 s q).getReg .x17=u152 s:=rfl
theorem pick10 (s : MachineState) (q : Payload) : (before10 s q).getReg .x11=u164 s:=rfl
theorem pick11 (s : MachineState) (q : Payload) : (before11 s q).getReg .x10=u179 s:=rfl
theorem pick12 (s : MachineState) (q : Payload) : (before12 s q).getReg .x11=u188 s:=rfl
theorem pick13 (s : MachineState) (q : Payload) : (before13 s q).getReg .x10=u195 s:=rfl
end A156.VerifyWalk.Ranks
end
