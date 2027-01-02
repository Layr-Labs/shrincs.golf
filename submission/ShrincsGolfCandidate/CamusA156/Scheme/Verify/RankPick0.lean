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
theorem pick0 (s : MachineState) (q : Payload) : (before0 s q).getReg .x16=u29 s:=rfl
theorem pick1 (s : MachineState) (q : Payload) : (before1 s q).getReg .x15=u50 s:=rfl
theorem pick2 (s : MachineState) (q : Payload) : (before2 s q).getReg .x7=u58 s:=rfl
theorem pick3 (s : MachineState) (q : Payload) : (before3 s q).getReg .x30=u69 s:=rfl
end A156.VerifyWalk.Ranks
end
