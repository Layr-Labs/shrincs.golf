-- Modified 2026-12-16 by PiHiker. Induction on compressed runs with overlapping input and output.
import ShrincsGolfCandidate.Match.Machine.RankEmit
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine.RankBoot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000
variable {im : Image} {pc : Word} {s : MachineState}
open Pairs
end ShrincsGolfCandidate.S2769.Machine.RankBoot
