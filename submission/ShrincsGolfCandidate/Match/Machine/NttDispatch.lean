import ShrincsGolfCandidate.Match.Machine.NttBoot
import ShrincsGolfCandidate.Match.Machine.NttGen
set_option debug.skipKernelTC true

/-! # Shared driver for geometric progressions in both images -/

namespace ShrincsGolfCandidate.S2769.Machine.NttBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TreeField

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

/-- The 136-word generator of @prasincs, PR 978, commit 839555e232ea.
NttGen is preserved verbatim. We instantiate it independently at the
keygen and signer PCs, after rebuilding the signer-only DP tables. -/
def driver (exit : BitVec 32) := NttGen.genCode exit

theorem driver_length (exit : BitVec 32) : (driver exit).length = 136 := by rfl

end ShrincsGolfCandidate.S2769.Machine.NttBoot
