import ShrincsGolfCandidate.V3.RvCommon

/-!
# R2a wire pack: kernel-checked symbolic blocks (frozen-v3 signer)

After the last hypertree layer the R2a signer jumps (`0x1b94: jal zero, r2apack`) to the appended pack at `0x2600`.
The pack has no data-dependent branch, so two literal `pathRun` segments cover it:

* `pZero` `0x2600 -> 0x23a8`: copies the 367 slot dwords at `0x80` to `0x4000` and zeroes them.
* `pRuns` `0x23a8 -> ecall 0x2734`: writes every wire field (`Pput`: OR into the zeroed dwords), the seven base-5
  limbs (accumulated in `a3`), the five counters, then halts with `t0 = 1, a0 = 0`.
-/

namespace ShrincsGolfCandidate.V3.PackBlocks

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv RvCommon

set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

abbrev image := Images.signImage

shrincs_block pZero := pathRun {} image 0x23a8 3000 0x237c SymState.init
shrincs_block pRuns := pathRun {} image 0 16000 0x23a8 (pin SymState.init .x9 0x4000)

end ShrincsGolfCandidate.V3.PackBlocks
