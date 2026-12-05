import ShrincsGolfCandidate.V3.RvCommon

/-!
# R2a wire unpack: kernel-checked symbolic blocks (frozen-v3 verifier)

The R2a verifier enters at `0x1000` with `jal zero, R2A_ENTRY` (`0x2014`), sets `t6`, `gp`, calls the unpack routine
(`jal ra, unpack`, `unpack = 0x2264`), loads the FTS counter into `t4` and jumps to B1's H_MSG request at `0x1004`.
The unpack has fixed trip counts everywhere except ONE data-dependent branch (`bne s9, zero, L1f60` at `0x2294`,
the canonicity flag). Every other branch has literal operands once the loop registers are literal, so each segment is
one `pathRun` with the live registers pinned to the values the previous segment leaves:

* `uEntry`  `0x1000 -> 0x21d4`  (R2A_ENTRY up to the call)
* `uCopy`   `0x21d4 -> 0x21fc`  (366-dword copy of the wire to `0x4000`)
* `uChecks` `0x21fc -> 0x2294`  (7 limb checks + counters + pad bit; flag in `s9`)
* `uFlag`   `0x2294`, 1 step    (the branch)
* `uRunsA`  `0x2298 -> 0x2350`  (R, uPath, auth of all layers: 42 fields)
* `uRunsB`  `0x2350 -> 0x236c`  (BGS chains: 55 fields)
* `uRunsC`  `0x236c -> 0x238c`  (WOTS layers 0, 1: 42 fields)
* `uRunsD`  `0x238c -> 0x2024`  (WOTS layers 2, 3: 43 fields, then the return)
* `uExit`   `0x1d5c -> 0x1004`  (FTS counter into `t4`, jump to the H_MSG request)
-/

namespace ShrincsGolfCandidate.V3.UnpackBlocks

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv RvCommon

set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

abbrev image := Images.verifyImage

/-- The literal registers at a run-chunk boundary: copy base `s1`, low shift `s4 = 0`, cursor `s0`, digit stream. -/
def stream (s0 s5 a2 s10 s11 : Word) : SymState :=
  pin (pin (pin (pin (pin (pin (pin SymState.init .x9 0x4000) .x20 0) .x8 s0) .x21 s5) .x12 a2) .x26 s10) .x27 s11

shrincs_block uEntry := pathRun {} image 0x1f0c 8 0x1000 SymState.init
shrincs_block uCopy := pathRun {} image 0x1f34 2300 0x1f0c SymState.init
shrincs_block uChecks := pathRun {} image 0x1fcc 1500 0x1f34 (pin SymState.init .x9 0x4000)
shrincs_block uFlag := symRunAux {} (Images.verifyCode.drop 1011) 0x1fcc 1 SymState.init
shrincs_block uRunsA := pathRun {} image 0x2088 4000 0x1fd0 (pin SymState.init .x9 0x4000)
shrincs_block uRunsB := pathRun {} image 0x20a4 5000 0x2088
  (stream 5189 22892 63 6103515625 13)
shrincs_block uRunsC := pathRun {} image 0x20c4 4000 0x20a4
  (pin (pin (pin (stream 12119 23018 63 30517578125 12) .x23 0x2408) .x19 62) .x22 2)
shrincs_block uRunsD := pathRun {} image 0x1d5c 4000 0x20c4
  (pin (pin (pin (pin (stream 17411 23144 63 125 24) .x23 0x2418) .x19 62) .x22 2) .x1 0x1d5c)
shrincs_block uExit := pathRun {} image 0x1004 4 0x1d5c SymState.init

end ShrincsGolfCandidate.V3.UnpackBlocks
