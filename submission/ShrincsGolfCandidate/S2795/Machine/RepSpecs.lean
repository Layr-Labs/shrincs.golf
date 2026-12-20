-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.Machine.MemPreds

/-!
# Second Call of a Doubled Node (`RepSpecs.lean`)

`rep_nodem` (18 instructions, ECALL, the radix, a jump into `hout_nodem`) runs the second hash call of a doubled node and
reduces the answer with `merkleNodeOf 1`. Single nodes use `hout_nodem` (`merkleNodeOf 0`).

- `repNodeM_spec`: from a finished first call (buffer `a0`, answer `x` at `ADDR_HOUT`) to the second answer.
- `*_eq`, `*_single` write the `Scheme` helpers as two `hQuery`s or one.
-/

namespace ShrincsGolfCandidate.S2795.Machine.RepSpecs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

/-! ### `Scheme` side -/

/-! ### Header of the second call -/

/-! ### The second call -/

private def rhBlk : List (BitVec 32) := CODE_rep_nodem.take 18
private def rrBlk : List (BitVec 32) := (CODE_rep_nodem.drop 19).take 1
shrincs_block rhSym := symRun { noAlias := true } rhBlk 0x1000#64 30
shrincs_block rrSym := symRun {} rrBlk 0x1000#64 20
/-! ### Nodes hashed once or twice -/

/-! ### Leaf nodes in sign (`rep_leaf`) -/

end ShrincsGolfCandidate.S2795.Machine.RepSpecs
