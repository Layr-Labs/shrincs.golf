-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.Machine.MemPreds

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

private def rhBlk : List (BitVec 32) := CODE_rep_nodem.take 18
private def rrBlk : List (BitVec 32) := (CODE_rep_nodem.drop 19).take 1
shrincs_block rhSym := symRun { noAlias := true } rhBlk 0x1000#64 30
shrincs_block rrSym := symRun {} rrBlk 0x1000#64 20

end ShrincsGolfCandidate.S2795.Machine.RepSpecs
