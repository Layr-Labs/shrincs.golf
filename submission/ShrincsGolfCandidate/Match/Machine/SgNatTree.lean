import ShrincsGolfCandidate.Match.Machine.SignFold
import ShrincsGolfCandidate.Match.Machine.HybridSafe
import ShrincsGolfCandidate.Match.Machine.FoldRun
import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldPoly

/-! # Native `run_fold` / field routines on `emuSignImage` (`SgNatTree.lean`)

Moved verbatim out of `SgNat.lean` (LEAF unit) so that the cold tree proofs do not import the search natives:
`foldAt_nat`, `runFoldLow_nat`, `runFoldHigh_nat` (`fieldAt_nat` is parked in SgNat until FTS-N2 re-aims `nativeCoefs`). -/

namespace ShrincsGolfCandidate.S2769.Machine.SgNat

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Machine
open ShrincsGolfCandidate.S2769.Machine.FieldRun
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe

set_option maxRecDepth 8000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

/-! ### `FoldAt`, `runFoldLow`, `runFoldHigh`, `foldBuf`, `fieldAt` on `emuSignImage` -/

theorem foldAt_nat : SharedSign.Layout emuSignImage NAT_PC_run_fold NAT_PC_run_chain :=
  ⟨codeAt_NAT_run_fold, by decide, codeAt_NAT_run_chain, codeAt_NAT_worker⟩

theorem runFoldLow_nat : SharedSign.Low emuSignImage NAT_PC_run_fold :=
  SharedSign.runFoldLow_of foldAt_nat

theorem runFoldHigh_nat : SharedSign.High emuSignImage NAT_PC_run_fold :=
  SharedSign.runFoldHigh_of foldAt_nat

end ShrincsGolfCandidate.S2769.Machine.SgNat
