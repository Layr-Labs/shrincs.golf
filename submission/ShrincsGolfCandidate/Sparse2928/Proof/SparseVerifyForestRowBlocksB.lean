import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestRowStart
namespace ShrincsGolfCandidate.Sparse2928.VerifyForestRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyForestBlocks VerifyForestPairs VerifyForestOuter
open VerifyWotsStart (pinWord pinWord_entry)
set_option maxHeartbeats 800000
set_option maxRecDepth 18000
shrincs_block load5 := pathRun {} Images.verifyImage 0x1864 61 0x1778 (start 5)
shrincs_block load6 := pathRun {} Images.verifyImage 0x1864 61 0x1778 (start 6)
shrincs_block load7 := pathRun {} Images.verifyImage 0x1864 61 0x1778 (start 7)
shrincs_block load8 := pathRun {} Images.verifyImage 0x1864 61 0x1778 (start 8)
shrincs_block load9 := pathRun {} Images.verifyImage 0x1864 61 0x1778 (start 9)
shrincs_block load10 := pathRun {} Images.verifyImage 0x1864 61 0x1778 (start 10)
end ShrincsGolfCandidate.Sparse2928.VerifyForestRows
