import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestRowStart
namespace ShrincsGolfCandidate.Sparse2928.VerifyForestRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyForestBlocks VerifyForestPairs VerifyForestOuter
open VerifyWotsStart (pinWord pinWord_entry)
set_option maxHeartbeats 800000
set_option maxRecDepth 18000
shrincs_block load0 := pathRun {} Images.verifyImage 0x1868 61 0x177c (start 0)
shrincs_block load1 := pathRun {} Images.verifyImage 0x1868 61 0x177c (start 1)
shrincs_block load2 := pathRun {} Images.verifyImage 0x1868 61 0x177c (start 2)
shrincs_block load3 := pathRun {} Images.verifyImage 0x1868 61 0x177c (start 3)
shrincs_block load4 := pathRun {} Images.verifyImage 0x1868 61 0x177c (start 4)
end ShrincsGolfCandidate.Sparse2928.VerifyForestRows
