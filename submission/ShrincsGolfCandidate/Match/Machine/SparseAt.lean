import ShrincsGolfCandidate.Match.Machine.ImgSign
import ShrincsGolfCandidate.Match.Machine.TreeLeafLay
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine.SparseAt
open ShrincsGolfCandidate.S2795.Machine.Img
def addr (lf c k : Nat) := 0xde0000 + 224 * (22 * lf + c) + 32 * k
set_option maxRecDepth 8000
end ShrincsGolfCandidate.S2769.Machine.SparseAt
