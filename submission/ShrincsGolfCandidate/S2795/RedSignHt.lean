import ShrincsGolfCandidate.S2795.RedSignSent
import ShrincsGolfCandidate.S2795.RedHtMain
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Red
open ShrincsGolf OracleComp ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
def CWords.ctrs (W : CWords) : Ctrs := fun w => ((W w).map Prod.fst).getD 0
end ShrincsGolfCandidate.S2795.Red
