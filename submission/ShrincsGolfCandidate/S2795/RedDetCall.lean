import ShrincsGolfCandidate.S2795.RedDetDef
import ShrincsGolfCandidate.S2795.RedSignPlant
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Red
open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
section
variable {w : Plant} {pa : PrfTab} {pm : MsgTab} {raw : CtrTab} (hpa : pa ∈ support (prfGiven w)) (base : Hash) (sd : List GoodDigest) (sw : Words)
include hpa
end
end ShrincsGolfCandidate.S2795.Red
