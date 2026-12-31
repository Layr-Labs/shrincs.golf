import ShrincsGolfCandidate.S2795.RedSignSent
import ShrincsGolfCandidate.S2795.RedOverLaw
import ShrincsGolfCandidate.S2795.RedBillSite
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Red
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.S2795.Security (cE)
open scoped ENNReal
def tabWords (t : HTab) : CWords := fun w => searchRaw w.l.val (t.raw w)
section
variable (sk : SecretKey) (t : HTab) (base : Hash)
noncomputable def plantRun (m : Message) : Option (Nat × GoodDigest × (Fin 4 → Nat × List Nat)) := signedAt (planted sk t base) t.vals sk m
end
section
variable {sd : List GoodDigest} {sw : Words} {t t' : HTab}
end
end ShrincsGolfCandidate.S2795.Red
