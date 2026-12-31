import ShrincsGolfCandidate.S2795.RedHtMain
import ShrincsGolfCandidate.S2795.RedBillRep
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Red
open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832
variable {h : Hash} {v : CircuitVals} {sd : List GoodDigest} {sw : Words} {sc : Ctrs} {Q : Query → Prop}
inductive HonestCall (v : CircuitVals) (sd : List GoodDigest) (sw : Words) (sc : Ctrs) : Query → Prop
  | site (s : Site) (hd : ∀ u ∈ parents s, Disclosed sd sw u) : HonestCall v sd sw sc (canonicalQuery v s)
  | rep (s : Site) (i : Nat) (hi : i < siteExtra s) (hd : ∀ u ∈ parents s, Disclosed sd sw u) : HonestCall v sd sw sc (siteRepQuery s i (callAns v s i))
  | wots (w : WotsLeaf) (hs : (sw w).isSome) : HonestCall v sd sw sc (signedCall v sc w)
end ShrincsGolfCandidate.S2795.Red
