import ShrincsGolfCandidate.BigRung.GroupedCertificateCore
import ShrincsGolfCandidate.BigRung.GroupedKeygen
import ShrincsGolfCandidate.BigRung.GroupedSignFacts

namespace ShrincsGolfCandidate.BigRung.GroupedCertificate
open ShrincsGolf

theorem of_verifier (v : VerifierFacts) : Certificate submission 661400 :=
  certificate_of_traces (fun p => match p with
    | .keygen => keygenFacts
    | .sign => signFacts
    | .verify => v.toProgramFacts) v.cycles

end ShrincsGolfCandidate.BigRung.GroupedCertificate
