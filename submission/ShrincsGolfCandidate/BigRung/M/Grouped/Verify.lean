import ShrincsGolfCandidate.BigRung.M.Grouped.VerifyOf
import ShrincsGolfCandidate.BigRung.M.Grouped.Loader
import ShrincsGolfCandidate.BigRung.M.Grouped.VLayer
import ShrincsGolfCandidate.BigRung.M.Ver.VTreeCaller

namespace ShrincsGolfCandidate.BigRung.M.Grouped.Verify
open ShrincsGolf

theorem facts : GroupedCertificate.VerifierFacts :=
  VerifyOf.facts_of_machine Ver.Blocks.Verify.start rfl rfl Ver.VTREE.verifyTreeCall load_grouped
    (fun H => vlayer_tree H)

end ShrincsGolfCandidate.BigRung.M.Grouped.Verify
#print axioms ShrincsGolfCandidate.BigRung.M.Grouped.Verify.facts
