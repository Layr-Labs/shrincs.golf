import ShrincsGolfCandidate.Caps2833.WireDecodeQuotientMath
import ShrincsGolfCandidate.Caps2833.WireDecodeQuotaSimplexField1
import ShrincsGolfCandidate.Caps2833.WireQuotaJoin

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.WireCodec
open F5Caps2833.Wire.RV

/-- All four quotient loads, four bucket divisions and the complete simplex counter extraction. -/
theorem quota : WireQuota.Run 2956 :=
  WireQuotaJoin.run 774 1855 WireDecodeQuotients.run WireQuotaSimplex.run1855

/-- Every input wire, every initial state satisfying the caller contract, and both routing flags. -/
theorem decode_wire_spec : DecodeSpec := WireFront.decode_spec_of_quota 2956 (by decide) quota
#print axioms quota
#print axioms decode_wire_spec
end ShrincsGolfCandidate.Caps2833.WireCodec
