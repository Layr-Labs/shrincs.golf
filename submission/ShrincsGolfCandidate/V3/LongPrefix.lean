import ShrincsGolfCandidate.V3.LongSpec

namespace ShrincsGolfCandidate.V3.Spec

open ShrincsGolf Requests

theorem prefixWords (s : Sig) :
    (encodeSigLong s).extractLsb' 0 23296 =
      packWords 364 (sigWord s) := by
  unfold encodeSigLong sigPayload CounterWire.writeLong
  repeat rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
  exact BitVec.extractLsb'_eq_self

end ShrincsGolfCandidate.V3.Spec
