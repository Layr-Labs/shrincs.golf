/-
SPEC-B: key generation (`big/SPEC.md` 7): the root of the only tree of the top layer, every key of it
built from its chain starts to its ends, then the Merkle tree. No search, no failure.
-/
import ShrincsGolfCandidate.BigRung.Spec.Structure

namespace ShrincsGolfCandidate.BigRung.Spec

open ShrincsGolf OracleComp OracleSpec

/-- `keygen(sk)`: `pk = node_{d-1}(h_{d-1}, 0)`. -/
def keygen (G : Gen) (sk : SecretKey) : Prog (BitVec 128) := do
  let r ← otsTree (G.layer (G.d - 1)) sk (G.d - 1) 0 0 none
  pure r.1

end ShrincsGolfCandidate.BigRung.Spec
