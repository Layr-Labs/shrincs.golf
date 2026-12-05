import ShrincsGolfCandidate.R2a.CarryFacts
import ShrincsGolfCandidate.R2a.Images

/-!
# R2a public wire, as the security chain sees it

The frozen-v3 R2a wire is a canonical stream of `S = 2921` bytes: binary fields plus base-5 digit
limbs. A wire whose limbs are not canonical is rejected by the verifier before any hash call. The
security chain only needs the codec facts below. The integration supplies the instance (the
frozen-v3 codec on `Spec.Sig`); every theorem of the chain is uniform in it.
-/

namespace ShrincsGolfCandidate.R2a.Spec

open ShrincsGolf

abbrev Short := Bytes Images.SIG_BYTES

class WireCodec where
  /-- Every base-5 limb in range and the pad bit clear. -/
  canonical : Short → Bool
  decodeSig : Short → Sig
  encodeSig : Sig → Short
  /-- A canonical wire is the encoding of its decoding. -/
  encode_decode : ∀ w, canonical w = true → encodeSig (decodeSig w) = w
  /-- The carried low bits of `auth 0` are not on the wire; decoding clears them. -/
  decode_cleared : ∀ w, CarryCleared (decodeSig w)

export WireCodec (canonical decodeSig encodeSig)

variable [WireCodec]

/-- The verifier on the public wire: reject a non-canonical wire, else verify its decoding. -/
def verifyWireF (h : Hash) (msg : Message) (pk : PublicKey) (sig : Short) : Bool :=
  canonical sig && v3VerifyStructF h msg pk (decodeSig sig)

/-- Raw hash calls of the wire verifier (none on a rejected wire). -/
def verifyWireCallsF (h : Hash) (msg : Message) (sig : Short) : Nat :=
  if canonical sig then verifyCallsF h msg (decodeSig sig) else 0

theorem verifyWireF_true {h : Hash} {msg : Message} {pk : PublicKey} {sig : Short}
    (accept : verifyWireF h msg pk sig = true) :
    canonical sig = true ∧ v3VerifyStructF h msg pk (decodeSig sig) = true := by
  simpa only [verifyWireF, Bool.and_eq_true] using accept

theorem verifyWireCallsF_of_canonical {h : Hash} {msg : Message} {sig : Short}
    (can : canonical sig = true) : verifyWireCallsF h msg sig = verifyCallsF h msg (decodeSig sig) := by
  simp only [verifyWireCallsF, can, if_true]

end ShrincsGolfCandidate.R2a.Spec
