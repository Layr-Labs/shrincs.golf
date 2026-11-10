import ShrincsGolfCandidate.ShrincsSha2
import ShrincsGolfCandidate.ShrincsBytes

/-!
# Functional compact-key adapter

This adapter takes a public seed as a protocol parameter shared by key generation,
signing and verification. The stored public key is the 16-byte root; the 32-byte
secret key stores SK.seed followed by SK.prf. It does not derive a public seed from
secret data or silently discard a per-key public seed.

Signing recomputes the root from the secret key, so it needs no untrusted cache.
The signature remains 5776 bytes. The witness is the signature itself.

This is a functional SHA2 adapter, not a ShrincsGolf.Submission. Fixing a public seed
requires a security argument for that setting. SHA2 computation here is not
charged through the contest oracle; neither compression nor machine-cost bounds
are asserted by the correctness theorem.
-/

namespace ShrincsGolfCandidate.ShrincsCompact


abbrev Signature := ShrincsGolf.Bytes 5776

def secretSeed (secret : ShrincsGolf.SecretKey) : ShrincsSha2.Node :=
  ShrincsBytes.unpack (secret.extractLsb' 0 128)

def randomizerSeed (secret : ShrincsGolf.SecretKey) : ShrincsSha2.Node :=
  ShrincsBytes.unpack (secret.extractLsb' 128 128)

def zeroRandomizer : ShrincsSha2.Node := Vector.replicate 16 0

def signatureWire : ShrincsSha2.Signature ≃ Signature :=
  (SLHDSA.signatureCodec ShrincsSha2.validated ShrincsSha2.atomicCodec).equiv.trans (ShrincsBytes.equiv 5776)

def referenceKeys (publicSeed : ShrincsSha2.Node) (secret : ShrincsGolf.SecretKey) :
    ShrincsSha2.PublicKey × ShrincsSha2.SecretKey :=
  ShrincsSha2.keygen (secretSeed secret) (randomizerSeed secret) publicSeed

def keygen (publicSeed : ShrincsSha2.Node) (secret : ShrincsGolf.SecretKey) : ShrincsGolf.PublicKey :=
  ShrincsBytes.pack (referenceKeys publicSeed secret).1.pkRoot

def sign (publicSeed : ShrincsSha2.Node) (secret : ShrincsGolf.SecretKey)
    (message : ShrincsGolf.Message) : Signature :=
  signatureWire (ShrincsSha2.sign (ShrincsBytes.unpack message).toList
    (referenceKeys publicSeed secret).2 zeroRandomizer)

def publicKey (publicSeed : ShrincsSha2.Node) (root : ShrincsGolf.PublicKey) : ShrincsSha2.PublicKey :=
  ⟨publicSeed, ShrincsBytes.unpack root⟩

def verify (publicSeed : ShrincsSha2.Node) (message : ShrincsGolf.Message)
    (root : ShrincsGolf.PublicKey) (signature : Signature) : Bool :=
  ShrincsSha2.verify (ShrincsBytes.unpack message).toList (signatureWire.symm signature)
    (publicKey publicSeed root)

/-- The witness carries exactly the signature. Expansion performs no hashing. -/
def expand (signature : Signature) : Signature := signature

theorem referenceKeys_publicSeed (publicSeed : ShrincsSha2.Node) (secret : ShrincsGolf.SecretKey) :
    (referenceKeys publicSeed secret).1.pkSeed = publicSeed := by
  simp only [referenceKeys, ShrincsSha2.keygen, SLHDSA.GeneralScheme.keygenInternal,
    SLHDSA.GeneralScheme.keygenInternalM, simulateQ_bind, simulateQ_pure]
  rfl

theorem publicKey_keygen (publicSeed : ShrincsSha2.Node) (secret : ShrincsGolf.SecretKey) :
    publicKey publicSeed (keygen publicSeed secret) =
      (referenceKeys publicSeed secret).1 := by
  change ⟨publicSeed, ShrincsBytes.unpack
    (ShrincsBytes.pack (referenceKeys publicSeed secret).1.pkRoot)⟩ =
      (referenceKeys publicSeed secret).1
  erw [ShrincsBytes.unpack_pack]
  have hseed := referenceKeys_publicSeed publicSeed secret
  generalize (referenceKeys publicSeed secret).1 = pk at *
  cases pk
  cases hseed
  rfl

theorem verify_sign (publicSeed : ShrincsSha2.Node) (secret : ShrincsGolf.SecretKey)
    (message : ShrincsGolf.Message) :
    verify publicSeed message (keygen publicSeed secret)
      (sign publicSeed secret message) = true := by
  unfold verify sign
  rw [Equiv.symm_apply_apply, publicKey_keygen]
  exact ShrincsSha2.verify_sign (ShrincsBytes.unpack message).toList
    (secretSeed secret) (randomizerSeed secret) publicSeed zeroRandomizer

theorem verify_expand_sign (publicSeed : ShrincsSha2.Node) (secret : ShrincsGolf.SecretKey)
    (message : ShrincsGolf.Message) :
    verify publicSeed message (keygen publicSeed secret)
      (expand (sign publicSeed secret message)) = true :=
  verify_sign publicSeed secret message

end ShrincsGolfCandidate.ShrincsCompact

#print axioms ShrincsGolfCandidate.ShrincsCompact.verify_sign
