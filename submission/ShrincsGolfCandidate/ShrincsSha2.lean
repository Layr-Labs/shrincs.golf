import ShrincsGolfCandidate.ShrincsReference
import ShrincsGolfCandidate.SlhDsa.GeneralScheme
import ShrincsGolfCandidate.SlhDsa.Codec
import ShrincsGolfCandidate.SlhDsa.Concrete.FIPS

/-!
# Executable SHA2 reference for report Candidate 1

This instantiates the pinned VCVio SLH-DSA construction, including FORS, all five
XMSS layers, SHA-256/HMAC/MGF1, and strict signature serialization. Provenance and
the import-only adaptations are recorded in `SlhDsa/Provenance.lean`.

The internal interface consumes the message bytes directly, without FIPS's
external context prefix. It retains the standard structured key sizes: a
32-byte public key and 64-byte expanded secret key. These are deliberately not
silently coerced to the contest's 16/32-byte interface.

The correctness theorems below concern these reference functions and codecs.
They do not prove the competition's random-oracle security statement, compression
ceilings, or RISC-V execution, and do not constitute a `ShrincsGolf.Certificate`.
-/

namespace ShrincsGolfCandidate.ShrincsSha2

open SLHDSA

def params : Params :=
  { n := 16, h := 45, d := 5, hp := 9, a := 13, k := 10, lgw := 4 }

theorem params_valid : params.Valid := by decide

def validated : ValidatedParams := ⟨params, params_valid⟩

theorem report_parameters :
    params.h = ShrincsReference.candidate1.height ∧
    params.d = ShrincsReference.candidate1.layers ∧
    params.k = ShrincsReference.candidate1.forsTrees ∧
    params.a = ShrincsReference.candidate1.forsHeight ∧
    params.w = ShrincsReference.wotsBase := by decide

theorem sizes :
    params.signatureBytes = 5776 ∧ params.publicKeyBytes = 32 ∧
    params.secretKeyBytes = 64 ∧ params.m = 24 ∧ params.len = 35 := by decide

def primitives : Primitives params := Concrete.sha2Primitives params

abbrev Node := Bytes 16
abbrev PublicKey := PublicKeyCore primitives.core
abbrev SecretKey := SecretKeyCore primitives.core
abbrev Signature := SignatureCore params primitives.core

instance : DecidableEq primitives.Y := inferInstanceAs (DecidableEq Node)

def atomicCodec : CoreWireCodec params primitives.core where
  pkSeed := WireCodec.bytes 16
  skSeed := WireCodec.bytes 16
  skPrf := WireCodec.bytes 16
  y := WireCodec.bytes 16
  y_toBytes _ := rfl

/-- Standard expanded key generation from three independent 16-byte seeds. -/
def keygen (skSeed skPrf pkSeed : Node) : PublicKey × SecretKey :=
  GeneralScheme.keygenInternal validated primitives skSeed skPrf pkSeed

/-- Randomized internal signing; callers explicitly supply the 16-byte randomizer input. -/
def sign (message : List Byte) (secret : SecretKey) (optRand : Node) : Signature :=
  GeneralScheme.signInternal validated primitives message secret optRand

def verify (message : List Byte) (signature : Signature) (pk : PublicKey) : Bool :=
  GeneralScheme.verifyInternal validated primitives message signature pk

def signatureBytes (signature : Signature) : List Byte :=
  encodeSignature validated atomicCodec signature

def parseSignature (raw : List Byte) : Except CodecError Signature :=
  decodeSignature validated atomicCodec raw

def publicKeyBytes (pk : PublicKey) : List Byte :=
  encodePublicKey atomicCodec pk

def parsePublicKey (raw : List Byte) : Except CodecError PublicKey :=
  decodePublicKey atomicCodec raw

private def verifyDecoded {α β : Type} (check : α → β → Bool)
    (signature : Except CodecError α) (pk : Except CodecError β) : Bool :=
  match signature, pk with
  | .ok sig, .ok key => check sig key
  | _, _ => false

/-- Byte-facing verification rejects malformed widths before cryptographic work. -/
def verifyBytes (message signature pk : List Byte) : Bool :=
  verifyDecoded (verify message) (parseSignature signature) (parsePublicKey pk)

theorem verify_sign (message : List Byte) (skSeed skPrf pkSeed optRand : Node) :
    verify message (sign message (keygen skSeed skPrf pkSeed).2 optRand)
      (keygen skSeed skPrf pkSeed).1 = true :=
  GeneralScheme.verifyInternal_signInternal validated primitives
    message skSeed skPrf pkSeed optRand

theorem parseSignature_signatureBytes (signature : Signature) :
    parseSignature (signatureBytes signature) = .ok signature :=
  decodeSignature_encode validated atomicCodec signature

theorem signatureBytes_length (signature : Signature) :
    (signatureBytes signature).length = 5776 :=
  WireCodec.encode_length _ _

theorem signatureBytes_injective : Function.Injective signatureBytes :=
  encodeSignature_injective validated atomicCodec

theorem parseSignature_rejects_width (raw : List Byte) (h : raw.length ≠ 5776) :
    parseSignature raw = .error (.invalidLength 5776 raw.length) :=
  WireCodec.decode_eq_error_of_length_ne _ _ h

theorem parsePublicKey_publicKeyBytes (pk : PublicKey) :
    parsePublicKey (publicKeyBytes pk) = .ok pk :=
  decodePublicKey_encode atomicCodec pk

theorem publicKeyBytes_length (pk : PublicKey) :
    (publicKeyBytes pk).length = 32 :=
  WireCodec.encode_length _ _

theorem verifyBytes_encodings (message : List Byte) (signature : Signature) (pk : PublicKey) :
    verifyBytes message (signatureBytes signature) (publicKeyBytes pk) =
      verify message signature pk :=
  congrArg₂ (verifyDecoded (verify message))
    (parseSignature_signatureBytes signature) (parsePublicKey_publicKeyBytes pk)

theorem verifyBytes_sign (message : List Byte) (skSeed skPrf pkSeed optRand : Node) :
    verifyBytes message
      (signatureBytes (sign message (keygen skSeed skPrf pkSeed).2 optRand))
      (publicKeyBytes (keygen skSeed skPrf pkSeed).1) = true :=
  (verifyBytes_encodings _ _ _).trans (verify_sign message skSeed skPrf pkSeed optRand)

theorem verifyBytes_rejects_signature_width
    (message signature pk : List Byte) (h : signature.length ≠ 5776) :
    verifyBytes message signature pk = false := by
  simp [verifyBytes, parseSignature_rejects_width signature h, verifyDecoded]

/-! Fixed wire offsets make cross-implementation fixtures reviewable. -/
theorem wire_layout :
    WireLayout.forsOffset params = 16 ∧
    WireLayout.forsTreeBytes params = 224 ∧
    WireLayout.hypertreeOffset params = 2256 ∧
    WireLayout.xmssBytes params = 704 ∧
    WireLayout.xmssAuthOffset params 4 8 + 16 = 5776 := by decide

end ShrincsGolfCandidate.ShrincsSha2

#print axioms ShrincsGolfCandidate.ShrincsSha2.verify_sign
#print axioms ShrincsGolfCandidate.ShrincsSha2.verifyBytes_sign
#print axioms ShrincsGolfCandidate.ShrincsSha2.signatureBytes_injective
#print axioms ShrincsGolfCandidate.ShrincsSha2.verifyBytes_rejects_signature_width
