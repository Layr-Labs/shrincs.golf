/-
PLANNING SKELETON (ARCH stream). Never submitted. `sorry` is allowed in this directory only; this file
has none: what is not yet defined is `opaque`.

The functional scheme of `big/SPEC.md` at the level the certificate's top statements need:
* the oracle framing that the statements about retry loops mention (truncations, the RAND, MDIG and ODIG
  inputs of `big/SPEC.md` section 3, the digest fields of section 6, the layer decode of section 5.3);
* the family of retry searches of a secret key under one hash function: one message-digest search per
  message, one layer-digest search per one-time key (KT-1's shape, on the contract's `Query` domain);
* the three functional programs as `OracleComp HashSpec` computations (signatures only: the SPEC stream
  replaces each `opaque` by the definition that mirrors `big/ref/sbig/scheme.py`).
-/
import ShrincsGolf
import ShrincsGolfCandidate.BigRung.Skeleton.Params
import ShrincsGolfCandidate.BigRung.Spec.Program
import ShrincsGolfCandidate.BigRung.Spec.Digest

namespace ShrincsGolfCandidate.BigRung.Skeleton

open ShrincsGolf OracleComp OracleSpec

/-! ### Truncations, oracle inputs, digest fields, layer decode: SPEC-A's

INTEGRATION (l1/b-int): the skeleton's copies of `T128`, `T129`, `oneBlock`, `twoBlocks`, `randQuery`,
`mdigQuery`, `odigQuery` (`big/SPEC.md` 1, 3), the digest fields and `Admissible` (section 6) and the layer
decode `lowWord`, `highWord`, `layerDigit`, `LayerAccept` (section 5.3) were verbatim copies of SPEC-A's
(`Spec/Bits`, `Spec/Framing`, `Spec/Digest`, `Spec/LayerCodec`); they are now aliases of SPEC-A's constants
(`export`), so `Skeleton.X` and `Spec.X` are one constant. Statements unchanged. -/

export ShrincsGolfCandidate.BigRung.Spec (T128 T129 oneBlock twoBlocks oneBlock_injective randQuery mdigQuery
  odigQuery digestIndex digestGate digestChild digestRank Admissible lowWord highWord layerDigit LayerAccept)

/-! ### The retry searches of one secret key -/

/-- A one-time key: its layer and its index in the layer. -/
abbrev LayerKey : Type := (i : Fin LAYERS) × Fin (2 ^ keyBits i)

/-- One search: the message-digest search of a message, or the layer-digest search of a one-time key
(shared by every message whose path uses the key). -/
abbrev SearchId : Type := Message ⊕ LayerKey

/-- The cutoff of a search. -/
def cutoff : SearchId → ℕ
  | .inl _ => DIGEST_CUTOFF
  | .inr _ => LAYER_CUTOFF

/-- The acceptance test of a search. -/
def Accepts : SearchId → BitVec 256 → Prop
  | .inl _ => Admissible
  | .inr k => LayerAccept (layer k.1)

instance (s : SearchId) : DecidablePred (Accepts s) := fun a => by
  cases s <;> unfold Accepts <;> infer_instance

/-- The randomizer `R = T128(H(RAND input))` of a message. -/
def randomizer (hash : Hash) (sk : SecretKey) (msg : Message) : BitVec 128 :=
  T128 (hash (randQuery sk msg))

/-- The 16-byte message that a one-time key signs (`big/SPEC.md` 4.3): the few-time public key of instance
`q` for layer 0, the root of tree `q` of the layer below otherwise. A function of `(sk, H)` only, built
from calls of classes 1-4 and 6-12. SPEC stream: define it from the honest structure. -/
def layerMessage (hash : Hash) (sk : SecretKey) (key : LayerKey) : BitVec 128 :=
  _root_.ShrincsGolfCandidate.BigRung.Spec.layerMessageF hash sk key.1.val key.2.val

/-- The oracle input of try `ctr` of a search. The counter is injective in the input for
`ctr < 2^56` (digest) and `ctr < 2^64` (layer). -/
def searchInput (hash : Hash) (sk : SecretKey) : SearchId → ℕ → Query
  | .inl msg, ctr => mdigQuery (BitVec.ofNat 56 ctr) (randomizer hash sk msg) msg
  | .inr key, ctr =>
      odigQuery key.1 (BitVec.ofNat 40 key.2.val) (BitVec.ofNat 64 ctr) (layerMessage hash sk key)

/-- Try `ctr` of the search is accepted. -/
def TryAccepted (hash : Hash) (sk : SecretKey) (s : SearchId) (ctr : ℕ) : Prop :=
  ctr < cutoff s ∧ Accepts s (hash (searchInput hash sk s ctr))

/-- The search finds an accepted answer within its cutoff. -/
def SearchSucceeds (hash : Hash) (sk : SecretKey) (s : SearchId) : Prop :=
  ∃ ctr, TryAccepted hash sk s ctr

open Classical in
/-- The counter the signer accepts: the first accepted try. -/
noncomputable def acceptedCounter (hash : Hash) (sk : SecretKey) (s : SearchId) : Option ℕ :=
  if h : SearchSucceeds hash sk s then some (Nat.find h) else none

/-- Oracle calls of the search: the accepted counter plus one, or the cutoff when it fails. -/
noncomputable def tries (hash : Hash) (sk : SecretKey) (s : SearchId) : ℕ :=
  match acceptedCounter hash sk s with
  | some ctr => ctr + 1
  | none => cutoff s

theorem keyBits_add_offset (i : Fin LAYERS) : offset i + keyBits i = HYPERTREE_BITS := by
  revert i; decide

/-- The one-time key of layer `i` on the path of hypertree index `idx`: `q_i = idx div 2^(o_i)`. -/
def pathKey (idx : BitVec 39) (i : Fin LAYERS) : LayerKey :=
  ⟨i, ⟨idx.toNat / 2 ^ offset i, by
    apply Nat.div_lt_of_lt_mul
    rw [← pow_add, keyBits_add_offset]
    exact idx.isLt⟩⟩

/-- Search tries of one signing run, as the image performs them: the digest search, then, if it
succeeded, the layer search of each key on the path that the accepted digest selects. An upper bound for
runs that stop at a failed layer search. -/
noncomputable def signTries (hash : Hash) (sk : SecretKey) (msg : Message) : ℕ :=
  match acceptedCounter hash sk (.inl msg) with
  | none => DIGEST_CUTOFF
  | some ctr =>
      (ctr + 1) + ∑ i : Fin LAYERS,
        tries hash sk (.inr (pathKey (digestIndex (hash (searchInput hash sk (.inl msg) ctr))) i))

/-! ### The functional programs -/

/-- The declared sizes: `S = 3,312`. -/
def sizes : Sizes := ⟨SIGNATURE_BYTES⟩

namespace Spec

/-- `keygen(sk)` of `big/SPEC.md` section 7: the root of the top tree. No search, no failure. -/
def keygen (sk : SecretKey) : OracleComp HashSpec PublicKey :=
  _root_.ShrincsGolfCandidate.BigRung.Spec.keygenF sk

/-- `sign(sk, msg)` of `big/SPEC.md` section 8; `none` when a search reaches its cutoff. -/
def sign (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option (Bytes SIGNATURE_BYTES)) :=
  _root_.ShrincsGolfCandidate.BigRung.Spec.signF sk msg

/-- `verify(msg, pk, sig)` of `big/SPEC.md` section 10. -/
def verify (msg : Message) (pk : PublicKey) (sig : Bytes SIGNATURE_BYTES) :
    OracleComp HashSpec Bool := _root_.ShrincsGolfCandidate.BigRung.Spec.verifyF msg pk sig

/-- The three programs at the contract boundary (the shape of the reference's `ShrincsContract.program`):
`none` is failure or rejection. -/
def program : (p : Program) → Input sizes p → OracleComp HashSpec (Option (Output sizes p))
  | .keygen, sk => do return some (← keygen sk)
  | .sign, (sk, msg) => sign sk msg
  | .verify, (msg, pk, sig) => do
      let accepted ← verify msg pk sig
      return if accepted then some () else none

end Spec

/-- The honest experiment succeeds at the functional level, for one hash function. -/
def FunctionalSuccess (hash : Hash) (sk : SecretKey) (msg : Message) : Prop :=
  ∃ (pk : PublicKey) (sig : Bytes SIGNATURE_BYTES),
    evalWithAnswerFn hash (Spec.program .keygen sk) = some pk ∧
    evalWithAnswerFn hash (Spec.program .sign (sk, msg)) = some sig ∧
    evalWithAnswerFn hash (Spec.program .verify (msg, pk, sig)) = some ()

end ShrincsGolfCandidate.BigRung.Skeleton
