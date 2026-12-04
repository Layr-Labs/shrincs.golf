/-
GAME stream, hop H2 of `big/HOPS.md` (the secret key), file 1 of 3: the private inputs.

By the specification (`big/SPEC.md` section 3) the secret key is used in three classes of oracle inputs
only: OSEED and FSEED (one block, key at bytes 16-47) and RAND (two blocks, key at bytes 8-39).

* `PrivateInput`: such a call with the key left out: the address of an OSEED call, the address of an FSEED
  call, or the message of a RAND call. `request sk x` is its oracle input under the key `sk`, through the
  constructors of `Spec/Framing` (`oseedQuery`, `fseedQuery`, `randQuery`).
* `parsePrivate q = some (sk, x)` exactly when `request sk x = q` (`parsePrivate_eq_some_iff`). Hence
  `request` is injective in the pair (key, private input): `request_injective` (in the private input, for
  a fixed key), `oseed_ne_fseed`, `oseed_ne_rand`, `fseed_ne_rand` (the three families are pairwise
  different, whatever the keys), and an oracle input names at most one key, `keyOf` (`keyOf_eq_some_iff`),
  which sits at the byte offsets of the specification (`keyOf_bytes`).
* `uniform_key_guess`: for every fixed oracle input `q`, a uniform key has a private input whose request
  is `q` with probability at most `2^-256` (exactly `2^-256` when `q` is a request:
  `uniform_key_guess_request`). `key_rate`: the same charged by class, `keyRate q = 2^-256` if `classOf q`
  is OSEED, FSEED or RAND, and `0` otherwise.
* The split interface `Input = Query ⊕ PrivateInput` (a public call, or a private call named without the
  key): `wire` (the oracle input a call stands for), `decode`, `canonicalize` (a public call that names a
  private input is sent to that private input), `guessesKey` (the event of hop H2: a public call that names
  a private input), with `decode_some_iff`, `wire_alias`, `alias_request`, `canonicalize_eq_iff`,
  `canonicalize_of_no_guess`.

`parsePrivate`, `keyOf`, `decode`, `canonicalize` and `guessesKey` are computable: they read the parsers of
`Spec/Parse`, nothing is defined by choice (sample values are checked by `decide` at the end of the file).

What is NOT in this file, nor in `Sec/PrivateCoupling` and `Sec/PrivateRate`: the instantiation in the
security game, that is, the scheme's programs written over the split interface with the signer's
secret-key calls marked as private inputs, and the flag carried through the later hops.

No module of the reference certificate is imported. The statements follow its `ShrincsPrivateRequests` and
`ShrincsPrivateEncoding` (two 128-bit key halves in two families there; one 256-bit key in three classes
and the rate `2^-256` here).
-/
import ShrincsGolfCandidate.BigRung.Spec.Parse
import VCVio.OracleComp.Constructions.SampleableType

namespace ShrincsGolfCandidate.BigRung.Sec.PrivateEncoding

open ShrincsGolf OracleComp OracleSpec ENNReal
open ShrincsGolfCandidate.BigRung.Spec
  (LAYERS CallClass classOf oseedQuery fseedQuery randQuery parseOseed parseFseed parseRand)

set_option backward.isDefEq.respectTransparency false

/-! ### Private inputs and their requests -/

/-- A secret-key call of the scheme with the key left out (`big/SPEC.md` section 3). The address fields
are not range-restricted: there are more private inputs than the scheme uses. -/
inductive PrivateInput where
  /-- OSEED: the start of chain `c` of one-time key `q` of layer `i`. -/
  | oseed (i : Fin LAYERS) (q : BitVec 40) (c : BitVec 8)
  /-- FSEED: the start of chain `c` of group `g` of child `gc` of instance `idx`. -/
  | fseed (idx : BitVec 40) (gc : BitVec 12) (g : BitVec 4) (c : BitVec 8)
  /-- RAND: the randomizer of the message `msg`. -/
  | rand (msg : Message)
  deriving DecidableEq

/-- The class of the oracle input of a private input. -/
def PrivateInput.callClass : PrivateInput → CallClass
  | .oseed .. => .oseed
  | .fseed .. => .fseed
  | .rand .. => .rand

/-- The oracle input of the private input `x` under the key `sk`. -/
def request (sk : SecretKey) : PrivateInput → Query
  | .oseed i q c => oseedQuery i q c sk
  | .fseed idx gc g c => fseedQuery idx gc g c sk
  | .rand msg => randQuery sk msg

/-- The request of a private input has the class of the private input, whatever the key. -/
theorem classOf_request (sk : SecretKey) (x : PrivateInput) :
    classOf (request sk x) = some x.callClass := by
  cases x
  · exact Spec.classOf_oseed ..
  · exact Spec.classOf_fseed ..
  · exact Spec.classOf_rand ..

/-- The key and the private input that an oracle input names, read by the parser of its class; `none` for
an input of another class and for an input its class's parser rejects. -/
def parsePrivate (q : Query) : Option (SecretKey × PrivateInput) :=
  match classOf q with
  | some .oseed => (parseOseed q).map fun f => (f.2.2.2, .oseed f.1 f.2.1 f.2.2.1)
  | some .fseed => (parseFseed q).map fun f => (f.2.2.2.2, .fseed f.1 f.2.1 f.2.2.1 f.2.2.2.1)
  | some .rand => (parseRand q).map fun f => (f.1, .rand f.2)
  | _ => none

/-- A request parses back to its key and its private input. -/
theorem parsePrivate_request (sk : SecretKey) (x : PrivateInput) :
    parsePrivate (request sk x) = some (sk, x) := by
  cases x with
  | oseed i q c =>
    simp only [parsePrivate, request, Spec.classOf_oseed, Spec.parseOseed_encode, Option.map_some]
  | fseed idx gc g c =>
    simp only [parsePrivate, request, Spec.classOf_fseed, Spec.parseFseed_encode, Option.map_some]
  | rand msg =>
    simp only [parsePrivate, request, Spec.classOf_rand, Spec.parseRand_encode, Option.map_some]

/-- A parse is the input's own key and private input. -/
theorem parsePrivate_sound {q : Query} {sk : SecretKey} {x : PrivateInput}
    (h : parsePrivate q = some (sk, x)) : request sk x = q := by
  unfold parsePrivate at h
  split at h
  · obtain ⟨f, hf, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact (Spec.parseOseed_sound hf).symm
  · obtain ⟨f, hf, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact (Spec.parseFseed_sound hf).symm
  · obtain ⟨f, hf, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact (Spec.parseRand_sound hf).symm
  · cases h

/-- `parsePrivate` returns `some (sk, x)` exactly on the request of `x` under `sk`. -/
theorem parsePrivate_eq_some_iff (q : Query) (sk : SecretKey) (x : PrivateInput) :
    parsePrivate q = some (sk, x) ↔ request sk x = q :=
  ⟨parsePrivate_sound, fun h => h ▸ parsePrivate_request sk x⟩

/-- Two requests are equal only for the same key and the same private input. -/
theorem request_eq_iff (sk sk' : SecretKey) (x x' : PrivateInput) :
    request sk x = request sk' x' ↔ sk = sk' ∧ x = x' := by
  constructor
  · intro h
    have h2 := parsePrivate_request sk' x'
    rw [← h, parsePrivate_request] at h2
    simpa using h2
  · rintro ⟨rfl, rfl⟩
    rfl

/-- For a fixed key, different private inputs have different requests. -/
theorem request_injective (sk : SecretKey) : Function.Injective (request sk) :=
  fun x x' h => ((request_eq_iff sk sk x x').mp h).2

/-- An OSEED input is never an FSEED input, whatever the keys and the addresses. -/
theorem oseed_ne_fseed (i : Fin LAYERS) (q : BitVec 40) (c : BitVec 8) (sk : SecretKey)
    (idx : BitVec 40) (gc : BitVec 12) (g : BitVec 4) (c' : BitVec 8) (sk' : SecretKey) :
    oseedQuery i q c sk ≠ fseedQuery idx gc g c' sk' := fun h => by
  have := (request_eq_iff sk sk' (.oseed i q c) (.fseed idx gc g c')).mp h
  cases this.2

/-- An OSEED input is never a RAND input, whatever the keys, the address and the message. -/
theorem oseed_ne_rand (i : Fin LAYERS) (q : BitVec 40) (c : BitVec 8) (sk sk' : SecretKey)
    (msg : Message) : oseedQuery i q c sk ≠ randQuery sk' msg := fun h => by
  have := (request_eq_iff sk sk' (.oseed i q c) (.rand msg)).mp h
  cases this.2

/-- An FSEED input is never a RAND input, whatever the keys, the address and the message. -/
theorem fseed_ne_rand (idx : BitVec 40) (gc : BitVec 12) (g : BitVec 4) (c : BitVec 8)
    (sk sk' : SecretKey) (msg : Message) : fseedQuery idx gc g c sk ≠ randQuery sk' msg := fun h => by
  have := (request_eq_iff sk sk' (.fseed idx gc g c) (.rand msg)).mp h
  cases this.2

/-! ### The key field of an oracle input -/

/-- The key that an oracle input names: the key field of an input that the parser of one of the three
secret classes accepts; `none` for every other input. -/
def keyOf (q : Query) : Option SecretKey := (parsePrivate q).map Prod.fst

/-- The request of a private input under `sk` names the key `sk`. -/
theorem keyOf_request {sk : SecretKey} {x : PrivateInput} {q : Query} (h : request sk x = q) :
    keyOf q = some sk := by
  rw [← h, keyOf, parsePrivate_request]
  rfl

/-- An oracle input names the key `sk` exactly when it is the request of some private input under `sk`.
In particular at most one key has a private input whose request is `q`. -/
theorem keyOf_eq_some_iff (q : Query) (sk : SecretKey) :
    keyOf q = some sk ↔ ∃ x, request sk x = q := by
  constructor
  · intro h
    obtain ⟨⟨k, x⟩, hp, hk⟩ := Option.map_eq_some_iff.mp h
    cases hk
    exact ⟨x, parsePrivate_sound hp⟩
  · rintro ⟨x, h⟩
    exact keyOf_request h

/-- An oracle input that names a key is of class OSEED, FSEED or RAND. -/
theorem classOf_of_keyOf {q : Query} {sk : SecretKey} (h : keyOf q = some sk) :
    classOf q = some .oseed ∨ classOf q = some .fseed ∨ classOf q = some .rand := by
  obtain ⟨x, rfl⟩ := (keyOf_eq_some_iff q sk).mp h
  rw [classOf_request]
  cases x <;> simp [PrivateInput.callClass]

/-- The key field sits where `big/SPEC.md` section 3 puts it: bytes 16-47 of an OSEED or FSEED input,
bytes 8-39 of a RAND input. -/
theorem keyOf_bytes {q : Query} {sk : SecretKey} (h : keyOf q = some sk) :
    ((classOf q = some .oseed ∨ classOf q = some .fseed) ∧ q.2.extractLsb' 128 256 = sk) ∨
      (classOf q = some .rand ∧ q.2.extractLsb' 64 256 = sk) := by
  obtain ⟨x, rfl⟩ := (keyOf_eq_some_iff q sk).mp h
  cases x with
  | oseed i a c =>
    exact Or.inl ⟨Or.inl (Spec.classOf_oseed ..),
      (Spec.oseed_fields (i := i) (q := a) (c := c) (sk := sk)).2.2.2.2⟩
  | fseed idx gc g c =>
    exact Or.inl ⟨Or.inr (Spec.classOf_fseed ..),
      (Spec.fseed_fields (idx := idx) (gc := gc) (u := g) (c := c) (sk := sk)).2.2.2.2.2⟩
  | rand msg =>
    exact Or.inr ⟨Spec.classOf_rand .., (Spec.rand_fields (sk := sk) (msg := msg)).2.1⟩

/-! ### The key guess -/

/-- **One call, one key.** For every fixed oracle input `q`, the probability over a uniform key that `q`
is the request of some private input under that key is at most `2^-256`: at most one key matches. -/
theorem uniform_key_guess (q : Query) :
    Pr[fun sk : SecretKey => ∃ x, request sk x = q | ($ᵗ SecretKey)] ≤ ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
  cases h : keyOf q with
  | none =>
    have hn : (fun sk : SecretKey => ∃ x, request sk x = q) = fun _ => False := by
      funext sk
      refine propext ⟨fun hx => ?_, False.elim⟩
      rw [(keyOf_eq_some_iff q sk).mpr hx] at h
      cases h
    rw [hn]
    simp
  | some k =>
    calc Pr[fun sk : SecretKey => ∃ x, request sk x = q | ($ᵗ SecretKey)]
        ≤ Pr[fun sk : SecretKey => sk = k | ($ᵗ SecretKey)] := by
          apply probEvent_mono''
          intro sk hx
          rw [(keyOf_eq_some_iff q sk).mpr hx] at h
          exact Option.some.inj h
      _ = ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
          rw [probEvent_eq_eq_probOutput, probOutput_uniformSample, Fintype.card_bitVec]
          norm_num

/-- The bound of `uniform_key_guess` is attained on requests: the request of a private input under the
key `k` is the request of a private input under a uniform key with probability exactly `2^-256`. -/
theorem uniform_key_guess_request (k : SecretKey) (x₀ : PrivateInput) :
    Pr[fun sk : SecretKey => ∃ x, request sk x = request k x₀ | ($ᵗ SecretKey)] =
      ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
  have he : (fun sk : SecretKey => ∃ x, request sk x = request k x₀) = fun sk => sk = k := by
    funext sk
    exact propext ⟨fun ⟨x, hx⟩ => ((request_eq_iff sk k x x₀).mp hx).1, fun h => ⟨x₀, by rw [h]⟩⟩
  rw [he, probEvent_eq_eq_probOutput, probOutput_uniformSample, Fintype.card_bitVec]
  norm_num

/-- The key-guess rate of a class: `2^-256` for the three secret classes, nothing for the others. -/
noncomputable def classKeyRate : CallClass → ℝ≥0∞
  | .oseed | .fseed | .rand => ((2 : ℝ≥0∞) ^ 256)⁻¹
  | _ => 0

/-- The key-guess rate of a call: `2^-256` if its class is OSEED, FSEED or RAND, and `0` otherwise (the
other eleven classes and the inputs of no class). -/
noncomputable def keyRate (q : Query) : ℝ≥0∞ :=
  match classOf q with
  | some c => classKeyRate c
  | none => 0

/-- `keyRate` in one line: `2^-256` on the three secret classes, `0` elsewhere. -/
theorem keyRate_eq (q : Query) :
    keyRate q =
      if classOf q = some .oseed ∨ classOf q = some .fseed ∨ classOf q = some .rand then
        ((2 : ℝ≥0∞) ^ 256)⁻¹ else 0 := by
  unfold keyRate
  cases classOf q with
  | none => simp
  | some c => cases c <;> simp [classKeyRate]

/-- No call is charged more than `2^-256` for the key. -/
theorem keyRate_le (q : Query) : keyRate q ≤ ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
  unfold keyRate
  cases classOf q with
  | none => exact bot_le
  | some c => cases c <;> simp [classKeyRate]

/-- The request of a private input is charged exactly `2^-256`. -/
theorem keyRate_request (sk : SecretKey) (x : PrivateInput) :
    keyRate (request sk x) = ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
  unfold keyRate
  rw [classOf_request]
  cases x <;> rfl

/-- **The key rate.** For every fixed oracle input `q`, the probability over a uniform key that `q` is the
request of some private input under that key is at most `keyRate q`. -/
theorem key_rate (q : Query) :
    Pr[fun sk : SecretKey => ∃ x, request sk x = q | ($ᵗ SecretKey)] ≤ keyRate q := by
  by_cases h : ∃ sk x, request sk x = q
  · obtain ⟨sk, x, rfl⟩ := h
    rw [keyRate_request]
    exact uniform_key_guess _
  · have hn : (fun sk : SecretKey => ∃ x, request sk x = q) = fun _ => False := by
      funext sk
      exact propext ⟨fun ⟨x, hx⟩ => h ⟨sk, x, hx⟩, False.elim⟩
    rw [hn]
    simp

/-! ### The split interface -/

/-- The private input that the oracle input `q` names under the key `sk`, if any. -/
def decode (sk : SecretKey) (q : Query) : Option PrivateInput :=
  match parsePrivate q with
  | some (k, x) => if k = sk then some x else none
  | none => none

/-- `decode sk q` is `some x` exactly when `q` is the request of `x` under `sk`. -/
theorem decode_some_iff (sk : SecretKey) (q : Query) (x : PrivateInput) :
    decode sk q = some x ↔ request sk x = q := by
  unfold decode
  constructor
  · intro h
    split at h
    · rename_i k y hp
      split_ifs at h with hk
      cases h
      subst hk
      exact parsePrivate_sound hp
    · cases h
  · rintro rfl
    rw [parsePrivate_request]
    simp

@[simp] theorem decode_request (sk : SecretKey) (x : PrivateInput) :
    decode sk (request sk x) = some x :=
  (decode_some_iff _ _ _).2 rfl

/-- `decode sk q` is `none` exactly when `q` is the request of no private input under `sk`. -/
theorem decode_none_iff (sk : SecretKey) (q : Query) :
    decode sk q = none ↔ ¬ ∃ x, request sk x = q := by
  constructor
  · rintro h ⟨x, hx⟩
    rw [(decode_some_iff sk q x).mpr hx] at h
    cases h
  · intro h
    cases hd : decode sk q with
    | none => rfl
    | some x => exact absurd ⟨x, (decode_some_iff sk q x).mp hd⟩ h

/-- A call of the split interface: a public call with its full oracle input (`inl`), or a private call
named without the key (`inr`). Either returns all 256 answer bits. -/
abbrev Input := Query ⊕ PrivateInput

/-- The oracle input a call of the split interface stands for under the key `sk`. -/
def wire (sk : SecretKey) : Input → Query
  | .inl q => q
  | .inr x => request sk x

/-- Send a public call that names a private input of `sk` to that private input; every other call stays.
Under the shared oracle, calls with the same canonical form share one answer. -/
def canonicalize (sk : SecretKey) : Input → Input
  | .inl q => match decode sk q with
    | none => .inl q
    | some x => .inr x
  | .inr x => .inr x

/-- The canonical form stands for the same oracle input. -/
theorem wire_alias (sk : SecretKey) (input : Input) :
    wire sk (canonicalize sk input) = wire sk input := by
  cases input with
  | inl q =>
    simp only [canonicalize]
    cases h : decode sk q with
    | none => rfl
    | some x => exact (decode_some_iff _ _ _).1 h
  | inr x => rfl

theorem canonicalize_raw_of_decode (sk : SecretKey) (q : Query) (x : PrivateInput)
    (h : decode sk q = some x) : canonicalize sk (.inl q) = .inr x := by
  simp only [canonicalize, h]

/-- The public call on the request of `x` is sent to the private input `x`. -/
theorem alias_request (sk : SecretKey) (x : PrivateInput) :
    canonicalize sk (.inl (request sk x)) = .inr x :=
  canonicalize_raw_of_decode sk _ x (decode_request sk x)

/-- Two calls have the same canonical form exactly when they stand for the same oracle input. -/
theorem canonicalize_eq_iff (sk : SecretKey) (left right : Input) :
    canonicalize sk left = canonicalize sk right ↔ wire sk left = wire sk right := by
  constructor
  · intro h
    simpa only [wire_alias] using congrArg (wire sk) h
  · intro h
    cases left with
    | inl q =>
      cases right with
      | inl q' => exact congrArg (fun q => canonicalize sk (.inl q)) h
      | inr x =>
        change q = request sk x at h
        subst q
        exact alias_request _ _
    | inr x =>
      cases right with
      | inl q =>
        change request sk x = q at h
        subst q
        exact (alias_request _ _).symm
      | inr x' =>
        change request sk x = request sk x' at h
        exact congrArg Sum.inr (request_injective sk h)

/-- The event of hop H2: a public call that names a private input of `sk`. Private calls never raise
it. -/
def guessesKey (sk : SecretKey) : Input → Bool
  | .inl q => (decode sk q).isSome
  | .inr _ => false

/-- A public call guesses the key `sk` exactly when it is the request of a private input under `sk`. -/
theorem guessesKey_inl (sk : SecretKey) (q : Query) :
    guessesKey sk (.inl q) = true ↔ ∃ x, request sk x = q := by
  simp only [guessesKey, Option.isSome_iff_exists, decode_some_iff]

/-- A public call guesses the key `sk` exactly when the key it names is `sk`. -/
theorem guessesKey_inl_iff_keyOf (sk : SecretKey) (q : Query) :
    guessesKey sk (.inl q) = true ↔ keyOf q = some sk :=
  (guessesKey_inl sk q).trans (keyOf_eq_some_iff q sk).symm

@[simp] theorem guessesKey_inr (sk : SecretKey) (x : PrivateInput) :
    guessesKey sk (.inr x) = false := rfl

/-- A public call that is charged nothing for the key (its class is none of OSEED, FSEED, RAND) guesses
no key. -/
theorem guessesKey_eq_false_of_keyRate {q : Query} (h : keyRate q = 0) (sk : SecretKey) :
    guessesKey sk (.inl q) = false := by
  cases hg : guessesKey sk (.inl q) with
  | false => rfl
  | true =>
    obtain ⟨x, rfl⟩ := (guessesKey_inl sk q).mp hg
    rw [keyRate_request] at h
    simp at h

/-- A call that does not guess the key is its own canonical form. -/
theorem canonicalize_of_no_guess (sk : SecretKey) (input : Input)
    (h : guessesKey sk input = false) : canonicalize sk input = input := by
  cases input with
  | inl q =>
    have hn : decode sk q = none := by
      cases hd : decode sk q with
      | none => rfl
      | some x => simp [guessesKey, hd] at h
    simp only [canonicalize, hn]
  | inr x => rfl

/-! ### Checks on sample values, by `decide`

The key is found in the honest inputs of the three classes; an OSTEP input, an OSEED-tagged input with a
nonzero padding byte (byte 9), a one-block input with the RAND tag and a two-block input with the OSEED
tag name no key; a request names no private input under another key. -/

section Checks

set_option exponentiation.threshold 1024

example : keyOf (oseedQuery 2 0x123456789A 7 0xBEEF) = some 0xBEEF := by decide
example : keyOf (fseedQuery 0xABCDE 0x7FF 6 2 0x55) = some 0x55 := by decide
example : keyOf (randQuery 0xAA 0xBB) = some 0xAA := by decide
example : keyOf (Spec.ostepQuery 1 9 4 30 0) = none := by decide
example : keyOf (Spec.oneBlock (1#512 ||| (1#512 <<< 72))) = none := by decide
example : keyOf (Spec.oneBlock 13#512) = none := by decide
example : keyOf (Spec.twoBlocks 1#1024) = none := by decide
example : decode 0xAA (randQuery 0xAA 0xBB) = some (.rand 0xBB) := by decide
example : decode 0xAB (randQuery 0xAA 0xBB) = none := by decide
example : canonicalize 0xAA (.inl (randQuery 0xAA 0xBB)) = .inr (.rand 0xBB) := by decide
example : canonicalize 0xAB (.inl (randQuery 0xAA 0xBB)) = .inl (randQuery 0xAA 0xBB) := by decide
example : guessesKey 0xBEEF (.inl (oseedQuery 2 0x123456789A 7 0xBEEF)) = true := by decide
example : guessesKey 0xBEEE (.inl (oseedQuery 2 0x123456789A 7 0xBEEF)) = false := by decide

end Checks

end ShrincsGolfCandidate.BigRung.Sec.PrivateEncoding

#print axioms ShrincsGolfCandidate.BigRung.Sec.PrivateEncoding.request_injective
#print axioms ShrincsGolfCandidate.BigRung.Sec.PrivateEncoding.parsePrivate_eq_some_iff
#print axioms ShrincsGolfCandidate.BigRung.Sec.PrivateEncoding.keyOf_eq_some_iff
#print axioms ShrincsGolfCandidate.BigRung.Sec.PrivateEncoding.keyOf_bytes
#print axioms ShrincsGolfCandidate.BigRung.Sec.PrivateEncoding.uniform_key_guess
#print axioms ShrincsGolfCandidate.BigRung.Sec.PrivateEncoding.uniform_key_guess_request
#print axioms ShrincsGolfCandidate.BigRung.Sec.PrivateEncoding.key_rate
#print axioms ShrincsGolfCandidate.BigRung.Sec.PrivateEncoding.decode_some_iff
#print axioms ShrincsGolfCandidate.BigRung.Sec.PrivateEncoding.canonicalize_eq_iff
#print axioms ShrincsGolfCandidate.BigRung.Sec.PrivateEncoding.canonicalize_of_no_guess
