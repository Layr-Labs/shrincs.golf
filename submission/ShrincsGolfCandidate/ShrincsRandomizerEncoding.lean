import ShrincsGolfCandidate.ShrincsRawEncoding
import ShrincsGolfCandidate.ShrincsSecretSampling

/-!
# Exact raw requests for the hidden message-randomizer key

Candidate 1 uses a fixed zero optional randomizer and 32-byte messages. Its
keyed message-PRF requests therefore embed one 128-bit key and one message
injectively. The decoder below is proof-only and accepts exactly this image;
malformed requests and differently padded requests do not acquire aliases.

The single-query bound is for a fresh uniform key independent of that query.
It is not yet a claim about the key after the real signing transcript.
-/

namespace ShrincsGolfCandidate.ShrincsRandomizerEncoding

open ShrincsGolf OracleComp OracleSpec
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1024

def request (key : BitVec 128) (message : Message) : Query :=
  ShrincsRawOracle.request (.prfmsg (ShrincsBytes.unpack key)
    ShrincsCompact.zeroRandomizer (ShrincsBytes.unpack message).toList)

theorem request_injective {key key' : BitVec 128} {message message' : Message}
    (h : request key message = request key' message') :
    key = key' ∧ message = message' := by
  obtain ⟨hk, _, hm⟩ := ShrincsRawEncoding.prfmsg_injective h
  constructor
  · simpa only [ShrincsBytes.pack_unpack] using congrArg ShrincsBytes.pack hk
  · have hm' := Vector.toList_inj.mp hm
    simpa only [ShrincsBytes.pack_unpack] using congrArg ShrincsBytes.pack hm'

/-- Proof-only partial inverse of the exact Candidate 1 PRF-message frame. -/
noncomputable def decode (key : BitVec 128) (q : Query) : Option Message := by
  classical
  exact if h : ∃ message, request key message = q then some (Classical.choose h) else none

theorem decode_some_iff (key : BitVec 128) (q : Query) (message : Message) :
    decode key q = some message ↔ request key message = q := by
  classical
  unfold decode
  split
  · rename_i h
    have hc := Classical.choose_spec h
    constructor
    · intro he
      exact (Option.some.inj he) ▸ hc
    · intro he
      congr 1
      exact (request_injective (hc.trans he.symm)).2
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    exact fun he => h ⟨message, he⟩

@[simp] theorem decode_request (key : BitVec 128) (message : Message) :
    decode key (request key message) = some message :=
  (decode_some_iff _ _ _).2 rfl

theorem decode_none_iff (key : BitVec 128) (q : Query) :
    decode key q = none ↔ ¬ ∃ message, request key message = q := by
  classical
  unfold decode
  split <;> simp_all

/-- A raw request cannot guess two different message-randomizer keys. -/
theorem unique_key {key key' : BitVec 128} {q : Query} {message message' : Message}
    (h : decode key q = some message) (h' : decode key' q = some message') :
    key = key' :=
  (request_injective ((decode_some_iff _ _ _).1 h |>.trans
    ((decode_some_iff _ _ _).1 h').symm)).1

/-- Exact singleton guessing bound for a request fixed independently of the
uniform key. The request may be any legal raw-oracle input. -/
theorem uniform_key_guess (q : Query) :
    Pr[fun key : BitVec 128 => ∃ message, request key message = q |
      ($ᵗ BitVec 128)] ≤ ((2 : ENNReal) ^ (128 : Nat))⁻¹ := by
  classical
  by_cases h : ∃ key message, request key message = q
  · obtain ⟨key, message, he⟩ := h
    have hp : (fun candidate : BitVec 128 => ∃ msg, request candidate msg = q) =
        (fun candidate => candidate = key) := by
      funext candidate
      apply propext
      constructor
      · rintro ⟨msg, hm⟩
        exact (request_injective (hm.trans he.symm)).1
      · rintro rfl
        exact ⟨message, he⟩
    rw [hp]
    rw [probEvent_eq_eq_probOutput]
    norm_num [probOutput_uniformSample]
  · have hp : (fun candidate : BitVec 128 => ∃ msg, request candidate msg = q) =
        (fun _ => False) := by
      funext candidate
      apply propext
      exact ⟨fun hm => h ⟨candidate, hm⟩, False.elim⟩
    rw [hp]
    simp

attribute [local irreducible] request decode

/-- The proof interface distinguishes public raw calls from internal keyed
PRF-message calls, while returning all 256 bits in either case. -/
abbrev Input := Query ⊕ Message

def wire (key : BitVec 128) : Input → Query
  | .inl q => q
  | .inr message => request key message

/-- Merge exactly those public raw requests that name this hidden keyed
request. This makes repeated internal and external requests share a cache. -/
noncomputable def canonicalize (key : BitVec 128) : Input → Input
  | .inl q => match decode key q with
    | none => .inl q
    | some message => .inr message
  | .inr message => .inr message

theorem wire_alias (key : BitVec 128) (input : Input) :
    wire key (canonicalize key input) = wire key input := by
  cases input with
  | inl q =>
      change wire key (match decode key q with
        | none => .inl q | some message => .inr message) = q
      cases h : decode key q with
      | none => rfl
      | some message => exact (decode_some_iff _ _ _).1 h
  | inr message => rfl

theorem canonicalize_raw_of_decode (key : BitVec 128) (q : Query) (message : Message)
    (h : decode key q = some message) :
    canonicalize key (.inl q) = .inr message := by
  change (match decode key q with
    | none => .inl q | some msg => .inr msg) = (.inr message : Input)
  rw [h]

theorem alias_request (key : BitVec 128) (message : Message) :
    canonicalize key (.inl (request key message)) = .inr message :=
  canonicalize_raw_of_decode key _ message (decode_request key message)

/-- Canonical cache keys agree exactly when the underlying raw requests do. -/
theorem canonicalize_eq_iff (key : BitVec 128) (left right : Input) :
    canonicalize key left = canonicalize key right ↔ wire key left = wire key right := by
  constructor
  · intro h
    simpa only [wire_alias] using congrArg (wire key) h
  · intro h
    cases left with
    | inl q =>
        cases right with
        | inl q' => exact congrArg (fun q => canonicalize key (.inl q)) h
        | inr message =>
            change q = request key message at h
            subst q
            exact alias_request _ _
    | inr message =>
        cases right with
        | inl q =>
            change request key message = q at h
            subst q
            exact (alias_request _ _).symm
        | inr message' =>
            change request key message = request key message' at h
            exact congrArg Sum.inr (request_injective h).2

noncomputable def guessesKey (key : BitVec 128) : Input → Bool := by
  classical
  exact fun
    | .inl q => decide (∃ message, request key message = q)
    | .inr _ => false

theorem canonicalize_of_no_guess (key : BitVec 128) (input : Input)
    (h : guessesKey key input = false) : canonicalize key input = input := by
  classical
  cases input with
  | inl q =>
      change decide (∃ message, request key message = q) = false at h
      have hn : ¬ ∃ message, request key message = q := of_decide_eq_false h
      change (match decode key q with
        | none => .inl q | some message => .inr message) = (.inl q : Input)
      rw [(decode_none_iff _ _).2 hn]
  | inr message => rfl

end ShrincsGolfCandidate.ShrincsRandomizerEncoding

#print axioms ShrincsGolfCandidate.ShrincsRandomizerEncoding.request_injective
#print axioms ShrincsGolfCandidate.ShrincsRandomizerEncoding.decode_some_iff
#print axioms ShrincsGolfCandidate.ShrincsRandomizerEncoding.uniform_key_guess
#print axioms ShrincsGolfCandidate.ShrincsRandomizerEncoding.wire_alias
#print axioms ShrincsGolfCandidate.ShrincsRandomizerEncoding.canonicalize_eq_iff
