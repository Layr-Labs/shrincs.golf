import ShrincsGolfCandidate.ShrincsPrivateRequests
import ShrincsGolfCandidate.ShrincsMachine

/-! Exact split interface for both private PRF families. The full 256-bit secret
selects both hidden halves; each public raw query can guess only one half. -/
namespace ShrincsGolfCandidate.ShrincsPrivateEncoding
open ShrincsGolf OracleComp OracleSpec
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384

abbrev PrivateInput := ShrincsPrivateRequests.Input

def request (key : SecretKey) (input : PrivateInput) : Query :=
  ShrincsPrivateRequests.request ShrincsMachine.publicSeed key input

theorem request_injective {key : SecretKey} {message message' : PrivateInput}
    (h : request key message = request key message') : message = message' :=
  ShrincsPrivateRequests.request_injective ShrincsMachine.publicSeed key h

/-- Proof-only partial inverse of the exact Candidate 1 private-PRF frame. -/
noncomputable def decode (key : SecretKey) (q : Query) : Option PrivateInput := by
  classical
  exact if h : ∃ message, request key message = q then some (Classical.choose h) else none

theorem decode_some_iff (key : SecretKey) (q : Query) (message : PrivateInput) :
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
      exact request_injective (hc.trans he.symm)
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    exact fun he => h ⟨message, he⟩

@[simp] theorem decode_request (key : SecretKey) (message : PrivateInput) :
    decode key (request key message) = some message :=
  (decode_some_iff _ _ _).2 rfl

theorem decode_none_iff (key : SecretKey) (q : Query) :
    decode key q = none ↔ ¬ ∃ message, request key message = q := by
  classical
  unfold decode
  split <;> simp_all

theorem uniform_key_guess (q : Query) :
    Pr[fun key : SecretKey => ∃ input, request key input = q | ($ᵗ SecretKey)] ≤
      ((2 : ENNReal) ^ (128 : Nat))⁻¹ :=
  ShrincsPrivateRequests.uniform_key_guess ShrincsMachine.publicSeed q

attribute [local irreducible] request decode

/-- The proof interface distinguishes public raw calls from internal keyed
private-PRF calls, while returning all 256 bits in either case. -/
abbrev Input := Query ⊕ PrivateInput

def wire (key : SecretKey) : Input → Query
  | .inl q => q
  | .inr message => request key message

/-- Merge exactly those public raw requests that name this hidden keyed
request. This makes repeated internal and external requests share a cache. -/
noncomputable def canonicalize (key : SecretKey) : Input → Input
  | .inl q => match decode key q with
    | none => .inl q
    | some message => .inr message
  | .inr message => .inr message

theorem wire_alias (key : SecretKey) (input : Input) :
    wire key (canonicalize key input) = wire key input := by
  cases input with
  | inl q =>
      change wire key (match decode key q with
        | none => .inl q | some message => .inr message) = q
      cases h : decode key q with
      | none => rfl
      | some message => exact (decode_some_iff _ _ _).1 h
  | inr message => rfl

theorem canonicalize_raw_of_decode (key : SecretKey) (q : Query) (message : PrivateInput)
    (h : decode key q = some message) :
    canonicalize key (.inl q) = .inr message := by
  change (match decode key q with
    | none => .inl q | some msg => .inr msg) = (.inr message : Input)
  rw [h]

theorem alias_request (key : SecretKey) (message : PrivateInput) :
    canonicalize key (.inl (request key message)) = .inr message :=
  canonicalize_raw_of_decode key _ message (decode_request key message)

/-- Canonical cache keys agree exactly when the underlying raw requests do. -/
theorem canonicalize_eq_iff (key : SecretKey) (left right : Input) :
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
            exact congrArg Sum.inr (request_injective h)

noncomputable def guessesKey (key : SecretKey) : Input → Bool := by
  classical
  exact fun
    | .inl q => decide (∃ message, request key message = q)
    | .inr _ => false

theorem canonicalize_of_no_guess (key : SecretKey) (input : Input)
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

end ShrincsGolfCandidate.ShrincsPrivateEncoding
#print axioms ShrincsGolfCandidate.ShrincsPrivateEncoding.uniform_key_guess
#print axioms ShrincsGolfCandidate.ShrincsPrivateEncoding.canonicalize_eq_iff
