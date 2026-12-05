import ShrincsGolf

/-!
R2a parameters for the 2920-byte signature.

The public key stays `ShrincsGolf.PublicKey`, which is 16 bytes: the raw low 128 bits of the
layer-3 root. It is not a field of the signature.

WOTS codewords are read as two u64 words. The splits that fit are 10+10, 11+11, and 11+12.
The image uses the two-word quotient form with a power-of-two radix, which is that same split
with the last high digit derived:

* layers 0 and 2: 10 low digits, 9 stored high digits, radix 8
* layer 1: 11 low digits, 10 stored high digits, radix 16
* layer 3: 11 low digits, 11 stored high digits, radix 64

`38^12 < 2^64`, so 12+11 is also a legal u64 split. The recorded image choice is 11+12.
-/

namespace ShrincsGolfCandidate.R2a.Params

def S : Nat := 2920

abbrev streamBits : Nat := 8 * S

theorem streamBits_eq : streamBits = 23360 := by decide

/-- Contract public key. Sixteen bytes, not thirty-two. -/
theorem publicKey_bytes : ShrincsGolf.PublicKey = BitVec (8 * 16) := rfl

def chainLoBits : Nat := 126

def merkleLoBits : Nat := 125

def digitBase : Nat := 5

def groupDigits : Nat := 27

def groupBits : Nat := 63

def tailDigits : Nat := 19

def tailBits : Nat := 45

/-- Width of the FTS field: the 17 salt bits hashed in the counter position (no search counter is sent). -/
def ftsBits : Nat := 17

def delta : Nat := 182018

def htN : Fin 4 → Nat
  | ⟨0, _⟩ => 512
  | ⟨1, _⟩ => 1024
  | ⟨2, _⟩ => 512
  | ⟨3, _⟩ => 448

def height : Fin 4 → Nat
  | ⟨0, _⟩ => 9
  | ⟨1, _⟩ => 10
  | ⟨2, _⟩ => 9
  | ⟨3, _⟩ => 9

def chainLen : Fin 4 → Nat
  | ⟨0, _⟩ => 20
  | ⟨1, _⟩ => 22
  | ⟨2, _⟩ => 20
  | ⟨3, _⟩ => 23

def baseW : Fin 4 → Nat
  | ⟨0, _⟩ => 65
  | ⟨1, _⟩ => 43
  | ⟨2, _⟩ => 65
  | ⟨3, _⟩ => 38

def targetSum : Fin 4 → Nat
  | ⟨0, _⟩ => 746
  | ⟨1, _⟩ => 513
  | ⟨2, _⟩ => 746
  | ⟨3, _⟩ => 498

/-- Payload bits carried in the low part of `auth[l][0]` and omitted from the wire. -/
def payloadBits : Fin 4 → Nat
  | ⟨0, _⟩ => 12
  | ⟨1, _⟩ => 13
  | ⟨2, _⟩ => 12
  | ⟨3, _⟩ => 11

def auth0Width (l : Fin 4) : Nat := merkleLoBits - payloadBits l

def ctrBits : Fin 4 → Nat
  | ⟨0, _⟩ => 23
  | ⟨1, _⟩ => 23
  | ⟨2, _⟩ => 23
  | ⟨3, _⟩ => 22

theorem auth0Width_values :
    auth0Width ⟨0, by decide⟩ = 113 ∧ auth0Width ⟨1, by decide⟩ = 112 ∧
    auth0Width ⟨2, by decide⟩ = 113 ∧ auth0Width ⟨3, by decide⟩ = 114 := by
  decide

theorem payload_sum : payloadBits ⟨0, by decide⟩ + payloadBits ⟨1, by decide⟩ +
    payloadBits ⟨2, by decide⟩ + payloadBits ⟨3, by decide⟩ = 48 := by decide

/-- Low digits stored in the first digest word, before the quotient. -/
def wotsNLo : Fin 4 → Nat
  | ⟨0, _⟩ => 10
  | ⟨1, _⟩ => 11
  | ⟨2, _⟩ => 10
  | ⟨3, _⟩ => 11

/-- High digits stored in the second digest word. One further digit is derived from the sum. -/
def wotsNHiStored : Fin 4 → Nat
  | ⟨0, _⟩ => 9
  | ⟨1, _⟩ => 10
  | ⟨2, _⟩ => 9
  | ⟨3, _⟩ => 11

def wotsRadix : Fin 4 → Nat
  | ⟨0, _⟩ => 8
  | ⟨1, _⟩ => 16
  | ⟨2, _⟩ => 8
  | ⟨3, _⟩ => 64

theorem wotsSplit_lengths (l : Fin 4) :
    wotsNLo l + wotsNHiStored l + 1 = chainLen l := by
  fin_cases l <;> decide

theorem u64_halves :
    baseW ⟨0, by decide⟩ ^ 10 < 2 ^ 64 ∧
    baseW ⟨1, by decide⟩ ^ 11 < 2 ^ 64 ∧
    baseW ⟨3, by decide⟩ ^ 11 < 2 ^ 64 ∧
    baseW ⟨3, by decide⟩ ^ 12 < 2 ^ 64 := by
  decide

theorem u64_halves_tight :
    2 ^ 64 ≤ baseW ⟨0, by decide⟩ ^ 11 ∧
    2 ^ 64 ≤ baseW ⟨1, by decide⟩ ^ 12 ∧
    2 ^ 64 ≤ baseW ⟨3, by decide⟩ ^ 13 := by
  decide

/-- `floor(2^64 / w^nLo)` against the quotient radix. -/
theorem lo_bin_capacity :
    2 ^ 64 / 65 ^ 10 = 13 ∧ 8 ≤ 13 ∧
    2 ^ 64 / 43 ^ 11 = 19 ∧ 16 ≤ 19 ∧
    2 ^ 64 / 38 ^ 11 = 77 ∧ 64 ≤ 77 := by
  decide

/-- `floor(5 * 2^61 / w^(nHi-1))` against `(2^P - 1) / R`. -/
theorem hi_bin_capacity :
    5 * 2 ^ 61 / 65 ^ 9 = 556 ∧ 511 < 556 ∧
    5 * 2 ^ 61 / 43 ^ 10 = 533 ∧ 511 < 533 ∧
    5 * 2 ^ 61 / 38 ^ 11 = 48 ∧ 31 < 48 := by
  decide

theorem payload_over_radix :
    (2 ^ 12 - 1) / 8 = 511 ∧ (2 ^ 13 - 1) / 16 = 511 ∧
    (2 ^ 11 - 1) / 64 = 31 := by
  decide

end ShrincsGolfCandidate.R2a.Params
