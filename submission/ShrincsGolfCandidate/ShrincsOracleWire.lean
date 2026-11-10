import ShrincsGolf

/-!
# Framing primitive requests for the competition oracle

Wire order: one domain byte, four little-endian payload-length bytes, payload,
then zero padding to a multiple of 64 bytes. The explicit length distinguishes
payloads that differ only in trailing zeros. The domain byte separates primitive
families. Injectivity is proved for payload lengths below 2^32 bytes.

This module defines and proves the byte-level boundary only. A complete adapter
must issue secret PRF and message-PRF requests through this same counted oracle,
as well as public hash requests. No whole-program compression bound is claimed.
-/

namespace ShrincsGolfCandidate.ShrincsOracleWire

def blocks (payloadBytes : Nat) : Nat := (payloadBytes + 68) / 64

theorem blocks_pos (n : Nat) : 0 < blocks n := by unfold blocks; omega

theorem enough_space (n : Nat) : n + 5 ≤ 64 * blocks n := by unfold blocks; omega

def encode {n : Nat} (domain : BitVec 8) (payload : ShrincsGolf.Bytes n) : ShrincsGolf.Query :=
  ⟨blocks n - 1,
    (payload ++ (BitVec.ofNat 32 n ++ domain)).setWidth (8 * (64 * (blocks n - 1 + 1)))⟩

def domainOf (q : ShrincsGolf.Query) : BitVec 8 := q.2.extractLsb' 0 8

def lengthOf (q : ShrincsGolf.Query) : Nat := (q.2.extractLsb' 8 32).toNat

def payloadOf (n : Nat) (q : ShrincsGolf.Query) : ShrincsGolf.Bytes n :=
  q.2.extractLsb' 40 (8 * n)

theorem encoded_blocks {n : Nat} (domain : BitVec 8) (payload : ShrincsGolf.Bytes n) :
    (encode domain payload).blocks = blocks n := by
  simp only [encode, ShrincsGolf.Query.blocks]
  have := blocks_pos n
  omega

@[simp] theorem domainOf_encode {n : Nat} (domain : BitVec 8) (payload : ShrincsGolf.Bytes n) :
    domainOf (encode domain payload) = domain := by
  unfold domainOf encode
  rw [BitVec.extractLsb'_setWidth_of_le (by have := blocks_pos n; omega)]
  rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
  exact BitVec.extractLsb'_append_eq_right

@[simp] theorem lengthOf_encode {n : Nat} (domain : BitVec 8) (payload : ShrincsGolf.Bytes n)
    (hn : n < 2 ^ 32) : lengthOf (encode domain payload) = n := by
  unfold lengthOf encode
  rw [BitVec.extractLsb'_setWidth_of_le (by have := blocks_pos n; omega)]
  rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
  rw [BitVec.extractLsb'_append_eq_left]
  exact Nat.mod_eq_of_lt hn

@[simp] theorem payloadOf_encode {n : Nat} (domain : BitVec 8) (payload : ShrincsGolf.Bytes n) :
    payloadOf n (encode domain payload) = payload := by
  dsimp only [payloadOf, encode]
  rw [BitVec.extractLsb'_setWidth_of_le (by
    have := blocks_pos n
    have := enough_space n
    omega)]
  exact BitVec.extractLsb'_append_eq_left

abbrev Input := (n : Nat) × (BitVec 8 × ShrincsGolf.Bytes n)

def encodeInput (input : Input) : ShrincsGolf.Query := encode input.2.1 input.2.2

/-- Different domain/payload/length triples cannot alias after framing and padding. -/
theorem encodeInput_injective_on (a b : Input) (ha : a.1 < 2 ^ 32) (hb : b.1 < 2 ^ 32)
    (h : encodeInput a = encodeInput b) : a = b := by
  rcases a with ⟨na, da, pa⟩
  rcases b with ⟨nb, db, pb⟩
  have hlen := congrArg lengthOf h
  simp only [encodeInput, lengthOf_encode _ _ ha, lengthOf_encode _ _ hb] at hlen
  cases hlen
  have hdom := congrArg domainOf h
  simp only [encodeInput, domainOf_encode] at hdom
  have hdata := congrArg (payloadOf na) h
  simp only [encodeInput, payloadOf_encode] at hdata
  cases hdom
  cases hdata
  rfl

theorem different_domains {n m : Nat} (a b : BitVec 8)
    (x : ShrincsGolf.Bytes n) (y : ShrincsGolf.Bytes m) (hne : a ≠ b) :
    encode a x ≠ encode b y := by
  intro h
  have hdom := congrArg domainOf h
  exact hne (by simpa using hdom)

/-- This is a real request to the contest oracle; its full framed length is charged. -/
def hash {n : Nat} (domain : BitVec 8) (payload : ShrincsGolf.Bytes n) :
    OracleComp ShrincsGolf.HashSpec (BitVec 256) :=
  query (spec := ShrincsGolf.HashSpec) (encode domain payload)

-- Boundary checks: crossing a block, including a trailing zero, and common payload widths.
example : blocks 0 = 1 ∧ blocks 59 = 1 ∧ blocks 60 = 2 := by decide
example : encode 0 (0 : ShrincsGolf.Bytes 0) ≠ encode 0 (0 : ShrincsGolf.Bytes 1) := by decide
example : blocks (22 + 16) = 1 ∧ blocks (22 + 32) = 1 ∧
    blocks (22 + 16 * 35) = 10 ∧ blocks (22 + 16 * 10) = 3 ∧ blocks 64 = 2 := by decide

end ShrincsGolfCandidate.ShrincsOracleWire

#print axioms ShrincsGolfCandidate.ShrincsOracleWire.encodeInput_injective_on
