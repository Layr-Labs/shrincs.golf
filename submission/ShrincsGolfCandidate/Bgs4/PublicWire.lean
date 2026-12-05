import ShrincsGolfCandidate.Bgs4.SchemeCodec

/-!
# Transmitted signature format (`2,897 B`)

The programs work on the wire format of `SchemeCodec` (`Bytes S_BYTES`, `2,899 B`). With the counter
radices `htWireRadix` the `SMALL` value is below `2^1171`. The fifteen zero bits `[1171, 1186)`
carry the Merkle bits `[23176, 23191)`, and the fixed zero pad bit `23191` is omitted.

* `widen w`: the wire a transmitted signature stands for.
* `compact s`: the transmitted form of a wire.
-/

namespace ShrincsGolfCandidate.Bgs4.PublicWire

open ShrincsGolf
open ShrincsGolfCandidate.Bgs4

/-- First bit of the hole in `SMALL`. -/
def HOLE : Nat := 1171
/-- First bit of the last wire byte. -/
def TAIL : Nat := 23176

/-- The wire of a transmitted signature: bits `[HOLE, HOLE + 15)` move to the last byte and are zeroed. -/
def widen (w : Bytes PUB_BYTES) : Bytes S_BYTES :=
  (0#1 ++ (w.extractLsb' 1171 15 ++ (w.extractLsb' 1186 21990 ++ ((0#15) ++ w.extractLsb' 0 1171)))).cast (by decide)

/-- The transmitted form of a wire: the last byte moves into bits `[HOLE, HOLE + 15)`. -/
def compact (s : Bytes S_BYTES) : Bytes PUB_BYTES :=
  (s.extractLsb' 1186 21990 ++ (s.extractLsb' 23176 15 ++ s.extractLsb' 0 1171)).cast (by decide)

/-- A wire whose hole is zero. -/
def Normalized (s : Bytes S_BYTES) : Prop := s.extractLsb' 1171 15 = 0 ∧ s.getLsbD 23191 = false

theorem widen_getLsbD (w : Bytes PUB_BYTES) (i : Nat) :
    (widen w).getLsbD i =
      if i < 1171 then w.getLsbD i
      else if i < 1186 then false
      else if i < 23176 then w.getLsbD i
      else if i < 23191 then w.getLsbD (i - 23176 + 1171)
      else false := by
  unfold widen
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero]
  by_cases h1 : i < 1171
  · have a : i < 23176 := by omega
    have b : i < 1186 := by omega
    simp only [show i < 23191 by omega, h1, a, b, if_true, decide_true, Bool.true_and, Nat.zero_add]
  · by_cases h2 : i < 1186
    · have a : i < 23176 := by omega
      simp only [show i < 23191 by omega, h1, h2, a, if_true, if_false]
    · by_cases h3 : i < 23176
      · have c : i - 1186 < 21990 := by omega
        have e : 1186 + (i - 1186) = i := by omega
        simp only [show i < 23191 by omega, h1, h2, h3, if_true, if_false, c, e, decide_true, Bool.true_and]
      · by_cases h4 : i < 23191
        · have c : i - 23176 < 15 := by omega
          have e : 1171 + (i - 23176) = i - 23176 + 1171 := by omega
          simp only [h1, h2, h3, h4, if_true, if_false, c, e, decide_true, Bool.true_and]
        · have c : ¬ (i - 23176 < 15) := by omega
          simp only [h1, h2, h3, h4, if_false, c, decide_false, Bool.false_and]

theorem compact_getLsbD (s : Bytes S_BYTES) (i : Nat) :
    (compact s).getLsbD i =
      if i < 1171 then s.getLsbD i
      else if i < 1186 then s.getLsbD (i - 1171 + 23176)
      else if i < 23176 then s.getLsbD i
      else false := by
  unfold compact
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h1 : i < 1171
  · have b : i < 1186 := by omega
    simp only [h1, b, if_true, decide_true, Bool.true_and, Nat.zero_add]
  · by_cases h2 : i < 1186
    · have c : i - 1171 < 15 := by omega
      have e : 23176 + (i - 1171) = i - 1171 + 23176 := by omega
      simp only [h1, h2, if_true, if_false, c, e, decide_true, Bool.true_and]
    · by_cases h3 : i < 23176
      · have c : i - 1186 < 21990 := by omega
        have e : 1186 + (i - 1186) = i := by omega
        simp only [h1, h2, h3, if_true, if_false, c, e, decide_true, Bool.true_and]
      · have c : ¬ (i - 1186 < 21990) := by omega
        simp only [h1, h2, h3, if_false, c, decide_false, Bool.false_and]

theorem compact_widen (w : Bytes PUB_BYTES) : compact (widen w) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi' : i < 23176 := by simpa [PUB_BYTES] using hi
  rw [compact_getLsbD]
  by_cases h1 : i < 1171
  · rw [if_pos h1, widen_getLsbD, if_pos h1]
  · by_cases h2 : i < 1186
    · rw [if_neg h1, if_pos h2, widen_getLsbD, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega)]
      congr 1; omega
    · rw [if_neg h1, if_neg h2, if_pos hi', widen_getLsbD, if_neg h1, if_neg h2, if_pos hi']

theorem widen_normalized (w : Bytes PUB_BYTES) : Normalized (widen w) := by
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_extractLsb', widen_getLsbD]
    simp only [hi, decide_true, Bool.true_and]
    rw [if_neg (by omega), if_pos (by omega)]
    simp
  · simp [widen_getLsbD]

theorem widen_compact (s : Bytes S_BYTES) (hs : Normalized s) : widen (compact s) = s := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi' : i < 23192 := by simpa [S_BYTES] using hi
  rw [widen_getLsbD]
  by_cases h1 : i < 1171
  · rw [if_pos h1, compact_getLsbD, if_pos h1]
  · by_cases h2 : i < 1186
    · rw [if_neg h1, if_pos h2]
      have bit := congrArg (fun v : BitVec 15 => v.getLsbD (i - 1171)) hs.1
      simp only [BitVec.getLsbD_extractLsb', show i - 1171 < 15 by omega, decide_true, Bool.true_and,
        show 1171 + (i - 1171) = i by omega] at bit
      rw [bit]
      simp
    · by_cases h3 : i < 23176
      · rw [if_neg h1, if_neg h2, if_pos h3, compact_getLsbD, if_neg h1, if_neg h2, if_pos h3]
      · by_cases h4 : i < 23191
        · rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4, compact_getLsbD, if_neg (by omega), if_pos (by omega)]
          congr 1; omega
        · have he : i = 23191 := by omega
          subst i
          simpa using hs.2.symm

theorem widen_injective : Function.Injective widen := by
  intro a b h
  have := congrArg compact h
  rwa [compact_widen, compact_widen] at this

end ShrincsGolfCandidate.Bgs4.PublicWire
