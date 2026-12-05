import ShrincsGolfCandidate.Bgs4.SchemeCodec

/-!
# Transmitted signature format (`2,898 B`)

The programs work on the wire format of `SchemeCodec` (`Bytes S_BYTES`, `2,899 B`). With the counter
radices `htWireRadix` the `SMALL` mixed-radix value is below `2^1178`, so bits `[1178, 1186)` of every
encoded signature are zero. The transmitted signature drops those eight bits by storing the last wire byte
(bits `[23184, 23192)`: seven Merkle bits and the pad bit) in their place; every other bit keeps its position.

* `widen w`: the wire a transmitted signature stands for.
* `compact s`: the transmitted form of a wire.
-/

namespace ShrincsGolfCandidate.Bgs4.PublicWire

open ShrincsGolf
open ShrincsGolfCandidate.Bgs4

/-- First bit of the hole in `SMALL`. -/
def HOLE : Nat := 1178
/-- First bit of the last wire byte. -/
def TAIL : Nat := 23184

/-- The wire of a transmitted signature: bits `[HOLE, HOLE + 8)` move to the last byte and are zeroed. -/
def widen (w : Bytes PUB_BYTES) : Bytes S_BYTES :=
  (w.extractLsb' 1178 8 ++ (w.extractLsb' 1186 21998 ++ ((0#8) ++ w.extractLsb' 0 1178))).cast (by decide)

/-- The transmitted form of a wire: the last byte moves into bits `[HOLE, HOLE + 8)`. -/
def compact (s : Bytes S_BYTES) : Bytes PUB_BYTES :=
  (s.extractLsb' 1186 21998 ++ (s.extractLsb' 23184 8 ++ s.extractLsb' 0 1178)).cast (by decide)

/-- A wire whose hole is zero. -/
def Normalized (s : Bytes S_BYTES) : Prop := s.extractLsb' 1178 8 = 0

theorem widen_getLsbD (w : Bytes PUB_BYTES) (i : Nat) :
    (widen w).getLsbD i =
      if i < 1178 then w.getLsbD i
      else if i < 1186 then false
      else if i < 23184 then w.getLsbD i
      else if i < 23192 then w.getLsbD (i - 23184 + 1178)
      else false := by
  unfold widen
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero]
  by_cases h1 : i < 1178
  · have a : i < 23184 := by omega
    have b : i < 1186 := by omega
    simp only [h1, a, b, if_true, decide_true, Bool.true_and, Nat.zero_add]
  · by_cases h2 : i < 1186
    · have a : i < 23184 := by omega
      simp only [h1, h2, a, if_true, if_false]
    · by_cases h3 : i < 23184
      · have c : i - 1186 < 21998 := by omega
        have e : 1186 + (i - 1186) = i := by omega
        simp only [h1, h2, h3, if_true, if_false, c, e, decide_true, Bool.true_and]
      · by_cases h4 : i < 23192
        · have c : i - 23184 < 8 := by omega
          have e : 1178 + (i - 23184) = i - 23184 + 1178 := by omega
          simp only [h1, h2, h3, h4, if_true, if_false, c, e, decide_true, Bool.true_and]
        · have c : ¬ (i - 23184 < 8) := by omega
          simp only [h1, h2, h3, h4, if_false, c, decide_false, Bool.false_and]

theorem compact_getLsbD (s : Bytes S_BYTES) (i : Nat) :
    (compact s).getLsbD i =
      if i < 1178 then s.getLsbD i
      else if i < 1186 then s.getLsbD (i - 1178 + 23184)
      else if i < 23184 then s.getLsbD i
      else false := by
  unfold compact
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h1 : i < 1178
  · have b : i < 1186 := by omega
    simp only [h1, b, if_true, decide_true, Bool.true_and, Nat.zero_add]
  · by_cases h2 : i < 1186
    · have c : i - 1178 < 8 := by omega
      have e : 23184 + (i - 1178) = i - 1178 + 23184 := by omega
      simp only [h1, h2, if_true, if_false, c, e, decide_true, Bool.true_and]
    · by_cases h3 : i < 23184
      · have c : i - 1186 < 21998 := by omega
        have e : 1186 + (i - 1186) = i := by omega
        simp only [h1, h2, h3, if_true, if_false, c, e, decide_true, Bool.true_and]
      · have c : ¬ (i - 1186 < 21998) := by omega
        simp only [h1, h2, h3, if_false, c, decide_false, Bool.false_and]

theorem compact_widen (w : Bytes PUB_BYTES) : compact (widen w) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi' : i < 23184 := by simpa [PUB_BYTES] using hi
  rw [compact_getLsbD]
  by_cases h1 : i < 1178
  · rw [if_pos h1, widen_getLsbD, if_pos h1]
  · by_cases h2 : i < 1186
    · rw [if_neg h1, if_pos h2, widen_getLsbD, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega)]
      congr 1; omega
    · rw [if_neg h1, if_neg h2, if_pos hi', widen_getLsbD, if_neg h1, if_neg h2, if_pos hi']

theorem widen_normalized (w : Bytes PUB_BYTES) : Normalized (widen w) := by
  unfold Normalized
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', widen_getLsbD]
  simp only [hi, decide_true, Bool.true_and]
  rw [if_neg (by omega), if_pos (by omega)]
  simp

theorem widen_compact (s : Bytes S_BYTES) (hs : Normalized s) : widen (compact s) = s := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi' : i < 23192 := by simpa [S_BYTES] using hi
  rw [widen_getLsbD]
  by_cases h1 : i < 1178
  · rw [if_pos h1, compact_getLsbD, if_pos h1]
  · by_cases h2 : i < 1186
    · rw [if_neg h1, if_pos h2]
      have bit := congrArg (fun v : BitVec 8 => v.getLsbD (i - 1178)) hs
      simp only [BitVec.getLsbD_extractLsb', show i - 1178 < 8 by omega, decide_true, Bool.true_and,
        show 1178 + (i - 1178) = i by omega] at bit
      rw [bit]
      simp
    · by_cases h3 : i < 23184
      · rw [if_neg h1, if_neg h2, if_pos h3, compact_getLsbD, if_neg h1, if_neg h2, if_pos h3]
      · rw [if_neg h1, if_neg h2, if_neg h3, if_pos hi', compact_getLsbD, if_neg (by omega), if_pos (by omega)]
        congr 1; omega

theorem widen_injective : Function.Injective widen := by
  intro a b h
  have := congrArg compact h
  rwa [compact_widen, compact_widen] at this

end ShrincsGolfCandidate.Bgs4.PublicWire
