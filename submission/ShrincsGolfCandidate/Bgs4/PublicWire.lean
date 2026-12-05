import ShrincsGolfCandidate.Bgs4.SchemeCodec

/-!
# Transmitted signature format (`2,891 B`)

The programs work on the wire format of `SchemeCodec` (`Bytes S_BYTES`, `2,892 B`). When the `SMALL` value is
below `2^1176`, byte `147` of the wire (bits `[1176, 1184)`, the top byte of the last `SMALL` limb) is zero.
The transmitted signature stores the last wire byte (bits `[23112, 23120)`) there and omits it.

* `widen w`: the wire a transmitted signature stands for.
* `compact s`: the transmitted form of a wire.
-/

namespace ShrincsGolfCandidate.Bgs4.PublicWire

open ShrincsGolf
open ShrincsGolfCandidate.Bgs4

/-- First bit of the hole in `SMALL` (byte `147`). -/
def HOLE : Nat := 1176
/-- First bit of the last wire byte (byte `2889`). -/
def TAIL : Nat := 23112

/-- The wire of a transmitted signature: byte `147` moves to the last byte and is zeroed. -/
def widen (w : Bytes PUB_BYTES) : Bytes S_BYTES :=
  (w.extractLsb' 1176 8 ++ (w.extractLsb' 1184 21928 ++ ((0#8) ++ w.extractLsb' 0 1176))).cast (by decide)

/-- The transmitted form of a wire: the last byte moves into byte `147`. -/
def compact (s : Bytes S_BYTES) : Bytes PUB_BYTES :=
  (s.extractLsb' 1184 21928 ++ (s.extractLsb' 23112 8 ++ s.extractLsb' 0 1176)).cast (by decide)

/-- A wire whose hole (byte `147`) is zero. -/
def Normalized (s : Bytes S_BYTES) : Prop := s.extractLsb' 1176 8 = 0

theorem widen_getLsbD (w : Bytes PUB_BYTES) (i : Nat) :
    (widen w).getLsbD i =
      if i < 1176 then w.getLsbD i
      else if i < 1184 then false
      else if i < 23112 then w.getLsbD i
      else if i < 23120 then w.getLsbD (i - 23112 + 1176)
      else false := by
  unfold widen
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero]
  by_cases h1 : i < 1176
  · have a : i < 23112 := by omega
    have b : i < 1184 := by omega
    simp only [show i < 23120 by omega, h1, a, b, if_true, decide_true, Bool.true_and, Nat.zero_add]
  · by_cases h2 : i < 1184
    · have a : i < 23112 := by omega
      simp only [show i < 23120 by omega, h1, h2, a, if_true, if_false]
    · by_cases h3 : i < 23112
      · have c : i - 1184 < 21928 := by omega
        have e : 1184 + (i - 1184) = i := by omega
        simp only [show i < 23120 by omega, h1, h2, h3, if_true, if_false, c, e, decide_true, Bool.true_and]
      · by_cases h4 : i < 23120
        · have c : i - 23112 < 8 := by omega
          have e : 1176 + (i - 23112) = i - 23112 + 1176 := by omega
          simp only [h1, h2, h3, h4, if_true, if_false, c, e, decide_true, Bool.true_and]
        · have c : ¬ (i - 23112 < 8) := by omega
          simp only [h1, h2, h3, h4, if_false, c, decide_false, Bool.false_and]

theorem compact_getLsbD (s : Bytes S_BYTES) (i : Nat) :
    (compact s).getLsbD i =
      if i < 1176 then s.getLsbD i
      else if i < 1184 then s.getLsbD (i - 1176 + 23112)
      else if i < 23112 then s.getLsbD i
      else false := by
  unfold compact
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h1 : i < 1176
  · have b : i < 1184 := by omega
    simp only [h1, b, if_true, decide_true, Bool.true_and, Nat.zero_add]
  · by_cases h2 : i < 1184
    · have c : i - 1176 < 8 := by omega
      have e : 23112 + (i - 1176) = i - 1176 + 23112 := by omega
      simp only [h1, h2, if_true, if_false, c, e, decide_true, Bool.true_and]
    · by_cases h3 : i < 23112
      · have c : i - 1184 < 21928 := by omega
        have e : 1184 + (i - 1184) = i := by omega
        simp only [h1, h2, h3, if_true, if_false, c, e, decide_true, Bool.true_and]
      · have c : ¬ (i - 1184 < 21928) := by omega
        simp only [h1, h2, h3, if_false, c, decide_false, Bool.false_and]

theorem compact_widen (w : Bytes PUB_BYTES) : compact (widen w) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi' : i < 23112 := by simpa [PUB_BYTES] using hi
  rw [compact_getLsbD]
  by_cases h1 : i < 1176
  · rw [if_pos h1, widen_getLsbD, if_pos h1]
  · by_cases h2 : i < 1184
    · rw [if_neg h1, if_pos h2, widen_getLsbD, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega)]
      congr 1; omega
    · rw [if_neg h1, if_neg h2, if_pos hi', widen_getLsbD, if_neg h1, if_neg h2, if_pos hi']

theorem widen_normalized (w : Bytes PUB_BYTES) : Normalized (widen w) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', widen_getLsbD]
  simp only [hi, decide_true, Bool.true_and]
  rw [if_neg (by omega), if_pos (by omega)]
  simp

theorem widen_compact (s : Bytes S_BYTES) (hs : Normalized s) : widen (compact s) = s := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi' : i < 23120 := by simpa [S_BYTES] using hi
  rw [widen_getLsbD]
  by_cases h1 : i < 1176
  · rw [if_pos h1, compact_getLsbD, if_pos h1]
  · by_cases h2 : i < 1184
    · rw [if_neg h1, if_pos h2]
      have bit := congrArg (fun v : BitVec 8 => v.getLsbD (i - 1176)) hs
      simp only [BitVec.getLsbD_extractLsb', show i - 1176 < 8 by omega, decide_true, Bool.true_and,
        show 1176 + (i - 1176) = i by omega] at bit
      rw [bit]
      simp
    · by_cases h3 : i < 23112
      · rw [if_neg h1, if_neg h2, if_pos h3, compact_getLsbD, if_neg h1, if_neg h2, if_pos h3]
      · rw [if_neg h1, if_neg h2, if_neg h3, if_pos hi', compact_getLsbD, if_neg (by omega), if_pos (by omega)]
        congr 1; omega

theorem widen_injective : Function.Injective widen := by
  intro a b h
  have := congrArg compact h
  rwa [compact_widen, compact_widen] at this

end ShrincsGolfCandidate.Bgs4.PublicWire
