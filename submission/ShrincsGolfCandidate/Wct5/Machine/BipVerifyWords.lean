import ShrincsGolf
import Mathlib.Data.BitVec
import Mathlib.Tactic.IntervalCases

namespace ShrincsGolfCandidate.Wct5.Machine.BipVerifyWords

open RiscvZkvm.Rv64
set_option maxHeartbeats 1000000

/-- Transfer an unsigned input field to its target bit position. -/
def field (v : Word) (src width dst : Nat) : Word :=
  (((v >>> src) &&& BitVec.ofNat 64 (2^width-1)) <<< dst)

/-- Reinsert the two zero high bits and assemble HT0's first twelve counter bits. -/
def word1 (p q _r _g : Word) : Word :=
  field p 0 5 0 ||| field p 5 11 6 ||| field p 16 34 18 ||| field q 11 12 52

/-- End of HT0, HT1 and HT2, followed by the first seven bits of HT3. -/
def word2 (_p q r g : Word) : Word :=
  field q 23 4 0 ||| field g 0 7 4 ||| field q 27 16 11 ||| field g 8 7 27 |||
  field q 43 16 34 ||| field g 16 7 50 ||| field q 59 5 57 ||| field r 0 2 62

/-- End of HT3, HT4 and the forest counter. -/
def word3 (p q r g : Word) : Word :=
  field r 2 9 0 ||| field g 24 7 9 ||| field r 11 16 16 ||| field g 32 7 32 |||
  field p 50 14 39 ||| field q 0 11 53

theorem word1_slices (p q r g : Word) : word1 p q r g =
    q.extractLsb' 11 12 ++ p.extractLsb' 16 34 ++ 0#1 ++ p.extractLsb' 5 11 ++ 0#1 ++ p.extractLsb' 0 5 := by
  unfold word1 field
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_and,
    BitVec.getLsbD_ushiftRight,BitVec.getLsbD_append,BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem word2_slices (p q r g : Word) : word2 p q r g =
    r.extractLsb' 0 2 ++ q.extractLsb' 59 5 ++ g.extractLsb' 16 7 ++ q.extractLsb' 43 16 ++
    g.extractLsb' 8 7 ++ q.extractLsb' 27 16 ++ g.extractLsb' 0 7 ++ q.extractLsb' 23 4 := by
  unfold word2 field
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_and,
    BitVec.getLsbD_ushiftRight,BitVec.getLsbD_append,BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem word3_slices (p q r g : Word) : word3 p q r g =
    q.extractLsb' 0 11 ++ p.extractLsb' 50 14 ++ g.extractLsb' 32 7 ++ r.extractLsb' 11 16 ++
    g.extractLsb' 24 7 ++ r.extractLsb' 2 9 := by
  unfold word3 field
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_and,
    BitVec.getLsbD_ushiftRight,BitVec.getLsbD_append,BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

end ShrincsGolfCandidate.Wct5.Machine.BipVerifyWords
