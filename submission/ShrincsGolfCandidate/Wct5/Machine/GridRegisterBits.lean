import ShrincsGolfCandidate.Wct5.Machine.GridWords

namespace ShrincsGolfCandidate.Wct5.Machine.UnpackFields
open GridWords
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem wireHigh_word (m n : W) :
    (wireHigh m n).setWidth 64 = (((n <<< 40) >>> 40) <<< 12 ||| (m >>> 52)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp [wireHigh,BitVec.getElem_append] <;> simp only [← BitVec.getLsbD_eq_getElem,BitVec.getLsbD_append,BitVec.getLsbD_extractLsb',BitVec.getLsbD_setWidth] <;> (repeat first | rw [BitVec.getLsbD_append] | rw [BitVec.getLsbD_extractLsb'] | rw [BitVec.getLsbD_setWidth]) <;> rfl

theorem verify1_congr_low40 (a m n f u v : W) (h : u.setWidth 40 = v.setWidth 40) :
    verify1 a m n f u = verify1 a m n f v := by
  have bits (j : Nat) (hj : j < 40) : u.getLsbD j = v.getLsbD j := by
    simpa only [BitVec.getLsbD_setWidth,decide_eq_true hj,Bool.true_and] using congrArg (·.getLsbD j) h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp [verify1,field,take] <;>
    simp only [← BitVec.getLsbD_eq_getElem] <;> apply bits <;> decide

theorem verify2_congr_low40 (a m n f u v : W) (h : u.setWidth 40 = v.setWidth 40) :
    verify2 a m n f u = verify2 a m n f v := by
  have bits (j : Nat) (hj : j < 40) : u.getLsbD j = v.getLsbD j := by
    simpa only [BitVec.getLsbD_setWidth,decide_eq_true hj,Bool.true_and] using congrArg (·.getLsbD j) h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp [verify2,field,take] <;>
    simp only [← BitVec.getLsbD_eq_getElem] <;> apply bits <;> decide

end ShrincsGolfCandidate.Wct5.Machine.UnpackFields
