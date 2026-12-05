import ShrincsGolfCandidate.Bgs4.HMsgCarry
import ShrincsGolfCandidate.Bgs4.Machine.Base
import ShrincsGolfCandidate.Bgs4.TopCache

namespace ShrincsGolfCandidate.Bgs4.CarryMachine.GateBits
open ShrincsGolf ShrincsGolf.Riscv
open ShrincsGolfCandidate.Bgs4 Codebook Wire HMsgCarry
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

theorem word0_clear (ans : BitVec 256) :
    hMsgW0 (setByte ans 0) = hMsgW0 ans &&& ~~~(7#64 <<< (24 : Nat)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [hMsgW0,BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and,Nat.zero_add,
    BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft]
  rw [setByte_bit _ _ _ (by omega)]
  interval_cases i <;> simp

@[simp] theorem word2_clear (ans : BitVec 256) : hMsgW2 (setByte ans 0) = hMsgW2 ans :=
  extract_setByte ans 0 128 64 (by decide) (Or.inr (Or.inr (by decide)))
@[simp] theorem word3_clear (ans : BitVec 256) : hMsgW3 (setByte ans 0) = hMsgW3 ans :=
  extract_setByte ans 0 192 64 (by decide) (Or.inr (Or.inr (by decide)))

theorem word1_clear (ans : BitVec 256) :
    hMsgW1 (setByte ans 0) = (hMsgW1 ans <<< (13 : Nat)) >>> (13 : Nat) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [hMsgW1,BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and,
    BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft]
  rw [setByte_bit _ _ _ (by omega)]
  by_cases h : i < 51
  · simp [hi,h,show ¬64+i < 24 by omega,show ¬64+i < 27 by omega,
      show 64+i < 115 by omega,show 13+i < 64 by omega,show 13 ≤ 13+i by omega]
  · simp [h,show ¬64+i < 24 by omega,show ¬64+i < 27 by omega,
      show ¬64+i < 115 by omega,show 64+i < 128 by omega,show ¬13+i < 64 by omega]

theorem answer_word (ans : BitVec 256) :
    ((hMsgW1 ans >>> (51 : Nat)) <<< (3 : Nat)) |||
      ((hMsgW0 ans >>> (24 : Nat)) &&& 7#64) = (answerByte ans).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [hMsgW1,hMsgW0,answerByte,BitVec.zeroExtend_eq_setWidth,BitVec.getLsbD_setWidth,
    BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_append,
    BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_extractLsb',
    hi,decide_true,Bool.true_and,Nat.zero_add]
  interval_cases i <;> simp

theorem node_word (nd : Node) :
    (nodeLo1 nd <<< (7 : Nat)) >>> (48 : Nat) = (nodeByte nd).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [nodeLo1,nodeByte,BitVec.zeroExtend_eq_setWidth,BitVec.getLsbD_setWidth,
    BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_extractLsb',
    hi,decide_true,Bool.true_and]
  by_cases h : i < 16
  · simp [h,show 48+i < 64 by omega,show 7 ≤ 48+i by omega,
      show 48+i-7 < 64 by omega,show 64+(48+i-7)=105+i by omega]
  · simp [h,show ¬48+i < 64 by omega]

theorem half_word (ans : BitVec 256) :
    hMsgW0 ans >>> (63 : Nat) = if ans.getLsbD 63 then 1#64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases he : i = 0
  · subst i
    simp only [hMsgW0,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_extractLsb']
    cases ans.getLsbD 63 <;> rfl
  · simp only [hMsgW0,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_extractLsb',show ¬63+i < 64 by omega,decide_false,Bool.false_and]
    cases ans.getLsbD 63 <;> simp [he]

theorem strict_eq (nodes : TopPair) (ans : BitVec 256) :
    strict nodes ans = if answerByte ans = selectedByte nodes ans then weak ans else none := by
  apply Option.ext
  intro gd
  rw [strict_some_iff]
  by_cases h : answerByte ans = selectedByte nodes ans <;> simp [h]

end ShrincsGolfCandidate.Bgs4.CarryMachine.GateBits
