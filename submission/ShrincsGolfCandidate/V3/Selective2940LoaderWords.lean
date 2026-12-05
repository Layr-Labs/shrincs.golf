import ShrincsGolfCandidate.V3.Selective2940Wire
import ShrincsGolfCandidate.V3.RvCommon

namespace ShrincsGolfCandidate.V3.Selective2940Loader
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon Selective2940
set_option maxRecDepth 9000
set_option maxHeartbeats 600000
set_option exponentiation.threshold 30000

private theorem parts (s : Public) : ∃ m : BitVec 23336, ∃ t : BitVec 16, ∃ r : Salt, s = put m t r := by
  let p := CounterWire.splitAt 23336 128 s
  let q := CounterWire.splitAt 16 112 p.2
  refine ⟨p.1, q.1, q.2, ?_⟩
  change s = p.1 ++ (q.1 ++ q.2)
  rw [show q.1 ++ q.2 = p.2 from CounterWire.join_split _]
  exact (@CounterWire.join_split 23336 128 s).symm

private theorem same (s : Public) (i : Nat) (hi : i < 112 ∨ (128 ≤ i ∧ i < 23464)) :
    (widen s).getLsbD i = s.getLsbD i := by
  obtain ⟨m, t, r, rfl⟩ := parts s
  rw [widen_put]; unfold put
  simp only [BitVec.getLsbD_append]
  rcases hi with h | ⟨h, k⟩
  · rw [if_pos (by omega : i < 23464), if_pos (by omega : i < 128), if_pos h]
    rw [if_pos (by omega : i < 128), if_pos h]
  · simp only [if_pos k, if_neg (show ¬i < 128 by omega)]

theorem word_other (s : Public) (off : Nat) (align : off % 8 = 0) (bound : off < 2935)
    (salt : off ≠ 8) (last : off ≠ 2928) :
    s.extractLsb' (8 * off) 64 = (widen s).extractLsb' (8 * off) 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and]
  exact (same _ _ (by omega)).symm

private theorem head_replace (a : Word) : replaceHalfword a 3 0 = (0#16) ++ (a.extractLsb' 0 48) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero]
  interval_cases i <;> simp [replaceHalfword]

theorem word_head (s : Public) :
    replaceHalfword (s.extractLsb' 64 64) 3 0 = (widen s).extractLsb' 64 64 := by
  obtain ⟨m, t, r, rfl⟩ := parts s
  rw [head_replace, widen_put]; unfold put
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_zero]
  by_cases h : i < 48 <;>
    simp [h, hi, show 64 + i < 128 by omega, show 64 + i < 23464 by omega, show 64 + i < 112 ↔ i < 48 by omega]

private theorem extractHalfword3 (b : Word) : extractHalfword b 3 = b.extractLsb' 48 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp [extractHalfword]

theorem word_last (s : Public) :
    s.extractLsb' 23424 64 ||| ((extractHalfword (s.extractLsb' 64 64) 3).zeroExtend 64 <<< 40) =
      (widen s).extractLsb' 23424 64 := by
  rw [extractHalfword3]
  obtain ⟨m, t, r, rfl⟩ := parts s
  rw [widen_put]; unfold put
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  by_cases low : i < 40
  · have hlt : ¬(40 ≤ i) := by omega
    simp [low, hlt, hi, show 23424 + i < 23464 by omega, show ¬(23424 + i < 128) by omega]
  by_cases mid : i < 56
  · have outS : 23336 ≤ 23424 + i - 128 := by omega
    simp [low, mid, hi, outS, show 40 ≤ i by omega, show i - 40 < 16 by omega,
      show i - 40 < 64 by omega, show 48 + (i - 40) < 64 by omega,
      show 64 + (48 + (i - 40)) < 128 by omega, show ¬(64 + (48 + (i - 40)) < 112) by omega,
      show ¬(23424 + i < 128) by omega, show ¬(23424 + i < 23464) by omega,
      show 64 + (48 + (i - 40)) - 112 = 23424 + i - 23464 by omega]
  · have outS : 23336 ≤ 23424 + i - 128 := by omega
    have outT : 16 ≤ 23424 + i - 23464 := by omega
    simp [low, mid, hi, outS, outT, show 40 ≤ i by omega, show ¬(i - 40 < 16) by omega,
      show ¬(23424 + i < 128) by omega, show ¬(23424 + i < 23464) by omega]

theorem top_halfword (s : Public) :
    (extractHalfword (s.extractLsb' 64 64) 3).zeroExtend 64 <<< 40 =
      ((widen s).extractLsb' 23464 16).zeroExtend 64 <<< 40 := by
  rw [extractHalfword3]
  obtain ⟨m, t, r, rfl⟩ := parts s
  rw [widen_put]; unfold put
  apply congrArg (fun v : BitVec 16 => v.zeroExtend 64 <<< 40)
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi, show 48 + i < 64 by omega, show 64 + (48 + i) < 128 by omega,
    show ¬(64 + (48 + i) < 112) by omega, show ¬(23464 + i < 23464) by omega,
    show 64 + (48 + i) - 112 = i by omega, show 23464 + i - 23464 = i by omega]

end ShrincsGolfCandidate.V3.Selective2940Loader
