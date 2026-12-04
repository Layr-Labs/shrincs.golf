import ShrincsGolfCandidate.V3.Selective2940Wire
import ShrincsGolfCandidate.V3.RvCommon

namespace ShrincsGolfCandidate.V3.Selective2940Loader
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon Selective2940
set_option maxRecDepth 9000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000
set_option exponentiation.threshold 30000

private theorem parts (s : Public) : ∃ m : BitVec 23336, ∃ t : BitVec 16, ∃ r : Salt, s = put m t r := by
  let p := splitAt 23336 128 s
  let q := splitAt 16 112 p.2
  refine ⟨p.1, q.1, q.2, ?_⟩
  change s = p.1 ++ (q.1 ++ q.2)
  rw [show q.1 ++ q.2 = p.2 from join_split _]
  exact (@join_split 23336 128 s).symm

private theorem same (s : Public) (i : Nat) (hi : i < 112 ∨ (128 ≤ i ∧ i < 23464)) :
    (widen s).getLsbD i = s.getLsbD i := by
  obtain ⟨m, t, r, rfl⟩ := parts s
  rw [widen_put]; unfold put
  simp only [BitVec.getLsbD_append]
  rcases hi with h | ⟨h, k⟩
  · rw [if_pos (by omega : i < 23464), if_pos (by omega : i < 128), if_pos h]
    rw [if_pos (by omega : i < 128), if_pos h]
  · simp only [if_pos k, if_neg (show ¬ i < 128 by omega)]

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

def mergeTail (last head : Word) : Word :=
  last ||| (((extractHalfword head 3).zeroExtend 64) <<< (40 : Nat))

theorem word_last (s : Public) :
    mergeTail (s.extractLsb' 23424 64) (s.extractLsb' 64 64) = (widen s).extractLsb' 23424 64 := by
  obtain ⟨m, t, r, rfl⟩ := parts s
  rw [widen_put]; unfold put mergeTail extractHalfword
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    hi, decide_true, Bool.true_and]
  by_cases low : i < 40
  · simp [low, show 23424 + i < 23464 by omega, show ¬ 23424 + i < 128 by omega]
  by_cases middle : i < 56
  · have outL : 23336 ≤ 23424 + i - 128 := by omega
    have e1 : 64 + (48 + (i - 40)) - 112 = 23424 + i - 23464 := by omega
    simp [low, show i - 40 < 16 by omega, show i - 40 < 64 by omega,
      show 48 + (i - 40) < 64 by omega, show ¬ 23424 + i < 128 by omega,
      show ¬ 23424 + i < 23464 by omega, BitVec.getLsbD_of_ge _ _ outL]
    rw [BitVec.getLsbD_append, if_pos (by omega : 64 + (48 + (i - 40)) < 128),
      BitVec.getLsbD_append, if_neg (by omega : ¬ 64 + (48 + (i - 40)) < 112), e1]
  · have outL : 23336 ≤ 23424 + i - 128 := by omega
    have outT : 16 ≤ 23424 + i - 23464 := by omega
    simp [low, show ¬ i - 40 < 16 by omega,
      show ¬ 23424 + i < 128 by omega, show ¬ 23424 + i < 23464 by omega,
      BitVec.getLsbD_of_ge _ _ outL, BitVec.getLsbD_of_ge _ _ outT]

def mergeBytes (last head : Word) : Word :=
  replaceByte (replaceByte last 5 (((extractHalfword head 3).zeroExtend 64).truncate 8)) 6
    ((((extractHalfword head 3).zeroExtend 64) >>> (8 : Nat)).truncate 8)

theorem merge_eq (last head : Word) (hz : ∀ i, 40 ≤ i → i < 56 → last.getLsbD i = false) :
    mergeBytes last head = mergeTail last head := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold mergeBytes mergeTail replaceByte extractHalfword
  by_cases h : 40 ≤ i ∧ i < 56
  · have z := hz i h.1 h.2
    interval_cases i <;> simp_all [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.truncate]
  · interval_cases i <;> simp_all [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.truncate]

theorem word_last_bytes (s : Public) :
    mergeBytes (s.extractLsb' 23424 64) (s.extractLsb' 64 64) = (widen s).extractLsb' 23424 64 := by
  rw [merge_eq]
  · exact word_last s
  · intro i h1 h2
    rw [BitVec.getLsbD_extractLsb']
    simp only [show i < 64 by omega, decide_true, Bool.true_and]
    exact BitVec.getLsbD_of_ge s _ (by omega)

end ShrincsGolfCandidate.V3.Selective2940Loader
