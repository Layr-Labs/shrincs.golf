import ShrincsGolfCandidate.BigRung.M.Grouped.TailBlocks
import Mathlib.Tactic.IntervalCases

namespace ShrincsGolfCandidate.BigRung.M.Grouped
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2800000

theorem rawCounter0_eq (w0 w1 w2 w3 : Word) :
    rawCounter0 w0 w1 w2 w3 = ((words256 w0 w1 w2 w3).extractLsb' 0 25).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp only [rawCounter0, words256, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_append] <;> simp +decide

theorem rawCounter1_eq (w0 w1 w2 w3 : Word) :
    rawCounter1 w0 w1 w2 w3 = ((words256 w0 w1 w2 w3).extractLsb' 25 23).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp only [rawCounter1, words256, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_append] <;> simp +decide

theorem rawCounter2_eq (w0 w1 w2 w3 : Word) :
    rawCounter2 w0 w1 w2 w3 = ((words256 w0 w1 w2 w3).extractLsb' 48 23).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp only [rawCounter2, words256, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_append] <;> simp +decide

theorem rawCounter3_eq (w0 w1 w2 w3 : Word) :
    rawCounter3 w0 w1 w2 w3 = ((words256 w0 w1 w2 w3).extractLsb' 71 23).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp only [rawCounter3, words256, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_append] <;> simp +decide

theorem rawCounter4_eq (w0 w1 w2 w3 : Word) :
    rawCounter4 w0 w1 w2 w3 = ((words256 w0 w1 w2 w3).extractLsb' 94 23).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp only [rawCounter4, words256, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_append] <;> simp +decide

theorem compressWord0_eq (w0 w1 w2 w3 q0 q1 q2 q3 q4 r : Word) :
    compressWord0 w0 w1 w2 w3 q0 q1 q2 q3 q4 r = (packFieldBits q0 q1 q2 q3 q4 r ((words256 w0 w1 w2 w3).extractLsb' 117 137)).extractLsb' 0 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp only [compressWord0, packFieldBits, words256, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_append] <;> simp +decide

theorem compress0_eq (w0 w1 w2 w3 : Word) :
    compress0 w0 w1 w2 w3 = (packNative (words256 w0 w1 w2 w3)).extractLsb' 0 64 := by
  simp only [compress0, compressWord0_eq, packNative, rawCounter0_eq, rawCounter1_eq, rawCounter2_eq, rawCounter3_eq, rawCounter4_eq]

theorem compressWord1_eq (w0 w1 w2 w3 q0 q1 q2 q3 q4 r : Word) :
    compressWord1 w0 w1 w2 w3 q0 q1 q2 q3 q4 r = (packFieldBits q0 q1 q2 q3 q4 r ((words256 w0 w1 w2 w3).extractLsb' 117 137)).extractLsb' 64 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp only [compressWord1, packFieldBits, words256, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_append] <;> simp +decide

theorem compress1_eq (w0 w1 w2 w3 : Word) :
    compress1 w0 w1 w2 w3 = (packNative (words256 w0 w1 w2 w3)).extractLsb' 64 64 := by
  simp only [compress1, compressWord1_eq, packNative, rawCounter0_eq, rawCounter1_eq, rawCounter2_eq, rawCounter3_eq, rawCounter4_eq]

theorem compressWord2_eq (w0 w1 w2 w3 q0 q1 q2 q3 q4 r : Word) :
    compressWord2 w0 w1 w2 w3 q0 q1 q2 q3 q4 r = (packFieldBits q0 q1 q2 q3 q4 r ((words256 w0 w1 w2 w3).extractLsb' 117 137)).extractLsb' 128 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp only [compressWord2, packFieldBits, words256, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_append] <;> simp +decide

theorem compress2_eq (w0 w1 w2 w3 : Word) :
    compress2 w0 w1 w2 w3 = (packNative (words256 w0 w1 w2 w3)).extractLsb' 128 64 := by
  simp only [compress2, compressWord2_eq, packNative, rawCounter0_eq, rawCounter1_eq, rawCounter2_eq, rawCounter3_eq, rawCounter4_eq]

theorem compressWord3_eq (w0 w1 w2 w3 q0 q1 q2 q3 q4 r : Word) :
    compressWord3 w0 w1 w2 w3 q0 q1 q2 q3 q4 r = (packFieldBits q0 q1 q2 q3 q4 r ((words256 w0 w1 w2 w3).extractLsb' 117 137)).extractLsb' 192 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp only [compressWord3, packFieldBits, words256, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_append] <;> simp +decide

theorem compress3_eq (w0 w1 w2 w3 : Word) :
    compress3 w0 w1 w2 w3 = (packNative (words256 w0 w1 w2 w3)).extractLsb' 192 64 := by
  simp only [compress3, compressWord3_eq, packNative, rawCounter0_eq, rawCounter1_eq, rawCounter2_eq, rawCounter3_eq, rawCounter4_eq]

theorem rawRank_eq (w0 w1 w2 w3 : Word) :
    rawRank w0 w1 w2 w3 = (((words256 w0 w1 w2 w3).extractLsb' 0 216).extractLsb' 50 29).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp only [rawRank, words256, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_append] <;> simp +decide

theorem rawLow0_eq (w0 w1 w2 w3 : Word) :
    rawLow0 w0 w1 w2 w3 = (((words256 w0 w1 w2 w3).extractLsb' 0 216).extractLsb' 0 10).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp only [rawLow0, words256, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_append] <;> simp +decide

theorem rawLow1_eq (w0 w1 w2 w3 : Word) :
    rawLow1 w0 w1 w2 w3 = (((words256 w0 w1 w2 w3).extractLsb' 0 216).extractLsb' 10 10).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp only [rawLow1, words256, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_append] <;> simp +decide

theorem rawLow2_eq (w0 w1 w2 w3 : Word) :
    rawLow2 w0 w1 w2 w3 = (((words256 w0 w1 w2 w3).extractLsb' 0 216).extractLsb' 20 10).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp only [rawLow2, words256, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_append] <;> simp +decide

theorem rawLow3_eq (w0 w1 w2 w3 : Word) :
    rawLow3 w0 w1 w2 w3 = (((words256 w0 w1 w2 w3).extractLsb' 0 216).extractLsb' 30 10).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp only [rawLow3, words256, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_append] <;> simp +decide

theorem rawLow4_eq (w0 w1 w2 w3 : Word) :
    rawLow4 w0 w1 w2 w3 = (((words256 w0 w1 w2 w3).extractLsb' 0 216).extractLsb' 40 10).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp only [rawLow4, words256, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_append] <;> simp +decide

theorem expandWord0_eq (w0 w1 w2 w3 q0 q1 q2 q3 q4 : Word) :
    expandWord0 w0 w1 w2 w3 q0 q1 q2 q3 q4 = (expandFieldBits q0 q1 q2 q3 q4 (((words256 w0 w1 w2 w3).extractLsb' 0 216).extractLsb' 79 137)).extractLsb' 0 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp only [expandWord0, expandFieldBits, words256, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_append] <;> simp +decide

theorem expand0_eq (w0 w1 w2 w3 : Word) :
    expand0 w0 w1 w2 w3 = (expandNative ((words256 w0 w1 w2 w3).extractLsb' 0 216)).extractLsb' 0 64 := by
  simp only [expand0, expandWord0_eq, expandNative, rawRank_eq, rawLow0_eq, rawLow1_eq, rawLow2_eq, rawLow3_eq, rawLow4_eq]

theorem expandWord1_eq (w0 w1 w2 w3 q0 q1 q2 q3 q4 : Word) :
    expandWord1 w0 w1 w2 w3 q0 q1 q2 q3 q4 = (expandFieldBits q0 q1 q2 q3 q4 (((words256 w0 w1 w2 w3).extractLsb' 0 216).extractLsb' 79 137)).extractLsb' 64 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp only [expandWord1, expandFieldBits, words256, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_append] <;> simp +decide

theorem expand1_eq (w0 w1 w2 w3 : Word) :
    expand1 w0 w1 w2 w3 = (expandNative ((words256 w0 w1 w2 w3).extractLsb' 0 216)).extractLsb' 64 64 := by
  simp only [expand1, expandWord1_eq, expandNative, rawRank_eq, rawLow0_eq, rawLow1_eq, rawLow2_eq, rawLow3_eq, rawLow4_eq]

theorem expandWord2_eq (w0 w1 w2 w3 q0 q1 q2 q3 q4 : Word) :
    expandWord2 w0 w1 w2 w3 q0 q1 q2 q3 q4 = (expandFieldBits q0 q1 q2 q3 q4 (((words256 w0 w1 w2 w3).extractLsb' 0 216).extractLsb' 79 137)).extractLsb' 128 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp only [expandWord2, expandFieldBits, words256, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_append] <;> simp +decide

theorem expand2_eq (w0 w1 w2 w3 : Word) :
    expand2 w0 w1 w2 w3 = (expandNative ((words256 w0 w1 w2 w3).extractLsb' 0 216)).extractLsb' 128 64 := by
  simp only [expand2, expandWord2_eq, expandNative, rawRank_eq, rawLow0_eq, rawLow1_eq, rawLow2_eq, rawLow3_eq, rawLow4_eq]

theorem expandWord3_eq (w0 w1 w2 w3 q0 q1 q2 q3 q4 : Word) :
    expandWord3 w0 w1 w2 w3 q0 q1 q2 q3 q4 = (expandFieldBits q0 q1 q2 q3 q4 (((words256 w0 w1 w2 w3).extractLsb' 0 216).extractLsb' 79 137)).extractLsb' 192 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp only [expandWord3, expandFieldBits, words256, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_append] <;> simp +decide

theorem expand3_eq (w0 w1 w2 w3 : Word) :
    expand3 w0 w1 w2 w3 = (expandNative ((words256 w0 w1 w2 w3).extractLsb' 0 216)).extractLsb' 192 64 := by
  simp only [expand3, expandWord3_eq, expandNative, rawRank_eq, rawLow0_eq, rawLow1_eq, rawLow2_eq, rawLow3_eq, rawLow4_eq]


end ShrincsGolfCandidate.BigRung.M.Grouped
