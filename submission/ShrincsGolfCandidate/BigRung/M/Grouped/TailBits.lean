import ShrincsGolfCandidate.BigRung.M.Grouped.TailBlocks
import Mathlib.Tactic.IntervalCases

namespace ShrincsGolfCandidate.BigRung.M.Grouped
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 1200000

def lane (w0 w1 w2 w3 : Word) (i : Nat) : Bool :=
  (if i<64 then w0 else if i<128 then w1 else if i<192 then w2 else w3).getLsbD (i%64)

def compactIndex (i : Nat) : Nat :=
  i + (if i<19 then 6 else if i<36 then 12 else if i<53 then 18 else if i<70 then 24 else 30)

def expansionIndex (i : Nat) : Option Nat :=
  if i<6 then none else if i<25 then some (i-6) else
  if i<31 then none else if i<48 then some (i-12) else
  if i<54 then none else if i<71 then some (i-18) else
  if i<77 then none else if i<94 then some (i-24) else
  if i<100 then none else if i<254 then some (i-30) else none

theorem compress0_bit (w0 w1 w2 w3 : Word) (i : Nat) (hi : i < 64) :
    (compress0 w0 w1 w2 w3).getLsbD i = if 0+i < 224 then lane w0 w1 w2 w3 (compactIndex (0+i)) else false := by
  interval_cases i <;> simp +decide [compress0, lane, compactIndex, expansionIndex]

theorem compress1_bit (w0 w1 w2 w3 : Word) (i : Nat) (hi : i < 64) :
    (compress1 w0 w1 w2 w3).getLsbD i = if 64+i < 224 then lane w0 w1 w2 w3 (compactIndex (64+i)) else false := by
  interval_cases i <;> simp +decide [compress1, lane, compactIndex, expansionIndex]

theorem compress2_bit (w0 w1 w2 w3 : Word) (i : Nat) (hi : i < 64) :
    (compress2 w0 w1 w2 w3).getLsbD i = if 128+i < 224 then lane w0 w1 w2 w3 (compactIndex (128+i)) else false := by
  interval_cases i <;> simp +decide [compress2, lane, compactIndex, expansionIndex]

theorem compress3_bit (w0 w1 w2 w3 : Word) (i : Nat) (hi : i < 64) :
    (compress3 w0 w1 w2 w3).getLsbD i = if 192+i < 224 then lane w0 w1 w2 w3 (compactIndex (192+i)) else false := by
  interval_cases i <;> simp +decide [compress3, lane, compactIndex, expansionIndex]

theorem expand0_bit (w0 w1 w2 w3 : Word) (i : Nat) (hi : i < 64) :
    (expand0 w0 w1 w2 w3).getLsbD i = ((expansionIndex (0+i)).map (lane w0 w1 w2 w3)).getD false := by
  interval_cases i <;> simp +decide [expand0, lane, compactIndex, expansionIndex]

theorem expand1_bit (w0 w1 w2 w3 : Word) (i : Nat) (hi : i < 64) :
    (expand1 w0 w1 w2 w3).getLsbD i = ((expansionIndex (64+i)).map (lane w0 w1 w2 w3)).getD false := by
  interval_cases i <;> simp +decide [expand1, lane, compactIndex, expansionIndex]

theorem expand2_bit (w0 w1 w2 w3 : Word) (i : Nat) (hi : i < 64) :
    (expand2 w0 w1 w2 w3).getLsbD i = ((expansionIndex (128+i)).map (lane w0 w1 w2 w3)).getD false := by
  interval_cases i <;> simp +decide [expand2, lane, compactIndex, expansionIndex]

theorem expand3_bit (w0 w1 w2 w3 : Word) (i : Nat) (hi : i < 64) :
    (expand3 w0 w1 w2 w3).getLsbD i = ((expansionIndex (192+i)).map (lane w0 w1 w2 w3)).getD false := by
  interval_cases i <;> simp +decide [expand3, lane, compactIndex, expansionIndex]

end ShrincsGolfCandidate.BigRung.M.Grouped
