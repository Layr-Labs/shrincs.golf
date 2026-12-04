import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyWotsLoops
namespace ShrincsGolfCandidate.Sparse2928.VerifyWotsMath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
open _root_.Sparse2928.Digits VerifyWotsLoops
set_option maxHeartbeats 500000

theorem list_eq (d z n : Nat) :
    digits d z n = List.ofFn (fun i:Fin n => baseWDigit d z i.val) := by
  induction n generalizing z with
  | zero => simp [digits]
  | succ n ih =>
    rw [digits,List.ofFn_succ]
    congr 1
    · simp [baseWDigit]
    · rw [ih]
      apply congrArg List.ofFn
      funext i
      simp only [baseWDigit,Fin.val_succ,Nat.div_div_eq_div_mul,pow_succ,Nat.mul_comm]

theorem list_len (d z n : Nat) : (digits d z n).length=n := by simp [list_eq]

theorem list_sum (d z n : Nat) (hd : 0<d) : (digits d z n).sum≤n*d := by
  induction n generalizing z with
  | zero => simp [digits]
  | succ n ih =>
    simp only [digits,List.sum_cons,Nat.succ_mul]
    have h0 := Nat.mod_lt z hd
    have h1 := ih (z/d)
    omega

theorem layout (l : Fin 4) (x y : BitVec 64) :
    digits (htW l) x.toNat (htLLo l) ++ digits (htW l) y.toNat (htLHi l) =
      List.ofFn (extractDigit l x y) := by
  rw [list_eq,list_eq]
  apply List.ext_getElem
  · simp only [List.length_append,List.length_ofFn];rfl
  · intro j hj hk
    rw [List.getElem_ofFn]
    by_cases h : j<htLLo l
    · rw [List.getElem_append_left (by simpa using h),List.getElem_ofFn]
      simp [extractDigit,h]
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt h),List.getElem_ofFn]
      simp [extractDigit,h]

theorem correct_sum (l : Fin 4) (x y : BitVec 64) :
    (digits (htW l) x.toNat (htLLo l)).sum + (digits (htW l) y.toNat (htLHi l)).sum=digitSum l x y := by
  rw [← List.sum_append,layout,List.sum_ofFn]
  rfl

theorem mem_append (m : Word→Word) (pos : Nat) (x y : List Nat) :
    writeDigits m pos (x++y) = writeDigits (writeDigits m pos x) (pos+x.length) y := by
  induction x generalizing m pos with
  | nil => simp [writeDigits]
  | cons v vs ih =>
    simp only [List.cons_append,writeDigits,List.length_cons]
    rw [ih]
    congr 1
    omega

end ShrincsGolfCandidate.Sparse2928.VerifyWotsMath
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyWotsMath.correct_sum
