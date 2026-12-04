import ShrincsGolfCandidate.Sparse2928.Proof.NumericBand
namespace ShrincsGolfCandidate.Sparse2928.Numeric.Lane

theorem repunit (B n : Nat) (hb : 1<B) :
    enc B n (fun _=>1)*(B-1)+1 = B^n := by
  induction n with
  | zero => simp [enc]
  | succ n ih =>
    change (1+B*enc B n (fun _=>1))*(B-1)+1 = B^(n+1)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.pow_succ,Nat.mul_comm (B^n),←ih,Nat.mul_add,Nat.mul_one]
    omega

def quickMask (s w n : Nat) :=
  (((1 <<< (s*n))-1) / ((1 <<< s)-1))*((1 <<< w)-1)

theorem quickMask_eq (s w n : Nat) (hs : 0<s) : mask s w n=quickMask s w n := by
  have h : 1<2^s := Nat.one_lt_two_pow (by omega)
  have a:=repunit (2^s) n h
  have b : enc (2^s) n (fun _=>1)*(2^s-1)=(2^s)^n-1 := by omega
  have c := Nat.div_eq_of_eq_mul_left (by omega : 0<2^s-1) b.symm
  have d:= scale n (2^s) (2^w-1) (fun _=>1)
  simp only [Nat.mul_one] at d
  simp only [quickMask,Nat.shiftLeft_eq,Nat.one_mul,Nat.pow_mul]
  unfold mask
  rw [d, c, Nat.mul_comm]

theorem slice_fast (s w x i : Nat) :
    slice s w x i = (x >>> (s*i)) &&& ((1 <<< w)-1) := by
  simp [slice,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.pow_mul]

end ShrincsGolfCandidate.Sparse2928.Numeric.Lane
