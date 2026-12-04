import ShrincsGolfCandidate.Sparse2928.Proof.NumericLane
namespace ShrincsGolfCandidate.Sparse2928.Numeric.Lane

def slice (s w x i : Nat) := (x / (2^s)^i) % 2^w

def mask (s w n : Nat) := enc (2^s) n (fun _=>2^w-1)

theorem slice_lt (s w x i : Nat) : slice s w x i < 2^w :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem slice_next (s w x i : Nat) : slice s w x (i+1) = slice s w (x/2^s) i := by
  unfold slice
  rw [Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm ((2^s)^i)]

/-- Packed output vectors carry a narrow width for every digit. A single bitwise mask
reduces a proof obligation over all the digits to a native natural computation. -/
theorem read_mask (s w n x : Nat) (h : w≤s) :
    enc (2^s) n (slice s w x) = x &&& mask s w n := by
  have lh : 2^w-1 < 2^s := by
    have p : 0<2^w:=Nat.two_pow_pos _
    have l : 2^w ≤ 2^s := Nat.pow_le_pow_right (by decide) h
    omega
  induction n generalizing x with
  | zero => simp [enc,mask]
  | succ n ih =>
    change slice s w x 0 + 2^s*enc (2^s) n (fun i=>slice s w x (i+1))
      = x &&& (2^w-1+2^s*mask s w n)
    simp only [slice_next,ih]
    rw [←Nat.mod_add_div (x &&& (2^w-1+2^s*mask s w n)) (2^s)]
    rw [Nat.and_div_two_pow,Nat.and_mod_two_pow,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lh,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos s),Nat.div_eq_of_lt lh,Nat.zero_add,
      Nat.and_two_pow_sub_one_eq_mod]
    simp [slice,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ h)]

end ShrincsGolfCandidate.Sparse2928.Numeric.Lane
