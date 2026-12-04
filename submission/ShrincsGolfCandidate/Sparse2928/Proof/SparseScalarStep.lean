import ShrincsGolfCandidate.Sparse2928.Proof.SparseRegroup
namespace ShrincsGolfCandidate.Sparse2928
open ShrincsGolfCandidate.Bgs4.Security.BgsOccupancy (binomPmf average average_eq_sum_binom average_nonneg)
open RationalUnits
open scoped BigOperators
open Numeric

def rowUpper (terminal : Bool) (m v : Nat) : ℚ := interp (localHi terminal m v)
@[simp] theorem upper_nonneg (t : Bool) (m v : Nat) : 0 ≤ rowUpper t m v := interp_nonneg _

theorem bin_nonneg (d n k : Nat) (hd : 0<d) : 0 ≤ binomPmf (1/(d:ℚ)) n k := by
  have hu : (1:ℚ) / d ≤ 1 := by rw [div_le_one (by exact_mod_cast hd)];exact_mod_cast hd
  unfold binomPmf
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by positivity) _)) (pow_nonneg (sub_nonneg.mpr hu) _)

theorem bin_read_bound (d q n k : Nat) (hd : 0<d) (hn : n≤q) :
    binomPmf (1/(d:ℚ)) n k ≤ interp (Numeric.read (bins d q) n k) := by
  by_cases hk:k≤n
  · rw [read_bins _ _ _ _ hn hk];exact bin_spec d n k hd hk
  · rw [binomPmf,Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)];simpa using interp_nonneg (Numeric.read (bins d q) n k)

theorem sum_cube (n : Nat) (f : Nat → ℚ) (a : Nat → Nat)
    (ha : ∀ i<n, f i ≤ (a i:ℚ)/((unit:ℚ)*(unit:ℚ))/(unit:ℚ)) :
    (∑i∈Finset.range n, f i) ≤ interp (round2 (Numeric.sum n a)) := by
  calc
    _ ≤ ∑ i∈Finset.range n,(a i:ℚ)/((unit:ℚ)*(unit:ℚ))/(unit:ℚ) :=
      Finset.sum_le_sum (fun i hi=>ha i (Finset.mem_range.mp hi))
    _ = _ := by rw [sum_eq,Nat.cast_sum,Finset.sum_div,Finset.sum_div]
    _ ≤ _ := interp_round2 _

theorem mid_bound (q z m j : Nat) (hz : z≤q) (hm : m≤z) :
    midCoeff z m j (rowUpper false) ≤ interp (kernelCell (bins 16 q) z m j) := by
  unfold midCoeff kernelCell
  apply sum_cube
  intro v hv
  split_ifs with h
  · have h1:=bin_read_bound 16 q m v (by decide) (hm.trans hz)
    have h2:=bin_read_bound 16 q (z-m) (j-v) (by decide) ((Nat.sub_le _ _).trans hz)
    have h3:=mul_le_mul_of_nonneg_right h1 (upper_nonneg false m v)
    have h4:=mul_le_mul h3 h2 (bin_nonneg 16 (z-m) (j-v) (by decide)) (mul_nonneg (interp_nonneg _) (upper_nonneg _ _ _))
    calc
      _ ≤ _ := h4
      _ = _ := by unfold rowUpper interp;push_cast;ring
  · norm_num

theorem read_kernel (q z m j : Nat) (hz:z≤q) (hm:m≤z) (hj:j≤z) :
    Numeric.read ((kernels (bins 16 q) q).getD z #[]) m j=kernelCell (bins 16 q) z m j := by
  simp only [Numeric.read,kernels,tab_get _ _ _ (Nat.lt_succ_of_le hz),tab_get _ _ _ (Nat.lt_succ_of_le hm),tab_get _ _ _ (Nat.lt_succ_of_le hj)]

noncomputable def terminalExact (m : Nat) : ℚ :=
  ∑v∈Finset.range (m+1),binomPmf (1/8) m v * rowUpper true m v

theorem terminal_bound (q z m : Nat) (hz:z≤q) (hm:m≤z) :
    terminalExact m ≤ interp (Numeric.read (termRows (bins 8 q) q) z m) := by
  simp only [Numeric.read,termRows,tab_get _ _ _ (Nat.lt_succ_of_le hz),tab_get _ _ _ (Nat.lt_succ_of_le hm)]
  unfold terminalExact terminal
  apply sum_mul_round
  · exact fun i _=>bin_nonneg 8 m i (by decide)
  · exact fun i _=>upper_nonneg true m i
  · exact fun i _=>bin_read_bound 8 q m i (by decide) (hm.trans hz)
  · exact fun _ _=>le_rfl

theorem one_step (q : Nat) (old : Mat) (next : Nat → Nat → ℚ)
    (hn : ∀ z m,0≤next z m) (hnext : ∀ z m,m≤z → z≤q → next z m ≤ interp (Numeric.read old z m))
    (z m : Nat) (hz : z≤q) (hm : m≤z) :
    kernel q z m (rowUpper false) next ≤ interp (Numeric.read (step q (bins 16 q) (kernels (bins 16 q) q) old) z m) := by
  let p:=bins 16 q
  let k:=kernels p q
  let tmp (j:Nat):=round (Numeric.sum (q-z+1) (fun b=>Numeric.read p (q-z) b*Numeric.read old (j+b) j))
  simp only [step,Numeric.read,tab_get _ _ _ (Nat.lt_succ_of_le hz),tab_get _ _ _ (Nat.lt_succ_of_le hm)]
  rw [kernel_regroup _ _ _ hm]
  apply sum_mul_round
  · intro j _;unfold midCoeff;apply Finset.sum_nonneg;intro v _
    split
    · exact mul_nonneg (mul_nonneg (bin_nonneg 16 m v (by decide)) (upper_nonneg _ _ _)) (bin_nonneg 16 _ _ (by decide))
    · norm_num
  · intro j _;apply average_nonneg (by norm_num) (by norm_num);intro b;exact hn _ _
  · intro j hj
    change _ ≤ interp (Numeric.read ((kernels (bins 16 q) q).getD z #[]) m j)
    rw [read_kernel q z m j hz hm (by omega)];exact mid_bound q z m j hz hm
  · intro j hj
    rw [tab_get _ _ _ hj]
    rw [average_eq_sum_binom]
    apply sum_mul_round
    · exact fun i _=>bin_nonneg 16 _ i (by decide)
    · exact fun i _=>hn _ _
    · exact fun i _=>bin_read_bound 16 q (q-z) i (by decide) (Nat.sub_le _ _)
    · intro b hb;exact hnext (j+b) j (by omega) (by omega)

end ShrincsGolfCandidate.Sparse2928
#print axioms ShrincsGolfCandidate.Sparse2928.one_step
