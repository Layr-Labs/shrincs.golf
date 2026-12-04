import ShrincsGolfCandidate.Sparse2928.Proof.NumericMatrixReplay
namespace ShrincsGolfCandidate.Sparse2928.Numeric.Lane
open ShrincsGolfCandidate.Sparse2928.Numeric
set_option maxRecDepth 10000
set_option exponentiation.threshold 10000

def shifted (x v : Nat) := x * base^v

theorem shifted_cell (x v j : Nat) : word (shifted x v) j =
    if v≤j then word x (j-v) else 0 := by
  change (x*base^v / base^j) % 2^256 = _
  by_cases hv:v≤j
  · rw [if_pos hv]
    change _= (x / base^(j-v)) % 2^256
    have e : base^j=base^(j-v)*base^v := by rw [←Nat.pow_add];congr 1;omega
    rw [e,Nat.mul_div_mul_right _ _ (Nat.pow_pos (by decide))]
  · rw [if_neg hv]
    have e : base^v=base^(v-j-1)*base*base^j := by
      rw [←Nat.pow_succ,←Nat.pow_add]; congr 1; omega
    rw [e,←Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]
    have hd : 2^256 ∣ base := by decide
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd hd _) _)

theorem local_le (m v : Nat) : localHi false m v ≤ unit := by
  exact min_le_left _ _

def KernelWeights (m pw : Nat) (v : Nat) := word pw v * localHi false m v

def kernelBand (z m wm pm : Nat) :=
  dot (m+1) (KernelWeights m wm) (fun v=>atWidth 256 (z+1) (shifted pm v))+
    (unit*unit-1)*allOne (z+1)

def KernelBandOK (z m wm pm out : Nat) : Bool :=
  let x:=kernelBand z m wm pm
  decide (x=unit*unit*atWidth 256 (z+1) out+atWidth 448 (z+1) x)

theorem checked_kernel_band {z m : Nat} (hz : z≤113) (hm : m≤z) (wm pm out : Nat)
    (h : KernelBandOK z m wm pm out=true) : ∀ j≤z,
    round2 (sum (m+1) (fun v =>
      if v≤j then word wm v * localHi false m v*word pm (j-v) else 0))=word out j := by
  let x:=kernelBand z m wm pm
  have hw : ∀ v<m+1, KernelWeights m wm v≤2^256*unit :=
    fun v _=>Nat.mul_le_mul (slice_lt ..).le (local_le _ _)
  have hj : ∀j<z+1, ceilDiv (sum (m+1) (fun v=>KernelWeights m wm v*word (shifted pm v) j)) (unit*unit)=word out j := by
    apply dot_replay (B:=base) (S:=unit*unit) (W:=2^256*unit) (F:=2^256) (Y:=2^256)
      (by decide) (by decide) (KernelWeights m wm) (fun v=>word (shifted pm v))
      (word out) (slice stride 448 x) hw (fun _ _ _ _=>(slice_lt ..).le)
      (fun _ _=>(slice_lt ..).le) (fun _ _=>slice_lt ..)
    · exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ (show m+1≤114 by omega)) _).trans (by decide)
    · decide
    · have ec (r : Nat) : enc base (z+1) (word r)=atWidth 256 (z+1) r := read_mask _ _ _ _ (by decide)
      have er : enc base (z+1) (slice stride 448 x)=atWidth 448 (z+1) x := read_mask _ _ _ _ (by decide)
      simp only [ec,er]
      change decide (kernelBand z m wm pm=unit*unit*atWidth 256 (z+1) out+
        atWidth 448 (z+1) (kernelBand z m wm pm))=true at h
      exact of_decide_eq_true h
  intro j hjz
  rw [←hj j (by omega)]
  congr 1
  apply list_sum_congr
  intro v hv
  rw [shifted_cell]
  split <;> simp [KernelWeights]

end ShrincsGolfCandidate.Sparse2928.Numeric.Lane
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Lane.checked_kernel_band
