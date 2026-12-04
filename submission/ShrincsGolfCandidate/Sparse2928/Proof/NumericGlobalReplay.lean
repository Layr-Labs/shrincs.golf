import ShrincsGolfCandidate.Sparse2928.Proof.NumericKernelReplay
import ShrincsGolfCandidate.Sparse2928.Proof.NumericStepCheck
namespace ShrincsGolfCandidate.Sparse2928.Numeric.Lane
open ShrincsGolfCandidate.Sparse2928.Numeric
set_option maxRecDepth 10000
set_option exponentiation.threshold 10000

theorem read_bins_full (d q n k : Nat) (hn : n≤q) : read (bins d q) n k=bin d n k := by
  have hn' : n<q+1:=by omega
  by_cases hk:k<n+1
  · simp [read,bins,tab,Array.getD,hn',hk]
  · have h : n<k:=by omega
    simp [read,bins,tab,Array.getD,hn',hk,bin,h]

def WeightOK (d n r : Nat) : Bool :=
  (List.range (n+1)).all (fun j=>bin d n j == word r j) && decide (r<base^(n+1))

theorem weight_value {d n r : Nat} (h:WeightOK d n r=true) (i : Nat) : bin d n i=word r i := by
  simp only [WeightOK,Bool.and_eq_true,decide_eq_true_eq] at h
  by_cases hi:i<n+1
  · simpa using List.all_eq_true.mp h.1 i (List.mem_range.mpr hi)
  · have he : r < base^i := h.2.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hlt:n<i:=by omega
    change r < (2^stride)^i at he
    simp [bin,hlt,word,slice,Nat.div_eq_of_lt he]

theorem weights_full {d q : Nat} (pw : Vec) (h : ∀n≤q,WeightOK d n (pw.getD n 0)=true) :
    ∀n≤q,∀i,read (bins d q) n i=word (pw.getD n 0) i := by
  intro n hn i
  exact (read_bins_full _ _ _ _ hn).trans (weight_value (h n hn) i)

def transposeOK (z j : Nat) (rows : Vec) (c : Nat) :=
  decide (enc base (z+1) (fun m=>word (rows.getD m 0) j)=atWidth 256 (z+1) c)

theorem transpose_cell {z j : Nat} (rows : Vec) (c : Nat) (h : transposeOK z j rows c=true) :
    ∀m<z+1, word (rows.getD m 0) j=word c m := by
  unfold transposeOK at h
  have he : enc base (z+1) (fun m=>word (rows.getD m 0) j)=enc base (z+1) (word c) :=
    (of_decide_eq_true h).trans (read_mask stride 256 (z+1) c (by decide)).symm
  apply inject (B:=base) (by decide) _ _ he
  all_goals intro m hm; exact (slice_lt ..).trans_le (by decide : 2^256≤base)

def kernelOK (z i : Nat) (p rows cols : Vec) :=
  KernelBandOK z i (p.getD i 0) (p.getD (z-i) 0) (rows.getD i 0) &&
  transposeOK z i rows (cols.getD i 0)

theorem kernel_correct {q : Nat} (hq : q≤113) (pw : Vec) (rows cols : Mat)
    (hw : ∀n≤q,WeightOK 16 n (pw.getD n 0)=true)
    (checked : ∀ z≤q,∀i≤z,kernelOK z i pw (rows.getD z #[]) (cols.getD z #[])=true) :
    KernelCorrect q (kernels (bins 16 q) q) cols := by
  intro z hz m hm j hj
  have t (i : Nat) (hi:i≤z) :=
    checked z hz i hi
  simp only [kernelOK,Bool.and_eq_true] at t
  have k:=checked_kernel_band (hz.trans hq) hm _ _ _ (t m hm).1 j hj
  have tc:=transpose_cell (rows.getD z #[]) _ (t j hj).2 m (by omega)
  have hz' : z<q+1:=by omega
  have hm' : m<z+1:=by omega
  have hj' : j<z+1:=by omega
  have tab_get {α : Type} (n : Nat) (f : Nat→α) (i : Nat) (hi : i<n) (a : α) :
      (tab n f).getD i a=f i := by simp [tab,Array.getD,hi]
  simp only [kernels,tab_get _ _ _ hz',read,tab_get _ _ _ hm',tab_get _ _ _ hj']
  refine Eq.trans ?_ (k.trans tc)
  unfold kernelCell
  congr 1
  apply list_sum_congr
  intro v hv
  rw [weights_full pw hw _ (hm.trans hz),weights_full pw hw _ (by omega : z-m≤q)]

end ShrincsGolfCandidate.Sparse2928.Numeric.Lane
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Lane.kernel_correct
