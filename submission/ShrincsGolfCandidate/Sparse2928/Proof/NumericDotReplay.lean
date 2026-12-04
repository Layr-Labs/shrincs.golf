import ShrincsGolfCandidate.Sparse2928.Proof.NumericLane
import ShrincsGolfCandidate.Sparse2928.Proof.NumericSplit

namespace ShrincsGolfCandidate.Sparse2928.Numeric.Lane
open ShrincsGolfCandidate.Sparse2928.Numeric

theorem dot_numeric (n : Nat) (w v : Nat→Nat) :
    dot n w v = sum n (fun j=>w j*v j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [dot,sum,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil] at *
    rw [ih]

theorem dot_le {t W F : Nat} {w v : Nat→Nat} (hw : ∀ j<t,w j≤W) (hf : ∀ j<t,v j≤F) :
    dot t w v ≤ t*(W*F) := by
  induction t with
  | zero => simp [dot]
  | succ t ih =>
    rw [dot,Nat.succ_mul]
    apply Nat.add_le_add (ih (fun j hj=>hw j (by omega)) (fun j hj=>hf j (by omega)))
    exact Nat.mul_le_mul (hw _ (by omega)) (hf _ (by omega))

/-- One checked ordinary natural equality certifies an entire band of scalar dot products.
The fixed width need only accommodate the largest pre-round integer expression. -/
theorem dot_replay {n t B S W F Y : Nat} (hs : 0<S) (hb : 0<B)
    (w : Nat→Nat) (f : Nat→Nat→Nat) (y rem : Nat→Nat)
    (hw : ∀ j<t,w j≤W) (hf : ∀ j<t,∀ i<n,f j i≤F)
    (hy : ∀ i<n,y i≤Y) (hr : ∀ i<n,rem i<S)
    (cap1 : t*(W*F)+S≤B) (cap2 : S*Y+S≤B)
    (h : dot t w (fun j=>enc B n (f j))+(S-1)*enc B n (fun _=>1) =
      S*enc B n y+enc B n rem) :
    ∀ i<n, ceilDiv (sum t (fun j=>w j*f j i)) S=y i := by
  have h1 : ∀ i<n, dot t w (fun j=>f j i)+(S-1)<B := by
    intro i hi
    have e:=dot_le hw (fun j hj=>hf j hj i hi)
    omega
  have h2 : ∀ i<n,S*y i+rem i<B := by
    intro i hi
    have e:=Nat.mul_le_mul_left S (hy i hi)
    have r:=hr i hi
    omega
  rw [←linear] at h
  have e:=rounded hs hb (fun i=>dot t w (fun j=>f j i)) y rem h1 h2 hr h
  intro i hi
  unfold ceilDiv
  rw [←dot_numeric]
  have k : dot t w (fun j=>f j i)+S-1 = dot t w (fun j=>f j i)+(S-1) := by omega
  rw [k]
  exact e i hi

theorem list_sum_congr (l : List Nat) (f g : Nat→Nat) (h : ∀i∈l,f i=g i) (v : Nat) :
    l.foldl (fun t i=>t+f i) v=l.foldl (fun t i=>t+g i) v := by
  induction l generalizing v with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons,h x (by simp)]
    exact ih (fun i hi=>h i (by simp [hi])) _

/-- Assemble certified rows back into the very same scalar recurrence used by the probabilistic proof. -/
theorem scalar_step (q : Nat) (p : Mat) (k : Tensor) (old : Mat)
    (t y : Nat→Nat→Nat)
    (ht : ∀ z≤q,∀ j≤z, round (sum (q-z+1) (fun b=>read p (q-z) b*read old (j+b) j))=t z j)
    (hy : ∀ z≤q,∀ m≤z, round (sum (z+1) (fun j=>read (k.getD z #[]) m j*t z j))=y z m) :
    step q p k old=tab (q+1) (fun z=>tab (z+1) (y z)) := by
  unfold step
  apply tab_pair
  intro z hz
  have hz' : z≤q := by omega
  change tab (z+1) (fun m=> _) = _
  have he : tab (z+1) (fun j=>round (sum (q-z+1) (fun b=>read p (q-z) b*read old (j+b) j))) = tab (z+1) (t z) :=
    tab_pair _ (fun j hj=>ht z hz' j (by omega))
  rw [he]
  apply tab_pair
  intro m hm
  have he' : ∀ j, j ∈ List.range (z+1) → (tab (z+1) (t z)).getD j 0 = t z j := by
    intro j hj
    have hlen:=List.mem_range.mp hj
    simp [tab,Array.getD,hlen]
  have hh : sum (z+1) (fun j=>read (k.getD z #[]) m j*(tab (z+1) (t z)).getD j 0)
      = sum (z+1) (fun j=>read (k.getD z #[]) m j*t z j) := by
    unfold sum
    apply list_sum_congr
    intro j h
    rw [he' j h]
  rw [hh]
  exact hy z hz' m (by omega)

end ShrincsGolfCandidate.Sparse2928.Numeric.Lane
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Lane.dot_replay
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Lane.scalar_step
