import ShrincsGolfCandidate.Sparse2928.Proof.NumericBand
namespace ShrincsGolfCandidate.Sparse2928.Numeric.Lane
open ShrincsGolfCandidate.Sparse2928.Numeric

def WeightsCorrect (q : Nat) (p : Mat) (pw : Vec) :=
  ∀ z≤q, ∀ j≤z, read p z j=word (pw.getD z 0) j

def KernelCorrect (q : Nat) (k : Tensor) (cols : Mat) :=
  ∀ z≤q, ∀ m≤z, ∀ j≤z, read (k.getD z #[]) m j=word (read cols z j) m

def StepInput (q : Nat) (pw rows ds tmp output : Vec) (cols : Mat) : Prop :=
  (∀ b≤q, DiagonalCorrect q b rows (ds.getD b 0)) ∧
  (∀ z≤q, BandCorrect (q-z+1) (z+1) (pw.getD (q-z) 0) (ds.getD · 0) (tmp.getD z 0)) ∧
  (∀ z≤q, BandCorrect (z+1) (z+1) (tmp.getD z 0) (read cols z) (output.getD z 0))

theorem mat_step {q : Nat} (hq : q≤113) (p : Mat) (k : Tensor)
    (pw rows ds tmp output : Vec) (cols : Mat) (hp : WeightsCorrect q p pw)
    (hk : KernelCorrect q k cols) (input : StepInput q pw rows ds tmp output cols) :
    step q p k (matrix q rows)=matrix q output := by
  obtain ⟨hd,ht,ho⟩:=input
  apply scalar_step q p k (matrix q rows)
    (fun z j=>word (tmp.getD z 0) j) (fun z m=>word (output.getD z 0) m)
  · intro z hz j hj
    have e:=checked_band (by omega : q-z+1≤114) _ _ (ht z hz) j (by omega)
    rw [←e]
    congr 1
    apply list_sum_congr
    intro b hb
    have bsmall:=List.mem_range.mp hb
    have hbq : b≤q:=by omega
    rw [hp _ (by omega) _ (by omega),read_matrix _ _ (by omega) (by omega)]
    rw [diagonal rows _ (hd b hbq) j (by omega)]
  · intro z hz m hm
    have e:=checked_band (by omega : z+1≤114) _ _ (ho z hz) m (by omega)
    rw [←e]
    congr 1
    apply list_sum_congr
    intro j hj
    have hjs:=List.mem_range.mp hj
    rw [hk _ hz _ hm _ (by omega),Nat.mul_comm]

end ShrincsGolfCandidate.Sparse2928.Numeric.Lane
#print axioms ShrincsGolfCandidate.Sparse2928.Numeric.Lane.mat_step
