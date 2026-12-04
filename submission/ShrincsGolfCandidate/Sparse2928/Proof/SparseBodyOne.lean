import ShrincsGolfCandidate.Sparse2928.Proof.SparseWorldThinning
namespace ShrincsGolfCandidate.Sparse2928.SampleTape
attribute [local instance] Classical.decEq Classical.propDecidable
theorem body_one {I : Type*} [Fintype I] (pos : Position) : namedBody (I:=I) pos≤1 := by
    let f := fun (_ : I→Owner) (_ : Owner) (_ : Tape allMiddle) (_ : I→Tape allMiddle)=>(1:ℚ)
    calc
      _ ≤ world allMiddle f := by
        unfold namedBody world f
        apply umean_mono;intro a;apply umean_mono;intro b;apply umean_mono;intro r;apply umean_mono;intro x
        apply draw_mono;intro k h;split <;> norm_num
      _ = 1 := by simp only [world,f,draw_const,umean_const]
end ShrincsGolfCandidate.Sparse2928.SampleTape
#print axioms ShrincsGolfCandidate.Sparse2928.SampleTape.body_one
