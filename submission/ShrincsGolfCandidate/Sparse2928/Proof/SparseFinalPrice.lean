import ShrincsGolfCandidate.Sparse2928.Proof.SparseFinalFiber
namespace ShrincsGolfCandidate.Sparse2928.SampleTape
open scoped BigOperators
set_option maxRecDepth 7000
open ShrincsGolfCandidate.Bgs4.Security.BgsOccupancy (binomPmf average)
attribute [local instance] Classical.decEq Classical.propDecidable
variable {I : Type*} [Fintype I]

theorem mean_nonnegative {A : Type*} [Fintype A] (f : A→ℚ) (h : ∀x,0≤f x) : 0≤umean A f := by
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _=>h i)

theorem row_nonnegative {g : GuardShape} (e : Edge g) (r : I→Edge g) : 0≤rowWeight e r := by
  apply mean_nonnegative;intro w;apply mean_nonnegative;intro x;split <;> norm_num

noncomputable def middleModel (a : LocalPrices I) : LocalModel I where
  weight := fun M e r=>rowWeight (g:=middleShape) e r
  nonneg := fun M e r=>row_nonnegative (g:=middleShape) e r
  upper := a.mid
  upper_nonneg := a.mid_nn
  fiber := by simpa only [Fintype.card_coe] using a.middle_fiber

noncomputable def lastUpper (a : LocalPrices I) (_ m : Nat) : ℚ :=
  ∑v∈Finset.range (m+1),binomPmf (1/8) m v*a.ending m v

theorem final_nonnegative (a : LocalPrices I) (z m : Nat) : 0≤lastUpper a z m := by
  apply Finset.sum_nonneg;intro v _;apply mul_nonneg _ (a.ending_nn _ _);unfold binomPmf;positivity

theorem final_bounded (a : LocalPrices I) (p : I→Owner) (t : Owner) :
    endMass p t≤lastUpper a (sameRecent p t).card (sameOwner p t).card := by
  unfold endMass
  rw [←umean_const (A:=TerminalBranch) (lastUpper a (sameRecent p t).card (sameOwner p t).card)]
  apply umean_mono;intro e
  let M:=sameOwner p t
  have h := restrictMean (A:=TerminalBranch) M (fun r=>rowWeight (g:=terminalShape) e r)
  have v := finalFiber_sum (I:=M) e
  calc
    _ = _ := (umean_inst _ _ (fun _=>rfl)).trans h
    _ = _ := (umean_inst _ _ (fun _=>rfl)).trans v
    _ ≤ _ := by
      simp only [Fintype.card_coe]
      exact Finset.sum_le_sum (fun j hj=>a.end_fiber M e j hj)


end ShrincsGolfCandidate.Sparse2928.SampleTape
