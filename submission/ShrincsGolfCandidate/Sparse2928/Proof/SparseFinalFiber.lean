import ShrincsGolfCandidate.Sparse2928.Proof.SparseTapeLaw
namespace ShrincsGolfCandidate.Sparse2928.SampleTape
open scoped BigOperators
open ShrincsGolfCandidate.Bgs4.Security.BgsOccupancy (binomPmf average)
attribute [local instance] Classical.decEq Classical.propDecidable
variable {I : Type*} [Fintype I]

noncomputable def finalHits (e : TerminalBranch) (r : I→TerminalBranch) :=
  (Finset.univ.filter fun i=>r i=e).card

noncomputable def finalFiber (e : TerminalBranch) (v : Nat) : ℚ :=
  (8 ^ Fintype.card I : ℚ)⁻¹ * ∑ r ∈ Finset.univ.filter (fun r : I→TerminalBranch=>finalHits e r=v),
    rowWeight (g:=terminalShape) e r

theorem finalFiber_sum (e : TerminalBranch) :
    umean (I→TerminalBranch) (rowWeight (g:=terminalShape) e) =
      ∑ v∈Finset.range (Fintype.card I+1),finalFiber (I:=I) e v := by
  simp only [umean,finalFiber,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,←Finset.mul_sum]
  congr 1
  exact (Finset.sum_fiberwise_of_maps_to (g:=fun r : I→TerminalBranch=>finalHits e r)
    (t:=Finset.range (Fintype.card I+1))
    (fun r _=>Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _))) _).symm

/-- Finite local counting has two independent interfaces. The middle row takes
a nibble and five guard words; the final row takes a triple and four guard words. -/
structure LocalPrices (I : Type*) [Fintype I] where
  mid : Nat→Nat→ℚ
  ending : Nat→Nat→ℚ
  mid_nn : ∀m v,0≤mid m v
  ending_nn : ∀m v,0≤ending m v
  middle_fiber : ∀ (M : Finset I) e v,v∈Finset.range (M.card+1)→
    localFiber (α:=M) e (rowWeight (g:=middleShape) e) v≤binomPmf (1/16) M.card v*mid M.card v
  end_fiber : ∀ (M : Finset I) e v,v∈Finset.range (M.card+1)→
    finalFiber (I:=M) e v≤binomPmf (1/8) M.card v*ending M.card v


end ShrincsGolfCandidate.Sparse2928.SampleTape
