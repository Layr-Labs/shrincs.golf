import ShrincsGolfCandidate.Sparse2928.Proof.SparseLocalSums
import ShrincsGolfCandidate.Sparse2928.Proof.SparseOwnerTransfer
namespace ShrincsGolfCandidate.Sparse2928
open ShrincsGolfCandidate.Bgs4.Security.BgsOccupancy (binomPmf)
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {I : Type*} [Fintype I]

theorem middle_word_card : wordCard middleShape=1190 := by
  let e : Exponents middleShape ≃ Fin 1190 := RankedWords.middle.symm
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

theorem terminal_word_card : wordCard terminalShape=442 := by
  let e : Exponents terminalShape ≃ Fin 442 := RankedWords.terminal.symm
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

noncomputable def middlePrice (m v : Nat) : ℚ := directIE middleShape m v / ((1190:ℚ)^(m+1)*15^(m-v))
noncomputable def terminalPrice (m v : Nat) : ℚ := directIE terminalShape m v / ((442:ℚ)^(m+1)*7^(m-v))

theorem middle_fiber_eq (t : Nibble) (v : Nat) (hv : v≤Fintype.card I) :
    localFiber (α:=I) t (rowWeight (g:=middleShape) t) v=
      binomPmf (1/16) (Fintype.card I) v*middlePrice (Fintype.card I) v := by
  let m:=Fintype.card I
  have wt:=weighted_fiber (I:=I) middleShape t v
  rw [middle_word_card,rowNumerator_eq_directIE middleShape t _ _] at wt
  have pmf:=binomPmf_inv_eq 15 m v hv
  norm_num at pmf
  change (16^m:ℚ)⁻¹*_=binomPmf (1/16) m v*_
  rw [pmf,middlePrice]
  change (16^m:ℚ)⁻¹*(∑r∈Finset.univ.filter (fun r:I→Edge middleShape=>(matching r t).card=v),rowWeight (g:=middleShape) t r)=_
  rw [wt]
  push_cast
  field_simp <;> dsimp [m] <;> ring

theorem end_fiber_eq (t : TerminalBranch) (v : Nat) (hv : v≤Fintype.card I) :
    SampleTape.finalFiber (I:=I) t v=binomPmf (1/8) (Fintype.card I) v*terminalPrice (Fintype.card I) v := by
  let m:=Fintype.card I
  have wt:=weighted_fiber (I:=I) terminalShape t v
  rw [terminal_word_card,rowNumerator_eq_directIE terminalShape t _ _] at wt
  have pmf:=binomPmf_inv_eq 7 m v hv
  norm_num at pmf
  change (8^m:ℚ)⁻¹*_=binomPmf (1/8) m v*_
  rw [pmf,terminalPrice]
  change (8^m:ℚ)⁻¹*(∑r∈Finset.univ.filter (fun r:I→Edge terminalShape=>(matching r t).card=v),rowWeight (g:=terminalShape) t r)=_
  rw [wt]
  push_cast
  field_simp <;> dsimp [m] <;> ring

end ShrincsGolfCandidate.Sparse2928
#print axioms ShrincsGolfCandidate.Sparse2928.middle_fiber_eq
#print axioms ShrincsGolfCandidate.Sparse2928.end_fiber_eq
