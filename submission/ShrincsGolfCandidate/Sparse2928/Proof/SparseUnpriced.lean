import ShrincsGolfCandidate.Sparse2928.Proof.SparseConditional
namespace ShrincsGolfCandidate.Sparse2928
open ShrincsGolfCandidate.Bgs4.Security.BgsOccupancy (binomPmf average_eq_sum_binom)
open scoped BigOperators
open SampleTape
attribute [local instance] Classical.decEq Classical.propDecidable
variable {I : Type*} [Fintype I] {s : GuardShape}

theorem row_one [Nonempty (Exponents s)] (e : Edge s) (r : I→Edge s) : rowWeight e r≤1 := by
  calc
    rowWeight e r ≤ umean (Exponents s) (fun _=>umean (I→Exponents s) (fun _=>1)) := by
      apply umean_mono;intro w;apply umean_mono;intro x;split <;> norm_num
    _ = 1 := by simp only [umean_const]

theorem row_no_match (e : Edge s) (r : I→Edge s) (h : ∀ i,r i≠e) : rowWeight e r=0 := by
  have unusable (w : Exponents s) (x : I→Exponents s) : ¬localPass e r w x := by
    intro p;obtain ⟨i,hi⟩:=p (Fin.last s.depth)
    exact h i (show r i=e ∧ _ from by simpa [priorMeets,localRow] using hi).1
  simp only [rowWeight,unusable,if_false,umean,Finset.sum_const_zero,mul_zero]

theorem no_edge_match {E : Type*} [DecidableEq E] (e : E) (r : I→E)
    (h : (Finset.univ.filter (fun i=>r i=e)).card=0) : ∀i, r i≠e := by
  intro i hi
  have mem : i∈Finset.univ.filter (fun j=>r j=e) := by simp [hi]
  simp [Finset.card_eq_zero.mp h] at mem

theorem middle_zero (e : Nibble) : localFiber (α:=I) e (rowWeight (g:=middleShape) e) 0=0 := by
  unfold localFiber
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero;intro r hr
  exact row_no_match (s:=middleShape) e r (no_edge_match _ _ (Finset.mem_filter.mp hr).2)

theorem end_zero (e : TerminalBranch) : finalFiber (I:=I) e 0=0 := by
  unfold finalFiber
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero;intro r hr
  exact row_no_match (s:=terminalShape) e r (no_edge_match _ _ (Finset.mem_filter.mp hr).2)

theorem unrestricted_fiber (d : Nat) (e : Fin (d+1)) (v : Nat) (hv : v≤Fintype.card I) :
    (((d+1:Nat):ℚ)^(Fintype.card I))⁻¹ *
      (∑ _r ∈Finset.univ.filter (fun r:I→Fin (d+1)=>(Finset.univ.filter (fun i=>r i=e)).card=v),(1:ℚ))=
        binomPmf (1/((d+1:Nat):ℚ)) (Fintype.card I) v := by
  have h:=sum_leaves_card_eq_average d (ι:=I) e (fun j:Nat=>if j=v then (1:ℚ) else 0)
  rw [average_eq_sum_binom] at h
  rw [←Finset.sum_filter] at h
  simpa [mul_ite,Finset.mem_range.mpr (Nat.lt_succ_of_le hv),zpow_neg,zpow_natCast] using h

theorem middle_le_pmf (e : Nibble) (v : Nat) (hv : v≤Fintype.card I) :
    localFiber (α:=I) e (rowWeight (g:=middleShape) e) v≤binomPmf (1/16) (Fintype.card I) v := by
  rw [←show (1/((15+1:Nat):ℚ))=1/16 by norm_num,←unrestricted_fiber (I:=I) 15 e v hv]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun r _=>row_one (s:=middleShape) e r)) (by positivity)

theorem end_le_pmf (e : TerminalBranch) (v : Nat) (hv : v≤Fintype.card I) :
    finalFiber (I:=I) e v≤binomPmf (1/8) (Fintype.card I) v := by
  rw [←show (1/((7+1:Nat):ℚ))=1/8 by norm_num,←unrestricted_fiber (I:=I) 7 e v hv]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun r _=>row_one (s:=terminalShape) e r)) (by positivity)
end ShrincsGolfCandidate.Sparse2928
#print axioms ShrincsGolfCandidate.Sparse2928.middle_le_pmf
#print axioms ShrincsGolfCandidate.Sparse2928.end_le_pmf
