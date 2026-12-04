import ShrincsGolfCandidate.Sparse2928.Proof.SparsePositionMass
namespace ShrincsGolfCandidate.Sparse2928
open ShrincsGolfCandidate.Bgs4.Security.BgsOccupancy (binomPmf)
open Numeric RationalUnits
open scoped BigOperators

theorem pos_halves (q : Nat) (hq : 113≤q) : 2*posPMF (q+1) ≤ posPMF q := by
  by_cases h:q<life
  · let D:=(q+1)*(posSize-1)
    have dpos:0<D:=Nat.mul_pos (Nat.succ_pos _) (by decide)
    have b0: 2*(life-q)≤114*(posSize-1) :=
      (Nat.mul_le_mul_left 2 (Nat.sub_le _ _)).trans (by decide)
    have bd : 2*(life-q)≤D:=b0.trans (Nat.mul_le_mul_right _ (by omega))
    have hr:=pmf_ratio (posSize-1) life q h
    rw [show posSize-1+1=posSize by decide] at hr
    change posPMF (q+1)*((q+1:Nat):ℚ)*((posSize-1:Nat):ℚ) = posPMF q*((life-q:Nat):ℚ) at hr
    apply le_of_mul_le_mul_right _ (show (0:ℚ)<D by exact_mod_cast dpos)
    have hr':posPMF (q+1)*(D:ℚ)=posPMF q*((life-q:Nat):ℚ) := by simpa only [D,Nat.cast_mul,←mul_assoc] using hr
    calc
      _ = 2*(posPMF (q+1)*(D:ℚ)) := by ring
      _ = posPMF q*(2*((life-q:Nat):ℚ)) := by rw [hr'];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast bd) (posPMF_nonneg q)
  · have hp : posPMF (q+1)=0 := by simp [posPMF,binomPmf,Nat.choose_eq_zero_of_lt (show life<q+1 by omega)]
    rw [hp,mul_zero];exact posPMF_nonneg _

theorem tail_sequence (q n : Nat) (hq : 113≤q) : (∑i∈Finset.range n,posPMF (q+i))≤2*posPMF q := by
  induction n generalizing q with
  | zero => simpa using mul_nonneg (by norm_num : (0:ℚ)≤2) (posPMF_nonneg q)
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have h: (∑ i∈Finset.range n, posPMF (q+(i+1))) ≤2*posPMF (q+1) := by
      simpa only [Nat.add_right_comm q 1,Nat.add_assoc,Nat.add_comm 1] using ih (q+1) (by omega)
    simp only [Nat.add_zero]; exact (add_le_add (h.trans (pos_halves q hq)) (le_refl (posPMF q))).trans_eq (show posPMF q+posPMF q=2*posPMF q by ring)

set_option maxRecDepth 10000 in
private theorem local_tail : tail=2*mass 114 := by decide +kernel
attribute [local irreducible] Numeric.mass Numeric.inside Numeric.tail
theorem lifetime_forecast (F : Nat → ℚ) (r : Nat→Nat) (fnn : ∀q,0≤F q) (fone : ∀q,F q≤1) (hscore : ∀q<114,F q≤ interp (r q)) :
    (∑q∈Finset.range (life+1),posPMF q*F q) ≤ interp (Numeric.sum 114 (fun q => Numeric.round (mass q*r q))+tail) := by
  have main : (∑q∈Finset.range 114,posPMF q*F q) ≤ interp (Numeric.sum 114 (fun q => Numeric.round (mass q*r q))) := by
    unfold interp
    rw [sum_eq,Nat.cast_sum,Finset.sum_div]
    apply Finset.sum_le_sum;intro q hq
    have hr:=Finset.mem_range.mp hq
    have hm:=mass_upper q (hr.le.trans (by decide : 114≤life))
    have h:=mul_le_mul hm (hscore q hr) (fnn q) (interp_nonneg _)
    refine h.trans (le_trans (le_of_eq ?_) (interp_round _))
    unfold interp;push_cast;ring
  let n:=life+1-114
  have residual : (∑i∈Finset.range n,posPMF (114+i)*F (114+i)) ≤ interp tail := by
    calc
      _ ≤ ∑i∈Finset.range n,posPMF (114+i) := by
        apply Finset.sum_le_sum;intro i _
        simpa using mul_le_mul_of_nonneg_left (fone (114+i)) (posPMF_nonneg _)
      _ ≤ _ := tail_sequence 114 n (by decide)
      _ ≤ 2*interp (mass 114) := mul_le_mul_of_nonneg_left (mass_upper 114 (by decide)) (by norm_num)
      _ = _ := by rw [local_tail];unfold interp;push_cast;ring
  have eq : life+1=114+n := by decide
  rw [eq,Finset.sum_range_add]
  exact (add_le_add main residual).trans_eq (by unfold interp;push_cast;ring)



end ShrincsGolfCandidate.Sparse2928
#print axioms ShrincsGolfCandidate.Sparse2928.lifetime_forecast
