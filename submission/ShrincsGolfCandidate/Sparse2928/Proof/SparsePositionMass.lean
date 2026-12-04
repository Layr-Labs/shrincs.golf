import ShrincsGolfCandidate.Sparse2928.Proof.SparseScalarStep
namespace ShrincsGolfCandidate.Sparse2928
open ShrincsGolfCandidate.Bgs4.Security.BgsOccupancy (binomPmf divCeil_spec)
open RationalUnits
open Numeric
open scoped BigOperators

def posSize : Nat := 2^36
def life : Nat := 2^40
noncomputable def posPMF (q : Nat) : ℚ := binomPmf (1/(posSize:ℚ)) life q

theorem posPMF_nonneg (q : Nat) : 0≤posPMF q := bin_nonneg posSize life q (by decide)

/-- Adjacent atoms, with symbolic probability and lifetime to avoid computing
the exponentially large denominator. -/
theorem pmf_ratio (d n k : Nat) (hk:k<n) :
    binomPmf (1/((d+1:Nat):ℚ)) n (k+1) * ((k+1:Nat):ℚ) * d =
    binomPmf (1/((d+1:Nat):ℚ)) n k * ((n-k:Nat):ℚ) := by
  rw [binomPmf_inv_eq _ _ _ (by omega),binomPmf_inv_eq _ _ _ (by omega)]
  have h : (n.choose (k+1):ℚ)*(k+1:Nat)=(n.choose k:ℚ)*(n-k:Nat) := by exact_mod_cast Nat.choose_succ_right_eq n k
  have ex : d^(n-k) = d^(n-(k+1))*d := by rw [←pow_succ,show n-(k+1)+1=n-k by omega]
  rw [ex];push_cast
  push_cast at h
  rw [show (↑(n.choose (k+1)) * (d:ℚ)^(n-(k+1)) / ((d:ℚ)+1)^n * (k+1) * d) =
       (↑(n.choose (k+1))*(k+1))*((d:ℚ)^(n-(k+1))*d / ((d:ℚ)+1)^n) by ring,h]
  ring

theorem init_iter_bound (k : Nat) : (1-(1:ℚ)/posSize)^(2^k) ≤ interp
    ((fun x : Nat=>Numeric.round (x*x))^[k] (ceilDiv (unit*(posSize-1)) posSize)) := by
  have hd : (0:ℚ)<posSize := by decide
  have hn : (0:ℚ)≤1-(1:ℚ)/posSize := by norm_num [posSize]
  induction k with
  | zero =>
    simp only [pow_zero,pow_one,Function.iterate_zero_apply,interp]
    rw [le_div_iff₀ unit_pos]
    have h:=divCeil_spec (unit*(posSize-1)) posSize (by decide)
    norm_num [posSize,unit,ceilDiv,Bgs4.Security.BgsOccupancy.divCeil] at h ⊢
  | succ k ih =>
    rw [Function.iterate_succ_apply',pow_succ,mul_two,pow_add]
    have h:=mul_le_mul ih ih (pow_nonneg hn _) (interp_nonneg _)
    refine h.trans (le_trans (le_of_eq ?_) (interp_round _))
    unfold interp;push_cast;ring

theorem mass_upper (q : Nat) (hq:q≤life) : posPMF q ≤ interp (mass q) := by
  induction q with
  | zero =>
    simpa only [posPMF,binomPmf,Nat.choose_zero_right,Nat.cast_one,pow_zero,one_mul,Nat.sub_zero,life,mass,initMass,posSize] using init_iter_bound 40
  | succ k ih =>
    have hk:k<life:=by omega
    have h:=pmf_ratio (posSize-1) life k hk
    have hD:posSize-1+1=posSize := by decide
    rw [hD] at h
    change posPMF (k+1)*((k+1:Nat):ℚ)*((posSize-1:Nat):ℚ) = posPMF k*((life-k:Nat):ℚ) at h
    let den:=(k+1)*(posSize-1)
    have hd:0<den:=Nat.mul_pos (Nat.succ_pos _) (by decide)
    have hr : posPMF (k+1) = posPMF k * ((life-k:Nat):ℚ)/(den:ℚ) := by
      rw [eq_div_iff (by exact_mod_cast hd.ne')];simpa only [den,Nat.cast_mul,←mul_assoc] using h
    rw [hr]
    have h1:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (ih (by omega)) (Nat.cast_nonneg (life-k) : (0:ℚ)≤_)) (Nat.cast_nonneg den)
    have h2:=div_le_div_of_nonneg_right (divCeil_spec (mass k*(life-k)) den hd) unit_pos.le
    refine h1.trans (le_trans (le_of_eq ?_) h2)
    unfold interp;push_cast;ring

end ShrincsGolfCandidate.Sparse2928
#print axioms ShrincsGolfCandidate.Sparse2928.mass_upper
