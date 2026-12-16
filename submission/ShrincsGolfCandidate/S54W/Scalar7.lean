-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Directed6
import ShrincsGolfCandidate.S54W.Windows
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace Pair54.Window
open Clip
noncomputable section

def scaled (s n : Nat) : ℚ := (n : ℚ) / s
def rounds (unit : Nat) (x y : ℚ) : Prop :=
  ∃ k : Nat, y = (k : ℚ)/unit ∧ x*unit ≤ k ∧ (k : ℚ) < x*unit+1

theorem up_bounds (n d : Nat) (hd : 0 < d) :
    (n : ℚ)/d ≤ up n d ∧ (up n d : ℚ) < (n : ℚ)/d + 1 := by
  have hn : n ≤ up n d * d := by
    have h := Nat.mod_add_div (n+d-1) d
    have h' := Nat.mod_lt (n+d-1) hd
    unfold up
    rw [Nat.mul_comm]
    omega
  have hm : up n d * d < n + d :=
    (Nat.div_mul_le_self (n+d-1) d).trans_lt (by omega)
  have D : (0 : ℚ) < d := by exact_mod_cast hd
  refine ⟨(div_le_iff₀ D).2 (by exact_mod_cast hn), ?_⟩
  apply (mul_lt_mul_iff_left₀ D).mp
  rw [add_mul, div_mul_cancel₀ _ D.ne', one_mul]
  exact_mod_cast hm

def scalar (r d c a b w firewall limit h l p : ℚ) : Prop :=
  ∃ f e : ℚ, rounds (10^6) (r*firewall) f ∧
    0 < d ∧ r*a < c ∧ h ≤ a ∧ 0 ≤ r*(a-h)+d-c ∧
    2*(r*(a-h)+d-c)+r*h ≤ 4*d ∧ r*w+f ≤ 2*c ∧
    rounds (10^12) (r*(b+h+l) +
      (r^2*p+(r*a)^2/10^6+(r*(a-h)+d-c)^2)/(4*d)+f) e ∧ e ≤ limit

theorem scalar_of_bill {s r d c a b w z limit h l p : Nat}
    (ok : bill s r d c a b w z limit h l p = true) :
    scalar (scaled s r) (scaled s d) (scaled s c) (scaled s a) (scaled s b)
      (scaled s w) (scaled s z) (scaled s limit) (scaled s h) (scaled s l) (scaled s p) := by
  let k := up (r*z*10^6) (s^2)
  let f := k*(s/10^6)
  let u := r*(a-h)+d*s
  let v := u-c*s
  let x := r*(b+h+l)+f*s
  let n := (4*d*x*s+r^2*p*s+v^2)*10^6+(r*a)^2
  let t := 4*d*s^3*10^6
  let j := up (n*10^12) t
  simp only [bill, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hd,hs⟩,hm⟩,hra⟩,hha⟩,hu⟩,hv⟩,hw⟩,hl⟩ := ok
  change c*s ≤ u at hu
  change 2*v+r*h ≤ 4*d*s at hv
  change r*w+f*s ≤ 2*c*s at hw
  change j*s ≤ limit*10^12 at hl
  have S : (0 : ℚ) < s := by exact_mod_cast hs
  have D : (0 : ℚ) < d := by exact_mod_cast hd
  have hf : (f : ℚ)/s = (k : ℚ)/10^6 := by
    apply (div_eq_div_iff S.ne' (by norm_num)).2
    exact_mod_cast (show f*10^6 = k*s by
      unfold f
      rw [mul_assoc, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm)])
  have he : (v : ℚ) = (r : ℚ)*(a-h)+d*s-c*s := by
    unfold v
    rw [Nat.cast_sub hu]
    unfold u
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hha, Nat.cast_mul, Nat.cast_mul]
  unfold scaled
  have shift : (r : ℚ)/s*(a/(s : ℚ)-h/(s : ℚ))+d/(s : ℚ)-c/(s : ℚ) = v/(s : ℚ)^2 := by
    rw [he]
    field_simp
  refine ⟨(f : ℚ)/s,(j : ℚ)/10^12,⟨k,hf,?_⟩,div_pos D S,?_,?_,?_,?_,?_,⟨j,rfl,?_⟩,?_⟩
  · have eq : ((r : ℚ)/s*(z/(s : ℚ)))*↑(10^6 : Nat) = ↑(r*z*10^6 : Nat)/↑(s^2 : Nat) := by
      push_cast
      field_simp
    rw [eq]
    exact up_bounds _ _ (by positivity)
  · field_simp
    rw [Nat.mul_comm c s] at hra
    exact_mod_cast hra
  · exact (div_le_div_of_nonneg_right (by exact_mod_cast hha) S.le)
  · rw [shift]
    positivity
  · rw [shift]
    have bound : 2*(v : ℚ)+r*h ≤ 4*d*s := by exact_mod_cast hv
    field_simp
    linarith only [bound]
  · have bound : (r : ℚ)*w+f*s ≤ 2*c*s := by exact_mod_cast hw
    field_simp
    linarith only [bound]
  · rw [shift]
    have eq : ((r : ℚ)/s*(b/(s : ℚ)+h/(s : ℚ)+l/(s : ℚ)) +
        (((r : ℚ)/s)^2*(p/(s : ℚ))+((r : ℚ)/s*(a/(s : ℚ)))^2/10^6+
          ((v : ℚ)/(s : ℚ)^2)^2)/(4*(d/(s : ℚ)))+f/(s : ℚ))*↑(10^12 : Nat) =
        ↑(n*10^12 : Nat)/(t : ℚ) := by
      unfold n t x
      push_cast
      field_simp
      ring
    rw [eq]
    exact up_bounds _ _ (by unfold t; positivity)
  · exact (div_le_div_iff₀ (by norm_num) S).2 (by exact_mod_cast hl)
end
end Pair54.Window
