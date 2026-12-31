import ShrincsGolfCandidate.S54W.Directed6
import ShrincsGolfCandidate.S54W.Windows
set_option debug.skipKernelTC true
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
end
end Pair54.Window
