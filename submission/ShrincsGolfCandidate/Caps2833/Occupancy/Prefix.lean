import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Range
import Init.Omega

set_option Elab.async false
namespace F5Caps2833.Occupancy.Prefix
open scoped BigOperators
set_option autoImplicit false

/-- An inclusive lower window, clipped at the left face of a grid axis. -/
def window (w:Nat→Nat) (n i:Nat) := ∑k∈Finset.range n,if k≤ i then w (i-k) else 0
theorem window_add (w:Nat→Nat) (m n i:Nat) :
 window w (m+n) i=window w m i+(if m≤ i then window w n (i-m) else 0) := by
   simp only [window,Finset.sum_range_add]
   apply congrArg (_+·)
   by_cases h:m≤ i
   · rw [if_pos h]
     apply Finset.sum_congr rfl;intro k _
     have hk : m+k≤ i ↔ k≤ i-m := by omega
     exact if_congr hk (congrArg w (by omega)) rfl
   · rw [if_neg h]
     apply Finset.sum_eq_zero;intro k _
     exact if_neg (by omega)

theorem doubled (w:Nat→Nat) (m i:Nat) :
 window w (2*m) i=window w m i+(if m≤ i then window w m (i-m) else 0) := by
   rw [show 2*m=m+m by omega];exact window_add w m m i

theorem packed_target_bound (w:Nat→Nat) (m i:Nat) (h:window w (2*m) i<2^17) :
 window w m i+(if m≤ i then window w m (i-m) else 0)<2^17 := doubled w m i ▸ h
#print axioms doubled
end F5Caps2833.Occupancy.Prefix
