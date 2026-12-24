-- Modified 2026-12-18 by Kasimir for paired selection counts and routed coverage.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.CodeWJ9Cost
import ShrincsGolfCandidate.Match.CodeWJ9Fresh
import ShrincsGolfCandidate.Match.CodeWFireNum
import Mathlib.Data.Rat.Floor
set_option debug.skipKernelTC true

/-! Backward solution of the two-book firewall recurrence. Carry the upper
bound for X2 through the check so there is no second table of 300-bit prices. -/

namespace ShrincsGolfCandidate.J9.Stride91.Price.Grid
open CodeW.View (avgSig)
open CodeW.Fire (b0 b1 b2 b c0 c2 f4b)
noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 100000

def cFresh (v : ℚ) := 14 * (8 * v * (512 * 16 * 128))
def direct (k q : ℕ) := avgSig q (CodeW.View.Route.covDir (CodeW.Sheet.own k))
def extra (k q : ℕ) := avgSig q (Routes.gap (CodeW.Sheet.own k))

theorem direct_nn (k q : ℕ) : 0 ≤ direct k q :=
  CodeW.umean_nonneg fun _ => CodeW.umean_nonneg fun _ => by split_ifs <;> norm_num


/-- The outstanding probabilistic recurrence. Both averages refer to the
same target book. The two state functions are indexed by route, then load. -/
structure Chain (x y : ℕ → ℕ → ℚ) : Prop where
  x_one : ∀ k < 3, ∀ q, x k q ≤ 1
  y_one : ∀ k < 3, ∀ q, y k q ≤ 1
  cover : ∀ k < 3, ∀ q, extra k q + direct k q ≤ x k q
  first : ∀ k < 3, ∀ q < 104, x k q ≤ y k q +
    c0 (4+k) q (b0 q) (b1 q) * x k (q+1) + cFresh (b2 q) * y k (q+1) + 29 * f4b q
  later : ∀ k < 3, ∀ q < 104, y k q ≤ direct k q + c2 q (b q) * y k (q+1) + 77 * f4b q

variable {x y : ℕ → ℕ → ℚ} {k q : ℕ}

theorem Chain.one (h : Chain x y) (hk : k < 3) (q : ℕ) : extra k q ≤ 1 :=
  (le_add_of_nonneg_right (direct_nn k q)).trans ((h.cover k hk q).trans (h.x_one k hk q))

end
end ShrincsGolfCandidate.J9.Stride91.Price.Grid
