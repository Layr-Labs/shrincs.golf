-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Clip.Mean.Table
import ShrincsGolfCandidate.CamusA156.Clip.RouteBase
import ShrincsGolfCandidate.CamusText.MathBlocks

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
set_option exponentiation.threshold 1024

noncomputable section
namespace A156.ClipClosed.Refunds
open A156.C4 (Owner)
open A156.G2.ClipBridge A156.G2.ClipBridge.Pop
open A156.G2.ClipBridge.Pop.Weights A156.G2.Thinning
open A156.G2.Consumer A156.C4Gates A156.Price A156.G2.Lift



/-! A localized route to the aggregate clipping inequality. The list entries
are required savings in millionths of the proved first-moment caps.
A nonzero entry still needs its own price proof. Paying the entire cap
suffices outside the indicated 34 cases. -/

def required16 : List Nat :=
  [855976, 832800, 809557, 787269, 766332, 746612, 727029, 707421, 687777, 668003, 648440, 628821, 609369, 590024, 570486, 550770, 530941, 511002, 490494, 469599, 447671, 424916, 400520]

def required32 : List Nat :=
  [890645, 871038, 850793, 831285, 812665, 794368, 776351, 758139, 739258, 720496, 701659, 682784, 663825, 644924, 625393, 606322, 587092, 568026, 548718, 529514, 509994, 490365, 469939]

def active (g : Owner) (q : Nat) : Prop := g ≠ .u64 ∧ 6 ≤ q ∧ q ≤ 28

instance (g : Owner) (q : Nat) : Decidable (active g q) := by unfold active; infer_instance

def fraction (g : Owner) (q : Nat) :=
  if active g q then (if g = .u16 then required16 else required32).getD (q-6) 0 else 0

def prices : Table := First.supply First.raw meanTable
def rawCap (g : Owner) (q : Nat) := factor g * values prices g q
def required (g : Owner) (q : Nat) := rawCap g q * ((fraction g q : ℚ) / 1000000)
def net (g : Owner) (q : Nat) := rawCap g q - required g q
def charges : Table := fun g q => roundUp (net g q)

set_option maxHeartbeats 0 in
theorem a156_margin_le : marginTotal charges ≤ marginAllowance := by decide +kernel

def DiscountRows : Prop :=
  ∀ g q, active g q → localPrice g q + required g q ≤ rawCap g q

theorem net_upper (m : MeanRows prices) (d : DiscountRows) (g : Owner) (q : Nat)
    (l : 1 ≤ q) (r : q ≤ 28) : localPrice g q ≤ net g q := by
  unfold net
  by_cases h : active g q
  · exact le_sub_iff_add_le.mpr (d g q h)
  have he : required g q = 0 := by simp [required,fraction,h]
  rw [he,sub_zero]
  exact (localPrice_le_factor_mean g r).trans (mul_le_mul_of_nonneg_left (m g q l r) (factor_nn g))

theorem price_rows (m : MeanRows prices) (d : DiscountRows) : MarginRows charges := by
  intro g q l r
  have h := net_upper m d g q l r
  exact h.trans (round_interval ((nonneg_price g q r).trans h)).1

theorem margin (m : MeanRows prices) (d : DiscountRows) : Grid exactMargin marginLimit :=
  margin_grid charges (price_rows m d) a156_margin_le

end A156.ClipClosed.Refunds

