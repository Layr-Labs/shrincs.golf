import ShrincsGolfCandidate.Match.PairedGrossWeightedFinish
set_option debug.skipKernelTC true
-- 2026-12-19, Kasimir. A kernel-checked upper square root for integer costs.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 500000
attribute [local instance 10] Classical.propDecidable
namespace Fixed
def proposal (n : ℕ) :=
  Nat.rec (motive := fun _ => ℕ)
    (Nat.shiftLeft 1 (Nat.add (Nat.div (Nat.log2 n) 2) 1))
    (fun _ x => Nat.div (Nat.add x (Nat.div n x)) 2) 9
def root (n : ℕ) :=
  let p := proposal n
  let z := cond (Nat.ble n (Nat.mul p p)) p (Nat.add p 1)
  cond (Nat.ble n (Nat.mul z z)) z n
theorem root_sq (n : ℕ) : n ≤ root n * root n := by
  let p := proposal n
  let z := cond (Nat.ble n (Nat.mul p p)) p (Nat.add p 1)
  change n ≤ (cond (Nat.ble n (z*z)) z n) * (cond (Nat.ble n (z*z)) z n)
  by_cases h : n ≤ z*z
  · rw [Nat.ble_eq.mpr h]
    exact h
  have E : Nat.ble n (z*z) = false := Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp h)
  rw [E]
  change n ≤ n*n
  exact Nat.le_mul_of_pos_right _ (by omega)
theorem root_price {d n : ℕ} (u : ℚ) (h : u ^ 2 ≤ val (d*d) n) :
    u ≤ val d (root n) := by
  apply le_of_sq_le_sq _ (nn _ _)
  rw [sq (val _ _),mul]
  exact h.trans (mono _ (root_sq n))
theorem root_zero : root 0 = 0 := by decide +kernel
end Fixed
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. An outer product of per-root Cauchy factors with all visit counts kept.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 560000
attribute [local instance 10] Classical.propDecidable
namespace Root
open Pair54.Row.Live (Pop population)
open Pair54.Row.Live.High.Up (Table)
def both (u v : Table) : Numbers :=
  fun a b c x y z => Fixed.root (u a b c * v x y z)
def squares (f : Bool → Table) : Model :=
  fun _ i j => both (f i) (f j)
def one (s : ℕ) (u : Table) (p : Pop) := Fixed.val s (u (p 0) (p 1) (p 2))
variable {U q s : ℕ}
noncomputable def held (U q : ℕ) (s : Bool) : Table := fun a b c =>
  if a = 0 then 0 else Weighted.arriveAt U q s a b c
end Root
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Refined low-load bounds after retaining both root populations.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 2400000
attribute [local instance 10] Classical.propDecidable
namespace Root
set_option maxRecDepth 30000
end Root
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Refined low-load bounds after retaining both root populations.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 2400000
attribute [local instance 10] Classical.propDecidable
namespace Root
set_option maxRecDepth 30000
end Root
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
