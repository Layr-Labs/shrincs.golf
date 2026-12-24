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

theorem diagonal_le {q : ℕ} (U : ℕ) (s : Bool) (a : Marks q) :
    heads U s s a a True ≤ heads U s s a a False := by
  rw [← heads_eq,← heads_eq]
  refine umean_mono fun w => umean_mono fun i => sum_le_sum fun j _ => ?_
  have E (f : Faces → ℚ) : ticket (True ∧ j = i) (f i) (f j) ≤
      ticket (False ∧ j = i) (f i) (f j) := by
    simp only [ticket,false_and,if_false,true_and]
    by_cases H : j = i
    · rw [if_pos H,H]
      exact mul_self_nonneg _
    rw [if_neg H]
  exact E (facePrice U s a w)

variable {U q s : ℕ}

theorem square_bound {f : Bool → Table}
    (H : ∀ i (a : Marks q), heads U i i a a False ≤ one s (f i) (population a))
    (d : Fin 4) (i j : Bool) (hd : valid U d i j) (a b : Marks q) (h : relation d a b) :
    heads U i j a b (d = 0) ≤
      Fixed.val s (fetch (squares f d i j) (population a) (population b)) := by
  have E : heads U i j a b (d = 0) ≤ heads U i j a b False := by
    by_cases hd0 : d = 0
    · subst d
      have hb := equal h
      have hj := hd.2 (by decide)
      subst b j
      rw [show ((0:Fin 4) = 0) = True by simp]
      exact diagonal_le _ _ _
    rw [show (d = 0) = False by simp [hd0]]
  refine E.trans (Fixed.root_price _ ?_)
  have K := Weighted.heads_sq U i j a b
  have B := cap_product K (Weighted.heads_nn _ _ _ _ _) (Weighted.heads_nn _ _ _ _ _)
    (H i a) (H j b)
  rw [one,one,Fixed.mul] at B
  exact B

noncomputable def held (U q : ℕ) (s : Bool) : Table := fun a b c =>
  if a = 0 then 0 else Weighted.arriveAt U q s a b c

theorem weighted [NeZero U] (hu : Pair54.Lane.Route U) (hq : q < 8)
    {w : ℕ} (h : collect U (run U q (squares (held U q))) * 2^196 ≤
      w * (U*(64^q*Weighted.scale))) :
    products U q ≤ (w : ℚ) / 2^196 :=
  final hu _ (square_bound (f := held U q) (s := Weighted.scale)
    (fun t a => Weighted.face_upper hq U t a)) h (by decide)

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

theorem q5u16 : products 16 5 ≤ (259466033183911 : ℚ) / 2^196 :=
  weighted (by unfold Pair54.Lane.Route; decide : Pair54.Lane.Route 16) (by decide)
    (by decide +kernel)

theorem q5u32 : products 32 5 ≤ (55255288018432 : ℚ) / 2^196 :=
  weighted (by unfold Pair54.Lane.Route; decide : Pair54.Lane.Route 32) (by decide)
    (by decide +kernel)

theorem q5u64 : products 64 5 ≤ (14784739014540 : ℚ) / 2^196 :=
  weighted (by unfold Pair54.Lane.Route; decide : Pair54.Lane.Route 64) (by decide)
    (by decide +kernel)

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

theorem q6u16 : products 16 6 ≤ (1548660434433700 : ℚ) / 2^196 :=
  weighted (by unfold Pair54.Lane.Route; decide : Pair54.Lane.Route 16) (by decide)
    (by decide +kernel)

theorem q6u32 : products 32 6 ≤ (306015034511466 : ℚ) / 2^196 :=
  weighted (by unfold Pair54.Lane.Route; decide : Pair54.Lane.Route 32) (by decide)
    (by decide +kernel)

theorem q6u64 : products 64 6 ≤ (81544063655328 : ℚ) / 2^196 :=
  weighted (by unfold Pair54.Lane.Route; decide : Pair54.Lane.Route 64) (by decide)
    (by decide +kernel)

end Root

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
