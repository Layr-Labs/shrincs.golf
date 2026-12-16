-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CodeWSplitDef
set_option Elab.async false
set_option maxHeartbeats 1500000
namespace Pair54.Loss
open ShrincsGolfCandidate.CodeW
noncomputable section

def weight (t x : ℚ) : ℚ := if x ≤ t then 1 else t/x

theorem clip_id {t x : ℚ} (ht : 0 ≤ t) :
    (0 ≤ weight t x ∧ weight t x ≤ 1) ∧ weight t x * x = min x t := by
  unfold weight
  split
  next h => simp [min_eq_left h]
  next h =>
    have htx := lt_of_not_ge h
    have hx := lt_of_le_of_lt ht htx
    exact ⟨⟨div_nonneg ht hx.le, (div_le_one hx).2 htx.le⟩,
      (div_mul_cancel₀ _ hx.ne').trans (min_eq_right htx.le).symm⟩

def gap (t x y : ℚ) := x*y - min x t * min y t

-- A restricted product z may omit openings on either arm.
theorem restricted {t x y z : ℚ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : z ≤ x*y) :
    max 0 (z - if 0 < z then t^2 else 0) ≤ gap t x y := by
  have hn := sub_nonneg.mpr (mul_le_mul (min_le_left x t) (min_le_left y t)
    (le_min hy ht) hx)
  refine max_le hn ?_
  split
  next =>
    refine sub_le_sub hz ?_
    rw [sq]
    exact mul_le_mul (min_le_right x t) (min_le_right y t) (le_min hy ht) ht
  next h => rw [sub_zero]; exact le_trans (le_of_not_gt h) hn

-- One partition cell, with lower product m and upper positive mass p.
theorem pooled {ι : Type} (s : Finset ι) (w x y z : ι → ℚ) {t m p : ℚ}
    (ht : 0 ≤ t) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i)
    (hz : ∀ i ∈ s, z i ≤ x i*y i)
    (hm : m ≤ ∑ i ∈ s, w i*z i)
    (hp : (∑ i ∈ s, if 0 < z i then w i else 0) ≤ p) :
    max 0 (m - t^2*p) ≤ ∑ i ∈ s, w i * gap t (x i) (y i) := by
  have one := fun i hi => restricted ht (hx i hi) (hy i hi) (hz i hi)
  refine max_le (Finset.sum_nonneg fun i hi =>
    mul_nonneg (hw i hi) ((le_max_left _ _).trans (one i hi))) ?_
  refine le_trans (sub_le_sub hm (mul_le_mul_of_nonneg_left hp (sq_nonneg t))) ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have step := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (one i hi)) (hw i hi)
  rw [mul_sub] at step
  by_cases h : 0 < z i
  · simpa only [if_pos h, mul_comm (t^2) (w i)] using step
  · simpa only [if_neg h, mul_zero] using step

variable {U q : Nat} [NeZero U]
abbrev Draw (q : Nat) := Fin q → Choice
abbrev Cost (U q : Nat) := Draw q → Pth U → Pth U → ℚ
def off (f : Cost U q) : ℚ :=
  umean (Draw q) fun H => umean (Pth U) fun p =>
    ∑ r : Pth U, if r = p then 0 else f H p r

omit [NeZero U] in
theorem off_add (f g : Cost U q) :
    off (fun H p r => f H p r + g H p r) = off f + off g := by
  unfold off
  rw [← umean_add]
  apply umean_congr
  intro H
  rw [← umean_add]
  apply umean_congr
  intro p
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => by by_cases h : r = p <;> simp [h]

def X (H : Draw q) (p : Pth U) := pathCov U (Set.range H) p
def owner2 (p : Pth U) := child 1 (child 0 p.1.val (p.2 0).val) (p.2 1).val
-- These are supersets of the selected families. No loss on the diagonal enters off.
def fork (t : ℚ) : Cost U q := fun H p r =>
  if p.2 13 = r.2 13 then 0 else gap t (X H p) (X H r)
def early (t : ℚ) : Cost U q := fun H p r =>
  if p.2 13 = r.2 13 ∧ owner2 p = owner2 r then gap t (X H p) (X H r) else 0
def late (t : ℚ) : Cost U q := fun H p r =>
  if p.2 13 = r.2 13 ∧ owner2 p ≠ owner2 r then gap t (X H p) (X H r) else 0

def clipped (t : ℚ) : Cost U q := fun H p r => min (X H p) t * min (X H r) t
theorem decompose (t : ℚ) (H : Draw q) (p r : Pth U) :
    clipped t H p r + fork t H p r + early t H p r + late t H p r =
    X H p * X H r := by
  by_cases h : p.2 13 = r.2 13 <;> by_cases k : owner2 p = owner2 r <;>
    simp [clipped, fork, early, late, gap, h, k]

theorem split_of_losses {t h l raw f a b : ℚ} (ht : 0 ≤ t)
    (mh : umean (Draw q) (fun H => umean (Pth U) fun p => X H p - min (X H p) t) ≤ h)
    (ml : umean (Draw q) (fun H => umean (Pth U) fun p => min (X H p) t ^ 2) ≤ l)
    (mp : PairLe U q raw)
    (mf : f ≤ off (U := U) (q := q) (fork t))
    (ma : a ≤ off (U := U) (q := q) (early t))
    (mb : b ≤ off (U := U) (q := q) (late t)) :
    SplitLe U q h l (raw-f-a-b) := by
  refine ⟨fun H p => weight t (X H p), fun _ _ => (clip_id ht).1, ?_, ?_, ?_⟩
  · refine le_trans (le_of_eq (umean_congr fun H => umean_congr fun p => ?_)) mh
    change (1-weight t (X H p)) * X H p = _
    rw [sub_mul, one_mul, (clip_id ht).2]
  · refine le_trans (le_of_eq (umean_congr fun H => umean_congr fun p => ?_)) ml
    exact congrArg (fun z : ℚ => z ^ 2) (clip_id ht).2
  · have total : off (U := U) (q := q) (clipped t) + off (fork t : Cost U q) +
        off (early t : Cost U q) + off (late t : Cost U q) ≤ raw := by
      rw [← off_add, ← off_add, ← off_add]
      exact le_trans (le_of_eq (congrArg (off (U := U) (q := q))
        (funext fun H => funext fun p => funext fun r => decompose t H p r))) mp
    have goal : off (clipped t : Cost U q) ≤ raw-f-a-b := by linarith
    refine le_trans (le_of_eq (umean_congr fun H => umean_congr fun p =>
      Finset.sum_congr rfl fun r _ => ?_)) goal
    by_cases hr : r = p
    · simp [hr]
    simp only [if_neg hr]
    exact congrArg₂ (· * ·) (clip_id (x := X H p) ht).2 (clip_id (x := X H r) ht).2
end
end Pair54.Loss
