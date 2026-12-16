-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Directed6
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 512
namespace Pair54.Loss
open ShrincsGolfCandidate.CodeW
noncomputable section
variable {U q : Nat} [NeZero U]

omit [NeZero U] in
theorem off_mono {f g : Cost U q} (h : ∀ H p r, f H p r ≤ g H p r) :
    off f ≤ off g := by
  refine umean_mono fun H => umean_mono fun p => Finset.sum_le_sum fun r _ => ?_
  by_cases e : r = p
  · simp [e]
  · simpa only [if_neg e] using h H p r

omit [NeZero U] in
theorem off_nn {f : Cost U q} (h : ∀ H p r, 0 ≤ f H p r) : 0 ≤ off f := by
  refine umean_nonneg fun H => umean_nonneg fun p => Finset.sum_nonneg fun r _ => ?_
  split
  · exact le_rfl
  · exact h H p r

omit [NeZero U] in
theorem off_mul (c : ℚ) (f : Cost U q) :
    off (fun H p r => c * f H p r) = c * off f := by
  unfold off
  rw [← umean_mul_left]
  apply umean_congr
  intro H
  rw [← umean_mul_left]
  apply umean_congr
  intro p
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by by_cases e : r = p <;> simp [e]

def spend (t : ℚ) (w : Cost U q) : Cost U q :=
  fun H p r => w H p r * gap t (X H p) (X H r)

-- A class may use any fraction of the remaining mass of a particular
-- ordered pair. Both moment inequalities must use the same w and z.
def Counts : List Nat → Cost U q → Prop
  | [], left => ∀ H p r, 0 ≤ left H p r
  | n :: ns, left => ∃ w z : Cost U q,
    (∀ H p r, 0 ≤ w H p r) ∧
    (∀ H p r, z H p r ≤ X H p * X H r) ∧
    units 256 (n % 2^264) ≤ off (fun H p r => w H p r * z H p r) ∧
    off (fun H p r => if 0 < z H p r then w H p r else 0) ≤ units 256 (n >>> 264) ∧
    Counts ns (fun H p r => left H p r - w H p r)

theorem spend_nn {t : ℚ} (ht : 0 ≤ t) {w : Cost U q}
    (hw : ∀ H p r, 0 ≤ w H p r) : 0 ≤ off (spend t w) := by
  refine off_nn fun H p r => mul_nonneg (hw H p r) ?_
  exact sub_nonneg.mpr (mul_le_mul (min_le_left _ _) (min_le_left _ _)
    (le_min (pathCov_nn _ _ _) ht) (pathCov_nn _ _ _))

theorem counted {a b : Nat} {xs : List Nat} {left : Cost U q}
    (hc : Counts xs left) :
    total a b xs ≤ off (spend ((a : ℚ)/b) left) := by
  let t := (a : ℚ)/b
  have ht : 0 ≤ t := by unfold t; positivity
  induction xs generalizing left with
  | nil =>
    rw [Counts] at hc
    exact spend_nn ht hc
  | cons n ns ih =>
    rw [Counts] at hc
    obtain ⟨w,z,hw,hz,hm,hp,rest⟩ := hc
    have one : credit a b n ≤ off (spend t w) := by
      refine max_le (spend_nn ht hw) (sub_le_iff_le_add.mpr ?_)
      refine hm.trans (le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (sq_nonneg t))))
      rw [← off_mul, ← off_add]
      refine off_mono fun H p r => ?_
      have h := restricted ht (pathCov_nn U (Set.range H) p)
        (pathCov_nn U (Set.range H) r) (hz H p r)
      have k := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans h) (hw H p r)
      rw [mul_sub] at k
      unfold spend X
      by_cases e : 0 < z H p r
      · simpa only [if_pos e, mul_comm (w H p r) (t^2)] using sub_le_iff_le_add.mp k
      · simpa only [if_neg e, mul_zero] using sub_le_iff_le_add.mp k
    change credit a b n + total a b ns ≤ _
    refine (add_le_add one (ih rest)).trans_eq ?_
    rw [← off_add]
    apply congrArg off
    funext H p r
    unfold spend
    ring

def forkShare : Cost U q := fun _ p r => if p.2 13 = r.2 13 then 0 else 1
def earlyShare : Cost U q := fun _ p r =>
  if p.2 13 = r.2 13 ∧ owner2 p = owner2 r then 1 else 0
def lateShare : Cost U q := fun _ p r =>
  if p.2 13 = r.2 13 ∧ owner2 p ≠ owner2 r then 1 else 0

theorem split_counted {a b raw f x y bound : Nat} {u v w : List Nat} {h l : ℚ}
    (check : Clip.pair a b raw f x y bound u v w = true)
    (mh : umean (Draw q) (fun H => umean (Pth U) fun p =>
      X H p - min (X H p) ((a : ℚ)/b)) ≤ h)
    (ml : umean (Draw q) (fun H => umean (Pth U) fun p => min (X H p) ((a : ℚ)/b) ^ 2) ≤ l)
    (mp : PairLe U q (units 320 raw))
    (hf : Counts u (forkShare : Cost U q))
    (he : Counts v (earlyShare : Cost U q))
    (hl : Counts w (lateShare : Cost U q)) :
    SplitLe U q h l (units 320 bound) := by
  refine split_cell check mh ml mp ((counted hf).trans_eq ?_)
    ((counted he).trans_eq ?_) ((counted hl).trans_eq ?_)
  all_goals
    apply congrArg off
    funext H p r
    simp only [spend, forkShare, earlyShare, lateShare, fork, early, late]
    split <;> simp
end
end Pair54.Loss
