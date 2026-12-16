-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Loss6
import ShrincsGolfCandidate.S54W.Clip
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 512
namespace Pair54.Loss
open ShrincsGolfCandidate.CodeW
noncomputable section

def units (k n : Nat) : ℚ := (n : ℚ) / 2^k
def credit (a b r : Nat) : ℚ :=
  max 0 (units 256 (r % 2^264) - ((a : ℚ)/b)^2 * units 256 (r >>> 264))
def total (a b : Nat) (xs : List Nat) : ℚ := (xs.map (credit a b)).sum
def numer (a b : Nat) (xs : List Nat) : Nat :=
  xs.foldr (fun r u => ((r % 2^264)*(b*b) - (r >>> 264)*(a*a)) + u) 0

theorem cast_diff (x y : Nat) : ((x-y : Nat) : ℚ) = max 0 ((x : ℚ) - y) := by
  rcases le_total x y with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, max_eq_left (sub_nonpos.mpr (by exact_mod_cast h))]
  · rw [Nat.cast_sub h, max_eq_right (sub_nonneg.mpr (by exact_mod_cast h))]

theorem credit_eq (a b r : Nat) (hb : 0 < b) :
    credit a b r * (b*b : ℚ) * 2^256 =
    ↑((r % 2^264)*(b*b) - (r >>> 264)*(a*a) : Nat) := by
  have B : (0 : ℚ) < b := by exact_mod_cast hb
  have scale : (0 : ℚ) < (b*b : ℚ) * 2^256 := by positivity
  unfold credit units
  rw [mul_assoc, max_mul_of_nonneg _ _ scale.le, zero_mul, cast_diff]
  push_cast
  congr 1
  field_simp

theorem total_eq (a b : Nat) (xs : List Nat) (hb : 0 < b) :
    total a b xs * (b*b : ℚ) * 2^256 = ↑(numer a b xs) := by
  induction xs with
  | nil => simp [total, numer]
  | cons r rs ih =>
    change (credit a b r + total a b rs) * _ * _ =
      ↑(((r % 2^264)*(b*b) - (r >>> 264)*(a*a)) + numer a b rs : Nat)
    rw [add_mul, add_mul, ih, credit_eq a b r hb, Nat.cast_add]

theorem floor_loss (a b : Nat) (xs : List Nat) (hb : 0 < b) :
    units 320 (Clip.loss a b xs) ≤ total a b xs := by
  have d : Clip.loss a b xs * (b*b) ≤ numer a b xs * 2^64 :=
    Nat.div_mul_le_self _ _
  have h : (Clip.loss a b xs : ℚ) * (b*b : ℚ) ≤ (numer a b xs : ℚ) * 2^64 := by
    exact_mod_cast d
  rw [← total_eq a b xs hb] at h
  have B : (0 : ℚ) < b := by exact_mod_cast hb
  unfold units
  apply (div_le_iff₀ (by positivity)).2
  apply le_of_mul_le_mul_right _ (show (0 : ℚ) < b*b by positivity)
  exact h.trans_eq (by ring)

variable {U q : Nat} [NeZero U]
theorem split_cell {a b raw f x y bound : Nat} {u v w : List Nat} {h l : ℚ}
    (check : Clip.pair a b raw f x y bound u v w = true)
    (mh : umean (Draw q) (fun H => umean (Pth U) fun p =>
      X H p - min (X H p) ((a : ℚ)/b)) ≤ h)
    (ml : umean (Draw q) (fun H => umean (Pth U) fun p => min (X H p) ((a : ℚ)/b) ^ 2) ≤ l)
    (mp : PairLe U q (units 320 raw))
    (hf : total a b u ≤ off (fork ((a : ℚ)/b) : Cost U q))
    (he : total a b v ≤ off (early ((a : ℚ)/b) : Cost U q))
    (hl : total a b w ≤ off (late ((a : ℚ)/b) : Cost U q)) :
    SplitLe U q h l (units 320 bound) := by
  simp only [Clip.pair, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at check
  obtain ⟨⟨⟨⟨hb,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := check
  have out := split_of_losses (t := (a : ℚ)/b) (by positivity) mh ml mp
    ((floor_loss a b u hb).trans hf) ((floor_loss a b v hb).trans he)
    ((floor_loss a b w hb).trans hl)
  convert out using 1
  unfold units
  push_cast
  ring
end
end Pair54.Loss
