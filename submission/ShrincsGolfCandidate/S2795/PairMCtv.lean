-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairMCtr
/-! The slots of the contraction bound the merge terms. -/
set_option exponentiation.threshold 4000
namespace P512S
open PD0 P512
open ShrincsGolfCandidate.M167_2832.SplitFast (nth)
open Finset

/-- Family with `E` made symmetric. -/
def symF (f : Fam) : Fam := ⟨fun x y => max (f.E x y) (f.E y x), f.be, f.e1, f.e0⟩

theorem mrg_symF {K1 : ℕ → ℕ → ℕ → ℚ} (k0 : ∀ a b x, 0 ≤ K1 a b x) {f : Fam} (e0 : 0 ≤ f.e0) (a b a' b' : ℕ) : mrg K1 f a b a' b' ≤ mrg K1 (symF f) a b a' b' :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg (k0 _ _ _) (k0 _ _ _))) (pow_nonneg e0 _)
theorem mrg_comm (K1 : ℕ → ℕ → ℕ → ℚ) (f : Fam) (a b a' b' : ℕ) : mrg K1 (symF f) a b a' b' = mrg K1 (symF f) a' b' a b := by
  unfold mrg
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  simp only [symF]
  rw [max_comm, add_comm (a + b - x)]; ring
theorem cMg_symF {K1 : ℕ → ℕ → ℕ → ℚ} (k0 : ∀ a b x, 0 ≤ K1 a b x) {f : Fam} (e0 : 0 ≤ f.e0) (u0 : 0 ≤ f.u) (x z H : ℕ) : cMg K1 f x z H ≤ cMg K1 (symF f) x z H :=
  sum_le_sum fun j _ => sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (mrg_symF k0 e0 _ _ _ _) (by positivity)

/-- The contraction in terms of the trinomial law, symmetric in the two targets. -/
theorem cMg_comm (K1 : ℕ → ℕ → ℕ → ℚ) (f : Fam) (x z H : ℕ) : cMg K1 (symF f) x z H = cMg K1 (symF f) z x H := by
  have e : ∀ x z, cMg K1 (symF f) x z H = ∑ j ∈ range (H + 1), ∑ k ∈ range (H + 1), if j + k ≤ H then
      ((H.choose j * (H - j).choose k : ℕ) : ℚ) * (6 * (symF f).u) ^ (H - j - k) / 8 ^ H * mrg K1 (symF f) x j z k else 0 := fun x z => by
    unfold cMg
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext k; simp only [mem_range, mem_filter]; omega
  rw [e, e, sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  by_cases h : k + j ≤ H
  · rw [if_pos h, if_pos (by omega), mrg_comm K1 f x k z j]
    have c : H.choose k * (H - k).choose j = H.choose j * (H - j).choose k := by
      have h1 := Nat.choose_mul (n := H) (k := k + j) (s := k) (by omega)
      have h2 := Nat.choose_mul (n := H) (k := k + j) (s := j) (by omega)
      rw [Nat.add_sub_cancel_left] at h1
      rw [Nat.add_sub_cancel] at h2
      rw [← h1, ← h2, Nat.choose_symm_add]
    rw [c, show H - k - j = H - j - k by omega]
  · rw [if_neg h, if_neg (by omega)]

theorem eN_eq (f : FamL) (g x y : ℕ) : (symF (famN f g)).E x y * 2 ^ (2 * g) = eN f x y := by
  simp only [symF, famN, eN]
  rw [Nat.cast_max, max_div_div_right (by positivity), div_mul_cancel₀ _ (by positivity)]

theorem wN2_ge (f : FamL) (g h j : ℕ) : 2 ^ 30 * ((h.choose j : ℚ) * (6 * (famN f g).u) ^ (h - j)) ≤ wN2 f h j := by
  have p := pw_le (6 * (7 * f.e0 + f.e1) / 8 + 1) (h - j) (2 ^ 30)
  have d := div_up (6 * (7 * f.e0 + f.e1)) (b := 8) (by norm_num)
  have u0 : 0 ≤ (famN f g).u := by unfold Fam.u famN; positivity
  have u1 : 6 * (famN f g).u ≤ ((6 * (7 * f.e0 + f.e1) / 8 + 1 : ℕ) : ℚ) / 2 ^ 16 := by
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right d (by positivity))
    unfold Fam.u famN; push_cast; ring
  have m := pow_le_pow_left₀ (by positivity) u1 (h - j)
  unfold wN2
  push_cast at p m ⊢
  have := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left m (by positivity)).trans p) (Nat.cast_nonneg (α := ℚ) (h.choose j))
  refine le_trans (le_of_eq ?_) this
  ring

theorem ctS_ge {Q q : ℕ} (hQ : q ≤ Q) (hq : q ≤ 28) {KT : List (List (List ℕ))} (hK : KTchk Q KT = true) (hl : lowR q 65536 (cntr q 65536 KT) = true)
    (f : FamL) (g : ℕ) {h x z : ℕ} (hs : x + z + h ≤ q) :
    2 ^ (130 + 3 * h) * (cMg (k1N KT) (symF (famN f g)) x z h * 2 ^ (2 * g)) ≤ ctS q KT f h x (z + 1) := by
  set F := famN f g with hF
  have k0 := k1N_nn KT
  have e0 : 0 ≤ F.e0 := by rw [hF]; simp only [famN]; positivity
  have u0 : 0 ≤ F.u := by rw [hF]; unfold Fam.u famN; positivity
  have E0 : ∀ a b, 0 ≤ (symF F).E a b := fun a b => by simp only [hF, symF, famN]; positivity
  have key : 2 ^ (130 + 3 * h) * (cMg (k1N KT) (symF F) x z h * 2 ^ (2 * g)) = ∑ j ∈ range (h + 1), (h.choose j : ℚ) * ∑ α ∈ range (x + j + 1),
      2 ^ 50 * (k1N KT x j α * F.e0 ^ (x + j - α)) * ∑ k ∈ range (h - j + 1), 2 ^ 30 * (((h - j).choose k : ℚ) * (6 * F.u) ^ (h - j - k)) *
        ∑ β ∈ range (z + k + 1), (symF F).E α β * 2 ^ (2 * g) * (2 ^ 50 * (k1N KT z k β * F.e0 ^ (z + k - β))) := by
    unfold cMg mrg
    rw [sum_mul, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun α _ => sum_congr rfl fun k _ => sum_congr rfl fun β _ => ?_
    have e8 : (2 : ℚ) ^ (130 + 3 * h) = 2 ^ 50 * 2 ^ 30 * 2 ^ 50 * 8 ^ h := by rw [pow_add, pow_mul]; norm_num
    have eu : (symF F).u = F.u := rfl
    have ee : (symF F).e0 = F.e0 := rfl
    rw [e8, eu, ee, pow_add F.e0]
    push_cast
    have : (8 : ℚ) ^ h ≠ 0 := by positivity
    field_simp
  rw [key]
  unfold ctS
  push_cast
  refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (sum_le_sum fun α hα => ?_) (by positivity)
  rw [mem_range] at hj hα
  have T0 : ∀ α k β, 0 ≤ (symF F).E α β * 2 ^ (2 * g) * (2 ^ 50 * (k1N KT z k β * F.e0 ^ (z + k - β))) := fun α k β =>
    mul_nonneg (mul_nonneg (E0 α β) (pow_nonneg (by norm_num) _)) (mul_nonneg (by norm_num) (mul_nonneg (k0 _ _ _) (pow_nonneg e0 _)))
  refine mul_le_mul (kS_ge hQ hq hK hl f g (by omega) (by omega)) (sum_le_sum fun k hk => ?_) (sum_nonneg fun k _ => ?_) (Nat.cast_nonneg _)
  · rw [mem_range] at hk
    refine mul_le_mul (wN2_ge f g _ _) ?_ (sum_nonneg fun β _ => T0 α k β) (Nat.cast_nonneg _)
    refine le_trans (sum_le_sum fun β hβ => ?_) (sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (show z + k + 1 ≤ q - α + 1 by omega))
      fun β _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    rw [mem_range] at hβ
    have : pv q KT f k β (z + 1) = kS q KT f (z + k) (min z 8) β := by
      unfold pv kv
      rw [if_neg (by omega), Nat.add_sub_cancel, if_pos (by omega)]
    rw [eN_eq, this]
    exact mul_le_mul_of_nonneg_left (kS_ge hQ hq hK hl f g (by omega) (by omega)) (Nat.cast_nonneg _)
  · exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (mul_nonneg (by norm_num) u0) _))) (sum_nonneg fun β _ => T0 α k β)

/-- **The contraction is sound.** -/
theorem ctE_ge {Q q d : ℕ} (hQ : q ≤ Q) (hq : q ≤ 28) {KT : List (List (List ℕ))} (hK : KTchk Q KT = true) (hl : lowR q 65536 (cntr q 65536 KT) = true)
    (f : FamL) (g : ℕ) {h x i : ℕ} (hs : x + (x + i) + h ≤ q) :
    cMg (k1N KT) (symF (famN f g)) x (x + i) h * 2 ^ (2 * g) ≤ 2 ^ d * ctE q d KT f h x i := by
  have s := ctS_ge hQ hq hK hl f g hs
  have u := div_up (ctS q KT f h x (x + i + 1)) (b := 2 ^ (130 + d + 3 * h)) (by positivity)
  unfold ctE
  push_cast at u ⊢
  rw [div_le_iff₀ (by positivity)] at u
  have p : (0 : ℚ) < 2 ^ (130 + 3 * h) := by positivity
  refine le_of_mul_le_mul_left ((s.trans u).trans (le_of_eq ?_)) p
  rw [show 130 + d + 3 * h = 130 + 3 * h + d by ring, pow_add _ (130 + 3 * h) d]; ring
end P512S
