import ShrincsGolfCandidate.S2795.PairR1Def
set_option debug.skipKernelTC true
namespace P512S
set_option linter.unusedSectionVars false
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv umean_add)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm umean_split_finset umean_restrict_finset)
open Finset Function
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
theorem m1G (p : I → Own1 n) (t : Own1 n) (i : I) : i ∈ c1G p t ↔ (p i).1.val % 2 = t.1.val % 2 ∧ (p i).2 = t.2 := by simp [c1G]
theorem m1L (p : I → Own1 n) (t : Own1 n) (i : I) : i ∈ c1L p t ↔ (p i).2.val % 4 = t.2.val % 4 := by simp [c1L]
theorem m1A (p : I → Own1 n) (t : Own1 n) (i : I) : i ∈ c1A p t ↔ p i = t := by simp [c1A]
theorem c1A_sub (p : I → Own1 n) (t : Own1 n) : c1A p t ⊆ c1G p t := fun i hi => by rw [m1A] at hi; rw [m1G, hi]; exact ⟨rfl, rfl⟩
theorem c1G_sub (p : I → Own1 n) (t : Own1 n) : c1G p t ⊆ c1L p t := fun i hi => by rw [m1G] at hi; rw [m1L, hi.2]
theorem card1G (p : I → Own1 n) (t : Own1 n) : (c1G p t).card = s1A p t + s1B p t := by
  unfold s1A s1B; have := card_le_card (c1A_sub p t); omega
theorem card1L (p : I → Own1 n) (t : Own1 n) : (c1L p t).card = s1A p t + s1B p t + s1H p t := by
  rw [← card1G]; unfold s1H; have := card_le_card (c1G_sub p t); omega
theorem nx_low (o t : Own1 n) (a l : L16) : (nx1 o a).2 = (nx1 t l).2 ↔ o.2.val % 4 = t.2.val % 4 ∧ a = l := by
  simp only [nx1, Prod.ext_iff, Fin.ext_iff]
  constructor
  · rintro ⟨h1, h2⟩; omega
  · rintro ⟨h1, h2⟩; rw [h1, h2]; exact ⟨rfl, rfl⟩
theorem nx_eq (o t : Own1 n) (a l : L16) : nx1 o a = nx1 t l ↔ (o.1.val % 2 = t.1.val % 2 ∧ o.2 = t.2) ∧ a = l := by
  rw [Prod.ext_iff, nx_low]
  simp only [nx1, Fin.ext_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩; omega
  · rintro ⟨⟨h1, h2⟩, h3⟩; rw [h1, h2, h3]; exact ⟨rfl, rfl, rfl⟩
noncomputable def pr1 (p : I → Own1 n) (t : Own1 n) (l : L16) (r : I → L16) : ℚ := umean (I → Wd1) fun v => frc1 p t l r v
noncomputable def pr2 (p : I → Own1 n) (t : Own1 n) (l m : L16) (r : I → L16) : ℚ := umean (I → Wd1) fun v => frc1 p t l r v * frc1 p t m r v
def Zt (U : Tab) (H O : Finset I) (l : L16) (x : ℕ) (r : I → L16) : ℚ := U x (hs H {l} r) (hs H {l + 8} r + hs O {l, l + 8} r)
theorem y_mono {q : ℕ} {Y : Tab} (h : YOk q Y) (x : ℕ) {j j' k k' : ℕ} (hj : j ≤ j') (hk : k ≤ k') (hq : x + j' + k' ≤ q) : Y x j k ≤ Y x j' k' := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 : Y x j k ≤ Y x (j + a) k := by
    clear hj hk
    induction a with
    | zero => exact le_rfl
    | succ a ih => exact (ih (by omega)).trans (h.mb _ _ _ (by omega))
  refine h1.trans ?_
  clear h1 hk
  induction b with
  | zero => exact le_rfl
  | succ b ih => exact (ih (by omega)).trans (h.mh _ _ _ (by omega))
theorem h_add {q : ℕ} {κ : ℚ} {U : Tab} (T : HClo q κ U) {a b h : ℕ} : ∀ i, a + b + h + i ≤ q → U a b (h + i) ≤ κ ^ i * U a b h
  | 0, _ => by simp
  | i + 1, hq => calc _ ≤ κ * U a b (h + i) := T.clo a b (h + i) (by omega)
      _ ≤ κ * (κ ^ i * U a b h) := mul_le_mul_of_nonneg_left (h_add T i (by omega)) (zero_le_one.trans T.k1)
      _ = _ := by ring
end P512S
