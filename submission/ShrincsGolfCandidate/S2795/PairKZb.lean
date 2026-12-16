-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairKZa
/-! # Round 0 of the pair table, kernel program: merge forms (`PairKZb.lean`) -/
namespace P512Z
open P512S hiding cm
open Finset PowerSeries P512P P512K
open P512G hiding cond_ble an_eq g2
open scoped Nat
set_option exponentiation.threshold 100000
/-! ### Tools -/
section
variable {q m m' n : ℕ} {s s' : ℚ} {N M : ℕ} {p r : PS}
theorem pmod (h : PP B9 q m s N p) (hm : m < B9) : N % B9 ^ (q + 1) = N := by
  obtain ⟨f, rfl, h⟩ := h
  exact Nat.mod_eq_of_lt (pv_lt fun i hi => (h i (by omega)).1.trans_lt hm)
/-- Fewer slots. -/
theorem pcut' {B n : ℕ} (hq : q ≤ n) (h : PP B n m s N p) (hm : m < B) : PP B q m s (N % B ^ (q + 1)) p := by
  obtain ⟨f, rfl, h⟩ := h
  refine ⟨f, ?_, fun i hi => h i (by omega)⟩
  have := pv_mod (B := B) (m := q + 1) (n - q) (f := f) fun i hi => (h i (by omega)).1.trans_lt hm
  rwa [show q + 1 + (n - q) = n + 1 by omega] at this
theorem pcut (hq : q ≤ 28) (h : PP B9 28 m s N p) (hm : m < B9) : PP B9 q m s (N % B9 ^ (q + 1)) p := pcut' hq h hm
theorem pmul (hq : q ≤ 28) (h : PP B9 q m s N p) (h' : PP B9 q m' s' M r) (s0 : 0 ≤ s') (hn : 29 * (m * m') ≤ n) (hB : n < B9) : PP B9 q n (s * s') (mT (w9 *. Nat.succ q) N M) (p * r) := by
  have a : (q + 1) * (m * m') ≤ n := (Nat.mul_le_mul_right _ (by omega)).trans hn
  rw [mT_eq]; exact (h.mul h' s0 (a.trans_lt hB)).mono a
/-- The first factor has 29 slots. -/
theorem pmulL (hq : q ≤ 28) (h : PP B9 28 m s N p) (h' : PP B9 q m' s' M r) (s0 : 0 ≤ s') (hm : m < B9) (hn : 29 * (m * m') ≤ n) (hB : n < B9) : PP B9 q n (s * s') (mT (w9 *. Nat.succ q) N M) (p * r) := by
  have := pmul hq (pcut hq h hm) h' s0 hn hB
  rwa [mT_eq, Nat.mod_mul_mod, ← mT_eq] at this
end
theorem psum {q m n k : ℕ} {s : ℚ} {f : ℕ → ℕ} {p : ℕ → PS} (h : ∀ i ≤ k, PP B9 q m s (f i) (p i)) (hk : k ≤ 28) (hn : 29 * m ≤ n) : PP B9 q n s (an f (List.range (Nat.succ k)) 0) (∑ i ∈ range (k + 1), p i) := by
  rw [P512G.an_eq, zero_add, sumR]
  exact (PP.sum (n := k + 1) fun i hi => h i (by omega)).mono ((Nat.mul_le_mul_right _ (by omega)).trans hn)
theorem rs_ge {e e' n : ℕ} {v : ℚ} (h : v * 2 ^ e ≤ n) : v * 2 ^ e' ≤ rs e e' n := by
  unfold rs
  refine cl_ge (by nrm; positivity) ?_
  nrm; push_cast
  have := mul_le_mul_of_nonneg_right h (show (0 : ℚ) ≤ 2 ^ e' by positivity)
  linarith
/-- `a` starts at degree `n`. -/
theorem low_le {q n : ℕ} {a b c : PS} (a0 : ∀ i ≤ q, 0 ≤ coeff i a) (a1 : ∀ i < n, coeff i a = 0) (h : ∀ i, i + n ≤ q → coeff i b ≤ coeff i c) : coeff q (a * b) ≤ coeff q (a * c) := by
  rw [cm, cm]
  refine sum_le_sum fun i hi => ?_
  have hi := mem_range.mp hi
  by_cases h1 : i < n
  · rw [a1 i h1, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h _ (by omega)) (a0 i (by omega))
theorem aS_low (L : ℕ → ℕ → ℚ) (x : ℕ) : ∀ i < x, coeff i (aS L x) = 0 := fun i hi => by rw [aS, coeff_mk, if_neg (by omega)]
theorem tS_low (T : Tb3) (x z : ℕ) : ∀ i < x + z, coeff i (tS T x z) = 0 := fun i hi => by rw [tS, coeff_mk, if_neg (by omega)]
theorem aa_low (L : ℕ → ℕ → ℚ) (x z : ℕ) : ∀ i < x + z, coeff i (aS L x * aS L z) = 0 := fun i hi => by
  rw [cm]
  refine sum_eq_zero fun j hj => ?_
  have hj := mem_range.mp hj
  by_cases h : j < x
  · rw [aS_low L x j h, zero_mul]
  · rw [aS_low L z (i - j) (by omega), mul_zero]
theorem Ser.nn {A : List ℕ} {L : ℕ → ℕ → ℚ} (h : Ser A L) {x i : ℕ} (hx : x ≤ 28) (hi : i ≤ 28) : 0 ≤ coeff i (aS L x) := by
  obtain ⟨f, -, h⟩ := h x hx; exact (h i hi).2.1
theorem Two.nn {T : P512K.T2} {F : Tb3} (h : Two T F) {x z i : ℕ} (hx : x + z ≤ 28) (hi : i ≤ 28) : 0 ≤ coeff i (tS F x z) := by
  obtain ⟨f, -, h⟩ := h x z hx; exact (h i hi).2.1
theorem mul_nn {a b : PS} {n : ℕ} (ha : ∀ i ≤ n, 0 ≤ coeff i a) (hb : ∀ i ≤ n, 0 ≤ coeff i b) : ∀ i ≤ n, 0 ≤ coeff i (a * b) := fun i hi => by
  rw [cm]; exact sum_nonneg fun j hj => mul_nonneg (ha _ (by have := mem_range.mp hj; omega)) (hb _ (by omega))
/-- Sum over classes of leaves. -/
theorem cls_le {s : Finset L16} {G : List (ℕ × List ℕ)} {F : L16 → ℕ → ℕ → ℚ} (h : Cls s G F) {v : L16 → ℚ} {w : List ℕ → ℕ} {t : ℚ} (hv : ∀ e ∈ s, ∀ A, Ser A (F e) → v e * t ≤ w A) : (∑ e ∈ s, v e) * t ≤ (an (fun a => a.1 *. w a.2) G 0 : ℕ) := by
  obtain ⟨c, h1, h2⟩ := h
  have e1 : an (fun a => a.1 *. w a.2) G 0 = ∑ j ∈ range G.length, (get (0, []) G j).1 * w (get (0, []) G j).2 := by
    rw [P512G.an_eq, zero_add, ← sumR]
    congr 1
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    rw [List.length_map] at hi
    simp only [List.getElem_map, List.getElem_range, get_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  rw [e1, sum_mul, ← sum_fiberwise_of_maps_to (s := s) (t := range G.length) (g := c) fun e he => mem_range.mpr (h1 e he).1]
  push_cast
  refine sum_le_sum fun j hj => ?_
  refine (sum_le_card_nsmul _ _ (w (get (0, []) G j).2 : ℚ) fun e he => ?_).trans ?_
  · obtain ⟨he, hc⟩ := mem_filter.mp he
    rw [← hc]; exact hv e he _ (h1 e he).2
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h2 j (mem_range.mp hj)) (by positivity)

theorem tB_sum {q n : ℕ} {ι : Type} {S : Finset ι} {F : ι → Tb3} {G : ℕ → ℕ → ℕ → ℚ} : ∑ e ∈ S, bin1 q (tB q n (F e) G) = bin1 q (tB q n (fun N x z => ∑ e ∈ S, F e N x z) G) := by
  unfold bin1 tB; simp only [mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun N _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]

/-! ### One form as series -/
/-- `q! / (2 go) ^ q`. -/
def Un (q go : ℕ) : ℚ := (1 / (go * 2 : ℕ)) ^ q * q !
theorem Un_pos (q : ℕ) {go : ℕ} (h : 0 < go) : 0 < Un q go := by unfold Un; positivity
/-- Row `K x j y` with weights `β ^ j / j!`. -/
noncomputable def qs (q : ℕ) (β : ℚ) (K : Tb3) (x y : ℕ) : PS := mk fun j => if x + j ≤ q then β ^ j / j ! * K x j y else 0
/-- Series of the signatures outside the own groups, for hits `x`, `z`. -/
noncomputable def Gf (β γ : ℚ) (V : ℕ → ℕ → ℕ → ℕ → ℚ) (x z : ℕ) : PS := g2 β β (fun j k => V x j z k) * ex γ
theorem fmV_ps {go : ℕ} (g0 : 0 < go) (f : Fm0) (b τ ν : ℚ) (x z R : ℕ) : fmV f (32 * go) b τ ν x z R = (1 / (go * 2 : ℕ)) ^ R * (R ! * coeff R (Gf (b / 16) ((τ * f.t + ν * f.v) / 16) f.V x z)) := by
  have g1 : (go : ℚ) ≠ 0 := by positivity
  unfold fmV Gf
  rw [← tri_ps, ← tri_scale]
  congr 1 <;> push_cast <;> field_simp <;> ring
theorem g2_sE {q x z i : ℕ} {β : ℚ} {K : Tb3} {E : ℕ → ℕ → ℚ} {V : ℕ → ℕ → ℕ → ℕ → ℚ} {m : ℚ} (b0 : 0 ≤ β) (hV : ∀ a b a' b', a + b + a' + b' ≤ q → V a b a' b' ≤ m * mq q K E a b a' b') (h : i + (x + z) ≤ q) :
    coeff i (g2 β β fun j k => V x j z k) ≤ coeff i (C m * sE q E (qs q β K x) (qs q β K z)) := by
  rw [g2, coeff_mk, C_cm, sE_cm, mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hj := mem_range.mp hj
  have e : (∑ y' ∈ range (q + 1), ∑ y ∈ range (q - y' + 1), E y y' * coeff j (qs q β K x y) * coeff (i - j) (qs q β K z y')) = β ^ j * β ^ (i - j) / (j ! * (i - j)!) * mq q K E x j z (i - j) := by
    unfold mq; rw [mul_sum]
    refine sum_congr rfl fun y' _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [qs, qs, coeff_mk, coeff_mk, if_pos (by omega), if_pos (by omega)]
    have := f0 j; have := f0 (i - j); field_simp
  rw [e]
  calc _ = β ^ j * β ^ (i - j) / (j ! * (i - j)!) * V x j z (i - j) := by ring
    _ ≤ β ^ j * β ^ (i - j) / (j ! * (i - j)!) * (m * mq q K E x j z (i - j)) := mul_le_mul_of_nonneg_left (hV _ _ _ _ (by omega)) (by positivity)
    _ = _ := by ring
theorem Gf_le {q x z i : ℕ} {β γ : ℚ} {K : Tb3} {E : ℕ → ℕ → ℚ} {V : ℕ → ℕ → ℕ → ℕ → ℚ} {m : ℚ} (b0 : 0 ≤ β) (c0 : 0 ≤ γ) (hV : ∀ a b a' b', a + b + a' + b' ≤ q → V a b a' b' ≤ m * mq q K E a b a' b') (h : i + (x + z) ≤ q) :
    coeff i (Gf β γ V x z) ≤ coeff i (C m * sE q E (qs q β K x) (qs q β K z) * ex γ) :=
  mul_le_cm (fun j hj => g2_sE b0 hV (by omega)) fun j _ => ex_nn c0 j
theorem sE_bil (q n : ℕ) (E : ℕ → ℕ → ℚ) (a : ℕ → PS) (P : ℕ → ℕ → PS) : sE q E (fun y => ∑ x ∈ range n, a x * P x y) (fun y => ∑ x ∈ range n, a x * P x y) = ∑ x ∈ range n, ∑ z ∈ range n, a x * (a z * sE q E (P x) (P z)) := by
  have e : ∀ y', (∑ y ∈ range (q - y' + 1), C (E y y') * ∑ x ∈ range n, a x * P x y) = ∑ x ∈ range n, a x * ∑ y ∈ range (q - y' + 1), C (E y y') * P x y := fun y' => by
    simp only [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  unfold sE
  simp only [e, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum, mul_sum]
  exact sum_congr rfl fun y' _ => by ring
end P512Z
