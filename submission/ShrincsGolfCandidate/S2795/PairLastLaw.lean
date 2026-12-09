import ShrincsGolfCandidate.S2795.PairLastDef
/-!
# Moments of the last round as signed sums of powers (`LLaw.lean`)

A function of the maxima is a signed sum of "every signature is at most `(a, b, c)`" (`tel3`); the mean of such an event is a power (`mean_all`).
-/
set_option linter.unusedSectionVars false
namespace P512L
open P512S
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_congr umean_mul_left umean_mul_right umean_sum)
open Finset

/-! ### Signed sums -/
theorem tel1 (f : ℕ → ℚ) {n x : ℕ} (hx : x ≤ n) (h0 : f (n + 1) = 0) : f x = ∑ k ∈ range (n + 1), (f k - f (k + 1)) * if x ≤ k then 1 else 0 := by
  have h : ∀ m, x ≤ m → ∑ k ∈ range m, (f k - f (k + 1)) * (if x ≤ k then 1 else 0) = f x - f m := fun m hm => by
    induction m, hm using Nat.le_induction with
    | base => rw [sub_self]; exact sum_eq_zero fun k hk => by rw [if_neg (by have := mem_range.mp hk; omega), mul_zero]
    | succ m hm ih => rw [sum_range_succ, ih, if_pos hm]; ring
  rw [h (n + 1) (by omega), h0, sub_zero]

def D2 (f : ℕ → ℕ → ℚ) (j k : ℕ) : ℚ := f j k - f j (k + 1) - (f (j + 1) k - f (j + 1) (k + 1))
def D3 (f : ℕ → ℕ → ℕ → ℚ) (i j k : ℕ) : ℚ := D2 (f i) j k - D2 (f (i + 1)) j k

theorem tel2 (f : ℕ → ℕ → ℚ) {n2 n3 y z : ℕ} (hy : y ≤ n2) (hz : z ≤ n3) (h2 : ∀ z, f (n2 + 1) z = 0) (h3 : ∀ y, f y (n3 + 1) = 0) :
    f y z = ∑ j ∈ range (n2 + 1), ∑ k ∈ range (n3 + 1), D2 f j k * if y ≤ j ∧ z ≤ k then 1 else 0 := by
  rw [tel1 (fun y => f y z) hy (h2 z)]
  refine sum_congr rfl fun j _ => ?_
  rw [tel1 (f j) hz (h3 j), tel1 (f (j + 1)) hz (h3 _), ← sum_sub_distrib, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  unfold D2
  by_cases a : y ≤ j <;> by_cases b : z ≤ k <;> simp [a, b]
theorem tel3 (f : ℕ → ℕ → ℕ → ℚ) {n1 n2 n3 x y z : ℕ} (hx : x ≤ n1) (hy : y ≤ n2) (hz : z ≤ n3) (h1 : ∀ y z, f (n1 + 1) y z = 0) (h2 : ∀ x z, f x (n2 + 1) z = 0)
    (h3 : ∀ x y, f x y (n3 + 1) = 0) :
    f x y z = ∑ i ∈ range (n1 + 1), ∑ j ∈ range (n2 + 1), ∑ k ∈ range (n3 + 1), D3 f i j k * if x ≤ i ∧ y ≤ j ∧ z ≤ k then 1 else 0 := by
  rw [tel1 (fun x => f x y z) hx (h1 y z)]
  refine sum_congr rfl fun i _ => ?_
  rw [tel2 (f i) hy hz (h2 i) (h3 i), tel2 (f (i + 1)) hy hz (h2 _) (h3 _), ← sum_sub_distrib, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_sub_distrib, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  unfold D3
  by_cases a : x ≤ i <;> by_cases b : y ≤ j ∧ z ≤ k <;> simp [a, b]

/-! ### Means -/
variable {I : Type} [Fintype I] [DecidableEq I]
theorem mean_prod (φ : I → SigL → ℚ) : umean (I → SigL) (fun h => ∏ i, φ i (h i)) = ∏ i, umean SigL (φ i) := by
  unfold umean
  rw [prod_div_distrib, prod_univ_sum, Fintype.piFinset_univ, Fintype.card_fun, prod_const, card_univ]
  push_cast; rfl
def cnt (Q : SigL → Prop) [DecidablePred Q] : ℕ := ∑ y, if Q y then 1 else 0
theorem mean_ind (Q : SigL → Prop) [DecidablePred Q] : umean SigL (fun y => if Q y then 1 else 0) = (cnt Q : ℚ) / 572 := by
  unfold umean cnt; simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; norm_num
theorem mean_all (M : Finset I) (Q : SigL → Prop) [DecidablePred Q] : umean (I → SigL) (fun h => if ∀ i ∈ M, Q (h i) then 1 else 0) = ((cnt Q : ℚ) / 572) ^ M.card := by
  have e : ∀ h : I → SigL, (if ∀ i ∈ M, Q (h i) then (1 : ℚ) else 0) = ∏ i, if i ∈ M then (if Q (h i) then 1 else 0) else 1 := fun h => by
    rw [prod_ite_mem, univ_inter, prod_ite_zero, prod_const_one]; congr
  simp only [e]
  rw [mean_prod fun i y => if i ∈ M then (if Q y then 1 else 0) else 1]
  have : ∀ i, umean SigL (fun y => if i ∈ M then (if Q y then (1 : ℚ) else 0) else 1) = if i ∈ M then (cnt Q : ℚ) / 572 else 1 := fun i => by
    split_ifs
    · exact mean_ind Q
    · exact umean_const _ _
  simp only [this]
  rw [prod_ite_mem, univ_inter, prod_const]
/-- Signatures of two owners are independent. -/
theorem mean_two {M M' : Finset I} (d : Disjoint M M') (Q Q' : SigL → Prop) [DecidablePred Q] [DecidablePred Q'] :
    umean (I → SigL) (fun h => (if ∀ i ∈ M, Q (h i) then 1 else 0) * if ∀ i ∈ M', Q' (h i) then 1 else 0) = ((cnt Q : ℚ) / 572) ^ M.card * ((cnt Q' : ℚ) / 572) ^ M'.card := by
  have e : ∀ h : I → SigL, ((if ∀ i ∈ M, Q (h i) then (1 : ℚ) else 0) * if ∀ i ∈ M', Q' (h i) then 1 else 0) =
      ∏ i, (if i ∈ M then (if Q (h i) then 1 else 0) else 1) * if i ∈ M' then (if Q' (h i) then 1 else 0) else 1 := fun h => by
    rw [prod_mul_distrib, prod_ite_mem, univ_inter, prod_ite_zero, prod_const_one, prod_ite_mem, univ_inter, prod_ite_zero, prod_const_one]; congr
  simp only [e]
  rw [mean_prod fun i y => (if i ∈ M then (if Q y then 1 else 0) else 1) * if i ∈ M' then (if Q' y then 1 else 0) else 1]
  have : ∀ i, umean SigL (fun y => (if i ∈ M then (if Q y then (1 : ℚ) else 0) else 1) * if i ∈ M' then (if Q' y then 1 else 0) else 1) =
      (if i ∈ M then (cnt Q : ℚ) / 572 else 1) * if i ∈ M' then (cnt Q' : ℚ) / 572 else 1 := fun i => by
    by_cases a : i ∈ M
    · have b : i ∉ M' := disjoint_left.mp d a
      simp only [a, b, if_true, if_false, mul_one]; exact mean_ind Q
    · by_cases b : i ∈ M'
      · simp only [a, b, if_true, if_false, one_mul]; exact mean_ind Q'
      · simp only [a, b, if_false, one_mul]; exact umean_const _ _
  simp only [this]
  rw [prod_mul_distrib, prod_ite_mem, univ_inter, prod_const, prod_ite_mem, univ_inter, prod_const]

/-! ### Counts of signatures -/
theorem u0_le (l y) : u0 l y ≤ 10 := by unfold u0; have := dg_spec y.2; split_ifs <;> omega
theorem u1_le (l y) : u1 l y ≤ 15 := by unfold u1; have := dg_spec y.2; split_ifs <;> omega
theorem u2_le (l y) : u2 l y ≤ 20 := by unfold u2; have := dg_spec y.2; split_ifs <;> omega
theorem nQ_c0 (a b : ℕ) : nQ a b 0 = 0 := by unfold nQ; simp
theorem nQ_full : nQ 10 15 20 = 143 := by
  unfold nQ; rw [sum_congr rfl fun k _ => if_pos (by have := dg_spec k; omega)]; simp

/-- Sum over the words of a condition that says: digits below `a`, `b`, `c`, if `G`. -/
theorem sum_if {G : Prop} [Decidable G] {a b c : ℕ} {Q : Fin 143 → Prop} [DecidablePred Q] (h : ∀ k, Q k ↔ G ∧ dg k 0 < a ∧ dg k 1 < b ∧ dg k 2 < c) :
    (∑ k, if Q k then 1 else 0) = if G then nQ a b c else 0 := by
  simp only [h]; by_cases g : G <;> simp [g, nQ]

/-- Signatures with all three coordinates at most `(a, b, c)`. -/
def cA (a b c : ℕ) : ℕ := nQ a b c + (if 15 ≤ b then nQ a (if c = 0 then 14 else 15) 20 else 0) + if 10 ≤ a then 286 else 0
theorem cnt_A (l : Fin 4) (a b c : ℕ) : cnt (fun y => u0 l y ≤ a ∧ u1 l y ≤ b ∧ u2 l y ≤ c) = cA a b c := by
  have own : ∀ l : Fin 4, (∑ k, if u0 l (l, k) ≤ a ∧ u1 l (l, k) ≤ b ∧ u2 l (l, k) ≤ c then 1 else 0) = nQ a b c := fun l =>
    (sum_if (G := True) (a := a) (b := b) (c := c) fun k => by simp [u0, u1, u2]).trans (if_pos trivial)
  have sib : ∀ l m : Fin 4, l ≠ m → l.val / 2 = m.val / 2 → (∑ k, if u0 l (m, k) ≤ a ∧ u1 l (m, k) ≤ b ∧ u2 l (m, k) ≤ c then 1 else 0) =
      if 15 ≤ b then nQ a (if c = 0 then 14 else 15) 20 else 0 := fun l m h1 h2 => sum_if fun k => by
    have := dg_spec k
    simp only [u0, u1, u2, h1, h2, if_true, if_false, true_and]
    split_ifs <;> omega
  have far : ∀ l m : Fin 4, l.val / 2 ≠ m.val / 2 → (∑ k, if u0 l (m, k) ≤ a ∧ u1 l (m, k) ≤ b ∧ u2 l (m, k) ≤ c then 1 else 0) = if 10 ≤ a then 143 else 0 := fun l m h2 => by
    have h1 : l ≠ m := fun h => h2 (by rw [h])
    simp only [u0, u1, u2, h1, h2, if_false, false_and, Nat.zero_le, and_true, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    split_ifs <;> rfl
  unfold cnt cA
  rw [Fintype.sum_prod_type, Fin.sum_univ_four]
  have hl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases hl with rfl | rfl | rfl | rfl
  · rw [own, sib 0 1 (by decide) (by decide), far 0 2 (by decide), far 0 3 (by decide)]; split_ifs <;> omega
  · rw [own, sib 1 0 (by decide) (by decide), far 1 2 (by decide), far 1 3 (by decide)]; split_ifs <;> omega
  · rw [own, sib 2 3 (by decide) (by decide), far 2 0 (by decide), far 2 1 (by decide)]; split_ifs <;> omega
  · rw [own, sib 3 2 (by decide) (by decide), far 3 0 (by decide), far 3 1 (by decide)]; split_ifs <;> omega

/-- Two sibling leaves. -/
def cS (a c d : ℕ) : ℕ := nQ a (if d = 0 then 14 else 15) c + nQ a (if c = 0 then 14 else 15) d + if 10 ≤ a then 286 else 0
/-- The other leaf of the same half. -/
def sb (l : Fin 4) : Fin 4 := ![1, 0, 3, 2] l
theorem sb2 : ∀ l, (sb l).val / 2 = l.val / 2 := by decide
theorem cnt_S (l : Fin 4) (a c d : ℕ) : cnt (fun y => u0 l y ≤ a ∧ u2 l y ≤ c ∧ u2 (sb l) y ≤ d) = cS a c d := by
  have own : ∀ l m : Fin 4, l ≠ m → m.val / 2 = l.val / 2 → ∀ c d, (∑ k, if u0 l (l, k) ≤ a ∧ u2 l (l, k) ≤ c ∧ u2 m (l, k) ≤ d then 1 else 0) = nQ a (if d = 0 then 14 else 15) c :=
    fun l m h1 h2 c d => (sum_if (G := True) (a := a) (b := if d = 0 then 14 else 15) (c := c) fun k => by
      have := dg_spec k
      simp only [u0, u2, h1.symm, h2, if_true, if_false, true_and]
      split_ifs <;> omega).trans (if_pos trivial)
  have sib : ∀ l m : Fin 4, l ≠ m → l.val / 2 = m.val / 2 → (∑ k, if u0 l (m, k) ≤ a ∧ u2 l (m, k) ≤ c ∧ u2 m (m, k) ≤ d then 1 else 0) = nQ a (if c = 0 then 14 else 15) d :=
    fun l m h1 h2 => by
      rw [← own m l h1.symm h2 d c]
      refine sum_congr rfl fun k _ => ?_
      have : u0 l (m, k) = u0 m (m, k) := by simp [u0, h2]
      rw [this]; simp only [and_comm (a := u2 l (m, k) ≤ c)]
  have far : ∀ l m n : Fin 4, l.val / 2 ≠ n.val / 2 → m.val / 2 ≠ n.val / 2 → (∑ k, if u0 l (n, k) ≤ a ∧ u2 l (n, k) ≤ c ∧ u2 m (n, k) ≤ d then 1 else 0) = if 10 ≤ a then 143 else 0 :=
    fun l m n h2 h3 => by
      have h1 : l ≠ n := fun h => h2 (by rw [h])
      have h4 : m ≠ n := fun h => h3 (by rw [h])
      simp only [u0, u2, h1, h2, h3, h4, if_false, false_and, Nat.zero_le, and_true, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      split_ifs <;> rfl
  unfold cnt cS
  rw [Fintype.sum_prod_type, Fin.sum_univ_four]
  have hl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases hl with rfl | rfl | rfl | rfl
  · rw [show sb 0 = 1 from rfl, own 0 1 (by decide) (by decide), sib 0 1 (by decide) (by decide), far 0 1 2 (by decide) (by decide), far 0 1 3 (by decide) (by decide)]; split_ifs <;> omega
  · rw [show sb 1 = 0 from rfl, own 1 0 (by decide) (by decide), sib 1 0 (by decide) (by decide), far 1 0 2 (by decide) (by decide), far 1 0 3 (by decide) (by decide)]; split_ifs <;> omega
  · rw [show sb 2 = 3 from rfl, own 2 3 (by decide) (by decide), sib 2 3 (by decide) (by decide), far 2 3 0 (by decide) (by decide), far 2 3 1 (by decide) (by decide)]; split_ifs <;> omega
  · rw [show sb 3 = 2 from rfl, own 3 2 (by decide) (by decide), sib 3 2 (by decide) (by decide), far 3 2 0 (by decide) (by decide), far 3 2 1 (by decide) (by decide)]; split_ifs <;> omega

/-- Two leaves in different halves: each half counts for one of them. -/
def cH (b c : ℕ) : ℕ := nQ 10 b c + if 15 ≤ b then nQ 10 (if c = 0 then 14 else 15) 20 else 0
theorem cnt_H (l m : Fin 4) (h : l.val / 2 ≠ m.val / 2) (b c b' c' : ℕ) : cnt (fun y => (u1 l y ≤ b ∧ u2 l y ≤ c) ∧ u1 m y ≤ b' ∧ u2 m y ≤ c') = cH b c + cH b' c' := by
  have z : ∀ (l n : Fin 4) k, l.val / 2 ≠ n.val / 2 → u1 l (n, k) = 0 ∧ u2 l (n, k) = 0 := fun l n k h2 => by
    have h1 : l ≠ n := fun h => h2 (by rw [h])
    simp [u1, u2, h1, h2]
  have own : ∀ (l : Fin 4) b c, (∑ k, if u1 l (l, k) ≤ b ∧ u2 l (l, k) ≤ c then 1 else 0) = nQ 10 b c := fun l b c =>
    (sum_if (G := True) (a := 10) (b := b) (c := c) fun k => by have := dg_spec k; simp [u1, u2]; omega).trans (if_pos trivial)
  have sib : ∀ (l m : Fin 4) b c, l ≠ m → l.val / 2 = m.val / 2 → (∑ k, if u1 l (m, k) ≤ b ∧ u2 l (m, k) ≤ c then 1 else 0) =
      if 15 ≤ b then nQ 10 (if c = 0 then 14 else 15) 20 else 0 := fun l m b c h1 h2 => sum_if fun k => by
    have := dg_spec k
    simp only [u1, u2, h1, h2, if_true, if_false, true_and]
    split_ifs <;> omega
  have half : ∀ (l m n : Fin 4) b c b' c', m.val / 2 ≠ n.val / 2 → (∑ k, if (u1 l (n, k) ≤ b ∧ u2 l (n, k) ≤ c) ∧ u1 m (n, k) ≤ b' ∧ u2 m (n, k) ≤ c' then 1 else 0) =
      ∑ k, if u1 l (n, k) ≤ b ∧ u2 l (n, k) ≤ c then 1 else 0 := fun l m n b c b' c' h => sum_congr rfl fun k _ => by simp [z m n k h]
  have half' : ∀ (l m n : Fin 4) b c b' c', l.val / 2 ≠ n.val / 2 → (∑ k, if (u1 l (n, k) ≤ b ∧ u2 l (n, k) ≤ c) ∧ u1 m (n, k) ≤ b' ∧ u2 m (n, k) ≤ c' then 1 else 0) =
      ∑ k, if u1 m (n, k) ≤ b' ∧ u2 m (n, k) ≤ c' then 1 else 0 := fun l m n b c b' c' h => sum_congr rfl fun k _ => by simp [z l n k h]
  have pr : ∀ (l : Fin 4) b c, (∑ k, if u1 l (l, k) ≤ b ∧ u2 l (l, k) ≤ c then 1 else 0) + (∑ k, if u1 l (sb l, k) ≤ b ∧ u2 l (sb l, k) ≤ c then 1 else 0) = cH b c := fun l b c => by
    rw [own, sib l (sb l) b c (by revert l; decide) (by revert l; decide)]; rfl
  unfold cnt
  rw [Fintype.sum_prod_type]
  have s4 : ∀ f : Fin 4 → ℕ, ∑ x, f x = f l + f (sb l) + (f m + f (sb m)) := by
    intro f
    rw [Fin.sum_univ_four]
    revert h; revert l m
    have : ∀ l m : Fin 4, l.val / 2 ≠ m.val / 2 → (l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) ∧ (m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) := by decide
    intro l m h
    obtain ⟨rfl | rfl | rfl | rfl, rfl | rfl | rfl | rfl⟩ := this l m h <;> first | exact absurd rfl h | (exfalso; revert h; decide) | (simp [sb]; try omega)
  rw [s4]
  have e1 : (sb l).val / 2 = l.val / 2 := sb2 l
  have e2 : (sb m).val / 2 = m.val / 2 := sb2 m
  rw [half l m l _ _ _ _ h.symm, half l m (sb l) _ _ _ _ (by rw [e1]; exact h.symm), half' l m m _ _ _ _ h, half' l m (sb m) _ _ _ _ (by rw [e2]; exact h), pr, pr]
end P512L
