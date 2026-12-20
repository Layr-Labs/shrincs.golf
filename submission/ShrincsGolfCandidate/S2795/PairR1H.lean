-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.PairR1M
/-! Round 1, relations H (same `x mod 4`, other group) and D (other `x mod 4`). -/
namespace P512S
set_option linter.unusedSectionVars false
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv umean_add)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm umean_restrict_finset)
open Finset Function
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

/-! ### More signatures outside, larger mean -/
theorem bin_mono {β γ : ℚ} (b : 0 ≤ β) (c : 0 ≤ γ) {F G : ℕ → ℚ} {N : ℕ} (h : ∀ i ≤ N, F i ≤ G i) : bin N β γ F ≤ bin N β γ G :=
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h i (Nat.lt_succ_iff.mp (mem_range.mp hi))) (by positivity)) (by positivity)
theorem bin_le {β γ : ℚ} (b : 0 ≤ β) (c : 0 ≤ γ) (s : β + γ = 1) {F : ℕ → ℚ} {N N' : ℕ} (hN : N ≤ N') (h : ∀ i, i + 1 ≤ N' → F i ≤ F (i + 1)) :
    bin N β γ F ≤ bin N' β γ F := by
  induction N', hN using Nat.le_induction with
  | base => exact le_rfl
  | succ N' _ ih =>
    refine (ih fun i hi => h i (by omega)).trans ?_
    rw [bin_succ]
    have := mul_le_mul_of_nonneg_left (bin_mono b c (N := N') (F := F) (G := fun i => F (i + 1)) fun i hi => h i (by omega)) b
    calc _ = β * bin N' β γ F + γ * bin N' β γ F := by rw [← add_mul, s, one_mul]
      _ ≤ _ := by linarith
theorem b16_mono {q : ℕ} {γ : ℚ} (g : 0 ≤ γ) {Y : Tab} (hY : YOk q Y) {x H O O' : ℕ} (h : O ≤ O') (hq : x + H + O' ≤ q) : b16 γ Y x H O ≤ b16 γ Y x H O' := by
  unfold b16 tri
  refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bin_mono (by norm_num) g fun i hi => ?_) (by positivity)) (by positivity)
  have := mem_range.mp hj
  exact bin_le (by norm_num) (by norm_num) (by norm_num) h fun k hk => hY.mh _ _ _ (by omega)

/-! ### Local laws -/

/-- **Two groups, exponential bound.** `R` is the weight of all other signatures. -/
theorem expG {q : ℕ} {G G' T : Finset I} (dG : Disjoint G G') (d : Disjoint (G ∪ G') T) (l m : L16) {c c' R : (I → L16) → ℚ} (hc : Dep G c) (hc' : Dep G' c')
    (c0' : ∀ r, 0 ≤ c' r) (c0 : ∀ r, 0 ≤ c r) (hR : Dep T R) (R0 : ∀ r, 0 ≤ R r) {E : ℕ → ℕ → ℚ} (E0 : ∀ x z, x + z ≤ q → 0 ≤ E x z) (hq : G.card + G'.card ≤ q) {K K' : ℕ → ℚ}
    (k : ∀ x ≤ G.card, umean (I → L16) (fun r => if hs G {l} r = x then c r else 0) ≤ K x)
    (k' : ∀ x ≤ G'.card, umean (I → L16) (fun r => if hs G' {m} r = x then c' r else 0) ≤ K' x) :
    umean (I → L16) (fun r => c r * c' r * (E (hs G {l} r) (hs G' {m} r) * R r)) ≤
      (∑ x ∈ range (G.card + 1), ∑ z ∈ range (G'.card + 1), K x * K' z * E x z) * umean (I → L16) R := by
  rw [splitG dG d l m hc hc' (R := fun x z r => E x z * R r) fun x z => hR.comp fun a => E x z * a, sum_mul]
  refine sum_le_sum fun x hx => ?_
  rw [sum_mul]
  refine sum_le_sum fun z hz => ?_
  have hx' := mem_range.mp hx
  have hz' := mem_range.mp hz
  have n1 : 0 ≤ umean (I → L16) (fun r => if hs G {l} r = x then c r else 0) := umean_nonneg fun r => by have := c0 r; split_ifs <;> positivity
  have n2 : 0 ≤ umean (I → L16) (fun r => if hs G' {m} r = z then c' r else 0) := umean_nonneg fun r => by have := c0' r; split_ifs <;> positivity
  rw [umean_mul_left, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (k x (by omega)) (k' z (by omega)) n2 (n1.trans (k x (by omega)))) (E0 x z (by omega)))
    (umean_nonneg R0)

/-- **Two groups, product bound.** `A x`, `A' z` bound the two factors of the mean of `R x z`. -/
theorem prodG {G G' T : Finset I} (dG : Disjoint G G') (d : Disjoint (G ∪ G') T) (l m : L16) {c c' : (I → L16) → ℚ} (hc : Dep G c) (hc' : Dep G' c')
    (c0 : ∀ r, 0 ≤ c r) (c0' : ∀ r, 0 ≤ c' r) {R : ℕ → ℕ → (I → L16) → ℚ} (hR : ∀ x z, Dep T (R x z)) {A A' : ℕ → ℚ} (a0 : ∀ x ≤ G.card, 0 ≤ A x) (a0' : ∀ x ≤ G'.card, 0 ≤ A' x)
    (hA : ∀ x ≤ G.card, ∀ z ≤ G'.card, umean (I → L16) (R x z) ≤ A x * A' z) {K K' : ℕ → ℚ}
    (k : ∀ x ≤ G.card, umean (I → L16) (fun r => if hs G {l} r = x then c r else 0) ≤ K x)
    (k' : ∀ x ≤ G'.card, umean (I → L16) (fun r => if hs G' {m} r = x then c' r else 0) ≤ K' x) :
    umean (I → L16) (fun r => c r * c' r * R (hs G {l} r) (hs G' {m} r) r) ≤
      (∑ x ∈ range (G.card + 1), K x * A x) * ∑ z ∈ range (G'.card + 1), K' z * A' z := by
  rw [splitG dG d l m hc hc' hR, sum_mul_sum]
  refine sum_le_sum fun x hx => sum_le_sum fun z hz => ?_
  have hx' := Nat.lt_succ_iff.mp (mem_range.mp hx)
  have hz' := Nat.lt_succ_iff.mp (mem_range.mp hz)
  have n1 : 0 ≤ umean (I → L16) (fun r => if hs G {l} r = x then c r else 0) := umean_nonneg fun r => by have := c0 r; split_ifs <;> positivity
  have n2 : 0 ≤ umean (I → L16) (fun r => if hs G' {m} r = z then c' r else 0) := umean_nonneg fun r => by have := c0' r; split_ifs <;> positivity
  have a1 := a0 x hx'
  have a2 := a0' z hz'
  refine (mul_le_mul_of_nonneg_left (hA x hx' z hz') (mul_nonneg n1 n2)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (k x hx') (k' z hz') n2 (n1.trans (k x hx'))) (mul_nonneg a1 a2)).trans_eq (by ring)

/-- Cauchy-Schwarz over the 14 leaves. -/
theorem cs14 (l : L16) {V : L16 → ℚ} {al al' : L16 → ℚ} (h : ∀ m ∈ M14 l, V m ≤ al (dx l m) * al' (dx l m)) {P P' : ℚ} (p0 : 0 ≤ P) (p0' : 0 ≤ P')
    (h1 : ∑ e ∈ E14, al e ^ 2 ≤ P ^ 2) (h2 : ∑ e ∈ E14, al' e ^ 2 ≤ P' ^ 2) : ∑ m ∈ M14 l, V m ≤ P * P' := by
  refine (sum_le_sum h).trans ?_
  rw [sum14 l fun e => al e * al' e]
  refine le_of_sq_le_sq ((sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_) (mul_nonneg p0 p0')
  rw [mul_pow]
  exact mul_le_mul h1 h2 (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

/-- Both coordinates closed: `j'` more hits in the middle one, `k'` in the last one. -/
theorem bh_add {q : ℕ} {kb kh : ℚ} {Y : Tab} (hb : YClo q kb Y) (hh : HClo q kh Y) {x j k : ℕ} (j' k' : ℕ) (hq : x + (j + j') + (k + k') ≤ q) :
    Y x (j + j') (k + k') ≤ kb ^ j' * kh ^ k' * Y x j k := by
  have b0 : 0 ≤ kb := zero_le_one.trans hb.k1
  have h0 : 0 ≤ kh := zero_le_one.trans hh.k1
  calc _ ≤ kh ^ k' * Y x (j + j') k := h_add hh k' (by omega)
    _ ≤ kh ^ k' * (kb ^ j' * Y x j k) := mul_le_mul_of_nonneg_left (clo_add hb j' (by omega)) (by positivity)
    _ = _ := by ring

/-! ### Relation H -/
/-- Common class outside both groups. -/
noncomputable def c1Hc (p : I → Own1 n) (t t' : Own1 n) : Finset I := c1L p t \ (c1G p t ∪ c1G p t')

structure Part4 (q : ℕ) (G G' H O : Finset I) : Prop where
  gg : Disjoint G G'
  go : Disjoint (G ∪ G') (H ∪ O)
  ho : Disjoint H O
  un : (G ∪ G') ∪ (H ∪ O) = univ
  card : G.card + G'.card + H.card + O.card = q
theorem Part4.all {q : ℕ} {G G' H O : Finset I} (h : Part4 q G G' H O) (P : Finset L16) (r : I → L16) :
    hs univ P r = hs G P r + hs G' P r + (hs H P r + hs O P r) := by
  rw [← h.un, hs_union h.go, hs_union h.gg, hs_union h.ho]

theorem partH {q : ℕ} (hI : Fintype.card I = q) (p : I → Own1 n) {t t' : Own1 n} (ht : t.2.val % 4 = t'.2.val % 4) (hg : ¬ (t.1.val % 2 = t'.1.val % 2 ∧ t.2 = t'.2)) :
    Part4 q (c1G p t) (c1G p t') (c1Hc p t t') (c1L p t)ᶜ ∧ c1L p t' = c1L p t ∧ c1L p t \ c1G p t = c1G p t' ∪ c1Hc p t t' ∧
      Disjoint (c1G p t') (c1Hc p t t') ∧ c1Hc p t' t = c1Hc p t t' := by
  have eL : c1L p t' = c1L p t := by ext i; rw [m1L, m1L, ht]
  have s1 := c1G_sub p t
  have s2 : c1G p t' ⊆ c1L p t := eL ▸ c1G_sub p t'
  have gg : Disjoint (c1G p t) (c1G p t') := by
    rw [disjoint_left]; intro i; rw [m1G, m1G]; rintro ⟨a1, a2⟩ ⟨b1, b2⟩; exact hg ⟨a1.symm.trans b1, a2.symm.trans b2⟩
  have go : Disjoint (c1G p t ∪ c1G p t') (c1Hc p t t' ∪ (c1L p t)ᶜ) := by
    rw [disjoint_left]; intro i; have := @s1 i; have := @s2 i; simp only [c1Hc, mem_union, mem_sdiff, mem_compl]; tauto
  have ho : Disjoint (c1Hc p t t') (c1L p t)ᶜ := disjoint_of_subset_left sdiff_subset disjoint_compl_right
  have un : (c1G p t ∪ c1G p t') ∪ (c1Hc p t t' ∪ (c1L p t)ᶜ) = univ := by
    ext i; simp only [c1Hc, mem_union, mem_sdiff, mem_compl, mem_univ, iff_true]; tauto
  refine ⟨⟨gg, go, ho, un, ?_⟩, eL, ?_, ?_, ?_⟩
  · rw [← hI, ← card_univ, ← un, card_union_of_disjoint go, card_union_of_disjoint gg, card_union_of_disjoint ho, ← add_assoc]
  · have gl := disjoint_left.mp gg; ext i; have := @s2 i; have := @gl i; simp only [c1Hc, mem_union, mem_sdiff]; tauto
  · rw [disjoint_left]; intro i; simp only [c1Hc, mem_union, mem_sdiff]; tauto
  · unfold c1Hc; rw [eL, union_comm]

end P512S
