import ShrincsGolfCandidate.S2795.PairM1Step
/-! Tools for the rounds with 16 leaves: means over independent draws, for any leaf type `A`. -/
namespace P512S
set_option linter.unusedSectionVars false
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv umean_add)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm)
open Finset Function
variable {I : Type} [Fintype I] [DecidableEq I] {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]

/-- Draw coordinate `i` separately. -/
theorem mean_upd (i : I) (f : (I → A) → ℚ) : umean (I → A) f = umean A fun a => umean (I → A) fun r => f (update r i a) := by
  let e : A × (I → A) ≃ A × (I → A) :=
    { toFun := fun z => (z.2 i, update z.2 i z.1), invFun := fun z => (z.2 i, update z.2 i z.1)
      left_inv := fun z => by simp
      right_inv := fun z => by simp }
  have h1 := umean_equiv e fun z => f z.2
  rw [umean_prod, umean_prod] at h1
  simp only [e, Equiv.coe_fn_mk] at h1
  rw [h1, umean_const]

/-- `f` does not decrease when a draw moves out of `Sᶜ`: it increases with the hits in `S` and sees nothing else. -/
def Up (S : Finset A) (f : (I → A) → ℚ) : Prop := ∀ r i a b, b ∉ S → f (update r i b) ≤ f (update r i a)

/-- **Negative association** (tool T2) for functions of all draws. -/
theorem na (S : Finset A) (T : Finset I) : ∀ {f g : (I → A) → ℚ}, Dep T f → Dep T g → Up S f → Up Sᶜ g →
    umean (I → A) (fun r => f r * g r) ≤ umean (I → A) f * umean (I → A) g := by
  induction T using Finset.induction_on with
  | empty =>
    intro f g hf hg _ _
    obtain ⟨a⟩ := ‹Nonempty A›
    have : Nonempty A := ⟨a⟩
    have e1 : ∀ r, f r = f fun _ => a := fun r => hf _ _ (by simp)
    have e2 : ∀ r, g r = g fun _ => a := fun r => hg _ _ (by simp)
    rw [umean_congr e1, umean_congr e2, umean_congr fun r => by rw [e1 r, e2 r], umean_const, umean_const, umean_const]
  | insert i T _ ih =>
    intro f g hf hg uf ug
    have D : ∀ {f : (I → A) → ℚ}, Dep (insert i T) f → ∀ a, Dep T fun r => f (update r i a) := fun {f} hf a r r' h => hf _ _ fun j hj => by
      by_cases e : j = i
      · subst e; simp
      · rw [update_of_ne e, update_of_ne e]; exact h j ((mem_insert.mp hj).resolve_left e)
    have U : ∀ {f : (I → A) → ℚ} {S : Finset A}, Up S f → ∀ a, Up S fun r => f (update r i a) := fun {f S} uf a r j c b hb => by
      by_cases e : j = i
      · subst e; simp
      · show f _ ≤ f _
        rw [update_comm e, update_comm e]; exact uf _ _ _ _ hb
    rw [mean_upd i, mean_upd i f, mean_upd i g]
    refine (umean_mono fun a => ih (D hf a) (D hg a) (U uf a) (U ug a)).trans ?_
    have av : Antivary (fun a => umean (I → A) fun r => f (update r i a)) fun a => umean (I → A) fun r => g (update r i a) := by
      intro a b hab
      show umean _ _ ≤ umean _ _
      by_cases ha : b ∈ S
      · exact absurd (umean_mono fun r => ug r i a b (by simpa using ha)) (not_le.mpr hab)
      · exact umean_mono fun r => uf r i a b ha
    have c := av.card_mul_sum_le_sum_mul_sum
    unfold umean at c ⊢
    have p : (0 : ℚ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
    rw [div_mul_div_comm, div_le_div_iff₀ p (mul_pos p p)]
    nlinarith [mul_le_mul_of_nonneg_right c p.le]

/-- Hits of `S` in the leaf set `P`. -/
def hs (S : Finset I) (P : Finset A) (r : I → A) : ℕ := (S.filter fun i => r i ∈ P).card

theorem hs_dep (S : Finset I) (P : Finset A) : Dep S (hs S P) := fun r r' h => by
  unfold hs; congr 1; exact filter_congr fun i hi => by rw [h i hi]
theorem hs_le (S : Finset I) (P : Finset A) (r : I → A) : hs S P r ≤ S.card := card_filter_le _ _
theorem hs_union {S T : Finset I} (h : Disjoint S T) (P : Finset A) (r : I → A) : hs (S ∪ T) P r = hs S P r + hs T P r := by
  unfold hs; rw [filter_union, card_union_of_disjoint (disjoint_filter_filter h)]
theorem hs_mono {S T : Finset I} (h : S ⊆ T) (P : Finset A) (r : I → A) : hs S P r ≤ hs T P r := card_le_card (filter_subset_filter _ h)
theorem hs_leaf {P Q : Finset A} (h : Disjoint P Q) (S : Finset I) (r : I → A) : hs S (P ∪ Q) r = hs S P r + hs S Q r := by
  unfold hs
  rw [← card_union_of_disjoint]
  · congr 1; ext i; simp only [mem_filter, mem_union]; tauto
  · rw [disjoint_left]; intro i; simp only [mem_filter]; rintro ⟨_, h1⟩ ⟨_, h2⟩; exact disjoint_left.mp h h1 h2
theorem hs_empty (S : Finset I) (r : I → A) : hs S (∅ : Finset A) r = 0 := by simp [hs]
/-- Moving a draw into `P` cannot lose a hit. -/
theorem hs_up (S : Finset I) (P : Finset A) (r : I → A) (i : I) (a b : A) (h : b ∉ P) : hs S P (update r i b) ≤ hs S P (update r i a) := by
  refine card_le_card fun j hj => ?_
  rw [mem_filter] at hj ⊢
  by_cases e : j = i
  · subst e; simp [h] at hj
  · rw [update_of_ne e] at hj ⊢; exact hj

theorem hs_insert {i : I} {S : Finset I} (hi : i ∉ S) (P : Finset A) (r : I → A) (a : A) :
    hs (insert i S) P (update r i a) = hs S P r + if a ∈ P then 1 else 0 := by
  have e : hs S P (update r i a) = hs S P r := hs_dep S P _ _ fun j hj => update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
  rw [insert_eq, hs_union (by simpa using hi), e, add_comm]
  congr 1
  by_cases h : a ∈ P <;> simp [hs, filter_singleton, h]

/-- Product of weights: `x` on `P`, `y` on `Q`, `z` elsewhere. -/
def w3 (P Q : Finset A) (x y z : ℚ) (a : A) : ℚ := if a ∈ P then x else if a ∈ Q then y else z

theorem w3_prod {P Q : Finset A} (h : Disjoint P Q) (S : Finset I) (x y z : ℚ) (r : I → A) :
    ∏ i ∈ S, w3 P Q x y z (r i) = x ^ hs S P r * y ^ hs S Q r * z ^ (S.card - hs S P r - hs S Q r) := by
  induction S using Finset.induction_on with
  | empty => simp [hs]
  | insert i S hi ih =>
    have e := fun P : Finset A => hs_insert hi P r (r i)
    simp only [update_eq_self] at e
    have b := hs_le S (P ∪ Q) r
    rw [hs_leaf h] at b
    rw [prod_insert hi, ih, e, e, card_insert_of_notMem hi]
    by_cases h1 : r i ∈ P
    · have h2 : r i ∉ Q := disjoint_left.mp h h1
      rw [if_pos h1, if_neg h2, w3, if_pos h1, show S.card + 1 - (hs S P r + 1) - (hs S Q r + 0) = S.card - hs S P r - hs S Q r by omega]; ring
    · by_cases h2 : r i ∈ Q
      · rw [if_neg h1, if_pos h2, w3, if_neg h1, if_pos h2, show S.card + 1 - (hs S P r + 0) - (hs S Q r + 1) = S.card - hs S P r - hs S Q r by omega]; ring
      · rw [if_neg h1, if_neg h2, w3, if_neg h1, if_neg h2, show S.card + 1 - (hs S P r + 0) - (hs S Q r + 0) = S.card - hs S P r - hs S Q r + 1 by omega]; ring

/-- Binomial and trinomial sums. -/
def bin (n : ℕ) (β γ : ℚ) (F : ℕ → ℚ) : ℚ := ∑ i ∈ range (n + 1), (n.choose i : ℚ) * (β ^ i * γ ^ (n - i) * F i)
def tri (n : ℕ) (α β γ : ℚ) (F : ℕ → ℕ → ℚ) : ℚ := ∑ j ∈ range (n + 1), (n.choose j : ℚ) * (α ^ j * bin (n - j) β γ (F j))

theorem bin_succ (n : ℕ) (β γ : ℚ) (F : ℕ → ℚ) : bin (n + 1) β γ F = β * bin n β γ (fun i => F (i + 1)) + γ * bin n β γ F := by
  unfold bin
  rw [sum_choose_succ_mul (fun i k => β ^ i * γ ^ k * F i) n, add_comm, mul_sum, mul_sum]
  congr 1
  · exact sum_congr rfl fun i _ => by rw [pow_succ]; ring
  · refine sum_congr rfl fun i hi => ?_
    rw [show n + 1 - i = n - i + 1 by have := mem_range.mp hi; omega, pow_succ]; ring
theorem tri_succ (n : ℕ) (α β γ : ℚ) (F : ℕ → ℕ → ℚ) : tri (n + 1) α β γ F =
    α * tri n α β γ (fun j i => F (j + 1) i) + β * tri n α β γ (fun j i => F j (i + 1)) + γ * tri n α β γ F := by
  unfold tri
  rw [sum_choose_succ_mul (fun j k => α ^ j * bin k β γ (F j)) n, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [show n + 1 - i = n - i + 1 by have := mem_range.mp hi; omega, bin_succ, pow_succ]; ring

theorem bin_nn {n : ℕ} {β γ : ℚ} {F : ℕ → ℚ} (b : 0 ≤ β) (c : 0 ≤ γ) (h : ∀ i ≤ n, 0 ≤ F i) : 0 ≤ bin n β γ F :=
  sum_nonneg fun i hi => by have := h i (Nat.lt_succ_iff.mp (mem_range.mp hi)); positivity
theorem tri_nn {n : ℕ} {α β γ : ℚ} {F : ℕ → ℕ → ℚ} (a : 0 ≤ α) (b : 0 ≤ β) (c : 0 ≤ γ) (h : ∀ j i, j + i ≤ n → 0 ≤ F j i) : 0 ≤ tri n α β γ F :=
  sum_nonneg fun j hj => by
    have := bin_nn (n := n - j) (F := F j) b c fun i hi => h j i (by have := mem_range.mp hj; omega)
    positivity

/-- **Trinomial law** with a weight for every draw. -/
theorem mean_tri {P Q : Finset A} (h : Disjoint P Q) (φ : A → ℚ) (S : Finset I) : ∀ F : ℕ → ℕ → ℚ,
    umean (I → A) (fun r => (∏ i ∈ S, φ (r i)) * F (hs S P r) (hs S Q r)) =
      tri S.card ((∑ a ∈ P, φ a) / Fintype.card A) ((∑ a ∈ Q, φ a) / Fintype.card A) ((∑ a ∈ (P ∪ Q)ᶜ, φ a) / Fintype.card A) F := by
  induction S using Finset.induction_on with
  | empty => intro F; simp [hs, tri, bin, umean_const]
  | insert i S hi ih =>
    intro F
    rw [mean_upd i, card_insert_of_notMem hi, tri_succ, ← ih, ← ih, ← ih]
    have e : ∀ (r : I → A) a, (∏ j ∈ insert i S, φ (update r i a j)) = φ a * ∏ j ∈ S, φ (r j) := fun r a => by
      rw [prod_insert hi, update_self]; congr 1
      exact prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_of_not_mem hj hi)]
    simp only [e, hs_insert hi, mul_assoc, umean_mul_left]
    unfold umean
    rw [← sum_add_sum_compl (P ∪ Q), sum_union h,
      sum_congr (s₁ := P) rfl (g := fun a => φ a * ((∑ r : I → A, (∏ j ∈ S, φ (r j)) * F (hs S P r + 1) (hs S Q r)) / Fintype.card (I → A))),
      sum_congr (s₁ := Q) rfl (g := fun a => φ a * ((∑ r : I → A, (∏ j ∈ S, φ (r j)) * F (hs S P r) (hs S Q r + 1)) / Fintype.card (I → A))),
      sum_congr (s₁ := (P ∪ Q)ᶜ) rfl (g := fun a => φ a * ((∑ r : I → A, (∏ j ∈ S, φ (r j)) * F (hs S P r) (hs S Q r)) / Fintype.card (I → A))),
      ← sum_mul, ← sum_mul, ← sum_mul]
    · ring
    · intro a ha
      rw [mem_compl, mem_union, not_or] at ha
      simp [ha.1, ha.2]
    · intro a ha
      have : a ∉ P := disjoint_right.mp h ha
      simp [ha, this]
    · intro a ha
      have : a ∉ Q := disjoint_left.mp h ha
      simp [ha, this]

/-- Mean of a product of weights. -/
theorem mean_w (φ : A → ℚ) (S : Finset I) : umean (I → A) (fun r => ∏ i ∈ S, φ (r i)) = umean A φ ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp [umean_const]
  | insert i S hi ih =>
    rw [mean_upd i, card_insert_of_notMem hi, pow_succ, ← ih, mul_comm, ← umean_mul_right]
    refine umean_congr fun a => ?_
    rw [← umean_mul_left]
    refine umean_congr fun r => ?_
    rw [prod_insert hi, update_self]; congr 1
    exact prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_of_not_mem hj hi)]

theorem w_dep (φ : A → ℚ) (S : Finset I) : Dep S fun r : I → A => ∏ i ∈ S, φ (r i) := fun r r' h => prod_congr rfl fun i hi => by rw [h i hi]
end P512S
