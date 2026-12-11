import ShrincsGolfCandidate.S2795.PairDef
/-! Independence of functions of disjoint coordinates, means of hit counts. -/
namespace P512S
open P512X (sum_two hits_neg)
set_option linter.unusedSectionVars false
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv umean_add)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm umean_split_finset umean_restrict_finset)
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

/-- `f` depends only on the coordinates in `S`. -/
def Dep {A B : Type} (S : Finset I) (f : (I → A) → B) : Prop := ∀ r r', (∀ i ∈ S, r i = r' i) → f r = f r'

theorem Dep.mul {A : Type} {S T : Finset I} {f g : (I → A) → ℚ} (hf : Dep S f) (hg : Dep T g) : Dep (S ∪ T) fun r => f r * g r :=
  fun r r' h => by
    show f r * g r = f r' * g r'
    rw [hf r r' fun i hi => h i (mem_union_left _ hi), hg r r' fun i hi => h i (mem_union_right _ hi)]
theorem Dep.comp {A B C : Type} {S : Finset I} {f : (I → A) → B} (hf : Dep S f) (g : B → C) : Dep S fun r => g (f r) :=
  fun r r' h => congrArg g (hf r r' h)

theorem indep {A : Type} [Fintype A] [Nonempty A] {S T : Finset I} {f g : (I → A) → ℚ} (hf : Dep S f) (hg : Dep T g)
    (h : Disjoint S T) : umean (I → A) (fun r => f r * g r) = umean (I → A) f * umean (I → A) g := by
  obtain ⟨a⟩ := ‹Nonempty A›
  have e1 : ∀ (g1 : S → A) (g2 : {i : I // i ∉ S} → A), f (fun i => if hi : i ∈ S then g1 ⟨i, hi⟩ else g2 ⟨i, hi⟩) =
      f (fun i => if hi : i ∈ S then g1 ⟨i, hi⟩ else a) := fun g1 g2 => hf _ _ fun i hi => by simp [hi]
  have e2 : ∀ (g1 : S → A) (g2 : {i : I // i ∉ S} → A), g (fun i => if hi : i ∈ S then g1 ⟨i, hi⟩ else g2 ⟨i, hi⟩) =
      g (fun i => if hi : i ∈ S then a else g2 ⟨i, hi⟩) := fun g1 g2 => hg _ _ fun i hi => by
        have : i ∉ S := fun h' => disjoint_left.mp h h' hi
        simp [this]
  have : Nonempty A := ⟨a⟩
  rw [umean_split_finset S, umean_split_finset S f, umean_split_finset S g]
  simp_rw [e1, e2, umean_mul_left, umean_mul_right, umean_const]

/-- Hits of `S` at `l`. -/
def hc (S : Finset I) (l : Leaf) (r : I → Leaf) : ℕ := (S.filter fun i => r i = l).card

theorem hc_dep (S : Finset I) (l : Leaf) : Dep S (hc S l) := fun r r' h => by
  unfold hc; congr 1; exact filter_congr fun i hi => by rw [h i hi]
theorem hc_le (S : Finset I) (l : Leaf) (r : I → Leaf) : hc S l r ≤ S.card := card_filter_le _ _
theorem hc_union {S T : Finset I} (h : Disjoint S T) (l : Leaf) (r : I → Leaf) : hc (S ∪ T) l r = hc S l r + hc T l r := by
  unfold hc; rw [filter_union, card_union_of_disjoint (disjoint_filter_filter h)]
theorem hc_mono {S T : Finset I} (h : S ⊆ T) (l : Leaf) (r : I → Leaf) : hc S l r ≤ hc T l r := card_le_card (filter_subset_filter _ h)
theorem hc_two (S : Finset I) {l m : Leaf} (h : l ≠ m) (r : I → Leaf) : hc S l r + hc S m r ≤ S.card := by
  unfold hc
  rw [← card_union_of_disjoint]
  · exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  · rw [disjoint_left]; intro i; simp only [mem_filter]; rintro ⟨_, h1⟩ ⟨_, h2⟩; exact h (h1.symm.trans h2)

/-- Mean of a product of one factor per coordinate. -/
theorem mean_prod (S : Finset I) (φ : I → Leaf → ℚ) :
    umean (I → Leaf) (fun r => ∏ i ∈ S, φ i (r i)) = ∏ i ∈ S, umean Leaf (φ i) := by
  induction S using Finset.induction_on with
  | empty => simp [umean_const]
  | insert a S ha ih =>
    simp_rw [prod_insert ha]
    rw [← ih, indep (S := {a}) (T := S) (f := fun r => φ a (r a)) (g := fun r => ∏ i ∈ S, φ i (r i))]
    · congr 1
      have := umean_restrict_finset ({a} : Finset I) (A := Leaf) fun g => φ a (g ⟨a, mem_singleton_self a⟩)
      rw [this, ← umean_equiv (Equiv.funUnique ({a} : Finset I) Leaf)]
      exact umean_congr fun r => by congr 1
    · intro r r' h; show φ a (r a) = _; rw [h a (mem_singleton_self a)]
    · intro r r' h; exact prod_congr rfl fun i hi => by rw [h i hi]
    · simpa using ha

theorem pow_hc (S : Finset I) (l : Leaf) (x y : ℚ) (r : I → Leaf) :
    x ^ hc S l r * y ^ (S.card - hc S l r) = ∏ i ∈ S, if r i = l then x else y := by
  rw [prod_ite, prod_const, prod_const]
  congr 2
  have := card_filter_add_card_filter_not (s := S) (fun i => r i = l)
  unfold hc; omega

theorem mean_pow (S : Finset I) (l : Leaf) (x y : ℚ) :
    umean (I → Leaf) (fun r => x ^ hc S l r * y ^ (S.card - hc S l r)) = ((7 * y + x) / 8) ^ S.card := by
  simp_rw [pow_hc]
  rw [mean_prod S fun _ a => if a = l then x else y, prod_const]
  congr 1
  unfold umean
  rw [sum_ite, sum_const, sum_const, filter_ne', filter_eq']
  simp; ring

/-- Mean of `κ ^ (hits at m)` with exactly `J` hits at `l`. -/
theorem mean_two (S : Finset I) {l m : Leaf} (h : l ≠ m) (κ : ℚ) (J : ℕ) :
    umean (I → Leaf) (fun r => if hc S l r = J then κ ^ hc S m r else 0) =
      (S.card.choose J : ℚ) * (6 + κ) ^ (S.card - J) / 8 ^ S.card := by
  let φ : Finset I → I → Leaf → ℚ := fun T i a => if i ∈ T then (if a = l then 1 else 0) else if a = l then 0 else if a = m then κ else 1
  have key : ∀ r : I → Leaf, (if hc S l r = J then κ ^ hc S m r else 0) = ∑ T ∈ powersetCard J S, ∏ i ∈ S, φ T i (r i) := fun r => by
    have hne : ∀ T ∈ powersetCard J S, T ≠ S.filter (fun i => r i = l) → ∏ i ∈ S, φ T i (r i) = 0 := fun T hT hn => by
      by_contra h0
      change _ ≠ 0 at h0
      rw [prod_ne_zero_iff] at h0
      refine hn (Finset.ext fun i => ?_)
      rw [mem_filter]
      constructor
      · intro hi
        have hS := (mem_powersetCard.mp hT).1 hi
        have := h0 i hS
        simp only [φ, hi, if_true] at this
        exact ⟨hS, by by_contra hc; simp [hc] at this⟩
      · rintro ⟨hS, hl⟩
        by_contra hi
        have := h0 i hS
        simp [φ, hi, hl] at this
    by_cases hJ : hc S l r = J
    · rw [if_pos hJ, sum_eq_single (S.filter fun i => r i = l) (fun T hT hn => hne T hT hn)]
      · have : ∀ i ∈ S, φ (S.filter fun i => r i = l) i (r i) = if r i = m then κ else 1 := fun i hi => by
          by_cases hl : r i = l
          · simp [φ, hi, hl, h]
          · simp [φ, hl]
        rw [prod_congr rfl this, prod_ite, prod_const, prod_const_one, mul_one]; rfl
      · intro hn; exact absurd (mem_powersetCard.mpr ⟨filter_subset _ _, hJ⟩) hn
    · rw [if_neg hJ]
      refine (sum_eq_zero fun T hT => hne T hT fun e => hJ ?_).symm
      rw [← (mem_powersetCard.mp hT).2, e]; rfl
  simp_rw [key]
  rw [umean_sum]
  have m1 : umean Leaf (fun a => if a = l then (1 : ℚ) else 0) = 1 / 8 := by unfold umean; simp
  have m2 : umean Leaf (fun a => if a = l then 0 else if a = m then κ else 1) = (6 + κ) / 8 := by
    unfold umean
    rw [sum_two h _ 1 (fun a h1 h2 => by simp [h1, h2])]
    simp [h.symm]; ring
  have each : ∀ T ∈ powersetCard J S, umean (I → Leaf) (fun r => ∏ i ∈ S, φ T i (r i)) = (6 + κ) ^ (S.card - J) / 8 ^ S.card := fun T hT => by
    obtain ⟨hs, hJ⟩ := mem_powersetCard.mp hT
    rw [mean_prod S (φ T)]
    have : ∀ i ∈ S, umean Leaf (φ T i) = if i ∈ T then 1 / 8 else (6 + κ) / 8 := fun i _ => by
      by_cases hi : i ∈ T
      · simp only [φ, hi, if_true]; exact m1
      · simp only [φ, hi, if_false]; exact m2
    rw [prod_congr rfl this, prod_ite, prod_const, prod_const, filter_mem_eq_inter, inter_eq_right.mpr hs, hJ, filter_notMem_eq_sdiff,
      card_sdiff_of_subset hs, hJ, div_pow, div_pow, one_pow, div_mul_div_comm, one_mul, ← pow_add,
      Nat.add_sub_cancel' (hJ ▸ card_le_card hs)]
  rw [sum_congr rfl each, sum_const, card_powersetCard, nsmul_eq_mul, mul_div_assoc]

/-- Mean of a function of the hits of `S` at `l`. -/
theorem mean_hc (S : Finset I) (l : Leaf) (G : ℕ → ℚ) :
    umean (I → Leaf) (fun r => G (hc S l r)) = ∑ k ∈ range (S.card + 1), (bw S.card k : ℚ) / 8 ^ S.card * G k := by
  have e : ∀ r : I → Leaf, hc S l r = (univ.filter fun i : S => r i.val = l).card := fun r => (card_in S fun i => r i = l).symm
  simp_rw [e]
  rw [umean_restrict_finset S (A := Leaf) fun g => G (univ.filter fun i => g i = l).card, hits l G, Fintype.card_coe]
  rfl

/-- Hits at two different leaves are negatively associated. -/
theorem mean_neg (S : Finset I) {l m : Leaf} (h : l ≠ m) {F G : ℕ → ℚ} (hF : Monotone F) (hG : Monotone G) :
    umean (I → Leaf) (fun r => F (hc S l r) * G (hc S m r)) ≤
      umean (I → Leaf) (fun r => F (hc S l r)) * umean (I → Leaf) fun r => G (hc S m r) := by
  have e : ∀ H : ℕ → ℕ → ℚ, umean (I → Leaf) (fun r => H (hc S l r) (hc S m r)) =
      umean (Fin S.card → Leaf) fun r => H (P512X.hits r l) (P512X.hits r m) := fun H => by
    have e1 : ∀ (l : Leaf) (r : I → Leaf), hc S l r = (univ.filter fun i : S => r i.val = l).card :=
      fun l r => (card_in S fun i => r i = l).symm
    simp_rw [e1]
    rw [umean_restrict_finset S (A := Leaf) fun g => H (univ.filter fun i => g i = l).card (univ.filter fun i => g i = m).card,
      ← umean_equiv (Equiv.arrowCongr S.equivFin.symm (Equiv.refl Leaf))]
    refine umean_congr fun r => ?_
    have e2 : ∀ l : Leaf, (univ.filter fun i : S => (Equiv.arrowCongr S.equivFin.symm (Equiv.refl Leaf)) r i = l).card = P512X.hits r l :=
      fun l => by
        unfold P512X.hits
        rw [card_filter, ← S.equivFin.sum_comp]; rfl
    rw [e2, e2]
  have := hits_neg h S.card F G hF hG
  rw [e fun a b => F a * G b, e fun a _ => F a, e fun _ b => G b]
  unfold umean
  have c : (Fintype.card (Fin S.card → Leaf) : ℚ) = (Fintype.card Leaf : ℚ) ^ S.card := by simp
  rw [c, div_mul_div_comm, div_le_div_iff₀ (by simp) (by simp)]
  have p : (0 : ℚ) < (Fintype.card Leaf : ℚ) ^ S.card := by simp
  nlinarith [mul_le_mul_of_nonneg_right this p.le]
end P512S
