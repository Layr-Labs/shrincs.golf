import ShrincsGolfCandidate.S2795.PairR1Core
/-! Tools for round 0: draws `p : I → A` (first owner and leaf together), split by the signatures that fall into given cells. -/
namespace P512S
set_option linter.unusedSectionVars false
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv umean_add)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm umean_split_finset umean_restrict_finset)
open Finset Function
variable {I : Type} [Fintype I] [DecidableEq I] {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]

/-- All draws of `T` fall into `E`. -/
def inC (E : Finset A) (T : Finset I) (p : I → A) : ℚ := ∏ i ∈ T, if p i ∈ E then 1 else 0
theorem inC_dep (E : Finset A) (T : Finset I) : Dep T (inC E T) := w_dep (fun a => if a ∈ E then 1 else 0) T
theorem inC_eq (E : Finset A) (T : Finset I) (p : I → A) : inC E T p = if ∀ i ∈ T, p i ∈ E then 1 else 0 := by
  unfold inC
  split_ifs with h
  · exact prod_eq_one fun i hi => if_pos (h i hi)
  · push Not at h; obtain ⟨i, hi, h⟩ := h; exact prod_eq_zero hi (if_neg h)
theorem inC_nn (E : Finset A) (T : Finset I) (p : I → A) : 0 ≤ inC E T p := by rw [inC_eq]; split_ifs <;> norm_num
/-- Compare under the condition only. -/
theorem inC_le {E : Finset A} {T : Finset I} {p : I → A} {x y : ℚ} (h : (∀ i ∈ T, p i ∈ E) → x ≤ y) : inC E T p * x ≤ inC E T p * y := by
  rw [inC_eq]; split_ifs with c
  · simpa using h c
  · simp
theorem inC_congr {E : Finset A} {T : Finset I} {p : I → A} {x y : ℚ} (h : (∀ i ∈ T, p i ∈ E) → x = y) : inC E T p * x = inC E T p * y :=
  le_antisymm (inC_le fun c => (h c).le) (inC_le fun c => (h c).ge)

/-- Split by the set of draws in `H`. -/
theorem inC_split {E H : Finset A} (h : H ⊆ E) (T : Finset I) (p : I → A) : inC E T p = ∑ C ∈ T.powerset, inC H C p * inC (E \ H) (T \ C) p := by
  unfold inC
  rw [← prod_add]
  refine prod_congr rfl fun i _ => ?_
  by_cases h1 : p i ∈ H
  · simp [h1, h h1]
  · simp [h1]
theorem inC_univ (T : Finset I) (p : I → A) : inC univ T p = 1 := by simp [inC]

theorem hs_all {P E : Finset A} {T : Finset I} {p : I → A} (h : ∀ i ∈ T, p i ∈ E) (hd : E ⊆ P) : hs T P p = T.card := by
  unfold hs; rw [filter_true_of_mem fun i hi => hd (h i hi)]
theorem hs_none {P E : Finset A} {T : Finset I} {p : I → A} (h : ∀ i ∈ T, p i ∈ E) (hd : Disjoint E P) : hs T P p = 0 := by
  unfold hs; rw [card_eq_zero, filter_false_of_mem fun i hi => disjoint_left.mp hd (h i hi)]

/-- Draws conditioned on `E`: uniform on `E`. -/
theorem mean_sub (E : Finset A) [Nonempty E] (T : Finset I) : ∀ {f : (I → A) → ℚ}, Dep T f →
    umean (I → A) (fun p => inC E T p * f p) = ((E.card : ℚ) / Fintype.card A) ^ T.card * umean (I → E) fun p => f fun i => (p i).val := by
  induction T using Finset.induction_on with
  | empty =>
    intro f hf
    obtain ⟨a⟩ := ‹Nonempty A›
    have : Nonempty A := ⟨a⟩
    have e1 : ∀ r, f r = f fun _ => a := fun r => hf _ _ (by simp)
    simp only [inC, prod_empty, one_mul, card_empty, pow_zero]
    rw [umean_congr e1, umean_const, umean_congr fun p : I → E => e1 _, umean_const]
  | insert i T hi ih =>
    intro f hf
    have D : ∀ a, Dep T fun r => f (update r i a) := fun a r r' h => hf _ _ fun j hj => by
      by_cases e : j = i
      · subst e; simp
      · rw [update_of_ne e, update_of_ne e]; exact h j ((mem_insert.mp hj).resolve_left e)
    rw [mean_upd i, mean_upd i (fun p : I → E => f fun i => (p i).val), card_insert_of_notMem hi, pow_succ]
    have e : ∀ (r : I → A) a, inC E (insert i T) (update r i a) = (if a ∈ E then 1 else 0) * inC E T r := fun r a => by
      unfold inC; rw [prod_insert hi, update_self]; congr 1
      exact prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_of_not_mem hj hi)]
    have e2 : ∀ (p : I → E) (a : E), (fun j => (update p i a j).val) = update (fun j => (p j).val) i a.val := fun p a => by
      funext j; by_cases h : j = i
      · subst h; simp
      · simp [h]
    simp only [e, e2, mul_assoc, umean_mul_left]
    rw [umean_congr fun a => by rw [ih (D a)]]
    unfold umean
    simp only [ite_mul, one_mul, zero_mul]
    rw [sum_ite_mem, univ_inter, ← sum_coe_sort E, ← mul_sum, Fintype.card_coe]
    have p : (0 : ℚ) < E.card := by have := Finset.nonempty_coe_sort.mp ‹Nonempty E›; exact_mod_cast this.card_pos
    field_simp

theorem tri_scale (n : ℕ) (s α β γ : ℚ) (F : ℕ → ℕ → ℚ) : tri n (s * α) (s * β) (s * γ) F = s ^ n * tri n α β γ F := by
  induction n generalizing F with
  | zero => simp [tri, bin]
  | succ n ih => rw [tri_succ, tri_succ, ih, ih, ih, pow_succ]; ring

/-- Counts of two disjoint cell sets under draws that stay in `E`. -/
theorem mean_E {E B H : Finset A} (hB : B ⊆ E) (hH : H ⊆ E) (d : Disjoint B H) (T : Finset I) (F : ℕ → ℕ → ℚ) :
    umean (I → A) (fun p => inC E T p * F (hs T B p) (hs T H p)) =
      tri T.card (B.card / Fintype.card A) (H.card / Fintype.card A) (((E.card : ℚ) - B.card - H.card) / Fintype.card A) F := by
  unfold inC
  rw [mean_tri d (fun a => if a ∈ E then 1 else 0) T F]
  have e : ∀ S ⊆ E, (∑ a ∈ S, if a ∈ E then (1 : ℚ) else 0) = S.card := fun S h => by
    rw [sum_congr rfl fun a ha => if_pos (h ha)]; simp
  have e3 : (∑ a ∈ (B ∪ H)ᶜ, if a ∈ E then (1 : ℚ) else 0) = (E.card : ℚ) - B.card - H.card := by
    have := sum_add_sum_compl (B ∪ H) fun a => if a ∈ E then (1 : ℚ) else 0
    have t : (∑ a : A, if a ∈ E then (1 : ℚ) else 0) = E.card := by rw [sum_ite_mem, univ_inter, sum_const, nsmul_one]
    rw [e _ (union_subset hB hH), card_union_of_disjoint d, t] at this
    push_cast at this; linarith
  rw [e B hB, e H hH, e3]

/-- One target table, increasing in both counts up to `R` draws. -/
structure Inc (R : ℕ) (P : ℕ → ℕ → ℚ) : Prop where
  nn : ∀ b h, b + h ≤ R → 0 ≤ P b h
  up : ∀ b h b' h', b ≤ b' → h ≤ h' → b' + h' ≤ R → P b h ≤ P b' h'

/-- Mean of `P` over `R` draws in a set of `e` cells, `b` and `h` of them counted. -/
def avP (P : ℕ → ℕ → ℚ) (e b h : ℚ) (R c : ℕ) : ℚ := tri R (b / e) (h / e) ((e - b - h) / e) fun j k => P j (k + c)
/-- Product of two tables: `cc` of `D` cells count for both targets, `e` cells count for at most one. -/
def prV (P P' : ℕ → ℕ → ℚ) (D e b h cc : ℚ) (R : ℕ) : ℚ := ∑ c ∈ range (R + 1), (R.choose c : ℚ) * ((cc / D) ^ c * (e / D) ^ (R - c) * (avP P e b h (R - c) c * avP P' e b h (R - c) c))

theorem hs_pairU {B H : Finset A} {R : ℕ} {P : ℕ → ℕ → ℚ} (h : Inc R P) (d : Disjoint B H) {T : Finset I} (c : ℕ) (hT : T.card + c ≤ R) {S : Finset A} (hB : B ⊆ S) (hH : H ⊆ S) :
    Up S fun p : I → A => P (hs T B p) (hs T H p + c) := fun p i a b hb => by
  have := hs_le T (B ∪ H) (update p i a)
  rw [hs_leaf d] at this
  exact h.up _ _ _ _ (hs_up T B p i a b fun x => hb (hB x)) (Nat.add_le_add_right (hs_up T H p i a b fun x => hb (hH x)) _) (by omega)

/-- **Tool T2 for the signatures outside the own groups.** The common cells `C` are counted exactly. -/
theorem restP {E B H B' H' C : Finset A} (hC : C ⊆ E) (hB : B ⊆ E \ C) (hH : H ⊆ E \ C) (hB' : B' ⊆ E \ C) (hH' : H' ⊆ E \ C) (d : Disjoint B H) (d' : Disjoint B' H')
    (dd : Disjoint (B ∪ H) (B' ∪ H')) (ne : (E \ C).Nonempty) (T : Finset I) {P P' : ℕ → ℕ → ℚ} (hP : Inc T.card P) (hP' : Inc T.card P') (cB : B'.card = B.card) (cH : H'.card = H.card) :
    umean (I → A) (fun p => inC E T p * (P (hs T B p) (hs T H p + hs T C p) * P' (hs T B' p) (hs T H' p + hs T C p))) ≤
      prV P P' (Fintype.card A) (E \ C).card B.card H.card C.card T.card := by
  have ne' : Nonempty (E \ C : Finset A) := ne.to_subtype
  have e0 : (0 : ℚ) < (E \ C).card := by exact_mod_cast ne.card_pos
  have D0 : (0 : ℚ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have one : ∀ c, umean (I → A) (fun p => inC C c p * 1) = ((C.card : ℚ) / Fintype.card A) ^ c.card := fun c => by
    unfold inC; simp only [mul_one]
    rw [mean_w (fun a => if a ∈ C then 1 else 0) c]; congr 1; unfold umean; rw [sum_ite_mem, univ_inter, sum_const, nsmul_one]
  unfold prV
  rw [umean_congr fun p => by rw [inC_split hC, sum_mul], umean_sum]
  have := sum_powerset_apply_card (fun c => ((C.card : ℚ) / Fintype.card A) ^ c * ((E \ C).card / Fintype.card A) ^ (T.card - c) *
    (avP P (E \ C).card B.card H.card (T.card - c) c * avP P' (E \ C).card B.card H.card (T.card - c) c)) (x := T)
  simp only [nsmul_eq_mul] at this
  rw [← this]
  refine sum_le_sum fun c hc => ?_
  have hc' := mem_powerset.mp hc
  have cT : (T \ c).card = T.card - c.card := card_sdiff_of_subset hc'
  have le := card_le_card hc'
  -- on the event, the counts split
  have av : ∀ (P : ℕ → ℕ → ℚ) (B₁ H₁ : Finset A), Disjoint B₁ H₁ → B₁ ⊆ E \ C → H₁ ⊆ E \ C → B₁.card = B.card → H₁.card = H.card →
      umean (I → (E \ C : Finset A)) (fun p => P (hs (T \ c) B₁ fun i => (p i).val) (hs (T \ c) H₁ (fun i => (p i).val) + c.card)) =
        avP P (E \ C).card B.card H.card (T.card - c.card) c.card := fun P B₁ H₁ d₁ b1 h1 cb ch => by
    have a := mean_E b1 h1 d₁ (T \ c) fun j k => P j (k + c.card)
    rw [mean_sub (E \ C) (T \ c) (f := fun p => P (hs (T \ c) B₁ p) (hs (T \ c) H₁ p + c.card)) fun p p' h => by simp only [hs_dep _ _ p p' h]] at a
    have s : ∀ x : ℚ, x / (Fintype.card A : ℚ) = (E \ C).card / Fintype.card A * (x / (E \ C).card) := fun x => by field_simp
    rw [s B₁.card, s H₁.card, s (((E \ C).card : ℚ) - _ - _), tri_scale, cb, ch] at a
    have s0 : ((E \ C).card / Fintype.card A : ℚ) ^ (T \ c).card ≠ 0 := (pow_pos (div_pos e0 D0) _).ne'
    rw [mul_left_cancel₀ s0 a, cT]; rfl
  calc _ = umean (I → A) (fun p => (inC C c p * 1) * (inC (E \ C) (T \ c) p * (P (hs (T \ c) B p) (hs (T \ c) H p + c.card) * P' (hs (T \ c) B' p) (hs (T \ c) H' p + c.card)))) := by
        refine umean_congr fun p => ?_
        rw [mul_one, mul_assoc]
        refine inC_congr fun h1 => inC_congr fun h2 => ?_
        have z : ∀ S ⊆ E \ C, hs T S p = hs (T \ c) S p := fun S hS => by
          rw [← union_sdiff_of_subset hc', hs_union disjoint_sdiff, hs_none h1 (disjoint_of_subset_right hS disjoint_sdiff), zero_add, union_sdiff_of_subset hc']
        have zC : hs T C p = c.card := by
          rw [← union_sdiff_of_subset hc', hs_union disjoint_sdiff, hs_all h1 subset_rfl, hs_none h2 sdiff_disjoint, add_zero]
        rw [z B hB, z H hH, z B' hB', z H' hH', zC]
    _ = ((C.card : ℚ) / Fintype.card A) ^ c.card * (((E \ C).card / Fintype.card A) ^ (T.card - c.card) * umean (I → (E \ C : Finset A)) (fun p =>
          P (hs (T \ c) B fun i => (p i).val) (hs (T \ c) H (fun i => (p i).val) + c.card) * P' (hs (T \ c) B' fun i => (p i).val) (hs (T \ c) H' (fun i => (p i).val) + c.card))) := by
        have dp : Dep (T \ c) fun p : I → A => P (hs (T \ c) B p) (hs (T \ c) H p + c.card) * P' (hs (T \ c) B' p) (hs (T \ c) H' p + c.card) := fun p p' h => by
          simp only [hs_dep _ _ p p' h]
        rw [indep (S := c) (T := T \ c) ((inC_dep C c).comp (· * 1))
          (fun p p' h => by show inC _ _ p * _ = inC _ _ p' * _; exact congrArg₂ _ (inC_dep (E \ C) _ p p' h) (dp p p' h)) disjoint_sdiff, one,
          mean_sub (E \ C) (T \ c) dp, cT]
    _ ≤ _ := by
        rw [mul_assoc, ← av P B H d hB hH rfl rfl, ← av P' B' H' d' hB' hH' cB cH]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
        have up : ∀ (P : ℕ → ℕ → ℚ) (B H S : Finset A), Inc T.card P → Disjoint B H → B ⊆ S → H ⊆ S →
            Up (univ.filter fun x : (E \ C : Finset A) => x.val ∈ S) fun p : I → (E \ C : Finset A) => P (hs (T \ c) B fun i => (p i).val) (hs (T \ c) H (fun i => (p i).val) + c.card) :=
          fun P B H S hP d hB hH p i a b hb => by
            have e2 : ∀ a, (fun j => (update p i a j).val) = update (fun j => (p j).val) i a.val := fun a => by
              funext j; by_cases h : j = i
              · subst h; simp
              · simp [h]
            simp only [e2]
            exact hs_pairU hP d c.card (by omega) hB hH (fun j => (p j).val) i a b (by simpa using hb)
        refine na (univ.filter fun x : (E \ C : Finset A) => x.val ∈ B ∪ H) (T \ c) (fun p p' h => ?_) (fun p p' h => ?_) (up P B H _ hP d subset_union_left subset_union_right) ?_
        · simp only [hs_dep (T \ c) _ (fun i => (p i).val) (fun i => (p' i).val) fun i hi => by rw [h i hi]]
        · simp only [hs_dep (T \ c) _ (fun i => (p i).val) (fun i => (p' i).val) fun i hi => by rw [h i hi]]
        · have := up P' B' H' (B ∪ H)ᶜ hP' d' (fun x hx => mem_compl.mpr fun h => disjoint_left.mp dd h (mem_union_left _ hx)) (fun x hx => mem_compl.mpr fun h => disjoint_left.mp dd h (mem_union_right _ hx))
          rwa [show (univ.filter fun x : (E \ C : Finset A) => x.val ∈ (B ∪ H)ᶜ) = (univ.filter fun x : (E \ C : Finset A) => x.val ∈ B ∪ H)ᶜ by ext x; simp only [mem_compl, mem_filter, mem_univ, true_and]] at this
end P512S
