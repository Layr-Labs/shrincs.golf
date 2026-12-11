import ShrincsGolfCandidate.S2795.PathModel
/-!
# The local law of a round with 16 leaves as one integer sum (`PathLawA.lean`)

As `Law.lean` and `Law2.lean`, for four levels and any code (`dg` digits, `cp` caps). Leaf weights: `Y` at the target leaf, `V` at the leaves `Ex`, else 1.
-/
namespace P512E
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
open Finset
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean)

/-- `l` and `r` have the same ancestor above level `j`. -/
def agr (j : ℕ) (l r : L16) : Prop := l.val / 2 ^ (4 - j) = r.val / 2 ^ (4 - j)
instance (j : ℕ) (l r : L16) : Decidable (agr j l r) := inferInstanceAs (Decidable (_ = _))
/-- Sibling leaves at level `d`. -/
def Dl (l : L16) (d : Fin 4) : Finset L16 := univ.filter fun x => agr d l x ∧ ¬ agr (d + 1) l x
theorem mem_Dl {l x : L16} {d : Fin 4} : x ∈ Dl l d ↔ agr d l x ∧ ¬ agr (d + 1) l x := by simp [Dl]
theorem agr_succ : ∀ (j : Fin 4) (l x : L16), agr (j + 1) l x → agr j l x := by decide +kernel
theorem lev : ∀ (l x : L16) (d j : Fin 4), x ∈ Dl l d → ((agr j l x ∧ ¬ agr (j + 1) l x) ↔ j = d) ∧ (agr (j + 1) l x ↔ j < d) := by decide +kernel
theorem univ_Dl : ∀ l : L16, (univ : Finset L16) = insert l (univ.biUnion (Dl l)) := by decide +kernel
theorem not_Dl : ∀ l : L16, l ∉ univ.biUnion (Dl l) := by decide +kernel
theorem dis_Dl : ∀ (l : L16) (d e : Fin 4), d ≠ e → Disjoint (Dl l d) (Dl l e) := by decide +kernel

/-- Leaves of `Ex` and other leaves at each level. -/
def eL (mo : ℕ) (d : Fin 4) : ℕ := (Dl 0 d ∩ Ex mo 0).card
def rL (mo : ℕ) (d : Fin 4) : ℕ := (Dl 0 d \ Ex mo 0).card
def Mo (mo : ℕ) : Prop := ∀ (l : L16) (d : Fin 4), (Dl l d ∩ Ex mo l).card = eL mo d ∧ (Dl l d \ Ex mo l).card = rL mo d
theorem mo8 : Mo 8 := by unfold Mo; decide +kernel
theorem mo4 : Mo 4 := by unfold Mo; decide +kernel
def tE (mo : ℕ) : ℕ := ∑ d, eL mo d
def tR (mo : ℕ) : ℕ := ∑ d, rL mo d

/-- Upper difference. -/
def dd (f : ℕ → ℤ) (a : ℕ) : ℤ := f a - f (a + 1)
/-- Upper difference in all coordinates. -/
def nu (g : ℕ → ℕ → ℕ → ℕ → ℤ) (a b c d : ℕ) : ℤ := dd (fun a => dd (fun b => dd (fun c => dd (g a b c) d) c) b) a

section
attribute [local instance 10] Classical.propDecidable

noncomputable def ind (p : Prop) : ℤ := @ite _ p (Classical.propDecidable p) 1 0
theorem ind_t {p : Prop} (h : p) : ind p = 1 := if_pos h
theorem ind_f {p : Prop} (h : ¬ p) : ind p = 0 := if_neg h
theorem ind_nn (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num
theorem ind_iff {p q : Prop} (h : p ↔ q) : ind p = ind q := by rw [propext h]
theorem ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [ind, hp, hq]
theorem ind_all {α : Type} (S : Finset α) (p : α → Prop) : ind (∀ d ∈ S, p d) = ∏ d ∈ S, ind (p d) := by
  by_cases h : ∀ d ∈ S, p d
  · rw [ind_t h, prod_eq_one fun d hd => ind_t (h d hd)]
  · rw [ind_f h]
    push Not at h
    obtain ⟨d, hd, h⟩ := h
    exact (prod_eq_zero hd (ind_f h)).symm
/-- Inclusion and exclusion. -/
theorem ie {α : Type} (S : Finset α) (p : α → Prop) :
    ind (∀ d ∈ S, ¬ p d) = ∑ Q ∈ S.powerset, (-1) ^ Q.card * ind (∀ d ∈ Q, p d) := by
  have h : ∀ d, ind (¬ p d) = 1 + (-1) * ind (p d) := fun d => by by_cases hp : p d <;> simp [ind, hp]
  rw [ind_all]
  simp_rw [h]
  rw [prod_one_add]
  refine sum_congr rfl fun Q _ => ?_
  rw [prod_mul_distrib, prod_const, ind_all]
theorem sum_fn {F A : Type} [Fintype F] [DecidableEq F] [Fintype A] (f : A → ℤ) :
    ∑ r : F → A, ∏ i, f (r i) = (∑ x, f x) ^ Fintype.card F := by
  have := prod_univ_sum (fun _ : F => (univ : Finset A)) fun _ x => f x
  rw [Fintype.piFinset_univ, prod_const, card_univ] at this
  exact this.symm

/-! ### Leaf weights -/
/-- Weight of a leaf. -/
noncomputable def yw (mo : ℕ) (l : L16) (Y V : ℤ) (x : L16) : ℤ := if x = l then Y else if x ∈ Ex mo l then V else 1
theorem yw_prod {F : Type} [Fintype F] [DecidableEq F] (mo : ℕ) (l : L16) (Y V : ℤ) (r : F → L16) :
    ∏ i, yw mo l Y V (r i) = Y ^ hs univ {l} r * V ^ hs univ (Ex mo l) r := by
  have e : ∀ i, yw mo l Y V (r i) = (if r i ∈ ({l} : Finset L16) then Y else 1) * if r i ∈ Ex mo l then V else 1 := fun i => by
    unfold yw
    by_cases h : r i = l
    · have : l ∉ Ex mo l := by simp [Ex]
      simp [h, this]
    · simp [h]
  simp_rw [e]
  rw [prod_mul_distrib, prod_ite, prod_ite]; simp [hs]
theorem yw_Dl {mo : ℕ} (hm : Mo mo) (l : L16) (Y V : ℤ) (d : Fin 4) : ∑ x ∈ Dl l d, yw mo l Y V x = eL mo d * V + rL mo d := by
  rw [← sum_inter_add_sum_sdiff (Dl l d) (Ex mo l), ← (hm l d).1, ← (hm l d).2]
  have hl : ∀ x ∈ Dl l d, x ≠ l := fun x hx h => not_Dl l (mem_biUnion.mpr ⟨d, mem_univ d, h ▸ hx⟩)
  rw [sum_congr rfl (g := fun _ => V) fun x hx => ?_, sum_congr rfl (s₁ := Dl l d \ Ex mo l) (g := fun _ => 1) fun x hx => ?_]
  · simp
  · rw [mem_sdiff] at hx; simp [yw, hl x hx.1, hx.2]
  · rw [mem_inter] at hx; simp [yw, hl x hx.1, hx.2]
/-- Sum over all leaves, by level. -/
theorem sum_lev (l : L16) (f : L16 → ℤ) : ∑ x, f x = f l + ∑ d, ∑ x ∈ Dl l d, f x := by
  rw [univ_Dl l, sum_insert (not_Dl l), sum_biUnion fun d _ e _ h => dis_Dl l d e h]
theorem yw_sum {mo : ℕ} (hm : Mo mo) (l : L16) (Y V : ℤ) : ∑ x, yw mo l Y V x = Y + tE mo * V + tR mo := by
  rw [sum_lev l]; simp_rw [yw_Dl hm]
  rw [sum_add_distrib, ← sum_mul]; unfold tE tR; push_cast; simp [yw]; ring

/-! ### Foreign signatures -/
def nE (mo : ℕ) (Q : Finset (Fin 4)) : ℕ := ∑ d ∈ Q, eL mo d
def nR (mo : ℕ) (Q : Finset (Fin 4)) : ℕ := ∑ d ∈ Q, rL mo d
/-- Foreign signatures: no level of `S` has all its sibling leaves visited. -/
def FS (mo : ℕ) (S : Finset (Fin 4)) (b : ℕ) (Y V : ℤ) : ℤ :=
  ∑ Q ∈ S.powerset, (-1) ^ Q.card * ∑ i ∈ range (nE mo Q + 1), ∑ j ∈ range (nR mo Q + 1),
    ((nE mo Q).choose i * (-1) ^ i) * ((nR mo Q).choose j * (-1) ^ j) * (Y + ((tE mo : ℤ) - i) * V + ((tR mo : ℤ) - j)) ^ b

theorem foreign {F : Type} [Fintype F] [DecidableEq F] {mo : ℕ} (hm : Mo mo) (l : L16) (S : Finset (Fin 4)) (Y V : ℤ) :
    ∑ r : F → L16, ind (∀ d ∈ S, ¬ ∀ x ∈ Dl l d, ∃ i, r i = x) * ∏ i, yw mo l Y V (r i) = FS mo S (Fintype.card F) Y V := by
  let DE : Finset (Fin 4) → Finset L16 := fun Q => Q.biUnion fun d => Dl l d ∩ Ex mo l
  let DR : Finset (Fin 4) → Finset L16 := fun Q => Q.biUnion fun d => Dl l d \ Ex mo l
  have cE : ∀ Q, (DE Q).card = nE mo Q := fun Q => by
    rw [card_biUnion fun d _ e _ h => disjoint_of_subset_left inter_subset_left (disjoint_of_subset_right inter_subset_left (dis_Dl l d e h))]
    exact sum_congr rfl fun d _ => (hm l d).1
  have cR : ∀ Q, (DR Q).card = nR mo Q := fun Q => by
    rw [card_biUnion fun d _ e _ h => disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right sdiff_subset (dis_Dl l d e h))]
    exact sum_congr rfl fun d _ => (hm l d).2
  have av : ∀ (r : F → L16) (D : Finset L16), ind (∀ x ∈ D, ∃ i, r i = x) = ∑ A ∈ D.powerset, (-1) ^ A.card * ∏ i, ind (r i ∉ A) := fun r D => by
    rw [ind_iff (show (∀ x ∈ D, ∃ i, r i = x) ↔ ∀ x ∈ D, ¬ ∀ i, r i ≠ x by simp), ie]
    refine sum_congr rfl fun A _ => ?_
    rw [← ind_all]
    congr 1
    exact ind_iff ⟨fun h i _ hi => h _ hi i rfl, fun h x hx i hi => h i (mem_univ i) (hi ▸ hx)⟩
  have h1 : ∀ r : F → L16, ind (∀ d ∈ S, ¬ ∀ x ∈ Dl l d, ∃ i, r i = x) = ∑ Q ∈ S.powerset, (-1) ^ Q.card *
      ∑ A ∈ (DE Q).powerset, ∑ B ∈ (DR Q).powerset, ((-1) ^ A.card * (-1) ^ B.card) * ∏ i, (ind (r i ∉ A) * ind (r i ∉ B)) := fun r => by
    rw [ie]
    refine sum_congr rfl fun Q _ => ?_
    congr 1
    have e : (∀ d ∈ Q, ∀ x ∈ Dl l d, ∃ i, r i = x) ↔ (∀ x ∈ DE Q, ∃ i, r i = x) ∧ ∀ x ∈ DR Q, ∃ i, r i = x := by
      simp only [DE, DR, mem_biUnion, mem_inter, mem_sdiff]
      constructor
      · exact fun h => ⟨fun x ⟨d, hd, hx⟩ => h d hd x hx.1, fun x ⟨d, hd, hx⟩ => h d hd x hx.1⟩
      · intro h d hd x hx
        by_cases hE : x ∈ Ex mo l
        · exact h.1 x ⟨d, hd, hx, hE⟩
        · exact h.2 x ⟨d, hd, hx, hE⟩
    rw [ind_iff e, ind_and, av, av, sum_mul_sum]
    exact sum_congr rfl fun A _ => sum_congr rfl fun B _ => by rw [prod_mul_distrib]; ring
  have h2 : ∀ Q, ∀ A ∈ (DE Q).powerset, ∀ B ∈ (DR Q).powerset, ∑ r : F → L16, (∏ i, (ind (r i ∉ A) * ind (r i ∉ B))) * ∏ i, yw mo l Y V (r i) =
      (Y + ((tE mo : ℤ) - A.card) * V + ((tR mo : ℤ) - B.card)) ^ Fintype.card F := fun Q A hA B hB => by
    rw [mem_powerset] at hA hB
    have aE : ∀ x ∈ A, x ≠ l ∧ x ∈ Ex mo l := fun x hx => by
      obtain ⟨d, _, h⟩ := mem_biUnion.mp (hA hx)
      rw [mem_inter] at h
      exact ⟨fun h' => not_Dl l (mem_biUnion.mpr ⟨d, mem_univ d, h' ▸ h.1⟩), h.2⟩
    have bR : ∀ x ∈ B, x ≠ l ∧ x ∉ Ex mo l := fun x hx => by
      obtain ⟨d, _, h⟩ := mem_biUnion.mp (hB hx)
      rw [mem_sdiff] at h
      exact ⟨fun h' => not_Dl l (mem_biUnion.mpr ⟨d, mem_univ d, h' ▸ h.1⟩), h.2⟩
    simp_rw [← prod_mul_distrib]
    rw [sum_fn fun x => ind (x ∉ A) * ind (x ∉ B) * yw mo l Y V x]
    congr 1
    have e : ∀ x : L16, ind (x ∉ A) * ind (x ∉ B) * yw mo l Y V x = yw mo l Y V x - ((if x ∈ A then V else 0) + if x ∈ B then 1 else 0) := fun x => by
      by_cases ha : x ∈ A
      · have hb : x ∉ B := fun h => (bR x h).2 (aE x ha).2
        simp [ind, ha, hb, yw, aE x ha]
      · by_cases hb : x ∈ B
        · simp [ind, ha, hb, yw, bR x hb]
        · simp [ind, ha, hb]
    simp_rw [e]
    rw [sum_sub_distrib, sum_add_distrib, yw_sum hm, sum_ite_mem, sum_ite_mem, univ_inter, univ_inter]
    simp only [sum_const, nsmul_eq_mul, mul_one]; ring
  simp_rw [h1, sum_mul]
  rw [sum_comm]
  unfold FS
  refine sum_congr rfl fun Q _ => ?_
  simp_rw [mul_assoc ((-1 : ℤ) ^ Q.card), ← mul_sum, sum_mul]
  congr 1
  rw [sum_comm, ← cE Q, ← cR Q]
  have pE := sum_powerset_apply_card (fun i => (-1 : ℤ) ^ i * ∑ j ∈ range ((DR Q).card + 1), ((DR Q).card.choose j * (-1) ^ j) *
    (Y + ((tE mo : ℤ) - i) * V + ((tR mo : ℤ) - j)) ^ Fintype.card F) (x := DE Q)
  simp only [nsmul_eq_mul] at pE
  have R : ∑ i ∈ range ((DE Q).card + 1), ∑ j ∈ range ((DR Q).card + 1), ((DE Q).card.choose i * (-1) ^ i) * ((DR Q).card.choose j * (-1) ^ j) *
      (Y + ((tE mo : ℤ) - i) * V + ((tR mo : ℤ) - j)) ^ Fintype.card F = ∑ A ∈ (DE Q).powerset, (-1 : ℤ) ^ A.card * ∑ j ∈ range ((DR Q).card + 1),
      ((DR Q).card.choose j * (-1) ^ j) * (Y + ((tE mo : ℤ) - A.card) * V + ((tR mo : ℤ) - j)) ^ Fintype.card F := by
    rw [pE]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [R]
  refine sum_congr rfl fun A hA => ?_
  rw [sum_comm]
  have pR := sum_powerset_apply_card (fun j => (-1 : ℤ) ^ j * (Y + ((tE mo : ℤ) - A.card) * V + ((tR mo : ℤ) - j)) ^ Fintype.card F) (x := DR Q)
  simp only [nsmul_eq_mul] at pR
  rw [sum_congr rfl fun j _ => mul_assoc _ _ _, ← pR, mul_sum]
  refine sum_congr rfl fun B hB => ?_
  simp_rw [mul_assoc]
  rw [← mul_sum, ← mul_sum, h2 Q A hA B hB]
end
end P512E
