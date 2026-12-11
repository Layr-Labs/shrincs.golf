import ShrincsGolfCandidate.S2795.PathLawA
/-! # Thresholds and the counting lemma for four levels (`PathLawB.lean`) -/
namespace P512E
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
open Finset

section
attribute [local instance 10] Classical.propDecidable
variable {Om : Type} [Fintype Om] (dg : Om → Fin 4 → ℕ) (cp : Fin 4 → ℕ)
variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- **Local coverage** of word `w` at leaf `l`: the signatures `Z` of the group visit the leaves `r`; those of the target's owner (`M`) sign `v`. -/
def cov4 (M : Finset Z) (l : L16) (r : Z → L16) (v : M → Om) (w : Om) : Prop :=
  (∀ j : Fin 4, (∃ i : M, agr j l (r i) ∧ (¬ agr (j + 1) l (r i) ∨ dg w j ≤ dg (v i) j)) ∨
    ∀ x : L16, agr j l x → ¬ agr (j + 1) l x → ∃ i, r i = x) ∧ (M.Nonempty ∨ ∃ i, r i = l)

/-- Threshold of level `j`: words with a smaller digit are covered there. -/
noncomputable def tau (M : Finset Z) (l : L16) (r : Z → L16) (v : M → Om) (j : Fin 4) : ℕ :=
  if (∃ i : M, agr j l (r i) ∧ ¬ agr (j + 1) l (r i)) ∨ ∀ x : L16, agr j l x → ¬ agr (j + 1) l x → ∃ i, r i = x then
    cp j + 1 else univ.sup fun i : M => if agr (j + 1) l (r i) then dg (v i) j + 1 else 0

/-- One own signature (leaf `x`, word `w`) stays below the grid point. -/
def okS (t : Fin 4 → ℕ) (l x : L16) (w : Om) : Prop :=
  ∀ j : Fin 4, (t j ≤ cp j → ¬ (agr j l x ∧ ¬ agr (j + 1) l x)) ∧ (agr (j + 1) l x → dg w j < t j)

/-- Words of an own signature that leaves the target path at level `d`, below the grid point; `Tc`: at the target leaf. -/
noncomputable def ow (t : Fin 4 → ℕ) (d : Fin 4) : ℤ := ∑ w : Om, ind (cp d < t d ∧ ∀ j < d, dg w j < t j)
noncomputable def Tc (t : Fin 4 → ℕ) : ℤ := ∑ w : Om, ind (∀ j, dg w j < t j)
/-- One own signature: weight `Y` at the target leaf, `V` in `Ex`. -/
noncomputable def own (mo : ℕ) (t : Fin 4 → ℕ) (Y V : ℤ) : ℤ := Tc dg t * Y + ∑ d, ow dg cp t d * (eL mo d * V + rL mo d)

variable {dg cp}
theorem tau_cap (hc : ∀ w j, dg w j ≤ cp j) (M : Finset Z) (l : L16) (r : Z → L16) (v : M → Om) (j : Fin 4) : tau dg cp M l r v j ≤ cp j + 1 := by
  unfold tau
  split_ifs
  · exact le_rfl
  · refine Finset.sup_le fun i _ => ?_
    split_ifs
    · exact Nat.succ_le_succ (hc _ _)
    · exact Nat.zero_le _

theorem cov_tau (hc : ∀ w j, dg w j ≤ cp j) (M : Finset Z) (l : L16) (r : Z → L16) (v : M → Om) (w : Om) (h : M.Nonempty ∨ ∃ i, r i = l) :
    cov4 dg M l r v w ↔ ∀ j, dg w j < tau dg cp M l r v j := by
  unfold cov4
  rw [and_iff_left h]
  refine forall_congr' fun j => ?_
  unfold tau
  split_ifs with hf
  · refine iff_of_true ?_ (Nat.lt_succ_of_le (hc _ _))
    rcases hf with ⟨i, h1, h2⟩ | hf
    · exact Or.inl ⟨i, h1, Or.inl h2⟩
    · exact Or.inr hf
  · rw [Finset.lt_sup_iff]
    push Not at hf
    constructor
    · rintro (⟨i, h1, h2⟩ | h1)
      · have h3 := hf.1 i h1
        refine ⟨i, mem_univ i, ?_⟩
        rw [if_pos h3]
        exact Nat.lt_succ_of_le (h2.resolve_left fun h => h h3)
      · obtain ⟨x, a, b, c⟩ := hf.2
        obtain ⟨i, hi⟩ := h1 x a b
        exact absurd hi (c i)
    · rintro ⟨i, -, h1⟩
      split_ifs at h1 with h2
      · exact Or.inl ⟨i, agr_succ j _ _ h2, Or.inr (Nat.le_of_lt_succ h1)⟩
      · exact absurd h1 (Nat.not_lt_zero _)

theorem tau_le (hc : ∀ w j, dg w j ≤ cp j) (M : Finset Z) (l : L16) (r : Z → L16) (v : M → Om) (t : Fin 4 → ℕ) (ht : ∀ j, t j ≤ cp j + 1) :
    (∀ j, tau dg cp M l r v j ≤ t j) ↔ (∀ i ∈ (univ : Finset M), okS dg cp t l (r i) (v i)) ∧
      ∀ j ∈ (univ.filter fun j => t j ≤ cp j), ¬ ∀ x ∈ Dl l j, ∃ i : {i : Z // i ∉ M}, r i = x := by
  have key : ∀ j, tau dg cp M l r v j ≤ t j ↔ (∀ i : M, (t j ≤ cp j → ¬ (agr j l (r i) ∧ ¬ agr (j + 1) l (r i))) ∧
      (agr (j + 1) l (r i) → dg (v i) j < t j)) ∧ (t j ≤ cp j → ¬ ∀ x ∈ Dl l j, ∃ i : {i : Z // i ∉ M}, r i = x) := by
    intro j
    by_cases hj : t j ≤ cp j
    · simp only [hj, true_imp_iff]
      unfold tau
      split_ifs with hf
      · refine iff_of_false (by omega) ?_
        rintro ⟨h1, h2⟩
        rcases hf with ⟨i, hi⟩ | hf
        · exact (h1 i).1 hi
        · refine h2 fun x hx => ?_
          rw [mem_Dl] at hx
          obtain ⟨i, hi⟩ := hf x hx.1 hx.2
          exact ⟨⟨i, fun hM => (h1 ⟨i, hM⟩).1 (by rw [hi]; exact hx)⟩, hi⟩
      · rw [Finset.sup_le_iff]
        constructor
        · intro h
          refine ⟨fun i => ⟨fun hi => hf (Or.inl ⟨i, hi⟩), fun hi => ?_⟩, fun h' => hf (Or.inr fun x a b => ?_)⟩
          · have := h i (mem_univ i); rw [if_pos hi] at this; exact this
          · obtain ⟨i, hi⟩ := h' x (mem_Dl.mpr ⟨a, b⟩)
            exact ⟨i, hi⟩
        · rintro ⟨h, -⟩ i -
          split_ifs with hi
          · exact (h i).2 hi
          · exact Nat.zero_le _
    · have e : t j = cp j + 1 := le_antisymm (ht j) (by omega)
      refine iff_of_true (by rw [e]; exact tau_cap hc M l r v j) ⟨fun i => ⟨fun h => absurd h hj, fun _ => ?_⟩, fun h => absurd h hj⟩
      rw [e]; exact Nat.lt_succ_of_le (hc _ _)
  simp only [key, forall_and, mem_univ, true_imp_iff, mem_filter, true_and, okS]
  constructor
  · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨fun i j => a j i, fun i j => b j i⟩, c⟩
  · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨fun i j => a j i, fun i j => b j i⟩, c⟩

theorem agr_refl (j : ℕ) (l : L16) : agr j l l := rfl

/-- One own signature. -/
theorem own_sum {mo : ℕ} (hm : Mo mo) (t : Fin 4 → ℕ) (l : L16) (Y V : ℤ) :
    ∑ p : L16 × Om, ind (okS dg cp t l p.1 p.2) * yw mo l Y V p.1 = own dg cp mo t Y V := by
  rw [Fintype.sum_prod_type]
  simp_rw [← sum_mul]
  rw [sum_lev l]
  unfold own
  congr 1
  · congr 1
    · exact sum_congr rfl fun w _ => ind_iff ⟨fun h j => (h j).2 (agr_refl _ l), fun h j => ⟨fun _ h' => h'.2 (agr_refl _ l), fun _ => h j⟩⟩
    · simp [yw]
  · refine sum_congr rfl fun d _ => ?_
    rw [← yw_Dl hm l Y V d, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    congr 1
    refine sum_congr rfl fun w _ => ind_iff ⟨fun h => ⟨?_, fun j hj => (h j).2 ((lev l x d j hx).2.mpr hj)⟩, fun h j => ⟨fun h1 h2 => ?_, fun h1 => h.2 j ((lev l x d j hx).2.mp h1)⟩⟩
    · by_contra hd
      exact (h d).1 (by omega) ((lev l x d d hx).1.mpr rfl)
    · have := (lev l x d j hx).1.mp h2
      subst this
      omega

/-! ### Summation by parts -/
theorem tele1 (f : ℕ → ℤ) : ∀ n s, s ≤ n → ∑ a ∈ range n, (f a - f (a + 1)) * ind (s ≤ a) = f s - f n
  | 0, s, h => by obtain rfl : s = 0 := by omega
                  simp
  | n + 1, s, h => by
    rw [sum_range_succ]
    rcases Nat.lt_or_ge n s with h1 | h1
    · obtain rfl : s = n + 1 := by omega
      rw [ind_f (by omega), sum_eq_zero fun a ha => by rw [ind_f (by rw [mem_range] at ha; omega), mul_zero]]; ring
    · rw [tele1 f n s h1, ind_t h1]; ring
theorem tele (f : ℕ → ℤ) {n s : ℕ} (h : s ≤ n) (h0 : f n = 0) : f s = ∑ a ∈ range n, ind (s ≤ a) * (f a - f (a + 1)) := by
  simp_rw [mul_comm (ind _)]; rw [tele1 f n s h, h0, sub_zero]

theorem mob (g : ℕ → ℕ → ℕ → ℕ → ℤ) {n0 n1 n2 n3 : ℕ} (h0 : ∀ b c d, g n0 b c d = 0) (h1 : ∀ a c d, g a n1 c d = 0)
    (h2 : ∀ a b d, g a b n2 d = 0) (h3 : ∀ a b c, g a b c n3 = 0) {x y z u : ℕ} (hx : x ≤ n0) (hy : y ≤ n1) (hz : z ≤ n2) (hu : u ≤ n3) :
    g x y z u = ∑ a ∈ range n0, ∑ b ∈ range n1, ∑ c ∈ range n2, ∑ d ∈ range n3,
      nu g a b c d * (ind (x ≤ a) * ind (y ≤ b) * ind (z ≤ c) * ind (u ≤ d)) := by
  rw [tele (fun a => g a y z u) hx (h0 _ _ _)]
  refine sum_congr rfl fun a _ => ?_
  rw [tele (fun b => g a b z u - g (a + 1) b z u) hy (by simp [h1]), mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [tele (fun c => g a b c u - g (a + 1) b c u - (g a (b + 1) c u - g (a + 1) (b + 1) c u)) hz (by simp [h2]), mul_sum, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [tele (fun d => g a b c d - g (a + 1) b c d - (g a (b + 1) c d - g (a + 1) (b + 1) c d) -
    (g a b (c + 1) d - g (a + 1) b (c + 1) d - (g a (b + 1) (c + 1) d - g (a + 1) (b + 1) (c + 1) d))) hu (by simp [h3]), mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun d _ => ?_
  simp only [nu, dd]; ring

theorem prod_split (M : Finset Z) (f : Z → ℤ) : ∏ i, f i = (∏ i : M, f i) * ∏ i : {i // i ∉ M}, f i := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ M) f]
  congr! 1
  congr 1; congr 1; exact Subsingleton.elim _ _

/-- **Counting lemma.** The sum over all outcomes of any function `g` of the thresholds, with weight `Y ^ x * V ^ e` (`x` hits at `l`, `e` in `Ex`). -/
theorem count (hc : ∀ w j, dg w j ≤ cp j) {mo : ℕ} (hm : Mo mo) (M : Finset Z) (l : L16) (Y V : ℤ) (g : ℕ → ℕ → ℕ → ℕ → ℤ)
    (h0 : ∀ b c d, g (cp 0 + 2) b c d = 0) (h1 : ∀ a c d, g a (cp 1 + 2) c d = 0) (h2 : ∀ a b d, g a b (cp 2 + 2) d = 0) (h3 : ∀ a b c, g a b c (cp 3 + 2) = 0) :
    ∑ r : Z → L16, ∑ v : M → Om, g (tau dg cp M l r v 0) (tau dg cp M l r v 1) (tau dg cp M l r v 2) (tau dg cp M l r v 3) *
      (Y ^ hs univ {l} r * V ^ hs univ (Ex mo l) r) =
    ∑ a ∈ range (cp 0 + 2), ∑ b ∈ range (cp 1 + 2), ∑ c ∈ range (cp 2 + 2), ∑ d ∈ range (cp 3 + 2), nu g a b c d *
      (own dg cp mo ![a, b, c, d] Y V ^ M.card * FS mo (univ.filter fun j => ![a, b, c, d] j ≤ cp j) (Fintype.card Z - M.card) Y V) := by
  have cc : ∀ r v j, tau dg cp M l r v j ≤ cp j + 2 := fun r v j => (tau_cap hc M l r v j).trans (Nat.le_succ _)
  simp_rw [fun r v => mob g h0 h1 h2 h3 (cc r v 0) (cc r v 1) (cc r v 2) (cc r v 3), sum_mul]
  have sw : ∀ (n : ℕ) (F : (Z → L16) → (M → Om) → ℕ → ℤ), ∑ r, ∑ v, ∑ a ∈ range n, F r v a = ∑ a ∈ range n, ∑ r, ∑ v, F r v a := fun n F => by
    rw [sum_congr rfl fun r _ => sum_comm, sum_comm]
  rw [sw]; refine sum_congr rfl fun a ha => ?_
  rw [sw]; refine sum_congr rfl fun b hb => ?_
  rw [sw]; refine sum_congr rfl fun c hc' => ?_
  rw [sw]; refine sum_congr rfl fun d hd => ?_
  rw [mem_range] at ha hb hc' hd
  simp_rw [mul_assoc (nu g a b c d), ← mul_sum]
  congr 1
  let t : Fin 4 → ℕ := ![a, b, c, d]
  have ht : ∀ j, t j ≤ cp j + 1 := fun j => by fin_cases j <;> simp [t] <;> omega
  let O : (M → L16 × Om) → ℤ := fun p => ∏ i, (ind (okS dg cp t l (p i).1 (p i).2) * yw mo l Y V (p i).1)
  let Fo : ({i // i ∉ M} → L16) → ℤ := fun r => ind (∀ d ∈ univ.filter fun j => t j ≤ cp j, ¬ ∀ x ∈ Dl l d, ∃ i, r i = x) * ∏ i, yw mo l Y V (r i)
  have e : ∀ (r : Z → L16) (v : M → Om), ind (tau dg cp M l r v 0 ≤ a) * ind (tau dg cp M l r v 1 ≤ b) * ind (tau dg cp M l r v 2 ≤ c) * ind (tau dg cp M l r v 3 ≤ d) *
      (Y ^ hs univ {l} r * V ^ hs univ (Ex mo l) r) = O (fun i => (r i, v i)) * Fo fun i => r i := fun r v => by
    have h := tau_le hc M l r v t ht
    rw [← ind_and, ← ind_and, ← ind_and, ind_iff (show _ ↔ ∀ j, tau dg cp M l r v j ≤ t j by
      rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]; simp [t, and_assoc]), ind_iff h, ind_and, ind_all,
      ← yw_prod, prod_split M]
    simp only [O, Fo, prod_mul_distrib]
    ring
  simp_rw [e, ← sum_mul]
  have e2 := Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (fun i => i ∈ M) fun _ : Z => L16)
    (fun r => (∑ v : M → Om, O fun i => (r i, v i)) * Fo fun i => r i)
    (fun q => (∑ v : M → Om, O fun i => (q.1 i, v i)) * Fo q.2) fun r => rfl
  rw [e2, Fintype.sum_prod_type]
  simp_rw [← mul_sum]
  rw [← sum_mul, foreign hm, Fintype.card_subtype_compl, Fintype.card_coe]
  congr 1
  have e3 := Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow M (fun _ => L16) fun _ => Om) O
    (fun q => O fun i => (q.1 i, q.2 i)) fun p => rfl
  rw [Fintype.sum_prod_type] at e3
  rw [← e3]
  have e4 := sum_fn (F := M) fun p : L16 × Om => ind (okS dg cp t l p.1 p.2) * yw mo l Y V p.1
  rw [own_sum hm, Fintype.card_coe] at e4
  exact e4
end
end P512E
