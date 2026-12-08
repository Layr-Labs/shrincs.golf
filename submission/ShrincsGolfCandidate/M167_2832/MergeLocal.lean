import ShrincsGolfCandidate.M167_2832.SplitLocal

/-!
# Exact merge table (`MergeLocal.lean`)

Two targets of different owners `M1`, `M2` take the same leaf `l`. Given the positions `r`, the words of the two owners are
independent, so the mean of the product of both coverages is the product `mc M1 r * mc M2 r`. `merge_mean` averages this
product over the positions: it is `merge15`, a finite sum of products of two one-owner sums `Eh`.

Each depth `d` carries a pair `(b, k)`: `k` is the size of a set of leaves in the sibling block that no signature hits;
`b = true` asks that depth `d` is free in both grid points.
-/

namespace ShrincsGolfCandidate.M167_2832.MergeLocal

open Finset FracCell
open FracTable hiding umean
open OccFirewall (umean umean_congr umean_mul_left umean_mul_right umean_sum umean_prod umean_equiv)

/-! ### Means of products -/

theorem umean_pi {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] (f : ι → A → ℚ) :
    umean (ι → A) (fun g => ∏ i, f i (g i)) = ∏ i, umean A (f i) := by
  unfold OccFirewall.umean
  rw [prod_div_distrib, prod_univ_sum, Fintype.piFinset_univ, Fintype.card_fun, prod_const, card_univ, Nat.cast_pow]

/-- Positions `l` on `H`, random other leaves elsewhere. -/
theorem umean_hits {α : Type*} [Fintype α] [DecidableEq α] (l : Fin 16) (H : Finset α) (φ : Fin 16 → ℚ) :
    umean ({i : α // i ∉ H} → {x : Fin 16 // x ≠ l}) (fun g => ∏ i, φ (if h : i ∈ H then l else (g ⟨i, h⟩).val)) =
      φ l ^ H.card * umean {x : Fin 16 // x ≠ l} (fun x => φ x.val) ^ (Fintype.card α - H.card) := by
  have h : ∀ g : {i : α // i ∉ H} → {x : Fin 16 // x ≠ l},
      ∏ i, φ (if h : i ∈ H then l else (g ⟨i, h⟩).val) = φ l ^ H.card * ∏ i, φ (g i).val := by
    intro g
    rw [← prod_mul_prod_compl H]
    congr 1
    · exact (prod_congr rfl fun i hi => by rw [dif_pos hi]).trans (prod_const _)
    · rw [prod_subtype Hᶜ (p := fun i => i ∉ H) (fun i => mem_compl)]
      exact prod_congr rfl fun i _ => by rw [dif_neg i.2]
  simp_rw [h, umean_mul_left]
  rw [umean_pi fun (_ : {i : α // i ∉ H}) (x : {x : Fin 16 // x ≠ l}) => φ x.val, prod_const, card_univ,
    Fintype.card_subtype_compl, Fintype.card_coe]

/-- Product over three disjoint parts. -/
theorem prod_split3 {α : Type*} [Fintype α] [DecidableEq α] (S1 S2 : Finset α) (hd : Disjoint S1 S2) (f : α → ℚ) :
    ∏ i, f i = (∏ i : S1, f i) * ((∏ i : S2, f i) * ∏ i : {i : α // i ∉ S1 ∧ i ∉ S2}, f i) := by
  have h3 : ∏ i : {i : α // i ∉ S1 ∧ i ∉ S2}, f i = ∏ i ∈ (S1 ∪ S2)ᶜ, f i :=
    (prod_subtype _ (fun x => by simp) f).symm
  rw [prod_coe_sort, prod_coe_sort, h3, ← mul_assoc, ← prod_union hd, prod_mul_prod_compl]

/-- Sum over a product set of a function of the images. -/
theorem sum_pi_fiber {ι α β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β] (A : ι → Finset α) (B : ι → Finset β)
    (q : α → β) (hq : ∀ i, ∀ a ∈ A i, q a ∈ B i) (F : (ι → β) → ℚ) :
    ∑ e ∈ Fintype.piFinset A, F (fun i => q (e i)) =
      ∑ x ∈ Fintype.piFinset B, (∏ i, (((A i).filter fun a => q a = x i).card : ℚ)) * F x := by
  classical
  rw [← sum_fiberwise_of_maps_to (s := Fintype.piFinset A) (t := Fintype.piFinset B) (g := fun e i => q (e i))
    fun e he => Fintype.mem_piFinset.mpr fun i => hq i _ (Fintype.mem_piFinset.mp he i)]
  refine sum_congr rfl fun x _ => ?_
  have h : (Fintype.piFinset A).filter (fun e => (fun i => q (e i)) = x) =
      Fintype.piFinset fun i => (A i).filter fun a => q a = x i := by
    ext e; simp [Fintype.mem_piFinset, funext_iff, forall_and]
  rw [sum_congr rfl fun e he => by rw [(mem_filter.mp he).2], sum_const, h, Fintype.card_piFinset, nsmul_eq_mul]
  push_cast; rfl

/-! ### One depth -/

/-- Every leaf of the sibling block at depth `d` is hit. -/
def full {Z : Type*} (l : Fin 16) (r : Z → Fin 16) (d : Fin 4) : Prop := ∀ x, inSibBlock d l x → ∃ i, r i = x

/-- Sign of a set of `k` unhit leaves. -/
def gb (b : Bool) (k : ℕ) : ℤ := if b then (-1) ^ k else if k = 0 then 0 else -(-1) ^ k

theorem full_ind {Z : Type*} [Fintype Z] (l : Fin 16) (r : Z → Fin 16) (d : Fin 4) [Decidable (full l r d)] :
    (if full l r d then (1 : ℚ) else 0) =
      ∑ K ∈ (blk l {d}).powerset, (-1) ^ K.card * ∏ i, if r i ∈ K then 0 else 1 := by
  classical
  have h1 : (if full l r d then (1 : ℚ) else 0) = ∏ x ∈ blk l {d}, (-(if ∃ i, r i = x then 0 else 1) + 1) := by
    have hm : ∀ x, x ∈ blk l {d} ↔ inSibBlock d l x := by intro x; simp [blk]
    split_ifs with h
    · exact (prod_eq_one fun x hx => by rw [if_pos (h x ((hm x).mp hx))]; norm_num).symm
    · unfold full at h; push Not at h
      obtain ⟨x, hx, hi⟩ := h
      exact (prod_eq_zero ((hm x).mpr hx) (by rw [if_neg (by push Not; exact hi)]; norm_num)).symm
  rw [h1, prod_add]
  refine sum_congr rfl fun K _ => ?_
  rw [prod_const_one, mul_one, prod_neg]
  congr 1
  by_cases h : ∃ i, r i ∈ K
  · obtain ⟨i, hi⟩ := h
    rw [prod_eq_zero (f := fun x => if ∃ i, r i = x then (0 : ℚ) else 1) hi (if_pos ⟨i, rfl⟩),
      prod_eq_zero (f := fun i => if r i ∈ K then (0 : ℚ) else 1) (mem_univ i) (if_pos hi)]
  · push Not at h
    rw [prod_eq_one fun x hx => if_neg ?_, prod_eq_one fun i _ => if_neg (h i)]
    rintro ⟨i, rfl⟩; exact h i hx

/-- A full block is allowed only if both grid points are free at this depth. -/
theorem depth_sum {Z : Type*} [Fintype Z] (l : Fin 16) (r : Z → Fin 16) (d : Fin 4) [Decidable (full l r d)] (x : ℚ) :
    (if full l r d then x else 1) = ∑ e ∈ (univ : Finset Bool) ×ˢ (blk l {d}).powerset,
      ((gb e.1 e.2.card : ℚ) * (if e.1 then x else 1)) * ∏ i, if r i ∈ e.2 then 0 else 1 := by
  have h0 := full_ind l r d
  have h1 : ∑ K ∈ (blk l {d}).powerset, (gb false K.card : ℚ) * (∏ i, if r i ∈ K then 0 else 1) =
      1 - if full l r d then (1 : ℚ) else 0 := by
    rw [h0, ← add_sum_erase _ _ (empty_mem_powerset (blk l {d})), ← add_sum_erase _ _ (empty_mem_powerset (blk l {d}))]
    have h2 : ∑ K ∈ (blk l {d}).powerset.erase ∅, (gb false K.card : ℚ) * (∏ i, if r i ∈ K then 0 else 1) =
        -∑ K ∈ (blk l {d}).powerset.erase ∅, (-1) ^ K.card * (∏ i, if r i ∈ K then (0 : ℚ) else 1) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun K hK => ?_
      have : K.card ≠ 0 := by rw [Ne, card_eq_zero]; exact (mem_erase.mp hK).1
      simp [gb, this]
    rw [h2]; simp [gb]
  rw [sum_product, Fintype.sum_bool]
  simp only [if_true, Bool.false_eq_true, if_false, mul_one]
  rw [h1]
  have h3 : ∑ K ∈ (blk l {d}).powerset, (gb true K.card : ℚ) * x * (∏ i, if r i ∈ K then 0 else 1) =
      x * if full l r d then (1 : ℚ) else 0 := by
    rw [h0, mul_sum]; exact sum_congr rfl fun K _ => by simp [gb]; ring
  rw [h3]; split_ifs <;> ring

/-! ### Two owners at fixed positions -/

section
variable {Z R : Type*} [Fintype Z] [DecidableEq Z] [Fintype R] {c : Fin 4 → ℕ} (word : R → Fin 4 → ℕ)

/-- Mean coverage of a target with owner `M`, given all positions. -/
def mc (c : Fin 4 → ℕ) (l : Fin 16) (r : Z → Fin 16) (M : Finset Z) : ℚ :=
  (∑ w : M → R, mass word (tot word c l (fun i : M => r i) w (fgn l r M))) / (Fintype.card R : ℚ) ^ Fintype.card M

/-- Free at depth `d`. -/
def fr (d : Fin 4) (t : G c) : ℚ := if d ∈ act t then 0 else 1

/-- One-owner sum: `v` signatures at the leaf, `o` elsewhere; `x d` as in the header. -/
def Eh (ν : G c → ℚ) (x : Fin 4 → Bool × ℕ) (v o : ℕ) : ℚ :=
  ∑ t, ν t * (∏ d, if (x d).1 then fr d t else 1) *
    (mass word t ^ v * ((∑ j : Fin 4, ((2 : ℚ) ^ (3 - j.val) - (x j).2) * pd word j t) / 15) ^ o)

/-- **Exact merge table**: `v1`, `o1` signatures of the first owner, `v2`, `o2` of the second, `u` others off the leaf. -/
def merge15 (ν : G c → ℚ) (v1 o1 v2 o2 u : ℕ) : ℚ :=
  ∑ x ∈ Fintype.piFinset fun d : Fin 4 => (univ : Finset Bool) ×ˢ range (2 ^ (3 - d.val) + 1),
    (∏ d, (((2 ^ (3 - d.val)).choose (x d).2 : ℕ) : ℚ) * (gb (x d).1 (x d).2 : ℚ)) *
      (Eh word ν x v1 o1 * Eh word ν x v2 o2 * ((∑ j : Fin 4, ((2 : ℚ) ^ (3 - j.val) - (x j).2)) / 15) ^ u)

variable {word}

theorem mc_eq (ν : G c → ℚ) (hν : ∀ s, mass word s = ∑ t, if s ≤ t then ν t else 0) (l : Fin 16) (r : Z → Fin 16)
    (M : Finset Z) : mc word c l r M =
      ∑ t, ν t * ((if ∀ d ∈ act t, d ∉ fgn l r M then 1 else 0) * ∏ i : M, pr word l (r i) t) := by
  rw [mc, cell_eq _ ν hν]
  simp only [fcon_le_iff, mul_assoc]

theorem pr_zero (hcap : ∀ x d, word x d ≤ c d) {t : G c} {d : Fin 4} (hd : d ∈ act t) {l x : Fin 16}
    (hx : inSibBlock d l x) : pr word l x t = 0 := by
  rw [pr_sib hcap hx, pd, if_pos (mem_filter.mp hd).2]

theorem own_full (hcap : ∀ x d, word x d ≤ c d) (l : Fin 16) (r : Z → Fin 16) (M : Finset Z) (t : G c)
    (h : ∏ i : M, pr word l (r i) t ≠ 0) : (∀ d ∈ act t, d ∉ fgn l r M) ↔ ∀ d ∈ act t, ¬ full l r d := by
  refine forall₂_congr fun d hd => not_congr ?_
  simp only [fgn, mem_filter, mem_univ, true_and, full]
  refine forall₂_congr fun x hx => ⟨fun ⟨i, _, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, fun hM => ?_, hi⟩⟩
  exact h (prod_eq_zero (mem_univ (⟨i, hM⟩ : M)) (pr_zero hcap hd (by rw [hi]; exact hx)))

theorem ind_prod (l : Fin 16) (r : Z → Fin 16) (t1 t2 : G c) [DecidablePred (full l r)] :
    (if ∀ d ∈ act t1, ¬ full l r d then (1 : ℚ) else 0) * (if ∀ d ∈ act t2, ¬ full l r d then 1 else 0) =
      ∏ d, if full l r d then fr d t1 * fr d t2 else 1 := by
  by_cases h1 : ∀ d ∈ act t1, ¬ full l r d
  · by_cases h2 : ∀ d ∈ act t2, ¬ full l r d
    · rw [if_pos h1, if_pos h2, one_mul]
      refine (prod_eq_one fun d _ => ?_).symm
      split_ifs with h
      · rw [fr, fr, if_neg fun h' => h1 d h' h, if_neg fun h' => h2 d h' h, one_mul]
      · rfl
    · rw [if_neg h2, mul_zero]
      push Not at h2
      obtain ⟨d, hd, hf⟩ := h2
      exact (prod_eq_zero (mem_univ d) (by rw [if_pos hf, fr, fr, if_pos hd, mul_zero])).symm
  · rw [if_neg h1, zero_mul]
    push Not at h1
    obtain ⟨d, hd, hf⟩ := h1
    exact (prod_eq_zero (mem_univ d) (by rw [if_pos hf, fr, if_pos hd, zero_mul])).symm

/-- No leaf of the sets `e` is hit. -/
def av (e : Fin 4 → Bool × Finset (Fin 16)) (x : Fin 16) : ℚ := ∏ d, if x ∈ (e d).2 then 0 else 1

/-- Choices of a flag and a set of unhit leaves at every depth. -/
def ch (l : Fin 16) : Finset (Fin 4 → Bool × Finset (Fin 16)) :=
  Fintype.piFinset fun d => (univ : Finset Bool) ×ˢ (blk l {d}).powerset

/-- Product of both mean coverages at fixed positions, with one factor per signature. -/
theorem mc_mul (hcap : ∀ x d, word x d ≤ c d) (ν : G c → ℚ) (hν : ∀ s, mass word s = ∑ t, if s ≤ t then ν t else 0)
    (l : Fin 16) (r : Z → Fin 16) (M1 M2 : Finset Z) (hd : Disjoint M1 M2) :
    mc word c l r M1 * mc word c l r M2 = ∑ t1, ∑ t2, ∑ e ∈ ch l,
      (ν t1 * ν t2 * ∏ d, (gb (e d).1 (e d).2.card : ℚ) * (if (e d).1 then fr d t1 * fr d t2 else 1)) *
        ((∏ i : M1, av e (r i) * pr word l (r i) t1) * ((∏ i : M2, av e (r i) * pr word l (r i) t2) *
          ∏ i : {i : Z // i ∉ M1 ∧ i ∉ M2}, av e (r i))) := by
  classical
  rw [mc_eq ν hν, mc_eq ν hν, sum_mul_sum]
  refine sum_congr rfl fun t1 _ => sum_congr rfl fun t2 _ => ?_
  set P1 := ∏ i : M1, pr word l (r i) t1 with hP1
  set P2 := ∏ i : M2, pr word l (r i) t2 with hP2
  have h1 : (if ∀ d ∈ act t1, d ∉ fgn l r M1 then (1 : ℚ) else 0) * P1 =
      (if ∀ d ∈ act t1, ¬ full l r d then 1 else 0) * P1 := by
    by_cases h : P1 = 0
    · rw [h, mul_zero, mul_zero]
    · rw [if_congr (own_full hcap l r M1 t1 h) rfl rfl]
  have h2 : (if ∀ d ∈ act t2, d ∉ fgn l r M2 then (1 : ℚ) else 0) * P2 =
      (if ∀ d ∈ act t2, ¬ full l r d then 1 else 0) * P2 := by
    by_cases h : P2 = 0
    · rw [h, mul_zero, mul_zero]
    · rw [if_congr (own_full hcap l r M2 t2 h) rfl rfl]
  have h3 : ∏ d, (if full l r d then fr d t1 * fr d t2 else 1) = ∑ e ∈ ch l,
      (∏ d, (gb (e d).1 (e d).2.card : ℚ) * (if (e d).1 then fr d t1 * fr d t2 else 1)) * ∏ i, av e (r i) := by
    simp_rw [depth_sum]
    rw [prod_univ_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [prod_mul_distrib]
    congr 1
    rw [prod_comm]; rfl
  rw [h1, h2]
  calc _ = ν t1 * ν t2 * (((if ∀ d ∈ act t1, ¬ full l r d then (1 : ℚ) else 0) *
        (if ∀ d ∈ act t2, ¬ full l r d then 1 else 0)) * (P1 * P2)) := by ring
    _ = _ := by
      rw [ind_prod, h3, sum_mul, mul_sum]
      refine sum_congr rfl fun e _ => ?_
      rw [prod_split3 M1 M2 hd fun i => av e (r i), prod_mul_distrib (s := univ) (f := fun i : M1 => av e (r i)),
        prod_mul_distrib (s := univ) (f := fun i : M2 => av e (r i)), ← hP1, ← hP2]
      ring

/-! ### Mean over the positions -/

theorem sum_av (l : Fin 16) {e : Fin 4 → Bool × Finset (Fin 16)} (he : e ∈ ch l) (f : Fin 16 → ℚ) (g : Fin 4 → ℚ)
    (hf : ∀ d x, inSibBlock d l x → f x = g d) :
    umean {x : Fin 16 // x ≠ l} (fun x => av e x.val * f x.val) =
      (∑ j : Fin 4, ((2 : ℚ) ^ (3 - j.val) - (e j).2.card) * g j) / 15 := by
  have hK : ∀ d, (e d).2 ⊆ blk l {d} := fun d => mem_powerset.mp (mem_product.mp (Fintype.mem_piFinset.mp he d)).2
  have hm : ∀ d x, x ∈ blk l {d} ↔ inSibBlock d l x := by intro d x; simp [blk]
  have hav : ∀ d x, inSibBlock d l x → av e x = if x ∈ (e d).2 then 0 else 1 := by
    intro d x hx
    refine prod_eq_single d (fun j _ hj => if_neg fun h => hj ?_) fun h => absurd (mem_univ d) h
    exact (sib_iff d j l x hx).mp ((hm j x).mp (hK j h))
  unfold OccFirewall.umean
  have hc : Fintype.card {x : Fin 16 // x ≠ l} = 15 := by rw [Fintype.card_subtype, card_ne]
  rw [hc, ← sum_subtype (univ.filter fun x => x ≠ l) (p := fun x => x ≠ l) (by simp) fun x => av e x * f x]
  congr 1
  have h1 : ∀ x ∈ univ.filter (fun x => x ≠ l), av e x * f x =
      ∑ d, if inSibBlock d l x then (if x ∈ (e d).2 then 0 else 1) * g d else 0 := by
    intro x hx
    obtain ⟨d, hd⟩ := sib_exists l x (mem_filter.mp hx).2
    simp only [sib_iff d _ l x hd, sum_ite_eq', mem_univ, if_true]
    rw [hav d x hd, hf d x hd]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun d _ => ?_
  have h2 : (univ.filter fun x => x ≠ l).filter (fun x => inSibBlock d l x) = blk l {d} := by
    ext x
    simp only [mem_filter, mem_univ, true_and, hm, and_iff_right_iff_imp]
    rintro h rfl; exact not_sib_self d _ h
  rw [← sum_filter, h2, ← sum_mul]
  congr 1
  have h3 : ∀ x ∈ blk l {d}, (if x ∈ (e d).2 then (0 : ℚ) else 1) = 1 - if x ∈ (e d).2 then 1 else 0 :=
    fun x _ => by split_ifs <;> norm_num
  rw [sum_congr rfl h3, sum_sub_distrib, sum_boole, filter_mem_eq_inter, inter_eq_right.mpr (hK d), sum_const, card_blk,
    sum_singleton, nsmul_eq_mul, mul_one]
  push_cast; rfl

/-- **Merge lemma.** Mean over the positions off the leaf, with hits `H1`, `H2`, `HC`. -/
theorem merge_mean (hcap : ∀ x d, word x d ≤ c d) (ν : G c → ℚ) (hν : ∀ s, mass word s = ∑ t, if s ≤ t then ν t else 0)
    (l : Fin 16) (M1 M2 : Finset Z) (hd : Disjoint M1 M2) (H1 : Finset M1) (H2 : Finset M2)
    (HC : Finset {i : Z // i ∉ M1 ∧ i ∉ M2}) :
    umean ({i : M1 // i ∉ H1} → {x : Fin 16 // x ≠ l}) (fun g1 =>
      umean ({i : M2 // i ∉ H2} → {x : Fin 16 // x ≠ l}) fun g2 =>
        umean ({i : {i : Z // i ∉ M1 ∧ i ∉ M2} // i ∉ HC} → {x : Fin 16 // x ≠ l}) fun gC =>
          mc word c l ((PairDPBridge.funSplit3Equiv M1 M2 hd).symm
              (fun i => if h : i ∈ H1 then l else (g1 ⟨i, h⟩).val,
               fun i => if h : i ∈ H2 then l else (g2 ⟨i, h⟩).val,
               fun i => if h : i ∈ HC then l else (gC ⟨i, h⟩).val)) M1 *
            mc word c l ((PairDPBridge.funSplit3Equiv M1 M2 hd).symm
              (fun i => if h : i ∈ H1 then l else (g1 ⟨i, h⟩).val,
               fun i => if h : i ∈ H2 then l else (g2 ⟨i, h⟩).val,
               fun i => if h : i ∈ HC then l else (gC ⟨i, h⟩).val)) M2) =
      merge15 word ν H1.card (Fintype.card M1 - H1.card) H2.card (Fintype.card M2 - H2.card)
        (Fintype.card {i : Z // i ∉ M1 ∧ i ∉ M2} - HC.card) := by
  classical
  have r1 : ∀ (a : M1 → Fin 16) (b : M2 → Fin 16) (x : {i : Z // i ∉ M1 ∧ i ∉ M2} → Fin 16) (i : M1),
      (PairDPBridge.funSplit3Equiv M1 M2 hd).symm (a, b, x) i = a i := fun a b x i => by
    simp [PairDPBridge.funSplit3Equiv]
  have r2 : ∀ (a : M1 → Fin 16) (b : M2 → Fin 16) (x : {i : Z // i ∉ M1 ∧ i ∉ M2} → Fin 16) (i : M2),
      (PairDPBridge.funSplit3Equiv M1 M2 hd).symm (a, b, x) i = b i := fun a b x i => by
    simp [PairDPBridge.funSplit3Equiv, disjoint_right.mp hd i.2]
  have r3 : ∀ (a : M1 → Fin 16) (b : M2 → Fin 16) (x : {i : Z // i ∉ M1 ∧ i ∉ M2} → Fin 16)
      (i : {i : Z // i ∉ M1 ∧ i ∉ M2}), (PairDPBridge.funSplit3Equiv M1 M2 hd).symm (a, b, x) i = x i :=
    fun a b x i => by simp [PairDPBridge.funSplit3Equiv, i.2.1, i.2.2]
  have hav : ∀ e ∈ ch l, av e l = 1 := fun e he => prod_eq_one fun d _ => if_neg fun h => self_notMem_blk l {d}
    (mem_powerset.mp (mem_product.mp (Fintype.mem_piFinset.mp he d)).2 h)
  simp_rw [mc_mul hcap ν hν l _ M1 M2 hd, r1, r2, r3, umean_sum, umean_mul_left, umean_mul_right]
  have hh : ∀ e ∈ ch l, ∀ t, umean {x : Fin 16 // x ≠ l} (fun x => av e x.val * pr word l x.val t) =
      (∑ j : Fin 4, ((2 : ℚ) ^ (3 - j.val) - (e j).2.card) * pd word j t) / 15 := fun e he t =>
    sum_av l he (fun x => pr word l x t) (fun j => pd word j t) fun d x hx => pr_sib hcap hx t
  have h1 : ∀ e ∈ ch l, umean {x : Fin 16 // x ≠ l} (fun x => av e x.val) =
      (∑ j : Fin 4, ((2 : ℚ) ^ (3 - j.val) - (e j).2.card)) / 15 := fun e he => by
    have h := sum_av l he (fun _ => 1) (fun _ => 1) fun _ _ _ => rfl
    simpa only [mul_one] using h
  -- fold the sets of unhit leaves to their sizes
  set Φ : (Fin 4 → Bool × ℕ) → ℚ := fun x => (∏ d, (gb (x d).1 (x d).2 : ℚ)) *
    (Eh word ν x H1.card (Fintype.card M1 - H1.card) * Eh word ν x H2.card (Fintype.card M2 - H2.card) *
      ((∑ j : Fin 4, ((2 : ℚ) ^ (3 - j.val) - (x j).2)) / 15) ^ (Fintype.card {i : Z // i ∉ M1 ∧ i ∉ M2} - HC.card)) with hΦ
  have hL : ∀ e ∈ ch l, ∑ t1, ∑ t2,
      (ν t1 * ν t2 * ∏ d, (gb (e d).1 (e d).2.card : ℚ) * (if (e d).1 then fr d t1 * fr d t2 else 1)) *
        (umean ({i : M1 // i ∉ H1} → {x : Fin 16 // x ≠ l}) (fun g1 =>
            ∏ i : M1, av e (if h : i ∈ H1 then l else (g1 ⟨i, h⟩).val) *
              pr word l (if h : i ∈ H1 then l else (g1 ⟨i, h⟩).val) t1) *
          (umean ({i : M2 // i ∉ H2} → {x : Fin 16 // x ≠ l}) (fun g2 =>
              ∏ i : M2, av e (if h : i ∈ H2 then l else (g2 ⟨i, h⟩).val) *
                pr word l (if h : i ∈ H2 then l else (g2 ⟨i, h⟩).val) t2) *
            umean ({i : {i : Z // i ∉ M1 ∧ i ∉ M2} // i ∉ HC} → {x : Fin 16 // x ≠ l}) (fun gC =>
              ∏ i, av e (if h : i ∈ HC then l else (gC ⟨i, h⟩).val)))) =
      Φ fun d => ((e d).1, (e d).2.card) := by
    intro e he
    rw [hΦ]
    simp only [Eh]
    rw [sum_mul_sum, sum_mul, mul_sum]
    refine sum_congr rfl fun t1 _ => ?_
    rw [sum_mul, mul_sum]
    refine sum_congr rfl fun t2 _ => ?_
    rw [umean_hits l H1 fun x => av e x * pr word l x t1, umean_hits l H2 fun x => av e x * pr word l x t2,
      umean_hits l HC fun x => av e x, hh e he, hh e he, h1 e he, hav e he, pr_self hcap, pr_self hcap, one_mul, one_mul,
      one_pow, one_mul, prod_mul_distrib]
    have h2 : ∏ d, (if (e d).1 then fr d t1 * fr d t2 else 1) =
        (∏ d, if (e d).1 then fr d t1 else 1) * ∏ d, if (e d).1 then fr d t2 else 1 := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun d _ => by split_ifs <;> simp
    rw [h2]; ring
  rw [sum_congr rfl fun t1 _ => sum_comm, sum_comm]
  rw [sum_congr rfl hL, ch]
  refine (sum_pi_fiber _ (fun d : Fin 4 => (univ : Finset Bool) ×ˢ range (2 ^ (3 - d.val) + 1))
    (fun a : Bool × Finset (Fin 16) => (a.1, a.2.card)) ?_ Φ).trans ?_
  rotate_left
  rw [merge15]
  · refine sum_congr rfl fun x hx => ?_
    rw [hΦ, prod_mul_distrib, mul_assoc]
    congr 1
    refine prod_congr rfl fun d _ => ?_
    have h3 : ((univ : Finset Bool) ×ˢ (blk l {d}).powerset).filter (fun a => (a.1, a.2.card) = x d) =
        {(x d).1} ×ˢ (blk l {d}).powersetCard (x d).2 := by
      ext a
      simp only [mem_filter, mem_product, mem_univ, true_and, mem_singleton, mem_powersetCard, mem_powerset, Prod.ext_iff]
      tauto
    rw [h3, card_product, card_singleton, one_mul, card_powersetCard, card_blk, sum_singleton]
  · intro d a ha
    simp only [mem_product, mem_univ, true_and, mem_range, mem_powerset] at ha ⊢
    have := card_le_card ha
    rw [card_blk, sum_singleton] at this
    omega

end
end ShrincsGolfCandidate.M167_2832.MergeLocal
