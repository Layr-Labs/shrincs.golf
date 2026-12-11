import ShrincsGolfCandidate.S2795.PairKSLaw

/-!
# Joint counting lemma for two owners at one leaf (`TjLaw.lean`)

A level counts as covered by the group if all its leaves are hit by any signature, own ones included: an own signature at the level covers it
anyway. So both owners see the same open levels, and after inclusion-exclusion over the leaves that are missed the sum is a product over signatures.
-/
namespace P512S
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
open Finset
section
attribute [local instance 10] Classical.propDecidable
variable {Z : Type} [Fintype Z] [DecidableEq Z]

theorem cls_Dl : ∀ (l x : Leaf) (d : Fin 3), x ∈ Dl l d ↔ cls l x = d.castSucc := by decide +kernel
theorem cls_l : ∀ l x : Leaf, x = l ↔ cls l x = 3 := by decide +kernel
theorem Dl_card : ∀ l : Leaf, (Dl l 0).card = 4 ∧ (Dl l 1).card = 2 ∧ (Dl l 2).card = 1 := by decide +kernel

theorem W4_open {a b c : ℕ} {d : Fin 3} (h : d ∈ fl a b c) : W4 a b c d.castSucc = 0 := by
  have h := (mem_filter.mp h).2
  fin_cases d <;> simp [W4, wd, cp] at h ⊢ <;> omega

/-- Weight of the open levels `S` for one grid point. -/
noncomputable def kap (p : ℕ × ℕ × ℕ) (S : Finset (Fin 3)) : ℤ :=
  if fl p.1 p.2.1 p.2.2 ⊆ S then nu (fun a b c => (gT a b c : ℤ)) p.1 p.2.1 p.2.2 else 0
def grd : Finset (ℕ × ℕ × ℕ) := range 10 ×ˢ range 10 ×ˢ range 8

/-- **Fixed leaves**: the open levels are those that the whole group leaves open. -/
theorem fixA (M : Finset Z) (l : Leaf) (r : Z → Leaf) : ∑ v : M → Wd, (tw M l r v : ℤ) =
    ∑ p ∈ grd, kap p (opn l r) * ∏ i ∈ M, (W4 p.1 p.2.1 p.2.2 (cls l (r i)) : ℤ) := by
  rw [fixR, grd, sum_product]
  simp_rw [sum_product]
  unfold cC
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  rw [← prod_cnt l (fun i : M => r i) fun j => (W4 a b c j : ℤ), prod_coe_sort M fun i => (W4 a b c (cls l (r i)) : ℤ)]
  unfold kap
  dsimp only
  have sb : opn l r ⊆ opn l fun i : {i // i ∉ M} => r i := fun d hd => by
    simp only [opn, mem_filter, mem_univ, true_and] at hd ⊢
    exact fun h => hd fun x hx => let ⟨i, hi⟩ := h x hx; ⟨i.1, hi⟩
  by_cases h1 : fl a b c ⊆ opn l r
  · rw [if_pos h1, if_pos (h1.trans sb)]
  · rw [if_neg h1, zero_mul]
    split_ifs with h2
    · obtain ⟨d, hd, hn⟩ := not_subset.mp h1
      have h3 := h2 hd
      simp only [opn, mem_filter, mem_univ, true_and, not_not] at hn h3
      push Not at h3
      obtain ⟨x, hx, hx'⟩ := h3
      obtain ⟨i, hi⟩ := hn x hx
      have hM : i ∈ M := by by_contra h'; exact hx' ⟨i, h'⟩ hi
      rw [prod_eq_zero hM, mul_zero]
      rw [hi, (cls_Dl l x d).mp hx, W4_open hd]; rfl
    · rfl

/-! ### Open levels of a whole group, one weight function per signature -/

/-- Coefficient for `i` missed leaves out of `n` at a level: open (`b`) or closed. -/
def eB (b : Prop) [Decidable b] (i : ℕ) : ℤ := if b then (if i = 0 then 1 else 0) - (-1) ^ i else (-1) ^ i
/-- Weight of one signature that misses `i, j, k` leaves of the three levels. -/
def lin4 (i j k : ℕ) (u : Fin 4 → ℤ) : ℤ := ((4 - i : ℕ) : ℤ) * u 0 + ((2 - j : ℕ) : ℤ) * u 1 + ((1 - k : ℕ) : ℤ) * u 2 + u 3

theorem lvl (l : Leaf) (r : Z → Leaf) (S : Finset (Fin 3)) (d : Fin 3) : ind (d ∈ opn l r ↔ d ∈ S) =
    ∑ R ∈ (Dl l d).powerset, eB (d ∈ S) R.card * ∏ i, ind (r i ∉ R) := by
  have h : ind (d ∉ opn l r) = ∑ R ∈ (Dl l d).powerset, (-1) ^ R.card * ∏ i, ind (r i ∉ R) := by
    have e : d ∉ opn l r ↔ ∀ x ∈ Dl l d, ¬ ∀ i, r i ≠ x := by
      simp only [opn, mem_filter, mem_univ, true_and, not_not]; push Not; rfl
    rw [ind_iff e, ie]
    refine sum_congr rfl fun A _ => ?_
    rw [← ind_all]
    congr 1
    exact ind_iff ⟨fun h i _ hi => h _ hi i rfl, fun h x hx i hi => h i (mem_univ i) (hi ▸ hx)⟩
  unfold eB
  by_cases hS : d ∈ S
  · have e1 : ind (d ∈ opn l r ↔ d ∈ S) = 1 - ind (d ∉ opn l r) := by by_cases h' : d ∈ opn l r <;> simp [ind, hS, h']
    have e2 : (1 : ℤ) = ∑ R ∈ (Dl l d).powerset, (if R.card = 0 then 1 else 0) * ∏ i, ind (r i ∉ R) := by
      rw [sum_eq_single ∅ (fun R _ hR => by rw [if_neg (by rwa [card_eq_zero]), zero_mul]) (fun h => absurd (empty_mem_powerset _) h)]
      simp [ind]
    rw [e1, h]
    nth_rewrite 1 [e2]
    rw [← sum_sub_distrib]
    simp only [hS, if_true]
    exact sum_congr rfl fun R _ => by ring
  · rw [ind_iff (show (d ∈ opn l r ↔ d ∈ S) ↔ d ∉ opn l r by simp [hS]), h]
    simp only [hS, if_false]

theorem one_sig (l : Leaf) (u : Fin 4 → ℤ) {R0 R1 R2 : Finset Leaf} (h0 : R0 ⊆ Dl l 0) (h1 : R1 ⊆ Dl l 1) (h2 : R2 ⊆ Dl l 2) :
    ∑ x, ind (x ∉ R0) * ind (x ∉ R1) * ind (x ∉ R2) * u (cls l x) = lin4 R0.card R1.card R2.card u := by
  have e : ∀ x, ind (x ∉ R0) * ind (x ∉ R1) * ind (x ∉ R2) * u (cls l x) = (if x ∈ Dl l 0 \ R0 then u 0 else 0) +
      (if x ∈ Dl l 1 \ R1 then u 1 else 0) + (if x ∈ Dl l 2 \ R2 then u 2 else 0) + if x = l then u 3 else 0 := fun x => by
    have c0 := cls_Dl l x 0
    have c1 := cls_Dl l x 1
    have c2 := cls_Dl l x 2
    rw [if_congr (cls_l l x) rfl rfl]
    have k0 := @h0 x
    have k1 := @h1 x
    have k2 := @h2 x
    simp only [mem_sdiff]
    generalize cls l x = j at *
    fin_cases j <;> simp at c0 c1 c2 <;> simp [c0, c1, c2] at k0 k1 k2 <;> simp [ind, c0, c1, c2, k0, k1, k2]
  obtain ⟨n0, n1, n2⟩ := Dl_card l
  simp_rw [e]
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_ite_eq' univ l, if_pos (mem_univ l)]
  simp only [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  rw [card_sdiff_of_subset h0, card_sdiff_of_subset h1, card_sdiff_of_subset h2, n0, n1, n2]; rfl

/-- **Open levels of the whole group**, with any weight per signature and distance class. -/
theorem opnW (l : Leaf) (S : Finset (Fin 3)) (u : Z → Fin 4 → ℤ) :
    ∑ r : Z → Leaf, (if opn l r = S then 1 else 0) * ∏ i, u i (cls l (r i)) = ∑ i ∈ range 5, ∑ j ∈ range 3, ∑ k ∈ range 2,
      ((Nat.choose 4 i : ℤ) * eB (0 ∈ S) i * ((Nat.choose 2 j : ℤ) * eB (1 ∈ S) j) * ((Nat.choose 1 k : ℤ) * eB (2 ∈ S) k)) *
        ∏ z, lin4 i j k (u z) := by
  have e1 : ∀ r : Z → Leaf, (if opn l r = S then 1 else 0 : ℤ) * ∏ i, u i (cls l (r i)) =
      ∑ R0 ∈ (Dl l 0).powerset, ∑ R1 ∈ (Dl l 1).powerset, ∑ R2 ∈ (Dl l 2).powerset,
        eB (0 ∈ S) R0.card * eB (1 ∈ S) R1.card * eB (2 ∈ S) R2.card * ∏ i, (ind (r i ∉ R0) * ind (r i ∉ R1) * ind (r i ∉ R2) * u i (cls l (r i))) := fun r => by
    have : (if opn l r = S then 1 else 0 : ℤ) = ind (0 ∈ opn l r ↔ 0 ∈ S) * ind (1 ∈ opn l r ↔ 1 ∈ S) * ind (2 ∈ opn l r ↔ 2 ∈ S) := by
      rw [← ind_and, ← ind_and]
      by_cases h : opn l r = S
      · rw [if_pos h, h, ind_t (by simp)]
      · rw [if_neg h, ind_f]
        rintro ⟨⟨h0, h1⟩, h2⟩
        exact h (Finset.ext fun d => by fin_cases d <;> assumption)
    rw [this, lvl, lvl, lvl, sum_mul_sum, sum_mul, sum_mul]
    refine sum_congr rfl fun R0 _ => ?_
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun R1 _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun R2 _ => ?_
    simp only [prod_mul_distrib]; ring
  simp_rw [e1]
  rw [sum_comm]
  have pw : ∀ (d : Fin 3) (f : ℕ → ℤ), ∑ R ∈ (Dl l d).powerset, f R.card = ∑ j ∈ range ((Dl l d).card + 1), ((Dl l d).card.choose j : ℤ) * f j := fun d f => by
    have := sum_powerset_apply_card f (x := Dl l d)
    simpa only [nsmul_eq_mul] using this
  obtain ⟨n0, n1, n2⟩ := Dl_card l
  let g : ℕ → ℕ → ℕ → ℤ := fun i j k => eB (0 ∈ S) i * eB (1 ∈ S) j * eB (2 ∈ S) k * ∏ z, lin4 i j k (u z)
  trans ∑ R0 ∈ (Dl l 0).powerset, ∑ R1 ∈ (Dl l 1).powerset, ∑ R2 ∈ (Dl l 2).powerset, g R0.card R1.card R2.card
  · refine sum_congr rfl fun R0 h0 => ?_
    rw [sum_comm]
    refine sum_congr rfl fun R1 h1 => ?_
    rw [sum_comm]
    refine sum_congr rfl fun R2 h2 => ?_
    rw [← mul_sum]
    simp only [g]
    congr 1
    have := prod_univ_sum (fun _ : Z => (univ : Finset Leaf)) fun i x => ind (x ∉ R0) * ind (x ∉ R1) * ind (x ∉ R2) * u i (cls l x)
    rw [Fintype.piFinset_univ] at this
    rw [← this]
    exact prod_congr rfl fun i _ => one_sig l (u i) (mem_powerset.mp h0) (mem_powerset.mp h1) (mem_powerset.mp h2)
  rw [pw 0 fun i => ∑ R1 ∈ (Dl l 1).powerset, ∑ R2 ∈ (Dl l 2).powerset, g i R1.card R2.card, n0]
  refine sum_congr rfl fun i _ => ?_
  rw [pw 1 fun j => ∑ R2 ∈ (Dl l 2).powerset, g i j R2.card, n1, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [pw 2 fun k => g i j k, n2, mul_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [g]; ring

/-! ### The joint sum -/
/-- One owner's factor for the open levels `S` and `i, j, k` missed leaves. -/
noncomputable def facS {ι : Type} (P : Finset ι) (κ : ι → Finset (Fin 3) → ℤ) (w : ι → Fin 4 → ℕ) (X : ℤ) (n : ℕ) (S : Finset (Fin 3)) (i j k : ℕ) : ℤ :=
  ∑ p ∈ P, κ p S * lin4 i j k (fun c => w p c * if c = 3 then X else 1) ^ n
def eC (S : Finset (Fin 3)) (i j k : ℕ) : ℤ :=
  (Nat.choose 4 i : ℤ) * eB (0 ∈ S) i * ((Nat.choose 2 j : ℤ) * eB (1 ∈ S) j) * ((Nat.choose 1 k : ℤ) * eB (2 ∈ S) k)

/-- **Joint counting lemma**: two functions of the open levels and of disjoint sets of signatures. -/
theorem joint {ι : Type} (P P' : Finset ι) (κ κ' : ι → Finset (Fin 3) → ℤ) (w w' : ι → Fin 4 → ℕ) (M M' : Finset Z) (hM : Disjoint M M') (l : Leaf) (X : ℤ) :
    ∑ r : Z → Leaf, (∑ p ∈ P, κ p (opn l r) * ∏ i ∈ M, (w p (cls l (r i)) : ℤ)) * (∑ p ∈ P', κ' p (opn l r) * ∏ i ∈ M', (w' p (cls l (r i)) : ℤ)) *
      X ^ (univ.filter fun i => r i = l).card = ∑ S, ∑ i ∈ range 5, ∑ j ∈ range 3, ∑ k ∈ range 2, eC S i j k *
        (facS P κ w X M.card S i j k * facS P' κ' w' X M'.card S i j k * lin4 i j k (fun c => if c = 3 then X else 1) ^ (Fintype.card Z - M.card - M'.card)) := by
  let x1 : Fin 4 → ℤ := fun c => if c = 3 then X else 1
  let U : ι → ι → Z → Fin 4 → ℤ := fun p p' z c => (if z ∈ M then (w p c : ℤ) else 1) * (if z ∈ M' then (w' p' c : ℤ) else 1) * x1 c
  have e1 : ∀ r : Z → Leaf, (∑ p ∈ P, κ p (opn l r) * ∏ i ∈ M, (w p (cls l (r i)) : ℤ)) * (∑ p ∈ P', κ' p (opn l r) * ∏ i ∈ M', (w' p (cls l (r i)) : ℤ)) *
      X ^ (univ.filter fun i => r i = l).card = ∑ S, ∑ p ∈ P, ∑ p' ∈ P', κ p S * κ' p' S * ((if opn l r = S then 1 else 0) * ∏ i, U p p' i (cls l (r i))) := fun r => by
    rw [sum_eq_single (opn l r) (fun S _ hS => sum_eq_zero fun p _ => sum_eq_zero fun p' _ => by rw [if_neg hS.symm]; ring)
      (fun h => absurd (mem_univ _) h), sum_mul_sum, sum_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun p' _ => ?_
    simp only [U, x1, prod_mul_distrib, prod_ite_mem, univ_inter, if_true, ← cls_l]
    rw [pow_hits]; ring
  simp_rw [e1]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  have e2 : ∀ p p' i j k, ∏ z, lin4 i j k (U p p' z) = lin4 i j k (fun c => w p c * x1 c) ^ M.card * lin4 i j k (fun c => w' p' c * x1 c) ^ M'.card *
      lin4 i j k x1 ^ (Fintype.card Z - M.card - M'.card) := fun p p' i j k => by
    have h : ∀ z, lin4 i j k (U p p' z) = (if z ∈ M then lin4 i j k (fun c => w p c * x1 c) else 1) * (if z ∈ M' then lin4 i j k (fun c => w' p' c * x1 c) else 1) *
        if z ∈ (M ∪ M')ᶜ then lin4 i j k x1 else 1 := fun z => by
      by_cases h1 : z ∈ M
      · have h2 := disjoint_left.mp hM h1
        simp [U, h1, h2]
      · by_cases h2 : z ∈ M' <;> simp [U, h1, h2]
    simp_rw [h]
    rw [prod_mul_distrib, prod_mul_distrib, prod_ite_mem, prod_ite_mem, prod_ite_mem, univ_inter, univ_inter, univ_inter, prod_const, prod_const, prod_const,
      card_compl, card_union_of_disjoint hM, Nat.sub_sub]
  trans ∑ p ∈ P, ∑ p' ∈ P', κ p S * κ' p' S * ∑ i ∈ range 5, ∑ j ∈ range 3, ∑ k ∈ range 2, eC S i j k * ∏ z, lin4 i j k (U p p' z)
  · rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun p' _ => ?_
    rw [← mul_sum, opnW]; rfl
  simp_rw [e2, mul_sum]
  have sw : ∀ (n : ℕ) (F : ι → ι → ℕ → ℤ), ∑ p ∈ P, ∑ p' ∈ P', ∑ a ∈ range n, F p p' a = ∑ a ∈ range n, ∑ p ∈ P, ∑ p' ∈ P', F p p' a := fun n F => by
    rw [sum_congr rfl fun r _ => sum_comm, sum_comm]
  rw [sw]
  refine sum_congr rfl fun i _ => ?_
  rw [sw]
  refine sum_congr rfl fun j _ => ?_
  rw [sw]
  refine sum_congr rfl fun k _ => ?_
  unfold facS
  rw [sum_mul_sum, sum_mul, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_mul, mul_sum]
  exact sum_congr rfl fun p' _ => by simp only [x1]; ring
end
end P512S
