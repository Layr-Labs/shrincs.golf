import ShrincsGolfCandidate.RhoGlue.IEBase

/-!
# RHO-GLUE · signed-subset expansions of RHO-B2's `f`, `f2`, `F3` counts (generic codebook)

For any finite codebook `C` with digits `dig`, with `AcG dig t S = #{c | ∀ i ∈ S, dig c i < t i}`:

* `gcnt_ie`  : `gcnt n ℓ v x = C(n,v) · ∑_S (-1)^|S| Ac(x,S)^v · Dc(x,S)^(n-v)`;
* `locf_ie`  : `locf n 0 v = C(n,v) · ∑_e ∑_S …` (`x = dig e`);
* `locf2_ie` : `locf2 n 0 v = C(n,v) · ∑_{e1,e2} ∑_S …` (`x = max(dig e1, dig e2)`, RHO-B2 `locf2_eq_max`);
* `locF_ie`  : `locF n 0 (canon d) v x = C(n,v) C(n-v,x) · ∑_e ∑_S (-1)^|S| Ac^v Fc^x D62^(n-v-x)`.

`DcA/FcA/D62A/RjA` are RHO-B1's `Dc/Fc/D62c/Rj` with the fail count `Ac` abstracted (same bodies).
-/

namespace ShrincsGolfCandidate.RhoGlue

open scoped BigOperators
open Finset
open ShrincsGolfCandidate.RhoB2

set_option linter.unusedSectionVars false

/-! ### Definitions (bodies of RHO-B1 `Sem.lean`, with `Ac` abstracted) -/

/-- A fail-count function (`Ac` of RHO-B1). -/
abbrev AFun := (Fin 7 → ℕ) → Finset (Fin 7) → ℕ

def DcA (A : AFun) (t : Fin 7 → ℕ) (S : Finset (Fin 7)) : ℕ :=
  ∑ j : Fin 6, if Fin.castSucc j ∈ S then 0 else 2 ^ (5 - j.val) * A t (S.filter fun i => i.val < j.val)

def FcA (A : AFun) (t : Fin 7 → ℕ) (S : Finset (Fin 7)) (d : Fin 6) : ℕ :=
  if Fin.castSucc d ∈ S then 0 else A t (S.filter fun i => i.val < d.val)

def D62A (A : AFun) (t : Fin 7 → ℕ) (S : Finset (Fin 7)) (d : Fin 6) : ℕ :=
  ∑ j : Fin 6, if Fin.castSucc j ∈ S then 0
    else (2 ^ (5 - j.val) - if j = d then 1 else 0) * A t (S.filter fun i => i.val < j.val)

def mixvG (d : Fin 6) (x1 x2 : Fin 7 → ℕ) : Fin 7 → ℕ :=
  fun i => if i.val < d.val then max (x1 i) (x2 i) else x1 i

def RjA (A : AFun) (d : Fin 6) (t1 t2 : Fin 7 → ℕ) (SL S1 S2 : Finset (Fin 7)) : ℕ :=
  ∑ j : Fin 6,
    if j.val < d.val then
      (if Fin.castSucc j ∈ SL then 0 else 2 ^ (5 - j.val) * A t1 (SL.filter fun i => i.val < j.val))
    else if d.val < j.val then
      (if Fin.castSucc j ∈ S1 then 0 else 2 ^ (5 - j.val) * A t1 ((SL ∪ S1).filter fun i => i.val < j.val)) +
        (if Fin.castSucc j ∈ S2 then 0 else 2 ^ (5 - j.val) * A t2 ((SL ∪ S2).filter fun i => i.val < j.val))
    else 0

def lowG (d : Fin 6) : Finset (Fin 7) := Finset.univ.filter fun i => i.val < d.val
def highG (d : Fin 6) : Finset (Fin 7) := Finset.univ.filter fun i => d.val < i.val

theorem DcA_cast (A : AFun) (x : Fin 7 → ℕ) (S : Finset (Fin 7)) :
    (DcA A x S : ℚ) = ∑ j : Fin 6, 2 ^ (5 - j.val) *
      ((if Fin.castSucc j ∈ S then 0 else A x (S.filter fun i => i.val < j.val) : ℕ) : ℚ) := by
  unfold DcA; push_cast
  apply Finset.sum_congr rfl; intro j _
  split_ifs <;> simp

theorem D62A_eq (A : AFun) (t : Fin 7 → ℕ) (S : Finset (Fin 7)) (d : Fin 6) :
    (D62A A t S d : ℚ) = (DcA A t S : ℚ) - (FcA A t S d : ℚ) := by
  have hF : (FcA A t S d : ℚ) = ∑ j : Fin 6, if j = d then
      ((if Fin.castSucc j ∈ S then 0 else A t (S.filter fun i => i.val < j.val) : ℕ) : ℚ) else 0 := by
    rw [Finset.sum_ite_eq', if_pos (mem_univ d)]; rfl
  rw [hF, DcA_cast, eq_sub_iff_add_eq]
  unfold D62A
  push_cast
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  by_cases hj : j = d
  · subst hj
    simp only [if_true]
    split_ifs with hc
    · simp
    · rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
  · simp only [hj, if_false, Nat.sub_zero, add_zero]
    split_ifs <;> simp

section Gen

variable {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 7 → ℕ)

/-- Codewords failing every coordinate of `S` against threshold `t`. -/
def AcG (t : Fin 7 → ℕ) (S : Finset (Fin 7)) : ℕ :=
  (univ.filter fun c : C => ∀ i ∈ S, dig c i < t i).card

/-- `[prior y fails every requirement in S of the target (ℓ, x)]`. -/
def wS (ℓ : Fin 64) (x : Fin 7 → ℕ) (S : Finset (Fin 7)) (y : LR C) : ℚ :=
  if ∀ i ∈ S, ¬ reqV (ℓ, x) (y.1, dig y.2) i then 1 else 0

omit [DecidableEq C] in
theorem sum_ind_card (P Q : C → Prop) [DecidablePred P] [DecidablePred Q] (h : ∀ c, P c ↔ Q c) :
    ∑ c : C, (if P c then (1 : ℚ) else 0) = ((univ.filter Q).card : ℚ) := by
  rw [Finset.sum_congr rfl (fun c _ => if_congr (h c) rfl rfl), Finset.sum_boole]

omit [DecidableEq C] in
theorem sum_ind_card' (P Q : C → Prop) [DecidablePred P] [DecidablePred Q] (B : Prop) [Decidable B]
    (h : ∀ c, P c ↔ (¬ B ∧ Q c)) :
    ∑ c : C, (if P c then (1 : ℚ) else 0) = ((if B then 0 else (univ.filter Q).card : ℕ) : ℚ) := by
  by_cases hB : B
  · rw [if_pos hB]; push_cast
    apply Finset.sum_eq_zero; intro c _; rw [if_neg (fun hp => ((h c).mp hp).1 hB)]
  · rw [if_neg hB]; exact sum_ind_card P Q (fun c => by rw [h c]; simp [hB])

omit [DecidableEq C] in
theorem sum_leaf_eq (F : LR C → ℚ) (ℓ : Fin 64) :
    ∑ y : LR C, (if y.1 = ℓ then F y else 0) = ∑ c : C, F (ℓ, c) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single ℓ]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (mem_univ ℓ) h

theorem W_same (ℓ : Fin 64) (x : Fin 7 → ℕ) (S : Finset (Fin 7)) :
    ∑ y : LR C, (if y.1 = ℓ then wS dig ℓ x S y else 0) = (AcG dig x S : ℚ) := by
  rw [sum_leaf_eq]
  unfold wS AcG
  exact sum_ind_card _ _ (fun c => by simp only [reqV_same, not_le])

theorem W_div {j : Fin 6} {ℓ ℓ' : Fin 64} (h : divergesAt j ℓ' ℓ) (x : Fin 7 → ℕ) (S : Finset (Fin 7)) :
    ∑ c : C, wS dig ℓ x S (ℓ', c) =
      ((if Fin.castSucc j ∈ S then 0 else AcG dig x (S.filter fun i => i.val < j.val) : ℕ) : ℚ) := by
  unfold wS AcG
  apply sum_ind_card'
  intro c
  simp only [reqV_div h]
  constructor
  · intro hc
    refine ⟨fun hm => hc _ hm (Or.inl (by simp)), fun i hi => ?_⟩
    rw [Finset.mem_filter] at hi
    have := hc i hi.1
    by_contra hn
    exact this (Or.inr ⟨hi.2, not_lt.mp hn⟩)
  · rintro ⟨h1, h2⟩ i hi hor
    rcases hor with e | ⟨hlt, hle⟩
    · apply h1
      have : i = Fin.castSucc j := Fin.ext (by simp [e])
      rw [← this]; exact hi
    · have := h2 i (Finset.mem_filter.mpr ⟨hi, hlt⟩)
      omega

theorem W_off (ℓ : Fin 64) (x : Fin 7 → ℕ) (S : Finset (Fin 7)) :
    ∑ y : LR C, (if ¬ y.1 = ℓ then wS dig ℓ x S y else 0) = (DcA (AcG dig) x S : ℚ) := by
  rw [Fintype.sum_prod_type]
  have e : ∀ ℓ' : Fin 64, (∑ c : C, if ¬ (ℓ', c).1 = ℓ then wS dig ℓ x S (ℓ', c) else 0) =
      if ℓ' = ℓ then 0 else ∑ c : C, wS dig ℓ x S (ℓ', c) := by
    intro ℓ'; by_cases h : ℓ' = ℓ <;> simp [h]
  rw [Finset.sum_congr rfl (fun ℓ' _ => e ℓ'), sum_off_leaf, DcA_cast]
  apply Finset.sum_congr rfl; intro j _
  exact sum_class _ ℓ j _ (fun ℓ' h => W_div dig h x S)

/-- The cover indicator of a single target, expanded over requirement subsets. -/
theorem ind_cov (ℓ : Fin 64) (x : Fin 7 → ℕ) {n : ℕ} (p : Fin n → LR C) :
    (if ∀ i ∈ (univ : Finset (Fin 7)), ∃ a, reqV (ℓ, x) ((p a).1, dig (p a).2) i then (1 : ℚ) else 0) =
      ∑ S ∈ (univ : Finset (Fin 7)).powerset, (-1 : ℚ) ^ S.card * ∏ a, wS dig ℓ x S (p a) :=
  ie_indicator' univ (fun a i => reqV (ℓ, x) ((p a).1, dig (p a).2) i) _ (fun h => if_pos h)
    (fun h => if_neg h) (fun S a => wS dig ℓ x S (p a)) (fun _ _ h => if_pos h) (fun _ _ h => if_neg h)

/-- **Virtual-target count** (`g(x)`): signed-subset expansion. -/
theorem gcnt_ie (n : ℕ) (ℓ : Fin 64) (v : ℕ) (x : Fin 7 → ℕ) :
    (gcnt dig n ℓ v x : ℚ) = (n.choose v : ℚ) * ∑ S : Finset (Fin 7),
      (-1 : ℚ) ^ S.card * (AcG dig x S : ℚ) ^ v * (DcA (AcG dig) x S : ℚ) ^ (n - v) := by
  unfold gcnt
  push_cast
  have e : ∀ p : Fin n → LR C, (if hitL p ℓ = v ∧ covV (ℓ, x) (digP dig p) then (1 : ℚ) else 0) =
      if (∑ i, if (p i).1 = ℓ then 1 else 0) = v then
        (if ∀ i ∈ (univ : Finset (Fin 7)), ∃ a, reqV (ℓ, x) ((p a).1, dig (p a).2) i then (1 : ℚ) else 0)
      else 0 := by
    intro p
    have hc : covV (ℓ, x) (digP dig p) ↔
        ∀ i ∈ (univ : Finset (Fin 7)), ∃ a, reqV (ℓ, x) ((p a).1, dig (p a).2) i :=
      ⟨fun h i _ => h i, fun h i => h i (mem_univ i)⟩
    unfold hitL
    by_cases h1 : (∑ i, if (p i).1 = ℓ then 1 else 0) = v
    · rw [if_pos h1]; exact if_congr ((and_iff_right h1).trans hc) rfl rfl
    · rw [if_neg h1, if_neg (fun h => h1 h.1)]
  rw [Finset.sum_congr rfl (fun p _ => e p)]
  rw [sum_hits_ie1 (fun y : LR C => y.1 = ℓ) n v (univ : Finset (Fin 7)).powerset
    (fun S => (-1 : ℚ) ^ S.card) (fun S y => wS dig ℓ x S y) _ (fun p => ind_cov dig ℓ x p)]
  rw [Finset.powerset_univ]
  congr 1
  apply Finset.sum_congr rfl; intro S _
  rw [W_same, W_off]; ring

/-- **`f`**: `locf n 0 v = C(n,v) · ∑_e ∑_S (-1)^|S| Ac^v Dc^(n-v)`. -/
theorem locf_ie (n v : ℕ) :
    (locf dig n 0 v : ℚ) = (n.choose v : ℚ) * ∑ e : C, ∑ S : Finset (Fin 7),
      (-1 : ℚ) ^ S.card * (AcG dig (dig e) S : ℚ) ^ v * (DcA (AcG dig) (dig e) S : ℚ) ^ (n - v) := by
  rw [locf_eq_g]; push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun e _ => gcnt_ie dig n 0 v (dig e))

/-- **`f2`** (max identity): `x = max(dig e1, dig e2)`. -/
theorem locf2_ie (n v : ℕ) :
    (locf2 dig n 0 v : ℚ) = (n.choose v : ℚ) * ∑ e1 : C, ∑ e2 : C, ∑ S : Finset (Fin 7),
      (-1 : ℚ) ^ S.card * (AcG dig (vmax (dig e1) (dig e2)) S : ℚ) ^ v *
        (DcA (AcG dig) (vmax (dig e1) (dig e2)) S : ℚ) ^ (n - v) := by
  rw [locf2_eq_max]; push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro e1 _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun e2 _ => gcnt_ie dig n 0 v (vmax (dig e1) (dig e2)))

/-- **`F3`**: one target at leaf `0`, `x` priors pinned at `canon d`. -/
theorem locF_ie (n : ℕ) (d : Fin 6) (v x : ℕ) :
    (locF dig n 0 (canon d) v x : ℚ) = (n.choose v : ℚ) * ((n - v).choose x : ℚ) *
      ∑ e : C, ∑ S : Finset (Fin 7), (-1 : ℚ) ^ S.card * (AcG dig (dig e) S : ℚ) ^ v *
        (FcA (AcG dig) (dig e) S d : ℚ) ^ x * (D62A (AcG dig) (dig e) S d : ℚ) ^ (n - v - x) := by
  unfold locF
  push_cast
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  dsimp only
  apply Finset.sum_congr rfl; intro e _
  have hdis : ∀ y : LR C, y.1 = 0 → ¬ y.1 = canon d := fun y h1 h2 => canon_ne_zero d (h2.symm.trans h1)
  have ep : ∀ p : Fin n → LR C,
      (if hitL p 0 = v ∧ hitL p (canon d) = x ∧ covAll dig (0, e) p then (1 : ℚ) else 0) =
      if (∑ i, if (p i).1 = 0 then 1 else 0) = v ∧ (∑ i, if (p i).1 = canon d then 1 else 0) = x then
        (if ∀ i ∈ (univ : Finset (Fin 7)), ∃ a, reqV (0, dig e) ((p a).1, dig (p a).2) i then (1 : ℚ) else 0)
      else 0 := by
    intro p
    have hc : covAll dig (0, e) p ↔
        ∀ i ∈ (univ : Finset (Fin 7)), ∃ a, reqV (0, dig e) ((p a).1, dig (p a).2) i :=
      ⟨fun h i _ => h i, fun h i => h i (mem_univ i)⟩
    unfold hitL
    by_cases h1 : (∑ i, if (p i).1 = 0 then 1 else 0) = v ∧ (∑ i, if (p i).1 = canon d then 1 else 0) = x
    · rw [if_pos h1]
      exact if_congr ⟨fun h => hc.mp h.2.2, fun h => ⟨h1.1, h1.2, hc.mpr h⟩⟩ rfl rfl
    · rw [if_neg h1, if_neg (fun h => h1 ⟨h.1, h.2.1⟩)]
  rw [Finset.sum_congr rfl (fun p _ => ep p)]
  rw [sum_hits_ie2 (fun y : LR C => y.1 = 0) (fun y : LR C => y.1 = canon d) hdis n v x
    (univ : Finset (Fin 7)).powerset (fun S => (-1 : ℚ) ^ S.card) (fun S y => wS dig 0 (dig e) S y) _
    (fun p => ind_cov dig 0 (dig e) p)]
  rw [Finset.powerset_univ]
  congr 1
  apply Finset.sum_congr rfl; intro S _
  have h2 : ∑ y : LR C, (if y.1 = canon d then wS dig 0 (dig e) S y else 0) =
      (FcA (AcG dig) (dig e) S d : ℚ) := by
    rw [sum_leaf_eq, W_div dig (canon_div d)]; rfl
  have h0 : ∑ y : LR C, (if ¬ y.1 = 0 ∧ ¬ y.1 = canon d then wS dig 0 (dig e) S y else 0) =
      (D62A (AcG dig) (dig e) S d : ℚ) := by
    rw [D62A_eq, ← W_off dig 0 (dig e) S, ← h2, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro y _
    by_cases ha : y.1 = 0
    · have hb : ¬ y.1 = canon d := hdis y ha
      simp [ha, hb, (canon_ne_zero d).symm]
    · by_cases hb : y.1 = canon d <;> simp [ha, hb, canon_ne_zero d]
  rw [W_same, h2, h0]; ring

end Gen

end ShrincsGolfCandidate.RhoGlue
