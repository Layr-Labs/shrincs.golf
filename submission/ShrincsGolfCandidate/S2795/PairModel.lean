import ShrincsGolfCandidate.S2795.PairOld

/-!
# One target path in the 512-owner few-time layer: one middle round (`Model.lean`)

`q` signatures (index type `I`). An owner is the last three leaves (octal digits, oldest first). In a middle round every
signature draws a uniform leaf in `Fin 8` and a uniform word of the code `(8,8,6)/9` (47 words).
-/

namespace P512S

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm umean_split_finset umean_restrict_finset funProdEquiv)
open Finset

abbrev Leaf := Fin 8
abbrev Owner := Leaf × Leaf × Leaf
def shift (o : Owner) (r : Leaf) : Owner := (o.2.1, o.2.2, r)
abbrev Wd := {w : Fin 9 × Fin 9 × Fin 7 // w.1.val + w.2.1.val + w.2.2.val = 9}
/-- Digit `j` of a word. -/
def dig (w : Wd) : Fin 3 → ℕ := ![w.1.1.val, w.1.2.1.val, w.1.2.2.val]
/-- `l` and `r` have the same ancestor above level `j`. -/
def agree (j : ℕ) (l r : Leaf) : Prop := l.val / 2 ^ (3 - j) = r.val / 2 ^ (3 - j)
instance (j : ℕ) (l r : Leaf) : Decidable (agree j l r) := inferInstanceAs (Decidable (_ = _))

theorem card_wd : Fintype.card Wd = 47 := by decide +kernel
instance : Nonempty Wd := Fintype.card_pos_iff.mp (by rw [card_wd]; norm_num)

section
attribute [local instance 10] Classical.propDecidable

/-- The signatures `M` with the target's owner, inside the target's group `Z`, cover the target (leaf `l`, word `w`). -/
def covZ {Z : Type} (M : Finset Z) (l : Leaf) (r : Z → Leaf) (v : M → Wd) (w : Wd) : Prop :=
  (∀ j : Fin 3, (∃ i : M, agree j l (r i) ∧ (¬ agree (j + 1) l (r i) ∨ dig w j ≤ dig (v i) j)) ∨
      ∀ x : Leaf, agree j l x → ¬ agree (j + 1) l x → ∃ i, r i = x) ∧
    (M.Nonempty ∨ ∃ i, r i = l)

/-- Covered fraction of the 47 target words. -/
noncomputable def frZ {Z : Type} (M : Finset Z) (l : Leaf) (r : Z → Leaf) (v : M → Wd) : ℚ :=
  umean Wd fun w => if covZ M l r v w then 1 else 0

theorem frZ_nonneg {Z : Type} (M : Finset Z) (l : Leaf) (r : Z → Leaf) (v : M → Wd) : 0 ≤ frZ M l r v :=
  umean_nonneg fun _ => by split_ifs <;> norm_num
theorem frZ_le_one {Z : Type} (M : Finset Z) (l : Leaf) (r : Z → Leaf) (v : M → Wd) : frZ M l r v ≤ 1 :=
  (umean_mono fun _ => by split_ifs <;> norm_num).trans_eq (umean_const Wd 1)

variable {I : Type} [Fintype I] [DecidableEq I]

/-! ### Classes of signatures for one target -/

/-- Same owner. -/
noncomputable def clA (p : I → Owner) (t : Owner) : Finset I := univ.filter fun i => p i = t
/-- Same group: the last two leaves. -/
noncomputable def clG (p : I → Owner) (t : Owner) : Finset I := univ.filter fun i => (p i).2 = t.2
/-- Same low bits: the last leaf. -/
noncomputable def clL (p : I → Owner) (t : Owner) : Finset I := univ.filter fun i => (p i).2.2 = t.2.2

theorem clA_sub (p : I → Owner) (t : Owner) : clA p t ⊆ clG p t := fun i hi => by
  simp only [clA, clG, mem_filter, mem_univ, true_and] at hi ⊢; rw [hi]
theorem clG_sub (p : I → Owner) (t : Owner) : clG p t ⊆ clL p t := fun i hi => by
  simp only [clL, clG, mem_filter, mem_univ, true_and] at hi ⊢; rw [hi]

/-- The target's owner class inside its group. -/
noncomputable def ownM (p : I → Owner) (t : Owner) : Finset (clG p t) := univ.filter fun i => p i.val = t

theorem card_ownM (p : I → Owner) (t : Owner) : (ownM p t).card = (clA p t).card := by
  refine card_bij (fun i _ => i.val) ?_ ?_ ?_
  · intro i hi; simpa [ownM, clA] using hi
  · intro a _ b _ h; exact Subtype.ext h
  · intro i hi; exact ⟨⟨i, clA_sub p t hi⟩, by simpa [ownM, clA] using hi, rfl⟩

/-- Covered fraction of one middle round at the target leaf `l`. -/
noncomputable def frc (p : I → Owner) (t : Owner) (l : Leaf) (r : I → Leaf) (v : I → Wd) : ℚ :=
  frZ (ownM p t) l (fun i => r i.val) fun i => v i.val.val

/-! ### Hits -/

theorem hits (l : Leaf) {α : Type} [Fintype α] [DecidableEq α] (G : ℕ → ℚ) :
    umean (α → Leaf) (fun r => G (univ.filter fun i => r i = l).card) =
      ∑ k ∈ range (Fintype.card α + 1), ((Fintype.card α).choose k * 7 ^ (Fintype.card α - k) : ℕ) / 8 ^ Fintype.card α * G k := by
  have h1 : ∑ r : α → Leaf, G (univ.filter fun i => r i = l).card =
      ∑ S : Finset α, (7 : ℚ) ^ (Fintype.card α - S.card) * G S.card := by
    rw [← sum_fiberwise (s := univ) (g := fun r : α → Leaf => univ.filter fun i => r i = l)]
    refine sum_congr rfl fun S _ => ?_
    have hf : (univ.filter fun r : α → Leaf => (univ.filter fun i => r i = l) = S) =
        Fintype.piFinset fun i => if i ∈ S then {l} else {l}ᶜ := by
      ext r
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, Finset.ext_iff]
      refine forall_congr' fun i => ?_
      by_cases h : i ∈ S <;> simp [h]
    rw [sum_congr rfl (g := fun _ => G S.card) fun r hr => by rw [(mem_filter.mp hr).2], sum_const, hf,
      Fintype.card_piFinset, nsmul_eq_mul]
    congr 1
    have : ∀ i, (if i ∈ S then ({l} : Finset Leaf) else {l}ᶜ).card = if i ∈ S then 1 else 7 := fun i => by
      split_ifs <;> simp [card_compl]
    simp_rw [this]
    rw [prod_ite, prod_const_one, one_mul, prod_const]
    have hc : (univ.filter fun i => i ∉ S) = Sᶜ := by ext; simp
    rw [hc, card_compl]; push_cast; rfl
  unfold umean
  rw [h1, ← powerset_univ, sum_powerset_apply_card fun k => (7 : ℚ) ^ (Fintype.card α - k) * G k, sum_div]
  simp only [card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  refine sum_congr rfl fun k _ => ?_
  push_cast; ring

theorem card_in {α : Type} [Fintype α] [DecidableEq α] (P : Finset α) (Q : α → Prop) [DecidablePred Q] :
    (univ.filter fun i : P => Q i.val).card = (P.filter Q).card := by
  refine card_bij (fun i _ => i.val) ?_ ?_ ?_
  · intro i hi; simpa using hi
  · intro a _ b _ h; exact Subtype.ext h
  · intro i hi; exact ⟨⟨i, (mem_filter.mp hi).1⟩, by simpa using (mem_filter.mp hi).2, rfl⟩

theorem card_out {α : Type} [Fintype α] [DecidableEq α] (P : Finset α) (Q : α → Prop) [DecidablePred Q] :
    (univ.filter fun i : {i : α // i ∉ P} => Q i.val).card = (univ.filter fun i => i ∉ P ∧ Q i).card := by
  refine card_bij (fun i _ => i.val) ?_ ?_ ?_
  · intro i hi; simpa [i.2] using hi
  · intro a _ b _ h; exact Subtype.ext h
  · intro i hi; exact ⟨⟨i, (mem_filter.mp hi).2.1⟩, by simpa using (mem_filter.mp hi).2.2, rfl⟩

/-- Binomial weight of `k` hits among `n` signatures. -/
def bw (n k : ℕ) : ℕ := n.choose k * 7 ^ (n - k)

/-- Hits in a set and in its complement are independent. -/
theorem hits2 (l : Leaf) {α : Type} [Fintype α] [DecidableEq α] (P : Finset α) (G : ℕ → ℕ → ℚ) {h o : ℕ} (hh : P.card = h)
    (ho : Fintype.card α - P.card = o) :
    umean (α → Leaf) (fun r => G (P.filter fun i => r i = l).card (univ.filter fun i => i ∉ P ∧ r i = l).card) =
      ∑ j ∈ range (h + 1), ∑ k ∈ range (o + 1), (bw h j : ℚ) / 8 ^ h * ((bw o k : ℚ) / 8 ^ o) * G j k := by
  rw [umean_split_finset P]
  have e1 : ∀ (g1 : P → Leaf) (g2 : {i : α // i ∉ P} → Leaf),
      (P.filter fun i => (if hi : i ∈ P then g1 ⟨i, hi⟩ else g2 ⟨i, hi⟩) = l).card = (univ.filter fun i => g1 i = l).card :=
    fun g1 g2 => by
      refine (card_in P fun i => (if hi : i ∈ P then g1 ⟨i, hi⟩ else g2 ⟨i, hi⟩) = l).symm.trans ?_
      congr 1; ext i; simp
  have e2 : ∀ (g1 : P → Leaf) (g2 : {i : α // i ∉ P} → Leaf),
      (univ.filter fun i => i ∉ P ∧ (if hi : i ∈ P then g1 ⟨i, hi⟩ else g2 ⟨i, hi⟩) = l).card =
        (univ.filter fun i => g2 i = l).card := fun g1 g2 => by
      refine (card_out P fun i => (if hi : i ∈ P then g1 ⟨i, hi⟩ else g2 ⟨i, hi⟩) = l).symm.trans ?_
      congr 1; ext i; simp [i.2]
  have c1 : Fintype.card P = h := by rw [Fintype.card_coe, hh]
  have c2 : Fintype.card {i : α // i ∉ P} = o := by rw [Fintype.card_subtype_compl, Fintype.card_coe, ho]
  simp_rw [e1, e2]
  simp_rw [fun g1 : P → Leaf => hits (α := {i : α // i ∉ P}) l (G (univ.filter fun i => g1 i = l).card)]
  have h3 := (hits (α := P) l fun j => ∑ k ∈ range (Fintype.card {i : α // i ∉ P} + 1),
    ((Fintype.card {i : α // i ∉ P}).choose k * 7 ^ (Fintype.card {i : α // i ∉ P} - k) : ℕ) /
      8 ^ Fintype.card {i : α // i ∉ P} * G j k)
  rw [c1, c2] at h3
  rw [c2, h3]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun k _ => by unfold bw; ring

/-! ### One-round law -/

/-- **One-round law.** The coverage depends on the group's leaves and the words of the owner class only. The hits among
    the other signatures with the same low bits (`h` of them) and among the rest (`o`) are independent binomials. -/
theorem round_law (p : I → Owner) (t : Owner) (l : Leaf) {h o : ℕ} (hh : (clL p t).card - (clG p t).card = h)
    (ho : Fintype.card I - (clL p t).card = o)
    (F : (clG p t → Leaf) → (ownM p t → Wd) → ℕ → ℕ → ℚ) :
    umean (I → Leaf) (fun r => umean (I → Wd) fun v => F (fun i => r i.val) (fun i => v i.val.val)
        ((clL p t).filter fun i => i ∉ clG p t ∧ r i = l).card (univ.filter fun i => i ∉ clL p t ∧ r i = l).card) =
      umean (clG p t → Leaf) fun r => umean (ownM p t → Wd) fun v =>
        ∑ j ∈ range (h + 1), ∑ k ∈ range (o + 1), (bw h j : ℚ) / 8 ^ h * ((bw o k : ℚ) / 8 ^ o) * F r v j k := by
  have hw : ∀ r : I → Leaf, umean (I → Wd) (fun v => F (fun i => r i.val) (fun i => v i.val.val)
        ((clL p t).filter fun i => i ∉ clG p t ∧ r i = l).card (univ.filter fun i => i ∉ clL p t ∧ r i = l).card) =
      umean (ownM p t → Wd) fun v => F (fun i => r i.val) v
        ((clL p t).filter fun i => i ∉ clG p t ∧ r i = l).card (univ.filter fun i => i ∉ clL p t ∧ r i = l).card := fun r => by
    rw [← umean_restrict_finset (ownM p t) (A := Wd), ← umean_restrict_finset (clG p t) (A := Wd)]
  simp_rw [hw]
  rw [umean_split_finset (clG p t)]
  refine umean_congr fun rG => ?_
  rw [umean_comm]
  refine umean_congr fun v => ?_
  have a1 : ∀ g2 : {i : I // i ∉ clG p t} → Leaf, (fun i : clG p t => if hi : i.val ∈ clG p t then rG ⟨i.val, hi⟩ else
      g2 ⟨i.val, hi⟩) = rG := fun _ => by funext i; simp
  let P : Finset {i : I // i ∉ clG p t} := univ.filter fun i => i.val ∈ clL p t
  have a2 : ∀ g2 : {i : I // i ∉ clG p t} → Leaf, ((clL p t).filter fun i => i ∉ clG p t ∧
      (if hi : i ∈ clG p t then rG ⟨i, hi⟩ else g2 ⟨i, hi⟩) = l).card = (P.filter fun i => g2 i = l).card := fun g2 => by
    symm
    refine card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi; simpa [P, i.2] using hi
    · intro a _ b _ h; exact Subtype.ext h
    · intro i hi
      simp only [mem_filter] at hi
      exact ⟨⟨i, hi.2.1⟩, by simpa [P, hi.2.1, hi.1] using hi.2.2, rfl⟩
  have a3 : ∀ g2 : {i : I // i ∉ clG p t} → Leaf, (univ.filter fun i => i ∉ clL p t ∧
      (if hi : i ∈ clG p t then rG ⟨i, hi⟩ else g2 ⟨i, hi⟩) = l).card = (univ.filter fun i => i ∉ P ∧ g2 i = l).card :=
    fun g2 => by
    symm
    refine card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi; simpa [P, i.2] using hi
    · intro a _ b _ h; exact Subtype.ext h
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      have hG : i ∉ clG p t := fun h => hi.1 (clG_sub p t h)
      exact ⟨⟨i, hG⟩, by simpa [P, hi.1, hG] using hi.2, rfl⟩
  simp_rw [a1, a2, a3]
  have cP : P.card = (clL p t).card - (clG p t).card := by
    rw [← card_sdiff_of_subset (clG_sub p t)]
    refine card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi; simpa [P, i.2] using hi
    · intro a _ b _ h; exact Subtype.ext h
    · intro i hi
      exact ⟨⟨i, (mem_sdiff.mp hi).2⟩, by simpa [P] using (mem_sdiff.mp hi).1, rfl⟩
  have cL := card_le_card (clG_sub p t)
  have cI := card_le_univ (clL p t)
  exact hits2 l P (F rG v) (cP.trans hh) (by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, cP]; omega)

/-- **Next state**: the owner class comes from the group, the group from the low-bit class, the low-bit class from all. -/
theorem next_state (p : I → Owner) (t : Owner) (l : Leaf) (r : I → Leaf) :
    let x := (univ.filter fun i : clG p t => r i.val = l).card
    let j := ((clL p t).filter fun i => i ∉ clG p t ∧ r i = l).card
    let k := (univ.filter fun i => i ∉ clL p t ∧ r i = l).card
    (clA (fun i => shift (p i) (r i)) (shift t l)).card = x ∧
    (clG (fun i => shift (p i) (r i)) (shift t l)).card = x + j ∧
    (clL (fun i => shift (p i) (r i)) (shift t l)).card = x + j + k := by
  intro x j k
  have hx : x = ((clG p t).filter fun i => r i = l).card := card_in (clG p t) fun i => r i = l
  have e1 : clA (fun i => shift (p i) (r i)) (shift t l) = (clG p t).filter fun i => r i = l := by
    ext i; simp [clA, clG, shift, Prod.ext_iff, and_assoc]
  have e2 : clG (fun i => shift (p i) (r i)) (shift t l) = (clL p t).filter fun i => r i = l := by
    ext i; simp [clL, clG, shift, Prod.ext_iff]
  have e3 : clL (fun i => shift (p i) (r i)) (shift t l) = univ.filter fun i => r i = l := by
    ext i; exact mem_filter.trans (Iff.symm mem_filter)
  have s2 : ((clL p t).filter fun i => r i = l).card = x + j := by
    rw [hx, ← card_union_of_disjoint]
    · congr 1; ext i
      have : i ∈ clG p t → i ∈ clL p t := fun h => clG_sub p t h
      simp only [mem_filter, mem_union]; tauto
    · rw [disjoint_left]; intro i; simp only [mem_filter]; tauto
  refine ⟨by rw [e1, hx], by rw [e2, s2], ?_⟩
  rw [e3, ← s2, ← card_union_of_disjoint]
  · congr 1; ext i; simp only [mem_filter, mem_union, mem_univ, true_and]; tauto
  · rw [disjoint_left]; intro i; simp only [mem_filter]; tauto

end
end P512S
