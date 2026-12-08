import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Exact average of a tabulated function of the local coverage in one round (`FracCell.lean`)

No dependence on the rest of the entry. `inSibBlock`, `inSameSubtree`, `priorMeetsGL` are copies of the
definitions in `OccOwner.lean` (equal by `rfl`); `sum_sup_eq` is a copy of the lemma in `FracRound.lean`.

Words are `Fin 4 → ℕ` with caps `c`. A signature contributes a grid point `con` in `G c`; coordinate
`c d + 1` means that depth `d` is free. The covered mass depends only on the join `tot` of the
contributions (`T_eq`), so the mean of `g (tot ..)` is a signed sum of products (`cell_eq`, `cell_gen`,
`cell_avg`, `cell_avg'`), and the mean of `T ^ e` is at most that when `mass t ^ e ≤ g t`
(`cell_bound`, `cell_bound'`).
-/

namespace ShrincsGolfCandidate.M167_2832.FracCell

open scoped BigOperators

/-! ### Copies -/

def inSibBlock (d : Fin 4) (l x : Fin 16) : Prop :=
  x.val / 2 ^ (3 - d.val) = (l.val / 2 ^ (3 - d.val)) ^^^ 1

instance (d : Fin 4) (l x : Fin 16) : Decidable (inSibBlock d l x) := by
  unfold inSibBlock; infer_instance

def inSameSubtree (d : Fin 4) (l x : Fin 16) : Prop :=
  x.val / 2 ^ (3 - d.val) = l.val / 2 ^ (3 - d.val)

instance (d : Fin 4) (l x : Fin 16) : Decidable (inSameSubtree d l x) := by
  unfold inSameSubtree; infer_instance

def priorMeetsGL (l_t : Fin 16) (w_t : Fin 4 → Nat) (l_i : Fin 16) (w_i : Fin 4 → Nat) (d : Fin 4) : Prop :=
  inSibBlock d l_t l_i ∨ (inSameSubtree d l_t l_i ∧ w_t d ≤ w_i d)

instance (l_t : Fin 16) (w_t : Fin 4 → Nat) (l_i : Fin 16) (w_i : Fin 4 → Nat) (d : Fin 4) :
    Decidable (priorMeetsGL l_t w_t l_i w_i d) := by
  unfold priorMeetsGL; infer_instance

theorem sum_sup_eq {ι Ω G : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] [Fintype G] [SemilatticeSup G]
    [OrderBot G] [DecidableLE G] (p : ι → Ω → ℚ) (c : ι → Ω → G) (g ν : G → ℚ)
    (hν : ∀ s, g s = ∑ t, if s ≤ t then ν t else 0) :
    ∑ ω : ι → Ω, (∏ i, p i (ω i)) * g (Finset.univ.sup fun i => c i (ω i)) =
      ∑ t, ν t * ∏ i, ∑ x, if c i x ≤ t then p i x else 0 := by
  simp_rw [hν, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : ∀ i, c i (ω i) ≤ t
  · rw [if_pos (Finset.sup_le fun i _ => h i), Finset.prod_congr rfl fun i _ => if_pos (h i), mul_comm]
  · have h' : ¬ (Finset.univ.sup fun i => c i (ω i)) ≤ t := fun hs =>
      h fun i => (Finset.le_sup (f := fun i => c i (ω i)) (Finset.mem_univ i)).trans hs
    obtain ⟨i, hi⟩ := not_forall.mp h
    have h0 : ∏ i, (if c i (ω i) ≤ t then p i (ω i) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    rw [if_neg h', h0, mul_zero, mul_zero]

/-! ### Geometry of 16 leaves -/

theorem sib_iff : ∀ (d j : Fin 4) (l x : Fin 16), inSibBlock d l x → (inSibBlock j l x ↔ j = d) := by
  decide

theorem same_iff : ∀ (d j : Fin 4) (l x : Fin 16), inSibBlock d l x → (inSameSubtree j l x ↔ j < d) := by
  decide

theorem sib_exists : ∀ (l x : Fin 16), x ≠ l → ∃ d : Fin 4, inSibBlock d l x := by decide

theorem not_sib_self : ∀ (d : Fin 4) (l : Fin 16), ¬ inSibBlock d l l := by decide

theorem card_sib : ∀ (j : Fin 4) (l : Fin 16),
    ((Finset.univ.filter fun x => x ≠ l).filter fun x => inSibBlock j l x).card = 2 ^ (3 - j.val) := by
  decide

theorem card_sib' : ∀ (j : Fin 4) (l l' : Fin 16), l' ≠ l →
    ((Finset.univ.filter fun x => x ≠ l ∧ x ≠ l').filter fun x => inSibBlock j l x).card +
      (if inSibBlock j l l' then 1 else 0) = 2 ^ (3 - j.val) := by
  decide +kernel

theorem card_ne : ∀ l : Fin 16, (Finset.univ.filter fun x : Fin 16 => x ≠ l).card = 15 := by decide

theorem card_ne' : ∀ l l' : Fin 16, l' ≠ l →
    (Finset.univ.filter fun x : Fin 16 => x ≠ l ∧ x ≠ l').card = 14 := by decide +kernel

/-! ### Grid, contributions, mass -/

/-- Grid points: coordinate `d` runs over `0 .. c d + 1`; `c d + 1` means free. -/
abbrev G (c : Fin 4 → ℕ) : Type := ∀ d, Fin (c d + 2)

instance (c : Fin 4 → ℕ) : DecidableLE (G c) := fun s t =>
  decidable_of_iff (∀ d, s d ≤ t d) Iff.rfl

variable {c : Fin 4 → ℕ}

/-- Contribution of a signature at leaf `x` with word `u`, seen from leaf `l`. -/
def con (c : Fin 4 → ℕ) (l x : Fin 16) (u : Fin 4 → ℕ) : G c := fun d =>
  if inSibBlock d l x then Fin.last (c d + 1)
  else if inSameSubtree d l x then ⟨min (u d + 1) (c d + 1), by omega⟩ else 0

/-- Contribution of the depths `F` whose whole sibling block was hit. -/
def fcon (c : Fin 4 → ℕ) (F : Finset (Fin 4)) : G c := fun d => if d ∈ F then Fin.last (c d + 1) else 0

/-- `t` with every coordinate from `d` on replaced by its maximum. -/
def up (d : Fin 4) (t : G c) : G c := fun j => if d ≤ j then Fin.last (c j + 1) else t j

variable {R M : Type*} [Fintype R] [Fintype M] (word : R → Fin 4 → ℕ)

/-- Fraction of words strictly below `t`. -/
def mass (t : G c) : ℚ :=
  ((Finset.univ.filter fun x : R => ∀ d, word x d + 1 ≤ (t d).val).card : ℚ) / Fintype.card R

/-- Chance that a signature at leaf `x` contributes at most `t`. -/
def pr (l x : Fin 16) (t : G c) : ℚ :=
  ((Finset.univ.filter fun y : R => con c l x (word y) ≤ t).card : ℚ) / Fintype.card R

/-- Value of `pr` for a leaf in the sibling block at depth `d`. -/
def pd (d : Fin 4) (t : G c) : ℚ := if (t d).val ≤ c d then 0 else mass word (up d t)

/-- Join of all contributions. -/
def tot (c : Fin 4 → ℕ) (l : Fin 16) (r : M → Fin 16) (w : M → R) (F : Finset (Fin 4)) : G c :=
  fcon c F ⊔ Finset.univ.sup fun i => con c l (r i) (word (w i))

/-- Local coverage of the target word `word x` at leaf `l`. -/
def cov (l : Fin 16) (r : M → Fin 16) (w : M → R) (F : Finset (Fin 4)) (x : R) : Prop :=
  ∀ d, d ∈ F ∨ ∃ i, priorMeetsGL l (word x) (r i) (word (w i)) d

instance (l : Fin 16) (r : M → Fin 16) (w : M → R) (F : Finset (Fin 4)) (x : R) :
    Decidable (cov word l r w F x) := by unfold cov; infer_instance

/-- Fraction of covered target words. -/
def T (l : Fin 16) (r : M → Fin 16) (w : M → R) (F : Finset (Fin 4)) : ℚ :=
  ((Finset.univ.filter fun x : R => cov word l r w F x).card : ℚ) / Fintype.card R

variable {word}

/-! ### 1. Coverage depends only on the join -/

theorem lt_con {l x : Fin 16} {u v : Fin 4 → ℕ} (hv : ∀ d, v d ≤ c d) (d : Fin 4) :
    (⟨v d, by have := hv d; omega⟩ : Fin (c d + 2)) < con c l x u d ↔ priorMeetsGL l v x u d := by
  have := hv d
  unfold con priorMeetsGL
  split_ifs with h1 h2
  · simp only [Fin.lt_def, Fin.val_last, h1, true_or, iff_true]; omega
  · simp only [Fin.lt_def, h1, h2, false_or, true_and]; omega
  · simp [Fin.lt_def, h1, h2]

theorem cov_iff (hcap : ∀ x d, word x d ≤ c d) (l : Fin 16) (r : M → Fin 16) (w : M → R)
    (F : Finset (Fin 4)) (x : R) :
    cov word l r w F x ↔ ∀ d, word x d + 1 ≤ (tot word c l r w F d).val := by
  refine forall_congr' fun d => ?_
  have hx := hcap x d
  have e : word x d + 1 ≤ (tot word c l r w F d).val ↔
      (⟨word x d, by omega⟩ : Fin (c d + 2)) < tot word c l r w F d := by
    rw [Fin.lt_def]; exact Iff.rfl
  rw [e, tot, Pi.sup_apply, Finset.sup_apply, lt_sup_iff, Finset.lt_sup_iff]
  refine or_congr ?_ ?_
  · unfold fcon
    split_ifs with h
    · simp only [h, Fin.lt_def, Fin.val_last, true_iff]; omega
    · simp [h, Fin.lt_def]
  · simp only [Finset.mem_univ, true_and]
    exact exists_congr fun i => (lt_con (hcap x) d).symm

theorem T_eq (hcap : ∀ x d, word x d ≤ c d) (l : Fin 16) (r : M → Fin 16) (w : M → R)
    (F : Finset (Fin 4)) : T word l r w F = mass word (tot word c l r w F) := by
  unfold T mass
  simp only [cov_iff hcap]

/-! ### 2. Fixed positions -/

theorem cell_eq [DecidableEq M] (g ν : G c → ℚ) (hν : ∀ s, g s = ∑ t, if s ≤ t then ν t else 0)
    (l : Fin 16) (r : M → Fin 16) (F : Finset (Fin 4)) :
    (∑ w : M → R, g (tot word c l r w F)) / (Fintype.card R : ℚ) ^ Fintype.card M =
      ∑ t, ν t * (if fcon c F ≤ t then 1 else 0) * ∏ i, pr word l (r i) t := by
  have h := sum_sup_eq (fun (_ : M) (_ : R) => (1 : ℚ)) (fun i y => con c l (r i) (word y))
    (fun s => g (fcon c F ⊔ s)) (fun t => if fcon c F ≤ t then ν t else 0) (fun s => by
      rw [hν]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases h1 : fcon c F ≤ t <;> by_cases h2 : s ≤ t <;> simp [h1, h2])
  simp only [Finset.prod_const_one, one_mul, Finset.sum_boole] at h
  unfold tot
  rw [h, Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold pr
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, mul_div_assoc]
  congr 1
  split_ifs <;> simp

/-! ### 3. The factor of one signature -/

theorem con_le_iff {l x : Fin 16} {u : Fin 4 → ℕ} (hu : ∀ d, u d ≤ c d) (t : G c) :
    con c l x u ≤ t ↔ ∀ d, (inSibBlock d l x → c d < (t d).val) ∧
      (¬ inSibBlock d l x → inSameSubtree d l x → u d + 1 ≤ (t d).val) := by
  rw [Pi.le_def]
  refine forall_congr' fun d => ?_
  have := hu d
  have := (t d).isLt
  unfold con
  split_ifs with h1 h2
  · simp only [Fin.le_def, Fin.val_last, h1, true_imp_iff, not_true_eq_false, false_imp_iff, and_true]
    omega
  · simp only [Fin.le_def, h1, h2, true_imp_iff, not_false_eq_true, false_imp_iff, true_and]
    omega
  · simp [h1, h2]

theorem pr_self (hcap : ∀ x d, word x d ≤ c d) (l : Fin 16) (t : G c) : pr word l l t = mass word t := by
  unfold pr mass
  simp only [con_le_iff (hcap _), not_sib_self, inSameSubtree, false_imp_iff, not_false_eq_true,
    true_imp_iff, true_and]

theorem pr_sib (hcap : ∀ x d, word x d ≤ c d) {d : Fin 4} {l x : Fin 16} (hx : inSibBlock d l x)
    (t : G c) : pr word l x t = pd word d t := by
  unfold pd
  split_ifs with h
  · unfold pr
    rw [Finset.filter_eq_empty_iff.mpr, Finset.card_empty, Nat.cast_zero, zero_div]
    intro y _ hy
    have := (((con_le_iff (hcap y) t).mp hy) d).1 hx
    omega
  · unfold pr mass
    refine congrArg (fun n : ℕ => (n : ℚ) / Fintype.card R)
      (congrArg Finset.card (Finset.filter_congr fun y _ => ?_))
    simp only [con_le_iff (hcap y), sib_iff d _ l x hx, same_iff d _ l x hx]
    refine forall_congr' fun j => ?_
    have := hcap y j
    unfold up
    rcases lt_trichotomy j d with hj | hj | hj
    · simp [hj, hj.ne, not_le.mpr hj]
    · subst hj; simp; omega
    · simp [hj.ne', hj.le, not_lt.mpr hj.le, this]

theorem pr_sum (hcap : ∀ x d, word x d ≤ c d) (l : Fin 16) (L : Finset (Fin 16)) (hl : l ∉ L) (t : G c) :
    ∑ x ∈ L, pr word l x t =
      ∑ d, ((L.filter fun x => inSibBlock d l x).card : ℚ) * pd word d t := by
  have h : ∀ x ∈ L, pr word l x t = ∑ d, if inSibBlock d l x then pd word d t else 0 := fun x hx => by
    obtain ⟨d, hd⟩ := sib_exists l x fun h => hl (h ▸ hx)
    simp only [pr_sib hcap hd, sib_iff d _ l x hd, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_congr rfl h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- Average of `pr` over a set of leaves that avoids the target leaf. -/
theorem pr_avg (hcap : ∀ x d, word x d ≤ c d) (l : Fin 16) (L : Finset (Fin 16)) (hl : l ∉ L) (t : G c) :
    (∑ x ∈ L, pr word l x t) / (L.card : ℚ) =
      (∑ d, ((L.filter fun x => inSibBlock d l x).card : ℚ) * pd word d t) / (L.card : ℚ) := by
  rw [pr_sum hcap l L hl]

/-! ### 4. Random positions -/

/-- Position `r i` independent and uniform on `A i`, ranks uniform. -/
theorem cell_gen [DecidableEq M] (g ν : G c → ℚ) (hν : ∀ s, g s = ∑ t, if s ≤ t then ν t else 0)
    (l : Fin 16) (A : M → Finset (Fin 16)) (F : Finset (Fin 4)) :
    (∑ r ∈ Fintype.piFinset A, ∑ w : M → R, g (tot word c l r w F)) /
        ((∏ i, ((A i).card : ℚ)) * (Fintype.card R : ℚ) ^ Fintype.card M) =
      ∑ t, ν t * (if fcon c F ≤ t then 1 else 0) *
        ∏ i, (∑ x ∈ A i, pr word l x t) / ((A i).card : ℚ) := by
  rw [mul_comm, ← div_div, Finset.sum_div, Finset.sum_congr rfl fun r _ => cell_eq g ν hν l r F,
    Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.mul_sum, Finset.prod_div_distrib, Finset.prod_univ_sum, mul_div_assoc]

/-- The right side of `cell_avg`: `v` signatures at `l`, `b` at a leaf in block `d`, `o` elsewhere. -/
def cellVal (word : R → Fin 4 → ℕ) (ν : G c → ℚ) (F : Finset (Fin 4)) (d : Fin 4) (v b o : ℕ) : ℚ :=
  ∑ t, ν t * (if fcon c F ≤ t then 1 else 0) * (mass word t ^ v * pd word d t ^ b *
    ((∑ j : Fin 4, ((2 : ℚ) ^ (3 - j.val) - if j = d then 1 else 0) * pd word j t) / 14) ^ o)

/-- The right side of `cell_avg'`: `v` signatures at `l`, `o` elsewhere. -/
def cellVal' (word : R → Fin 4 → ℕ) (ν : G c → ℚ) (F : Finset (Fin 4)) (v o : ℕ) : ℚ :=
  ∑ t, ν t * (if fcon c F ≤ t then 1 else 0) * (mass word t ^ v *
    ((∑ j : Fin 4, (2 : ℚ) ^ (3 - j.val) * pd word j t) / 15) ^ o)

/-- Positions with exactly `V` at `l` and exactly `B` at `l'`. -/
def pat [DecidableEq M] (l l' : Fin 16) (V B : Finset M) : Finset (M → Fin 16) :=
  Finset.univ.filter fun r => ∀ i, (r i = l ↔ i ∈ V) ∧ (r i = l' ↔ i ∈ B)

/-- Positions with exactly `V` at `l`. -/
def pat' [DecidableEq M] (l : Fin 16) (V : Finset M) : Finset (M → Fin 16) :=
  Finset.univ.filter fun r => ∀ i, r i = l ↔ i ∈ V

theorem prod_three [DecidableEq M] {V B : Finset M} (hVB : Disjoint V B) (a b o : ℚ) :
    ∏ i, (if i ∈ V then a else if i ∈ B then b else o) =
      a ^ V.card * b ^ B.card * o ^ ((V ∪ B)ᶜ).card := by
  rw [← Finset.prod_mul_prod_compl (V ∪ B), Finset.prod_union hVB]
  congr 1
  · congr 1
    · exact Finset.prod_eq_pow_card fun i hi => if_pos hi
    · exact Finset.prod_eq_pow_card fun i hi => by
        rw [if_neg (Finset.disjoint_right.mp hVB hi), if_pos hi]
  · exact Finset.prod_eq_pow_card fun i hi => by
      simp only [Finset.mem_compl, Finset.mem_union, not_or] at hi
      rw [if_neg hi.1, if_neg hi.2]

theorem pat_eq [DecidableEq M] {l l' : Fin 16} (hl : l' ≠ l) {V B : Finset M} (hVB : Disjoint V B) :
    pat l l' V B = Fintype.piFinset fun i => if i ∈ V then {l} else if i ∈ B then {l'}
      else Finset.univ.filter fun x => x ≠ l ∧ x ≠ l' := by
  ext r
  simp only [pat, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  by_cases hV : i ∈ V
  · have hB := Finset.disjoint_left.mp hVB hV
    simp only [hV, hB, iff_true, iff_false, if_true, Finset.mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, fun h' => hl (h'.symm.trans h)⟩⟩
  · by_cases hB : i ∈ B
    · simp only [hV, hB, iff_true, iff_false, if_true, if_false, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨fun h' => hl (h.symm.trans h'), h⟩⟩
    · simp [hV, hB]

theorem pat'_eq [DecidableEq M] (l : Fin 16) (V : Finset M) :
    pat' l V = Fintype.piFinset fun i => if i ∈ V then {l} else if i ∈ (∅ : Finset M) then ∅
      else Finset.univ.filter fun x => x ≠ l := by
  ext r
  simp only [pat', Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  by_cases hV : i ∈ V <;> simp [hV]

/-- Number of positions in the pattern. -/
theorem card_pat [DecidableEq M] {l l' : Fin 16} (hl : l' ≠ l) {V B : Finset M} (hVB : Disjoint V B) :
    ((pat l l' V B).card : ℚ) = 14 ^ ((V ∪ B)ᶜ).card := by
  have h := prod_three hVB 1 1 14
  rw [one_pow, one_pow, one_mul, one_mul] at h
  rw [pat_eq hl hVB, Fintype.card_piFinset, Nat.cast_prod, ← h]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs
  · simp
  · simp
  · rw [card_ne' l l' hl]; norm_num

theorem card_pat' [DecidableEq M] (l : Fin 16) (V : Finset M) :
    ((pat' l V).card : ℚ) = 15 ^ (Vᶜ).card := by
  have h := prod_three (Finset.disjoint_empty_right V) 1 1 15
  rw [one_pow, one_pow, one_mul, one_mul, Finset.union_empty] at h
  rw [pat'_eq, Fintype.card_piFinset, Nat.cast_prod, ← h]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs with h1 h2
  · simp
  · simp at h2
  · rw [card_ne l]; norm_num

/-- **Cell average.** `V` at `l`, `B` at `l'` in block `d`, the others uniform on the other 14 leaves. -/
theorem cell_avg [DecidableEq M] (hcap : ∀ x d, word x d ≤ c d) (g ν : G c → ℚ)
    (hν : ∀ s, g s = ∑ t, if s ≤ t then ν t else 0) {d : Fin 4} {l l' : Fin 16} (hd : inSibBlock d l l')
    {V B : Finset M} (hVB : Disjoint V B) (F : Finset (Fin 4)) :
    (∑ r ∈ pat l l' V B, ∑ w : M → R, g (tot word c l r w F)) /
        (14 ^ ((V ∪ B)ᶜ).card * (Fintype.card R : ℚ) ^ Fintype.card M) =
      cellVal word ν F d V.card B.card ((V ∪ B)ᶜ).card := by
  have hl : l' ≠ l := fun h => not_sib_self d l (h ▸ hd)
  rw [← card_pat hl hVB, pat_eq hl hVB, Fintype.card_piFinset, Nat.cast_prod, cell_gen g ν hν, cellVal]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← prod_three hVB]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs
  · simp [pr_self hcap]
  · simp [pr_sib hcap hd]
  · rw [pr_sum hcap l _ (by simp), card_ne' l l' hl]
    norm_num only
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := card_sib' j l l' hl
    simp only [sib_iff d j l l' hd] at h
    have h' := congrArg (Nat.cast (R := ℚ)) h
    push_cast at h'
    rw [← h', add_sub_cancel_right]

/-- **Cell average without a second leaf.** `V` at `l`, the others uniform on the other 15 leaves. -/
theorem cell_avg' [DecidableEq M] (hcap : ∀ x d, word x d ≤ c d) (g ν : G c → ℚ)
    (hν : ∀ s, g s = ∑ t, if s ≤ t then ν t else 0) (l : Fin 16) (V : Finset M) (F : Finset (Fin 4)) :
    (∑ r ∈ pat' l V, ∑ w : M → R, g (tot word c l r w F)) /
        (15 ^ (Vᶜ).card * (Fintype.card R : ℚ) ^ Fintype.card M) =
      cellVal' word ν F V.card (Vᶜ).card := by
  rw [← card_pat' l V, pat'_eq, Fintype.card_piFinset, Nat.cast_prod, cell_gen g ν hν, cellVal']
  refine Finset.sum_congr rfl fun t _ => ?_
  have h := prod_three (Finset.disjoint_empty_right V) (mass word t) 1
    ((∑ j : Fin 4, (2 : ℚ) ^ (3 - j.val) * pd word j t) / 15)
  rw [one_pow, mul_one, Finset.union_empty] at h
  rw [← h]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs with h1 h2
  · simp [pr_self hcap]
  · simp at h2
  · rw [pr_sum hcap l _ (by simp), card_ne l]
    simp only [card_sib]
    norm_num

/-! ### 5. Powers of the covered mass -/

theorem sum_rpow_le (hcap : ∀ x d, word x d ≤ c d) (g : G c → ℚ) (e : ℝ)
    (hg : ∀ t, (mass word t : ℝ) ^ e ≤ (g t : ℝ)) [DecidableEq M] (l : Fin 16) (P : Finset (M → Fin 16))
    (F : Finset (Fin 4)) {D q : ℚ} (hD : 0 ≤ D)
    (h : (∑ r ∈ P, ∑ w : M → R, g (tot word c l r w F)) / D = q) :
    (∑ r ∈ P, ∑ w : M → R, (T word l r w F : ℝ) ^ e) / (D : ℝ) ≤ (q : ℝ) := by
  rw [← h]
  push_cast
  refine div_le_div_of_nonneg_right ?_ (by exact_mod_cast hD)
  exact Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun w _ => by rw [T_eq hcap]; exact hg _

theorem cell_bound [DecidableEq M] (hcap : ∀ x d, word x d ≤ c d) (g ν : G c → ℚ)
    (hν : ∀ s, g s = ∑ t, if s ≤ t then ν t else 0) (e : ℝ)
    (hg : ∀ t, (mass word t : ℝ) ^ e ≤ (g t : ℝ)) {d : Fin 4} {l l' : Fin 16} (hd : inSibBlock d l l')
    {V B : Finset M} (hVB : Disjoint V B) (F : Finset (Fin 4)) :
    (∑ r ∈ pat l l' V B, ∑ w : M → R, (T word l r w F : ℝ) ^ e) /
        (14 ^ ((V ∪ B)ᶜ).card * (Fintype.card R : ℝ) ^ Fintype.card M) ≤
      (cellVal word ν F d V.card B.card ((V ∪ B)ᶜ).card : ℝ) := by
  have h := sum_rpow_le hcap g e hg l _ F (by positivity) (cell_avg hcap g ν hν hd hVB F)
  push_cast at h
  exact h

theorem cell_bound' [DecidableEq M] (hcap : ∀ x d, word x d ≤ c d) (g ν : G c → ℚ)
    (hν : ∀ s, g s = ∑ t, if s ≤ t then ν t else 0) (e : ℝ)
    (hg : ∀ t, (mass word t : ℝ) ^ e ≤ (g t : ℝ)) (l : Fin 16) (V : Finset M) (F : Finset (Fin 4)) :
    (∑ r ∈ pat' l V, ∑ w : M → R, (T word l r w F : ℝ) ^ e) /
        (15 ^ (Vᶜ).card * (Fintype.card R : ℝ) ^ Fintype.card M) ≤
      (cellVal' word ν F V.card (Vᶜ).card : ℝ) := by
  have h := sum_rpow_le hcap g e hg l _ F (by positivity) (cell_avg' hcap g ν hν l V F)
  push_cast at h
  exact h

end ShrincsGolfCandidate.M167_2832.FracCell
