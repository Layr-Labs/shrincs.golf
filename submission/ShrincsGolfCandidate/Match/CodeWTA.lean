import ShrincsGolfCandidate.S2795.PathStep
import ShrincsGolfCandidate.S2795.PathStart
/-! # Weighted middle code: model, one round, scores (`CodeWTA.lean`). Only what depends on the code; the rest is used from `S2795`. -/
namespace PW
end PW
namespace PWS
end PWS
namespace PWL
end PWL
namespace PWD
end PWD
namespace PWT
end PWT
namespace PWE
end PWE
namespace PWX
end PWX
namespace PWF
end PWF
namespace PWP
end PWP
namespace PWV
end PWV
namespace PWK
end PWK
namespace PWG
end PWG
namespace PWZ
end PWZ
namespace PDW
end PDW
/-! ### `S2795/PairModel.lean` -/
section
/-!
# One target path in the 512-owner few-time layer: one middle round (`Model.lean`)

`q` signatures (index type `I`). An owner is the last three leaves (octal digits, oldest first). In a middle round every
signature draws a uniform leaf in `Fin 8` and a uniform word of the code `(8,8,6)/9` (255 words).
-/

namespace PWS
open P512S hiding Bd G_eq LawOK LawOK.mono LawOK.take ScOK TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le WL WL_eq Wd base_ok card_wd count covZ cov_tau dig dig_le frZ frZ_le_one frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc gG gt_eq instNonemptyWd instTape law8 lawC_spec law_ok load mom mom_split mom_succ okS own_leaf own_sum pb_eq pbn pre pre_nonneg round_law rounds_ok run_sound sT_le scQ scQ_ok scr step_ok sum_ind tau tau_cap tau_le tw two_moments wgt zN zN_eq zp_eq

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm umean_split_finset umean_restrict_finset funProdEquiv)
open Finset

/-- The weighted middle words by rank (255 entries, S=2759 optimized). -/
def WL : List (ℕ × ℕ × ℕ) := [(0, 3, 6), (0, 3, 6), (0, 3, 6), (0, 3, 6), (0, 3, 6), (0, 4, 5), (0, 4, 5), (0, 4, 5), (0, 4, 5), (0, 4, 5), (0, 5, 4), (0, 5, 4), (0, 5, 4), (0, 5, 4), (0, 5, 4), (0, 6, 3), (0, 6, 3), (0, 6, 3), (0, 6, 3), (0, 6, 3), (0, 7, 2), (0, 7, 2), (0, 7, 2), (0, 7, 2), (0, 7, 2), (0, 7, 2), (0, 8, 1), (0, 8, 1), (0, 8, 1), (0, 8, 1), (0, 8, 1), (0, 8, 1), (0, 8, 1), (0, 8, 1), (1, 2, 6), (1, 2, 6), (1, 2, 6), (1, 2, 6), (1, 2, 6), (1, 2, 6), (1, 2, 6), (1, 3, 5), (1, 3, 5), (1, 3, 5), (1, 3, 5), (1, 3, 5), (1, 4, 4), (1, 4, 4), (1, 4, 4), (1, 4, 4), (1, 4, 4), (1, 5, 3), (1, 5, 3), (1, 5, 3), (1, 5, 3), (1, 5, 3), (1, 6, 2), (1, 6, 2), (1, 6, 2), (1, 6, 2), (1, 6, 2), (1, 7, 1), (1, 7, 1), (1, 7, 1), (1, 7, 1), (1, 7, 1), (1, 7, 1), (1, 7, 1), (1, 8, 0), (1, 8, 0), (1, 8, 0), (1, 8, 0), (1, 8, 0), (1, 8, 0), (1, 8, 0), (1, 8, 0), (1, 8, 0), (2, 1, 6), (2, 1, 6), (2, 1, 6), (2, 1, 6), (2, 1, 6), (2, 1, 6), (2, 1, 6), (2, 2, 5), (2, 2, 5), (2, 2, 5), (2, 2, 5), (2, 2, 5), (2, 2, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 4, 3), (2, 4, 3), (2, 4, 3), (2, 4, 3), (2, 5, 2), (2, 5, 2), (2, 5, 2), (2, 5, 2), (2, 5, 2), (2, 6, 1), (2, 6, 1), (2, 6, 1), (2, 6, 1), (2, 6, 1), (2, 7, 0), (2, 7, 0), (2, 7, 0), (2, 7, 0), (2, 7, 0), (2, 7, 0), (2, 7, 0), (3, 0, 6), (3, 0, 6), (3, 0, 6), (3, 0, 6), (3, 0, 6), (3, 0, 6), (3, 1, 5), (3, 1, 5), (3, 1, 5), (3, 1, 5), (3, 1, 5), (3, 1, 5), (3, 2, 4), (3, 2, 4), (3, 2, 4), (3, 2, 4), (3, 3, 3), (3, 3, 3), (3, 3, 3), (3, 3, 3), (3, 4, 2), (3, 4, 2), (3, 4, 2), (3, 4, 2), (3, 5, 1), (3, 5, 1), (3, 5, 1), (3, 5, 1), (3, 5, 1), (3, 6, 0), (3, 6, 0), (3, 6, 0), (3, 6, 0), (3, 6, 0), (3, 6, 0), (4, 0, 5), (4, 0, 5), (4, 0, 5), (4, 0, 5), (4, 0, 5), (4, 0, 5), (4, 1, 4), (4, 1, 4), (4, 1, 4), (4, 1, 4), (4, 1, 4), (4, 2, 3), (4, 2, 3), (4, 2, 3), (4, 2, 3), (4, 3, 2), (4, 3, 2), (4, 3, 2), (4, 3, 2), (4, 4, 1), (4, 4, 1), (4, 4, 1), (4, 4, 1), (4, 5, 0), (4, 5, 0), (4, 5, 0), (4, 5, 0), (4, 5, 0), (5, 0, 4), (5, 0, 4), (5, 0, 4), (5, 0, 4), (5, 0, 4), (5, 1, 3), (5, 1, 3), (5, 1, 3), (5, 1, 3), (5, 1, 3), (5, 2, 2), (5, 2, 2), (5, 2, 2), (5, 2, 2), (5, 2, 2), (5, 3, 1), (5, 3, 1), (5, 3, 1), (5, 3, 1), (5, 4, 0), (5, 4, 0), (5, 4, 0), (5, 4, 0), (5, 4, 0), (6, 0, 3), (6, 0, 3), (6, 0, 3), (6, 0, 3), (6, 0, 3), (6, 0, 3), (6, 1, 2), (6, 1, 2), (6, 1, 2), (6, 1, 2), (6, 1, 2), (6, 2, 1), (6, 2, 1), (6, 2, 1), (6, 2, 1), (6, 2, 1), (6, 3, 0), (6, 3, 0), (6, 3, 0), (6, 3, 0), (6, 3, 0), (7, 0, 2), (7, 0, 2), (7, 0, 2), (7, 0, 2), (7, 0, 2), (7, 0, 2), (7, 1, 1), (7, 1, 1), (7, 1, 1), (7, 1, 1), (7, 1, 1), (7, 1, 1), (7, 2, 0), (7, 2, 0), (7, 2, 0), (7, 2, 0), (7, 2, 0), (7, 2, 0), (8, 0, 1), (8, 0, 1), (8, 0, 1), (8, 0, 1), (8, 0, 1), (8, 0, 1), (8, 0, 1), (8, 1, 0), (8, 1, 0), (8, 1, 0), (8, 1, 0), (8, 1, 0), (8, 1, 0), (8, 1, 0)]
/-- Rank of a word. -/
abbrev Wd := Fin 255
/-- Digit `j` of a word. -/
def dig (w : Wd) : Fin 3 → ℕ := ![(WL.getD w.val (0, 0, 0)).1, (WL.getD w.val (0, 0, 0)).2.1, (WL.getD w.val (0, 0, 0)).2.2]

theorem card_wd : Fintype.card Wd = 255 := Fintype.card_fin _
instance : Nonempty Wd := Fintype.card_pos_iff.mp (by rw [card_wd]; norm_num)

section
attribute [local instance 10] Classical.propDecidable

/-- The signatures `M` with the target's owner, inside the target's group `Z`, cover the target (leaf `l`, word `w`). -/
def covZ {Z : Type} (M : Finset Z) (l : Leaf) (r : Z → Leaf) (v : M → Wd) (w : Wd) : Prop :=
  (∀ j : Fin 3, (∃ i : M, agree j l (r i) ∧ (¬ agree (j + 1) l (r i) ∨ dig w j ≤ dig (v i) j)) ∨
      ∀ x : Leaf, agree j l x → ¬ agree (j + 1) l x → ∃ i, r i = x) ∧
    (M.Nonempty ∨ ∃ i, r i = l)

/-- Covered fraction of the 255 target words. -/
noncomputable def frZ {Z : Type} (M : Finset Z) (l : Leaf) (r : Z → Leaf) (v : M → Wd) : ℚ :=
  umean Wd fun w => if covZ M l r v w then 1 else 0

theorem frZ_nonneg {Z : Type} (M : Finset Z) (l : Leaf) (r : Z → Leaf) (v : M → Wd) : 0 ≤ frZ M l r v :=
  umean_nonneg fun _ => by split_ifs <;> norm_num
theorem frZ_le_one {Z : Type} (M : Finset Z) (l : Leaf) (r : Z → Leaf) (v : M → Wd) : frZ M l r v ≤ 1 :=
  (umean_mono fun _ => by split_ifs <;> norm_num).trans_eq (umean_const Wd 1)

variable {I : Type} [Fintype I] [DecidableEq I]

/-! ### Classes of signatures for one target -/

/-- Covered fraction of one middle round at the target leaf `l`. -/
noncomputable def frc (p : I → Owner) (t : Owner) (l : Leaf) (r : I → Leaf) (v : I → Wd) : ℚ :=
  frZ (ownM p t) l (fun i => r i.val) fun i => v i.val.val

/-! ### Hits -/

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

end
end PWS
end

/-! ### `S2795/PairStep.lean` -/
section
/-!
# One middle round for both moments, and the induction over the rounds (`Step.lean`)

The integer score only chooses the class (light or heavy), so the moment `E[f ^ m; score]` of a path is a linear recursion
in the state. Scores at or above `J` share slot `J`. A round with owner load 8 or more counts as covered, with score 0.
-/

namespace PWS
open P512S hiding Bd G_eq LawOK LawOK.mono LawOK.take ScOK TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le WL WL_eq Wd base_ok card_wd count covZ cov_tau dig dig_le frZ frZ_le_one frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc gG gt_eq instNonemptyWd instTape law8 lawC_spec law_ok load mom mom_split mom_succ okS own_leaf own_sum pb_eq pbn pre pre_nonneg round_law rounds_ok run_sound sT_le scQ scQ_ok scr step_ok sum_ind tau tau_cap tau_le tw two_moments wgt zN zN_eq zp_eq

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm funProdEquiv)
open Finset

section
attribute [local instance 10] Classical.propDecidable

/-- Leaves and words of one signature in `k` middle rounds. -/
abbrev Tape : ℕ → Type
  | 0 => Unit
  | k + 1 => (Leaf × Wd) × Tape k
noncomputable instance instTape : ∀ k, Fintype (Tape k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 => @instFintypeProd _ _ inferInstance (instTape k)

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Product of the covered fractions of `k` middle rounds. -/
noncomputable def pre : (k : ℕ) → (I → Owner) → Owner → Pth k → (I → Tape k) → ℚ
  | 0, _, _, _, _ => 1
  | k + 1, p, t, l, h => frc p t l.1 (fun i => (h i).1.1) (fun i => (h i).1.2) *
      pre k (fun i => shift (p i) (h i).1.1) (shift t l.1) l.2 fun i => (h i).2

theorem pre_nonneg : ∀ (k : ℕ) (p : I → Owner) (t : Owner) (l : Pth k) (h : I → Tape k), 0 ≤ pre k p t l h
  | 0, _, _, _, _ => zero_le_one
  | k + 1, _, _, _, _ => mul_nonneg (frZ_nonneg _ _ _ _) (pre_nonneg k _ _ _ _)

/-- Owner load after `k` middle rounds. -/
noncomputable def load : (k : ℕ) → (I → Owner) → Owner → Pth k → (I → Tape k) → ℕ
  | 0, p, t, _, _ => (clA p t).card
  | k + 1, p, t, l, h => load k (fun i => shift (p i) (h i).1.1) (shift t l.1) l.2 fun i => (h i).2

/-- Score of `k` middle rounds and of the last round (`ls`, by its owner load). -/
noncomputable def scr (sc : ℚ → ℕ) (ls : ℕ → ℕ) : (k : ℕ) → (I → Owner) → Owner → Pth k → (I → Tape k) → ℕ
  | 0, p, t, _, _ => ls (clA p t).card
  | k + 1, p, t, l, h => sc8 sc (clA p t).card (frc p t l.1 (fun i => (h i).1.1) fun i => (h i).1.2) +
      scr sc ls k (fun i => shift (p i) (h i).1.1) (shift t l.1) l.2 fun i => (h i).2

/-- Moment `m` of the path's coverage over the signatures whose score satisfies `P`. `L a` is the last round's moment at
    owner load `a`. -/
noncomputable def mom (sc : ℚ → ℕ) (ls : ℕ → ℕ) (L : ℕ → ℚ) (m k : ℕ) (p : I → Owner) (t : Owner) (l : Pth k)
    (P : ℕ → Prop) : ℚ :=
  umean (I → Tape k) fun h => if P (scr sc ls k p t l h) then pre k p t l h ^ m * L (load k p t l h) else 0

variable {sc : ℚ → ℕ} {ls : ℕ → ℕ} {L : ℕ → ℚ} {m : ℕ}

theorem mom_succ (k : ℕ) (p : I → Owner) (t : Owner) (l : Pth (k + 1)) (P : ℕ → Prop) :
    mom sc ls L m (k + 1) p t l P = umean (I → Leaf) fun r => umean (I → Wd) fun v =>
      frc p t l.1 r v ^ m * mom sc ls L m k (fun i => shift (p i) (r i)) (shift t l.1) l.2
        fun n => P (sc8 sc (clA p t).card (frc p t l.1 r v) + n) := by
  have h := umean_tape (I := I) (A := Leaf) (B := Wd) (C := Tape k) fun r v c =>
    if P (sc8 sc (clA p t).card (frc p t l.1 r v) + scr sc ls k (fun i => shift (p i) (r i)) (shift t l.1) l.2 c) then
      (frc p t l.1 r v * pre k (fun i => shift (p i) (r i)) (shift t l.1) l.2 c) ^ m *
        L (load k (fun i => shift (p i) (r i)) (shift t l.1) l.2 c) else 0
  refine Eq.trans h ?_
  refine umean_congr fun r => umean_congr fun v => ?_
  unfold mom
  rw [← umean_mul_left]
  refine umean_congr fun c => ?_
  split_ifs
  · rw [mul_pow, mul_assoc]
  · rw [mul_zero]

/-- **Local law** of one round: mean of `f ^ m` over `x` hits at the target leaf and score `e`, for a group `Z` of
    signatures with owner class `M`. -/
noncomputable def wgt (sc : ℚ → ℕ) (m : ℕ) {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : Leaf) (x e : ℕ) : ℚ :=
  umean (Z → Leaf) fun r => umean (M → Wd) fun v =>
    if (univ.filter fun i => r i = l).card = x ∧ sc (frZ M l r v) = e then frZ M l r v ^ m else 0

/-- `w s a x e` bounds the local law, scaled by `2 ^ (3 s + 24)`, for owner loads `a < 8`. -/
def LawOK (sc : ℚ → ℕ) (m q : ℕ) (w : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ s a x e, s ≤ q → a ≤ s → a < 8 → x ≤ s → ∀ {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : Leaf),
    Fintype.card Z = s → M.card = a → wgt sc m M l x e * 2 ^ (3 * s + 24) ≤ w s a x e

/-- `U` bounds the moment `m` of `k` middle rounds in every state and score class below `n`, at scale `2 ^ E`. -/
def Bd (I : Type) [Fintype I] [DecidableEq I] (sc : ℚ → ℕ) (ls : ℕ → ℕ) (L : ℕ → ℚ) (m J n E k : ℕ)
    (U : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (p : I → Owner) (t : Owner) (l : Pth k), ∀ i < n, mom sc ls L m k p t l (fun z => min z J = i) * 2 ^ E ≤
    U (min (clA p t).card 8) ((clG p t).card - min (clA p t).card 8) ((clL p t).card - (clG p t).card) i

theorem frZ_pow_le_one {Z : Type} (M : Finset Z) (l : Leaf) (r : Z → Leaf) (v : M → Wd) : frZ M l r v ^ m ≤ 1 :=
  pow_le_one₀ (frZ_nonneg M l r v) (frZ_le_one M l r v)

/-- The local law with owner load 8 or more counted as covered. -/
theorem law8 {q : ℕ} {w : ℕ → ℕ → ℕ → ℕ → ℕ} (hw : LawOK sc m q w) (h8 : Row8 q w) {Z : Type} [Fintype Z]
    [DecidableEq Z] (M : Finset Z) (l : Leaf) {s x : ℕ} (e : ℕ) (hs : Fintype.card Z = s) (hq : s ≤ q) (hx : x ≤ s) :
    (umean (Z → Leaf) fun r => umean (M → Wd) fun v =>
      if (univ.filter fun i => r i = l).card = x ∧ sc8 sc M.card (frZ M l r v) = e then
        (if 8 ≤ M.card then 1 else frZ M l r v ^ m) else 0) * 2 ^ (3 * s + 24) ≤ w s (min M.card 8) x e := by
  have hM : M.card ≤ s := hs ▸ card_le_univ M
  by_cases ha : 8 ≤ M.card
  · simp only [sc8, ha, if_true, min_eq_right ha, umean_const]
    by_cases he : e = 0
    · subst he
      simp only [and_true]
      have h := hits (α := Z) l fun n => if n = x then (1 : ℚ) else 0
      rw [hs] at h
      rw [h]
      simp only [mul_ite, mul_one, mul_zero]
      rw [sum_ite_eq' (range (s + 1)) x, if_pos (mem_range.mpr (by omega))]
      have h1 : ((bw s x * 2 ^ 24 : ℕ) : ℚ) ≤ w s 8 x 0 := by exact_mod_cast h8 s x hq (by omega) hx
      refine le_trans (le_of_eq ?_) h1
      have h2 : (2 : ℚ) ^ (3 * s + 24) = 8 ^ s * 2 ^ 24 := by rw [pow_add, pow_mul]; norm_num
      rw [h2]; unfold bw; push_cast; field_simp; norm_num
    · have : ∀ r : Z → Leaf, (if (univ.filter fun i => r i = l).card = x ∧ 0 = e then (1 : ℚ) else 0) = 0 := fun r =>
        if_neg fun h => he h.2.symm
      simp_rw [this]
      rw [umean_const, zero_mul]; positivity
  · have hlt : M.card < 8 := by omega
    simp only [sc8, ha, if_false, min_eq_left hlt.le]
    exact hw s M.card x e hq hM hlt hx M l hs rfl

/-- **One middle round**: the recursion bounds the moment of the next state, for each score class. -/
theorem step_ok {J n D E q k : ℕ} {w U : ℕ → ℕ → ℕ → ℕ → ℕ} (hI : Fintype.card I = q) (_hn : n = J ∨ n = J + 1)
    (hL : ∀ a, 0 ≤ L a) (hw : LawOK sc m q w) (h8 : Row8 q w)
    (hD : ∀ s c x e, s ≤ q → c ≤ s → c ≤ 8 → x ≤ s → D < e → w s c x e = 0)
    (hU : Bd I sc ls L m J n E k U) :
    Bd I sc ls L m J n E (k + 1) fun c b h i => cdv (stp J n D q w U c b h i) (3 * q + 24) := by
  intro p t l i hi
  set a := (clA p t).card with ha
  set s := (clG p t).card with hs
  set u := (clL p t).card with hu
  have has : a ≤ s := card_le_card (clA_sub p t)
  have hsu : s ≤ u := card_le_card (clG_sub p t)
  have huq : u ≤ q := hI ▸ card_le_univ _
  refine le_trans ?_ (le_cdv _ _)
  rw [mom_succ, ← umean_mul_right]
  -- bound by the next state
  have key : ∀ (r : I → Leaf) (v : I → Wd),
      frc p t l.1 r v ^ m * mom sc ls L m k (fun i => shift (p i) (r i)) (shift t l.1) l.2
        (fun z => min (sc8 sc a (frc p t l.1 r v) + z) J = i) * 2 ^ E ≤
      (if 8 ≤ (ownM p t).card then 1 else frZ (ownM p t) l.1 (fun i => r i.val) (fun i => v i.val.val) ^ m) *
        (phi J n U i (sc8 sc (ownM p t).card (frZ (ownM p t) l.1 (fun i => r i.val) fun i => v i.val.val))
          (univ.filter fun i : clG p t => r i.val = l.1).card
          ((clL p t).filter fun i => i ∉ clG p t ∧ r i = l.1).card (univ.filter fun i => i ∉ clL p t ∧ r i = l.1).card : ℕ) := by
    intro r v
    rw [card_ownM, ← ha]
    change frc p t l.1 r v ^ m * _ * _ ≤ (if 8 ≤ a then 1 else frc p t l.1 r v ^ m) * _
    change _ ≤ _ * ((phi J n U i (sc8 sc a (frc p t l.1 r v)) _ _ _ : ℕ) : ℚ)
    generalize sc8 sc a (frc p t l.1 r v) = e
    have hf0 : 0 ≤ frc p t l.1 r v := frZ_nonneg _ _ _ _
    have hf1 : frc p t l.1 r v ^ m ≤ 1 := frZ_pow_le_one _ _ _ _
    obtain ⟨n1, n2, n3⟩ := next_state p t l.1 r
    rw [mul_assoc]
    refine mul_le_mul (by split_ifs; exacts [hf1, le_rfl]) ?_ ?_ (by split_ifs; exacts [zero_le_one, pow_nonneg hf0 m])
    · -- split of the score class
      have hs1 : mom sc ls L m k (fun i => shift (p i) (r i)) (shift t l.1) l.2 (fun z => min (e + z) J = i) ≤
          ∑ i' ∈ range n, if min (i' + e) J = i then
            mom sc ls L m k (fun i => shift (p i) (r i)) (shift t l.1) l.2 (fun z => min z J = i') else 0 := by
        have : ∀ i', (if min (i' + e) J = i then
            mom sc ls L m k (fun i => shift (p i) (r i)) (shift t l.1) l.2 (fun z => min z J = i') else 0) =
            umean (I → Tape k) fun h => if min (i' + e) J = i ∧ min (scr sc ls k (fun i => shift (p i) (r i)) (shift t l.1) l.2 h) J = i' then
              pre k (fun i => shift (p i) (r i)) (shift t l.1) l.2 h ^ m *
                L (load k (fun i => shift (p i) (r i)) (shift t l.1) l.2 h) else 0 := fun i' => by
          by_cases hc : min (i' + e) J = i
          · simp only [hc, if_true, true_and]; exact umean_congr fun h => by congr
          · simp only [hc, if_false, false_and]; simp [umean]
        simp_rw [this]
        rw [← umean_sum]
        refine umean_mono fun h => ?_
        generalize scr sc ls k (fun i => shift (p i) (r i)) (shift t l.1) l.2 h = z
        have hT : 0 ≤ pre k (fun i => shift (p i) (r i)) (shift t l.1) l.2 h ^ m *
                L (load k (fun i => shift (p i) (r i)) (shift t l.1) l.2 h) := by
          exact mul_nonneg (pow_nonneg (pre_nonneg _ _ _ _ _) m) (hL _)
        generalize pre k (fun i => shift (p i) (r i)) (shift t l.1) l.2 h ^ m *
                L (load k (fun i => shift (p i) (r i)) (shift t l.1) l.2 h) = T at hT
        by_cases hc : min (e + z) J = i
        · rw [if_pos hc]
          refine le_trans (le_of_eq ?_) (single_le_sum (f := fun i' => if min (i' + e) J = i ∧ min z J = i' then T else 0)
            (fun i' _ => by split_ifs; exacts [hT, le_rfl]) (mem_range.mpr (show min z J < n by omega)))
          exact (if_pos ⟨by omega, rfl⟩).symm
        · rw [if_neg hc]; exact sum_nonneg fun i' _ => by split_ifs; exacts [hT, le_rfl]
      refine (mul_le_mul_of_nonneg_right hs1 (by positivity)).trans ?_
      unfold phi
      push_cast
      rw [sum_mul]
      refine sum_le_sum fun i' hi' => ?_
      split_ifs
      · have h := hU (fun i => shift (p i) (r i)) (shift t l.1) l.2 i' (mem_range.mp hi')
        rw [n1, n2, n3, Nat.add_sub_cancel_left] at h
        exact h
      · rw [zero_mul]
    · refine mul_nonneg (umean_nonneg fun h => ?_) (by positivity)
      split_ifs
      · exact mul_nonneg (pow_nonneg (pre_nonneg _ _ _ _ _) m) (hL _)
      · exact le_rfl
  simp_rw [← umean_mul_right]
  refine (umean_mono fun r => umean_mono fun v => key r v).trans ?_
  rw [round_law p t l.1 (h := u - s) (o := q - u) rfl (by rw [hI]) fun r v j k =>
    (if 8 ≤ (ownM p t).card then 1 else frZ (ownM p t) l.1 r v ^ m) *
      (phi J n U i (sc8 sc (ownM p t).card (frZ (ownM p t) l.1 r v)) (univ.filter fun i => r i = l.1).card j k : ℕ)]
  let Ψ : ℕ → ℕ → ℚ := fun x e => ∑ j ∈ range (u - s + 1), ∑ k ∈ range (q - u + 1),
    (bw (u - s) j : ℚ) / 8 ^ (u - s) * ((bw (q - u) k : ℚ) / 8 ^ (q - u)) * (phi J n U i e x j k : ℕ)
  have hmix := mix (Ω := (clG p t → Leaf) × (ownM p t → Wd))
    (g := fun ω => if 8 ≤ (ownM p t).card then 1 else frZ (ownM p t) l.1 ω.1 ω.2 ^ m)
    (X := fun ω => (univ.filter fun i => ω.1 i = l.1).card)
    (Y := fun ω => sc8 sc (ownM p t).card (frZ (ownM p t) l.1 ω.1 ω.2)) (s := s) (D := D)
    (fun ω => (card_le_univ _).trans_eq (Fintype.card_coe _)) (W := fun x e => (w s (min a 8) x e : ℚ) / 2 ^ (3 * s + 24))
    (Ψ := Ψ) (fun x e => sum_nonneg fun j _ => sum_nonneg fun k _ => by positivity)
    (fun x hx e => by
      rw [le_div_iff₀ (by positivity), umean_prod]
      have := law8 hw h8 (ownM p t) l.1 e (Fintype.card_coe _) (hsu.trans huq) hx
      rwa [card_ownM] at this ⊢)
    (fun x hx e he => by simp [hD s _ x e (hsu.trans huq) ((min_le_left a 8).trans has) (min_le_right a 8) hx he])
  rw [umean_prod] at hmix
  refine le_trans (le_of_eq ?_) (hmix.trans (le_of_eq ?_))
  · refine umean_congr fun r => umean_congr fun v => ?_
    simp only [Ψ, mul_sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  · have e1 : min a 8 + (s - min a 8) = s := by omega
    have e2 : q - s - (u - s) = q - u := by omega
    unfold stp
    rw [e1, e2]
    push_cast
    rw [sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_div]
    refine sum_congr rfl fun e _ => ?_
    simp only [Ψ, mul_sum, sum_div]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    have e3 : (2 : ℚ) ^ (3 * q + 24) = 2 ^ (3 * s + 24) * 8 ^ (u - s) * 8 ^ (q - u) := by
      rw [show (8 : ℚ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
    rw [e3]; field_simp

/-- **No middle round left**: only the last round, by owner load. -/
theorem base_ok {J n E : ℕ} {T : ℕ → ℕ → ℕ} (hT : ∀ a ≤ Fintype.card I, min (ls a) J < n → L a * 2 ^ E ≤ T (min a 8) (min (ls a) J)) :
    Bd I sc ls L m J n E 0 fun c _ _ i => T c i := by
  intro p t l i hi
  have h : mom sc ls L m 0 p t l (fun z => min z J = i) = if min (ls (clA p t).card) J = i then L (clA p t).card else 0 := by
    unfold mom scr pre load
    rw [umean_const, one_pow, one_mul]
  rw [h]
  split_ifs with hc
  · subst hc; exact hT _ (card_le_univ _) hi
  · rw [zero_mul]; positivity

/-- **Induction over the middle rounds.** -/
theorem rounds_ok {J n D E q : ℕ} {w : ℕ → ℕ → ℕ → ℕ → ℕ} {T : ℕ → ℕ → ℕ} (hI : Fintype.card I = q)
    (hn : n = J ∨ n = J + 1) (hL : ∀ a, 0 ≤ L a) (hw : LawOK sc m q w) (h8 : Row8 q w)
    (hD : ∀ s c x e, s ≤ q → c ≤ s → c ≤ 8 → x ≤ s → D < e → w s c x e = 0)
    (hT : ∀ a ≤ q, min (ls a) J < n → L a * 2 ^ E ≤ T (min a 8) (min (ls a) J)) :
    ∀ k, Bd I sc ls L m J n E k (itU J n D q w T k)
  | 0 => base_ok (hI ▸ hT)
  | k + 1 => step_ok hI hn hL hw h8 hD (rounds_ok hI hn hL hw h8 hD hT k)

end
end PWS
end

/-! ### `S2795/PairLawProg.lean` -/
section
/-!
# The local law of a middle round as a kernel program (`LProg.lean`)

All outcomes with `a` own and `b` foreign signatures are packed in one number `z`: slot `12 x + e` (`B` per slot) holds the
sum of `T ^ m` over the outcomes with `x` hits, score `e` and `T` covered words.
-/

namespace PWL
open P512L hiding TT ckT cka gt lawC pb pt pts sT
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
open ShrincsGolfCandidate.M167_2832.SplitLocal (fN f1 f2 f3 get fo mp tab ac)

/-- Words below the grid point `[a][b][c]`. -/
def TT : List (List (List ℕ)) := [[[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,5],[0,0,0,0,0,0,5,10],[0,0,0,0,0,5,10,15],[0,0,0,0,5,10,15,20],[0,0,0,6,11,16,21,26],[0,0,8,14,19,24,29,34]],[[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,7],[0,0,0,0,0,0,5,17],[0,0,0,0,0,5,15,27],[0,0,0,0,5,15,25,37],[0,0,0,5,15,25,35,47],[0,0,7,18,28,38,48,60],[0,9,24,35,45,55,65,77]],[[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,7],[0,0,0,0,0,0,6,20],[0,0,0,0,0,4,15,34],[0,0,0,0,4,13,29,48],[0,0,0,5,14,28,44,63],[0,0,5,15,29,43,59,78],[0,7,19,35,49,63,79,98],[0,16,36,52,66,80,96,115]],[[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,6],[0,0,0,0,0,0,6,19],[0,0,0,0,0,4,16,36],[0,0,0,0,4,12,29,54],[0,0,0,4,12,25,47,72],[0,0,5,14,27,45,67,92],[0,6,16,30,48,66,88,113],[0,13,30,50,68,86,108,133],[0,22,47,67,85,103,125,150]],[[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,6,12],[0,0,0,0,0,5,17,30],[0,0,0,0,4,13,31,51],[0,0,0,4,12,25,48,73],[0,0,4,12,24,42,70,95],[0,5,14,27,44,67,95,120],[0,11,25,43,65,88,116,141],[0,18,39,63,85,108,136,161],[0,27,56,80,102,125,153,178]],[[0,0,0,0,0,0,0,0],[0,0,0,0,0,5,11,17],[0,0,0,0,5,15,27,40],[0,0,0,5,14,28,46,66],[0,0,4,13,26,44,67,92],[0,5,13,26,43,66,94,119],[0,10,23,41,63,91,119,144],[0,16,34,57,84,112,140,165],[0,23,48,77,104,132,160,185],[0,32,65,94,121,149,177,202]],[[0,0,0,0,0,0,0,0],[0,0,0,0,6,11,17,23],[0,0,0,5,16,26,38,51],[0,0,5,15,30,44,62,82],[0,5,14,28,47,65,88,113],[0,10,23,41,64,87,115,140],[0,15,33,56,84,112,140,165],[0,21,44,72,105,133,161,186],[0,28,58,92,125,153,181,206],[0,37,75,109,142,170,198,223]],[[0,0,0,0,0,0,0,0],[0,0,0,6,12,17,23,29],[0,0,6,17,28,38,50,63],[0,6,17,33,48,62,80,100],[0,11,26,46,65,83,106,131],[0,16,35,59,82,105,133,158],[0,21,45,74,102,130,158,183],[0,27,56,90,123,151,179,204],[0,34,70,110,143,171,199,224],[0,43,87,127,160,188,216,241]],[[0,0,0,0,0,0,0,0],[0,0,7,13,19,24,30,36],[0,7,20,31,42,52,64,77],[0,13,31,47,62,76,94,114],[0,18,40,60,79,97,120,145],[0,23,49,73,96,119,147,172],[0,28,59,88,116,144,172,197],[0,34,70,104,137,165,193,218],[0,41,84,124,157,185,213,238],[0,50,101,141,174,202,230,255]]]

/-- Score of `T` covered words out of 255: the nearest integer to `-2 log2 (T / 255)`, at most 11. -/
def cl (e : ℕ) : ℕ := Nat.sub e (Nat.sub e 11)
def sT (T : ℕ) : ℕ := cl (Nat.div (Nat.log2 (Nat.div (Nat.mul 2 (Nat.pow 255 4)) (Nat.pow T 4))) 2)
/-- `T ^ m` in the slot of its score. -/
noncomputable def gt (m B T : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun _ _ => Nat.mul (Nat.pow T m) (Nat.pow B (sT T))) T
noncomputable def pb (a b c : ℕ) : ℕ :=
  Nat.add (Nat.add (cond (Nat.ble a 8) 0 (Nat.mul 4 (g3 TT 9 9 7))) (cond (Nat.ble b 8) 0 (Nat.mul 2 (g3 TT a 9 7))))
    (cond (Nat.ble c 6) 0 (g3 TT a b 7))
/-- One grid point: levels, positive and negative difference, weight of one own signature. -/
noncomputable def pt (G : List (List (List ℕ))) (Y a b c : ℕ) : List ℕ :=
  [fc a b c, dP G a b c, dN G a b c, Nat.add (Nat.mul (g3 TT a b c) Y) (pb a b c)]
noncomputable def pts (G : List (List (List ℕ))) (Y : ℕ) : List (List ℕ) :=
  tab 800 fun i => fN (Nat.div i 80) fun a => fN (Nat.mod (Nat.div i 8) 10) fun b => fN (Nat.mod i 8) fun c => pt G Y a b c
noncomputable def cka (m B C Y s a z : ℕ) (K : List ℕ) : Bool := fN (Nat.pow 255 (Nat.add m a)) fun d =>
  al (Nat.succ s) fun x => cond (Nat.beq (Nat.add a x) 0) true (fN (get 0 K x) fun k => fN (Nat.div z (Nat.pow Y x)) fun u => ckx B C d u k)
noncomputable def ckT (m B C Y q : ℕ) (K : List (List (List ℕ))) (AP AN F : List (List ℕ)) : Bool :=
  al (Nat.succ q) fun s => al 8 fun a => cond (Nat.ble a s)
    (fN (Nat.sub s a) fun b => fN (Nat.sub (zp AP F a b) (zp AN F a b)) fun z => cka m B C Y s a z (get [] (get [] K s) a)) true
/-- **The check**: the literal `K` (slot width `WK`) bounds the local law for moment `m` and all loads up to `q`. -/
noncomputable def lawC (m W WK q : ℕ) (K : List (List (List ℕ))) : Bool :=
  fN (Nat.pow 2 W) fun B => fN (Nat.pow 2 WK) fun C => fN (Nat.pow B 12) fun Y => f3 (mp (mp (mp (gt m B))) TT) fun G =>
  f2 (pts G Y) fun L => f3 (tab 8 fun S => fil S L) fun LL => f2 (own LL 1) fun AP => f2 (own LL 2) fun AN =>
  f2 (frn q Y) fun F => ckT m B C Y q K AP AN F
end PWL
end

/-! ### `S2795/PairSound.lean` -/
section
/-!
# Soundness of the single-path table for the middle rounds (`Sound.lean`)

`Kchk`, `Tchk` and `Mchk` are closed checks on the literals. The local law (`LawOK`) and the last round's values stay
hypotheses: a later certificate has to supply them.
-/

namespace PWS
open P512S hiding Bd G_eq LawOK LawOK.mono LawOK.take ScOK TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le WL WL_eq Wd base_ok card_wd count covZ cov_tau dig dig_le frZ frZ_le_one frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc gG gt_eq instNonemptyWd instTape law8 lawC_spec law_ok load mom mom_split mom_succ okS own_leaf own_sum pb_eq pbn pre pre_nonneg round_law rounds_ok run_sound sT_le scQ scQ_ok scr step_ok sum_ind tau tau_cap tau_le tw two_moments wgt zN zN_eq zp_eq

open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_lt pack_div pack_succ pack_append)
open ShrincsGolfCandidate.M167_2832.SplitFast (nth nth_eq nth_map)
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_congr umean_mono umean_sum)
open P512
open PW

/-! ### Closed checks -/

/-! ### Soundness -/

/-- **Soundness of the kernel program.** After `n` middle rounds, slot `i` of the entry of any start state bounds
    `2 ^ E` times the moment `p + 1` of the path's coverage over the signatures with total score `i` (slot `J`, only for
    `p = 1`: score at least `J`). -/
theorem run_sound {p W J D E q n : ℕ} (hp : p ≤ 1) {T : List ℕ} {K : List (List (List ℕ))} (hK : Kchk q W D K = true)
    (hT : Tchk W (J + p) E T = true) (hM : Mchk W (J + p) E q n = true) {sc : ℚ → ℕ} {ls : ℕ → ℕ} {L : ℕ → ℚ}
    (hL : ∀ a, 0 ≤ L a) (law : LawOK sc (p + 1) q (kd W K))
    (last : ∀ a ≤ q, min (ls a) J < J + p → L a * 2 ^ E ≤ slot W (nth 0 T (min a 8)) (min (ls a) J)) :
    ∃ V, run p W J q n T K = sum3 V ∧ (∀ k, runK k p W J q n T K = k V) ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = q → ∀ (own : I → Owner) (t : Owner) (l : Pth n),
        ∀ i < J + p, mom sc ls L (p + 1) n own t l (fun z => min z J = i) * 2 ^ E ≤ slot W (atS V own t) i := by
  obtain ⟨k1, k2, k3, k4⟩ := kchk_ok hK
  simp only [Mchk, Bool.and_eq_true, Nat.ble_eq] at hM
  have hM2 : (2 ^ 14 + 1) * 2 ^ (3 * q + 10) * mN (J + p) E n + 2 ^ (3 * q + 24) < 2 ^ W := Nat.le_of_ble_eq_true hM.2
  have hT' : ∀ c ≤ 8, ∑ i ∈ Finset.range (J + p), slot W (nth 0 T c) i ≤ 2 ^ E := fun c _ => (tchk_ok hT c).2
  have hi : Rep q (init q T) fun c b h => pack W (J + p) (itU J (J + p) D q (kd W K) (fun c => slot W (nth 0 T c)) 0 c b h) := by
    intro c hc hcq
    rw [init_rep q T c hc hcq]
    exact rl_congr rfl fun b _ => rl_congr rfl fun h _ => (tchk_ok hT c).1
  obtain ⟨V, hV, hk⟩ := iterK_eq hp hM.1 k1 k2 hT' hM2 n 0 (by omega) _ hi
  refine ⟨V, by rw [run_eq, runK_eq, hk], fun k => by rw [runK_eq, hk], ?_⟩
  intro I _ _ hI own t l i hin
  have b := rounds_ok (I := I) (m := p + 1) hI (show J + p = J ∨ J + p = J + 1 by omega) hL law k3 k4
    (T := fun c => slot W (nth 0 T c)) last n own t l i hin
  refine b.trans (le_of_eq ?_)
  have h1 := Finset.card_le_card (clA_sub own t)
  have h2 := Finset.card_le_card (clG_sub own t)
  have h3 : (clL own t).card ≤ q := hI ▸ Finset.card_le_univ _
  unfold atS at3
  rw [hV _ (min_le_right _ 8) (by omega), nth_map [] _ (by omega), nth_map 0 _ (by omega), Nat.zero_add]
  rw [slot_pack (fun j hj => ?_) hin]
  have hm := mass_itU (J := J) k2 hT' n (min (clA own t).card 8) ((clG own t).card - min (clA own t).card 8)
    ((clL own t).card - (clG own t).card) (min_le_right _ 8) (by omega)
  refine lt_of_le_of_lt ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)).trans hm) ?_
  refine lt_of_le_of_lt ?_ hM2
  exact (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_add_right _ _)

section
attribute [local instance 10] Classical.propDecidable

/-- A class of scores that only depends on `min z J` is a sum of slots. -/
theorem mom_split {I : Type} [Fintype I] [DecidableEq I] {sc : ℚ → ℕ} {ls : ℕ → ℕ} {L : ℕ → ℚ} {m n J N : ℕ}
    (hL : ∀ a, 0 ≤ L a) (own : I → Owner) (t : Owner) (l : Pth n) {P : ℕ → Prop} (hP : ∀ z, P z → P (min z J) ∧ min z J < N) :
    mom sc ls L m n own t l P ≤ ∑ i ∈ Finset.range N, if P i then mom sc ls L m n own t l (fun z => min z J = i) else 0 := by
  have h1 : ∀ i, (if P i then mom sc ls L m n own t l (fun z => min z J = i) else 0) = umean (I → Tape n) fun h =>
      if P i ∧ min (scr sc ls n own t l h) J = i then pre n own t l h ^ m * L (load n own t l h) else 0 := fun i => by
    by_cases hc : P i
    · simp only [hc, if_true, true_and]; exact umean_congr fun h => by congr
    · simp only [hc, if_false, false_and]; simp [umean]
  simp_rw [h1]
  rw [← umean_sum]
  refine umean_mono fun h => ?_
  have hX : 0 ≤ pre n own t l h ^ m * L (load n own t l h) := mul_nonneg (pow_nonneg (pre_nonneg _ _ _ _ _) m) (hL _)
  split_ifs with hc
  · obtain ⟨a, b⟩ := hP _ hc
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i => if P i ∧ min (scr sc ls n own t l h) J = i then
      pre n own t l h ^ m * L (load n own t l h) else 0) (fun i _ => by split_ifs; exacts [hX, le_rfl]) (Finset.mem_range.mpr b))
    exact (if_pos ⟨a, rfl⟩).symm
  · exact Finset.sum_nonneg fun i _ => by split_ifs; exacts [hX, le_rfl]

/-- **Both moments.** Table `VA` bounds the first moment of the heavy part, table `VB` the second moment of the light part,
    for every path, every start state and every score `z0` of the earlier rounds. A path is heavy if its scores add up to
    less than `J`. -/
theorem two_moments {WA WB J D EA EB q n : ℕ} {TA TB : List ℕ} {KA KB : List (List (List ℕ))}
    (kA : Kchk q WA D KA = true) (kB : Kchk q WB D KB = true) (tA : Tchk WA J EA TA = true)
    (tB : Tchk WB (J + 1) EB TB = true) (mA : Mchk WA J EA q n = true) (mB : Mchk WB (J + 1) EB q n = true)
    {sc : ℚ → ℕ} {ls : ℕ → ℕ} {L1 L2 : ℕ → ℚ} (h1 : ∀ a, 0 ≤ L1 a) (h2 : ∀ a, 0 ≤ L2 a)
    (lawA : LawOK sc 1 q (kd WA KA)) (lawB : LawOK sc 2 q (kd WB KB))
    (lastA : ∀ a ≤ q, ls a < J → L1 a * 2 ^ EA ≤ slot WA (nth 0 TA (min a 8)) (ls a))
    (lastB : ∀ a ≤ q, L2 a * 2 ^ EB ≤ slot WB (nth 0 TB (min a 8)) (min (ls a) J)) :
    ∃ VA VB, (∀ k, runK k 0 WA J q n TA KA = k VA) ∧ (∀ k, runK k 1 WB J q n TB KB = k VB) ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = q → ∀ (own : I → Owner) (t : Owner) (l : Pth n) (z0 : ℕ),
        mom sc ls L1 1 n own t l (fun z => z0 + z < J) * 2 ^ EA ≤
          (∑ i ∈ Finset.range J, if z0 + i < J then slot WA (atS VA own t) i else 0 : ℕ) ∧
        mom sc ls L2 2 n own t l (fun z => J ≤ z0 + z) * 2 ^ EB ≤
          (∑ i ∈ Finset.range (J + 1), if J ≤ z0 + i then slot WB (atS VB own t) i else 0 : ℕ) := by
  obtain ⟨VA, -, a1, a2⟩ := run_sound (p := 0) (ls := ls) (by omega) kA tA mA h1 lawA fun a ha hl => by
    have hl' : ls a < J := by omega
    rw [min_eq_left hl'.le]; exact lastA a ha hl'
  obtain ⟨VB, -, b1, b2⟩ := run_sound (p := 1) (ls := ls) le_rfl kB tB mB h2 lawB fun a ha _ => lastB a ha
  refine ⟨VA, VB, a1, b1, fun {I} _ _ hI own t l z0 => ⟨?_, ?_⟩⟩
  · refine (mul_le_mul_of_nonneg_right (mom_split (J := J) (N := J) h1 own t l fun z hz => ⟨by omega, by omega⟩)
      (by positivity)).trans ?_
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    split_ifs
    · exact a2 hI own t l i (Finset.mem_range.mp hi)
    · rw [zero_mul]
  · refine (mul_le_mul_of_nonneg_right (mom_split (J := J) (N := J + 1) h2 own t l fun z hz => ⟨by omega, by omega⟩)
      (by positivity)).trans ?_
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    split_ifs
    · exact b2 hI own t l i (Finset.mem_range.mp hi)
    · rw [zero_mul]

end
end PWS
end
