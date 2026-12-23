-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.S2795.PairLaw4
import ShrincsGolfCandidate.S2795.PathStart
import ShrincsGolfCandidate.Match.CodeWTA
set_option debug.skipKernelTC true
set_option Elab.async false
/-! # Weighted middle code: laws of one round, path chain (`CodeWTB.lean`). Only what depends on the code; the rest is used from `S2795`. -/
/-! ### `S2795/PairLaw1.lean` -/
section
/-!
# The local law as one integer sum (`Law.lean`)

`s` signatures of a group draw leaves, the `a` of them with the target's owner also draw words. Their joint effect is one
threshold per level (`tau`). Summation by parts over the grid of thresholds turns the sum over all outcomes into a sum over
800 grid points of a product over the signatures (`count`).
-/

namespace PWS
open P512S hiding Bd G_eq LawOK LawOK.mono LawOK.take ScOK TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le WL WL_eq Wd base_ok card_wd count covZ cov_tau dig dig_le frZ frZ_le_one frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc gG gt_eq instNonemptyWd instTape law8 lawC_spec law_ok load mom mom_split mom_succ okS own_leaf own_sum pb_eq pbn pre pre_nonneg round_law rounds_ok run_sound sT_le scQ scQ_ok scr step_ok sum_ind tau tau_cap tau_le tw two_moments wgt zN zN_eq zp_eq

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

open Finset

theorem dig_le : ∀ (w : Wd) (j : Fin 3), dig w j ≤ cp j := by decide +kernel

/-- Words below a grid point. -/
def Tc (a b c : ℕ) : ℕ := (univ.filter fun w : Wd => dig w 0 < a ∧ dig w 1 < b ∧ dig w 2 < c).card

/-- Own signatures at other leaves that stay below the grid point. -/
def pbn (a b c : ℕ) : ℕ :=
  (if 8 < a then 4 * Tc 9 9 7 else 0) + (if 8 < b then 2 * Tc a 9 7 else 0) + (if 6 < c then Tc a b 7 else 0)

section
attribute [local instance 10] Classical.propDecidable

/-! ### Thresholds -/

variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- Threshold of level `j`: words with a smaller digit are covered there. -/
noncomputable def tau (M : Finset Z) (l : Leaf) (r : Z → Leaf) (v : M → Wd) (j : Fin 3) : ℕ :=
  if (∃ i : M, agree j l (r i) ∧ ¬ agree (j + 1) l (r i)) ∨ ∀ x : Leaf, agree j l x → ¬ agree (j + 1) l x → ∃ i, r i = x then
    cp j + 1 else univ.sup fun i : M => if agree (j + 1) l (r i) then dig (v i) j + 1 else 0

theorem tau_cap (M : Finset Z) (l : Leaf) (r : Z → Leaf) (v : M → Wd) (j : Fin 3) : tau M l r v j ≤ cp j + 1 := by
  unfold tau
  split_ifs
  · exact le_rfl
  · refine Finset.sup_le fun i _ => ?_
    split_ifs
    · exact Nat.succ_le_succ (dig_le _ _)
    · exact Nat.zero_le _

theorem cov_tau (M : Finset Z) (l : Leaf) (r : Z → Leaf) (v : M → Wd) (w : Wd) (h : M.Nonempty ∨ ∃ i, r i = l) :
    covZ M l r v w ↔ ∀ j, dig w j < tau M l r v j := by
  unfold covZ
  rw [and_iff_left h]
  refine forall_congr' fun j => ?_
  unfold tau
  split_ifs with hf
  · refine iff_of_true ?_ (Nat.lt_succ_of_le (dig_le _ _))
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
      · exact Or.inl ⟨i, agree_succ j.isLt h2, Or.inr (Nat.le_of_lt_succ h1)⟩
      · exact absurd h1 (Nat.not_lt_zero _)

/-- One own signature (leaf `x`, word `w`) stays below the grid point. -/
def okS (t : Fin 3 → ℕ) (l x : Leaf) (w : Wd) : Prop :=
  ∀ j : Fin 3, (t j ≤ cp j → ¬ (agree j l x ∧ ¬ agree (j + 1) l x)) ∧ (agree (j + 1) l x → dig w j < t j)

theorem tau_le (M : Finset Z) (l : Leaf) (r : Z → Leaf) (v : M → Wd) (t : Fin 3 → ℕ) (ht : ∀ j, t j ≤ cp j + 1) :
    (∀ j, tau M l r v j ≤ t j) ↔ (∀ i ∈ (univ : Finset M), okS t l (r i) (v i)) ∧
      ∀ j ∈ (univ.filter fun j => t j ≤ cp j), ¬ ∀ x ∈ Dl l j, ∃ i : {i : Z // i ∉ M}, r i = x := by
  have key : ∀ j, tau M l r v j ≤ t j ↔ (∀ i : M, (t j ≤ cp j → ¬ (agree j l (r i) ∧ ¬ agree (j + 1) l (r i))) ∧
      (agree (j + 1) l (r i) → dig (v i) j < t j)) ∧ (t j ≤ cp j → ¬ ∀ x ∈ Dl l j, ∃ i : {i : Z // i ∉ M}, r i = x) := by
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
          simp only [Dl, mem_filter, mem_univ, true_and] at hx
          obtain ⟨i, hi⟩ := hf x hx.1 hx.2
          exact ⟨⟨i, fun hM => (h1 ⟨i, hM⟩).1 (by rw [hi]; exact hx)⟩, hi⟩
      · rw [Finset.sup_le_iff]
        constructor
        · intro h
          refine ⟨fun i => ⟨fun hi => hf (Or.inl ⟨i, hi⟩), fun hi => ?_⟩, fun h' => hf (Or.inr fun x a b => ?_)⟩
          · have := h i (mem_univ i); rw [if_pos hi] at this; exact this
          · obtain ⟨i, hi⟩ := h' x (by simp only [Dl, mem_filter, mem_univ, true_and]; exact ⟨a, b⟩)
            exact ⟨i, hi⟩
        · rintro ⟨h, -⟩ i -
          split_ifs with hi
          · exact (h i).2 hi
          · exact Nat.zero_le _
    · have e : t j = cp j + 1 := le_antisymm (ht j) (by omega)
      refine iff_of_true (by rw [e]; exact tau_cap M l r v j) ⟨fun i => ⟨fun h => absurd h hj, fun _ => ?_⟩, fun h => absurd h hj⟩
      rw [e]; exact Nat.lt_succ_of_le (dig_le _ _)
  simp only [key, forall_and, mem_univ, true_imp_iff, mem_filter, true_and, okS]
  constructor
  · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨fun i j => a j i, fun i j => b j i⟩, c⟩
  · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨fun i j => a j i, fun i j => b j i⟩, c⟩

end
end PWS
end

/-! ### `S2795/PairLaw2.lean` -/
section
namespace PWS
open P512S hiding Bd G_eq LawOK LawOK.mono LawOK.take ScOK TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le WL WL_eq Wd base_ok card_wd count covZ cov_tau dig dig_le frZ frZ_le_one frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc gG gt_eq instNonemptyWd instTape law8 lawC_spec law_ok load mom mom_split mom_succ okS own_leaf own_sum pb_eq pbn pre pre_nonneg round_law rounds_ok run_sound sT_le scQ scQ_ok scr step_ok sum_ind tau tau_cap tau_le tw two_moments wgt zN zN_eq zp_eq

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

open Finset
open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_sum pack_lt pack_congr)
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean)

section
attribute [local instance 10] Classical.propDecidable

theorem sum_ind (p : Wd → Prop) (a b c : ℕ) (h : ∀ w, p w ↔ dig w 0 < a ∧ dig w 1 < b ∧ dig w 2 < c) :
    ∑ w, ind (p w) = Tc a b c := by
  unfold Tc
  rw [card_filter]
  push_cast
  refine sum_congr rfl fun w _ => ?_
  by_cases hw : p w
  · rw [ind_t hw, if_pos ((h w).mp hw)]
  · rw [ind_f hw, if_neg fun h' => hw ((h w).mpr h')]

/-- Words of one own signature at leaf `x` that stay below the grid point. -/
theorem own_leaf (t : Fin 3 → ℕ) (l x : Leaf) : ∑ w, ind (okS t l x w) =
    if agree 3 l x then (Tc (t 0) (t 1) (t 2) : ℤ) else if agree 2 l x then (if 6 < t 2 then (Tc (t 0) (t 1) 7 : ℤ) else 0) else
      if agree 1 l x then (if 8 < t 1 then (Tc (t 0) 9 7 : ℤ) else 0) else if 8 < t 0 then (Tc 9 9 7 : ℤ) else 0 := by
  have d0 := fun w => dig_le w 0
  have d1 := fun w => dig_le w 1
  have d2 := fun w => dig_le w 2
  simp only [cp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at d0 d1 d2
  have a0 := ag0 l x
  have a3 : agree 3 l x → agree 2 l x := agree_succ (j := 2) (by omega)
  have a2 : agree 2 l x → agree 1 l x := agree_succ (j := 1) (by omega)
  have ok : ∀ w, okS t l x w ↔ ((t 0 ≤ 8 → agree 1 l x) ∧ (agree 1 l x → dig w 0 < t 0)) ∧
      ((t 1 ≤ 8 → agree 1 l x → agree 2 l x) ∧ (agree 2 l x → dig w 1 < t 1)) ∧
      ((t 2 ≤ 6 → agree 2 l x → agree 3 l x) ∧ (agree 3 l x → dig w 2 < t 2)) := fun w => by
    unfold okS
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
    simp [cp, a0]
  have z : ∀ p : Wd → Prop, (∀ w, ¬ p w) → ∑ w, ind (p w) = 0 := fun p h => sum_eq_zero fun w _ => ind_f (h w)
  by_cases h3 : agree 3 l x
  · have h2 := a3 h3
    have h1 := a2 h2
    rw [if_pos h3]
    exact sum_ind _ _ _ _ fun w => by rw [ok]; simp [h1, h2, h3]
  rw [if_neg h3]
  by_cases h2 : agree 2 l x
  · have h1 := a2 h2
    rw [if_pos h2]
    split_ifs with h
    · refine sum_ind _ _ _ _ fun w => ?_
      have := d2 w
      rw [ok]; simp only [h1, h2, h3, true_imp_iff, false_imp_iff, imp_false]; simp; omega
    · exact z _ fun w hw => h3 (((ok w).mp hw).2.2.1 (by omega) h2)
  rw [if_neg h2]
  by_cases h1 : agree 1 l x
  · rw [if_pos h1]
    split_ifs with h
    · refine sum_ind _ _ _ _ fun w => ?_
      have := d2 w; have := d1 w
      rw [ok]; simp only [h1, h2, h3, true_imp_iff, false_imp_iff, imp_false]; simp; omega
    · exact z _ fun w hw => h2 (((ok w).mp hw).2.1.1 (by omega) h1)
  rw [if_neg h1]
  split_ifs with h
  · refine sum_ind _ _ _ _ fun w => ?_
    have := d2 w; have := d1 w; have := d0 w
    rw [ok]; simp only [h1, h2, h3, false_imp_iff, imp_false]; simp; omega
  · exact z _ fun w hw => h1 (((ok w).mp hw).1.1 (by omega))

/-- One own signature. -/
theorem own_sum (t : Fin 3 → ℕ) (l : Leaf) (Y : ℤ) : ∑ p : Leaf × Wd, ind (okS t l p.1 p.2) * (if p.1 = l then Y else 1) =
    Tc (t 0) (t 1) (t 2) * Y + pbn (t 0) (t 1) (t 2) := by
  rw [Fintype.sum_prod_type]
  have e : ∀ x : Leaf, ∑ w, ind (okS t l (x, w).1 (x, w).2) * (if (x, w).1 = l then Y else 1) = _ := fun x =>
    (sum_mul _ _ _).symm.trans (congrArg (· * _) (own_leaf t l x))
  simp_rw [e]
  unfold pbn
  generalize (Tc (t 0) (t 1) (t 2) : ℤ) = A
  push_cast
  generalize (Tc (t 0) (t 1) 7 : ℤ) = B
  generalize (Tc (t 0) 9 7 : ℤ) = C
  generalize (Tc 9 9 7 : ℤ) = D
  rw [Fin.sum_univ_eight]
  fin_cases l <;> simp [agree] <;> split_ifs <;> ring

/-! ### Summation by parts -/

variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- **Counting lemma.** The sum over all outcomes of any function `g` of the thresholds and of `Y ^ hits`. -/
theorem count (M : Finset Z) (l : Leaf) (Y : ℤ) (g : ℕ → ℕ → ℕ → ℤ) (h0 : ∀ b c, g 10 b c = 0) (h1 : ∀ a c, g a 10 c = 0)
    (h2 : ∀ a b, g a b 8 = 0) : ∑ r : Z → Leaf, ∑ v : M → Wd, g (tau M l r v 0) (tau M l r v 1) (tau M l r v 2) *
      Y ^ (univ.filter fun i => r i = l).card =
    ∑ a ∈ range 10, ∑ b ∈ range 10, ∑ c ∈ range 8, nu g a b c *
      ((Tc a b c * Y + pbn a b c) ^ M.card * FS (fl a b c) (Fintype.card Z - M.card) Y) := by
  have c0 : ∀ r v, tau M l r v 0 ≤ 9 := fun r v => tau_cap M l r v 0
  have c1 : ∀ r v, tau M l r v 1 ≤ 9 := fun r v => tau_cap M l r v 1
  have c2 : ∀ r v, tau M l r v 2 ≤ 7 := fun r v => tau_cap M l r v 2
  simp_rw [fun r v => mob g h0 h1 h2 ((c0 r v).trans (by norm_num : 9 ≤ 10)) ((c1 r v).trans (by norm_num : 9 ≤ 10))
    ((c2 r v).trans (by norm_num : 7 ≤ 8)), sum_mul]
  have sw : ∀ (n : ℕ) (F : (Z → Leaf) → (M → Wd) → ℕ → ℤ), ∑ r, ∑ v, ∑ a ∈ range n, F r v a =
      ∑ a ∈ range n, ∑ r, ∑ v, F r v a := fun n F => by
    rw [sum_congr rfl fun r _ => sum_comm, sum_comm]
  rw [sw]
  refine sum_congr rfl fun a ha => ?_
  rw [sw]
  refine sum_congr rfl fun b hb => ?_
  rw [sw]
  refine sum_congr rfl fun c hc => ?_
  rw [mem_range] at ha hb hc
  simp_rw [mul_assoc (nu g a b c), ← mul_sum]
  congr 1
  let t : Fin 3 → ℕ := ![a, b, c]
  have ht : ∀ j, t j ≤ cp j + 1 := fun j => by fin_cases j <;> simp [t, cp] <;> omega
  let O : (M → Leaf × Wd) → ℤ := fun p => ∏ i, (ind (okS t l (p i).1 (p i).2) * if (p i).1 = l then Y else 1)
  let Fo : ({i // i ∉ M} → Leaf) → ℤ := fun r => ind (∀ d ∈ fl a b c, ¬ ∀ x ∈ Dl l d, ∃ i, r i = x) *
    Y ^ (univ.filter fun i => r i = l).card
  have e : ∀ (r : Z → Leaf) (v : M → Wd), ind (tau M l r v 0 ≤ a) * ind (tau M l r v 1 ≤ b) * ind (tau M l r v 2 ≤ c) *
      Y ^ (univ.filter fun i => r i = l).card = O (fun i => (r i, v i)) * Fo fun i => r i := fun r v => by
    have h := tau_le M l r v t ht
    rw [← ind_and, ← ind_and, ind_iff (show _ ↔ ∀ j, tau M l r v j ≤ t j by
      rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]; simp [t, and_assoc]), ind_iff h, ind_and, ind_all,
      pow_hits, prod_split M]
    simp only [O, Fo, pow_hits, prod_mul_distrib]
    simp only [fl, t]
    ring
  simp_rw [e, ← sum_mul]
  have e2 := Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (fun i => i ∈ M) fun _ : Z => Leaf)
    (fun r => (∑ v : M → Wd, O fun i => (r i, v i)) * Fo fun i => r i)
    (fun q => (∑ v : M → Wd, O fun i => (q.1 i, v i)) * Fo q.2) fun r => rfl
  rw [e2, Fintype.sum_prod_type]
  simp_rw [← mul_sum]
  rw [← sum_mul, foreign, Fintype.card_subtype_compl, Fintype.card_coe]
  congr 1
  have e3 := Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow M (fun _ => Leaf) fun _ => Wd) O
    (fun q => O fun i => (q.1 i, q.2 i)) fun p => rfl
  rw [Fintype.sum_prod_type] at e3
  rw [← e3]
  have e4 := sum_fn (F := M) fun p : Leaf × Wd => ind (okS t l p.1 p.2) * if p.1 = l then Y else 1
  rw [own_sum, Fintype.card_coe] at e4
  exact e4

end
end PWS
end

/-! ### `S2795/PairLaw3.lean` -/
section
/-!
# The kernel check proves the local law (`Law3.lean`)
-/

namespace PWS
open P512S hiding Bd G_eq LawOK LawOK.mono LawOK.take ScOK TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le WL WL_eq Wd base_ok card_wd count covZ cov_tau dig dig_le frZ frZ_le_one frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc gG gt_eq instNonemptyWd instTape law8 lawC_spec law_ok load mom mom_split mom_succ okS own_leaf own_sum pb_eq pbn pre pre_nonneg round_law rounds_ok run_sound sT_le scQ scQ_ok scr step_ok sum_ind tau tau_cap tau_le tw two_moments wgt zN zN_eq zp_eq

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

open Finset
open P512L hiding TT ckT cka gt lawC pb pt pts sT
open PWL
open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_sum pack_lt pack_congr)
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean)
open ShrincsGolfCandidate.M167_2832.SplitLocal (fN f1 f2 f3 get fo mp tab ac fN_eq f1_eq f2_eq f3_eq get_tab get_mp get_lt get_eq
  ac_eq fo_eq sumR)

/-! ### Words -/

theorem frac_card {p : Wd → Prop} [DecidablePred p] : (univ.filter p).card ≤ 255 := (card_le_univ _).trans_eq card_wd
theorem Tc_le (a b c : ℕ) : Tc a b c ≤ 255 := frac_card

theorem WL_list : (List.finRange 255).map (fun w : Wd => (dig w 0, dig w 1, dig w 2)) = WL := by decide +kernel
theorem WL_eq : (univ : Finset Wd).val.map (fun w => (dig w 0, dig w 1, dig w 2)) = (WL : Multiset (ℕ × ℕ × ℕ)) :=
  congrArg (fun l : List (ℕ × ℕ × ℕ) => (l : Multiset (ℕ × ℕ × ℕ))) WL_list
theorem Tc_WL (a b c : ℕ) : Tc a b c = (WL.map fun p => if p.1 < a ∧ p.2.1 < b ∧ p.2.2 < c then 1 else 0).sum := by
  have h : Tc a b c = (((univ : Finset Wd).val.map fun w => (dig w 0, dig w 1, dig w 2)).map
      fun p : ℕ × ℕ × ℕ => if p.1 < a ∧ p.2.1 < b ∧ p.2.2 < c then 1 else 0).sum := by
    unfold Tc; rw [card_filter, Multiset.map_map]; rfl
  rw [h, WL_eq]; rfl
-- 2026-12-22: the 800-case decision is checked as ten independent decisions, one per `a`,
-- so the kernel's caches for one call stay at a tenth (verifier memory peak).
private theorem TT_chk_0 : ∀ b < 10, ∀ c < 8,
    ((WL.map fun p => if p.1 < 0 ∧ p.2.1 < b ∧ p.2.2 < c then 1 else 0).sum == ((TT.getD 0 []).getD b []).getD c 0) = true := by
  decide +kernel
private theorem TT_chk_1 : ∀ b < 10, ∀ c < 8,
    ((WL.map fun p => if p.1 < 1 ∧ p.2.1 < b ∧ p.2.2 < c then 1 else 0).sum == ((TT.getD 1 []).getD b []).getD c 0) = true := by
  decide +kernel
private theorem TT_chk_2 : ∀ b < 10, ∀ c < 8,
    ((WL.map fun p => if p.1 < 2 ∧ p.2.1 < b ∧ p.2.2 < c then 1 else 0).sum == ((TT.getD 2 []).getD b []).getD c 0) = true := by
  decide +kernel
private theorem TT_chk_3 : ∀ b < 10, ∀ c < 8,
    ((WL.map fun p => if p.1 < 3 ∧ p.2.1 < b ∧ p.2.2 < c then 1 else 0).sum == ((TT.getD 3 []).getD b []).getD c 0) = true := by
  decide +kernel
private theorem TT_chk_4 : ∀ b < 10, ∀ c < 8,
    ((WL.map fun p => if p.1 < 4 ∧ p.2.1 < b ∧ p.2.2 < c then 1 else 0).sum == ((TT.getD 4 []).getD b []).getD c 0) = true := by
  decide +kernel
private theorem TT_chk_5 : ∀ b < 10, ∀ c < 8,
    ((WL.map fun p => if p.1 < 5 ∧ p.2.1 < b ∧ p.2.2 < c then 1 else 0).sum == ((TT.getD 5 []).getD b []).getD c 0) = true := by
  decide +kernel
private theorem TT_chk_6 : ∀ b < 10, ∀ c < 8,
    ((WL.map fun p => if p.1 < 6 ∧ p.2.1 < b ∧ p.2.2 < c then 1 else 0).sum == ((TT.getD 6 []).getD b []).getD c 0) = true := by
  decide +kernel
private theorem TT_chk_7 : ∀ b < 10, ∀ c < 8,
    ((WL.map fun p => if p.1 < 7 ∧ p.2.1 < b ∧ p.2.2 < c then 1 else 0).sum == ((TT.getD 7 []).getD b []).getD c 0) = true := by
  decide +kernel
private theorem TT_chk_8 : ∀ b < 10, ∀ c < 8,
    ((WL.map fun p => if p.1 < 8 ∧ p.2.1 < b ∧ p.2.2 < c then 1 else 0).sum == ((TT.getD 8 []).getD b []).getD c 0) = true := by
  decide +kernel
private theorem TT_chk_9 : ∀ b < 10, ∀ c < 8,
    ((WL.map fun p => if p.1 < 9 ∧ p.2.1 < b ∧ p.2.2 < c then 1 else 0).sum == ((TT.getD 9 []).getD b []).getD c 0) = true := by
  decide +kernel
theorem TT_chk : ∀ a < 10, ∀ b < 10, ∀ c < 8,
    ((WL.map fun p => if p.1 < a ∧ p.2.1 < b ∧ p.2.2 < c then 1 else 0).sum == ((TT.getD a []).getD b []).getD c 0) = true :=
  fun a ha => match a, ha with
  | 0, _ => TT_chk_0
  | 1, _ => TT_chk_1
  | 2, _ => TT_chk_2
  | 3, _ => TT_chk_3
  | 4, _ => TT_chk_4
  | 5, _ => TT_chk_5
  | 6, _ => TT_chk_6
  | 7, _ => TT_chk_7
  | 8, _ => TT_chk_8
  | 9, _ => TT_chk_9
  | n+10, h => absurd h (Nat.not_lt.mpr (Nat.le_add_left 10 n))
theorem TT_eq {a b c : ℕ} (ha : a < 10) (hb : b < 10) (hc : c < 8) : g3 TT a b c = Tc a b c := by
  rw [Tc_WL, beq_iff_eq.mp (TT_chk a ha b hb c hc), g3, get_eq, get_eq, get_eq]
theorem TT_shape : TT.length = 10 ∧ ∀ r ∈ TT, r.length = 10 ∧ ∀ q ∈ r, q.length = 8 := by decide +kernel

/-! ### Foreign signatures -/

/-! ### The grid sum as a program -/

/-- Function of the thresholds: `T ^ m` in the slot of the score. -/
noncomputable def gG (m B a b c : ℕ) : ℕ := if a < 10 ∧ b < 10 ∧ c < 8 then gt m B (Tc a b c) else 0

theorem G_eq (m B a b c : ℕ) : g3 (mp (mp (mp (gt m B))) TT) a b c = gG m B a b c := by
  unfold g3
  rw [get_mp (mp (mp (gt m B))) (d := []) (d' := []) rfl, get_mp (mp (gt m B)) (d := []) (d' := []) rfl,
    get_mp (gt m B) (d := 0) (d' := 0) rfl]
  unfold gG
  split_ifs with h
  · exact congrArg _ (TT_eq h.1 h.2.1 h.2.2)
  · have hz : get 0 (get [] (get [] TT a) b) c = 0 := by
      by_cases ha : a < 10
      · have h1 := TT_shape.2 _ (get_mem [] TT (TT_shape.1.symm ▸ ha))
        by_cases hb : b < 10
        · have h2 := h1.2 _ (get_mem [] _ (h1.1.symm ▸ hb))
          exact get_out _ _ (by rw [h2]; by_contra hc; exact h ⟨ha, hb, by omega⟩)
        · rw [get_out [] (get [] TT a) (by rw [h1.1]; omega)]; rfl
      · rw [get_out [] TT (by rw [TT_shape.1]; omega)]; rfl
    rw [hz]; rfl

theorem pb_eq {a b c : ℕ} (ha : a < 10) (hb : b < 10) (hc : c < 8) : pb a b c = pbn a b c := by
  unfold pb pbn
  rw [cond_ble, cond_ble, cond_ble, TT_eq (by norm_num) (by norm_num) (by norm_num), TT_eq ha (by norm_num) (by norm_num),
    TT_eq ha hb (by norm_num)]
  simp only [Nat.add_eq, Nat.mul_eq]
  congr 1
  · congr 1
    · split_ifs <;> first | rfl | omega
    · split_ifs <;> first | rfl | omega
  · split_ifs <;> first | rfl | omega

/-- The packed outcomes. -/
noncomputable def zN (m B Y q a b : ℕ) : ℕ :=
  Nat.sub (zp (own (tab 8 fun S => fil S (pts (mp (mp (mp (gt m B))) TT) Y)) 1) (frn q Y) a b)
    (zp (own (tab 8 fun S => fil S (pts (mp (mp (mp (gt m B))) TT) Y)) 2) (frn q Y) a b)

theorem zp_eq (m B Y : ℕ) {q a b i : ℕ} (ha : a < 8) (hb : b ≤ q) :
    (zp (own (tab 8 fun S => fil S (pts (mp (mp (mp (gt m B))) TT) Y)) i) (frn q Y) a b : ℤ) =
      ∑ x ∈ range 10, ∑ y ∈ range 10, ∑ z ∈ range 8, ((get 0 (pt (mp (mp (mp (gt m B))) TT) Y x y z) i : ℕ) : ℤ) *
        ((Tc x y z * Y + pbn x y z) ^ a * FS (fl x y z) b Y) := by
  set G := mp (mp (mp (gt m B))) TT
  have hp : pts G Y = (List.range 800).map fun i => pt G Y (i / 80) (i / 8 % 10) (i % 8) := by
    unfold pts tab
    simp only [fN_eq]
    exact fo_eq _ _ _ |>.trans (by rw [List.foldr_cons_eq_append]; simp; intros; rfl)
  unfold zp
  rw [ac_eq, sumR, zero_add]
  have h1 : ∀ S ∈ range 8, ((Nat.mul (get 0 (get [] (own (tab 8 fun S => fil S (pts G Y)) i) S) a) (get 0 (get [] (frn q Y) b) S) : ℕ) : ℤ) =
      ∑ k ∈ range 800, if fc (k / 80) (k / 8 % 10) (k % 8) = S then
        ((get 0 (pt G Y (k / 80) (k / 8 % 10) (k % 8)) i : ℕ) : ℤ) * ((get 0 (pt G Y (k / 80) (k / 8 % 10) (k % 8)) 3 : ℕ) : ℤ) ^ a * FS (Sb S) b Y
          else 0 := fun S hS => by
    rw [mem_range] at hS
    unfold own frn
    rw [get_tab _ _ hS, get_tab _ _ ha, get_tab _ _ hS, ac_eq, zero_add, get_tab _ _ (Nat.lt_succ_of_le hb), get_tab _ _ hS, fil_sum,
      hp, List.map_map, sumR, Nat.mul_eq, Nat.cast_mul, ← FS_nat hS, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    have e0 : get 0 (pt G Y (k / 80) (k / 8 % 10) (k % 8)) 0 = fc (k / 80) (k / 8 % 10) (k % 8) := rfl
    simp only [Function.comp, e0]
    split_ifs
    · simp only [Nat.mul_eq, Nat.pow_eq]; push_cast; ring
    · simp
  rw [Nat.cast_sum, sum_congr rfl h1, sum_comm, ← sum800]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  have k1 : k / 80 < 10 := by omega
  have k2 : k / 8 % 10 < 10 := by omega
  have k3 : k % 8 < 8 := by omega
  obtain ⟨f1, f2⟩ := fc_eq (k / 80) (k / 8 % 10) (k % 8)
  rw [sum_ite_eq (range 8), if_pos (mem_range.mpr f1), f2]
  have e3 : get 0 (pt G Y (k / 80) (k / 8 % 10) (k % 8)) 3 = Tc (k / 80) (k / 8 % 10) (k % 8) * Y + pbn (k / 80) (k / 8 % 10) (k % 8) := by
    rw [← TT_eq k1 k2 k3, ← pb_eq k1 k2 k3]; rfl
  rw [e3]; push_cast; ring

section
attribute [local instance 10] Classical.propDecidable
variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- The program computes the sum over all outcomes. -/
theorem zN_eq (m B Y : ℕ) {q s : ℕ} (M : Finset Z) (l : Leaf) (hs : Fintype.card Z = s) (hM : M.card < 8) (hq : s ≤ q) :
    zN m B Y q M.card (s - M.card) = ∑ r : Z → Leaf, ∑ v : M → Wd, gt m B (Tc (tau M l r v 0) (tau M l r v 1) (tau M l r v 2)) *
      Y ^ (univ.filter fun i => r i = l).card := by
  have h := count M l Y (fun a b c => (gG m B a b c : ℤ)) (fun b c => by simp [gG]) (fun a c => by simp [gG])
    fun a b => by simp [gG]
  have c0 : ∀ r v, tau M l r v 0 ≤ 9 := fun r v => tau_cap M l r v 0
  have c1 : ∀ r v, tau M l r v 1 ≤ 9 := fun r v => tau_cap M l r v 1
  have c2 : ∀ r v, tau M l r v 2 ≤ 7 := fun r v => tau_cap M l r v 2
  have e : ∀ r v, gG m B (tau M l r v 0) (tau M l r v 1) (tau M l r v 2) =
      gt m B (Tc (tau M l r v 0) (tau M l r v 1) (tau M l r v 2)) := fun r v =>
    if_pos ⟨Nat.lt_succ_of_le (c0 r v), Nat.lt_succ_of_le (c1 r v), Nat.lt_succ_of_le (c2 r v)⟩
  simp only [e] at h
  have hb : s - M.card ≤ q := by omega
  have p1 := zp_eq m B Y (i := 1) hM hb
  have p2 := zp_eq m B Y (i := 2) hM hb
  have d : ∀ x y z, nu (fun a b c => (gG m B a b c : ℤ)) x y z = ((get 0 (pt (mp (mp (mp (gt m B))) TT) Y x y z) 1 : ℕ) : ℤ) -
      ((get 0 (pt (mp (mp (mp (gt m B))) TT) Y x y z) 2 : ℕ) : ℤ) := fun x y z => by
    change _ = ((dP _ x y z : ℕ) : ℤ) - ((dN _ x y z : ℕ) : ℤ)
    unfold dP dN nu
    simp only [G_eq, Nat.add_eq, Nat.succ_eq_add_one]
    push_cast; ring
  simp only [d, sub_mul, sum_sub_distrib, hs] at h
  rw [← p1, ← p2] at h
  have h' : ((∑ r : Z → Leaf, ∑ v : M → Wd, gt m B (Tc (tau M l r v 0) (tau M l r v 1) (tau M l r v 2)) *
      Y ^ (univ.filter fun i => r i = l).card : ℕ) : ℤ) = _ := Eq.trans (by push_cast; rfl) h
  unfold zN
  rw [Nat.sub_eq]
  omega

end
end PWS
end

/-! ### `S2795/PairLaw4.lean` -/
section
/-!
# The local law from one closed check (`Law4.lean`)
-/

namespace PWS
open P512S hiding Bd G_eq LawOK LawOK.mono LawOK.take ScOK TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le WL WL_eq Wd base_ok card_wd count covZ cov_tau dig dig_le frZ frZ_le_one frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc gG gt_eq instNonemptyWd instTape law8 lawC_spec law_ok load mom mom_split mom_succ okS own_leaf own_sum pb_eq pbn pre pre_nonneg round_law rounds_ok run_sound sT_le scQ scQ_ok scr step_ok sum_ind tau tau_cap tau_le tw two_moments wgt zN zN_eq zp_eq

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

open Finset
open P512L hiding TT ckT cka gt lawC pb pt pts sT
open PWL
open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_sum pack_lt pack_congr)
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const)
open ShrincsGolfCandidate.M167_2832.SplitLocal (fN f1 f2 f3 get fo mp tab ac fN_eq f1_eq f2_eq f3_eq)

/-- The score of `T` covered words is `sT T`. -/
def ScOK (sc : ℚ → ℕ) : Prop := ∀ T : ℕ, 1 ≤ T → T ≤ 255 → sc ((T : ℚ) / 255) = sT T

/-- The nearest integer to `-2 log2 f`. -/
def scQ (f : ℚ) : ℕ := cl (Nat.log2 ⌊2 / f ^ 4⌋₊ / 2)

theorem scQ_ok : ScOK scQ := fun T h1 _ => by
  have e : (2 : ℚ) / ((T : ℚ) / 255) ^ 4 = ((2 * 255 ^ 4 : ℕ) : ℚ) / ((T ^ 4 : ℕ) : ℚ) := by
    have : (T : ℚ) ≠ 0 := by exact_mod_cast (by omega : T ≠ 0)
    push_cast; field_simp; norm_num
  unfold scQ
  rw [e, Nat.floor_div_eq_div]; rfl

theorem sT_le : ∀ T < 256, sT T < 12 := by decide +kernel

/-- What the check says. -/
theorem lawC_spec {m W WK q : ℕ} {K : List (List (List ℕ))} (h : lawC m W WK q K = true) {s a x e : ℕ} (hs : s ≤ q) (ha : a < 8)
    (has : a ≤ s) (hx : x ≤ s) (hax : a + x ≠ 0) (he : e < 12) :
    slot W (zN m (2 ^ W) ((2 ^ W) ^ 12) q a (s - a)) (12 * x + e) * 2 ^ 24 ≤ 255 ^ (m + a) * kd WK K s a x e := by
  unfold lawC at h
  simp only [fN_eq, f2_eq, f3_eq] at h
  have h1 := al_iff (al_iff h s (Nat.lt_succ_of_le hs)) a ha
  rw [cond_ble, if_pos has] at h1
  simp only [fN_eq] at h1
  unfold cka at h1
  simp only [fN_eq] at h1
  have h2 := al_iff h1 x (Nat.lt_succ_of_le hx)
  rw [cond_beq, if_neg (show ¬ Nat.add a x = 0 from hax)] at h2
  have h3 := Nat.le_of_ble_eq_true (al_iff h2 e he)
  have e1 : slot W (zN m (2 ^ W) ((2 ^ W) ^ 12) q a (s - a)) (12 * x + e) =
      zN m (2 ^ W) ((2 ^ W) ^ 12) q a (s - a) / ((2 ^ W) ^ 12) ^ x / (2 ^ W) ^ e % 2 ^ W := by
    unfold slot; rw [pow_add, pow_mul, Nat.div_div_eq_div_mul]
  rw [e1]
  exact h3

section
attribute [local instance 10] Classical.propDecidable
variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- Number of covered words from the thresholds. -/
noncomputable def tw (M : Finset Z) (l : Leaf) (r : Z → Leaf) (v : M → Wd) : ℕ :=
  Tc (tau M l r v 0) (tau M l r v 1) (tau M l r v 2)

theorem frZ_tw (M : Finset Z) (l : Leaf) (r : Z → Leaf) (v : M → Wd) (h : M.Nonempty ∨ ∃ i, r i = l) :
    frZ M l r v = (tw M l r v : ℚ) / 255 := by
  unfold frZ umean tw Tc
  rw [card_wd, card_filter]
  push_cast
  congr 1
  refine sum_congr rfl fun w _ => if_congr ((cov_tau M l r v w h).trans ?_) rfl rfl
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]; simp

theorem frZ_zero (M : Finset Z) (l : Leaf) (r : Z → Leaf) (v : M → Wd) (h : ¬ (M.Nonempty ∨ ∃ i, r i = l)) :
    frZ M l r v = 0 := by
  unfold frZ umean
  rw [sum_eq_zero fun w _ => if_neg fun h' => h h'.2, zero_div]

theorem gt_eq (m B T : ℕ) : gt m B T = (if T = 0 then 0 else T ^ m) * B ^ sT T := by
  cases T with
  | zero => simp [gt]
  | succ n => rw [if_neg (Nat.succ_ne_zero n)]; rfl

/-- **The local law holds for the literal `K`** if the closed check `lawC` passes. -/
theorem law_ok {sc : ℚ → ℕ} {m W WK q : ℕ} {K : List (List (List ℕ))} (hsc : ScOK sc) (hm : 1 ≤ m)
    (hW : 8 ^ q * 255 ^ 7 * 255 ^ m < 2 ^ W) (hc : lawC m W WK q K = true) : LawOK sc m q (kd WK K) := by
  intro s a x e hsq has ha hx Z _ _ M l hs hM
  set H : (Z → Leaf) → ℕ := fun r => (univ.filter fun i => r i = l).card with hH
  have hHs : ∀ r, H r ≤ s := fun r => hs ▸ card_le_univ _
  have nn : (0 : ℚ) ≤ kd WK K s a x e := Nat.cast_nonneg _
  have zero : (∀ r : Z → Leaf, ∀ v : M → Wd, (if H r = x ∧ sc (frZ M l r v) = e then frZ M l r v ^ m else 0) = 0) →
      wgt sc m M l x e * 2 ^ (3 * s + 24) ≤ kd WK K s a x e := fun h => by
    have : wgt sc m M l x e = 0 := by
      unfold wgt umean
      rw [sum_eq_zero fun r _ => by rw [sum_eq_zero fun v _ => h r v, zero_div], zero_div]
    rw [this, zero_mul]; exact nn
  have tl : ∀ r v, tw M l r v ≤ 255 := fun r v => Tc_le _ _ _
  by_cases hax : a + x = 0
  · refine zero fun r v => ?_
    split_ifs with h
    · rw [frZ_zero, zero_pow (by omega)]
      rintro (h' | ⟨i, hi⟩)
      · have := card_pos.mpr h'; omega
      · have : 0 < H r := card_pos.mpr ⟨i, by simpa using hi⟩
        omega
    · rfl
  by_cases he : e < 12
  swap
  · refine zero fun r v => ?_
    split_ifs with h
    · by_cases hn : M.Nonempty ∨ ∃ i, r i = l
      · rw [frZ_tw M l r v hn] at h ⊢
        rcases Nat.eq_zero_or_pos (tw M l r v) with h0 | h0
        · rw [h0, Nat.cast_zero, zero_div, zero_pow (by omega)]
        · have := sT_le _ (Nat.lt_succ_of_le (tl r v))
          rw [hsc _ h0 (tl r v)] at h; omega
      · rw [frZ_zero M l r v hn, zero_pow (by omega)]
    · rfl
  have spec := lawC_spec hc hsq ha has hx hax he
  let wt : (Z → Leaf) → (M → Wd) → ℕ := fun r v => if tw M l r v = 0 then 0 else tw M l r v ^ m
  let ix : (Z → Leaf) → (M → Wd) → ℕ := fun r v => 12 * H r + sT (tw M l r v)
  let z : ℕ → ℕ := fun i => ∑ r : Z → Leaf, ∑ v : M → Wd, if ix r v = i then wt r v else 0
  have wl : ∀ r v, wt r v ≤ 255 ^ m := fun r v => by
    simp only [wt]; split_ifs
    · exact Nat.zero_le _
    · exact Nat.pow_le_pow_left (tl r v) m
  have zN' : zN m (2 ^ W) ((2 ^ W) ^ 12) q a (s - a) = pack W (12 * (s + 1)) z := by
    subst hM
    rw [zN_eq m _ _ M l hs ha hsq]
    unfold pack
    simp only [z, sum_mul]
    symm
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    simp only [ite_mul, zero_mul]
    have h1 := hHs r
    have h2 := sT_le _ (Nat.lt_succ_of_le (tl r v))
    rw [sum_ite_eq, if_pos (mem_range.mpr (by simp only [ix]; omega))]
    change _ = gt m (2 ^ W) (tw M l r v) * _
    rw [gt_eq]
    simp only [wt, ix, pow_add, pow_mul, hH]
    ring
  have cL : Fintype.card (Z → Leaf) = 8 ^ s := by rw [Fintype.card_fun, Fintype.card_fin, hs]
  have cW : Fintype.card (M → Wd) = 255 ^ a := by rw [Fintype.card_fun, card_wd, Fintype.card_coe, hM]
  have zl : ∀ i, z i < 2 ^ W := fun i => by
    refine lt_of_le_of_lt ?_ hW
    calc z i ≤ ∑ _r : Z → Leaf, ∑ _v : M → Wd, 255 ^ m := sum_le_sum fun r _ => sum_le_sum fun v _ => by
          split_ifs
          · exact wl r v
          · exact Nat.zero_le _
      _ = 8 ^ s * 255 ^ a * 255 ^ m := by
          simp only [sum_const, card_univ, cL, cW, smul_eq_mul]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hsq)
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
  rw [zN', slot_pack (fun i _ => zl i) (by omega)] at spec
  have main : wgt sc m M l x e * (8 ^ s * 255 ^ a * 255 ^ m) ≤ z (12 * x + e) := by
    have e1 : wgt sc m M l x e * (8 ^ s * 255 ^ a * 255 ^ m) = ∑ r : Z → Leaf, ∑ v : M → Wd,
        (if H r = x ∧ sc (frZ M l r v) = e then frZ M l r v ^ m else 0) * 255 ^ m := by
      simp_rw [← sum_mul]
      unfold wgt umean
      rw [cL, cW, ← sum_div]
      push_cast
      rw [div_div, mul_comm ((255 : ℚ) ^ a), ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
    rw [e1]
    simp only [z]
    push_cast
    refine sum_le_sum fun r _ => sum_le_sum fun v _ => ?_
    have pos : (0 : ℚ) ≤ if ix r v = 12 * x + e then (wt r v : ℚ) else 0 := by split_ifs <;> positivity
    split_ifs at pos ⊢ with h h' h'
    · by_cases hn : M.Nonempty ∨ ∃ i, r i = l
      · rw [frZ_tw M l r v hn, div_pow, div_mul_cancel₀ _ (by positivity)]
        simp only [wt]
        split_ifs with h0
        · rw [h0, Nat.cast_zero, zero_pow (by omega)]
        · push_cast; exact le_rfl
      · rw [frZ_zero M l r v hn, zero_pow (by omega), zero_mul]; exact pos
    · by_cases hn : M.Nonempty ∨ ∃ i, r i = l
      · rw [frZ_tw M l r v hn] at h ⊢
        rcases Nat.eq_zero_or_pos (tw M l r v) with h0 | h0
        · rw [h0, Nat.cast_zero, zero_div, zero_pow (by omega), zero_mul]
        · rw [hsc _ h0 (tl r v)] at h
          exact absurd (by simp only [ix]; omega) h'
      · rw [frZ_zero M l r v hn, zero_pow (by omega), zero_mul]
    · rw [zero_mul]; exact pos
    · rw [zero_mul]
  have spec' : (z (12 * x + e) : ℚ) * 2 ^ 24 ≤ 255 ^ (m + a) * kd WK K s a x e := by exact_mod_cast spec
  have p8 : (2 : ℚ) ^ (3 * s + 24) = 8 ^ s * 2 ^ 24 := by rw [pow_add, pow_mul]; norm_num
  have hp : (0 : ℚ) < 255 ^ (m + a) := by positivity
  refine le_of_mul_le_mul_left ?_ hp
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right main (by positivity : (0 : ℚ) ≤ 2 ^ 24)).trans spec')
  rw [p8, pow_add]; ring

/-- A table for load `q` serves all smaller loads. -/
theorem LawOK.mono {sc : ℚ → ℕ} {m q q' : ℕ} {w : ℕ → ℕ → ℕ → ℕ → ℕ} (h : LawOK sc m q w) (hq : q' ≤ q) : LawOK sc m q' w :=
  fun s a x e hs ha h8 hx _ _ _ M l h1 h2 => h s a x e (hs.trans hq) ha h8 hx M l h1 h2

/-- The first `q' + 1` rows serve load `q'`. -/
theorem LawOK.take {sc : ℚ → ℕ} {m q q' W : ℕ} {K : List (List (List ℕ))} (h : LawOK sc m q (kd W K)) (hq : q' ≤ q) :
    LawOK sc m q' (kd W (K.take (q' + 1))) := fun s a x e hs ha h8 hx _ _ _ M l h1 h2 => by
  have e1 : kd W (K.take (q' + 1)) s a x e = kd W K s a x e := by
    unfold kd at3; rw [nth_take _ _ _ _ (Nat.lt_succ_of_le hs)]
  rw [e1]; exact h.mono hq s a x e hs ha h8 hx M l h1 h2

end
end PWS
end

/-! ### `S2795/PathChain.lean` -/
section
/-! # Rounds 0 and 1 on top of the middle rounds: model (`PathChain.lean`)

First owner: `w + 32 * e`, `w < n` the group and `e < g` the owner in it. `S1`, `X1`: score and value of rounds 1 to 14 for owner numbers `p`. -/
namespace PWE
open P512E hiding Bd0 Bd1 MB S0 S1 S2 Th1 X0 X1 X1_nn X2 X2_nn bd0_ok bd1_ok run0_ok run1_ok start_ok
set_option linter.unusedSectionVars false
open Finset
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_congr umean_mul_right umean_mul_left umean_nonneg umean_prod)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm umean_restrict_finset)
open P512S (Owner Leaf Pth clA clG clL shift cdv sc8)
open PWS (Tape pre load scr mom Bd instTape pre_nonneg)

section
attribute [local instance 10] Classical.propDecidable
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Leaves and words of round 1, and the middle rounds. -/
abbrev Th1 (I : Type) (k : ℕ) := (I → L16 × Om1) × (I → Tape k)
variable {k : ℕ} (ls : ℕ → ℕ) (L : ℕ → ℚ) (sc : ℚ → ℕ) (m : ℕ)
noncomputable def S2 (p : I → ℕ) (t : ℕ) (l : L16) (π : Pth k) (r : I → L16) (h : I → Tape k) : ℕ := scr sc ls k (fun i => nxO (p i) (r i)) (nxO t l) π h
noncomputable def X2 (p : I → ℕ) (t : ℕ) (l : L16) (π : Pth k) (r : I → L16) (h : I → Tape k) : ℚ :=
  pre k (fun i => nxO (p i) (r i)) (nxO t l) π h ^ m * L (load k (fun i => nxO (p i) (r i)) (nxO t l) π h)
/-- Score and value from round 1 on. -/
noncomputable def S1 (p : I → ℕ) (t : ℕ) (l : L16) (π : Pth k) (θ : Th1 I k) : ℕ :=
  sc8 (scE 255) (oM p t).card (shr dg1 p t l (fun i => (θ.1 i).1) fun i => (θ.1 i).2) + S2 ls sc p t l π (fun i => (θ.1 i).1) θ.2
noncomputable def X1 (p : I → ℕ) (t : ℕ) (l : L16) (π : Pth k) (θ : Th1 I k) : ℚ :=
  shr dg1 p t l (fun i => (θ.1 i).1) (fun i => (θ.1 i).2) ^ m * X2 L m p t l π (fun i => (θ.1 i).1) θ.2
/-- Score and value of all rounds: `z` holds the owners in the group and the words of round 0. -/
noncomputable def S0 {n g : ℕ} (w : I → Fin n) (tw : Fin n) (te : Fin g) (l0 l : L16) (π : Pth k) (r : I → L16) (z : I → Fin g × Om0) (θ : Th1 I k) : ℕ :=
  sc8 (scE 255) (oM (fun i => ow0' (w i) (z i).1) (ow0' tw te)).card (shr dg0 (fun i => ow0' (w i) (z i).1) (ow0' tw te) l0 r fun i => (z i).2) +
    S1 ls sc (fun i => nx (w i) (r i)) (nx tw l0) l π θ
noncomputable def X0 {n g : ℕ} (w : I → Fin n) (tw : Fin n) (te : Fin g) (l0 l : L16) (π : Pth k) (r : I → L16) (z : I → Fin g × Om0) (θ : Th1 I k) : ℚ :=
  shr dg0 (fun i => ow0' (w i) (z i).1) (ow0' tw te) l0 r (fun i => (z i).2) ^ m * X1 L m (fun i => nx (w i) (r i)) (nx tw l0) l π θ

/-- `U` bounds the moment from round 1 on, by owner load (at most 8), rest of the group, rest of the class modulo 4. -/
def Bd1 (I : Type) [Fintype I] [DecidableEq I] (ls : ℕ → ℕ) (L : ℕ → ℚ) (sc : ℚ → ℕ) (m J n E k : ℕ) (U : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (p : I → ℕ) (t : ℕ), (∀ i, p i < 512) → t < 512 → ∀ (l : L16) (π : Pth k), ∀ i < n, umean (Th1 I k) (fun θ => if min (S1 ls sc p t l π θ) J = i then X1 L m p t l π θ else 0) * 2 ^ E ≤
    U (min (cm 512 p t).card 8) ((cm 32 p t).card - min (cm 512 p t).card 8) (cm 4 p t \ cm 32 p t).card i
/-- The same with round 0, by group size and rest of the parity class. -/
def Bd0 (I : Type) [Fintype I] [DecidableEq I] (ls : ℕ → ℕ) (L : ℕ → ℚ) (sc : ℚ → ℕ) (m J n E k ng g : ℕ) (U : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (w : I → Fin ng) (tw : Fin ng) (te : Fin g) (l0 l : L16) (π : Pth k), ∀ i < n,
    umean (I → L16) (fun r => umean (I → Fin g × Om0) fun z => umean (Th1 I k) fun θ => if min (S0 ls sc w tw te l0 l π r z θ) J = i then X0 L m w tw te l0 l π r z θ else 0) * 2 ^ E ≤
    U (cm 32 (fun i => (w i).val) tw.val).card (cm 2 (fun i => (w i).val) tw.val \ cm 32 (fun i => (w i).val) tw.val).card i

variable {ls L sc m}
theorem X2_nn (hL : ∀ a, 0 ≤ L a) (p : I → ℕ) (t : ℕ) (l : L16) (π : Pth k) (r : I → L16) (h : I → Tape k) : 0 ≤ X2 L m p t l π r h := mul_nonneg (pow_nonneg (pre_nonneg _ _ _ _ _) m) (hL _)
theorem X1_nn (hL : ∀ a, 0 ≤ L a) (p : I → ℕ) (t : ℕ) (l : L16) (π : Pth k) (θ : Th1 I k) : 0 ≤ X1 L m p t l π θ := mul_nonneg (fa8_ge _ _ _ _ _ _).2 (X2_nn hL _ _ _ _ _ _)

/-- **Round 1.** -/
theorem bd1_ok {q J n E : ℕ} (hI : Fintype.card I = q) (hn : n = J ∨ n = J + 1) (hL : ∀ a, 0 ≤ L a) {w : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (lw : ∀ {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : L16), ∀ s ≤ q, Fintype.card Z = s → ∀ x e, x + e ≤ s → ∀ d, lwU dg1 m (scE 255) 8 M l x e d * (16 ^ s * 2 ^ 32) ≤ (w s (min M.card 8) x e d : ℕ))
    (top : ∀ s c x e d, 15 < d → w s c x e d = 0) {U : ℕ → ℕ → ℕ → ℕ → ℕ} (hU : Bd I sc ls L m J n E k U) : Bd1 I ls L sc m J n E k fun c b h => U1F J n q w U 1 (c + b) c h := by
  intro p t hp ht l π i hi
  have sub := sub32 (c := 4) (by norm_num) p t
  have c3 := card3 sub
  have hM := card_oM hp ht
  have hMs : (oM p t).card ≤ (cm 32 p t).card := (card_le_univ _).trans (by rw [Fintype.card_coe])
  have st := step16 (I := I) (Λ := oM p t → Om1) (Θ := I → Tape k) 8 l (t := 1) (by revert l; decide +kernel) (by norm_num) sub rfl rfl rfl (c3.trans hI) hn (E := E)
    (fun r z => fa8 dg1 m (oM p t) l r z) (fun r z => (fa8_ge _ _ _ _ _ _).2.trans (fa8_ge _ _ _ _ _ _).1) (fun r z => sc8 (scE 255) (oM p t).card (fr4 dg1 (oM p t) l r z))
    (fun r h => S2 ls sc p t l π r h) (fun r h => X2 L m p t l π r h) (X2_nn hL p t l π)
    (w := w (cm 32 p t).card (min (oM p t).card 8)) (fun x e hx d => lw (oM p t) l _ (by omega) (Fintype.card_coe _) x e hx d) (fun x e _ d hd => top _ _ _ _ _ hd)
    (U := fun x j k => U (min x 8) (x - min x 8 + j) k) (fun r i hi => by
      have h := hU (fun i => nxO (p i) (r i)) (nxO t l) π i hi
      obtain ⟨a, b, c⟩ := cls_vl (fun i => nxO (p i) (r i)) (nxO t l)
      simp only [vl_nxO] at a b c
      obtain ⟨a', b', c'⟩ := state1 p t r l
      rw [a, b, c, a', b', c'] at h
      refine (mul_le_mul_of_nonneg_right (le_of_eq (umean_congr fun θ => by
        by_cases hc : min (S2 ls sc p t l π r θ) J = i
        · rw [if_pos hc]; exact (if_pos hc).symm
        · rw [if_neg hc]; exact (if_neg hc).symm)) (by positivity)).trans (h.trans (le_of_eq ?_))
      congr 2
      · omega
      · omega) hi
  beta_reduce
  unfold U1F
  rw [← hM, show min (oM p t).card 8 + ((cm 32 p t).card - min (oM p t).card 8) = (cm 32 p t).card by omega, show q - (cm 32 p t).card - (cm 4 p t \ cm 32 p t).card = ((cm 4 p t)ᶜ).card by omega]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) st
  have e1 : umean (Th1 I k) (fun θ => if min (S1 ls sc p t l π θ) J = i then X1 L m p t l π θ else 0) = umean (I → L16) fun r => umean (I → Om1) fun v => umean (I → Tape k) fun h =>
      if min (sc8 (scE 255) (oM p t).card (shr dg1 p t l r v) + S2 ls sc p t l π r h) J = i then shr dg1 p t l r v ^ m * X2 L m p t l π r h else 0 := by
    rw [umean_prod, ← ShrincsGolfCandidate.M167_2832.OccFirewall.umean_equiv (ShrincsGolfCandidate.M167_2832.OccDPBridge.funProdEquiv I L16 Om1).symm, umean_prod]; rfl
  rw [e1]
  refine umean_mono fun r => ?_
  rw [← umean_restrict_finset (oM p t) (A := Om1), ← umean_restrict_finset (cm 32 p t) (A := Om1)]
  refine umean_mono fun v => umean_mono fun h => ?_
  change (if min (sc8 (scE 255) (oM p t).card (shr dg1 p t l r v) + S2 ls sc p t l π r h) J = i then _ else _) ≤ if min (sc8 (scE 255) (oM p t).card (shr dg1 p t l r v) + S2 ls sc p t l π r h) J = i then _ else _
  split_ifs
  · exact mul_le_mul_of_nonneg_right (fa8_ge _ _ _ _ _ _).1 (X2_nn hL _ _ _ _ _ _)
  · exact le_rfl

/-- **Round 0.** -/
theorem bd0_ok {q J n E ng g : ℕ} (hI : Fintype.card I = q) (hg : ng ≤ 32) (hg2 : g = 1 ∨ g = 2) (hn : n = J ∨ n = J + 1) (hL : ∀ a, 0 ≤ L a) {w0 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (lw : ∀ {g : ℕ} (e0 : Fin g) (Z : Type) [Fintype Z] [DecidableEq Z] (l : L16), g = 1 ∨ g = 2 → ∀ s ≤ q, Fintype.card Z = s → ∀ x e, x + e ≤ s → ∀ d, lwG dg0 m (scE 255) 4 e0 Z l x e d * (16 ^ s * 2 ^ 32) ≤ (w0 s (g - 1) x e d : ℕ))
    (top : ∀ s c x e d, 15 < d → w0 s c x e d = 0) {U : ℕ → ℕ → ℕ → ℕ → ℕ} (hU : Bd1 I ls L sc m J n E k U) : Bd0 I ls L sc m J n E k ng g fun s h => U1F J n q w0 U 3 s (g - 1) h := by
  intro w tw te l0 l π i hi
  set p : I → ℕ := fun i => (w i).val with hp
  set t : ℕ := tw.val with ht
  have sub := sub32 (c := 2) (by norm_num) p t
  have c3 := card3 sub
  have ne : Nonempty (Fin g) := ⟨te⟩
  set M : (cm 32 p t → Fin g × Om0) → Finset (cm 32 p t) := fun z => univ.filter fun i => (z i).1 = te with hM
  have st := step16 (I := I) (Λ := cm 32 p t → Fin g × Om0) (Θ := Th1 I k) 4 l0 (t := 3) (by revert l0; decide +kernel) (by norm_num) sub rfl rfl rfl (c3.trans hI) hn (E := E)
    (fun r z => fa8 dg0 m (M z) l0 r fun i => (z i.val).2) (fun r z => (fa8_ge _ _ _ _ _ _).2.trans (fa8_ge _ _ _ _ _ _).1) (fun r z => sc8 (scE 255) (M z).card (fr4 dg0 (M z) l0 r fun i => (z i.val).2))
    (fun r θ => S1 ls sc (fun i => nx (p i) (r i)) (nx t l0) l π θ) (fun r θ => X1 L m (fun i => nx (p i) (r i)) (nx t l0) l π θ) (fun r => X1_nn hL _ _ l π)
    (w := w0 (cm 32 p t).card (g - 1)) (fun x e hx d => by
      refine le_trans (mul_le_mul_of_nonneg_right (le_of_eq ?_) (by positivity)) (lw te (cm 32 p t) l0 hg2 _ (by omega) (Fintype.card_coe _) x e hx d)
      unfold lwG lwU
      rw [umean_comm]
      rw [← ShrincsGolfCandidate.M167_2832.OccFirewall.umean_equiv (ShrincsGolfCandidate.M167_2832.OccDPBridge.funProdEquiv (cm 32 p t) (Fin g) Om0).symm, umean_prod]
      refine umean_congr fun c => ?_
      rw [umean_comm]
      refine umean_congr fun r => ?_
      refine Eq.trans ?_ (umean_restrict_finset (univ.filter fun i => c i = te) (A := Om0) _)
      rfl) (fun x e _ d hd => top _ _ _ _ _ hd)
    (U := fun x j k => U (min x 8) (x - min x 8 + j) k) (fun r i hi => by
      have h := hU (fun i => nx (p i) (r i)) (nx t l0) (fun _ => nx_lt _ _) (nx_lt _ _) l π i hi
      obtain ⟨a', b', c'⟩ := state0 p t r l0
      have d' := card_sdiff_add_card_eq_card (sub32 (c := 4) (by norm_num) (fun i => nx (p i) (r i)) (nx t l0))
      rw [a', b'] at h
      refine h.trans (le_of_eq ?_)
      congr 2
      · omega
      · omega) hi
  beta_reduce
  unfold U1F
  rw [show q - (cm 32 p t).card - (cm 2 p t \ cm 32 p t).card = ((cm 2 p t)ᶜ).card by omega]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) st
  refine umean_mono fun r => ?_
  rw [← umean_restrict_finset (cm 32 p t) (A := Fin g × Om0)]
  refine umean_mono fun z => umean_mono fun θ => ?_
  obtain ⟨a, b⟩ := oM_eq hg w tw te (fun i => (z i).1) rfl dg0 l0 r fun i => (z i).2
  unfold S0 X0
  rw [a, b]
  change (if min (sc8 (scE 255) (M fun i => z i.val).card (fr4 dg0 (M fun i => z i.val) l0 (fun i => r i.val) fun i => (z i.val.val).2) + _) J = i then _ else _) ≤ if min (sc8 (scE 255) (M fun i => z i.val).card (fr4 dg0 (M fun i => z i.val) l0 (fun i => r i.val) fun i => (z i.val.val).2) + _) J = i then _ else _
  split_ifs
  · exact mul_le_mul_of_nonneg_right (fa8_ge dg0 m (M fun i => z i.val) l0 (fun i => r i.val) fun i => (z i.val.val).2).1 (X1_nn hL _ _ _ _ _)
  · exact le_rfl
end
end PWE
end

/-! ### `S2795/PathStart.lean` -/
section
/-! # The programs of rounds 0 and 1 and the start sums bound the model (`PathStart.lean`) -/
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
namespace PWE
open P512E hiding Bd0 Bd1 MB S0 S1 S2 Th1 X0 X1 X1_nn X2 X2_nn bd0_ok bd1_ok run0_ok run1_ok start_ok
set_option linter.unusedSectionVars false
open Finset
open ShrincsGolfCandidate.M167_2832.SplitFast (force force_eq force1 force1_eq force2 force2_eq nth mp mp_eq nth_map cond_ble)
open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_congr pack_append pack_mod pack_div)
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_congr umean_mul_right umean_mul_left umean_nonneg umean_sum)
open P512S (rl rl_congr rl_succ force3_eq pack_casting cdv)
open PWS (Bd)

/-! ### Programs -/

theorem run1_ok {p W Pw J q M : ℕ} (hp : p ≤ 1) (H : WOK (p + 1) W Pw q) (hM : 2 ^ (4 * q + 33) * M + 2 ^ (4 * q + 32) < 2 ^ W) {U : ℕ → ℕ → ℕ → ℕ → ℕ} (hU : ∀ c b k, ∑ i ∈ range (J + p), U c b k i ≤ M)
    {V : List (List (List ℕ))} (hV : RepE q V fun c b k => pkD W (J + p) (U c b k)) : ∃ V' U', (∀ k, run1 p W Pw J q (O1 (p + 1) W 0) (O1 (p + 1) W 1) V k = k V') ∧ RepE q V' (fun c b k => pkD W (J + p) (U' c b k)) ∧
      (∀ c b k, ∑ i ∈ range (J + p), U' c b k i ≤ 2 * M + (J + p)) ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = q → ∀ {ls : ℕ → ℕ} {L : ℕ → ℚ} {sc : ℚ → ℕ} {E k : ℕ}, (∀ a, 0 ≤ L a) → Bd I sc ls L (p + 1) J (J + p) E k U → Bd1 I ls L sc (p + 1) J (J + p) E k U' := by
  obtain ⟨K, w, h1, h2, h3⟩ := lw1_ok H
  have hW : 0 < W := by have := H.wd; omega
  have N : ∀ s c h o, s + h + o = q → c < min s 8 + 1 → _ := fun s c h o hs hc => newE_eq (t := 1) (c := c) hp hW (by norm_num) hs hM (h2.mass s (by omega) c hc) (κ := fun s c x e => pkD W 16 (w s c x e)) (fun _ _ _ => rfl) hU
  refine ⟨rl (min q 8 + 1) fun c => rl (q - c + 1) fun b => rl (q - c - b + 1) fun h => pkD W (J + p) (U1G J (J + p) q w U c b h), U1G J (J + p) q w U, fun k => ?_, rfl, fun c b h => ?_, fun {I} _ _ hI {ls L sc E k} hL hB p' t hp' ht l π i hi => ?_⟩
  · unfold run1
    rw [rdE_eq, h1]
    refine (rndE_eq h2.sh _ 1 hV _).trans ((force3_eq _ _).trans (congrArg k ?_))
    refine (arr_rep (q := q) fun s c h o => newE (rdF p W J (4 * q + 32)) 1 (fun s c x e => pkD W 16 (w s c x e)) (fun c b k => pkD W (J + p) (U c b k)) s c h o).trans ?_
    refine rl_congr rfl fun c hc => rl_congr rfl fun b hb => rl_congr rfl fun h hh => ?_
    refine (N (c + b) c h (q - (c + b) - h) (by omega) (by omega)).1.trans ?_
    refine pkD_congr fun i _ => ?_
    unfold U1G; rw [if_pos (by omega)]; rfl
  · unfold U1G
    split_ifs with hr
    · exact (N (c + b) c h (q - (c + b) - h) (by omega) (by omega)).2
    · simp
  · refine (bd1_ok hI (by omega) hL h3 h2.top hB p' t hp' ht l π i hi).trans (le_of_eq ?_)
    have e1 := card3 (sub32 (c := 4) (by norm_num) p' t)
    have e2 := card_oM hp' ht
    have e3 : (oM p' t).card ≤ (cm 32 p' t).card := (card_le_univ _).trans (by rw [Fintype.card_coe])
    unfold U1G; rw [if_pos (by omega)]

theorem run0_ok {p W Pw J q M : ℕ} (hp : p ≤ 1) (H : WOK (p + 1) W Pw q) (hM : 2 ^ (4 * q + 33) * M + 2 ^ (4 * q + 32) < 2 ^ W) {U : ℕ → ℕ → ℕ → ℕ → ℕ} (hU : ∀ c b k, ∑ i ∈ range (J + p), U c b k i ≤ M)
    {V : List (List (List ℕ))} (hV : RepE q V fun c b k => pkD W (J + p) (U c b k)) : ∃ U' : ℕ → ℕ → ℕ → ℕ → ℕ,
      (∀ k, run0 p W Pw J q (O0 (p + 1) W 0) (O0 (p + 1) W 1) V k = k (rl (q + 1) fun h => rl (q - h + 1) fun o => rl 2 fun c => pkD W (J + p) (U' c (q - h - o) h))) ∧
      (∀ c < 2, ∀ s h, s + h ≤ q → ∑ i ∈ range (J + p), U' c s h i ≤ 2 * M + (J + p)) ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = q → ∀ {ls : ℕ → ℕ} {L : ℕ → ℚ} {sc : ℚ → ℕ} {E k ng g : ℕ}, ng ≤ 32 → g = 1 ∨ g = 2 → (∀ a, 0 ≤ L a) → Bd1 I ls L sc (p + 1) J (J + p) E k U → Bd0 I ls L sc (p + 1) J (J + p) E k ng g (U' (g - 1)) := by
  obtain ⟨K, w, h1, h2, h3⟩ := lw0_ok H
  have hW : 0 < W := by have := H.wd; omega
  have N : ∀ s c h o, s + h + o = q → c < 2 → _ := fun s c h o hs hc => newE_eq (t := 3) (c := c) hp hW (by norm_num) hs hM (h2.mass s (by omega) c hc) (κ := fun s c x e => pkD W 16 (w s c x e)) (fun _ _ _ => rfl) hU
  refine ⟨fun c s h => U1F J (J + p) q w U 3 s c h, fun k => ?_, fun c hc s h hs => (N s c h (q - s - h) (by omega) hc).2, fun {I} _ _ hI {ls L sc E k ng g} h32 hg hL hB => bd0_ok hI h32 hg (by omega) hL h3 h2.top hB⟩
  unfold run0
  rw [rdE_eq, h1]
  refine (rndE_eq h2.sh _ 3 hV _).trans (congrArg k ?_)
  refine rl_congr rfl fun h hh => rl_congr rfl fun o ho => rl_congr rfl fun c hc => ?_
  refine (N (q - h - o) c h o (by omega) hc).1.trans ?_
  beta_reduce
  unfold U1F; rw [show q - (q - h - o) - h = o by omega]

/-! ### Start sums -/

section
attribute [local instance 10] Classical.propDecidable

variable {I : Type} [Fintype I] [DecidableEq I]
/-- **Model bound**: mean over all signatures of the values whose score satisfies `P`, for every target. -/
def MB (I : Type) [Fintype I] [DecidableEq I] (ls : ℕ → ℕ) (L : ℕ → ℚ) (sc : ℚ → ℕ) (m k ng g : ℕ) (P : ℕ → Prop) (B : ℚ) : Prop := ∀ (tw : Fin ng) (te : Fin g) (l0 l : L16) (π : P512S.Pth k),
  umean (I → Fin ng) (fun w => umean (I → L16) fun r => umean (I → Fin g × Om0) fun z => umean (Th1 I k) fun θ => if P (S0 ls sc w tw te l0 l π r z θ) then X0 L m w tw te l0 l π r z θ else 0) ≤ B

/-- **The start sum bounds the model**: classes `a, ..., a + cn - 1`. -/
theorem start_ok {W q n J E ng g n2 n3 lo cn c M m k : ℕ} (hng : NG ng n2 n3) (hI : Fintype.card I = q) (hn : n = J ∨ n = J + 1) (hlo : lo + cn ≤ n) (hc : c = g - 1) (hc2 : c < 2) {U' : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hM : M < 2 ^ W - 1) (mass : ∀ s h, s + h ≤ q → ∑ i ∈ range n, U' c s h i ≤ M) {ls : ℕ → ℕ} {L : ℕ → ℚ} {sc : ℚ → ℕ} (hL : ∀ a, 0 ≤ L a) (hB : Bd0 I ls L sc m J n E k ng g (U' c)) {P : ℕ → Prop}
    (hP : ∀ z, P z → n - lo - cn ≤ min z J ∧ min z J < n - lo) :
    MB I ls L sc m k ng g P ((fin W q c n2 n3 lo cn (rl (q + 1) fun h => rl (q - h + 1) fun o => rl 2 fun c => pkD W n (U' c (q - h - o) h)) : ℕ) / ((ng : ℚ) ^ q * 2 ^ E)) := by
  set F : ℕ → ℕ → ℕ := fun s h => ∑ i ∈ range cn, U' c s h (n - lo - cn + i) with hF
  have e1 : fin W q c n2 n3 lo cn (rl (q + 1) fun h => rl (q - h + 1) fun o => rl 2 fun c => pkD W n (U' c (q - h - o) h)) = ((TP 1 n2 n3)^[q] F) 0 0 := by
    unfold fin coll
    simp only [force_eq, force2_eq]
    rw [← start_eq, tb_rl]
    congr 1
    refine rl_congr rfl fun s hs => ?_
    rw [tb_rl]
    have hs' : s ≤ q := Nat.lt_succ_iff.mp hs
    refine rl_congr rfl fun h hh => ?_
    have hh' : h ≤ q - s := Nat.lt_succ_iff.mp hh
    simp only [Nat.sub_eq]
    rw [nth_rl _ _ (by omega), nth_rl _ _ (by omega), nth_rl _ _ hc2, show q - h - (q - s - h) = s by omega]
    exact ssum_ok hlo (lt_of_le_of_lt (mass s h (by omega)) hM)
  intro tw te l0 l π
  have ne : NeZero ng := ⟨hng.pos.ne'⟩
  have s := start_gen (I := I) 1 n2 tw (fun s h => (F s h : ℚ)) (hng.a tw) (hng.b tw)
  have e3 : ((ng : ℚ) - (1 : ℕ) - n2) = n3 := by rw [← hng.c]; push_cast; ring
  rw [hI, e3, TP_mean _ _ _ _ hng.pos.ne'] at s
  rw [e1, ← div_div, ← s, le_div_iff₀ (by positivity), ← umean_mul_right]
  refine umean_mono fun w => ?_
  have b := hB w tw te l0 l π
  have X0n : ∀ r z θ, 0 ≤ X0 L m w tw te l0 l π r z θ := fun r z θ => mul_nonneg (fa8_ge _ _ _ _ _ _).2 (X1_nn hL _ _ _ _ _)
  simp only [hF]
  push_cast
  refine le_trans (mul_le_mul_of_nonneg_right (c := ∑ i ∈ range cn, umean (I → L16) (fun r => umean (I → Fin g × Om0) fun z => umean (Th1 I k) fun θ => if min (S0 ls sc w tw te l0 l π r z θ) J = n - lo - cn + i then X0 L m w tw te l0 l π r z θ else 0)) ?_ (show (0 : ℚ) ≤ 2 ^ E by positivity)) ?_
  · rw [← umean_sum]
    refine umean_mono fun r => ?_
    rw [← umean_sum]
    refine umean_mono fun z => ?_
    rw [← umean_sum]
    refine umean_mono fun θ => ?_
    have nn : ∀ i ∈ range cn, 0 ≤ if min (S0 ls sc w tw te l0 l π r z θ) J = n - lo - cn + i then X0 L m w tw te l0 l π r z θ else 0 := fun i _ => by split_ifs; exacts [X0n r z θ, le_rfl]
    split_ifs with hh
    · obtain ⟨h1, h2⟩ := hP _ hh
      refine le_trans (le_of_eq ?_) (single_le_sum nn (mem_range.mpr (show min (S0 ls sc w tw te l0 l π r z θ) J - (n - lo - cn) < cn by omega)))
      exact (if_pos (by omega)).symm
    · exact sum_nonneg nn
  · rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [mem_range] at hi
    exact b (n - lo - cn + i) (by omega)
end
end PWE
end
