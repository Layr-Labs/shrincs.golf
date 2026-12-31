import ShrincsGolfCandidate.S2795.PairLaw4
import ShrincsGolfCandidate.S2795.PathStart
import ShrincsGolfCandidate.Match.CodeWTA
set_option debug.skipKernelTC true
set_option Elab.async false
section
namespace PWS
open P512S hiding Bd G_eq LawOK LawOK.mono LawOK.take ScOK TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le WL WL_eq Wd base_ok card_wd count covZ cov_tau dig dig_le frZ frZ_le_one frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc gG gt_eq instNonemptyWd instTape law8 lawC_spec law_ok load mom mom_split mom_succ okS own_leaf own_sum pb_eq pbn pre pre_nonneg round_law rounds_ok run_sound sT_le scQ scQ_ok scr step_ok sum_ind tau tau_cap tau_le tw two_moments wgt zN zN_eq zp_eq
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
open Finset
theorem dig_le : ∀ (w : Wd) (j : Fin 3), dig w j ≤ cp j := by decide +kernel
def Tc (a b c : ℕ) : ℕ := (univ.filter fun w : Wd => dig w 0 < a ∧ dig w 1 < b ∧ dig w 2 < c).card
def pbn (a b c : ℕ) : ℕ :=
  (if 8 < a then 4 * Tc 9 9 7 else 0) + (if 8 < b then 2 * Tc a 9 7 else 0) + (if 6 < c then Tc a b 7 else 0)
section
attribute [local instance 10] Classical.propDecidable
variable {Z : Type} [Fintype Z] [DecidableEq Z]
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
variable {Z : Type} [Fintype Z] [DecidableEq Z]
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
section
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
section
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
def ScOK (sc : ℚ → ℕ) : Prop := ∀ T : ℕ, 1 ≤ T → T ≤ 255 → sc ((T : ℚ) / 255) = sT T
def scQ (f : ℚ) : ℕ := cl (Nat.log2 ⌊2 / f ^ 4⌋₊ / 2)
section
attribute [local instance 10] Classical.propDecidable
variable {Z : Type} [Fintype Z] [DecidableEq Z]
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
end
end PWS
end
section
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
abbrev Th1 (I : Type) (k : ℕ) := (I → L16 × Om1) × (I → Tape k)
variable {k : ℕ} (ls : ℕ → ℕ) (L : ℕ → ℚ) (sc : ℚ → ℕ) (m : ℕ)
noncomputable def S2 (p : I → ℕ) (t : ℕ) (l : L16) (π : Pth k) (r : I → L16) (h : I → Tape k) : ℕ := scr sc ls k (fun i => nxO (p i) (r i)) (nxO t l) π h
noncomputable def X2 (p : I → ℕ) (t : ℕ) (l : L16) (π : Pth k) (r : I → L16) (h : I → Tape k) : ℚ :=
  pre k (fun i => nxO (p i) (r i)) (nxO t l) π h ^ m * L (load k (fun i => nxO (p i) (r i)) (nxO t l) π h)
noncomputable def S1 (p : I → ℕ) (t : ℕ) (l : L16) (π : Pth k) (θ : Th1 I k) : ℕ :=
  sc8 (scE 255) (oM p t).card (shr dg1 p t l (fun i => (θ.1 i).1) fun i => (θ.1 i).2) + S2 ls sc p t l π (fun i => (θ.1 i).1) θ.2
noncomputable def X1 (p : I → ℕ) (t : ℕ) (l : L16) (π : Pth k) (θ : Th1 I k) : ℚ :=
  shr dg1 p t l (fun i => (θ.1 i).1) (fun i => (θ.1 i).2) ^ m * X2 L m p t l π (fun i => (θ.1 i).1) θ.2
noncomputable def S0 {n g : ℕ} (w : I → Fin n) (tw : Fin n) (te : Fin g) (l0 l : L16) (π : Pth k) (r : I → L16) (z : I → Fin g × Om0) (θ : Th1 I k) : ℕ :=
  sc8 (scE 255) (oM (fun i => ow0' (w i) (z i).1) (ow0' tw te)).card (shr dg0 (fun i => ow0' (w i) (z i).1) (ow0' tw te) l0 r fun i => (z i).2) +
    S1 ls sc (fun i => nx (w i) (r i)) (nx tw l0) l π θ
noncomputable def X0 {n g : ℕ} (w : I → Fin n) (tw : Fin n) (te : Fin g) (l0 l : L16) (π : Pth k) (r : I → L16) (z : I → Fin g × Om0) (θ : Th1 I k) : ℚ :=
  shr dg0 (fun i => ow0' (w i) (z i).1) (ow0' tw te) l0 r (fun i => (z i).2) ^ m * X1 L m (fun i => nx (w i) (r i)) (nx tw l0) l π θ
def Bd1 (I : Type) [Fintype I] [DecidableEq I] (ls : ℕ → ℕ) (L : ℕ → ℚ) (sc : ℚ → ℕ) (m J n E k : ℕ) (U : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (p : I → ℕ) (t : ℕ), (∀ i, p i < 512) → t < 512 → ∀ (l : L16) (π : Pth k), ∀ i < n, umean (Th1 I k) (fun θ => if min (S1 ls sc p t l π θ) J = i then X1 L m p t l π θ else 0) * 2 ^ E ≤
    U (min (cm 512 p t).card 8) ((cm 32 p t).card - min (cm 512 p t).card 8) (cm 4 p t \ cm 32 p t).card i
def Bd0 (I : Type) [Fintype I] [DecidableEq I] (ls : ℕ → ℕ) (L : ℕ → ℚ) (sc : ℚ → ℕ) (m J n E k ng g : ℕ) (U : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (w : I → Fin ng) (tw : Fin ng) (te : Fin g) (l0 l : L16) (π : Pth k), ∀ i < n,
    umean (I → L16) (fun r => umean (I → Fin g × Om0) fun z => umean (Th1 I k) fun θ => if min (S0 ls sc w tw te l0 l π r z θ) J = i then X0 L m w tw te l0 l π r z θ else 0) * 2 ^ E ≤
    U (cm 32 (fun i => (w i).val) tw.val).card (cm 2 (fun i => (w i).val) tw.val \ cm 32 (fun i => (w i).val) tw.val).card i
variable {ls L sc m}
end
end PWE
end
section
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
section
attribute [local instance 10] Classical.propDecidable
variable {I : Type} [Fintype I] [DecidableEq I]
def MB (I : Type) [Fintype I] [DecidableEq I] (ls : ℕ → ℕ) (L : ℕ → ℚ) (sc : ℚ → ℕ) (m k ng g : ℕ) (P : ℕ → Prop) (B : ℚ) : Prop := ∀ (tw : Fin ng) (te : Fin g) (l0 l : L16) (π : P512S.Pth k),
  umean (I → Fin ng) (fun w => umean (I → L16) fun r => umean (I → Fin g × Om0) fun z => umean (Th1 I k) fun θ => if P (S0 ls sc w tw te l0 l π r z θ) then X0 L m w tw te l0 l π r z θ else 0) ≤ B
end
end PWE
end
