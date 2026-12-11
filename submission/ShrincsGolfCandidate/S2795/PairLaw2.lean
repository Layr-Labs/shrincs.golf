import ShrincsGolfCandidate.S2795.PairLaw1
import ShrincsGolfCandidate.S2795.PairSound
namespace P512S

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

theorem ag0 (l x : Leaf) : agree 0 l x := by
  have := l.isLt; have := x.isLt
  unfold agree; rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]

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

theorem tele1 (f : ℕ → ℤ) : ∀ n s, s ≤ n → ∑ a ∈ range n, (f a - f (a + 1)) * ind (s ≤ a) = f s - f n
  | 0, s, h => by obtain rfl : s = 0 := by omega
                  simp
  | n + 1, s, h => by
    rw [sum_range_succ]
    rcases Nat.lt_or_ge n s with h1 | h1
    · obtain rfl : s = n + 1 := by omega
      rw [ind_f (by omega), sum_eq_zero fun a ha => by rw [ind_f (by rw [mem_range] at ha; omega), mul_zero]]; ring
    · rw [tele1 f n s h1, ind_t h1]; ring

theorem mob (g : ℕ → ℕ → ℕ → ℤ) {n0 n1 n2 : ℕ} (h0 : ∀ b c, g n0 b c = 0) (h1 : ∀ a c, g a n1 c = 0)
    (h2 : ∀ a b, g a b n2 = 0) {x y z : ℕ} (hx : x ≤ n0) (hy : y ≤ n1) (hz : z ≤ n2) :
    g x y z = ∑ a ∈ range n0, ∑ b ∈ range n1, ∑ c ∈ range n2, nu g a b c * (ind (x ≤ a) * ind (y ≤ b) * ind (z ≤ c)) := by
  let g1 := fun a b c => g a b c - g (a + 1) b c
  let g2 := fun a b c => g1 a b c - g1 a (b + 1) c
  have e : ∀ a b c, nu g a b c = g2 a b c - g2 a b (c + 1) := fun a b c => by simp only [nu, g1, g2]; ring
  have s2 : ∀ a b, ∑ c ∈ range n2, nu g a b c * (ind (x ≤ a) * ind (y ≤ b) * ind (z ≤ c)) =
      (g1 a b z - g1 a (b + 1) z) * ind (y ≤ b) * ind (x ≤ a) := fun a b => by
    have := tele1 (g2 a b) n2 z hz
    simp_rw [e, fun c => show (g2 a b c - g2 a b (c + 1)) * (ind (x ≤ a) * ind (y ≤ b) * ind (z ≤ c)) =
      ((g2 a b c - g2 a b (c + 1)) * ind (z ≤ c)) * (ind (x ≤ a) * ind (y ≤ b)) by ring]
    rw [← sum_mul, this]
    simp only [g2, g1, h2]; ring
  have s1 : ∀ a, ∑ b ∈ range n1, (g1 a b z - g1 a (b + 1) z) * ind (y ≤ b) * ind (x ≤ a) =
      (g a y z - g (a + 1) y z) * ind (x ≤ a) := fun a => by
    rw [← sum_mul, tele1 (fun b => g1 a b z) n1 y hy]
    simp only [g1, h1]; ring
  rw [sum_congr rfl fun a _ => (sum_congr rfl fun b _ => s2 a b).trans (s1 a), tele1 (fun a => g a y z) n0 x hx, h0, sub_zero]

variable {Z : Type} [Fintype Z] [DecidableEq Z]

theorem prod_split (M : Finset Z) (f : Z → ℤ) : ∏ i, f i = (∏ i : M, f i) * ∏ i : {i // i ∉ M}, f i := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ M) f]
  congr! 1
  congr 1; congr 1; exact Subsingleton.elim _ _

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
end P512S
