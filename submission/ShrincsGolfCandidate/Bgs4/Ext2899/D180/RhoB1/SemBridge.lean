import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.Unroll
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.Pack
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.Sem

/-!
# RHO-B1 · bridge from the evaluator semantics to the `Finset` table definitions

* `zv`: signed value of a `(pos, neg)` pair; additive, `zv (sgc m p) = (−1)^m · zv p`.
* `sum_keptRanks`: sums over `keptRanks : Finset (Fin BGS_N)` are sums over `keptList`.
* `cnt_aS`, `Dsum_univ`, `fsGet_Fsum`, `Dc_sub_Fc`: the counting quantities of `Phi_unroll` are the
  `Ac`, `Dc`, `Fc`, `D62c` of `Sem.lean`.
Kernel-checked, standard axioms only.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1

open ShrincsGolfCandidate.Bgs4.Ext2899.D180 ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal

/-! ### Signed values -/

def zv (p : Nat × Nat) : Int := (p.1 : Int) - p.2

theorem zv_add (p q : Nat × Nat) : zv (p + q) = zv p + zv q := by
  simp only [zv, Prod.fst_add, Prod.snd_add]; push_cast; ring
theorem zv_zero : zv 0 = 0 := rfl
theorem zv_swp (p : Nat × Nat) : zv (swp p) = - zv p := by simp only [zv, swp]; ring
theorem zv_sgc (m : Nat) (p : Nat × Nat) : zv (sgc m p) = (-1) ^ m * zv p := by
  induction m with
  | zero => simp [sgc]
  | succ m ih => rw [sgc, zv_swp, ih, pow_succ]; ring
theorem zv_finset_sum {ι : Type} (s : Finset ι) (f : ι → Nat × Nat) : zv (∑ i ∈ s, f i) = ∑ i ∈ s, zv (f i) := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons x s hx ih => rw [Finset.sum_cons, Finset.sum_cons, zv_add, ih]
theorem zv_list_sum (l : List Nat) (f : Nat → Nat × Nat) : zv ((l.map f).sum) = (l.map fun r => zv (f r)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, List.sum_cons, zv_add, ih, List.map_cons, List.sum_cons]
theorem zv_ite (P : Prop) [Decidable P] (p : Nat × Nat) : zv (if P then p else 0) = if P then zv p else 0 := by
  split_ifs <;> rfl

/-! ### Sums over the kept code -/

theorem list_sum_ite_filter {M : Type} [AddCommMonoid M] (l : List Nat) (p : Nat → Bool) (g : Nat → M) :
    (l.map fun i => if p i = true then g i else 0).sum = ((l.filter p).map g).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => by_cases hp : p x <;> simp [List.filter_cons, hp, ih]

theorem finset_sum_range_list {M : Type} [AddCommMonoid M] (n : Nat) (f : Nat → M) :
    ∑ i ∈ Finset.range n, f i = ((List.range n).map f).sum := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]; simp

theorem sum_keptRanks {M : Type} [AddCommMonoid M] (g : Nat → M) :
    ∑ r ∈ keptRanks, g r.val = (keptList.map g).sum := by
  unfold keptRanks keptList
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if pcwKeep i = true then g i else 0) BGS_N,
    finset_sum_range_list, ← list_sum_ite_filter]
  rfl

theorem zv_ksum_true (f : Nat → Nat × Nat) :
    zv (ksum (fun _ => true) f) = ∑ r ∈ keptRanks, zv (f r.val) := by
  rw [sum_keptRanks (fun r => zv (f r)), ksum, List.filter_true, zv_list_sum]

/-! ### Counting quantities -/

theorem cnt_aS (t : Nat → Nat) (tF : Fin 7 → Nat) (ht : ∀ i : Fin 7, t i.val = tF i) (S : Finset (Fin 7)) :
    cnt (aS (fun _ => true) t S) = Ac tF S := by
  unfold cnt Ac
  rw [← card_keptRanks_filter]
  have hc : ∀ y ∈ keptRanks, ((aS (fun _ => true) t S) y.val = true ↔ ∀ i ∈ S, (bgsUnrank y i).val < tF i) := by
    intro y _
    simp only [aS, blw, Bool.true_and, decide_eq_true_eq]
    constructor
    · intro h i hi; rw [← digNat_fin, ← ht]; exact h i hi
    · intro h i hi; rw [ht, digNat_fin]; exact h i hi
  rw [Finset.filter_congr hc]

theorem cnt_le (p : Nat → Bool) : cnt p ≤ BGS_NK := by
  unfold cnt; rw [show BGS_NK = keptList.length from keptList_length.symm]; exact List.countP_le_length

theorem sum_fin7 {M : Type} [AddCommMonoid M] (g : Fin 7 → M) :
    ∑ j : Fin 7, g j = ∑ j : Fin 6, g (Fin.castSucc j) + g (Fin.last 6) := Fin.sum_univ_castSucc g

theorem sdiff_sum {M : Type} [AddCommMonoid M] (S : Finset (Fin 7)) (g : Fin 7 → M) :
    ∑ j ∈ Finset.univ \ S, g j = ∑ j : Fin 7, if j ∈ S then 0 else g j := by
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]; congr 1; ext j; simp

theorem Dsum_univ (t : Nat → Nat) (tF : Fin 7 → Nat) (ht : ∀ i : Fin 7, t i.val = tF i) (S : Finset (Fin 7)) :
    Dsum (fun _ => true) t S Finset.univ = Dc tF S := by
  unfold Dsum Dc
  rw [sdiff_sum, sum_fin7]
  simp only [Fin.val_last, wt, show ¬ (6 < 6) from by decide, if_false, zero_mul, ite_self, add_zero]
  apply Finset.sum_congr rfl; intro j _
  have hj : j.val < 6 := j.isLt
  rw [Fin.val_castSucc, show (if j.val < 6 then 2 ^ (5 - j.val) else 0) = 2 ^ (5 - j.val) from if_pos hj]
  by_cases hS : Fin.castSucc j ∈ S
  · rw [if_pos hS, if_pos hS]
  · rw [if_neg hS, if_neg hS, cnt_aS t tF ht]

/-- 16-bit field `j` of `Fsum`. -/
def fdig (tF : Fin 7 → Nat) (S : Finset (Fin 7)) (j : Nat) : Nat :=
  if h : j < 6 then (if Fin.castSucc (⟨j, h⟩ : Fin 6) ∈ S then 0 else Ac tF (S.filter fun i => i.val < j)) else 0

theorem Ac_le (t : Fin 7 → Nat) (S : Finset (Fin 7)) : Ac t S ≤ BGS_NK := by
  unfold Ac; rw [← card_keptRanks]; exact Finset.card_filter_le _ _

theorem fdig_le (tF : Fin 7 → Nat) (S : Finset (Fin 7)) (j : Nat) : fdig tF S j ≤ BGS_NK := by
  unfold fdig; split_ifs
  · exact Nat.zero_le _
  · exact Ac_le _ _
  · exact Nat.zero_le _

/-- `Fsum` packs `[j ∉ S] Ac(S ∩ <j)` into 16-bit fields. -/
theorem Fsum_eq (t : Nat → Nat) (tF : Fin 7 → Nat) (ht : ∀ i : Fin 7, t i.val = tF i) (S : Finset (Fin 7)) :
    Fsum (fun _ => true) t S Finset.univ = ∑ j ∈ Finset.range 6, fdig tF S j * (2 ^ 16) ^ j := by
  unfold Fsum
  rw [sdiff_sum, sum_fin7, ← Fin.sum_univ_eq_sum_range (fun j => fdig tF S j * (2 ^ 16) ^ j) 6]
  simp only [Fin.val_last, wf, show ¬ (6 < 6) from by decide, if_false, mul_zero, ite_self, add_zero]
  apply Finset.sum_congr rfl; intro j _
  have hj : j.val < 6 := j.isLt
  rw [Fin.val_castSucc, show (if j.val < 6 then 2 ^ (16 * j.val) else 0) = (2 ^ 16) ^ j.val from by
    rw [if_pos hj, ← pow_mul]]
  unfold fdig; rw [dif_pos hj]
  by_cases hS : Fin.castSucc j ∈ S
  · rw [if_pos hS, if_pos hS, zero_mul]
  · rw [if_neg hS, if_neg hS, cnt_aS t tF ht]

theorem fsGet_Fsum (t : Nat → Nat) (tF : Fin 7 → Nat) (ht : ∀ i : Fin 7, t i.val = tF i) (S : Finset (Fin 7))
    (d : Fin 6) : fsGet (Fsum (fun _ => true) t S Finset.univ) d.val = Fc tF S d := by
  unfold fsGet
  rw [Fsum_eq t tF ht, pow_mul, digit_extract (2 ^ 16) _ 6 ?_ d.val d.isLt]
  · unfold fdig Fc; rw [dif_pos d.isLt]
  · intro i _
    calc fdig tF S i ≤ BGS_NK := fdig_le tF S i
      _ < 2 ^ 16 := by unfold BGS_NK; norm_num

theorem Dc_sub_Fc (tF : Fin 7 → Nat) (S : Finset (Fin 7)) (d : Fin 6) :
    Dc tF S - Fc tF S d = D62c tF S d := by
  unfold Dc Fc D62c
  have hsplit : ∀ j : Fin 6, (if Fin.castSucc j ∈ S then 0 else 2 ^ (5 - j.val) * Ac tF (S.filter fun i => i.val < j.val)) =
      (if Fin.castSucc j ∈ S then 0 else (2 ^ (5 - j.val) - if j = d then 1 else 0) * Ac tF (S.filter fun i => i.val < j.val)) +
        (if j = d then (if Fin.castSucc d ∈ S then 0 else Ac tF (S.filter fun i => i.val < d.val)) else 0) := by
    intro j
    by_cases hjd : j = d
    · subst hjd
      by_cases hS : Fin.castSucc j ∈ S
      · rw [if_pos hS, if_pos hS, if_pos rfl, if_pos hS, add_zero]
      · rw [if_neg hS, if_neg hS, if_pos rfl, if_neg hS, if_pos rfl, Nat.sub_mul, one_mul,
          Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by positivity))]
    · rw [if_neg hjd, if_neg hjd, add_zero, Nat.sub_zero]
  rw [Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true, Nat.add_sub_cancel]

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1
