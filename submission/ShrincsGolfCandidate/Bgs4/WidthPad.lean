import ShrincsGolfCandidate.Bgs4.WidthCounting

namespace ShrincsGolfCandidate.Bgs4.WidthBook
open Codebook
open scoped BigOperators
set_option maxRecDepth 20000

private theorem wotsSum_eq_prefix (L : Nat) (hL : L ≤ 23) (v : WotsDigits)
    (hzero : ∀ i : Fin 23, L ≤ i.val → (v i).val = 0) :
    wotsSum v = ∑ i : Fin L, (v ⟨i.val, by omega⟩).val := by
  unfold wotsSum
  have h1 : (∑ i : Fin 23, (v i).val) = ∑ i ∈ Finset.range 23, wotsNat v i := by
    rw [← Fin.sum_univ_eq_sum_range (wotsNat v) 23]
    apply Finset.sum_congr rfl; intro i _; simp [wotsNat, i.isLt]
  have h2 : (∑ i : Fin L, (v ⟨i.val, by omega⟩).val) = ∑ i ∈ Finset.range L, wotsNat v i := by
    rw [← Fin.sum_univ_eq_sum_range (wotsNat v) L]
    apply Finset.sum_congr rfl; intro i _; simp [wotsNat, show i.val < 23 by omega]
  rw [h1, h2]
  have h23 : 23 = L + (23 - L) := by omega
  conv_lhs => rw [h23, Finset.sum_range_add]
  have htail : (∑ x ∈ Finset.range (23 - L), wotsNat v (L + x)) = 0 := by
    apply Finset.sum_eq_zero; intro x hx
    have hx' : L + x < 23 := by have := Finset.mem_range.mp hx; omega
    simp only [wotsNat, hx', ↓reduceDIte]
    exact hzero ⟨L + x, hx'⟩ (Nat.le_add_right L x)
  omega


/-- Restrict the padded digit vector to its active coordinates; padding is
uniquely determined, so no multiplicity is lost in the counted word family. -/
theorem card_valid_words (l : Nat) :
    (Finset.univ.filter (valid l)).card =
    (Finset.univ.filter fun x : Fin (htL l) → Fin (htW l) =>
        (∑ i, (x i).val) = htV l ∧ minima l ≤ ∑ i, narrowCut (htW l) (x i).val).card := by
  have hL := htL_le_23 l
  have hw := htW_pos l
  have hw80 := htW_le_80 l
  apply Finset.card_bij (fun (v : WotsDigits) _ => fun i : Fin (htL l) =>
      (⟨(v ⟨i.val, by omega⟩).val % htW l, Nat.mod_lt _ hw⟩ : Fin (htW l)))
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, valid, wotsValid] at hv ⊢
    constructor
    · rw [← hv.1.2.2, wotsSum_eq_prefix _ hL v hv.1.2.1]
      apply Finset.sum_congr rfl; intro i _
      exact Nat.mod_eq_of_lt (hv.1.1 ⟨i.val, by omega⟩)
    · refine hv.2.trans_eq ?_
      apply Finset.sum_congr rfl; intro i _
      simp [wotsNat,show i.val < 23 from lt_of_lt_of_le i.isLt hL,
        Nat.mod_eq_of_lt (hv.1.1 ⟨i.val,by omega⟩)]
  · intro v₁ hv₁ v₂ hv₂ heq
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,valid,wotsValid] at hv₁ hv₂
    funext i
    by_cases hi : i.val < htL l
    · have he := congrArg Fin.val (congrFun heq ⟨i.val,hi⟩)
      simp only at he
      rw [Nat.mod_eq_of_lt (hv₁.1.1 i), Nat.mod_eq_of_lt (hv₂.1.1 i)] at he
      exact Fin.ext he
    · exact Fin.ext ((hv₁.1.2.1 i (by omega)).trans (hv₂.1.2.1 i (by omega)).symm)
  · intro u hu
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hu
    let v : WotsDigits := fun i =>
      if h : i.val < htL l then ⟨(u ⟨i.val,h⟩).val, lt_of_lt_of_le (u ⟨i.val,h⟩).isLt hw80⟩
      else ⟨0, by decide⟩
    have hz : ∀ i : Fin 23, htL l ≤ i.val → (v i).val = 0 := by
      intro i hi; simp [v, show ¬ (i.val < htL l) by omega]
    refine ⟨v, ?_, ?_⟩
    · simp only [Finset.mem_filter,Finset.mem_univ,true_and,valid,wotsValid]
      refine ⟨⟨fun i => ?_,hz,?_⟩,?_⟩
      · simp only [v]; split_ifs with h
        · exact (u ⟨i.val,h⟩).isLt
        · exact hw
      · rw [wotsSum_eq_prefix _ hL v hz, ← hu.1]
        apply Finset.sum_congr rfl; intro i _; simp [v,i.isLt]
      · refine hu.2.trans_eq ?_
        apply Finset.sum_congr rfl; intro i _
        simp [v,wotsNat,show i.val<23 from lt_of_lt_of_le i.isLt hL,i.isLt]
    · funext j; apply Fin.ext; simp [v,j.isLt,Nat.mod_eq_of_lt (u j).isLt]

end ShrincsGolfCandidate.Bgs4.WidthBook
