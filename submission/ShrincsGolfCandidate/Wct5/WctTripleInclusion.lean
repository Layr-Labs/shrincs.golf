import ShrincsGolfCandidate.Wct5.WctTriplePrefix

namespace ShrincsGolfCandidate.Wct5.WctTriples

open ShrincsGolfCandidate.Wct5
open ShrincsGolfCandidate.Wct5.Codebook
open scoped BigOperators

/-! ### 7. Generic Inclusion-Exclusion on `Fin L` → Both `WCT_TRIPLES_A` and `WCT_TRIPLES_B` -/

private def badAt {L w : Nat} (i : Fin L) (t1 t2 t3 : Fin L → Fin w) : Prop :=
  (t1 i).val < (t3 i).val ∧ (t2 i).val < (t3 i).val

private instance {L w : Nat} (i : Fin L) (t1 t2 t3 : Fin L → Fin w) : Decidable (badAt i t1 t2 t3) := by
  unfold badAt; infer_instance

private theorem ECard_symm (L w V : Nat) (S : Finset (Fin L)) :
    (∑ t3 ∈ validWctGen L w V,
      ((validWctGen L w V).filter fun t1 => ∀ i ∈ S, (t1 i).val < (t3 i).val).card *
      ((validWctGen L w V).filter fun t2 => ∀ i ∈ S, (t2 i).val < (t3 i).val).card) =
      ECard L w V S.card := by
  let T : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => i.val < S.card)
  have hTcard : T.card = S.card := by
    have hle : S.card ≤ L := by simpa using Finset.card_le_univ S
    rw [← Finset.card_range S.card]
    apply Finset.card_bij (fun i _ => i.val)
    · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro _ _ _ _ h; exact Fin.ext h
    · intro n hn; exact ⟨⟨n, lt_of_lt_of_le (Finset.mem_range.mp hn) hle⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩
  let e1 : {x // x ∈ T} ≃ {x // x ∈ S} := Fintype.equivOfCardEq (by simp [hTcard])
  let e2 : {x // x ∉ T} ≃ {x // x ∉ S} := Fintype.equivOfCardEq (by
    simpa only [Finset.mem_compl] using (by simp [hTcard] : Fintype.card {x // x ∈ Tᶜ} = Fintype.card {x // x ∈ Sᶜ}))
  let τ : Equiv.Perm (Fin L) := {
    toFun := fun i => if h : i ∈ T then (e1 ⟨i, h⟩).1 else (e2 ⟨i, h⟩).1
    invFun := fun j => if h : j ∈ S then (e1.symm ⟨j, h⟩).1 else (e2.symm ⟨j, h⟩).1
    left_inv := fun i => by
      by_cases h : i ∈ T
      · simp only [h, ↓reduceDIte, (e1 ⟨i, h⟩).2]
        have hEq : (⟨(e1 ⟨i, h⟩).1, (e1 ⟨i, h⟩).2⟩ : {x // x ∈ S}) = e1 ⟨i, h⟩ := Subtype.ext rfl
        rw [hEq, Equiv.symm_apply_apply]
      · simp only [h, ↓reduceDIte, (e2 ⟨i, h⟩).2]
        have hEq : (⟨(e2 ⟨i, h⟩).1, (e2 ⟨i, h⟩).2⟩ : {x // x ∉ S}) = e2 ⟨i, h⟩ := Subtype.ext rfl
        rw [hEq, Equiv.symm_apply_apply]
    right_inv := fun j => by
      by_cases h : j ∈ S
      · simp only [h, ↓reduceDIte, (e1.symm ⟨j, h⟩).2]
        have hEq : (⟨(e1.symm ⟨j, h⟩).1, (e1.symm ⟨j, h⟩).2⟩ : {x // x ∈ T}) = e1.symm ⟨j, h⟩ := Subtype.ext rfl
        rw [hEq, Equiv.apply_symm_apply]
      · simp only [h, ↓reduceDIte, (e2.symm ⟨j, h⟩).2]
        have hEq : (⟨(e2.symm ⟨j, h⟩).1, (e2.symm ⟨j, h⟩).2⟩ : {x // x ∉ T}) = e2.symm ⟨j, h⟩ := Subtype.ext rfl
        rw [hEq, Equiv.apply_symm_apply]
  }
  have hτMem : ∀ i : Fin L, τ i ∈ S ↔ i.val < S.card := by
    intro i
    by_cases h : i ∈ T
    · have hi : i.val < S.card := (Finset.mem_filter.mp h).2
      simp only [τ, Equiv.coe_fn_mk, h, ↓reduceDIte, (e1 ⟨i, h⟩).2, hi]
    · have hi : ¬ (i.val < S.card) := by intro hlt; exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      simp only [τ, Equiv.coe_fn_mk, h, ↓reduceDIte, (e2 ⟨i, h⟩).2, hi]
  have hsumPerm : ∀ (σ : Equiv.Perm (Fin L)) (u : Fin L → Fin w),
      (∑ i : Fin L, ((u ∘ σ) i).val) = ∑ i : Fin L, (u i).val := fun σ u =>
    Equiv.sum_comp σ (fun i => (u i).val)
  unfold ECard
  refine Finset.sum_bij (fun t3 _ => t3 ∘ τ)
    (fun t3 ht3 => mem_validWctGen.mpr (by rw [hsumPerm, mem_validWctGen.mp ht3]))
    (fun a _ b _ h => by funext j; simpa using congrFun h (τ.symm j))
    (fun t3 ht3 => ⟨t3 ∘ τ.symm, mem_validWctGen.mpr (by rw [hsumPerm, mem_validWctGen.mp ht3]), by funext i; simp⟩)
    (fun t3 _ => ?_)
  have hcardEq : ((validWctGen L w V).filter fun t1 => ∀ i ∈ S, (t1 i).val < (t3 i).val).card =
      ((validWctGen L w V).filter fun t1 => ∀ i : Fin L, i.val < S.card → (t1 i).val < ((t3 ∘ τ) i).val).card := by
    apply Finset.card_bij (fun t1 _ => t1 ∘ τ)
    · intro t1 ht1
      simp only [Finset.mem_filter, mem_validWctGen] at ht1 ⊢
      exact ⟨by rw [hsumPerm, ht1.1], fun i hi => ht1.2 (τ i) ((hτMem i).mpr hi)⟩
    · intro a _ b _ h; funext j; simpa using congrFun h (τ.symm j)
    · intro t1 ht1
      simp only [Finset.mem_filter, mem_validWctGen] at ht1
      refine ⟨t1 ∘ τ.symm, ?_, by funext i; simp⟩
      simp only [Finset.mem_filter, mem_validWctGen]
      refine ⟨by rw [hsumPerm, ht1.1], fun j hj => ?_⟩
      have hlt : (τ.symm j).val < S.card := (hτMem (τ.symm j)).mp (by simpa using hj)
      simpa using ht1.2 (τ.symm j) hlt
  rw [hcardEq]

private theorem ie_prod_indicator {L : Nat} (P : Fin L → Prop) [DecidablePred P] :
    (if ∀ i : Fin L, ¬ P i then (1 : Int) else 0) =
      ∑ S : Finset (Fin L), (-1 : Int) ^ S.card * (if ∀ i ∈ S, P i then (1 : Int) else 0) := by
  have hlhs : (if ∀ i : Fin L, ¬ P i then (1 : Int) else 0) =
      ∏ i : Fin L, ((if P i then (-1 : Int) else 0) + 1) := by
    by_cases hall : ∀ i : Fin L, ¬ P i
    · rw [if_pos hall]
      symm; apply Finset.prod_eq_one; intro i _; simp [hall i]
    · rw [if_neg hall]
      push Not at hall
      rcases hall with ⟨i0, hi0⟩
      symm; exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0])
  rw [hlhs, Finset.prod_add]
  have hpow : (Finset.univ : Finset (Fin L)).powerset = Finset.univ := by ext S; simp
  rw [hpow]
  apply Finset.sum_congr rfl
  intro S _
  simp only [Finset.prod_const_one, mul_one]
  by_cases hall : ∀ i ∈ S, P i
  · rw [if_pos hall, mul_one]
    have hprod : ∏ i ∈ S, (if P i then (-1 : Int) else 0) = ∏ _ ∈ S, (-1 : Int) :=
      Finset.prod_congr rfl (fun i hi => by simp [hall i hi])
    rw [hprod, Finset.prod_const]
  · rw [if_neg hall, mul_zero]
    push Not at hall
    rcases hall with ⟨i0, hi0S, hnot⟩
    exact Finset.prod_eq_zero hi0S (by simp [hnot])

theorem card_domTriples_eq_ie (L w V : Nat) :
    ((∑ t1 ∈ validWctGen L w V, ∑ t2 ∈ validWctGen L w V,
      ((validWctGen L w V).filter fun t3 => ∀ i : Fin L, (t3 i).val ≤ max (t1 i).val (t2 i).val).card : Nat) : Int) =
      ∑ k ∈ Finset.range (L + 1), (Nat.choose L k : Int) * ((-1 : Int) ^ k * (ECard L w V k : Int)) := by
  push_cast
  have hinner : ∀ t1 ∈ validWctGen L w V, ∀ t2 ∈ validWctGen L w V,
      (((validWctGen L w V).filter fun t3 => ∀ i : Fin L, (t3 i).val ≤ max (t1 i).val (t2 i).val).card : Int) =
      ∑ t3 ∈ validWctGen L w V, ∑ S : Finset (Fin L),
        (-1 : Int) ^ S.card * (if ∀ i ∈ S, badAt i t1 t2 t3 then (1 : Int) else 0) := by
    intro t1 _ t2 _
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl; intro t3 _
    rw [← ie_prod_indicator (fun i => badAt i t1 t2 t3)]
    have hiff : (∀ i : Fin L, (t3 i).val ≤ max (t1 i).val (t2 i).val) ↔ ∀ i : Fin L, ¬ badAt i t1 t2 t3 := by
      constructor
      · intro h i ⟨ha, hb⟩; have := h i; omega
      · intro h i; by_contra hgt; exact h i ⟨by omega, by omega⟩
    by_cases hc : ∀ i : Fin L, (t3 i).val ≤ max (t1 i).val (t2 i).val
    · rw [if_pos hc, if_pos (hiff.mp hc)]; rfl
    · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]; rfl
  have hsum1 : (∑ t1 ∈ validWctGen L w V, ∑ t2 ∈ validWctGen L w V,
      (((validWctGen L w V).filter fun t3 => ∀ i : Fin L, (t3 i).val ≤ max (t1 i).val (t2 i).val).card : Int)) =
      ∑ t1 ∈ validWctGen L w V, ∑ t2 ∈ validWctGen L w V, ∑ t3 ∈ validWctGen L w V, ∑ S : Finset (Fin L),
        (-1 : Int) ^ S.card * (if ∀ i ∈ S, badAt i t1 t2 t3 then (1 : Int) else 0) :=
    Finset.sum_congr rfl fun t1 ht1 => Finset.sum_congr rfl fun t2 ht2 => hinner t1 ht1 t2 ht2
  rw [hsum1]
  simp_rw [Finset.sum_comm (s := validWctGen L w V) (t := (Finset.univ : Finset (Finset (Fin L))))]
  have hsum2 : (∑ S : Finset (Fin L), ∑ t1 ∈ validWctGen L w V, ∑ t2 ∈ validWctGen L w V, ∑ t3 ∈ validWctGen L w V,
      (-1 : Int) ^ S.card * (if ∀ i ∈ S, badAt i t1 t2 t3 then (1 : Int) else 0)) =
      ∑ S : Finset (Fin L), (-1 : Int) ^ S.card * (ECard L w V S.card : Int) := by
    apply Finset.sum_congr rfl; intro S _
    simp_rw [← Finset.mul_sum]
    apply congrArg ((-1 : Int) ^ S.card * ·)
    rw [← ECard_symm L w V S, Nat.cast_sum]
    rw [Finset.sum_comm (s := validWctGen L w V) (t := validWctGen L w V)]
    have hswap : (∑ t2 ∈ validWctGen L w V, ∑ t1 ∈ validWctGen L w V, ∑ t3 ∈ validWctGen L w V,
        if ∀ i ∈ S, badAt i t1 t2 t3 then (1 : Int) else 0) =
        ∑ t3 ∈ validWctGen L w V, ∑ t1 ∈ validWctGen L w V, ∑ t2 ∈ validWctGen L w V,
        if ∀ i ∈ S, badAt i t1 t2 t3 then (1 : Int) else 0 := by
      calc _ = ∑ t2 ∈ validWctGen L w V, ∑ t3 ∈ validWctGen L w V, ∑ t1 ∈ validWctGen L w V,
                if ∀ i ∈ S, badAt i t1 t2 t3 then (1 : Int) else 0 :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ t3 ∈ validWctGen L w V, ∑ t2 ∈ validWctGen L w V, ∑ t1 ∈ validWctGen L w V,
                if ∀ i ∈ S, badAt i t1 t2 t3 then (1 : Int) else 0 := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    rw [hswap]
    apply Finset.sum_congr rfl; intro t3 _
    have hfac : ∀ t1 t2,
        (if ∀ i ∈ S, badAt i t1 t2 t3 then (1 : Int) else 0) =
        (if ∀ i ∈ S, (t1 i).val < (t3 i).val then (1 : Int) else 0) *
        (if ∀ i ∈ S, (t2 i).val < (t3 i).val then (1 : Int) else 0) := by
      intro t1 t2
      by_cases h1 : ∀ i ∈ S, (t1 i).val < (t3 i).val <;>
      by_cases h2 : ∀ i ∈ S, (t2 i).val < (t3 i).val
      · have hb : ∀ i ∈ S, badAt i t1 t2 t3 := fun i hi => ⟨h1 i hi, h2 i hi⟩
        rw [if_pos hb, if_pos h1, if_pos h2]; ring
      · have hn : ¬ ∀ i ∈ S, badAt i t1 t2 t3 := fun h => h2 (fun i hi => (h i hi).2)
        rw [if_neg hn, if_pos h1, if_neg h2]; ring
      · have hn : ¬ ∀ i ∈ S, badAt i t1 t2 t3 := fun h => h1 (fun i hi => (h i hi).1)
        rw [if_neg hn, if_neg h1, if_pos h2]; ring
      · have hn : ¬ ∀ i ∈ S, badAt i t1 t2 t3 := fun h => h1 (fun i hi => (h i hi).1)
        rw [if_neg hn, if_neg h1, if_neg h2]; ring
    simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul, Nat.cast_mul, Finset.card_filter, Nat.cast_sum]
    refine congrArg₂ (· * ·) ?_ ?_ <;> (apply Finset.sum_congr rfl; intro u _; split_ifs <;> rfl)
  rw [hsum2]
  have hmaps : ∀ S ∈ (Finset.univ : Finset (Finset (Fin L))), S.card ∈ Finset.range (L + 1) := fun S _ =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl; intro k _
  have hconst : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin L) => S.card = k),
      (-1 : Int) ^ S.card * (ECard L w V S.card : Int)) =
      ∑ _ ∈ Finset.univ.filter (fun S : Finset (Fin L) => S.card = k),
        ((-1 : Int) ^ k * (ECard L w V k : Int)) :=
    Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_filter.mp hS).2])
  rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have hcardK : (Finset.univ.filter (fun S : Finset (Fin L) => S.card = k)).card = Nat.choose L k := by
    have heq : Finset.univ.filter (fun S : Finset (Fin L) => S.card = k) =
        Finset.powersetCard k (Finset.univ : Finset (Fin L)) := by
      ext S; simp [Finset.mem_powersetCard]
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hcardK]

end ShrincsGolfCandidate.Wct5.WctTriples
