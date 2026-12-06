import ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocalDefs
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.OwnerTransition

/-! The exact local coverage count is invariant under reindexing kept ranks. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.OccLocal

open Codebook
open scoped BigOperators

set_option maxHeartbeats 800000
attribute [local irreducible] bgsUnrank

theorem mem_splitLeaves_iff (depth : Fin 5) (target leaf : Fin 32) :
    leaf ∈ OwnerTransition.splitLeaves depth target ↔ BgsLocal.divergesAt depth leaf target := by
  have hsub : 5 - (depth.val + 1) = 4 - depth.val := by omega
  simp [OwnerTransition.splitLeaves, BgsLocal.divergesAt, BgsLocal.sharesPrefix, hsub]

/-- Once a divergent prior's split depth and digits are given, the coverage
    observation has no further dependence on its leaf. -/
theorem priorCoversReq_iff_of_divergence {depth : Fin 5} {target leaf : Fin 32}
    (h : BgsLocal.divergesAt depth leaf target) (targetDigits priorDigits : BgsDigits)
    (i : Fin 6) :
    BgsLocal.priorCoversReq (target, targetDigits) (leaf, priorDigits) i ↔
      i.val = depth.val ∨ (i.val < depth.val ∧ (targetDigits i).val ≤ (priorDigits i).val) := by
  by_cases hi : i.val < 5
  · rw [BgsLocal.priorCoversReq, dif_pos hi]
    rcases lt_trichotomy i.val depth.val with hlt | heq | hgt
    · have hne : (⟨i.val, hi⟩ : Fin 5) ≠ depth := fun he => (ne_of_lt hlt) (congrArg Fin.val he)
      simp [BgsLocal.not_divergesAt_of_ne leaf target depth ⟨i.val, hi⟩ h hne,
        BgsLocal.sharesPrefix_of_divergesAt_lt leaf target depth ⟨i.val, hi⟩ h hlt, hlt, ne_of_lt hlt]
    · simp [h, heq]
    · have hne : (⟨i.val, hi⟩ : Fin 5) ≠ depth := fun he => (ne_of_gt hgt) (congrArg Fin.val he)
      simp [BgsLocal.not_divergesAt_of_ne leaf target depth ⟨i.val, hi⟩ h hne,
        BgsLocal.not_sharesPrefix_of_divergesAt_gt leaf target depth ⟨i.val, hi⟩ h hgt,
        not_lt_of_gt hgt, ne_of_gt hgt]
  · have hne := (Finset.mem_erase.mp (BgsLocal.divergesAt_mem_otherLeaves h)).1
    have hgt : depth.val < i.val := by have := depth.isLt; omega
    simp [BgsLocal.priorCoversReq, hi, hne, ne_of_gt hgt, not_lt_of_gt hgt]

theorem priorCoversReq_const_on_split {depth : Fin 5} {target a b : Fin 32}
    (ha : a ∈ OwnerTransition.splitLeaves depth target)
    (hb : b ∈ OwnerTransition.splitLeaves depth target)
    (targetDigits priorDigits : BgsDigits) (i : Fin 6) :
    BgsLocal.priorCoversReq (target, targetDigits) (a, priorDigits) i ↔
      BgsLocal.priorCoversReq (target, targetDigits) (b, priorDigits) i := by
  rw [priorCoversReq_iff_of_divergence ((mem_splitLeaves_iff depth target a).mp ha),
    priorCoversReq_iff_of_divergence ((mem_splitLeaves_iff depth target b).mp hb)]

theorem sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (F : Finset α) :
    (∑ S ∈ F.powerset, (-1 : Int) ^ S.card) = if F = ∅ then 1 else 0 := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image (fun x hx y hy h => by
        have hx' : a ∉ x := fun hmem => ha (Finset.mem_powerset.mp hx hmem)
        have hy' : a ∉ y := fun hmem => ha (Finset.mem_powerset.mp hy hmem)
        have := congrArg (fun t => t.erase a) h
        simpa [Finset.erase_insert hx', Finset.erase_insert hy'] using this)]
      have hcard : ∀ x ∈ s.powerset, (-1 : Int) ^ (insert a x).card = -((-1 : Int) ^ x.card) := by
        intro x hx
        have hx' : a ∉ x := fun hmem => ha (Finset.mem_powerset.mp hx hmem)
        rw [Finset.card_insert_of_notMem hx', pow_succ]; ring
      rw [Finset.sum_congr rfl hcard, Finset.sum_neg_distrib, add_neg_cancel]
      simp
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨y, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hx1 (Finset.mem_insert_self a y))

/-- Exact inclusion-exclusion identity on `Fin 6`. -/
theorem ie_all_fin6 (P : Fin 6 → Prop) [DecidablePred P] :
    (if ∀ i : Fin 6, P i then (1 : Int) else 0) =
      ∑ S : Finset (Fin 6), (-1 : Int) ^ S.card * (if ∀ i ∈ S, ¬ P i then 1 else 0) := by
  let F : Finset (Fin 6) := Finset.univ.filter fun i => ¬ P i
  have hsub : ∀ S : Finset (Fin 6), (∀ i ∈ S, ¬ P i) ↔ S ∈ F.powerset := by
    intro S; simp only [Finset.mem_powerset, Finset.subset_iff, F, Finset.mem_filter, Finset.mem_univ, true_and]
  have h1 : (∑ S : Finset (Fin 6), (-1 : Int) ^ S.card * (if ∀ i ∈ S, ¬ P i then 1 else 0)) =
      ∑ S ∈ F.powerset, (-1 : Int) ^ S.card := by
    rw [← Finset.sum_subset (Finset.subset_univ F.powerset)]
    · apply Finset.sum_congr rfl; intro S hS; rw [if_pos ((hsub S).mpr hS), mul_one]
    · intro S _ hnot; rw [if_neg (fun h => hnot ((hsub S).mp h)), mul_zero]
  rw [h1, sum_powerset_neg_one_pow]
  have hiff : F = ∅ ↔ ∀ i : Fin 6, P i := by
    simp [F, Finset.filter_eq_empty_iff]
  by_cases h : ∀ i : Fin 6, P i
  · rw [if_pos h, if_pos (hiff.mpr h)]
  · rw [if_neg h, if_neg (fun he => h (hiff.mp he))]

/-- Exact local owner-tree count for a fixed target leaf `target`, active set `A`, and hitting subset `V ⊆ A`:
    summing over `(tgtRk, ranksA, offLeaves)` equals `BgsLocal.ieLocalSum A.card V.card`. -/
theorem localCover_sum_eq_ieLocalSum {q : Nat}
    (kept : Fin BGS_NK ≃ {r : Fin BGS_N // r ∈ BgsLocal.keptRanks}) (target : Fin 32)
    (A V : Finset (Fin q)) (hVA : V ⊆ A) :
    ((∑ tgtRk : Fin BGS_NK,
      ∑ ranksA : {a // a ∈ A} → Fin BGS_NK,
      ∑ offLeaves : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves target},
        if ∀ i : Fin 6,
          (∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (target, bgsUnrank ((fun k => (kept k).val) tgtRk))
              (target, bgsUnrank ((fun k => (kept k).val) (ranksA ⟨a.1, hVA a.2⟩))) i) ∨
          (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (target, bgsUnrank ((fun k => (kept k).val) tgtRk))
              ((offLeaves a).1, bgsUnrank ((fun k => (kept k).val) (ranksA ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩))) i)
        then (1 : Nat) else 0 : Nat) : Int) =
      BgsLocal.ieLocalSum A.card V.card := by
  -- Reindex `ranksA` into `ranksV : V → Fin BGS_NK` and `ranksO : (A \ V) → Fin BGS_NK`
  let eA : {a // a ∈ A} ≃ {a // a ∈ V} ⊕ {a // a ∈ A \ V} := {
    toFun := fun a =>
      if h : a.1 ∈ V then Sum.inl ⟨a.1, h⟩
      else Sum.inr ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, h⟩⟩
    invFun := fun s =>
      match s with
      | Sum.inl a => ⟨a.1, hVA a.2⟩
      | Sum.inr a => ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩
    left_inv := fun a => by dsimp only; split_ifs <;> rfl
    right_inv := fun s => by
      cases s with
      | inl a => simp [a.2]
      | inr a => have h := (Finset.mem_sdiff.mp a.2).2; simp [h]
  }
  let eRanks : ({a // a ∈ A} → Fin BGS_NK) ≃ ({a // a ∈ V} → Fin BGS_NK) × ({a // a ∈ A \ V} → Fin BGS_NK) :=
    (Equiv.arrowCongr eA (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  -- Reindex `Fin BGS_NK` to `{x // x ∈ BgsLocal.keptRanks}` via `kept`
  push_cast
  have h1 :
      (∑ tgtRk : Fin BGS_NK,
        ∑ ranksA : {a // a ∈ A} → Fin BGS_NK,
        ∑ offLeaves : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves target},
          if ∀ i : Fin 6,
            (∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (target, bgsUnrank ((fun k => (kept k).val) tgtRk))
                (target, bgsUnrank ((fun k => (kept k).val) (ranksA ⟨a.1, hVA a.2⟩))) i) ∨
            (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (target, bgsUnrank ((fun k => (kept k).val) tgtRk))
                ((offLeaves a).1, bgsUnrank ((fun k => (kept k).val) (ranksA ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩))) i)
          then (1 : Int) else 0) =
      ∑ e : {x // x ∈ BgsLocal.keptRanks},
      ∑ xV : {a // a ∈ V} → {x // x ∈ BgsLocal.keptRanks},
      ∑ pO : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves target} × {x // x ∈ BgsLocal.keptRanks},
        if ∀ i : Fin 6,
          (∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (target, bgsUnrank e.1) (target, bgsUnrank (xV a).1) i) ∨
          (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (target, bgsUnrank e.1) ((pO a).1.1, bgsUnrank (pO a).2.1) i)
        then (1 : Int) else 0 := by
    refine Fintype.sum_equiv kept _ _ fun tgtRk => ?_
    have hsplitRk :
        (∑ ranksA : {a // a ∈ A} → Fin BGS_NK,
          ∑ offLeaves : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves target},
            if ∀ i : Fin 6,
              (∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (target, bgsUnrank ((fun k => (kept k).val) tgtRk))
                  (target, bgsUnrank ((fun k => (kept k).val) (ranksA ⟨a.1, hVA a.2⟩))) i) ∨
              (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (target, bgsUnrank ((fun k => (kept k).val) tgtRk))
                  ((offLeaves a).1, bgsUnrank ((fun k => (kept k).val) (ranksA ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩))) i)
            then (1 : Int) else 0) =
        ∑ rV : {a // a ∈ V} → Fin BGS_NK,
        ∑ rO : {a // a ∈ A \ V} → Fin BGS_NK,
        ∑ offLeaves : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves target},
          if ∀ i : Fin 6,
            (∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (target, bgsUnrank ((fun k => (kept k).val) tgtRk))
                (target, bgsUnrank ((fun k => (kept k).val) (rV a))) i) ∨
            (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (target, bgsUnrank ((fun k => (kept k).val) tgtRk))
                ((offLeaves a).1, bgsUnrank ((fun k => (kept k).val) (rO a))) i)
          then (1 : Int) else 0 := by
      refine (Fintype.sum_equiv eRanks _ _ fun ranksA => ?_).trans (Fintype.sum_prod_type' _)
      have hV : ∀ a : {a // a ∈ V}, (eRanks ranksA).1 a = ranksA ⟨a.1, hVA a.2⟩ := fun a => by
        simp [eRanks, eA]
      have hO : ∀ a : {a // a ∈ A \ V}, (eRanks ranksA).2 a = ranksA ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩ := fun a => by
        simp [eRanks, eA]
      simp only [hV, hO]
    rw [hsplitRk]
    refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) kept) _ _ fun rV => ?_
    rw [Finset.sum_comm]
    rw [← Fintype.sum_prod_type']
    let ePair : ({a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves target}) × ({a // a ∈ A \ V} → Fin BGS_NK) ≃
        ({a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves target} × {x // x ∈ BgsLocal.keptRanks}) :=
      (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr (Equiv.refl _) kept)).trans
        (Equiv.arrowProdEquivProdArrow _ _ _).symm
    refine Fintype.sum_equiv ePair _ _ fun p => ?_
    simp only [ePair, Equiv.coe_trans, Function.comp_apply, Equiv.prodCongr_apply,
      Equiv.arrowCongr_apply, Equiv.arrowProdEquivProdArrow_symm_apply,
      Equiv.refl_symm, Equiv.refl_apply, Prod.map_fst, Prod.map_snd]
  rw [h1]
  unfold BgsLocal.ieLocalSum
  rw [← Finset.sum_attach BgsLocal.keptRanks]
  rw [show (∑ e : {x // x ∈ BgsLocal.keptRanks}, _) = ∑ e ∈ BgsLocal.keptRanks.attach, _ from rfl]
  apply Finset.sum_congr rfl; intro e _
  have hie : ∀ (xV : {a // a ∈ V} → {x // x ∈ BgsLocal.keptRanks})
      (pO : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves target} × {x // x ∈ BgsLocal.keptRanks}),
      (if ∀ i : Fin 6,
        (∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (target, bgsUnrank e.1) (target, bgsUnrank (xV a).1) i) ∨
        (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (target, bgsUnrank e.1) ((pO a).1.1, bgsUnrank (pO a).2.1) i)
      then (1 : Int) else 0) =
      ∑ S : Finset (Fin 6), (-1 : Int) ^ S.card *
        if ∀ i ∈ S, ¬ ((∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (target, bgsUnrank e.1) (target, bgsUnrank (xV a).1) i) ∨
                       (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (target, bgsUnrank e.1) ((pO a).1.1, bgsUnrank (pO a).2.1) i))
        then (1 : Int) else 0 := fun xV pO => ie_all_fin6 _
  simp_rw [hie]
  -- Swap `∑ S` outside `∑ xV, ∑ pO`
  conv_lhs => arg 2; ext xV; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro S _
  simp_rw [← Finset.mul_sum]
  rw [mul_assoc]
  refine congrArg (HMul.hMul _) ?_
  -- Factor `∀ i ∈ S, ¬ (... ∨ ...)` into product of `xV` failing `S` and `pO` failing `S`
  have hfac : ∀ (xV : {a // a ∈ V} → {x // x ∈ BgsLocal.keptRanks})
      (pO : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves target} × {x // x ∈ BgsLocal.keptRanks}),
      (if ∀ i ∈ S, ¬ ((∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (target, bgsUnrank e.1) (target, bgsUnrank (xV a).1) i) ∨
                      (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (target, bgsUnrank e.1) ((pO a).1.1, bgsUnrank (pO a).2.1) i))
        then (1 : Int) else 0) =
      (if ∀ a : {a // a ∈ V}, ∀ i ∈ S, ¬ BgsLocal.priorCoversReq (target, bgsUnrank e.1) (target, bgsUnrank (xV a).1) i then (1 : Int) else 0) *
      (if ∀ a : {a // a ∈ A \ V}, ∀ i ∈ S, ¬ BgsLocal.priorCoversReq (target, bgsUnrank e.1) ((pO a).1.1, bgsUnrank (pO a).2.1) i then (1 : Int) else 0) := by
    intro xV pO
    have hiff : (∀ i ∈ S, ¬ ((∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (target, bgsUnrank e.1) (target, bgsUnrank (xV a).1) i) ∨
                             (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (target, bgsUnrank e.1) ((pO a).1.1, bgsUnrank (pO a).2.1) i))) ↔
        (∀ a : {a // a ∈ V}, ∀ i ∈ S, ¬ BgsLocal.priorCoversReq (target, bgsUnrank e.1) (target, bgsUnrank (xV a).1) i) ∧
        (∀ a : {a // a ∈ A \ V}, ∀ i ∈ S, ¬ BgsLocal.priorCoversReq (target, bgsUnrank e.1) ((pO a).1.1, bgsUnrank (pO a).2.1) i) := by
      constructor
      · intro h; exact ⟨fun a i hi hc => h i hi (Or.inl ⟨a, hc⟩), fun a i hi hc => h i hi (Or.inr ⟨a, hc⟩)⟩
      · rintro ⟨h1, h2⟩ i hi (⟨a, hc⟩ | ⟨a, hc⟩)
        · exact h1 a i hi hc
        · exact h2 a i hi hc
    by_cases h1 : ∀ a : {a // a ∈ V}, ∀ i ∈ S, ¬ BgsLocal.priorCoversReq (target, bgsUnrank e.1) (target, bgsUnrank (xV a).1) i <;>
    by_cases h2 : ∀ a : {a // a ∈ A \ V}, ∀ i ∈ S, ¬ BgsLocal.priorCoversReq (target, bgsUnrank e.1) ((pO a).1.1, bgsUnrank (pO a).2.1) i
    · rw [if_pos (hiff.mpr ⟨h1, h2⟩), if_pos h1, if_pos h2, mul_one]
    · rw [if_neg (fun h => h2 (hiff.mp h).2), if_pos h1, if_neg h2, mul_zero]
    · rw [if_neg (fun h => h1 (hiff.mp h).1), if_neg h1, zero_mul]
    · rw [if_neg (fun h => h1 (hiff.mp h).1), if_neg h1, zero_mul]
  simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul]
  refine congrArg₂ (· * ·) ?_ ?_
  · -- Count `xV` failing `S`: `(A_count e S) ^ V.card`
    have hcntV :
        (∑ xV : {a // a ∈ V} → {x // x ∈ BgsLocal.keptRanks},
          if ∀ a : {a // a ∈ V}, ∀ i ∈ S, ¬ BgsLocal.priorCoversReq (target, bgsUnrank e.1) (target, bgsUnrank (xV a).1) i
          then (1 : Int) else 0) =
        (((Finset.univ.filter fun xV : {a // a ∈ V} → {x // x ∈ BgsLocal.keptRanks} =>
            ∀ a : {a // a ∈ V}, ∀ i ∈ S, ¬ BgsLocal.priorCoversReq (target, bgsUnrank e.1) (target, bgsUnrank (xV a).1) i).card : Nat) : Int) := by
      simp [Finset.sum_boole]
    rw [hcntV, ← Nat.cast_pow, Nat.cast_inj]
    rw [← Fintype.card_subtype]
    let goodV := {u : {x // x ∈ BgsLocal.keptRanks} // ∀ i ∈ S, ¬ BgsLocal.priorCoversReq (target, bgsUnrank e.1) (target, bgsUnrank u.1) i}
    let eGoodV : {xV : {a // a ∈ V} → {x // x ∈ BgsLocal.keptRanks} //
        ∀ a : {a // a ∈ V}, ∀ i ∈ S, ¬ BgsLocal.priorCoversReq (target, bgsUnrank e.1) (target, bgsUnrank (xV a).1) i} ≃
        ({a // a ∈ V} → goodV) := {
      toFun := fun f a => ⟨f.1 a, f.2 a⟩
      invFun := fun g => ⟨fun a => (g a).1, fun a => (g a).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }
    rw [Fintype.card_congr eGoodV, Fintype.card_fun, Fintype.card_coe]
    refine congrArg (· ^ V.card) ?_
    rw [← BgsLocal.A_count_eq_card_sameFailing target (bgsUnrank e.1) S]
    rw [Fintype.card_subtype]
    apply Finset.card_bij (fun (u : {x // x ∈ BgsLocal.keptRanks}) _ => u.1)
    · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact ⟨u.2, hu⟩
    · intro u1 _ u2 _ h; exact Subtype.ext h
    · intro u hu; simp only [Finset.mem_filter] at hu
      exact ⟨⟨u, hu.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2⟩, rfl⟩
  · -- Count `pO` failing `S`: `(D_count e S) ^ (A.card - V.card)`
    have hcntO :
        (∑ pO : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves target} × {x // x ∈ BgsLocal.keptRanks},
          if ∀ a : {a // a ∈ A \ V}, ∀ i ∈ S, ¬ BgsLocal.priorCoversReq (target, bgsUnrank e.1) ((pO a).1.1, bgsUnrank (pO a).2.1) i
          then (1 : Int) else 0) =
        (((Finset.univ.filter fun pO : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves target} × {x // x ∈ BgsLocal.keptRanks} =>
            ∀ a : {a // a ∈ A \ V}, ∀ i ∈ S, ¬ BgsLocal.priorCoversReq (target, bgsUnrank e.1) ((pO a).1.1, bgsUnrank (pO a).2.1) i).card : Nat) : Int) := by
      simp [Finset.sum_boole]
    rw [hcntO, ← Nat.cast_pow, Nat.cast_inj]
    rw [← Fintype.card_subtype]
    let goodO := {p : {ℓ // ℓ ∈ BgsLocal.otherLeaves target} × {x // x ∈ BgsLocal.keptRanks} //
        ∀ i ∈ S, ¬ BgsLocal.priorCoversReq (target, bgsUnrank e.1) (p.1.1, bgsUnrank p.2.1) i}
    let eGoodO : {pO : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves target} × {x // x ∈ BgsLocal.keptRanks} //
        ∀ a : {a // a ∈ A \ V}, ∀ i ∈ S, ¬ BgsLocal.priorCoversReq (target, bgsUnrank e.1) ((pO a).1.1, bgsUnrank (pO a).2.1) i} ≃
        ({a // a ∈ A \ V} → goodO) := {
      toFun := fun f a => ⟨f.1 a, f.2 a⟩
      invFun := fun g => ⟨fun a => (g a).1, fun a => (g a).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }
    rw [Fintype.card_congr eGoodO, Fintype.card_fun, Fintype.card_coe, Finset.card_sdiff_of_subset hVA]
    refine congrArg (· ^ (A.card - V.card)) ?_
    rw [← BgsLocal.D_count_eq_card_otherFailing target (bgsUnrank e.1) S]
    rw [Fintype.card_subtype]
    apply Finset.card_bij (fun (p : {ℓ // ℓ ∈ BgsLocal.otherLeaves target} × {x // x ∈ BgsLocal.keptRanks}) _ => (p.1.1, p.2.1))
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hp ⊢
      exact ⟨⟨p.1.2, p.2.2⟩, hp⟩
    · intro p1 _ p2 _ h; exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨(⟨p.1, hp.1.1⟩, ⟨p.2, hp.1.2⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩, rfl⟩

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.OccLocal
