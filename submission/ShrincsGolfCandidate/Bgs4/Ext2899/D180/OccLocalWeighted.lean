import ShrincsGolfCandidate.Bgs4.Ext2899.D180.OccLocal
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.OccStepV5

/-! Local coverage weighted by the number of priors at the target leaf. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ

open Codebook
open scoped BigOperators
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
attribute [local irreducible] bgsUnrank

private def rank (kept : Fin BGS_NK ≃ {k : Fin BGS_N // k ∈ BgsLocal.keptRanks}) (k : Fin BGS_NK) :
    Fin BGS_N := (kept k).val

private theorem binomPmf_1_32_eq (d k : Nat) (hk : k ≤ d) :
    binomPmf (1 / 32) d k = ((Nat.choose d k * 31 ^ (d - k) : Nat) : ℚ) / ((32 ^ d : Nat) : ℚ) := by
  unfold binomPmf
  have h1 : (1 - (1 / 32 : ℚ)) = (31 : ℚ) / 32 := by norm_num
  rw [h1, one_div, inv_pow, div_pow]
  have hpow : (32 : ℚ) ^ k * (32 : ℚ) ^ (d - k) = (32 : ℚ) ^ d := by
    rw [← pow_add, show k + (d - k) = d by omega]
  push_cast
  field_simp
  rw [mul_assoc, hpow]

/-- Condition on the hit set of the active owners' independent leaves,
    then use the local codebook certificate on each fiber. -/
theorem local_weighted_bound {q : Nat}
    (kept : Fin BGS_NK ≃ {k : Fin BGS_N // k ∈ BgsLocal.keptRanks})
    (A : Finset (Fin q)) (tgtLeaf : Fin 32) (G : Nat → ℚ) (hG : ∀ v, 0 ≤ G v)
    (hj1 : 1 ≤ A.card) (hj6 : A.card ≤ 10) :
    let j := A.card
    ((32 : ℚ) ^ j)⁻¹ * ∑ lA : {a // a ∈ A} → Fin 32,
      (((BGS_NK : ℚ) ^ (j + 1))⁻¹ *
        ∑ tgtRk : Fin BGS_NK, ∑ rA : {a // a ∈ A} → Fin BGS_NK,
          if ∀ i : Fin 6, ∃ a : {a // a ∈ A},
              BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (rank kept tgtRk))
                (lA a, bgsUnrank (rank kept (rA a))) i
          then (1 : ℚ) else 0) *
        (G (Finset.univ.filter fun a => lA a = tgtLeaf).card)
    ≤ ∑ v ∈ Finset.range j,
      (binomPmf (1 / 32) j (v + 1) * ((BgsLocal.fUb160 j (v + 1) : ℚ) / SCALE_160)) * G (v + 1) := by
  intro j
  have hcardA : Fintype.card {a // a ∈ A} = j := Fintype.card_coe A
  -- Group `lA` by `V = {a : {a // a ∈ A} | lA a = tgtLeaf}` via fiberwise sum over `Finset {a // a ∈ A}`
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun lA : {a // a ∈ A} → Fin 32 => Finset.univ.filter fun a => lA a = tgtLeaf)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  -- Also group `V` by `v = V.card ∈ 0..j`
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun V : Finset {a // a ∈ A} => V.card)
    (t := Finset.range (j + 1))
    (fun V _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa [hcardA] using Finset.card_le_univ V)))]
  rw [Finset.sum_range_succ']
  have hv0 : (∑ V ∈ Finset.univ.filter (fun V : Finset {a // a ∈ A} => V.card = 0),
      ∑ lA ∈ Finset.univ.filter (fun lA : {a // a ∈ A} → Fin 32 =>
          Finset.univ.filter (fun a => lA a = tgtLeaf) = V),
        (((BGS_NK : ℚ) ^ (j + 1))⁻¹ *
          ∑ tgtRk : Fin BGS_NK, ∑ rA : {a // a ∈ A} → Fin BGS_NK,
            if ∀ i : Fin 6, ∃ a : {a // a ∈ A},
                BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (rank kept tgtRk)) (lA a, bgsUnrank (rank kept (rA a))) i
            then (1 : ℚ) else 0) *
        (G (Finset.univ.filter fun a => lA a = tgtLeaf).card)) = 0 := by
    apply Finset.sum_eq_zero; intro V hV
    have hV0 : V = ∅ := Finset.card_eq_zero.mp (Finset.mem_filter.mp hV).2
    apply Finset.sum_eq_zero; intro lA hlA
    have hlV : (Finset.univ.filter fun a => lA a = tgtLeaf) = ∅ := (Finset.mem_filter.mp hlA).2.trans hV0
    have hsum0 : (∑ tgtRk : Fin BGS_NK, ∑ rA : {a // a ∈ A} → Fin BGS_NK,
        if ∀ i : Fin 6, ∃ a : {a // a ∈ A},
            BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (rank kept tgtRk)) (lA a, bgsUnrank (rank kept (rA a))) i
        then (1 : ℚ) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro tgtRk _; apply Finset.sum_eq_zero; intro rA _
      apply if_neg; intro hcov
      rcases hcov ⟨5, by decide⟩ with ⟨a, hc6⟩
      unfold BgsLocal.priorCoversReq at hc6
      simp only [lt_self_iff_false, ↓reduceDIte] at hc6
      have : a ∈ (∅ : Finset {a // a ∈ A}) := hlV ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc6.1⟩
      exact Finset.notMem_empty a this
    rw [hsum0, mul_zero, zero_mul]
  rw [hv0, add_zero, Finset.mul_sum]
  have hS : (0 : ℚ) < (SCALE_160 : ℚ) := by unfold SCALE_160 BgsLocal.SCALE_160; positivity
  have hstepV : ∀ v ∈ Finset.range j,
      ((32 : ℚ) ^ j)⁻¹ *
        (∑ V ∈ Finset.univ.filter (fun V : Finset {a // a ∈ A} => V.card = v + 1),
          ∑ lA ∈ Finset.univ.filter (fun lA : {a // a ∈ A} → Fin 32 =>
              Finset.univ.filter (fun a => lA a = tgtLeaf) = V),
            (((BGS_NK : ℚ) ^ (j + 1))⁻¹ *
              ∑ tgtRk : Fin BGS_NK, ∑ rA : {a // a ∈ A} → Fin BGS_NK,
                if ∀ i : Fin 6, ∃ a : {a // a ∈ A},
                    BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (rank kept tgtRk)) (lA a, bgsUnrank (rank kept (rA a))) i
                then (1 : ℚ) else 0) *
            (G (Finset.univ.filter fun a => lA a = tgtLeaf).card)) ≤
      (binomPmf (1 / 32) j (v + 1) * ((BgsLocal.fUb160 j (v + 1) : ℚ) / SCALE_160)) * G (v + 1) := by
    intro v hv
    have hvj : v + 1 ≤ j := Finset.mem_range.mp hv
    have havgNn := hG (v + 1)
    have hperV : ∀ V ∈ Finset.univ.filter (fun V : Finset {a // a ∈ A} => V.card = v + 1),
        (∑ lA ∈ Finset.univ.filter (fun lA : {a // a ∈ A} → Fin 32 =>
            Finset.univ.filter (fun a => lA a = tgtLeaf) = V),
          (((BGS_NK : ℚ) ^ (j + 1))⁻¹ *
            ∑ tgtRk : Fin BGS_NK, ∑ rA : {a // a ∈ A} → Fin BGS_NK,
              if ∀ i : Fin 6, ∃ a : {a // a ∈ A},
                  BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (rank kept tgtRk)) (lA a, bgsUnrank (rank kept (rA a))) i
              then (1 : ℚ) else 0) *
          (G (Finset.univ.filter fun a => lA a = tgtLeaf).card)) ≤
        (31 : ℚ) ^ (j - (v + 1)) * ((BgsLocal.fUb160 j (v + 1) : ℚ) / (SCALE_160 : ℚ)) *
          G (v + 1) := by
      intro V hV
      have hVcard : V.card = v + 1 := (Finset.mem_filter.mp hV).2
      have hpull :
          (∑ lA ∈ Finset.univ.filter (fun lA : {a // a ∈ A} → Fin 32 =>
              Finset.univ.filter (fun a => lA a = tgtLeaf) = V),
            (((BGS_NK : ℚ) ^ (j + 1))⁻¹ *
              ∑ tgtRk : Fin BGS_NK, ∑ rA : {a // a ∈ A} → Fin BGS_NK,
                if ∀ i : Fin 6, ∃ a : {a // a ∈ A},
                    BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (rank kept tgtRk)) (lA a, bgsUnrank (rank kept (rA a))) i
                then (1 : ℚ) else 0) *
            (G (Finset.univ.filter fun a => lA a = tgtLeaf).card)) =
          (((BGS_NK : ℚ) ^ (j + 1))⁻¹ *
            ∑ lA ∈ Finset.univ.filter (fun lA : {a // a ∈ A} → Fin 32 =>
                Finset.univ.filter (fun a => lA a = tgtLeaf) = V),
              ∑ tgtRk : Fin BGS_NK, ∑ rA : {a // a ∈ A} → Fin BGS_NK,
                if ∀ i : Fin 6, ∃ a : {a // a ∈ A},
                    BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (rank kept tgtRk)) (lA a, bgsUnrank (rank kept (rA a))) i
                then (1 : ℚ) else 0) *
          G (v + 1) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro lA hlA
        rw [(Finset.mem_filter.mp hlA).2, hVcard]
      rw [hpull]
      apply mul_le_mul_of_nonneg_right _ havgNn
      let V' : Finset (Fin q) := V.image Subtype.val
      have hV'A : V' ⊆ A := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩; exact a.2
      have hV'card : V'.card = v + 1 := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective, hVcard]
      let eLA : {lA : {a // a ∈ A} → Fin 32 // Finset.univ.filter (fun a => lA a = tgtLeaf) = V} ≃
          ({a // a ∈ A \ V'} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgtLeaf}) := {
        toFun := fun lA a => ⟨lA.1 ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩,
          Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_sdiff.mp a.2).2 (Finset.mem_image.mpr
            ⟨⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩, by rw [← lA.2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩, rfl⟩),
            Finset.mem_univ _⟩⟩
        invFun := fun off => ⟨fun a =>
          if h : a ∈ V then tgtLeaf
          else (off ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, fun hm => by
            rcases Finset.mem_image.mp hm with ⟨b, hb, hba⟩
            exact h (Subtype.ext hba ▸ hb)⟩⟩).1, by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases ha : a ∈ V
          · simp [ha]
          · simp only [ha, ↓reduceDIte]
            exact ⟨fun heq => absurd heq (Finset.mem_erase.mp (off _).2).1, False.elim⟩⟩
        left_inv := fun lA => by
          apply Subtype.ext; funext a; dsimp only
          by_cases ha : a ∈ V
          · simp only [ha, ↓reduceDIte]; rw [← lA.2] at ha; exact (Finset.mem_filter.mp ha).2.symm
          · simp [ha]
        right_inv := fun off => by
          funext a; apply Subtype.ext; dsimp only
          have hn : (⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩ : {x // x ∈ A}) ∉ V := fun hm =>
            (Finset.mem_sdiff.mp a.2).2 (Finset.mem_image.mpr ⟨_, hm, rfl⟩)
          simp [hn]
      }
      have hsV : ∀ off (a : {a // a ∈ A}), a ∈ V → (eLA.symm off).1 a = tgtLeaf := by
        intro off a ha
        show (if h : a ∈ V then tgtLeaf else _) = tgtLeaf
        rw [dif_pos ha]
      have hsO : ∀ off (a : {a // a ∈ A}) (hm : a.1 ∈ A \ V'), a ∉ V →
          (eLA.symm off).1 a = (off ⟨a.1, hm⟩).1 := by
        intro off a hm ha
        show (if h : a ∈ V then tgtLeaf else _) = _
        rw [dif_neg ha]
      by_cases hv3 : v + 1 ≤ 3
      · -- Exact IE via `localCover_sum_eq_ieLocalSum` + `BgsLocal.ieLocalSum_div_le_fUb160`!
        have hie := OccLocal.localCover_sum_eq_ieLocalSum kept tgtLeaf A V' hV'A
        have hsumEq :
            (∑ lA ∈ Finset.univ.filter (fun lA : {a // a ∈ A} → Fin 32 =>
                Finset.univ.filter (fun a => lA a = tgtLeaf) = V),
              ∑ tgtRk : Fin BGS_NK, ∑ rA : {a // a ∈ A} → Fin BGS_NK,
                if ∀ i : Fin 6, ∃ a : {a // a ∈ A},
                    BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (rank kept tgtRk)) (lA a, bgsUnrank (rank kept (rA a))) i
                then (1 : ℚ) else 0) =
            (BgsLocal.ieLocalSum j (v + 1) : ℚ) := by
          have hQ : (BgsLocal.ieLocalSum j (v + 1) : ℚ) =
              ((∑ tgtRk : Fin BGS_NK,
                ∑ rA : {a // a ∈ A} → Fin BGS_NK,
                ∑ off : {a // a ∈ A \ V'} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgtLeaf},
                  if ∀ i : Fin 6,
                    (∃ a : {a // a ∈ V'}, BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (rank kept tgtRk))
                        (tgtLeaf, bgsUnrank (rank kept (rA ⟨a.1, hV'A a.2⟩))) i) ∨
                    (∃ a : {a // a ∈ A \ V'}, BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (rank kept tgtRk))
                        ((off a).1, bgsUnrank (rank kept (rA ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩))) i)
                  then (1 : Nat) else 0 : Nat) : ℚ) := by
            rw [show j = A.card from rfl, ← hV'card, ← hie]; exact Int.cast_natCast _
          rw [hQ]
          push_cast
          rw [← Finset.sum_attach (Finset.univ.filter fun lA : {a // a ∈ A} → Fin 32 =>
                Finset.univ.filter (fun a => lA a = tgtLeaf) = V)]
          have hsubSum : (∑ lA ∈ (Finset.univ.filter fun lA : {a // a ∈ A} → Fin 32 =>
                Finset.univ.filter (fun a => lA a = tgtLeaf) = V).attach,
              ∑ tgtRk : Fin BGS_NK, ∑ rA : {a // a ∈ A} → Fin BGS_NK,
                if ∀ i : Fin 6, ∃ a : {a // a ∈ A},
                    BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (rank kept tgtRk)) (lA.1 a, bgsUnrank (rank kept (rA a))) i
                then (1 : ℚ) else 0) =
              ∑ lA : {lA : {a // a ∈ A} → Fin 32 // Finset.univ.filter (fun a => lA a = tgtLeaf) = V},
                ∑ tgtRk : Fin BGS_NK, ∑ rA : {a // a ∈ A} → Fin BGS_NK,
                  if ∀ i : Fin 6, ∃ a : {a // a ∈ A},
                      BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (rank kept tgtRk)) (lA.1 a, bgsUnrank (rank kept (rA a))) i
                  then (1 : ℚ) else 0 := by
            refine Finset.sum_bij (fun x _ => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
              (fun y _ => ⟨⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩, Finset.mem_attach _ _, rfl⟩)
              (fun _ _ => rfl)
          rw [hsubSum, ← Fintype.sum_equiv eLA.symm _ _ (fun _ => rfl)]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro tgtRk _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro rA _
          apply Finset.sum_congr rfl; intro off _
          have hiff :
              (∀ i : Fin 6, ∃ a : {a // a ∈ A},
                  BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (rank kept tgtRk)) ((eLA.symm off).1 a, bgsUnrank (rank kept (rA a))) i) ↔
              (∀ i : Fin 6,
                (∃ a : {a // a ∈ V'}, BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (rank kept tgtRk))
                    (tgtLeaf, bgsUnrank (rank kept (rA ⟨a.1, hV'A a.2⟩))) i) ∨
                (∃ a : {a // a ∈ A \ V'}, BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (rank kept tgtRk))
                    ((off a).1, bgsUnrank (rank kept (rA ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩))) i)) := by
            apply forall_congr'; intro i
            constructor
            · rintro ⟨a, hc⟩
              by_cases ha : a ∈ V
              · left
                refine ⟨⟨a.1, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩, ?_⟩
                rw [hsV off a ha] at hc; exact hc
              · right
                have haS : a.1 ∈ A \ V' := Finset.mem_sdiff.mpr ⟨a.2, fun hm => by
                  rcases Finset.mem_image.mp hm with ⟨b, hb, hba⟩
                  exact ha (Subtype.ext hba ▸ hb)⟩
                refine ⟨⟨a.1, haS⟩, ?_⟩
                rw [hsO off a haS ha] at hc; exact hc
            · rintro (⟨a, hc⟩ | ⟨a, hc⟩)
              · rcases Finset.mem_image.mp a.2 with ⟨b, hbV, hba⟩
                refine ⟨b, ?_⟩
                have hbe : b = ⟨a.1, hV'A a.2⟩ := Subtype.ext hba
                rw [hsV off b hbV, hbe]; exact hc
              · have hn : (⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩ : {x // x ∈ A}) ∉ V := fun hm =>
                  (Finset.mem_sdiff.mp a.2).2 (Finset.mem_image.mpr ⟨_, hm, rfl⟩)
                refine ⟨⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩, ?_⟩
                rw [hsO off _ a.2 hn]; exact hc
          split_ifs with hc1 hc2 hc2
          · rfl
          · exact absurd (hiff.mp hc1) hc2
          · exact absurd (hiff.mpr hc2) hc1
          · rfl
        rw [hsumEq]
        have hdiv := BgsLocal.ieLocalSum_div_le_fUb160 j (v + 1) hj1 hj6 (by omega) hv3 hvj
        have hpos : (0 : ℚ) < (BGS_NK : ℚ) ^ (j + 1) * (31 : ℚ) ^ (j - (v + 1)) := by
          unfold BGS_NK; positivity
        have hS_eq : (BgsLocal.SCALE_160 : ℚ) = (SCALE_160 : ℚ) := rfl
        rw [hS_eq] at hdiv
        rw [div_le_iff₀ hpos] at hdiv
        have hNpos : (0 : ℚ) < (BGS_NK : ℚ) ^ (j + 1) := by unfold BGS_NK; positivity
        rw [inv_mul_eq_div, div_le_iff₀ hNpos]
        linarith
      · -- `v + 1 > 3`: `fUb160 j (v + 1) = SCALE_160`, so RHS is `31^(j - (v + 1))` — trivial indicator `≤ 1`!
        have hf1 : BgsLocal.fUb160 j (v + 1) = SCALE_160 := by
          have hj_cases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by omega
          have hv_cases : v + 1 = 4 ∨ v + 1 = 5 ∨ v + 1 = 6 ∨ v + 1 = 7 ∨ v + 1 = 8 ∨ v + 1 = 9 ∨ v + 1 = 10 := by omega
          rcases hj_cases with h | h | h | h | h | h | h | h | h | h <;> rw [h] <;>
            rcases hv_cases with hv' | hv' | hv' | hv' | hv' | hv' | hv' <;> rw [hv'] <;> rfl
        rw [hf1, div_self (ne_of_gt hS), mul_one]
        have hind : ∀ lA : {a // a ∈ A} → Fin 32,
            (∑ tgtRk : Fin BGS_NK, ∑ rA : {a // a ∈ A} → Fin BGS_NK,
              if ∀ i : Fin 6, ∃ a : {a // a ∈ A},
                  BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (rank kept tgtRk)) (lA a, bgsUnrank (rank kept (rA a))) i
              then (1 : ℚ) else 0) ≤ (BGS_NK : ℚ) ^ (j + 1) := by
          intro lA
          calc (∑ tgtRk : Fin BGS_NK, ∑ rA : {a // a ∈ A} → Fin BGS_NK,
                  if ∀ i : Fin 6, ∃ a : {a // a ∈ A},
                      BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (rank kept tgtRk)) (lA a, bgsUnrank (rank kept (rA a))) i
                  then (1 : ℚ) else 0)
              ≤ ∑ _tgtRk : Fin BGS_NK, ∑ _rA : {a // a ∈ A} → Fin BGS_NK, (1 : ℚ) :=
                Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
            _ = (BGS_NK : ℚ) ^ (j + 1) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcardA,
                  nsmul_eq_mul, mul_one, Nat.cast_pow]; ring
        calc ((BGS_NK : ℚ) ^ (j + 1))⁻¹ *
              (∑ lA ∈ Finset.univ.filter (fun lA : {a // a ∈ A} → Fin 32 =>
                  Finset.univ.filter (fun a => lA a = tgtLeaf) = V),
                ∑ tgtRk : Fin BGS_NK, ∑ rA : {a // a ∈ A} → Fin BGS_NK,
                  if ∀ i : Fin 6, ∃ a : {a // a ∈ A},
                      BgsLocal.priorCoversReq (tgtLeaf, bgsUnrank (rank kept tgtRk)) (lA a, bgsUnrank (rank kept (rA a))) i
                  then (1 : ℚ) else 0)
            ≤ ((BGS_NK : ℚ) ^ (j + 1))⁻¹ *
              ∑ _lA ∈ Finset.univ.filter (fun lA : {a // a ∈ A} → Fin 32 =>
                  Finset.univ.filter (fun a => lA a = tgtLeaf) = V), (BGS_NK : ℚ) ^ (j + 1) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun lA _ => hind lA) (by unfold BGS_NK; positivity)
          _ = ((Finset.univ.filter (fun lA : {a // a ∈ A} → Fin 32 =>
                  Finset.univ.filter (fun a => lA a = tgtLeaf) = V)).card : ℚ) := by
              rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm (((BGS_NK : ℚ) ^ (j + 1))⁻¹),
                  mul_assoc, inv_mul_cancel₀ (by unfold BGS_NK; positivity), mul_one]
          _ = (31 : ℚ) ^ (j - (v + 1)) := by
              have hc : (Finset.univ.filter (fun lA : {a // a ∈ A} → Fin 32 =>
                  Finset.univ.filter (fun a => lA a = tgtLeaf) = V)).card = 31 ^ (j - (v + 1)) := by
                rw [← Fintype.card_subtype, Fintype.card_congr eLA, Fintype.card_fun,
                    Fintype.card_coe, Fintype.card_coe, BgsLocal.card_otherLeaves,
                    Finset.card_sdiff_of_subset hV'A, hV'card]
              exact_mod_cast hc
    have hsumV := Finset.sum_le_sum hperV
    rw [Finset.sum_const, nsmul_eq_mul] at hsumV
    have hpowCard : (Finset.univ.filter (fun V : Finset {a // a ∈ A} => V.card = v + 1)).card =
        Nat.choose j (v + 1) := by
      rw [show (Finset.univ.filter fun V : Finset {a // a ∈ A} => V.card = v + 1) =
          Finset.powersetCard (v + 1) (Finset.univ : Finset {a // a ∈ A}) from by
        ext V; simp [Finset.mem_powersetCard]]
      rw [Finset.card_powersetCard, Finset.card_univ, hcardA]
    rw [hpowCard] at hsumV
    have h1 := mul_le_mul_of_nonneg_left hsumV (by positivity : (0 : ℚ) ≤ ((32 : ℚ) ^ j)⁻¹)
    refine h1.trans ?_
    have hbinom : ((32 : ℚ) ^ j)⁻¹ *
        ((Nat.choose j (v + 1) : ℚ) * ((31 : ℚ) ^ (j - (v + 1)) *
          ((BgsLocal.fUb160 j (v + 1) : ℚ) / (SCALE_160 : ℚ)) *
          G (v + 1))) =
        (binomPmf (1 / 32) j (v + 1) * ((BgsLocal.fUb160 j (v + 1) : ℚ) / (SCALE_160 : ℚ))) *
          G (v + 1) := by
      rw [binomPmf_1_32_eq j (v + 1) hvj]; push_cast; ring
    rw [hbinom]
  exact Finset.sum_le_sum hstepV

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ
