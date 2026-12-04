import ShrincsGolfCandidate.Wct5.WctTripleEvaluators

namespace ShrincsGolfCandidate.Wct5.WctTriples

open ShrincsGolfCandidate.Wct5
open ShrincsGolfCandidate.Wct5.Codebook
open scoped BigOperators

/-! ### 5. Box Product / Symmetry Identities and Closed-Form `wConstrained` Proofs -/

private theorem card_box_eq_prod (w k : Nat) (cs : Fin k → Fin w) :
    (Finset.univ.filter fun u : Fin k → Fin w => ∀ i : Fin k, (u i).val < (cs i).val).card =
      ∏ i : Fin k, (cs i).val := by
  rw [← Fintype.card_subtype]
  let e : {u : Fin k → Fin w // ∀ i : Fin k, (u i).val < (cs i).val} ≃
      ((i : Fin k) → Fin (cs i).val) := {
    toFun := fun ⟨u, hu⟩ i => ⟨(u i).val, hu i⟩
    invFun := fun f => ⟨fun i => ⟨(f i).val, lt_trans (f i).isLt (cs i).isLt⟩, fun i => (f i).isLt⟩
    left_inv := fun ⟨u, _⟩ => by apply Subtype.ext; funext i; apply Fin.ext; rfl
    right_inv := fun f => by funext i; apply Fin.ext; rfl
  }
  rw [Fintype.card_congr e, Fintype.card_pi]
  simp

private theorem sum_prefixCount_eq_prod (w V k : Nat) (cs : Fin k → Fin w)
    (hsum : ∑ i : Fin k, (cs i).val ≤ V) :
    (∑ a ∈ Finset.range (V + 1), prefixCount w k cs a) = ∏ i : Fin k, (cs i).val := by
  let S : Finset (Fin k → Fin w) :=
    Finset.univ.filter fun u : Fin k → Fin w => ∀ i : Fin k, (u i).val < (cs i).val
  have hmaps : ∀ u ∈ S, (∑ i : Fin k, (u i).val) ∈ Finset.range (V + 1) := by
    intro u hu
    have hlt := (Finset.mem_filter.mp hu).2
    have hle : ∑ i : Fin k, (u i).val ≤ ∑ i : Fin k, (cs i).val :=
      Finset.sum_le_sum (fun i _ => le_of_lt (hlt i))
    exact Finset.mem_range.mpr (by omega)
  rw [← card_box_eq_prod w k cs, Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl; intro a _
  rw [← card_prefix_eq w k cs a]
  congr 1; ext u; simp [S]

private theorem two_mul_sum_a_prefixCount (w V k : Nat) (cs : Fin k → Fin w)
    (hpos : ∀ i : Fin k, 1 ≤ (cs i).val) (hsum : ∑ i : Fin k, (cs i).val ≤ V) :
    2 * (∑ a ∈ Finset.range (V + 1), a * prefixCount w k cs a) =
      (∏ i : Fin k, (cs i).val) * ((∑ i : Fin k, (cs i).val) - k) := by
  let S : Finset (Fin k → Fin w) :=
    Finset.univ.filter fun u : Fin k → Fin w => ∀ i : Fin k, (u i).val < (cs i).val
  have hmaps : ∀ u ∈ S, (∑ i : Fin k, (u i).val) ∈ Finset.range (V + 1) := by
    intro u hu
    have hlt := (Finset.mem_filter.mp hu).2
    have hle : ∑ i : Fin k, (u i).val ≤ ∑ i : Fin k, (cs i).val :=
      Finset.sum_le_sum (fun i _ => le_of_lt (hlt i))
    exact Finset.mem_range.mpr (by omega)
  have hfib : (∑ a ∈ Finset.range (V + 1), a * prefixCount w k cs a) =
      ∑ u ∈ S, ∑ i : Fin k, (u i).val := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_congr rfl; intro a _
    have hconst : (∑ u ∈ S.filter (fun u => ∑ i : Fin k, (u i).val = a), ∑ i : Fin k, (u i).val) =
        ∑ _ ∈ S.filter (fun u => ∑ i : Fin k, (u i).val = a), a :=
      Finset.sum_congr rfl (fun u hu => (Finset.mem_filter.mp hu).2)
    rw [hconst, Finset.sum_const, smul_eq_mul, Nat.mul_comm, ← card_prefix_eq w k cs a]
    congr 2; ext u; simp [S]
  rw [hfib]
  let flip : (Fin k → Fin w) → (Fin k → Fin w) := fun u i =>
    ⟨(cs i).val - 1 - (u i).val, by have := (cs i).isLt; omega⟩
  have hflip_mem : ∀ u ∈ S, flip u ∈ S := by
    intro u hu
    have hlt := (Finset.mem_filter.mp hu).2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, flip]
    intro i; have := hpos i; have := hlt i; omega
  have hflip_inv : ∀ u ∈ S, flip (flip u) = u := by
    intro u hu
    have hlt := (Finset.mem_filter.mp hu).2
    funext i; apply Fin.ext; dsimp only [flip]
    have := hpos i; have := hlt i; omega
  have hflip_sum : ∑ u ∈ S, ∑ i : Fin k, (flip u i).val = ∑ u ∈ S, ∑ i : Fin k, (u i).val := by
    refine Finset.sum_bij (fun u _ => flip u) hflip_mem
      (fun u1 hu1 u2 hu2 h => by rw [← hflip_inv u1 hu1, ← hflip_inv u2 hu2, h])
      (fun u hu => ⟨flip u, hflip_mem u hu, hflip_inv u hu⟩) (fun _ _ => rfl)
  have hpair : ∀ u ∈ S,
      (∑ i : Fin k, (u i).val) + (∑ i : Fin k, (flip u i).val) = (∑ i : Fin k, (cs i).val) - k := by
    intro u hu
    have hlt := (Finset.mem_filter.mp hu).2
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ i : Fin k, (u i).val + (flip u i).val = (cs i).val - 1 := by
      intro i; dsimp only [flip]; have := hpos i; have := hlt i; omega
    have hsum1 : (∑ i : Fin k, ((cs i).val - 1)) + k = ∑ i : Fin k, (cs i).val := by
      have hadd : (∑ i : Fin k, ((cs i).val - 1)) + ∑ _ : Fin k, (1 : Nat) = ∑ i : Fin k, (cs i).val := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => by have := hpos i; omega)
      simpa using hadd
    rw [Finset.sum_congr rfl (fun i _ => hpt i)]
    omega
  calc 2 * (∑ u ∈ S, ∑ i : Fin k, (u i).val)
      = (∑ u ∈ S, ∑ i : Fin k, (u i).val) + (∑ u ∈ S, ∑ i : Fin k, (flip u i).val) := by
          rw [hflip_sum]; omega
    _ = ∑ u ∈ S, ((∑ i : Fin k, (u i).val) + (∑ i : Fin k, (flip u i).val)) :=
          (Finset.sum_add_distrib).symm
    _ = ∑ _ ∈ S, ((∑ i : Fin k, (cs i).val) - k) := Finset.sum_congr rfl hpair
    _ = S.card * ((∑ i : Fin k, (cs i).val) - k) := by rw [Finset.sum_const, smul_eq_mul]
    _ = (∏ i : Fin k, (cs i).val) * ((∑ i : Fin k, (cs i).val) - k) := by rw [card_box_eq_prod]

private theorem dpBounded_one (w s : Nat) :
    dpBounded w 1 s = if s < w then 1 else 0 := by
  simp only [dpBounded, convSpec]
  by_cases h : s < w
  · rw [if_pos h, Finset.sum_eq_single s]
    · simp
    · intro d _ hne
      by_cases hle : d ≤ s
      · simp [hle, show s - d ≠ 0 by omega]
      · simp [hle]
    · intro hmem; exact absurd (Finset.mem_range.mpr h) hmem
  · rw [if_neg h]
    apply Finset.sum_eq_zero; intro d hd
    have hdw := Finset.mem_range.mp hd
    simp [show d ≤ s by omega, show s - d ≠ 0 by omega]

theorem dpBounded_two_24 (s : Nat) (hs : s ≤ WCT_VC_B) :
    dpBounded WCT_WC_B 2 s = if s < 24 then s + 1 else 47 - s := by
  rw [← wctCntBFast_spec 2 s hs]
  simp only [WCT_VC_B] at hs
  interval_cases s <;> rfl

/-- Closed-form `wConstrained (L - 1) (Fin.snoc csPrev cLast)` when `V = (w - 1) + B`. -/
private theorem wConstrained_last (L w V B : Nat) (hL : 2 ≤ L) (hw : 0 < w)
    (hB : V = (w - 1) + B)
    (csPrev : Fin (L - 2) → Fin w) (cLast : Fin w)
    (hsum : (∑ i : Fin (L - 2), (csPrev i).val) + cLast.val ≤ V) :
    wConstrained L w V (L - 1) (Fin.snoc csPrev cLast ∘ Fin.cast (by omega)) =
      (∏ i : Fin (L - 2), (csPrev i).val) * cLast.val -
        ∑ u ∈ Finset.range B, prefixCount w (L - 2) csPrev u * min cLast.val (B - u) := by
  let cs : Fin (L - 2 + 1) → Fin w := Fin.snoc csPrev cLast
  have hcast : wConstrained L w V (L - 1) (cs ∘ Fin.cast (by omega)) =
      wConstrained L w V (L - 2 + 1) cs :=
    wConstrained_cast (by omega) _ cs (fun x => rfl)
  rw [hcast]
  unfold wConstrained
  have hsumCs : ∑ i : Fin (L - 2 + 1), (cs i).val ≤ V := by
    rw [Fin.sum_univ_castSucc]; simp [cs]; exact hsum
  have hprodCs : ∏ i : Fin (L - 2 + 1), (cs i).val = (∏ i : Fin (L - 2), (csPrev i).val) * cLast.val := by
    rw [Fin.prod_univ_castSucc]; simp [cs]
  have hsplit :
      (∑ a ∈ Finset.range (V + 1), prefixCount w (L - 2 + 1) cs a * dpBounded w (L - (L - 2 + 1)) (V - a)) +
        (∑ a ∈ Finset.range B, prefixCount w (L - 2 + 1) cs a) =
      ∑ a ∈ Finset.range (V + 1), prefixCount w (L - 2 + 1) cs a := by
    have hBsub : (∑ a ∈ Finset.range B, prefixCount w (L - 2 + 1) cs a) =
        ∑ a ∈ Finset.range (V + 1), if a < B then prefixCount w (L - 2 + 1) cs a else 0 := by
      rw [show V + 1 = B + (V + 1 - B) by omega, Finset.sum_range_add]
      have hhi : (∑ j ∈ Finset.range (V + 1 - B), if B + j < B then prefixCount w (L - 2 + 1) cs (B + j) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp
      rw [hhi]; simp only [Nat.add_zero]
      apply Finset.sum_congr rfl; intro a ha; simp [Finset.mem_range.mp ha]
    rw [hBsub, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a ha
    have haLe : a ≤ V := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [show L - (L - 2 + 1) = 1 by omega, dpBounded_one]
    by_cases hlt : a < B
    · simp [hlt, show ¬ (V - a < w) by omega]
    · simp [hlt, show V - a < w by omega]
  have hpreConv : ∀ a, prefixCount w (L - 2 + 1) cs a = convSpec cLast.val (prefixCount w (L - 2) csPrev) a := by
    intro a
    have hfun : (fun i : Fin (L - 2) => cs i.castSucc) = csPrev := funext fun i => by simp [cs]
    simp only [prefixCount, hfun]
    simp [cs]
  have hdot : (∑ a ∈ Finset.range B, prefixCount w (L - 2 + 1) cs a) =
      ∑ u ∈ Finset.range B, prefixCount w (L - 2) csPrev u * min cLast.val (B - u) := by
    simp_rw [hpreConv]
    exact sum_convSpec_eq_dotMin cLast.val B (prefixCount w (L - 2) csPrev)
  rw [sum_prefixCount_eq_prod w V (L - 2 + 1) cs hsumCs, hprodCs, hdot] at hsplit
  omega

/-- Closed-form `wConstrained` for Shape B `k = 3` (`L = 5, w = 24, V = 35, B = 12`). -/
theorem wConstrained_three_B (cs : Fin 3 → Fin 24)
    (hpos : ∀ i : Fin 3, 1 ≤ (cs i).val) (hsum : ∑ i : Fin 3, (cs i).val ≤ WCT_VC_B) :
    wConstrained 5 WCT_WC_B WCT_VC_B 3 cs =
      ((∏ i : Fin 3, (cs i).val) * (40 + (WCT_VC_B - ∑ i : Fin 3, (cs i).val)) -
        2 * (∑ a ∈ Finset.range 12, 2 * (12 - a) * prefixCount WCT_WC_B 3 cs a)) / 2 := by
  unfold wConstrained
  have hrel : ∀ a ∈ Finset.range (WCT_VC_B + 1),
      prefixCount WCT_WC_B 3 cs a * dpBounded WCT_WC_B (5 - 3) (WCT_VC_B - a) +
        (if a < 12 then 2 * (12 - a) * prefixCount WCT_WC_B 3 cs a else 0) +
        a * prefixCount WCT_WC_B 3 cs a = 36 * prefixCount WCT_WC_B 3 cs a := by
    intro a ha
    have haLe : a ≤ WCT_VC_B := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hdp := dpBounded_two_24 (WCT_VC_B - a) (by omega)
    change prefixCount WCT_WC_B 3 cs a * dpBounded WCT_WC_B 2 (WCT_VC_B - a) +
      (if a < 12 then 2 * (12 - a) * prefixCount WCT_WC_B 3 cs a else 0) +
      a * prefixCount WCT_WC_B 3 cs a = 36 * prefixCount WCT_WC_B 3 cs a
    rw [hdp]
    simp only [WCT_VC_B] at haLe ⊢
    by_cases hlt : a < 12
    · have hge : ¬ (35 - a < 24) := by omega
      simp only [hlt, hge, ↓reduceIte]
      have hcoe : (47 - (35 - a)) + 2 * (12 - a) + a = 36 := by omega
      calc prefixCount WCT_WC_B 3 cs a * (47 - (35 - a)) + 2 * (12 - a) * prefixCount WCT_WC_B 3 cs a + a * prefixCount WCT_WC_B 3 cs a
          = ((47 - (35 - a)) + 2 * (12 - a) + a) * prefixCount WCT_WC_B 3 cs a := by ring
        _ = 36 * prefixCount WCT_WC_B 3 cs a := by rw [hcoe]
    · have hlt2 : 35 - a < 24 := by omega
      simp only [hlt, hlt2, ↓reduceIte, Nat.add_zero]
      have hcoe : (35 - a + 1) + a = 36 := by omega
      calc prefixCount WCT_WC_B 3 cs a * (35 - a + 1) + a * prefixCount WCT_WC_B 3 cs a
          = ((35 - a + 1) + a) * prefixCount WCT_WC_B 3 cs a := by ring
        _ = 36 * prefixCount WCT_WC_B 3 cs a := by rw [hcoe]
  have hsumEq := Finset.sum_congr rfl hrel
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_prefixCount_eq_prod WCT_WC_B WCT_VC_B 3 cs hsum] at hsumEq
  have hcorr : (∑ a ∈ Finset.range (WCT_VC_B + 1), if a < 12 then 2 * (12 - a) * prefixCount WCT_WC_B 3 cs a else 0) =
      ∑ a ∈ Finset.range 12, 2 * (12 - a) * prefixCount WCT_WC_B 3 cs a := by
    rw [show WCT_VC_B + 1 = 12 + (WCT_VC_B + 1 - 12) by simp [WCT_VC_B], Finset.sum_range_add]
    have hhi : (∑ j ∈ Finset.range (WCT_VC_B + 1 - 12), if 12 + j < 12 then 2 * (12 - (12 + j)) * prefixCount WCT_WC_B 3 cs (12 + j) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp
    rw [hhi, Nat.add_zero]
    apply Finset.sum_congr rfl; intro a ha; simp [Finset.mem_range.mp ha]
  rw [hcorr] at hsumEq
  have h2 := two_mul_sum_a_prefixCount WCT_WC_B WCT_VC_B 3 cs hpos hsum
  have hge3 : 3 ≤ ∑ i : Fin 3, (cs i).val := by
    calc 3 = ∑ _ : Fin 3, (1 : Nat) := by simp
      _ ≤ ∑ i : Fin 3, (cs i).val := Finset.sum_le_sum (fun i _ => hpos i)
  have hmul : (∏ i : Fin 3, (cs i).val) * (40 + (WCT_VC_B - ∑ i : Fin 3, (cs i).val)) =
      2 * (36 * ∏ i : Fin 3, (cs i).val) -
        (∏ i : Fin 3, (cs i).val) * ((∑ i : Fin 3, (cs i).val) - 3) := by
    have h1 : 40 + (WCT_VC_B - ∑ i : Fin 3, (cs i).val) + ((∑ i : Fin 3, (cs i).val) - 3) = 72 := by
      simp only [WCT_VC_B] at hsum ⊢; omega
    have h2' : (∏ i : Fin 3, (cs i).val) * (40 + (WCT_VC_B - ∑ i : Fin 3, (cs i).val)) +
        (∏ i : Fin 3, (cs i).val) * ((∑ i : Fin 3, (cs i).val) - 3) =
        2 * (36 * ∏ i : Fin 3, (cs i).val) := by
      calc _ = (∏ i : Fin 3, (cs i).val) *
                 (40 + (WCT_VC_B - ∑ i : Fin 3, (cs i).val) + ((∑ i : Fin 3, (cs i).val) - 3)) := by ring
        _ = (∏ i : Fin 3, (cs i).val) * 72 := by rw [h1]
        _ = 2 * (36 * ∏ i : Fin 3, (cs i).val) := by ring
    omega
  rw [hmul, ← h2]
  have h2eq : 2 * (∑ a ∈ Finset.range (WCT_VC_B + 1), prefixCount WCT_WC_B 3 cs a * dpBounded WCT_WC_B (5 - 3) (WCT_VC_B - a)) =
      2 * (36 * ∏ i : Fin 3, (cs i).val) -
        2 * (∑ a ∈ Finset.range (WCT_VC_B + 1), a * prefixCount WCT_WC_B 3 cs a) -
        2 * (∑ a ∈ Finset.range 12, 2 * (12 - a) * prefixCount WCT_WC_B 3 cs a) := by omega
  rw [← h2eq]; omega

/-- Connect `ECard L w V (L - 1)` directly to `sumDistB w B (baseLast w B) (L - 2) V 1 initB`. -/
theorem ECard_last_eq_sumDistB (L w V B : Nat) (hL : 2 ≤ L) (hw : 0 < w) (hB : 0 < B)
    (hV : V = (w - 1) + B) :
    ECard L w V (L - 1) =
      sumDistB w B (baseLast w B) (L - 2) V 1 (1 :: List.replicate (B - 1) 0) := by
  rw [ECard_eq_sum_prefix L w V hw (L - 1) (by omega)]
  -- Split `cs : Fin (L - 1) → Fin w` into `(csPrev : Fin (L - 2) → Fin w, cLast : Fin w)`
  let eLast : (Fin (L - 1) → Fin w) ≃ (Fin (L - 2) → Fin w) × Fin w := {
    toFun := fun cs => (fun i => cs ⟨i.val, by omega⟩, cs ⟨L - 2, by omega⟩)
    invFun := fun p => Fin.snoc p.1 p.2 ∘ Fin.cast (by omega)
    left_inv := fun cs => by
      funext i; dsimp only [Function.comp_apply, Fin.cast]
      by_cases hlt : i.val < L - 2
      · have h : (⟨i.val, by omega⟩ : Fin (L - 2 + 1)) = (⟨i.val, hlt⟩ : Fin (L - 2)).castSucc := rfl
        rw [h, Fin.snoc_castSucc]
      · have h : (⟨i.val, by omega⟩ : Fin (L - 2 + 1)) = Fin.last (L - 2) := Fin.ext (by simp only [Fin.val_last]; have := i.isLt; omega)
        rw [h, Fin.snoc_last]; congr 1; apply Fin.ext; dsimp only; have := i.isLt; omega
    right_inv := fun ⟨p1, p2⟩ => by
      apply Prod.ext
      · funext i
        have h : (⟨i.val, by omega⟩ : Fin (L - 2 + 1)) = i.castSucc := rfl
        simp [h]
      · have h : (⟨L - 2, by omega⟩ : Fin (L - 2 + 1)) = Fin.last (L - 2) := rfl
        simp [h]
  }
  let termPrev : (Fin (L - 2) → Fin w) → Nat := fun csPrev =>
    ∑ cLast : Fin w,
      let cs : Fin (L - 1) → Fin w := Fin.snoc csPrev cLast ∘ Fin.cast (by omega)
      if ∑ i : Fin (L - 1), (cs i).val ≤ V then
        dpBounded w (L - (L - 1)) (V - ∑ i : Fin (L - 1), (cs i).val) *
          wConstrained L w V (L - 1) cs * wConstrained L w V (L - 1) cs
      else 0
  have hsplit : (∑ cs : Fin (L - 1) → Fin w,
      if ∑ i : Fin (L - 1), (cs i).val ≤ V then
        dpBounded w (L - (L - 1)) (V - ∑ i : Fin (L - 1), (cs i).val) *
          wConstrained L w V (L - 1) cs * wConstrained L w V (L - 1) cs
      else 0) = ∑ csPrev : Fin (L - 2) → Fin w, termPrev csPrev := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv eLast _ _ (fun cs => ?_)
    have hinv : eLast.symm (eLast cs) = cs := eLast.symm_apply_apply cs
    have hcsEq : (Fin.snoc (eLast cs).1 (eLast cs).2 ∘ Fin.cast (by omega) : Fin (L - 1) → Fin w) = cs := hinv
    dsimp only [termPrev]
    rw [hcsEq]
  rw [hsplit]
  have hsumSnoc : ∀ (csPrev : Fin (L - 2) → Fin w) (cLast : Fin w),
      (∑ i : Fin (L - 1), ((Fin.snoc csPrev cLast ∘ Fin.cast (by omega)) i).val) =
        (∑ i : Fin (L - 2), (csPrev i).val) + cLast.val := by
    intro csPrev cLast
    let fSnoc : Fin (L - 2 + 1) → Fin w := Fin.snoc csPrev cLast
    have h1 : (∑ i : Fin (L - 1), ((Fin.snoc csPrev cLast ∘ Fin.cast (by omega)) i).val) =
        ∑ j : Fin (L - 2 + 1), (fSnoc j).val :=
      Finset.sum_bij (fun i _ => Fin.cast (by omega) i) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa [Fin.ext_iff] using h))
        (fun y _ => ⟨Fin.cast (by omega) y, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    rw [h1, Fin.sum_univ_castSucc]; simp [fSnoc]
  have hspec := sumDistB_spec w V B hw hB (L - 2) (baseLast w B) termPrev
    (fun csPrev ⟨i0, hi0⟩ => by
      dsimp only [termPrev]
      apply Finset.sum_eq_zero; intro cLast _
      split_ifs
      · have hw0 : wConstrained L w V (L - 1) (Fin.snoc csPrev cLast ∘ Fin.cast (by omega)) = 0 := by
          unfold wConstrained
          apply Finset.sum_eq_zero; intro a _
          rw [prefixCount_zero_of_exists_zero w _ _ a ⟨⟨i0.val, by omega⟩, by
            have h : (⟨i0.val, by omega⟩ : Fin (L - 2 + 1)) = i0.castSucc := rfl
            simp [h, hi0]⟩]; simp
        rw [hw0]; simp
      · rfl)
    (fun csPrev hgt => by
      dsimp only [termPrev]
      apply Finset.sum_eq_zero; intro cLast _
      have hge : ∑ i : Fin (L - 2), (csPrev i).val ≤
          ∑ i : Fin (L - 1), ((Fin.snoc csPrev cLast ∘ Fin.cast (by omega)) i).val := by
        rw [hsumSnoc csPrev cLast]; omega
      rw [if_neg (by omega)])
    (fun csPrev distB hpos hsum hlen hdist => by
      dsimp only [termPrev, baseLast]
      set remSum := V - ∑ i : Fin (L - 2), (csPrev i).val
      -- Rewrite RHS `∑ cLast : Fin w` over `Finset.range w`
      let fc : Nat → Nat := fun c =>
        if hc : c < w then
          let cLast : Fin w := ⟨c, hc⟩
          let cs : Fin (L - 1) → Fin w := Fin.snoc csPrev cLast ∘ Fin.cast (by omega)
          if ∑ i : Fin (L - 1), (cs i).val ≤ V then
            dpBounded w (L - (L - 1)) (V - ∑ i : Fin (L - 1), (cs i).val) *
              wConstrained L w V (L - 1) cs * wConstrained L w V (L - 1) cs
          else 0
        else 0
      have hrhs : (∑ cLast : Fin w,
          let cs : Fin (L - 1) → Fin w := Fin.snoc csPrev cLast ∘ Fin.cast (by omega)
          if ∑ i : Fin (L - 1), (cs i).val ≤ V then
            dpBounded w (L - (L - 1)) (V - ∑ i : Fin (L - 1), (cs i).val) *
              wConstrained L w V (L - 1) cs * wConstrained L w V (L - 1) cs
          else 0) = ∑ c ∈ Finset.range w, fc c := by
        rw [← Fin.sum_univ_eq_sum_range fc w]
        apply Finset.sum_congr rfl; intro c _; simp [fc, c.isLt]
      rw [hrhs]
      set lo := if remSum ≥ w then remSum - (w - 1) else 1
      set hi := min (w - 1) remSum
      have hfc_eq : ∀ c ∈ Finset.range w, fc c =
          if lo ≤ c ∧ c ≤ hi then
            let wc := (∏ i : Fin (L - 2), (csPrev i).val) * c - dotMinGo c B distB
            wc * wc
          else 0 := by
        intro c hcMem
        have hcw : c < w := Finset.mem_range.mp hcMem
        dsimp only [fc]
        rw [dif_pos hcw, hsumSnoc csPrev ⟨c, hcw⟩, show L - (L - 1) = 1 by omega]
        by_cases hband : lo ≤ c ∧ c ≤ hi
        · rw [if_pos hband]
          have hleV : (∑ i : Fin (L - 2), (csPrev i).val) + c ≤ V := by omega
          have hltw : V - ((∑ i : Fin (L - 2), (csPrev i).val) + c) < w := by
            dsimp only [lo, remSum] at hband; split_ifs at hband <;> omega
          rw [if_pos hleV, dpBounded_one, if_pos hltw, one_mul]
          have hwc := wConstrained_last L w V B hL hw hV csPrev ⟨c, hcw⟩ hleV
          have hdotEq : dotMinGo c B distB = ∑ u ∈ Finset.range B, prefixCount w (L - 2) csPrev u * min c (B - u) := by
            rw [dotMinGo_eq_sum c B distB hlen]
            apply Finset.sum_congr rfl; intro u hu
            rw [hdist u (Finset.mem_range.mp hu)]
          rw [hwc, hdotEq]
        · rw [if_neg hband]
          by_cases hc0 : c = 0
          · subst hc0
            split_ifs
            · have hw0 : wConstrained L w V (L - 1) (Fin.snoc csPrev ⟨0, hcw⟩ ∘ Fin.cast (by omega)) = 0 := by
                unfold wConstrained
                apply Finset.sum_eq_zero; intro a _
                rw [prefixCount_zero_of_exists_zero w _ _ a ⟨⟨L - 2, by omega⟩, by
                  have h : (⟨L - 2, by omega⟩ : Fin (L - 2 + 1)) = Fin.last (L - 2) := rfl
                  simp [h]⟩]; simp
              rw [hw0]; simp
            · rfl
          · by_cases hleV : (∑ i : Fin (L - 2), (csPrev i).val) + c ≤ V
            · rw [if_pos hleV, dpBounded_one]
              have hnotw : ¬ (V - ((∑ i : Fin (L - 2), (csPrev i).val) + c) < w) := by
                dsimp only [lo, hi, remSum] at hband; split_ifs at hband <;> omega
              rw [if_neg hnotw]; simp
            · rw [if_neg hleV]
      rw [Finset.sum_congr rfl hfc_eq]
      by_cases hlh : lo ≤ hi
      · rw [if_pos hlh, sumRangeFrom_eq_sum]
        have hsub : (∑ c ∈ Finset.range w, if lo ≤ c ∧ c ≤ hi then
            ((∏ i : Fin (L - 2), (csPrev i).val) * c - dotMinGo c B distB) *
              ((∏ i : Fin (L - 2), (csPrev i).val) * c - dotMinGo c B distB) else 0) =
            ∑ c ∈ (Finset.range w).filter (fun c => lo ≤ c ∧ c ≤ hi),
              ((∏ i : Fin (L - 2), (csPrev i).val) * c - dotMinGo c B distB) *
                ((∏ i : Fin (L - 2), (csPrev i).val) * c - dotMinGo c B distB) := by
          rw [Finset.sum_filter]
        rw [hsub]
        refine Finset.sum_bij (fun k _ => lo + k) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro k hk
          have hkLt := Finset.mem_range.mp hk
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, by omega, by omega⟩
        · intro a _ b _ h; omega
        · intro c hc
          simp only [Finset.mem_filter, Finset.mem_range] at hc
          exact ⟨c - lo, Finset.mem_range.mpr (by omega), by omega⟩
      · rw [if_neg hlh]
        symm
        apply Finset.sum_eq_zero; intro c _
        rw [if_neg (by omega)])
    0 (L - 2) Fin.elim0 (1 :: List.replicate (B - 1) 0) (by omega)
    (fun i => Fin.elim0 i) (by simp) (by simp; omega)
    (fun s hs => by
      cases s with
      | zero => rfl
      | succ s' => simp [prefixCount, List.getD_eq_getElem?_getD, show s' < B - 1 by omega])
  simp only [Fin.sum_univ_zero, Fin.prod_univ_zero, Nat.sub_zero] at hspec
  rw [hspec]
  refine Finset.sum_bij (fun cs _ => cs) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => h) (fun cs _ => ⟨cs, Finset.mem_univ _, rfl⟩) (fun cs _ => ?_)
  congr 1

end ShrincsGolfCandidate.Wct5.WctTriples
