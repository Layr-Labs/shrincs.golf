import ShrincsGolfCandidate.Wct5.WctTriplePrefix

namespace ShrincsGolfCandidate.Wct5.WctTriples

open ShrincsGolfCandidate.Wct5
open ShrincsGolfCandidate.Wct5.Codebook
open scoped BigOperators

/-! ### 4. Generic `sumEFast_spec` and `sumDistB_spec` -/

private theorem split_ext_sum {w kRem : Nat} (f : (Fin (kRem + 1) → Fin w) → Nat) :
    (∑ csExt : Fin (kRem + 1) → Fin w, f csExt) =
      ∑ c : Fin w, ∑ csTail : Fin kRem → Fin w, f (Fin.cons c csTail) := by
  rw [← Fintype.sum_prod_type']
  let eSplit : (Fin (kRem + 1) → Fin w) ≃ Fin w × (Fin kRem → Fin w) := {
    toFun := fun g => (g 0, fun j => g j.succ)
    invFun := fun p => Fin.cons p.1 p.2
    left_inv := fun g => by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
    right_inv := fun p => Prod.ext (by simp) (by funext j; simp)
  }
  exact Fintype.sum_equiv eSplit _ _ (fun csExt => by
    dsimp only [eSplit, Equiv.coe_fn_mk]
    congr 1; funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp)

theorem sumEFast_spec (L w V : Nat) (hw : 0 < w)
    (sufRow : List Nat) (remCoords : Nat)
    (hsufLen : sufRow.length = V + 1)
    (hsufSpec : ∀ s ≤ V, sufRow.getD s 0 = dpBounded w remCoords s) :
    ∀ (kBase kRem : Nat) (csBase : Fin kBase → Fin w) (dist : List Nat),
      kBase + kRem + remCoords = L →
      (∑ i : Fin kBase, (csBase i).val) ≤ V →
      dist.length = V + 1 →
      (∀ s ≤ V, dist.getD s 0 = prefixCount w kBase csBase s) →
      sumEFast w V sufRow sufRow.reverse remCoords
          kRem (V - ∑ i : Fin kBase, (csBase i).val) dist =
        ∑ csExt : Fin kRem → Fin w,
          let cs : Fin (kBase + kRem) → Fin w := fun i =>
            if h : i.val < kBase then csBase ⟨i.val, h⟩ else csExt ⟨i.val - kBase, by omega⟩
          if ∑ i : Fin (kBase + kRem), (cs i).val ≤ V then
            dpBounded w remCoords (V - ∑ i : Fin (kBase + kRem), (cs i).val) *
              wConstrained L w V (kBase + kRem) cs * wConstrained L w V (kBase + kRem) cs
          else 0 := by
  intro kBase kRem
  induction kRem generalizing kBase with
  | zero =>
    intro csBase dist htot hsum hlen hdist
    simp only [sumEFast, Nat.add_zero]
    rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → Fin w)
        (fun b _ hb => absurd (funext fun i => Fin.elim0 i) hb)
        (fun h => absurd (Finset.mem_univ _) h)]
    have hcsFun : (fun i : Fin kBase => if h : i.val < kBase then csBase ⟨i.val, h⟩ else
        (⟨i.val - kBase, by omega⟩ : Fin 0).elim0) = csBase :=
      funext fun i => by simp [i.isLt]
    have hcsSum : (∑ x : Fin kBase, (if h : x.val < kBase then csBase ⟨x.val, h⟩ else
        (⟨x.val - kBase, by omega⟩ : Fin 0).elim0).val) = ∑ i : Fin kBase, (csBase i).val :=
      Finset.sum_congr rfl (fun x _ => by simp [x.isLt])
    rw [hcsSum, if_pos hsum, hcsFun]
    have hdot : dotList dist sufRow.reverse = wConstrained L w V kBase csBase := by
      rw [dotList_eq_sum _ _ (by rw [hlen, List.length_reverse, hsufLen]), hlen]
      unfold wConstrained
      apply Finset.sum_congr rfl
      intro a ha
      have haLe : a ≤ V := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [hdist a haLe, getD_reverse_eq _ a (by rw [hsufLen]; omega),
          hsufLen, show V + 1 - 1 - a = V - a by omega,
          hsufSpec (V - a) (by omega), show L - kBase = remCoords by omega]
    rw [hdot, hsufSpec _ (by omega)]
  | succ kRem ih =>
    intro csBase dist htot hsum hlen hdist
    set remSum := V - ∑ i : Fin kBase, (csBase i).val
    unfold sumEFast
    by_cases hgt : remSum > (w - 1) * (kRem + 1 + remCoords)
    · simp only [hgt, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero; intro csExt _
      set cs : Fin (kBase + (kRem + 1)) → Fin w := fun i =>
        if h : i.val < kBase then csBase ⟨i.val, h⟩ else csExt ⟨i.val - kBase, by omega⟩
      change (if ∑ i : Fin (kBase + (kRem + 1)), (cs i).val ≤ V then
        dpBounded w remCoords (V - ∑ i : Fin (kBase + (kRem + 1)), (cs i).val) *
          wConstrained L w V (kBase + (kRem + 1)) cs * wConstrained L w V (kBase + (kRem + 1)) cs else 0) = 0
      by_cases hle : ∑ i : Fin (kBase + (kRem + 1)), (cs i).val ≤ V
      · rw [if_pos hle]
        have hcsSum : (∑ i : Fin (kBase + (kRem + 1)), (cs i).val) =
            (∑ i : Fin kBase, (csBase i).val) + ∑ j : Fin (kRem + 1), (csExt j).val := by
          let g : Nat → Nat := fun i => if h : i < kBase + (kRem + 1) then (cs ⟨i, h⟩).val else 0
          have h1 : (∑ i : Fin (kBase + (kRem + 1)), (cs i).val) = ∑ i ∈ Finset.range (kBase + (kRem + 1)), g i := by
            rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl (fun i _ => by simp [g])
          have h2 : (∑ i : Fin kBase, (csBase i).val) = ∑ i ∈ Finset.range kBase, g i := by
            rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl (fun i _ => by simp [g, cs, i.isLt, show i.val < kBase + (kRem + 1) by omega])
          have h3 : (∑ j : Fin (kRem + 1), (csExt j).val) = ∑ j ∈ Finset.range (kRem + 1), g (kBase + j) := by
            rw [← Fin.sum_univ_eq_sum_range (fun j => g (kBase + j))]
            exact Finset.sum_congr rfl (fun j _ => by simp [g, cs, show ¬ (kBase + j.val < kBase) by omega, show kBase + j.val < kBase + (kRem + 1) by omega])
          rw [h1, h2, h3, ← Finset.sum_range_add]
        have hextLe : ∑ j : Fin (kRem + 1), (csExt j).val ≤ (w - 1) * (kRem + 1) := by
          calc ∑ j : Fin (kRem + 1), (csExt j).val
              ≤ ∑ _ : Fin (kRem + 1), (w - 1) := Finset.sum_le_sum (fun j _ => by have := (csExt j).isLt; omega)
            _ = (w - 1) * (kRem + 1) := by simp [Nat.mul_comm]
        have hmul : (w - 1) * (kRem + 1 + remCoords) = (w - 1) * (kRem + 1) + (w - 1) * remCoords := by ring
        rw [dpBounded_eq_zero_of_gt w remCoords _ (by omega)]; simp
      · rw [if_neg hle]
    · simp only [hgt, ↓reduceIte, sumRangeFrom_eq_sum]
      rw [split_ext_sum]
      let fc : Fin w → Nat := fun c =>
        ∑ csTail : Fin kRem → Fin w,
          let cs : Fin (kBase + (kRem + 1)) → Fin w := fun i =>
            if h : i.val < kBase then csBase ⟨i.val, h⟩
            else (Fin.cons c csTail : Fin (kRem + 1) → Fin w) ⟨i.val - kBase, by omega⟩
          if ∑ i : Fin (kBase + (kRem + 1)), (cs i).val ≤ V then
            dpBounded w remCoords (V - ∑ i : Fin (kBase + (kRem + 1)), (cs i).val) *
              wConstrained L w V (kBase + (kRem + 1)) cs * wConstrained L w V (kBase + (kRem + 1)) cs
          else 0
      change _ = ∑ c : Fin w, fc c
      have hfinw : (∑ c : Fin w, fc c) = ∑ c ∈ Finset.range w, if hc : c < w then fc ⟨c, hc⟩ else 0 := by
        have h1 : (∑ c : Fin w, fc c) = ∑ c : Fin w, if hc : c.val < w then fc ⟨c.val, hc⟩ else 0 :=
          Finset.sum_congr rfl (fun c _ => by simp)
        rw [h1, Fin.sum_univ_eq_sum_range (fun c => if hc : c < w then fc ⟨c, hc⟩ else 0) w]
      rw [hfinw]
      conv_rhs => rw [show Finset.range w = Finset.range ((w - 1) + 1) by congr 1; omega]
      rw [Finset.sum_range_succ']
      have hc0 : fc ⟨0, hw⟩ = 0 := by
        dsimp only [fc]
        apply Finset.sum_eq_zero; intro csTail _
        split_ifs
        · have hw0 : wConstrained L w V (kBase + (kRem + 1)) (fun i =>
              if h : i.val < kBase then csBase ⟨i.val, h⟩
              else (Fin.cons (⟨0, hw⟩ : Fin w) csTail : Fin (kRem + 1) → Fin w) ⟨i.val - kBase, by omega⟩) = 0 := by
            unfold wConstrained
            apply Finset.sum_eq_zero; intro a _
            rw [prefixCount_zero_of_exists_zero w _ _ a ⟨⟨kBase, by omega⟩, by simp⟩]; simp
          rw [hw0]; simp
        · rfl
      simp only [hw, ↓reduceDIte, hc0, Nat.add_zero]
      have hhiLe : min (w - 1) remSum ≤ w - 1 := Nat.min_le_left (w - 1) remSum
      conv_rhs => rw [show w - 1 = min (w - 1) remSum + (w - 1 - min (w - 1) remSum) by omega, Finset.sum_range_add]
      have htail0 : (∑ j ∈ Finset.range (w - 1 - min (w - 1) remSum),
          if hc : min (w - 1) remSum + j + 1 < w then fc ⟨min (w - 1) remSum + j + 1, hc⟩ else 0) = 0 := by
        apply Finset.sum_eq_zero; intro j hj
        have hjLt : j < w - 1 - min (w - 1) remSum := Finset.mem_range.mp hj
        split_ifs with hc
        · dsimp only [fc]
          apply Finset.sum_eq_zero; intro csTail _
          let cs : Fin (kBase + (kRem + 1)) → Fin w := fun i =>
            if h : i.val < kBase then csBase ⟨i.val, h⟩
            else (Fin.cons (⟨min (w - 1) remSum + j + 1, by omega⟩ : Fin w) csTail : Fin (kRem + 1) → Fin w) ⟨i.val - kBase, by omega⟩
          have hgtSum : ¬ (∑ i : Fin (kBase + (kRem + 1)), (cs i).val ≤ V) := by
            have hge : (∑ i : Fin kBase, (csBase i).val) + (min (w - 1) remSum + j + 1) ≤
                ∑ i : Fin (kBase + (kRem + 1)), (cs i).val := by
              let S : Finset (Fin (kBase + (kRem + 1))) := Finset.univ.filter (fun i => i.val ≤ kBase)
              have hle1 : ∑ i ∈ S, (cs i).val ≤ ∑ i : Fin (kBase + (kRem + 1)), (cs i).val :=
                Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
              have hS : ∑ i ∈ S, (cs i).val = (∑ i : Fin kBase, (csBase i).val) + (min (w - 1) remSum + j + 1) := by
                have hSk : S = insert ⟨kBase, by omega⟩ (Finset.univ.image (fun i : Fin kBase => ⟨i.val, by omega⟩)) := by
                  ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                    Finset.mem_image, Fin.ext_iff]
                  constructor
                  · intro hi; by_cases heq : i.val = kBase
                    · exact Or.inl heq
                    · exact Or.inr ⟨⟨i.val, by omega⟩, rfl⟩
                  · rintro (heq | ⟨a, ha⟩)
                    · omega
                    · have := a.isLt; omega
                rw [hSk, Finset.sum_insert (by simp only [Finset.mem_image, Fin.ext_iff]; rintro ⟨a, ha⟩; have := a.isLt; omega)]
                rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by injection h))]
                have h1 : (cs ⟨kBase, by omega⟩).val = min (w - 1) remSum + j + 1 := by simp [cs]
                have h2 : (∑ i : Fin kBase, (cs ⟨i.val, by omega⟩).val) = ∑ i : Fin kBase, (csBase i).val :=
                  Finset.sum_congr rfl (fun i _ => by simp [cs, i.isLt])
                rw [h1, h2, Nat.add_comm]
              omega
            omega
          exact if_neg hgtSum
        · rfl
      rw [htail0, Nat.add_zero]
      apply Finset.sum_congr rfl
      intro i hi
      have hiLt : i < min (w - 1) remSum := Finset.mem_range.mp hi
      have hcw : i + 1 < w := by omega
      have hcomm : 1 + i = i + 1 := by omega
      rw [dif_pos (by omega), hcomm]
      dsimp only [fc]
      let csBase' : Fin (kBase + 1) → Fin w := Fin.snoc csBase ⟨i + 1, hcw⟩
      have hsumBase' : ∑ x : Fin (kBase + 1), (csBase' x).val = (∑ x : Fin kBase, (csBase x).val) + (i + 1) := by
        rw [Fin.sum_univ_castSucc]; simp [csBase']
      have hconv := convWin_spec (i + 1) V (by omega) dist (prefixCount w kBase csBase) hdist
        (fun s hs => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl)
      have hdist' : ∀ s ≤ V, (convWin (i + 1) V dist).getD s 0 = prefixCount w (kBase + 1) csBase' s := by
        intro s hs
        rw [hconv.2 s hs]
        have hfun : (fun x : Fin kBase => csBase' x.castSucc) = csBase :=
          funext fun x => by simp [csBase']
        simp only [prefixCount, hfun]
        simp [csBase']
      have hremEq : remSum - (i + 1) = V - ∑ x : Fin (kBase + 1), (csBase' x).val := by
        rw [hsumBase']; omega
      rw [hremEq, ih (kBase + 1) csBase' (convWin (i + 1) V dist) (by omega) (by omega) hconv.1 hdist']
      apply Finset.sum_congr rfl
      intro csTail _
      have hcast : kBase + 1 + kRem = kBase + (kRem + 1) := by omega
      let cs1 : Fin (kBase + 1 + kRem) → Fin w := fun x =>
        if h : x.val < kBase + 1 then csBase' ⟨x.val, h⟩ else csTail ⟨x.val - (kBase + 1), by omega⟩
      let cs2 : Fin (kBase + (kRem + 1)) → Fin w := fun x =>
        if h : x.val < kBase then csBase ⟨x.val, h⟩
        else (Fin.cons (⟨i + 1, hcw⟩ : Fin w) csTail : Fin (kRem + 1) → Fin w) ⟨x.val - kBase, by omega⟩
      have hcsAgree : ∀ (x : Fin (kBase + 1 + kRem)), cs1 x = cs2 ⟨x.val, by omega⟩ := by
        intro x
        dsimp only [cs1, cs2]
        by_cases h1 : x.val < kBase
        · have h2 : x.val < kBase + 1 := by omega
          simp only [h1, h2, ↓reduceDIte, csBase']
          change (Fin.snoc csBase (⟨i + 1, hcw⟩ : Fin w) : Fin (kBase + 1) → Fin w) (Fin.castSucc (⟨x.val, h1⟩ : Fin kBase)) = csBase ⟨x.val, h1⟩
          rw [Fin.snoc_castSucc]
        · by_cases h2 : x.val = kBase
          · have hlt : x.val < kBase + 1 := by omega
            simp only [h1, hlt, ↓reduceDIte, csBase']
            have hlast : (⟨x.val, hlt⟩ : Fin (kBase + 1)) = Fin.last kBase := Fin.ext h2
            have hzero : (⟨x.val - kBase, by omega⟩ : Fin (kRem + 1)) = 0 := Fin.ext (by simp; omega)
            rw [hlast, Fin.snoc_last, hzero, Fin.cons_zero]
          · have hlt : ¬ (x.val < kBase + 1) := by omega
            simp only [h1, hlt, ↓reduceDIte]
            have hsucc : (⟨x.val - kBase, by omega⟩ : Fin (kRem + 1)) = Fin.succ ⟨x.val - (kBase + 1), by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [hsucc, Fin.cons_succ]
      have hsumEq : (∑ x : Fin (kBase + 1 + kRem), (cs1 x).val) = ∑ x : Fin (kBase + (kRem + 1)), (cs2 x).val := by
        refine Finset.sum_bij (fun x _ => ⟨x.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by injection h))
          (fun y _ => ⟨⟨y.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun x _ => congrArg Fin.val (hcsAgree x))
      have hwEq : wConstrained L w V (kBase + 1 + kRem) cs1 = wConstrained L w V (kBase + (kRem + 1)) cs2 :=
        wConstrained_cast hcast cs1 cs2 hcsAgree
      change (if ∑ x : Fin (kBase + 1 + kRem), (cs1 x).val ≤ V then
        dpBounded w remCoords (V - ∑ x : Fin (kBase + 1 + kRem), (cs1 x).val) *
          wConstrained L w V (kBase + 1 + kRem) cs1 * wConstrained L w V (kBase + 1 + kRem) cs1 else 0) =
        (if ∑ x : Fin (kBase + (kRem + 1)), (cs2 x).val ≤ V then
        dpBounded w remCoords (V - ∑ x : Fin (kBase + (kRem + 1)), (cs2 x).val) *
          wConstrained L w V (kBase + (kRem + 1)) cs2 * wConstrained L w V (kBase + (kRem + 1)) cs2 else 0)
      rw [hsumEq, hwEq]

theorem sumDistB_spec (w V B : Nat) (hw : 0 < w) (hB : 0 < B)
    (K : Nat) (baseFn : Nat → Nat → List Nat → Nat)
    (termFn : (Fin K → Fin w) → Nat)
    (htermZero : ∀ cs : Fin K → Fin w, (∃ i : Fin K, (cs i).val = 0) → termFn cs = 0)
    (htermGt : ∀ cs : Fin K → Fin w, ¬ (∑ i : Fin K, (cs i).val ≤ V) → termFn cs = 0)
    (hbase : ∀ (cs : Fin K → Fin w) (distB : List Nat),
      (∀ i : Fin K, 1 ≤ (cs i).val) →
      (∑ i : Fin K, (cs i).val) ≤ V →
      distB.length = B →
      (∀ s < B, distB.getD s 0 = prefixCount w K cs s) →
      baseFn (V - ∑ i : Fin K, (cs i).val) (∏ i : Fin K, (cs i).val) distB = termFn cs) :
    ∀ (kBase kRem : Nat) (csBase : Fin kBase → Fin w) (distB : List Nat)
      (_htot : kBase + kRem = K),
      (∀ i : Fin kBase, 1 ≤ (csBase i).val) →
      (∑ i : Fin kBase, (csBase i).val) ≤ V →
      distB.length = B →
      (∀ s < B, distB.getD s 0 = prefixCount w kBase csBase s) →
      sumDistB w B baseFn kRem (V - ∑ i : Fin kBase, (csBase i).val) (∏ i : Fin kBase, (csBase i).val) distB =
        ∑ csExt : Fin kRem → Fin w,
          termFn fun i =>
            if h : i.val < kBase then csBase ⟨i.val, h⟩ else csExt ⟨i.val - kBase, by have := i.isLt; omega⟩ := by
  intro kBase kRem
  induction kRem generalizing kBase with
  | zero =>
    intro csBase distB htot hpos hsum hlen hdist
    have hkEq : kBase = K := by omega
    subst hkEq
    simp only [sumDistB]
    rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → Fin w)
        (fun b _ hb => absurd (funext fun i => Fin.elim0 i) hb)
        (fun h => absurd (Finset.mem_univ _) h)]
    have hcsFun : (fun i : Fin kBase => if h : i.val < kBase then csBase ⟨i.val, h⟩ else
        (⟨i.val - kBase, by omega⟩ : Fin 0).elim0) = csBase :=
      funext fun i => by simp [i.isLt]
    rw [hcsFun]
    exact hbase csBase distB hpos hsum hlen hdist
  | succ kRem ih =>
    intro csBase distB htot hpos hsum hlen hdist
    set remSum := V - ∑ i : Fin kBase, (csBase i).val
    unfold sumDistB
    rw [sumRangeFrom_eq_sum, split_ext_sum]
    let fc : Fin w → Nat := fun c =>
      ∑ csTail : Fin kRem → Fin w,
        termFn fun i =>
          if h : i.val < kBase then csBase ⟨i.val, h⟩
          else (Fin.cons c csTail : Fin (kRem + 1) → Fin w) ⟨i.val - kBase, by omega⟩
    change _ = ∑ c : Fin w, fc c
    have hfinw : (∑ c : Fin w, fc c) = ∑ c ∈ Finset.range w, if hc : c < w then fc ⟨c, hc⟩ else 0 := by
      have h1 : (∑ c : Fin w, fc c) = ∑ c : Fin w, if hc : c.val < w then fc ⟨c.val, hc⟩ else 0 :=
        Finset.sum_congr rfl (fun c _ => by simp)
      rw [h1, Fin.sum_univ_eq_sum_range (fun c => if hc : c < w then fc ⟨c, hc⟩ else 0) w]
    rw [hfinw]
    conv_rhs => rw [show Finset.range w = Finset.range ((w - 1) + 1) by congr 1; omega]
    rw [Finset.sum_range_succ']
    have hc0 : fc ⟨0, hw⟩ = 0 := by
      dsimp only [fc]
      apply Finset.sum_eq_zero; intro csTail _
      exact htermZero _ ⟨⟨kBase, by omega⟩, by simp⟩
    simp only [hw, ↓reduceDIte, hc0, Nat.add_zero]
    have hhiLe : min (w - 1) remSum ≤ w - 1 := Nat.min_le_left (w - 1) remSum
    conv_rhs => rw [show w - 1 = min (w - 1) remSum + (w - 1 - min (w - 1) remSum) by omega, Finset.sum_range_add]
    have htail0 : (∑ j ∈ Finset.range (w - 1 - min (w - 1) remSum),
        if hc : min (w - 1) remSum + j + 1 < w then fc ⟨min (w - 1) remSum + j + 1, hc⟩ else 0) = 0 := by
      apply Finset.sum_eq_zero; intro j hj
      have hjLt : j < w - 1 - min (w - 1) remSum := Finset.mem_range.mp hj
      split_ifs with hc
      · dsimp only [fc]
        apply Finset.sum_eq_zero; intro csTail _
        let cs : Fin K → Fin w := fun i =>
          if h : i.val < kBase then csBase ⟨i.val, h⟩
          else (Fin.cons (⟨min (w - 1) remSum + j + 1, by omega⟩ : Fin w) csTail : Fin (kRem + 1) → Fin w) ⟨i.val - kBase, by omega⟩
        apply htermGt cs
        have hge : (∑ i : Fin kBase, (csBase i).val) + (min (w - 1) remSum + j + 1) ≤ ∑ i : Fin K, (cs i).val := by
          let S : Finset (Fin K) := Finset.univ.filter (fun i => i.val ≤ kBase)
          have hle1 : ∑ i ∈ S, (cs i).val ≤ ∑ i : Fin K, (cs i).val :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          have hS : ∑ i ∈ S, (cs i).val = (∑ i : Fin kBase, (csBase i).val) + (min (w - 1) remSum + j + 1) := by
            have hSk : S = insert ⟨kBase, by omega⟩ (Finset.univ.image (fun i : Fin kBase => ⟨i.val, by omega⟩)) := by
              ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_image, Fin.ext_iff]
              constructor
              · intro hi; by_cases heq : i.val = kBase
                · exact Or.inl heq
                · exact Or.inr ⟨⟨i.val, by omega⟩, rfl⟩
              · rintro (heq | ⟨a, ha⟩)
                · omega
                · have := a.isLt; omega
            rw [hSk, Finset.sum_insert (by simp only [Finset.mem_image, Fin.ext_iff]; rintro ⟨a, ha⟩; have := a.isLt; omega)]
            rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by injection h))]
            have h1 : (cs ⟨kBase, by omega⟩).val = min (w - 1) remSum + j + 1 := by simp [cs]
            have h2 : (∑ i : Fin kBase, (cs ⟨i.val, by omega⟩).val) = ∑ i : Fin kBase, (csBase i).val :=
              Finset.sum_congr rfl (fun i _ => by simp [cs, i.isLt])
            rw [h1, h2, Nat.add_comm]
          omega
        omega
      · rfl
    rw [htail0, Nat.add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    have hiLt : i < min (w - 1) remSum := Finset.mem_range.mp hi
    have hcw : i + 1 < w := by omega
    have hcomm : 1 + i = i + 1 := by omega
    rw [dif_pos (by omega), hcomm]
    dsimp only [fc]
    let csBase' : Fin (kBase + 1) → Fin w := Fin.snoc csBase ⟨i + 1, hcw⟩
    have hpos' : ∀ x : Fin (kBase + 1), 1 ≤ (csBase' x).val := by
      intro x; refine Fin.lastCases ?_ (fun j => ?_) x
      · simp [csBase']
      · simpa [csBase'] using hpos j
    have hsumBase' : ∑ x : Fin (kBase + 1), (csBase' x).val = (∑ x : Fin kBase, (csBase x).val) + (i + 1) := by
      rw [Fin.sum_univ_castSucc]; simp [csBase']
    have hprodBase' : ∏ x : Fin (kBase + 1), (csBase' x).val = (∏ x : Fin kBase, (csBase x).val) * (i + 1) := by
      rw [Fin.prod_univ_castSucc]; simp [csBase']
    have hconv := convWin_spec (i + 1) (B - 1) (by omega) distB (prefixCount w kBase csBase)
      (fun s hs => hdist s (by omega))
      (fun s hs => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl)
    have hdist' : ∀ s < B, (convWin (i + 1) (B - 1) distB).getD s 0 = prefixCount w (kBase + 1) csBase' s := by
      intro s hs
      rw [hconv.2 s (by omega)]
      have hfun : (fun x : Fin kBase => csBase' x.castSucc) = csBase :=
        funext fun x => by simp [csBase']
      simp only [prefixCount, hfun]
      simp [csBase']
    have hremEq : remSum - (i + 1) = V - ∑ x : Fin (kBase + 1), (csBase' x).val := by
      rw [hsumBase']; omega
    rw [hremEq, ← hprodBase', ih (kBase + 1) csBase' (convWin (i + 1) (B - 1) distB)
        (by omega) hpos' (by omega) (by omega) hdist']
    apply Finset.sum_congr rfl
    intro csTail _
    congr 1
    funext x
    by_cases h1 : x.val < kBase
    · have h2 : x.val < kBase + 1 := by omega
      simp only [h1, h2, ↓reduceDIte, csBase']
      change (Fin.snoc csBase (⟨i + 1, hcw⟩ : Fin w) : Fin (kBase + 1) → Fin w) (Fin.castSucc (⟨x.val, h1⟩ : Fin kBase)) = csBase ⟨x.val, h1⟩
      rw [Fin.snoc_castSucc]
    · by_cases h2 : x.val = kBase
      · have hlt : x.val < kBase + 1 := by omega
        simp only [h1, hlt, ↓reduceDIte, csBase']
        have hlast : (⟨x.val, hlt⟩ : Fin (kBase + 1)) = Fin.last kBase := Fin.ext h2
        have hzero : (⟨x.val - kBase, by omega⟩ : Fin (kRem + 1)) = 0 := Fin.ext (by simp; omega)
        rw [hlast, Fin.snoc_last, hzero, Fin.cons_zero]
      · have hlt : ¬ (x.val < kBase + 1) := by omega
        simp only [h1, hlt, ↓reduceDIte]
        have hsucc : (⟨x.val - kBase, by omega⟩ : Fin (kRem + 1)) = Fin.succ ⟨x.val - (kBase + 1), by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [hsucc, Fin.cons_succ]

end ShrincsGolfCandidate.Wct5.WctTriples
