import ShrincsGolfCandidate.Wct5.WctTripleBox

namespace ShrincsGolfCandidate.Wct5.WctTriples

open ShrincsGolfCandidate.Wct5
open ShrincsGolfCandidate.Wct5.Codebook
open scoped BigOperators

/-! ### 6. Connect `ECard` to Evaluators for Both Shapes -/

theorem ECardA_eq_EAVal (k : Nat) (hk : k ≤ 3) : ECard 4 WCT_WC_A WCT_VC_A k = EAVal k := by
  rw [ECard_eq_sum_prefix 4 WCT_WC_A WCT_VC_A (by decide) k (by omega)]
  unfold EAVal
  have hsufLen : (wctCntAFast (4 - k)).length = WCT_VC_A + 1 := by
    have hiter := (convWin_iter_spec WCT_WC_A WCT_VC_A (by decide) (4 - k)).1
    have heq : wctCntAFast (4 - k) = Nat.iterate (convWin WCT_WC_A WCT_VC_A) (4 - k) (1 :: List.replicate WCT_VC_A 0) := by
      clear hiter; generalize 4 - k = m; induction m with
      | zero => rfl
      | succ m ih => rw [wctCntAFast, ih, Function.iterate_succ_apply']
    rw [heq]; exact hiter
  have hspec := sumEFast_spec 4 WCT_WC_A WCT_VC_A (by decide) (wctCntAFast (4 - k)) (4 - k)
    hsufLen (fun s hs => wctCntAFast_spec (4 - k) s hs) 0 k Fin.elim0
    (1 :: List.replicate WCT_VC_A 0) (by omega) (by simp) (by simp)
    (fun s hs => by
      cases s with
      | zero => rfl
      | succ s' => simp [prefixCount, List.getD_eq_getElem?_getD, show s' < WCT_VC_A by omega])
  simp only [Fin.sum_univ_zero, Nat.sub_zero] at hspec
  rw [hspec]
  refine Finset.sum_bij (fun cs _ => cs) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => h) (fun cs _ => ⟨cs, Finset.mem_univ _, rfl⟩) (fun cs _ => ?_)
  have hagree : ∀ x : Fin (0 + k),
      (if h : x.val < 0 then Fin.elim0 ⟨x.val, h⟩ else cs ⟨x.val, by omega⟩) = cs ⟨x.val, by omega⟩ :=
    fun x => by simp
  have hsum : (∑ x : Fin (0 + k), (if h : x.val < 0 then Fin.elim0 ⟨x.val, h⟩ else cs ⟨x.val, by omega⟩).val) =
      ∑ i : Fin k, (cs i).val :=
    Finset.sum_bij (fun x _ => ⟨x.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by injection h))
      (fun y _ => ⟨⟨y.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun x _ => congrArg Fin.val (hagree x))
  have hw := wConstrained_cast (L := 4) (w := WCT_WC_A) (V := WCT_VC_A) (Nat.zero_add k)
    (fun x : Fin (0 + k) => if h : x.val < 0 then Fin.elim0 ⟨x.val, h⟩ else cs ⟨x.val, by omega⟩) cs
    (fun x => by simp)
  rw [hsum, hw]

theorem ECardA_3_eq_E3AFast : ECard 4 WCT_WC_A WCT_VC_A 3 = E3AFast :=
  ECard_last_eq_sumDistB 4 WCT_WC_A WCT_VC_A 12 (by decide) (by decide) (by decide) (by decide)

theorem ECardB_eq_EBVal (k : Nat) (hk : k ≤ 4) : ECard 5 WCT_WC_B WCT_VC_B k = EBVal k := by
  rw [ECard_eq_sum_prefix 5 WCT_WC_B WCT_VC_B (by decide) k (by omega)]
  unfold EBVal
  have hsufLen : (wctCntBFast (5 - k)).length = WCT_VC_B + 1 := by
    have hiter := (convWin_iter_spec WCT_WC_B WCT_VC_B (by decide) (5 - k)).1
    have heq : wctCntBFast (5 - k) = Nat.iterate (convWin WCT_WC_B WCT_VC_B) (5 - k) (1 :: List.replicate WCT_VC_B 0) := by
      clear hiter; generalize 5 - k = m; induction m with
      | zero => rfl
      | succ m ih => rw [wctCntBFast, ih, Function.iterate_succ_apply']
    rw [heq]; exact hiter
  have hspec := sumEFast_spec 5 WCT_WC_B WCT_VC_B (by decide) (wctCntBFast (5 - k)) (5 - k)
    hsufLen (fun s hs => wctCntBFast_spec (5 - k) s hs) 0 k Fin.elim0
    (1 :: List.replicate WCT_VC_B 0) (by omega) (by simp) (by simp)
    (fun s hs => by
      cases s with
      | zero => rfl
      | succ s' => simp [prefixCount, List.getD_eq_getElem?_getD, show s' < WCT_VC_B by omega])
  simp only [Fin.sum_univ_zero, Nat.sub_zero] at hspec
  rw [hspec]
  refine Finset.sum_bij (fun cs _ => cs) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => h) (fun cs _ => ⟨cs, Finset.mem_univ _, rfl⟩) (fun cs _ => ?_)
  have hagree : ∀ x : Fin (0 + k),
      (if h : x.val < 0 then Fin.elim0 ⟨x.val, h⟩ else cs ⟨x.val, by omega⟩) = cs ⟨x.val, by omega⟩ :=
    fun x => by simp
  have hsum : (∑ x : Fin (0 + k), (if h : x.val < 0 then Fin.elim0 ⟨x.val, h⟩ else cs ⟨x.val, by omega⟩).val) =
      ∑ i : Fin k, (cs i).val :=
    Finset.sum_bij (fun x _ => ⟨x.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by injection h))
      (fun y _ => ⟨⟨y.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun x _ => congrArg Fin.val (hagree x))
  have hw := wConstrained_cast (L := 5) (w := WCT_WC_B) (V := WCT_VC_B) (Nat.zero_add k)
    (fun x : Fin (0 + k) => if h : x.val < 0 then Fin.elim0 ⟨x.val, h⟩ else cs ⟨x.val, by omega⟩) cs
    (fun x => by simp)
  rw [hsum, hw]

theorem ECardB_3_eq_E3BFast : ECard 5 WCT_WC_B WCT_VC_B 3 = E3BFast := by
  rw [ECard_eq_sum_prefix 5 WCT_WC_B WCT_VC_B (by decide) 3 (by decide)]
  unfold E3BFast
  let term3 : (Fin 3 → Fin WCT_WC_B) → Nat := fun cs =>
    if ∑ i : Fin 3, (cs i).val ≤ WCT_VC_B then
      dpBounded WCT_WC_B (5 - 3) (WCT_VC_B - ∑ i : Fin 3, (cs i).val) *
        wConstrained 5 WCT_WC_B WCT_VC_B 3 cs * wConstrained 5 WCT_WC_B WCT_VC_B 3 cs
    else 0
  have hspec := sumDistB_spec WCT_WC_B WCT_VC_B 12 (by decide) (by decide) 3 baseE3B term3
    (fun cs ⟨i0, hi0⟩ => by
      dsimp only [term3]
      split_ifs
      · have hw0 : wConstrained 5 WCT_WC_B WCT_VC_B 3 cs = 0 := by
          unfold wConstrained
          apply Finset.sum_eq_zero; intro a _
          rw [prefixCount_zero_of_exists_zero WCT_WC_B 3 cs a ⟨i0, hi0⟩]; simp
        rw [hw0]; simp
      · rfl)
    (fun cs hgt => by dsimp only [term3]; rw [if_neg hgt])
    (fun cs distB hpos hsum hlen hdist => by
      dsimp only [term3, baseE3B]
      rw [if_pos hsum, ← dpBounded_two_24 _ (by omega)]
      have hlin : dotLinGo 12 distB = ∑ a ∈ Finset.range 12, 2 * (12 - a) * prefixCount WCT_WC_B 3 cs a := by
        rw [dotLinGo_eq_sum 12 distB hlen]
        apply Finset.sum_congr rfl; intro a ha; rw [hdist a (Finset.mem_range.mp ha)]
      rw [hlin, ← wConstrained_three_B cs hpos hsum])
    0 3 Fin.elim0 (1 :: List.replicate 11 0) (by decide)
    (fun i => Fin.elim0 i) (by simp) (by simp)
    (fun s hs => by
      cases s with
      | zero => rfl
      | succ s' =>
        simp only [prefixCount, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
        have hs' : s' < 11 := by omega
        interval_cases s' <;> rfl)
  simp only [Fin.sum_univ_zero, Fin.prod_univ_zero, Nat.sub_zero] at hspec
  rw [hspec]
  refine Finset.sum_bij (fun cs _ => cs) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => h) (fun cs _ => ⟨cs, Finset.mem_univ _, rfl⟩) (fun cs _ => ?_)
  dsimp only [term3]
  congr 1

theorem ECardB_4_eq_E4BFast : ECard 5 WCT_WC_B WCT_VC_B 4 = E4BFast :=
  ECard_last_eq_sumDistB 5 WCT_WC_B WCT_VC_B 12 (by decide) (by decide) (by decide) (by decide)

end ShrincsGolfCandidate.Wct5.WctTriples
