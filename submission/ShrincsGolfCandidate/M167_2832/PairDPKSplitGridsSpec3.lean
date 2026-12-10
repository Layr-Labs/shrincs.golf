import ShrincsGolfCandidate.M167_2832.PairDPKSplitGridsSpec2

namespace ShrincsGolfCandidate.M167_2832.PairDPKSplitCert

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.OccOwner
open ShrincsGolfCandidate.M167_2832.OccLocal
open ShrincsGolfCandidate.M167_2832.OccLocalCert
open ShrincsGolfCandidate.M167_2832.PairDPLocalData
open ShrincsGolfCandidate.M167_2832.PairDPLocalGrids
open ShrincsGolfCandidate.M167_2832.PairDPKSplitData
open ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids
open scoped BigOperators

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 10000
set_option linter.constructorNameAsVariable false

section ClassicalKSplitCert
attribute [local instance] Classical.decEq Classical.propDecidable

/-! #### 4e. `evalDs3Nat_spec` -/

theorem dOSide_ds3_eq_zero (is0 : Bool) (mu mh : Nat) (e : Fin 4 → Nat) (w : RankOf is0) :
    dOSide is0 f43 mu mh e w = 0 := by
  unfold dOSide
  refine Finset.sum_eq_zero fun d _ => ?_
  have hd := d.isLt
  simp [show ¬ (3 < d.val) by omega]

theorem cVSide_ds3_eq (is0 : Bool) (mu mh : Nat) (e : Fin 4 → Nat) (w : RankOf is0) :
    cVSide is0 f43 mu mh e w =
      getGrid4 (pfOf is0)
        (if (mu &&& 1) != 0 then e f40 else D0Of is0)
        (if (mu &&& 2) != 0 then e f41 else D1Of is0)
        (if (mu &&& 4) != 0 then e f42 else D2Of is0)
        (if (mh &&& 1) != 0 then cwCoordR w f43 else D3Of is0) := by
  unfold cVSide threshSide capD
  have h1 : (1 : Nat) <<< (3 - 3) = 1 := rfl
  simp [h1]

theorem c0Shared_ds3_eq (is0 : Bool) (mu : Nat) (e : Fin 4 → Nat) :
    c0Shared is0 f43 mu e =
      (if (mu &&& 1) != 0 then 0 else 8 * NOf is0) +
      (if (mu &&& 2) != 0 then 0 else
        4 * getGrid4 (pfOf is0) (if (mu &&& 1) != 0 then e f40 else D0Of is0) (D1Of is0) (D2Of is0) (D3Of is0)) +
      (if (mu &&& 4) != 0 then 0 else
        2 * getGrid4 (pfOf is0)
          (if (mu &&& 1) != 0 then e f40 else D0Of is0)
          (if (mu &&& 2) != 0 then e f41 else D1Of is0) (D2Of is0) (D3Of is0)) := by
  unfold c0Shared capD
  rw [Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
    show (0 : Nat) < 3 by omega, show (1 : Nat) < 3 by omega, show (2 : Nat) < 3 by omega,
    show ¬ (3 < 3) by omega, true_and, false_and, ↓reduceIte, Nat.add_zero,
    show ¬ (0 < 0) by omega, show ¬ (1 < 0) by omega, show ¬ (2 < 0) by omega, show ¬ (3 < 0) by omega,
    show (0 : Nat) < 1 by omega, show ¬ (1 < 1) by omega, show ¬ (2 < 1) by omega, show ¬ (3 < 1) by omega,
    show (0 : Nat) < 2 by omega, show (1 : Nat) < 2 by omega, show ¬ (2 < 2) by omega, show ¬ (3 < 2) by omega,
    show (1 : Nat) <<< 0 = 1 from rfl, show (1 : Nat) <<< 1 = 2 from rfl, show (1 : Nat) <<< 2 = 4 from rfl,
    show (3 : Nat) - 0 = 3 from rfl, show (3 : Nat) - 1 = 2 from rfl, show (3 : Nat) - 2 = 1 from rfl,
    show (2 : Nat) ^ 3 = 8 from rfl, show (2 : Nat) ^ 2 = 4 from rfl, show (2 : Nat) ^ 1 = 2 from rfl, pfOf_full]
  have h0_iff : (mu &&& 1 = 0) ↔ ((mu &&& 1) != 0) = false := by simp [bne_iff_ne]
  have h1_iff : (mu &&& 2 = 0) ↔ ((mu &&& 2) != 0) = false := by simp [bne_iff_ne]
  have h2_iff : (mu &&& 4 = 0) ↔ ((mu &&& 4) != 0) = false := by simp [bne_iff_ne]
  simp only [h0_iff, h1_iff, h2_iff]
  cases ((mu &&& 1) != 0) <;> cases ((mu &&& 2) != 0) <;> cases ((mu &&& 4) != 0) <;> simp [pfOf_full]

def q0Coords (b0 : Bool) (e0 D0 : Nat) : List Nat × List Nat :=
  if !b0 then ([D0], []) else if e0 = 0 then ([1], []) else ([e0 + 1], [e0])

def q1Coords (b1m : Bool) (e1 D1 : Nat) (p0 n0 : List Nat) : List (Nat × Nat) × List (Nat × Nat) :=
  if !b1m then (p0.map (·, D1), n0.map (·, D1))
  else if e1 = 0 then (p0.map (·, 1), n0.map (·, 1))
  else (p0.map (·, e1 + 1) ++ n0.map (·, e1), n0.map (·, e1 + 1) ++ p0.map (·, e1))

def q2Coords (b2m : Bool) (e2 D2 : Nat) (p1 n1 : List (Nat × Nat)) :
    List (Nat × Nat × Nat) × List (Nat × Nat × Nat) :=
  if !b2m then (p1.map fun x => (x.1, x.2, D2), n1.map fun x => (x.1, x.2, D2))
  else if e2 = 0 then (p1.map fun x => (x.1, x.2, 1), n1.map fun x => (x.1, x.2, 1))
  else (p1.map (fun x => (x.1, x.2, e2 + 1)) ++ n1.map (fun x => (x.1, x.2, e2)),
        n1.map (fun x => (x.1, x.2, e2 + 1)) ++ p1.map (fun x => (x.1, x.2, e2)))

theorem q2Coords_bounds (b0 b1m b2m : Bool) (e0 e1 e2 D0 D1 D2 : Nat)
    (he0 : if b0 then e0 < D0 else e0 = D0)
    (he1 : if b1m then e1 < D1 else e1 = D1)
    (he2 : if b2m then e2 < D2 else e2 = D2) :
    let ⟨p0, n0⟩ := q0Coords b0 e0 D0
    let ⟨p1, n1⟩ := q1Coords b1m e1 D1 p0 n0
    let ⟨p2, n2⟩ := q2Coords b2m e2 D2 p1 n1
    (∀ r ∈ p0 ++ n0, r ≤ D0) ∧
    (∀ t ∈ p1 ++ n1, t.1 ≤ D0 ∧ t.2 ≤ D1) ∧
    (∀ t ∈ p2 ++ n2, t.1 ≤ D0 ∧ t.2.1 ≤ D1 ∧ t.2.2 ≤ D2) := by
  dsimp only
  have h0 : ∀ r ∈ (q0Coords b0 e0 D0).1 ++ (q0Coords b0 e0 D0).2, r ≤ D0 := by
    intro r hr; unfold q0Coords at hr; cases b0 <;> simp at he0 hr ⊢
    · omega
    · split_ifs at hr <;> simp at hr <;> omega
  have h1 : ∀ t ∈ (q1Coords b1m e1 D1 (q0Coords b0 e0 D0).1 (q0Coords b0 e0 D0).2).1 ++
                   (q1Coords b1m e1 D1 (q0Coords b0 e0 D0).1 (q0Coords b0 e0 D0).2).2,
      t.1 ≤ D0 ∧ t.2 ≤ D1 := by
    intro t ht; unfold q1Coords at ht; cases b1m <;> simp at he1 ht ⊢
    · rcases ht with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
      · exact ⟨h0 a (List.mem_append_left _ ha), le_rfl⟩
      · exact ⟨h0 a (List.mem_append_right _ ha), le_rfl⟩
    · split_ifs at ht with he1z
      · simp at ht; rcases ht with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
        · exact ⟨h0 a (List.mem_append_left _ ha), by omega⟩
        · exact ⟨h0 a (List.mem_append_right _ ha), by omega⟩
      · simp at ht; rcases ht with (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
        · exact ⟨h0 a (List.mem_append_left _ ha), by omega⟩
        · exact ⟨h0 a (List.mem_append_right _ ha), by omega⟩
        · exact ⟨h0 a (List.mem_append_right _ ha), by omega⟩
        · exact ⟨h0 a (List.mem_append_left _ ha), by omega⟩
  have h2 : ∀ t ∈ (q2Coords b2m e2 D2 (q1Coords b1m e1 D1 (q0Coords b0 e0 D0).1 (q0Coords b0 e0 D0).2).1
                   (q1Coords b1m e1 D1 (q0Coords b0 e0 D0).1 (q0Coords b0 e0 D0).2).2).1 ++
                   (q2Coords b2m e2 D2 (q1Coords b1m e1 D1 (q0Coords b0 e0 D0).1 (q0Coords b0 e0 D0).2).1
                   (q1Coords b1m e1 D1 (q0Coords b0 e0 D0).1 (q0Coords b0 e0 D0).2).2).2,
      t.1 ≤ D0 ∧ t.2.1 ≤ D1 ∧ t.2.2 ≤ D2 := by
    intro t ht; unfold q2Coords at ht; cases b2m <;> simp at he2 ht ⊢
    · rcases ht with ⟨a, b, ha, rfl⟩ | ⟨a, b, ha, rfl⟩
      · have := h1 (a, b) (List.mem_append_left _ ha); exact ⟨this.1, this.2, le_rfl⟩
      · have := h1 (a, b) (List.mem_append_right _ ha); exact ⟨this.1, this.2, le_rfl⟩
    · split_ifs at ht with he2z
      · simp at ht; rcases ht with ⟨a, b, ha, rfl⟩ | ⟨a, b, ha, rfl⟩
        · have := h1 (a, b) (List.mem_append_left _ ha); exact ⟨this.1, this.2, by dsimp only; omega⟩
        · have := h1 (a, b) (List.mem_append_right _ ha); exact ⟨this.1, this.2, by dsimp only; omega⟩
      · simp at ht; rcases ht with (⟨a, b, ha, rfl⟩ | ⟨a, b, ha, rfl⟩) | (⟨a, b, ha, rfl⟩ | ⟨a, b, ha, rfl⟩)
        · have := h1 (a, b) (List.mem_append_left _ ha); exact ⟨this.1, this.2, by dsimp only; omega⟩
        · have := h1 (a, b) (List.mem_append_right _ ha); exact ⟨this.1, this.2, by dsimp only; omega⟩
        · have := h1 (a, b) (List.mem_append_right _ ha); exact ⟨this.1, this.2, by dsimp only; omega⟩
        · have := h1 (a, b) (List.mem_append_left _ ha); exact ⟨this.1, this.2, by dsimp only; omega⟩
  exact ⟨h0, h1, h2⟩

theorem q2Coords_diff_sum (is0 : Bool) (b0 b1m b2m : Bool) (e0 e1 e2 : Nat)
    (f g : RankOf is0 → Nat) :
    let ⟨p0, n0⟩ := q0Coords b0 e0 (D0Of is0)
    let ⟨p1, n1⟩ := q1Coords b1m e1 (D1Of is0) p0 n0
    let ⟨p2, n2⟩ := q2Coords b2m e2 (D2Of is0) p1 n1
    let F (r0 r1 r2 : Nat) : Int :=
      (((∑ w1 : RankOf is0, if cwCoordR w1 f40 < r0 ∧ cwCoordR w1 f41 < r1 ∧ cwCoordR w1 f42 < r2 then f w1 else 0) *
        (∑ w2 : RankOf is0, if cwCoordR w2 f40 < r0 ∧ cwCoordR w2 f41 < r1 ∧ cwCoordR w2 f42 < r2 then g w2 else 0) : Nat) : Int)
    (p2.map fun t => F t.1 t.2.1 t.2.2).sum - (n2.map fun t => F t.1 t.2.1 t.2.2).sum =
      ((∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
        if (b0 = true → max (cwCoordR w1 f40) (cwCoordR w2 f40) = e0) ∧
           (b1m = true → max (cwCoordR w1 f41) (cwCoordR w2 f41) = e1) ∧
           (b2m = true → max (cwCoordR w1 f42) (cwCoordR w2 f42) = e2) then
          f w1 * g w2 else 0 : Nat) : Int) := by
  dsimp only
  let F (r0 r1 r2 : Nat) : Int :=
    (((∑ w1 : RankOf is0, if cwCoordR w1 f40 < r0 ∧ cwCoordR w1 f41 < r1 ∧ cwCoordR w1 f42 < r2 then f w1 else 0) *
      (∑ w2 : RankOf is0, if cwCoordR w2 f40 < r0 ∧ cwCoordR w2 f41 < r1 ∧ cwCoordR w2 f42 < r2 then g w2 else 0) : Nat) : Int)
  let G1 (r0 r1 : Nat) : Int :=
    if !b2m then F r0 r1 (D2Of is0) else F r0 r1 (e2 + 1) - F r0 r1 e2
  let G0 (r0 : Nat) : Int :=
    if !b1m then G1 r0 (D1Of is0) else G1 r0 (e1 + 1) - G1 r0 e1
  have hF0_0 (r1 r2 : Nat) : F 0 r1 r2 = 0 := by simp [F]
  have hF0_1 (r0 r2 : Nat) : F r0 0 r2 = 0 := by simp [F]
  have hF0_2 (r0 r1 : Nat) : F r0 r1 0 = 0 := by simp [F]
  have hG1_0 (r0 : Nat) : G1 r0 0 = 0 := by dsimp only [G1]; split_ifs <;> simp [hF0_1]
  have hG0_0 : G0 0 = 0 := by
    dsimp only [G0]; split_ifs <;> (dsimp only [G1]; split_ifs <;> simp [hF0_0])
  have hdiff_map {α : Type} (l : List α) (h1 h2 : α → Int) :
      (l.map h1).sum - (l.map h2).sum = (l.map fun x => h1 x - h2 x).sum := by
    induction l with | nil => simp | cons a as ih => simp only [List.map_cons, List.sum_cons]; linarith
  have hstep2 (p1 n1 : List (Nat × Nat)) :
      ((q2Coords b2m e2 (D2Of is0) p1 n1).1.map fun t => F t.1 t.2.1 t.2.2).sum -
      ((q2Coords b2m e2 (D2Of is0) p1 n1).2.map fun t => F t.1 t.2.1 t.2.2).sum =
      (p1.map fun t => G1 t.1 t.2).sum - (n1.map fun t => G1 t.1 t.2).sum := by
    unfold q2Coords; dsimp only [G1]
    cases b2m
    · simp [List.map_map, Function.comp_def]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split_ifs with he2z
      · subst he2z; simp [List.map_map, Function.comp_def, hF0_2]
      · simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def]
        have hp := hdiff_map p1 (fun x => F x.1 x.2 (e2 + 1)) (fun x => F x.1 x.2 e2)
        have hn := hdiff_map n1 (fun x => F x.1 x.2 (e2 + 1)) (fun x => F x.1 x.2 e2)
        linarith
  have hstep1 (p0 n0 : List Nat) :
      ((q1Coords b1m e1 (D1Of is0) p0 n0).1.map fun t => G1 t.1 t.2).sum -
      ((q1Coords b1m e1 (D1Of is0) p0 n0).2.map fun t => G1 t.1 t.2).sum =
      (p0.map G0).sum - (n0.map G0).sum := by
    unfold q1Coords; dsimp only [G0]
    cases b1m
    · simp [List.map_map, Function.comp_def]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split_ifs with he1z
      · subst he1z; simp [List.map_map, Function.comp_def, hG1_0]
      · simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def]
        have hp := hdiff_map p0 (fun x => G1 x (e1 + 1)) (fun x => G1 x e1)
        have hn := hdiff_map n0 (fun x => G1 x (e1 + 1)) (fun x => G1 x e1)
        linarith
  have hstep0 :
      ((q0Coords b0 e0 (D0Of is0)).1.map G0).sum - ((q0Coords b0 e0 (D0Of is0)).2.map G0).sum =
      if !b0 then G0 (D0Of is0) else G0 (e0 + 1) - G0 e0 := by
    unfold q0Coords; cases b0
    · simp
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split_ifs with he0z
      · subst he0z; simp [hG0_0]
      · simp
  rw [hstep2, hstep1, hstep0]
  -- Evaluate `F` as double sum, then telescope 3 coordinates!
  have hF_sum (r0 r1 r2 : Nat) :
      F r0 r1 r2 = ∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
        if (cwCoordR w1 f40 < r0 ∧ cwCoordR w2 f40 < r0) ∧
           (cwCoordR w1 f41 < r1 ∧ cwCoordR w2 f41 < r1) ∧
           (cwCoordR w1 f42 < r2 ∧ cwCoordR w2 f42 < r2) then ((f w1 * g w2 : Nat) : Int) else 0 := by
    dsimp only [F]; push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w2 _ => ?_
    have hiff : ((cwCoordR w1 f40 < r0 ∧ cwCoordR w2 f40 < r0) ∧
        (cwCoordR w1 f41 < r1 ∧ cwCoordR w2 f41 < r1) ∧
        (cwCoordR w1 f42 < r2 ∧ cwCoordR w2 f42 < r2)) ↔
        ((cwCoordR w1 f40 < r0 ∧ cwCoordR w1 f41 < r1 ∧ cwCoordR w1 f42 < r2) ∧
         (cwCoordR w2 f40 < r0 ∧ cwCoordR w2 f41 < r1 ∧ cwCoordR w2 f42 < r2)) := by tauto
    simp only [hiff]
    by_cases h1 : cwCoordR w1 f40 < r0 ∧ cwCoordR w1 f41 < r1 ∧ cwCoordR w1 f42 < r2 <;>
    by_cases h2 : cwCoordR w2 f40 < r0 ∧ cwCoordR w2 f41 < r1 ∧ cwCoordR w2 f42 < r2 <;>
      simp only [h1, h2, ↓reduceIte, mul_zero, zero_mul, and_true, and_false, Nat.cast_mul]
  have htel (P : RankOf is0 → RankOf is0 → Prop) (c : RankOf is0 → Nat) (b : Bool) (e D : Nat)
      (hD : ∀ w, c w < D) :
      (if !b then
         ∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
           if P w1 w2 ∧ (c w1 < D ∧ c w2 < D) then ((f w1 * g w2 : Nat) : Int) else 0
       else
         (∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
           if P w1 w2 ∧ (c w1 < e + 1 ∧ c w2 < e + 1) then ((f w1 * g w2 : Nat) : Int) else 0) -
         (∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
           if P w1 w2 ∧ (c w1 < e ∧ c w2 < e) then ((f w1 * g w2 : Nat) : Int) else 0)) =
      ∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
        if P w1 w2 ∧ (b = true → max (c w1) (c w2) = e) then ((f w1 * g w2 : Nat) : Int) else 0 := by
    cases b
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, IsEmpty.forall_iff, and_true]
      refine Finset.sum_congr rfl fun w1 _ => Finset.sum_congr rfl fun w2 _ => ?_
      simp [hD w1, hD w2]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, forall_const]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w1 _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w2 _ => ?_
      by_cases hP : P w1 w2
      · by_cases hlt : c w1 < e ∧ c w2 < e
        · have h1 : c w1 < e + 1 ∧ c w2 < e + 1 := by omega
          have hm : ¬ max (c w1) (c w2) = e := by omega
          simp [hP, hlt, h1, hm]
        · by_cases hm : max (c w1) (c w2) = e
          · have h1 : c w1 < e + 1 ∧ c w2 < e + 1 := by omega
            simp [hP, hlt, h1, hm]
          · have h1 : ¬ (c w1 < e + 1 ∧ c w2 < e + 1) := by omega
            rw [if_neg (fun h => h1 h.2), if_neg (fun h => hlt h.2), if_neg (fun h => hm h.2), sub_zero]
      · simp [hP]
  have hG1_sum (r0 r1 : Nat) :
      G1 r0 r1 = ∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
        if ((cwCoordR w1 f40 < r0 ∧ cwCoordR w2 f40 < r0) ∧ (cwCoordR w1 f41 < r1 ∧ cwCoordR w2 f41 < r1)) ∧
           (b2m = true → max (cwCoordR w1 f42) (cwCoordR w2 f42) = e2) then ((f w1 * g w2 : Nat) : Int) else 0 := by
    have h := htel (fun w1 w2 => (cwCoordR w1 f40 < r0 ∧ cwCoordR w2 f40 < r0) ∧ (cwCoordR w1 f41 < r1 ∧ cwCoordR w2 f41 < r1))
      (fun w => cwCoordR w f42) b2m e2 (D2Of is0) (fun w => (cwCoordR_lt is0 w).2.2.1)
    dsimp only [G1]; simp_rw [hF_sum]
    have hassoc (r : Nat) :
        (∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
          if (cwCoordR w1 f40 < r0 ∧ cwCoordR w2 f40 < r0) ∧ (cwCoordR w1 f41 < r1 ∧ cwCoordR w2 f41 < r1) ∧
             (cwCoordR w1 f42 < r ∧ cwCoordR w2 f42 < r) then ((f w1 * g w2 : Nat) : Int) else 0) =
        ∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
          if ((cwCoordR w1 f40 < r0 ∧ cwCoordR w2 f40 < r0) ∧ (cwCoordR w1 f41 < r1 ∧ cwCoordR w2 f41 < r1)) ∧
             (cwCoordR w1 f42 < r ∧ cwCoordR w2 f42 < r) then ((f w1 * g w2 : Nat) : Int) else 0 :=
      Finset.sum_congr rfl fun w1 _ => Finset.sum_congr rfl fun w2 _ => by simp only [and_assoc]
    simp_rw [hassoc]; convert h
  have hG0_sum (r0 : Nat) :
      G0 r0 = ∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
        if ((cwCoordR w1 f40 < r0 ∧ cwCoordR w2 f40 < r0) ∧
            (b2m = true → max (cwCoordR w1 f42) (cwCoordR w2 f42) = e2)) ∧
           (b1m = true → max (cwCoordR w1 f41) (cwCoordR w2 f41) = e1) then ((f w1 * g w2 : Nat) : Int) else 0 := by
    have h := htel (fun w1 w2 => (cwCoordR w1 f40 < r0 ∧ cwCoordR w2 f40 < r0) ∧ (b2m = true → max (cwCoordR w1 f42) (cwCoordR w2 f42) = e2))
      (fun w => cwCoordR w f41) b1m e1 (D1Of is0) (fun w => (cwCoordR_lt is0 w).2.1)
    dsimp only [G0]; simp_rw [hG1_sum]
    have hcomm (r : Nat) :
        (∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
          if ((cwCoordR w1 f40 < r0 ∧ cwCoordR w2 f40 < r0) ∧ (cwCoordR w1 f41 < r ∧ cwCoordR w2 f41 < r)) ∧
             (b2m = true → max (cwCoordR w1 f42) (cwCoordR w2 f42) = e2) then ((f w1 * g w2 : Nat) : Int) else 0) =
        ∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
          if ((cwCoordR w1 f40 < r0 ∧ cwCoordR w2 f40 < r0) ∧ (b2m = true → max (cwCoordR w1 f42) (cwCoordR w2 f42) = e2)) ∧
             (cwCoordR w1 f41 < r ∧ cwCoordR w2 f41 < r) then ((f w1 * g w2 : Nat) : Int) else 0 :=
      Finset.sum_congr rfl fun w1 _ => Finset.sum_congr rfl fun w2 _ => by
        have hi : (((cwCoordR w1 f40 < r0 ∧ cwCoordR w2 f40 < r0) ∧ (cwCoordR w1 f41 < r ∧ cwCoordR w2 f41 < r)) ∧
            (b2m = true → max (cwCoordR w1 f42) (cwCoordR w2 f42) = e2)) ↔
            (((cwCoordR w1 f40 < r0 ∧ cwCoordR w2 f40 < r0) ∧ (b2m = true → max (cwCoordR w1 f42) (cwCoordR w2 f42) = e2)) ∧
            (cwCoordR w1 f41 < r ∧ cwCoordR w2 f41 < r)) := by tauto
        simp only [hi]
    simp_rw [hcomm]; convert h
  have hfin := htel (fun w1 w2 => (b1m = true → max (cwCoordR w1 f41) (cwCoordR w2 f41) = e1) ∧
                                  (b2m = true → max (cwCoordR w1 f42) (cwCoordR w2 f42) = e2))
    (fun w => cwCoordR w f40) b0 e0 (D0Of is0) (fun w => (cwCoordR_lt is0 w).1)
  have hG0_comm (r0 : Nat) :
      G0 r0 = ∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
        if ((b1m = true → max (cwCoordR w1 f41) (cwCoordR w2 f41) = e1) ∧
            (b2m = true → max (cwCoordR w1 f42) (cwCoordR w2 f42) = e2)) ∧
           (cwCoordR w1 f40 < r0 ∧ cwCoordR w2 f40 < r0) then ((f w1 * g w2 : Nat) : Int) else 0 := by
    rw [hG0_sum r0]
    refine Finset.sum_congr rfl fun w1 _ => Finset.sum_congr rfl fun w2 _ => by
      have hi : (((cwCoordR w1 f40 < r0 ∧ cwCoordR w2 f40 < r0) ∧ (b2m = true → max (cwCoordR w1 f42) (cwCoordR w2 f42) = e2)) ∧
          (b1m = true → max (cwCoordR w1 f41) (cwCoordR w2 f41) = e1)) ↔
          (((b1m = true → max (cwCoordR w1 f41) (cwCoordR w2 f41) = e1) ∧
            (b2m = true → max (cwCoordR w1 f42) (cwCoordR w2 f42) = e2)) ∧
           (cwCoordR w1 f40 < r0 ∧ cwCoordR w2 f40 < r0)) := by tauto
      simp only [hi]
  simp_rw [hG0_comm]
  have hfin' : (if (!b0) = true then
      ∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
        if ((b1m = true → max (cwCoordR w1 f41) (cwCoordR w2 f41) = e1) ∧
            (b2m = true → max (cwCoordR w1 f42) (cwCoordR w2 f42) = e2)) ∧
           (cwCoordR w1 f40 < D0Of is0 ∧ cwCoordR w2 f40 < D0Of is0) then ((f w1 * g w2 : Nat) : Int) else 0
    else
      (∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
        if ((b1m = true → max (cwCoordR w1 f41) (cwCoordR w2 f41) = e1) ∧
            (b2m = true → max (cwCoordR w1 f42) (cwCoordR w2 f42) = e2)) ∧
           (cwCoordR w1 f40 < e0 + 1 ∧ cwCoordR w2 f40 < e0 + 1) then ((f w1 * g w2 : Nat) : Int) else 0) -
      (∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
        if ((b1m = true → max (cwCoordR w1 f41) (cwCoordR w2 f41) = e1) ∧
            (b2m = true → max (cwCoordR w1 f42) (cwCoordR w2 f42) = e2)) ∧
           (cwCoordR w1 f40 < e0 ∧ cwCoordR w2 f40 < e0) then ((f w1 * g w2 : Nat) : Int) else 0)) =
      ∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
        if ((b1m = true → max (cwCoordR w1 f41) (cwCoordR w2 f41) = e1) ∧
            (b2m = true → max (cwCoordR w1 f42) (cwCoordR w2 f42) = e2)) ∧
           (b0 = true → max (cwCoordR w1 f40) (cwCoordR w2 f40) = e0) then ((f w1 * g w2 : Nat) : Int) else 0 := by
    convert hfin
  rw [hfin']
  push_cast
  refine Finset.sum_congr rfl fun w1 _ => Finset.sum_congr rfl fun w2 _ => ?_
  have hi : (((b1m = true → max (cwCoordR w1 f41) (cwCoordR w2 f41) = e1) ∧
      (b2m = true → max (cwCoordR w1 f42) (cwCoordR w2 f42) = e2)) ∧
      (b0 = true → max (cwCoordR w1 f40) (cwCoordR w2 f40) = e0)) ↔
      ((b0 = true → max (cwCoordR w1 f40) (cwCoordR w2 f40) = e0) ∧
       (b1m = true → max (cwCoordR w1 f41) (cwCoordR w2 f41) = e1) ∧
       (b2m = true → max (cwCoordR w1 f42) (cwCoordR w2 f42) = e2)) := by tauto
  simp only [hi]

theorem addQ2RowN_spec {D3 : Nat} (ct : Nat) (q2 : List Nat) (hq2 : q2.length = D3 + 1)
    (w3 : List Nat) (hw3 : w3.length = D3) :
    (addQ2RowN ct q2.tail 0 w3).length = D3 ∧
    ∀ k < D3, PairDPKSplitData.listGetN (addQ2RowN ct q2.tail 0 w3) k =
      PairDPKSplitData.listGetN w3 k +
      ct * (PairDPLocalGrids.listGetN q2 (k + 1) - (if k = 0 then 0 else PairDPLocalGrids.listGetN q2 k)) := by
  have hgen : ∀ (rem : Nat) (hrem : rem ≤ D3) (prevQ : Nat),
      let idx := D3 - rem
      let r := addQ2RowN ct (q2.drop (idx + 1)) prevQ (w3.drop idx)
      r.length = rem ∧
      ∀ j < rem, PairDPKSplitData.listGetN r j =
        PairDPKSplitData.listGetN w3 (idx + j) +
        ct * (PairDPLocalGrids.listGetN q2 (idx + j + 1) -
          (if j = 0 then prevQ else PairDPLocalGrids.listGetN q2 (idx + j))) := by
    intro rem; induction rem with
    | zero =>
      intro _ prevQ
      dsimp only
      have hwnil : w3.drop D3 = [] := List.drop_eq_nil_of_le (by omega)
      simp only [Nat.sub_zero, hwnil, addQ2RowN]
      cases q2.drop (D3 + 1) <;> exact ⟨rfl, fun j hj => by omega⟩
    | succ rem ih =>
      intro hrem prevQ
      dsimp only
      set idx := D3 - (rem + 1)
      have hidx_lt : idx < D3 := by omega
      have hidx1 : idx + 1 = D3 - rem := by omega
      rw [drop_eq_cons_get 0 q2 (k := idx + 1) (by omega),
          drop_eq_cons_get 0 w3 (k := idx) (by omega)]
      simp only [addQ2RowN]
      have hih := ih (by omega) (PairDPLocalGrids.listGet 0 q2 (idx + 1))
      rw [← hidx1] at hih
      refine ⟨by simp [hih.1], fun j hj => ?_⟩
      cases j with
      | zero =>
        simp only [PairDPKSplitData.listGetN, Nat.add_zero, ↓reduceIte]
        have hq : PairDPLocalGrids.listGet 0 q2 (idx + 1) = PairDPLocalGrids.listGetN q2 (idx + 1) :=
          (listGetN_eq_listGet q2 (idx + 1)).symm
        have hw : PairDPLocalGrids.listGet 0 w3 idx = PairDPKSplitData.listGetN w3 idx := by
          rw [splitListGetN_eq, listGetN_eq_listGet]
        rw [hq, hw]
        by_cases hdz : PairDPLocalGrids.listGetN q2 (idx + 1) - prevQ = 0 <;> simp [hdz]
      | succ j' =>
        simp only [PairDPKSplitData.listGetN]
        rw [hih.2 j' (Nat.lt_of_succ_lt_succ hj)]
        have heq1 : idx + 1 + j' = idx + (j' + 1) := by omega
        rw [heq1]
        cases j' with
        | zero => simp [listGetN_eq_listGet]
        | succ j'' => simp
  have h0 := hgen D3 le_rfl 0
  simp only [Nat.sub_self, List.drop_zero, Nat.zero_add] at h0
  have htail : q2.drop 1 = q2.tail := by cases q2 <;> rfl
  rw [htail] at h0
  exact h0

theorem sumPowWtN_spec (v : Nat) (p2 wt3 : List Nat) (D3 : Nat)
    (hp2 : p2.length = D3 + 1) (hwt : wt3.length = D3) :
    sumPowWtN v p2 wt3 0 =
      ∑ e3 ∈ Finset.range D3, PairDPKSplitData.listGetN wt3 e3 * (PairDPLocalGrids.listGetN p2 e3) ^ v := by
  have hgen : ∀ (rem : Nat) (hrem : rem ≤ D3) (acc : Nat),
      let idx := D3 - rem
      sumPowWtN v (p2.drop idx) (wt3.drop idx) acc =
        acc + ∑ j ∈ Finset.range rem,
          PairDPKSplitData.listGetN wt3 (idx + j) * (PairDPLocalGrids.listGetN p2 (idx + j)) ^ v := by
    intro rem; induction rem with
    | zero =>
      intro _ acc
      dsimp only
      have hwnil : wt3.drop D3 = [] := List.drop_eq_nil_of_le (by omega)
      simp only [Nat.sub_zero, hwnil, Finset.range_zero, Finset.sum_empty, Nat.add_zero]
      unfold sumPowWtN; cases p2.drop D3 <;> rfl
    | succ rem ih =>
      intro hrem acc
      dsimp only
      set idx := D3 - (rem + 1)
      have hidx_lt : idx < D3 := by omega
      have hidx1 : idx + 1 = D3 - rem := by omega
      rw [drop_eq_cons_get 0 p2 (k := idx) (by omega),
          drop_eq_cons_get 0 wt3 (k := idx) (by omega)]
      simp only [sumPowWtN]
      have hw : PairDPLocalGrids.listGet 0 wt3 idx = PairDPKSplitData.listGetN wt3 idx := by
        rw [splitListGetN_eq, listGetN_eq_listGet]
      have hp : PairDPLocalGrids.listGet 0 p2 idx = PairDPLocalGrids.listGetN p2 idx :=
        (listGetN_eq_listGet p2 idx).symm
      rw [hw, hp]
      have hstep : (if PairDPKSplitData.listGetN wt3 idx == 0 then acc
          else acc + PairDPKSplitData.listGetN wt3 idx * PairDPLocalGrids.listGetN p2 idx ^ v) =
          acc + PairDPKSplitData.listGetN wt3 idx * PairDPLocalGrids.listGetN p2 idx ^ v := by
        by_cases hz : PairDPKSplitData.listGetN wt3 idx = 0 <;> simp [hz]
      rw [hstep]
      have hih := ih (by omega) (acc + PairDPKSplitData.listGetN wt3 idx * PairDPLocalGrids.listGetN p2 idx ^ v)
      rw [← hidx1] at hih; rw [hih, Finset.sum_range_succ']
      have hcon : ∑ j ∈ Finset.range rem,
          PairDPKSplitData.listGetN wt3 (idx + (j + 1)) * PairDPLocalGrids.listGetN p2 (idx + (j + 1)) ^ v =
          ∑ j ∈ Finset.range rem,
          PairDPKSplitData.listGetN wt3 (idx + 1 + j) * PairDPLocalGrids.listGetN p2 (idx + 1 + j) ^ v :=
        Finset.sum_congr rfl fun j _ => by simp only [show idx + (j + 1) = idx + 1 + j by omega]
      rw [hcon]; simp only [Nat.add_zero]; omega
  have h0 := hgen D3 le_rfl 0
  simp only [Nat.sub_self, List.drop_zero, Nat.zero_add] at h0
  exact h0

def addCStep (c0Z : Bool) (c0p : List Nat) (s : Nat) (a : List Nat) : List Nat :=
  if s == 0 then a
  else if c0Z then match a with | h :: t => (h + s) :: t | [] => []
  else addScaledVecN s a c0p

theorem evalDs3StepN_spec (is0 : Bool) (b0 b1m b2m : Bool) (e0 e1 e2 v1 v2 oMax c0 : Nat)
    (he0 : if b0 then e0 < D0Of is0 else e0 = D0Of is0)
    (he1 : if b1m then e1 < D1Of is0 else e1 = D1Of is0)
    (he2 : if b2m then e2 < D2Of is0 else e2 = D2Of is0)
    (acc : List Nat × List Nat × List Nat × List Nat)
    (hacc : acc.1.length = oMax + 1 ∧ acc.2.1.length = oMax + 1 ∧ acc.2.2.1.length = oMax + 1 ∧ acc.2.2.2.length = oMax + 1) :
    let ⟨p0, n0⟩ := q0Coords b0 e0 (D0Of is0)
    let ⟨p1, n1⟩ := q1Coords b1m e1 (D1Of is0) p0 n0
    let ⟨p2c, n2c⟩ := q2Coords b2m e2 (D2Of is0) p1 n1
    let slice2 (t : Nat × Nat × Nat) : List Nat :=
      PairDPLocalGrids.listGet [] (PairDPLocalGrids.listGet [] (PairDPLocalGrids.listGet [] (pfOf is0) t.1) t.2.1) t.2.2
    let p2 := slice2 (e0, e1, e2)
    let c0Z := c0 == 0
    let c0p := if c0Z then [] else scalePows 1 c0 oMax
    let res := evalDs3StepN (D3Of is0) v1 v2 c0Z c0p p2 (p2c.map slice2) (n2c.map slice2) acc
    (res.1.length = oMax + 1 ∧ res.2.1.length = oMax + 1 ∧ res.2.2.1.length = oMax + 1 ∧ res.2.2.2.length = oMax + 1) ∧
    ∀ m1h < 2, ∀ m2h < 2, ∀ o ≤ oMax,
      let vecOf (q : List Nat × List Nat × List Nat × List Nat) :=
        match m1h, m2h with | 0, 0 => q.1 | 0, 1 => q.2.1 | 1, 0 => q.2.2.1 | _, _ => q.2.2.2
      PairDPKSplitData.listGetN (vecOf res) o =
        PairDPKSplitData.listGetN (vecOf acc) o +
        ∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
          if (b0 = true → max (cwCoordR w1 f40) (cwCoordR w2 f40) = e0) ∧
             (b1m = true → max (cwCoordR w1 f41) (cwCoordR w2 f41) = e1) ∧
             (b2m = true → max (cwCoordR w1 f42) (cwCoordR w2 f42) = e2) then
            (if (m2h &&& 1) != 0 then 0 else getGrid4 (pfOf is0) e0 e1 e2 (if (m1h &&& 1) != 0 then cwCoordR w1 f43 else D3Of is0)) ^ v1 *
            (if (m1h &&& 1) != 0 then 0 else getGrid4 (pfOf is0) e0 e1 e2 (if (m2h &&& 1) != 0 then cwCoordR w2 f43 else D3Of is0)) ^ v2 *
            c0 ^ o
          else 0 := by
  dsimp only
  set p0c := (q0Coords b0 e0 (D0Of is0)).1
  set n0c := (q0Coords b0 e0 (D0Of is0)).2
  set p1c := (q1Coords b1m e1 (D1Of is0) p0c n0c).1
  set n1c := (q1Coords b1m e1 (D1Of is0) p0c n0c).2
  set p2c := (q2Coords b2m e2 (D2Of is0) p1c n1c).1
  set n2c := (q2Coords b2m e2 (D2Of is0) p1c n1c).2
  have hbds := q2Coords_bounds b0 b1m b2m e0 e1 e2 (D0Of is0) (D1Of is0) (D2Of is0) he0 he1 he2
  have he0_le : e0 ≤ D0Of is0 := by split_ifs at he0 <;> omega
  have he1_le : e1 ≤ D1Of is0 := by split_ifs at he1 <;> omega
  have he2_le : e2 ≤ D2Of is0 := by split_ifs at he2 <;> omega
  have hdims := pfOf_dims is0
  let slice2 (t : Nat × Nat × Nat) : List Nat :=
    PairDPLocalGrids.listGet [] (PairDPLocalGrids.listGet [] (PairDPLocalGrids.listGet [] (pfOf is0) t.1) t.2.1) t.2.2
  -- Define `accList` spec on any coordinate list `cs`
  let needW3 := ((v2 == 0) && decide (v1 > 0)) || ((v1 == 0) && decide (v2 > 0))
  let z3 := if needW3 then List.replicate (D3Of is0) 0 else []
  let accList (qs : List (List Nat)) : Nat × List Nat :=
    qs.foldl (fun ⟨csq, w3⟩ q2 =>
      let ct := PairDPKSplitData.listGetN q2 (D3Of is0)
      if ct == 0 then (csq, w3)
      else (csq + ct * ct, if needW3 then addQ2RowN ct q2.tail 0 w3 else w3)) (0, z3)
  have haccList_spec : ∀ (cs : List (Nat × Nat × Nat)),
      (∀ t ∈ cs, t.1 ≤ D0Of is0 ∧ t.2.1 ≤ D1Of is0 ∧ t.2.2 ≤ D2Of is0) →
      let r := accList (cs.map slice2)
      r.1 = (cs.map fun t => getGrid4 (pfOf is0) t.1 t.2.1 t.2.2 (D3Of is0) *
                             getGrid4 (pfOf is0) t.1 t.2.1 t.2.2 (D3Of is0)).sum ∧
      (needW3 = true → r.2.length = D3Of is0 ∧
        ∀ e3 < D3Of is0, PairDPKSplitData.listGetN r.2 e3 =
          (cs.map fun t => getGrid4 (pfOf is0) t.1 t.2.1 t.2.2 (D3Of is0) *
            (getGrid4 (pfOf is0) t.1 t.2.1 t.2.2 (e3 + 1) - getGrid4 (pfOf is0) t.1 t.2.1 t.2.2 e3)).sum) := by
    intro cs hcs
    have hfold : ∀ (l : List (Nat × Nat × Nat)) (hl : ∀ t ∈ l, t.1 ≤ D0Of is0 ∧ t.2.1 ≤ D1Of is0 ∧ t.2.2 ≤ D2Of is0)
        (init : Nat × List Nat) (hinit : needW3 = true → init.2.length = D3Of is0),
        let r := (l.map slice2).foldl (fun ⟨csq, w3⟩ q2 =>
          let ct := PairDPKSplitData.listGetN q2 (D3Of is0)
          if ct == 0 then (csq, w3)
          else (csq + ct * ct, if needW3 then addQ2RowN ct q2.tail 0 w3 else w3)) init
        r.1 = init.1 + (l.map fun t => getGrid4 (pfOf is0) t.1 t.2.1 t.2.2 (D3Of is0) *
                                       getGrid4 (pfOf is0) t.1 t.2.1 t.2.2 (D3Of is0)).sum ∧
        (needW3 = true → r.2.length = D3Of is0 ∧
          ∀ e3 < D3Of is0, PairDPKSplitData.listGetN r.2 e3 =
            PairDPKSplitData.listGetN init.2 e3 +
            (l.map fun t => getGrid4 (pfOf is0) t.1 t.2.1 t.2.2 (D3Of is0) *
              (getGrid4 (pfOf is0) t.1 t.2.1 t.2.2 (e3 + 1) - getGrid4 (pfOf is0) t.1 t.2.1 t.2.2 e3)).sum) := by
      intro l; induction l with
      | nil => intro _ init hinit; exact ⟨by simp, fun hw => ⟨hinit hw, fun _ _ => by simp⟩⟩
      | cons t l ih =>
        intro hl init hinit
        have ht := hl t (List.mem_cons_self ..)
        have hct : PairDPKSplitData.listGetN (slice2 t) (D3Of is0) = getGrid4 (pfOf is0) t.1 t.2.1 t.2.2 (D3Of is0) := by
          simp only [slice2, getGrid4, getGrid3, splitListGetN_eq]
        have hq2len : (slice2 t).length = D3Of is0 + 1 := hdims.2.2.2 t.1 ht.1 t.2.1 ht.2.1 t.2.2 ht.2.2
        simp only [List.map_cons, List.foldl_cons, List.sum_cons, hct]
        set ct := getGrid4 (pfOf is0) t.1 t.2.1 t.2.2 (D3Of is0)
        by_cases hctz : ct = 0
        · simp only [hctz, beq_self_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
          exact ih (fun x hx => hl x (List.mem_cons_of_mem t hx)) init hinit
        · simp only [beq_false_of_ne hctz, Bool.false_eq_true, ↓reduceIte]
          have hnext_len : needW3 = true → (init.1 + ct * ct, if needW3 then addQ2RowN ct (slice2 t).tail 0 init.2 else init.2).2.length = D3Of is0 := by
            intro hw; dsimp only; rw [if_pos hw]; exact (addQ2RowN_spec ct (slice2 t) hq2len init.2 (hinit hw)).1
          have hih := ih (fun x hx => hl x (List.mem_cons_of_mem t hx))
            (init.1 + ct * ct, if needW3 then addQ2RowN ct (slice2 t).tail 0 init.2 else init.2) hnext_len
          refine ⟨by rw [hih.1]; omega, fun hw => ?_⟩
          have hih2 := hih.2 hw
          refine ⟨hih2.1, fun e3 he3 => ?_⟩
          rw [hih2.2 e3 he3]
          dsimp only
          rw [if_pos hw, (addQ2RowN_spec ct (slice2 t) hq2len init.2 (hinit hw)).2 e3 he3]
          have hsub_eq : PairDPLocalGrids.listGetN (slice2 t) (e3 + 1) -
              (if e3 = 0 then 0 else PairDPLocalGrids.listGetN (slice2 t) e3) =
              getGrid4 (pfOf is0) t.1 t.2.1 t.2.2 (e3 + 1) - getGrid4 (pfOf is0) t.1 t.2.1 t.2.2 e3 := by
            by_cases he3z : e3 = 0
            · subst he3z; rw [if_pos rfl, pfOf_zero3 is0 t.1 t.2.1 t.2.2 ht.1 ht.2.1 ht.2.2]; rfl
            · rw [if_neg he3z]; rfl
          rw [hsub_eq]; omega
    have h0 := hfold cs hcs (0, z3) (fun hw => by dsimp only [z3]; rw [if_pos hw]; exact List.length_replicate)
    refine ⟨by dsimp only [accList]; simpa using h0.1, fun hw => ?_⟩
    have h2 := h0.2 hw
    refine ⟨h2.1, fun e3 he3 => ?_⟩
    have := h2.2 e3 he3
    dsimp only at this
    rw [show PairDPKSplitData.listGetN z3 e3 = 0 by
          dsimp only [z3]; rw [if_pos hw, splitListGetN_eq, listGetN_replicate 0 (D3Of is0) he3],
        Nat.zero_add] at this
    exact this
  have hP := haccList_spec p2c (fun t ht => hbds.2.2 t (List.mem_append_left _ ht))
  have hN := haccList_spec n2c (fun t ht => hbds.2.2 t (List.mem_append_right _ ht))
  -- Exact count of pairs `(w1, w2)` matching `e`!
  let matchE (w1 w2 : RankOf is0) : Prop :=
    (b0 = true → max (cwCoordR w1 f40) (cwCoordR w2 f40) = e0) ∧
    (b1m = true → max (cwCoordR w1 f41) (cwCoordR w2 f41) = e1) ∧
    (b2m = true → max (cwCoordR w1 f42) (cwCoordR w2 f42) = e2)
  set cntExact := ∑ w1 : RankOf is0, ∑ w2 : RankOf is0, if matchE w1 w2 then 1 else 0
  have hcntSq_eq : (accList (p2c.map slice2)).1 - (accList (n2c.map slice2)).1 = cntExact := by
    have hmob := q2Coords_diff_sum is0 b0 b1m b2m e0 e1 e2 (fun _ => 1) (fun _ => 1)
    have hrew (cs : List (Nat × Nat × Nat)) (hcs : ∀ t ∈ cs, t.1 ≤ D0Of is0 ∧ t.2.1 ≤ D1Of is0 ∧ t.2.2 ≤ D2Of is0) :
        ((cs.map fun t => getGrid4 (pfOf is0) t.1 t.2.1 t.2.2 (D3Of is0) *
                          getGrid4 (pfOf is0) t.1 t.2.1 t.2.2 (D3Of is0)).sum : Int) =
        (cs.map fun t =>
          (((∑ w1 : RankOf is0, if cwCoordR w1 f40 < t.1 ∧ cwCoordR w1 f41 < t.2.1 ∧ cwCoordR w1 f42 < t.2.2 then 1 else 0) *
            (∑ w2 : RankOf is0, if cwCoordR w2 f40 < t.1 ∧ cwCoordR w2 f41 < t.2.1 ∧ cwCoordR w2 f42 < t.2.2 then 1 else 0) : Nat) : Int)).sum := by
      induction cs with
      | nil => simp
      | cons t ts ih =>
        have ht := hcs t (List.mem_cons_self ..)
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih (fun x hx => hcs x (List.mem_cons_of_mem t hx))]
        congr 1; congr 1
        have hbox : getGrid4 (pfOf is0) t.1 t.2.1 t.2.2 (D3Of is0) =
            ∑ w : RankOf is0, if cwCoordR w f40 < t.1 ∧ cwCoordR w f41 < t.2.1 ∧ cwCoordR w f42 < t.2.2 then 1 else 0 := by
          rw [← card_filter_box_eq_pfOf is0 ht.1 ht.2.1 ht.2.2 le_rfl, Finset.card_filter]
          exact Finset.sum_congr rfl fun w _ => by simp [(cwCoordR_lt is0 w).2.2.2]
        rw [hbox]
    have hdiff : ((accList (p2c.map slice2)).1 : Int) - ((accList (n2c.map slice2)).1 : Int) = (cntExact : Int) := by
      dsimp only at hmob
      rw [hP.1, hN.1, hrew p2c (fun t ht => hbds.2.2 t (List.mem_append_left _ ht)),
          hrew n2c (fun t ht => hbds.2.2 t (List.mem_append_right _ ht)), hmob]
    omega
  -- Exact count of pairs matching `e` with `cwCoordR w1 f43 = e3`!
  have hwt3_eq (hw : needW3 = true) (e3 : Nat) (he3 : e3 < D3Of is0) :
      PairDPKSplitData.listGetN (subVecN (accList (p2c.map slice2)).2 (accList (n2c.map slice2)).2) e3 =
      ∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
        if matchE w1 w2 ∧ cwCoordR w1 f43 = e3 then 1 else 0 := by
    have hP2 := hP.2 hw; have hN2 := hN.2 hw
    rw [subVecN_getN _ _ (hP2.1.trans hN2.1.symm) (by omega)]
    have hmob := q2Coords_diff_sum is0 b0 b1m b2m e0 e1 e2 (fun w => if cwCoordR w f43 = e3 then 1 else 0) (fun _ => 1)
    have hrew (cs : List (Nat × Nat × Nat)) (hcs : ∀ t ∈ cs, t.1 ≤ D0Of is0 ∧ t.2.1 ≤ D1Of is0 ∧ t.2.2 ≤ D2Of is0) :
        ((cs.map fun t => getGrid4 (pfOf is0) t.1 t.2.1 t.2.2 (D3Of is0) *
            (getGrid4 (pfOf is0) t.1 t.2.1 t.2.2 (e3 + 1) - getGrid4 (pfOf is0) t.1 t.2.1 t.2.2 e3)).sum : Int) =
        (cs.map fun t =>
          (((∑ w1 : RankOf is0, if cwCoordR w1 f40 < t.1 ∧ cwCoordR w1 f41 < t.2.1 ∧ cwCoordR w1 f42 < t.2.2 then
              (if cwCoordR w1 f43 = e3 then 1 else 0) else 0) *
            (∑ w2 : RankOf is0, if cwCoordR w2 f40 < t.1 ∧ cwCoordR w2 f41 < t.2.1 ∧ cwCoordR w2 f42 < t.2.2 then 1 else 0) : Nat) : Int)).sum := by
      induction cs with
      | nil => simp
      | cons t ts ih =>
        have ht := hcs t (List.mem_cons_self ..)
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih (fun x hx => hcs x (List.mem_cons_of_mem t hx))]
        congr 1; congr 1
        have hbox : getGrid4 (pfOf is0) t.1 t.2.1 t.2.2 (D3Of is0) =
            ∑ w : RankOf is0, if cwCoordR w f40 < t.1 ∧ cwCoordR w f41 < t.2.1 ∧ cwCoordR w f42 < t.2.2 then 1 else 0 := by
          rw [← card_filter_box_eq_pfOf is0 ht.1 ht.2.1 ht.2.2 le_rfl, Finset.card_filter]
          exact Finset.sum_congr rfl fun w _ => by simp [(cwCoordR_lt is0 w).2.2.2]
        have hsl : getGrid4 (pfOf is0) t.1 t.2.1 t.2.2 (e3 + 1) - getGrid4 (pfOf is0) t.1 t.2.1 t.2.2 e3 =
            ∑ w : RankOf is0, if cwCoordR w f40 < t.1 ∧ cwCoordR w f41 < t.2.1 ∧ cwCoordR w f42 < t.2.2 then
              (if cwCoordR w f43 = e3 then 1 else 0) else 0 := by
          rw [← card_slice_e3 is0 ht.1 ht.2.1 ht.2.2 he3, Finset.card_filter]
          exact Finset.sum_congr rfl fun w _ => by split_ifs <;> tauto
        rw [hbox, hsl, Nat.mul_comm]
    have hdiff : (PairDPKSplitData.listGetN (accList (p2c.map slice2)).2 e3 : Int) -
                 (PairDPKSplitData.listGetN (accList (n2c.map slice2)).2 e3 : Int) =
                 ((∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
                   if matchE w1 w2 ∧ cwCoordR w1 f43 = e3 then 1 else 0 : Nat) : Int) := by
      dsimp only at hmob
      rw [hP2.2 e3 he3, hN2.2 e3 he3, hrew p2c (fun t ht => hbds.2.2 t (List.mem_append_left _ ht)),
          hrew n2c (fun t ht => hbds.2.2 t (List.mem_append_right _ ht)), hmob]
      congr 1; refine Finset.sum_congr rfl fun w1 _ => Finset.sum_congr rfl fun w2 _ => ?_
      dsimp only [matchE]
      by_cases h1 : (b0 = true → max (cwCoordR w1 f40) (cwCoordR w2 f40) = e0) ∧
          (b1m = true → max (cwCoordR w1 f41) (cwCoordR w2 f41) = e1) ∧
          (b2m = true → max (cwCoordR w1 f42) (cwCoordR w2 f42) = e2) <;>
      by_cases h2 : cwCoordR w1 f43 = e3 <;>
        simp only [h1, h2, ↓reduceIte, and_true, and_false, false_and, mul_one, ite_self]
    omega
  -- Helper for `sumPowWtN`
  have hsumPow (hw : needW3 = true) (v : Nat) :
      sumPowWtN v (slice2 (e0, e1, e2)) (subVecN (accList (p2c.map slice2)).2 (accList (n2c.map slice2)).2) 0 =
      ∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
        if matchE w1 w2 then getGrid4 (pfOf is0) e0 e1 e2 (cwCoordR w1 f43) ^ v else 0 := by
    have hP2 := hP.2 hw; have hN2 := hN.2 hw
    have hwtL : (subVecN (accList (p2c.map slice2)).2 (accList (n2c.map slice2)).2).length = D3Of is0 := by
      rw [subVecN_len _ _ (hP2.1.trans hN2.1.symm), hP2.1]
    rw [sumPowWtN_spec v _ _ (D3Of is0) (hdims.2.2.2 e0 he0_le e1 he1_le e2 he2_le) hwtL]
    have hcon : ∀ e3 ∈ Finset.range (D3Of is0),
        PairDPKSplitData.listGetN (subVecN (accList (p2c.map slice2)).2 (accList (n2c.map slice2)).2) e3 *
          PairDPLocalGrids.listGetN (slice2 (e0, e1, e2)) e3 ^ v =
        ∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
          if matchE w1 w2 ∧ cwCoordR w1 f43 = e3 then getGrid4 (pfOf is0) e0 e1 e2 (cwCoordR w1 f43) ^ v else 0 := by
      intro e3 he3
      rw [hwt3_eq hw e3 (Finset.mem_range.mp he3), Finset.sum_mul]
      refine Finset.sum_congr rfl fun w1 _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun w2 _ => ?_
      by_cases hc : matchE w1 w2 ∧ cwCoordR w1 f43 = e3
      · rw [if_pos hc, if_pos hc, hc.2]; simp [slice2, getGrid4, getGrid3]
      · simp [hc]
    rw [Finset.sum_congr rfl hcon, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w2 _ => ?_
    by_cases hm : matchE w1 w2
    · rw [if_pos hm, Finset.sum_eq_single (cwCoordR w1 f43)]
      · rw [if_pos ⟨hm, rfl⟩]
      · intro b _ hne; exact if_neg (fun h => hne h.2.symm)
      · intro hmem; exact absurd (Finset.mem_range.mpr (cwCoordR_lt is0 w1).2.2.2) hmem
    · rw [if_neg hm, Finset.sum_eq_zero]; intro b _; exact if_neg (fun h => hm h.1)
  have hsumPow_symm (v : Nat) :
      (∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
        if matchE w1 w2 then getGrid4 (pfOf is0) e0 e1 e2 (cwCoordR w1 f43) ^ v else 0) =
      ∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
        if matchE w1 w2 then getGrid4 (pfOf is0) e0 e1 e2 (cwCoordR w2 f43) ^ v else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w1 _ => Finset.sum_congr rfl fun w2 _ => ?_
    have hsym : matchE w2 w1 ↔ matchE w1 w2 := by
      dsimp only [matchE]; simp only [Nat.max_comm]
    simp only [hsym]
  -- Helper for `addCStep`
  let c0Z := c0 == 0
  let c0p := if c0Z then [] else scalePows 1 c0 oMax
  have haddC (s : Nat) (a : List Nat) (ha : a.length = oMax + 1) :
      (addCStep c0Z c0p s a).length = oMax + 1 ∧
      ∀ o ≤ oMax, PairDPKSplitData.listGetN (addCStep c0Z c0p s a) o = PairDPKSplitData.listGetN a o + s * c0 ^ o := by
    unfold addCStep
    by_cases hs : s = 0
    · subst hs; simp [ha]
    · simp only [beq_false_of_ne hs, Bool.false_eq_true, ↓reduceIte]
      by_cases hc0 : c0 = 0
      · subst hc0; simp only [c0Z, beq_self_eq_true, ↓reduceIte]
        cases a with
        | nil => simp at ha
        | cons h t =>
          refine ⟨by simpa using ha, fun o ho => ?_⟩
          cases o with
          | zero => simp [PairDPKSplitData.listGetN]
          | succ o' => simp [PairDPKSplitData.listGetN]
      · have hcf : c0Z = false := beq_false_of_ne hc0
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]
        have hc0pL : c0p.length = oMax + 1 := by simp [c0p, hcf, scalePows_len]
        refine ⟨by rw [addScaledVecN_len _ _ _ (ha.trans hc0pL.symm), ha], fun o ho => ?_⟩
        rw [addScaledVecN_getN _ _ _ (ha.trans hc0pL.symm) (by omega)]
        simp [c0p, hcf, scalePows_getN 1 c0 oMax o ho]
  -- Now unfold `evalDs3StepN` and match all 4 outputs!
  unfold evalDs3StepN
  dsimp only
  change
    (let res := if ((accList (p2c.map slice2)).1 - (accList (n2c.map slice2)).1 == 0 && !needW3) then acc else
      (addCStep c0Z c0p (((accList (p2c.map slice2)).1 - (accList (n2c.map slice2)).1) * PairDPKSplitData.listGetN (slice2 (e0, e1, e2)) (D3Of is0) ^ (v1 + v2)) acc.1,
       if !(v1 == 0) then acc.2.1 else addCStep c0Z c0p (if v2 == 0 then (accList (p2c.map slice2)).1 - (accList (n2c.map slice2)).1 else sumPowWtN v2 (slice2 (e0, e1, e2)) (if needW3 then subVecN (accList (p2c.map slice2)).2 (accList (n2c.map slice2)).2 else []) 0) acc.2.1,
       if !(v2 == 0) then acc.2.2.1 else addCStep c0Z c0p (if v1 == 0 then (accList (p2c.map slice2)).1 - (accList (n2c.map slice2)).1 else sumPowWtN v1 (slice2 (e0, e1, e2)) (if needW3 then subVecN (accList (p2c.map slice2)).2 (accList (n2c.map slice2)).2 else []) 0) acc.2.2.1,
       if !(v1 == 0 && v2 == 0) then acc.2.2.2 else addCStep c0Z c0p ((accList (p2c.map slice2)).1 - (accList (n2c.map slice2)).1) acc.2.2.2)
    (res.1.length = oMax + 1 ∧ res.2.1.length = oMax + 1 ∧ res.2.2.1.length = oMax + 1 ∧ res.2.2.2.length = oMax + 1) ∧
    ∀ m1h < 2, ∀ m2h < 2, ∀ o ≤ oMax,
      PairDPKSplitData.listGetN (match m1h, m2h with | 0, 0 => res.1 | 0, 1 => res.2.1 | 1, 0 => res.2.2.1 | _, _ => res.2.2.2) o =
        PairDPKSplitData.listGetN (match m1h, m2h with | 0, 0 => acc.1 | 0, 1 => acc.2.1 | 1, 0 => acc.2.2.1 | _, _ => acc.2.2.2) o +
        ∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
          if matchE w1 w2 then
            (if (m2h &&& 1) != 0 then 0 else getGrid4 (pfOf is0) e0 e1 e2 (if (m1h &&& 1) != 0 then cwCoordR w1 f43 else D3Of is0)) ^ v1 *
            (if (m1h &&& 1) != 0 then 0 else getGrid4 (pfOf is0) e0 e1 e2 (if (m2h &&& 1) != 0 then cwCoordR w2 f43 else D3Of is0)) ^ v2 *
            c0 ^ o
          else 0)
  dsimp only
  rw [hcntSq_eq]
  have hcV0 : PairDPKSplitData.listGetN (slice2 (e0, e1, e2)) (D3Of is0) = getGrid4 (pfOf is0) e0 e1 e2 (D3Of is0) := by
    simp only [slice2, getGrid4, getGrid3, splitListGetN_eq]
  rw [hcV0]
  have hcnt0_zero (hcz : cntExact = 0) (w1 w2 : RankOf is0) : ¬ matchE w1 w2 := by
    intro hm
    have hge : 1 ≤ cntExact := by
      have h1 : (if matchE w1 w2 then 1 else 0) ≤ ∑ w2' : RankOf is0, if matchE w1 w2' then 1 else 0 :=
        Finset.single_le_sum (f := fun w2' => if matchE w1 w2' then 1 else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ w2)
      have h2 : (∑ w2' : RankOf is0, if matchE w1 w2' then 1 else 0) ≤ cntExact :=
        Finset.single_le_sum (f := fun w1' => ∑ w2' : RankOf is0, if matchE w1' w2' then 1 else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ w1)
      rw [if_pos hm] at h1; omega
    omega
  by_cases hskip : (cntExact == 0 && !needW3) = true
  · simp only [hskip, ↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq] at hskip
    refine ⟨hacc, fun m1h hm1 m2h hm2 o ho => ?_⟩
    have hzero : (∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
        if matchE w1 w2 then
          (if (m2h &&& 1) != 0 then 0 else getGrid4 (pfOf is0) e0 e1 e2 (if (m1h &&& 1) != 0 then cwCoordR w1 f43 else D3Of is0)) ^ v1 *
          (if (m1h &&& 1) != 0 then 0 else getGrid4 (pfOf is0) e0 e1 e2 (if (m2h &&& 1) != 0 then cwCoordR w2 f43 else D3Of is0)) ^ v2 *
          c0 ^ o
        else 0) = 0 :=
      Finset.sum_eq_zero fun w1 _ => Finset.sum_eq_zero fun w2 _ => if_neg (hcnt0_zero hskip.1 w1 w2)
    rw [hzero, Nat.add_zero]
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨(haddC _ _ hacc.1).1,
             by split_ifs <;> first | exact hacc.2.1 | exact (haddC _ _ hacc.2.1).1,
             by split_ifs <;> first | exact hacc.2.2.1 | exact (haddC _ _ hacc.2.2.1).1,
             by split_ifs <;> first | exact hacc.2.2.2 | exact (haddC _ _ hacc.2.2.2).1⟩,
      fun m1h hm1 m2h hm2 o ho => ?_⟩
    interval_cases m1h <;> interval_cases m2h
    · -- (0, 0)
      change PairDPKSplitData.listGetN (addCStep c0Z c0p (cntExact * getGrid4 (pfOf is0) e0 e1 e2 (D3Of is0) ^ (v1 + v2)) acc.1) o =
        PairDPKSplitData.listGetN acc.1 o + _
      rw [(haddC _ _ hacc.1).2 o ho]; congr 1
      dsimp only [cntExact]; rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w1 _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w2 _ => ?_
      simp only [show (0 &&& 1 != 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> simp [pow_add]
    · -- (0, 1)
      by_cases hv1 : v1 = 0
      · subst hv1; simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [(haddC _ _ hacc.2.1).2 o ho]; congr 1
        by_cases hv2 : v2 = 0
        · subst hv2; simp only [beq_self_eq_true, ↓reduceIte]
          dsimp only [cntExact]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun w1 _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun w2 _ => by
            simp only [show (0 &&& 1 != 0) = false from rfl, show (1 &&& 1 != 0) = true from rfl, Bool.false_eq_true, ↓reduceIte]
            split_ifs <;> simp
        · simp only [beq_false_of_ne hv2, Bool.false_eq_true, ↓reduceIte]
          have hnw : needW3 = true := by dsimp only [needW3]; simp [show v2 > 0 by omega]
          rw [if_pos hnw, hsumPow hnw v2, hsumPow_symm v2, Finset.sum_mul]
          refine Finset.sum_congr rfl fun w1 _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun w2 _ => by
            simp only [show (0 &&& 1 != 0) = false from rfl, show (1 &&& 1 != 0) = true from rfl, Bool.false_eq_true, ↓reduceIte]
            split_ifs <;> simp
      · simp only [beq_false_of_ne hv1, Bool.not_false, ↓reduceIte]
        have hz : (∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
            if matchE w1 w2 then 0 ^ v1 * getGrid4 (pfOf is0) e0 e1 e2 (cwCoordR w2 f43) ^ v2 * c0 ^ o else 0) = 0 :=
          Finset.sum_eq_zero fun w1 _ => Finset.sum_eq_zero fun w2 _ => by simp [zero_pow hv1]
        simpa only [show (0 &&& 1 != 0) = false from rfl, show (1 &&& 1 != 0) = true from rfl,
          Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using (show _ = _ + _ from by rw [hz, Nat.add_zero])
    · -- (1, 0)
      by_cases hv2 : v2 = 0
      · subst hv2; simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [(haddC _ _ hacc.2.2.1).2 o ho]; congr 1
        by_cases hv1 : v1 = 0
        · subst hv1; simp only [beq_self_eq_true, ↓reduceIte]
          dsimp only [cntExact]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun w1 _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun w2 _ => by
            simp only [show (0 &&& 1 != 0) = false from rfl, show (1 &&& 1 != 0) = true from rfl, Bool.false_eq_true, ↓reduceIte]
            split_ifs <;> simp
        · simp only [beq_false_of_ne hv1, Bool.false_eq_true, ↓reduceIte]
          have hnw : needW3 = true := by dsimp only [needW3]; simp [show v1 > 0 by omega]
          rw [if_pos hnw, hsumPow hnw v1, Finset.sum_mul]
          refine Finset.sum_congr rfl fun w1 _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun w2 _ => by
            simp only [show (0 &&& 1 != 0) = false from rfl, show (1 &&& 1 != 0) = true from rfl, Bool.false_eq_true, ↓reduceIte]
            split_ifs <;> simp
      · simp only [beq_false_of_ne hv2, Bool.not_false, ↓reduceIte]
        have hz : (∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
            if matchE w1 w2 then getGrid4 (pfOf is0) e0 e1 e2 (cwCoordR w1 f43) ^ v1 * 0 ^ v2 * c0 ^ o else 0) = 0 :=
          Finset.sum_eq_zero fun w1 _ => Finset.sum_eq_zero fun w2 _ => by simp [zero_pow hv2]
        simpa only [show (0 &&& 1 != 0) = false from rfl, show (1 &&& 1 != 0) = true from rfl,
          Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using (show _ = _ + _ from by rw [hz, Nat.add_zero])
    · -- (1, 1)
      by_cases hv : v1 = 0 ∧ v2 = 0
      · rcases hv with ⟨rfl, rfl⟩
        simp only [beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [(haddC _ _ hacc.2.2.2).2 o ho]; congr 1
        dsimp only [cntExact]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun w1 _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun w2 _ => by
          simp only [show (1 &&& 1 != 0) = true from rfl, ↓reduceIte]
          split_ifs <;> simp
      · have hvf : (v1 == 0 && v2 == 0) = false := by
          cases hv1 : (v1 == 0) <;> cases hv2 : (v2 == 0) <;> simp_all
        simp only [hvf, Bool.not_false, ↓reduceIte]
        have hz : (∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
            if matchE w1 w2 then 0 ^ v1 * 0 ^ v2 * c0 ^ o else 0) = 0 :=
          Finset.sum_eq_zero fun w1 _ => Finset.sum_eq_zero fun w2 _ => by
            by_cases h1 : v1 = 0
            · have h2 : v2 ≠ 0 := fun h2 => hv ⟨h1, h2⟩
              simp [zero_pow h2]
            · simp [zero_pow h1]
        simpa only [show (1 &&& 1 != 0) = true from rfl, ↓reduceIte, Nat.add_zero] using
          (show _ = _ + _ from by rw [hz, Nat.add_zero])

theorem evalDs3Nat_spec (is0 : Bool) (v1 v2 oMax : Nat) :
    let res := evalDs3Nat (pfOf is0) (D0Of is0) (D1Of is0) (D2Of is0) (D3Of is0) (NOf is0) v1 v2 oMax
    res.length = 32 ∧
    ∀ mu < 8, ∀ m1h < 2, ∀ m2h < 2,
      (PairDPKSplitData.listGet [] res (mu * 4 + m1h * 2 + m2h)).length = oMax + 1 ∧
      ∀ o ≤ oMax,
        PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] res (mu * 4 + m1h * 2 + m2h)) o =
          TMath is0 f43 mu m1h m2h v1 v2 o := by
  dsimp only
  unfold evalDs3Nat
  set z0 := List.replicate (oMax + 1) 0
  have hdims := pfOf_dims is0
  let slice0 (r0 : Nat) := PairDPLocalGrids.listGet [] (pfOf is0) r0
  let slice1 (t : Nat × Nat) := PairDPLocalGrids.listGet [] (slice0 t.1) t.2
  let slice2 (t : Nat × Nat × Nat) := PairDPLocalGrids.listGet [] (slice1 (t.1, t.2.1)) t.2.2
  let vecOf (m1h m2h : Nat) (q : List Nat × List Nat × List Nat × List Nat) :=
    match m1h, m2h with | 0, 0 => q.1 | 0, 1 => q.2.1 | 1, 0 => q.2.2.1 | _, _ => q.2.2.2
  let len4 (q : List Nat × List Nat × List Nat × List Nat) : Prop :=
    q.1.length = oMax + 1 ∧ q.2.1.length = oMax + 1 ∧ q.2.2.1.length = oMax + 1 ∧ q.2.2.2.length = oMax + 1
  -- Proof for fixed `mu < 8`
  have hmu : ∀ mu < 8,
      let b0 := (mu &&& 1) != 0
      let b1m := (mu &&& 2) != 0
      let b2m := (mu &&& 4) != 0
      let pfD0 := PairDPKSplitData.listGet [] (pfOf is0) (D0Of is0)
      let pfPairs0 := List.zip (pfOf is0) (pfOf is0).tail
      let lvl0 := if !b0 then [(pfD0, [pfD0], [])]
        else (List.zip (List.range (D0Of is0)) pfPairs0).map fun ⟨e0, (qLo, qHi)⟩ =>
          if e0 == 0 then (qLo, [qHi], []) else (qLo, [qHi], [qLo])
      let res4 := lvl0.foldl (fun acc0 ⟨p0, q0P, q0N⟩ =>
        let c0_0 := if b0 then 0 else 8 * NOf is0
        let c0_1 := if b1m then 0 else 4 * PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] (PairDPKSplitData.listGet [] p0 (D1Of is0)) (D2Of is0)) (D3Of is0)
        let runE2 (c0 : Nat) (p1 : List (List Nat)) (q1P q1N : List (List (List Nat)))
            (a1 : List Nat × List Nat × List Nat × List Nat) :=
          let c0Z := c0 == 0
          let c0p := if c0Z then [] else scalePows 1 c0 oMax
          if !b2m then
            let p2 := PairDPKSplitData.listGet [] p1 (D2Of is0)
            evalDs3StepN (D3Of is0) v1 v2 c0Z c0p p2 (q1P.map (fun q => PairDPKSplitData.listGet [] q (D2Of is0)))
              (q1N.map (fun q => PairDPKSplitData.listGet [] q (D2Of is0))) a1
          else
            evalDs3Nat.loop2 (D2Of is0) (D3Of is0) v1 v2 c0Z c0p 0 p1 q1P (q1P.map List.tail) q1N (q1N.map List.tail) a1
        if !b1m then
          let p1 := PairDPKSplitData.listGet [] p0 (D1Of is0)
          let q1P := q0P.map (fun q => PairDPKSplitData.listGet [] q (D1Of is0))
          let q1N := q0N.map (fun q => PairDPKSplitData.listGet [] q (D1Of is0))
          let c0_2 := if b2m then 0 else 2 * PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] p1 (D2Of is0)) (D3Of is0)
          runE2 (c0_0 + c0_1 + c0_2) p1 q1P q1N acc0
        else
          evalDs3Nat.loop1 (D1Of is0) (D2Of is0) (D3Of is0) b2m c0_0 c0_1 runE2 0 p0 q0P (q0P.map List.tail) q0N (q0N.map List.tail) acc0) (z0, z0, z0, z0)
      len4 res4 ∧
      ∀ m1h < 2, ∀ m2h < 2, ∀ o ≤ oMax,
        PairDPKSplitData.listGetN (vecOf m1h m2h res4) o = TMath is0 f43 mu m1h m2h v1 v2 o := by
    intro mu hmu
    set b0 := (mu &&& 1) != 0
    set b1m := (mu &&& 2) != 0
    set b2m := (mu &&& 4) != 0
    let runE2 (c0 : Nat) (p1 : List (List Nat)) (q1P q1N : List (List (List Nat)))
        (a1 : List Nat × List Nat × List Nat × List Nat) :=
      let c0Z := c0 == 0
      let c0p := if c0Z then [] else scalePows 1 c0 oMax
      if !b2m then
        let p2 := PairDPKSplitData.listGet [] p1 (D2Of is0)
        evalDs3StepN (D3Of is0) v1 v2 c0Z c0p p2 (q1P.map (fun q => PairDPKSplitData.listGet [] q (D2Of is0)))
          (q1N.map (fun q => PairDPKSplitData.listGet [] q (D2Of is0))) a1
      else
        evalDs3Nat.loop2 (D2Of is0) (D3Of is0) v1 v2 c0Z c0p 0 p1 q1P (q1P.map List.tail) q1N (q1N.map List.tail) a1
    -- Step A: `runE2` spec for fixed valid `(e0, e1)`!
    have hrunE2 (e0 e1 c0 : Nat)
        (he0 : if b0 then e0 < D0Of is0 else e0 = D0Of is0)
        (he1 : if b1m then e1 < D1Of is0 else e1 = D1Of is0)
        (a1 : List Nat × List Nat × List Nat × List Nat) (ha1 : len4 a1) :
        let ⟨p0c, n0c⟩ := q0Coords b0 e0 (D0Of is0)
        let ⟨p1c, n1c⟩ := q1Coords b1m e1 (D1Of is0) p0c n0c
        let r := runE2 c0 (slice1 (e0, e1)) (p1c.map slice1) (n1c.map slice1) a1
        len4 r ∧
        ∀ m1h < 2, ∀ m2h < 2, ∀ o ≤ oMax,
          PairDPKSplitData.listGetN (vecOf m1h m2h r) o =
            PairDPKSplitData.listGetN (vecOf m1h m2h a1) o +
            ∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
              if (b0 = true → max (cwCoordR w1 f40) (cwCoordR w2 f40) = e0) ∧
                 (b1m = true → max (cwCoordR w1 f41) (cwCoordR w2 f41) = e1) then
                let e2 := if b2m then max (cwCoordR w1 f42) (cwCoordR w2 f42) else D2Of is0
                (if (m2h &&& 1) != 0 then 0 else getGrid4 (pfOf is0) e0 e1 e2 (if (m1h &&& 1) != 0 then cwCoordR w1 f43 else D3Of is0)) ^ v1 *
                (if (m1h &&& 1) != 0 then 0 else getGrid4 (pfOf is0) e0 e1 e2 (if (m2h &&& 1) != 0 then cwCoordR w2 f43 else D3Of is0)) ^ v2 *
                c0 ^ o
              else 0 := by
      have he0_le : e0 ≤ D0Of is0 := by split_ifs at he0 <;> omega
      have he1_le : e1 ≤ D1Of is0 := by split_ifs at he1 <;> omega
      dsimp only; dsimp only [runE2]
      cases hb2 : b2m
      · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
        have hstep := evalDs3StepN_spec is0 b0 b1m false e0 e1 (D2Of is0) v1 v2 oMax c0 he0 he1 (by simp) a1 ha1
        have hmaps : ((q1Coords b1m e1 (D1Of is0) (q0Coords b0 e0 (D0Of is0)).1 (q0Coords b0 e0 (D0Of is0)).2).1.map slice1).map
            (fun q => PairDPKSplitData.listGet [] q (D2Of is0)) =
            (q2Coords false (D2Of is0) (D2Of is0) (q1Coords b1m e1 (D1Of is0) (q0Coords b0 e0 (D0Of is0)).1 (q0Coords b0 e0 (D0Of is0)).2).1
              (q1Coords b1m e1 (D1Of is0) (q0Coords b0 e0 (D0Of is0)).1 (q0Coords b0 e0 (D0Of is0)).2).2).1.map slice2 ∧
            ((q1Coords b1m e1 (D1Of is0) (q0Coords b0 e0 (D0Of is0)).1 (q0Coords b0 e0 (D0Of is0)).2).2.map slice1).map
            (fun q => PairDPKSplitData.listGet [] q (D2Of is0)) =
            (q2Coords false (D2Of is0) (D2Of is0) (q1Coords b1m e1 (D1Of is0) (q0Coords b0 e0 (D0Of is0)).1 (q0Coords b0 e0 (D0Of is0)).2).1
              (q1Coords b1m e1 (D1Of is0) (q0Coords b0 e0 (D0Of is0)).1 (q0Coords b0 e0 (D0Of is0)).2).2).2.map slice2 := by
          constructor <;> simp [q2Coords, List.map_map, Function.comp_def, slice2, splitListGet_eq]
        rw [hmaps.1, hmaps.2, show PairDPKSplitData.listGet [] (slice1 (e0, e1)) (D2Of is0) = slice2 (e0, e1, D2Of is0) by simp [slice2, splitListGet_eq]]
        refine ⟨hstep.1, fun m1h hm1 m2h hm2 o ho => ?_⟩
        have hs := hstep.2 m1h hm1 m2h hm2 o ho
        simp only [Bool.false_eq_true, IsEmpty.forall_iff, and_true] at hs
        exact hs
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        set p1c := (q1Coords b1m e1 (D1Of is0) (q0Coords b0 e0 (D0Of is0)).1 (q0Coords b0 e0 (D0Of is0)).2).1
        set n1c := (q1Coords b1m e1 (D1Of is0) (q0Coords b0 e0 (D0Of is0)).1 (q0Coords b0 e0 (D0Of is0)).2).2
        have hb1 := (q2Coords_bounds b0 b1m false e0 e1 (D2Of is0) (D0Of is0) (D1Of is0) (D2Of is0) he0 he1 (by simp)).2.1
        have hp1len : (slice1 (e0, e1)).length = D2Of is0 + 1 := hdims.2.2.1 e0 he0_le e1 he1_le
        have hloop2 : ∀ (rem : Nat) (hrem : rem ≤ D2Of is0) (a2 : List Nat × List Nat × List Nat × List Nat) (ha2 : len4 a2),
            let e2 := D2Of is0 - rem
            let r := evalDs3Nat.loop2 (D2Of is0) (D3Of is0) v1 v2 (c0 == 0) (if (c0 == 0) then [] else scalePows 1 c0 oMax)
              e2 ((slice1 (e0, e1)).drop e2)
              (p1c.map fun t => (slice1 t).drop e2) (p1c.map fun t => (slice1 t).drop (e2 + 1))
              (n1c.map fun t => (slice1 t).drop e2) (n1c.map fun t => (slice1 t).drop (e2 + 1)) a2
            len4 r ∧
            ∀ m1h < 2, ∀ m2h < 2, ∀ o ≤ oMax,
              PairDPKSplitData.listGetN (vecOf m1h m2h r) o =
                PairDPKSplitData.listGetN (vecOf m1h m2h a2) o +
                ∑ j ∈ Finset.range rem,
                  ∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
                    if (b0 = true → max (cwCoordR w1 f40) (cwCoordR w2 f40) = e0) ∧
                       (b1m = true → max (cwCoordR w1 f41) (cwCoordR w2 f41) = e1) ∧
                       max (cwCoordR w1 f42) (cwCoordR w2 f42) = e2 + j then
                      (if (m2h &&& 1) != 0 then 0 else getGrid4 (pfOf is0) e0 e1 (e2 + j) (if (m1h &&& 1) != 0 then cwCoordR w1 f43 else D3Of is0)) ^ v1 *
                      (if (m1h &&& 1) != 0 then 0 else getGrid4 (pfOf is0) e0 e1 (e2 + j) (if (m2h &&& 1) != 0 then cwCoordR w2 f43 else D3Of is0)) ^ v2 *
                      c0 ^ o
                    else 0 := by
          intro rem; induction rem with
          | zero =>
            intro _ a2 ha2
            dsimp only
            simp only [Nat.sub_zero, Finset.range_zero, Finset.sum_empty, Nat.add_zero]
            rw [drop_eq_cons_get [] (slice1 (e0, e1)) (k := D2Of is0) (by omega)]
            rw [evalDs3Nat.loop2]; dsimp only; rw [if_pos (by simp)]
            exact ⟨ha2, fun _ _ _ _ _ _ => rfl⟩
          | succ rem ih =>
            intro hrem a2 ha2
            dsimp only
            set e2 := D2Of is0 - (rem + 1)
            have he2_lt : e2 < D2Of is0 := by omega
            have he2_1 : e2 + 1 = D2Of is0 - rem := by omega
            have hstep_eq :
                evalDs3Nat.loop2 (D2Of is0) (D3Of is0) v1 v2 (c0 == 0) (if (c0 == 0) then [] else scalePows 1 c0 oMax)
                  e2 ((slice1 (e0, e1)).drop e2)
                  (p1c.map fun t => (slice1 t).drop e2) (p1c.map fun t => (slice1 t).drop (e2 + 1))
                  (n1c.map fun t => (slice1 t).drop e2) (n1c.map fun t => (slice1 t).drop (e2 + 1)) a2 =
                evalDs3Nat.loop2 (D2Of is0) (D3Of is0) v1 v2 (c0 == 0) (if (c0 == 0) then [] else scalePows 1 c0 oMax)
                  (e2 + 1) ((slice1 (e0, e1)).drop (e2 + 1))
                  (p1c.map fun t => (slice1 t).drop (e2 + 1)) (p1c.map fun t => (slice1 t).drop (e2 + 1 + 1))
                  (n1c.map fun t => (slice1 t).drop (e2 + 1)) (n1c.map fun t => (slice1 t).drop (e2 + 1 + 1))
                  (evalDs3StepN (D3Of is0) v1 v2 (c0 == 0) (if (c0 == 0) then [] else scalePows 1 c0 oMax)
                    (PairDPLocalGrids.listGet [] (slice1 (e0, e1)) e2)
                    ((q2Coords true e2 (D2Of is0) p1c n1c).1.map slice2)
                    ((q2Coords true e2 (D2Of is0) p1c n1c).2.map slice2) a2) := by
              rw [drop_eq_cons_get [] (slice1 (e0, e1)) (k := e2) (by omega), evalDs3Nat.loop2]
              rw [if_neg (by simp [beq_false_of_ne (by omega : e2 ≠ D2Of is0)])]
              dsimp only
              have hhd_map (hd : List (List Nat) → List Nat) (hhd : ∀ x xs, hd (x :: xs) = x)
                  (cs : List (Nat × Nat)) (hcs : ∀ t ∈ cs, t.1 ≤ D0Of is0 ∧ t.2 ≤ D1Of is0) (k : Nat) (hk : k ≤ D2Of is0) :
                  (cs.map fun t => (slice1 t).drop k).map hd = cs.map fun t => slice2 (t.1, t.2, k) := by
                rw [List.map_map]; refine List.map_congr_left fun t ht => ?_
                have hlen : (slice1 t).length = D2Of is0 + 1 := hdims.2.2.1 t.1 (hcs t ht).1 t.2 (hcs t ht).2
                dsimp only [Function.comp_def, slice2]
                rw [drop_eq_cons_get [] (slice1 t) (k := k) (by rw [hlen]; omega), hhd]
              have htail_map (cs : List (Nat × Nat)) (k : Nat) :
                  (cs.map fun t => (slice1 t).drop k).map List.tail = cs.map fun t => (slice1 t).drop (k + 1) := by
                rw [List.map_map]; refine List.map_congr_left fun t _ => drop_tail_eq_drop_succ _ k
              have hp_ok : ∀ t ∈ p1c, t.1 ≤ D0Of is0 ∧ t.2 ≤ D1Of is0 := fun t ht => hb1 t (List.mem_append_left _ ht)
              have hn_ok : ∀ t ∈ n1c, t.1 ≤ D0Of is0 ∧ t.2 ≤ D1Of is0 := fun t ht => hb1 t (List.mem_append_right _ ht)
              rw [hhd_map _ (fun _ _ => rfl) p1c hp_ok e2 (by omega), hhd_map _ (fun _ _ => rfl) p1c hp_ok (e2 + 1) (by omega),
                  hhd_map _ (fun _ _ => rfl) n1c hn_ok e2 (by omega), hhd_map _ (fun _ _ => rfl) n1c hn_ok (e2 + 1) (by omega),
                  htail_map p1c e2, htail_map p1c (e2 + 1), htail_map n1c e2, htail_map n1c (e2 + 1)]
              have hq2P_eq : (if (e2 == 0) = true then p1c.map fun t => slice2 (t.1, t.2, e2 + 1)
                  else (p1c.map fun t => slice2 (t.1, t.2, e2 + 1)) ++ (n1c.map fun t => slice2 (t.1, t.2, e2))) =
                  (q2Coords true e2 (D2Of is0) p1c n1c).1.map slice2 := by
                unfold q2Coords; by_cases hz : e2 = 0 <;> simp [hz, List.map_map, Function.comp_def]
              have hq2N_eq : (if (e2 == 0) = true then n1c.map fun t => slice2 (t.1, t.2, e2 + 1)
                  else (n1c.map fun t => slice2 (t.1, t.2, e2 + 1)) ++ (p1c.map fun t => slice2 (t.1, t.2, e2))) =
                  (q2Coords true e2 (D2Of is0) p1c n1c).2.map slice2 := by
                unfold q2Coords; by_cases hz : e2 = 0 <;> simp [hz, List.map_map, Function.comp_def]
              rw [hq2P_eq, hq2N_eq]
            rw [hstep_eq]
            have hstep :
                let r := evalDs3StepN (D3Of is0) v1 v2 (c0 == 0) (if (c0 == 0) then [] else scalePows 1 c0 oMax)
                  (PairDPLocalGrids.listGet [] (slice1 (e0, e1)) e2)
                  ((q2Coords true e2 (D2Of is0) p1c n1c).1.map slice2)
                  ((q2Coords true e2 (D2Of is0) p1c n1c).2.map slice2) a2
                len4 r ∧
                ∀ m1h < 2, ∀ m2h < 2, ∀ o ≤ oMax,
                  PairDPKSplitData.listGetN (vecOf m1h m2h r) o =
                    PairDPKSplitData.listGetN (vecOf m1h m2h a2) o +
                    ∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
                      if (b0 = true → max (cwCoordR w1 f40) (cwCoordR w2 f40) = e0) ∧
                         (b1m = true → max (cwCoordR w1 f41) (cwCoordR w2 f41) = e1) ∧
                         (true = true → max (cwCoordR w1 f42) (cwCoordR w2 f42) = e2) then
                        (if (m2h &&& 1) != 0 then 0 else getGrid4 (pfOf is0) e0 e1 e2 (if (m1h &&& 1) != 0 then cwCoordR w1 f43 else D3Of is0)) ^ v1 *
                        (if (m1h &&& 1) != 0 then 0 else getGrid4 (pfOf is0) e0 e1 e2 (if (m2h &&& 1) != 0 then cwCoordR w2 f43 else D3Of is0)) ^ v2 *
                        c0 ^ o
                      else 0 :=
              evalDs3StepN_spec is0 b0 b1m true e0 e1 e2 v1 v2 oMax c0 he0 he1 (by simp [he2_lt]) a2 ha2
            have hih := ih (by omega) _ hstep.1
            rw [← he2_1] at hih
            refine ⟨hih.1, fun m1h hm1 m2h hm2 o ho => ?_⟩
            rw [hih.2 m1h hm1 m2h hm2 o ho, hstep.2 m1h hm1 m2h hm2 o ho, Finset.sum_range_succ']
            have hcon : ∑ j ∈ Finset.range rem, ∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
                (if (b0 = true → max (cwCoordR w1 f40) (cwCoordR w2 f40) = e0) ∧
                    (b1m = true → max (cwCoordR w1 f41) (cwCoordR w2 f41) = e1) ∧
                    max (cwCoordR w1 f42) (cwCoordR w2 f42) = e2 + (j + 1) then
                  (if (m2h &&& 1) != 0 then 0 else getGrid4 (pfOf is0) e0 e1 (e2 + (j + 1)) (if (m1h &&& 1) != 0 then cwCoordR w1 f43 else D3Of is0)) ^ v1 *
                  (if (m1h &&& 1) != 0 then 0 else getGrid4 (pfOf is0) e0 e1 (e2 + (j + 1)) (if (m2h &&& 1) != 0 then cwCoordR w2 f43 else D3Of is0)) ^ v2 * c0 ^ o
                else 0) =
                ∑ j ∈ Finset.range rem, ∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
                (if (b0 = true → max (cwCoordR w1 f40) (cwCoordR w2 f40) = e0) ∧
                    (b1m = true → max (cwCoordR w1 f41) (cwCoordR w2 f41) = e1) ∧
                    max (cwCoordR w1 f42) (cwCoordR w2 f42) = e2 + 1 + j then
                  (if (m2h &&& 1) != 0 then 0 else getGrid4 (pfOf is0) e0 e1 (e2 + 1 + j) (if (m1h &&& 1) != 0 then cwCoordR w1 f43 else D3Of is0)) ^ v1 *
                  (if (m1h &&& 1) != 0 then 0 else getGrid4 (pfOf is0) e0 e1 (e2 + 1 + j) (if (m2h &&& 1) != 0 then cwCoordR w2 f43 else D3Of is0)) ^ v2 * c0 ^ o
                else 0) :=
              Finset.sum_congr rfl fun j _ => by simp only [show e2 + (j + 1) = e2 + 1 + j by omega]
            rw [hcon]; simp only [Nat.add_zero, forall_const]; omega
        have h0 := hloop2 (D2Of is0) le_rfl a1 ha1
        dsimp only at h0
        have hm1 (cs : List (Nat × Nat)) : cs.map (fun t => (slice1 t).drop 1) = (cs.map slice1).map List.tail := by
          rw [List.map_map]; refine List.map_congr_left fun t _ => by simp only [Function.comp_def]; cases slice1 t <;> rfl
        have h01 := h0.1
        rw [show D2Of is0 - D2Of is0 = 0 from Nat.sub_self _, List.drop_zero, Nat.zero_add,
            show (p1c.map fun t => (slice1 t).drop 0) = p1c.map slice1 by rfl,
            show (n1c.map fun t => (slice1 t).drop 0) = n1c.map slice1 by rfl,
            hm1 p1c, hm1 n1c] at h01
        refine ⟨h01, fun m1h hm1' m2h hm2' o ho => ?_⟩
        have h02 := h0.2 m1h hm1' m2h hm2' o ho
        rw [show D2Of is0 - D2Of is0 = 0 from Nat.sub_self _, List.drop_zero, Nat.zero_add,
            show (p1c.map fun t => (slice1 t).drop 0) = p1c.map slice1 by rfl,
            show (n1c.map fun t => (slice1 t).drop 0) = n1c.map slice1 by rfl,
            hm1 p1c, hm1 n1c] at h02
        simp only [Nat.zero_add] at h02
        rw [if_neg (by simp : ¬ (!true) = true), h02]; congr 1
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w1 _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w2 _ => ?_
        have hlt2 : max (cwCoordR w1 f42) (cwCoordR w2 f42) < D2Of is0 :=
          max_lt (cwCoordR_lt is0 w1).2.2.1 (cwCoordR_lt is0 w2).2.2.1
        rw [Finset.sum_eq_single (max (cwCoordR w1 f42) (cwCoordR w2 f42))]
        · simp
        · intro b _ hne; exact if_neg (fun h => hne h.2.2.symm)
        · intro hmem; exact absurd (Finset.mem_range.mpr hlt2) hmem
    -- Step B: fixed `e0` body (`!b1m` or `loop1`)!
    let stepE0 (e0 : Nat) (acc0 : List Nat × List Nat × List Nat × List Nat) :=
      let p0 := slice0 e0
      let ⟨p0c, n0c⟩ := q0Coords b0 e0 (D0Of is0)
      let q0P := p0c.map slice0
      let q0N := n0c.map slice0
      let c0_0 := if b0 then 0 else 8 * NOf is0
      let c0_1 := if b1m then 0 else 4 * PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] (PairDPKSplitData.listGet [] p0 (D1Of is0)) (D2Of is0)) (D3Of is0)
      if !b1m then
        let p1 := PairDPKSplitData.listGet [] p0 (D1Of is0)
        let q1P := q0P.map (fun q => PairDPKSplitData.listGet [] q (D1Of is0))
        let q1N := q0N.map (fun q => PairDPKSplitData.listGet [] q (D1Of is0))
        let c0_2 := if b2m then 0 else 2 * PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] p1 (D2Of is0)) (D3Of is0)
        runE2 (c0_0 + c0_1 + c0_2) p1 q1P q1N acc0
      else
        evalDs3Nat.loop1 (D1Of is0) (D2Of is0) (D3Of is0) b2m c0_0 c0_1 runE2 0 p0 q0P (q0P.map List.tail) q0N (q0N.map List.tail) acc0
    have hstepE0 (e0 : Nat) (he0 : if b0 then e0 < D0Of is0 else e0 = D0Of is0)
        (acc0 : List Nat × List Nat × List Nat × List Nat) (hacc0 : len4 acc0) :
        let r := stepE0 e0 acc0
        len4 r ∧
        ∀ m1h < 2, ∀ m2h < 2, ∀ o ≤ oMax,
          PairDPKSplitData.listGetN (vecOf m1h m2h r) o =
            PairDPKSplitData.listGetN (vecOf m1h m2h acc0) o +
            ∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
              if (b0 = true → max (cwCoordR w1 f40) (cwCoordR w2 f40) = e0) then
                let e1 := if b1m then max (cwCoordR w1 f41) (cwCoordR w2 f41) else D1Of is0
                let e2 := if b2m then max (cwCoordR w1 f42) (cwCoordR w2 f42) else D2Of is0
                let c0 := (if b0 then 0 else 8 * NOf is0) +
                          (if b1m then 0 else 4 * getGrid4 (pfOf is0) e0 (D1Of is0) (D2Of is0) (D3Of is0)) +
                          (if b2m then 0 else 2 * getGrid4 (pfOf is0) e0 e1 (D2Of is0) (D3Of is0))
                (if (m2h &&& 1) != 0 then 0 else getGrid4 (pfOf is0) e0 e1 e2 (if (m1h &&& 1) != 0 then cwCoordR w1 f43 else D3Of is0)) ^ v1 *
                (if (m1h &&& 1) != 0 then 0 else getGrid4 (pfOf is0) e0 e1 e2 (if (m2h &&& 1) != 0 then cwCoordR w2 f43 else D3Of is0)) ^ v2 *
                c0 ^ o
              else 0 := by
      have he0_le : e0 ≤ D0Of is0 := by split_ifs at he0 <;> omega
      dsimp only; dsimp only [stepE0]
      have hc0_1_eq : PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] (PairDPKSplitData.listGet [] (slice0 e0) (D1Of is0)) (D2Of is0)) (D3Of is0) =
          getGrid4 (pfOf is0) e0 (D1Of is0) (D2Of is0) (D3Of is0) := by
        simp only [slice0, getGrid4, getGrid3, splitListGet_eq, splitListGetN_eq]
      cases hb1 : b1m
      · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, hc0_1_eq]
        have hp1_eq : PairDPKSplitData.listGet [] (slice0 e0) (D1Of is0) = slice1 (e0, D1Of is0) := by
          simp [slice1, splitListGet_eq]
        have hmaps : ((q0Coords b0 e0 (D0Of is0)).1.map slice0).map (fun q => PairDPKSplitData.listGet [] q (D1Of is0)) =
            (q1Coords false (D1Of is0) (D1Of is0) (q0Coords b0 e0 (D0Of is0)).1 (q0Coords b0 e0 (D0Of is0)).2).1.map slice1 ∧
            ((q0Coords b0 e0 (D0Of is0)).2.map slice0).map (fun q => PairDPKSplitData.listGet [] q (D1Of is0)) =
            (q1Coords false (D1Of is0) (D1Of is0) (q0Coords b0 e0 (D0Of is0)).1 (q0Coords b0 e0 (D0Of is0)).2).2.map slice1 := by
          constructor <;> simp [q1Coords, List.map_map, Function.comp_def, slice1, splitListGet_eq]
        rw [hp1_eq, hmaps.1, hmaps.2]
        have hc0_2_eq : PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] (slice1 (e0, D1Of is0)) (D2Of is0)) (D3Of is0) =
            getGrid4 (pfOf is0) e0 (D1Of is0) (D2Of is0) (D3Of is0) := by
          simp only [slice1, slice0, getGrid4, getGrid3, splitListGet_eq, splitListGetN_eq]
        rw [hc0_2_eq]
        have hr := hrunE2 e0 (D1Of is0)
          ((if b0 then 0 else 8 * NOf is0) + 4 * getGrid4 (pfOf is0) e0 (D1Of is0) (D2Of is0) (D3Of is0) +
           (if b2m then 0 else 2 * getGrid4 (pfOf is0) e0 (D1Of is0) (D2Of is0) (D3Of is0)))
          he0 (by simp [hb1]) acc0 hacc0
        simp only [hb1] at hr
        exact ⟨hr.1, fun m1h hm1 m2h hm2 o ho => by simpa [hb1] using hr.2 m1h hm1 m2h hm2 o ho⟩
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        set p0c := (q0Coords b0 e0 (D0Of is0)).1
        set n0c := (q0Coords b0 e0 (D0Of is0)).2
        have hb0 := (q2Coords_bounds b0 false false e0 (D1Of is0) (D2Of is0) (D0Of is0) (D1Of is0) (D2Of is0) he0 (by simp) (by simp)).1
        have hp0len : (slice0 e0).length = D1Of is0 + 1 := hdims.2.1 e0 he0_le
        have hloop1 : ∀ (rem : Nat) (hrem : rem ≤ D1Of is0) (a1 : List Nat × List Nat × List Nat × List Nat) (ha1 : len4 a1),
            let e1 := D1Of is0 - rem
            let r := evalDs3Nat.loop1 (D1Of is0) (D2Of is0) (D3Of is0) b2m (if b0 then 0 else 8 * NOf is0) 0 runE2
              e1 ((slice0 e0).drop e1)
              (p0c.map fun r0 => (slice0 r0).drop e1) (p0c.map fun r0 => (slice0 r0).drop (e1 + 1))
              (n0c.map fun r0 => (slice0 r0).drop e1) (n0c.map fun r0 => (slice0 r0).drop (e1 + 1)) a1
            len4 r ∧
            ∀ m1h < 2, ∀ m2h < 2, ∀ o ≤ oMax,
              PairDPKSplitData.listGetN (vecOf m1h m2h r) o =
                PairDPKSplitData.listGetN (vecOf m1h m2h a1) o +
                ∑ j ∈ Finset.range rem,
                  ∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
                    if (b0 = true → max (cwCoordR w1 f40) (cwCoordR w2 f40) = e0) ∧
                       max (cwCoordR w1 f41) (cwCoordR w2 f41) = e1 + j then
                      let e2 := if b2m then max (cwCoordR w1 f42) (cwCoordR w2 f42) else D2Of is0
                      let c0 := (if b0 then 0 else 8 * NOf is0) + 0 +
                                (if b2m then 0 else 2 * getGrid4 (pfOf is0) e0 (e1 + j) (D2Of is0) (D3Of is0))
                      (if (m2h &&& 1) != 0 then 0 else getGrid4 (pfOf is0) e0 (e1 + j) e2 (if (m1h &&& 1) != 0 then cwCoordR w1 f43 else D3Of is0)) ^ v1 *
                      (if (m1h &&& 1) != 0 then 0 else getGrid4 (pfOf is0) e0 (e1 + j) e2 (if (m2h &&& 1) != 0 then cwCoordR w2 f43 else D3Of is0)) ^ v2 *
                      c0 ^ o
                    else 0 := by
          intro rem; induction rem with
          | zero =>
            intro _ a1 ha1
            dsimp only
            simp only [Nat.sub_zero, Finset.range_zero, Finset.sum_empty, Nat.add_zero]
            rw [drop_eq_cons_get [] (slice0 e0) (k := D1Of is0) (by omega)]
            rw [evalDs3Nat.loop1]; dsimp only; rw [if_pos (by simp)]
            exact ⟨ha1, fun _ _ _ _ _ _ => rfl⟩
          | succ rem ih =>
            intro hrem a1 ha1
            dsimp only
            set e1 := D1Of is0 - (rem + 1)
            have he1_lt : e1 < D1Of is0 := by omega
            have he1_1 : e1 + 1 = D1Of is0 - rem := by omega
            have hhd_map (hd : List (List (List Nat)) → List (List Nat)) (hhd : ∀ x xs, hd (x :: xs) = x)
                (cs : List Nat) (hcs : ∀ r0 ∈ cs, r0 ≤ D0Of is0) (k : Nat) (hk : k ≤ D1Of is0) :
                (cs.map fun r0 => (slice0 r0).drop k).map hd = cs.map fun r0 => slice1 (r0, k) := by
              rw [List.map_map]; refine List.map_congr_left fun r0 hr0 => ?_
              have hlen : (slice0 r0).length = D1Of is0 + 1 := hdims.2.1 r0 (hcs r0 hr0)
              dsimp only [Function.comp_def, slice1]
              rw [drop_eq_cons_get [] (slice0 r0) (k := k) (by rw [hlen]; omega), hhd]
            have htail_map (cs : List Nat) (k : Nat) :
                (cs.map fun r0 => (slice0 r0).drop k).map List.tail = cs.map fun r0 => (slice0 r0).drop (k + 1) := by
              rw [List.map_map]; refine List.map_congr_left fun r0 _ => drop_tail_eq_drop_succ _ k
            have hp_ok : ∀ r0 ∈ p0c, r0 ≤ D0Of is0 := fun r0 hr => hb0 r0 (List.mem_append_left _ hr)
            have hn_ok : ∀ r0 ∈ n0c, r0 ≤ D0Of is0 := fun r0 hr => hb0 r0 (List.mem_append_right _ hr)
            have hq1P_eq : (if (e1 == 0) = true then p0c.map fun r0 => slice1 (r0, e1 + 1)
                else (p0c.map fun r0 => slice1 (r0, e1 + 1)) ++ (n0c.map fun r0 => slice1 (r0, e1))) =
                (q1Coords true e1 (D1Of is0) p0c n0c).1.map slice1 := by
              unfold q1Coords; by_cases hz : e1 = 0 <;> simp [hz, List.map_map, Function.comp_def]
            have hq1N_eq : (if (e1 == 0) = true then n0c.map fun r0 => slice1 (r0, e1 + 1)
                else (n0c.map fun r0 => slice1 (r0, e1 + 1)) ++ (p0c.map fun r0 => slice1 (r0, e1))) =
                (q1Coords true e1 (D1Of is0) p0c n0c).2.map slice1 := by
              unfold q1Coords; by_cases hz : e1 = 0 <;> simp [hz, List.map_map, Function.comp_def]
            have hc0_2_eq : PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] (slice1 (e0, e1)) (D2Of is0)) (D3Of is0) =
                getGrid4 (pfOf is0) e0 e1 (D2Of is0) (D3Of is0) := by
              simp only [slice1, slice0, getGrid4, getGrid3, splitListGet_eq, splitListGetN_eq]
            have hloop1_eq : evalDs3Nat.loop1 (D1Of is0) (D2Of is0) (D3Of is0) b2m
                (if b0 = true then 0 else 8 * NOf is0) 0 runE2 e1
                ((slice0 e0).drop e1)
                (p0c.map fun r0 => (slice0 r0).drop e1)
                (p0c.map fun r0 => (slice0 r0).drop (e1 + 1))
                (n0c.map fun r0 => (slice0 r0).drop e1)
                (n0c.map fun r0 => (slice0 r0).drop (e1 + 1)) a1 =
                evalDs3Nat.loop1 (D1Of is0) (D2Of is0) (D3Of is0) b2m
                  (if b0 = true then 0 else 8 * NOf is0) 0 runE2 (e1 + 1)
                  ((slice0 e0).drop (e1 + 1))
                  (p0c.map fun r0 => (slice0 r0).drop (e1 + 1))
                  (p0c.map fun r0 => (slice0 r0).drop (e1 + 1 + 1))
                  (n0c.map fun r0 => (slice0 r0).drop (e1 + 1))
                  (n0c.map fun r0 => (slice0 r0).drop (e1 + 1 + 1))
                  (runE2 ((if b0 then 0 else 8 * NOf is0) + 0 + (if b2m then 0 else 2 * getGrid4 (pfOf is0) e0 e1 (D2Of is0) (D3Of is0)))
                    (slice1 (e0, e1))
                    ((q1Coords true e1 (D1Of is0) p0c n0c).1.map slice1)
                    ((q1Coords true e1 (D1Of is0) p0c n0c).2.map slice1) a1) := by
              rw [drop_eq_cons_get [] (slice0 e0) (k := e1) (by omega), evalDs3Nat.loop1]
              rw [if_neg (by simp [beq_false_of_ne (by omega : e1 ≠ D1Of is0)])]
              dsimp only
              rw [hhd_map _ (fun _ _ => rfl) p0c hp_ok e1 (by omega), hhd_map _ (fun _ _ => rfl) p0c hp_ok (e1 + 1) (by omega),
                  hhd_map _ (fun _ _ => rfl) n0c hn_ok e1 (by omega), hhd_map _ (fun _ _ => rfl) n0c hn_ok (e1 + 1) (by omega),
                  htail_map p0c e1, htail_map p0c (e1 + 1), htail_map n0c e1, htail_map n0c (e1 + 1)]
              rw [hq1P_eq, hq1N_eq]
              change evalDs3Nat.loop1 _ _ _ _ _ _ _ _ _ _ _ _ _ (runE2 ((if b0 then 0 else 8 * NOf is0) + 0 +
                (if b2m then 0 else 2 * PairDPKSplitData.listGetN (PairDPKSplitData.listGet [] (slice1 (e0, e1)) (D2Of is0)) (D3Of is0)))
                (slice1 (e0, e1)) _ _ a1) = _
              rw [hc0_2_eq]
            rw [hloop1_eq]
            have hstep := hrunE2 e0 e1 ((if b0 then 0 else 8 * NOf is0) + 0 + (if b2m then 0 else 2 * getGrid4 (pfOf is0) e0 e1 (D2Of is0) (D3Of is0))) he0 (by simp [hb1, he1_lt]) a1 ha1
            simp only [hb1] at hstep
            have hih := ih (by omega) _ hstep.1
            rw [← he1_1] at hih
            refine ⟨hih.1, fun m1h hm1 m2h hm2 o ho => ?_⟩
            have hstep2 := hstep.2 m1h hm1 m2h hm2 o ho
            rw [hb1] at hstep2
            rw [hih.2 m1h hm1 m2h hm2 o ho, hstep2, Finset.sum_range_succ']
            have hcon : ∑ j ∈ Finset.range rem, ∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
                (if (b0 = true → max (cwCoordR w1 f40) (cwCoordR w2 f40) = e0) ∧
                    max (cwCoordR w1 f41) (cwCoordR w2 f41) = e1 + (j + 1) then
                  let e2 := if b2m then max (cwCoordR w1 f42) (cwCoordR w2 f42) else D2Of is0
                  let c0 := (if b0 then 0 else 8 * NOf is0) + 0 + (if b2m then 0 else 2 * getGrid4 (pfOf is0) e0 (e1 + (j + 1)) (D2Of is0) (D3Of is0))
                  (if (m2h &&& 1) != 0 then 0 else getGrid4 (pfOf is0) e0 (e1 + (j + 1)) e2 (if (m1h &&& 1) != 0 then cwCoordR w1 f43 else D3Of is0)) ^ v1 *
                  (if (m1h &&& 1) != 0 then 0 else getGrid4 (pfOf is0) e0 (e1 + (j + 1)) e2 (if (m2h &&& 1) != 0 then cwCoordR w2 f43 else D3Of is0)) ^ v2 * c0 ^ o
                else 0) =
                ∑ j ∈ Finset.range rem, ∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
                (if (b0 = true → max (cwCoordR w1 f40) (cwCoordR w2 f40) = e0) ∧
                    max (cwCoordR w1 f41) (cwCoordR w2 f41) = e1 + 1 + j then
                  let e2 := if b2m then max (cwCoordR w1 f42) (cwCoordR w2 f42) else D2Of is0
                  let c0 := (if b0 then 0 else 8 * NOf is0) + 0 + (if b2m then 0 else 2 * getGrid4 (pfOf is0) e0 (e1 + 1 + j) (D2Of is0) (D3Of is0))
                  (if (m2h &&& 1) != 0 then 0 else getGrid4 (pfOf is0) e0 (e1 + 1 + j) e2 (if (m1h &&& 1) != 0 then cwCoordR w1 f43 else D3Of is0)) ^ v1 *
                  (if (m1h &&& 1) != 0 then 0 else getGrid4 (pfOf is0) e0 (e1 + 1 + j) e2 (if (m2h &&& 1) != 0 then cwCoordR w2 f43 else D3Of is0)) ^ v2 * c0 ^ o
                else 0) :=
              Finset.sum_congr rfl fun j _ => by simp only [show e1 + (j + 1) = e1 + 1 + j by omega]
            rw [hcon]; simp only [Nat.add_zero, forall_const]; omega
        have h0 := hloop1 (D1Of is0) le_rfl acc0 hacc0
        dsimp only at h0
        have hm1 (cs : List Nat) : cs.map (fun r0 => (slice0 r0).drop 1) = (cs.map slice0).map List.tail := by
          rw [List.map_map]; refine List.map_congr_left fun r0 _ => by simp only [Function.comp_def]; cases slice0 r0 <;> rfl
        have h01 := h0.1
        rw [show D1Of is0 - D1Of is0 = 0 from Nat.sub_self _, List.drop_zero, Nat.zero_add,
            show (p0c.map fun r0 => (slice0 r0).drop 0) = p0c.map slice0 by rfl,
            show (n0c.map fun r0 => (slice0 r0).drop 0) = n0c.map slice0 by rfl,
            hm1 p0c, hm1 n0c] at h01
        refine ⟨h01, fun m1h hm1' m2h hm2' o ho => ?_⟩
        have h02 := h0.2 m1h hm1' m2h hm2' o ho
        rw [show D1Of is0 - D1Of is0 = 0 from Nat.sub_self _, List.drop_zero, Nat.zero_add,
            show (p0c.map fun r0 => (slice0 r0).drop 0) = p0c.map slice0 by rfl,
            show (n0c.map fun r0 => (slice0 r0).drop 0) = n0c.map slice0 by rfl,
            hm1 p0c, hm1 n0c] at h02
        simp only [Nat.zero_add] at h02
        rw [if_neg (by simp : ¬ (!true) = true), if_pos (rfl : true = true), h02]; congr 1
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w1 _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w2 _ => ?_
        have hlt1 : max (cwCoordR w1 f41) (cwCoordR w2 f41) < D1Of is0 :=
          max_lt (cwCoordR_lt is0 w1).2.1 (cwCoordR_lt is0 w2).2.1
        rw [Finset.sum_eq_single (max (cwCoordR w1 f41) (cwCoordR w2 f41))]
        · simp
        · intro b _ hne; exact if_neg (fun h => hne h.2.symm)
        · intro hmem; exact absurd (Finset.mem_range.mpr hlt1) hmem
    -- Step C: `lvl0` fold!
    have hinitL : len4 (z0, z0, z0, z0) := ⟨List.length_replicate, List.length_replicate, List.length_replicate, List.length_replicate⟩
    have hlvl0_eq : (if !b0 then [(PairDPKSplitData.listGet [] (pfOf is0) (D0Of is0),
            [PairDPKSplitData.listGet [] (pfOf is0) (D0Of is0)], [])]
          else (List.zip (List.range (D0Of is0)) (List.zip (pfOf is0) (pfOf is0).tail)).map fun ⟨e0, (qLo, qHi)⟩ =>
            if e0 == 0 then (qLo, [qHi], []) else (qLo, [qHi], [qLo])) =
        (if !b0 then [D0Of is0] else List.range (D0Of is0)).map fun e0 =>
          (slice0 e0, (q0Coords b0 e0 (D0Of is0)).1.map slice0, (q0Coords b0 e0 (D0Of is0)).2.map slice0) := by
      cases hb0 : b0
      · simp [q0Coords, slice0, splitListGet_eq]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hlenL : ((List.zip (List.range (D0Of is0)) (List.zip (pfOf is0) (pfOf is0).tail)).map fun ⟨e0, (qLo, qHi)⟩ =>
            if e0 == 0 then (qLo, [qHi], []) else (qLo, [qHi], [qLo])).length = D0Of is0 := by
          simp [hdims.1]
        have hlenR : ((List.range (D0Of is0)).map fun e0 =>
            (slice0 e0, (q0Coords true e0 (D0Of is0)).1.map slice0, (q0Coords true e0 (D0Of is0)).2.map slice0)).length = D0Of is0 := by
          simp
        apply List.ext_getElem (hlenL.trans hlenR.symm)
        intro i hi1 hi2
        have hi : i < D0Of is0 := by omega
        have hget : ∀ {α : Type} (xs : List α) (d : α) (k : Nat) (hk : k < xs.length), xs[k]'hk = PairDPLocalGrids.listGet d xs k := by
          intro α xs d; induction xs with
          | nil => intro k hk; simp at hk
          | cons a as ih => intro k hk; cases k with | zero => rfl | succ k' => exact ih k' (Nat.lt_of_succ_lt_succ hk)
        have hpf_i : (pfOf is0)[i]'(by omega) = slice0 i := hget _ [] i (by omega)
        have hpf_t : (pfOf is0).tail[i]'(by simp [hdims.1]; omega) = slice0 (i + 1) := by
          have htail_get : ∀ {α : Type} (xs : List α) (k : Nat) (hk : k + 1 < xs.length),
              xs.tail[k]'(by cases xs with | nil => simp at hk | cons a as => simp at hk ⊢; omega) = xs[k + 1]'hk := by
            intro α xs; cases xs with | nil => intro k hk; simp at hk | cons a as => intro k hk; rfl
          rw [htail_get (pfOf is0) i (by omega)]
          exact hget _ [] (i + 1) (by omega)
        simp only [List.getElem_map, List.getElem_zip, List.getElem_range, hpf_i, hpf_t, q0Coords,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hiz : i = 0 <;> simp [hiz]
    dsimp only
    rw [hlvl0_eq, List.foldl_map]
    change
      len4 ((if !b0 then [D0Of is0] else List.range (D0Of is0)).foldl (fun a e0 => stepE0 e0 a) (z0, z0, z0, z0)) ∧
      ∀ m1h < 2, ∀ m2h < 2, ∀ o ≤ oMax,
        PairDPKSplitData.listGetN (vecOf m1h m2h ((if !b0 then [D0Of is0] else List.range (D0Of is0)).foldl
          (fun a e0 => stepE0 e0 a) (z0, z0, z0, z0))) o = TMath is0 f43 mu m1h m2h v1 v2 o
    cases hb0 : b0
    · have h := hstepE0 (D0Of is0) (by simp [hb0]) (z0, z0, z0, z0) hinitL
      rw [if_pos (by simp : (!false) = true), List.foldl_cons, List.foldl_nil]
      refine ⟨h.1, fun m1h hm1 m2h hm2 o ho => ?_⟩
      have hr := h.2 m1h hm1 m2h hm2 o ho
      have hz : PairDPKSplitData.listGetN (vecOf m1h m2h (z0, z0, z0, z0)) o = 0 := by
        interval_cases m1h <;> interval_cases m2h <;>
          simp [vecOf, z0, splitListGetN_eq, listGetN_replicate 0 (oMax + 1) (i := o) (by omega)]
      rw [hr, hz, Nat.zero_add]; unfold TMath; dsimp only
      refine Finset.sum_congr rfl fun w1 _ => Finset.sum_congr rfl fun w2 _ => ?_
      rw [cVSide_ds3_eq, cVSide_ds3_eq, dOSide_ds3_eq_zero, dOSide_ds3_eq_zero, c0Shared_ds3_eq]
      simp [b0, b1m, b2m] at hb0 ⊢; simp [hb0]
    · have hfold_n : ∀ (n : Nat) (hn : n ≤ D0Of is0),
          let r := (List.range n).foldl (fun a e0 => stepE0 e0 a) (z0, z0, z0, z0)
          len4 r ∧
          ∀ m1h < 2, ∀ m2h < 2, ∀ o ≤ oMax,
            PairDPKSplitData.listGetN (vecOf m1h m2h r) o =
              ∑ w1 : RankOf is0, ∑ w2 : RankOf is0,
                if max (cwCoordR w1 f40) (cwCoordR w2 f40) < n then
                  let e0 := max (cwCoordR w1 f40) (cwCoordR w2 f40)
                  let e1 := if b1m then max (cwCoordR w1 f41) (cwCoordR w2 f41) else D1Of is0
                  let e2 := if b2m then max (cwCoordR w1 f42) (cwCoordR w2 f42) else D2Of is0
                  let c0 := 0 + (if b1m then 0 else 4 * getGrid4 (pfOf is0) e0 (D1Of is0) (D2Of is0) (D3Of is0)) +
                                (if b2m then 0 else 2 * getGrid4 (pfOf is0) e0 e1 (D2Of is0) (D3Of is0))
                  (if (m2h &&& 1) != 0 then 0 else getGrid4 (pfOf is0) e0 e1 e2 (if (m1h &&& 1) != 0 then cwCoordR w1 f43 else D3Of is0)) ^ v1 *
                  (if (m1h &&& 1) != 0 then 0 else getGrid4 (pfOf is0) e0 e1 e2 (if (m2h &&& 1) != 0 then cwCoordR w2 f43 else D3Of is0)) ^ v2 *
                  c0 ^ o
                else 0 := by
        intro n; induction n with
        | zero =>
          intro _; dsimp only; rw [List.range_zero, List.foldl_nil]
          refine ⟨hinitL, fun m1h hm1 m2h hm2 o ho => ?_⟩
          interval_cases m1h <;> interval_cases m2h <;>
            simp [vecOf, z0, splitListGetN_eq, listGetN_replicate 0 (oMax + 1) (i := o) (by omega)]
        | succ n ih =>
          intro hn
          dsimp only
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hih := ih (by omega)
          have hst := hstepE0 n (by simp [hb0]; omega) _ hih.1
          refine ⟨hst.1, fun m1h hm1 m2h hm2 o ho => ?_⟩
          rw [hst.2 m1h hm1 m2h hm2 o ho, hih.2 m1h hm1 m2h hm2 o ho, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w1 _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w2 _ => ?_
          have hiff : (b0 = true → max (cwCoordR w1 f40) (cwCoordR w2 f40) = n) ↔
              max (cwCoordR w1 f40) (cwCoordR w2 f40) = n := by simp [hb0]
          simp only [hiff]
          by_cases h1 : max (cwCoordR w1 f40) (cwCoordR w2 f40) < n
          · have h2 : ¬ max (cwCoordR w1 f40) (cwCoordR w2 f40) = n := by omega
            have h3 : max (cwCoordR w1 f40) (cwCoordR w2 f40) < n + 1 := by omega
            rw [if_pos h3, if_pos h1, if_neg h2, Nat.add_zero]
          · by_cases h2 : max (cwCoordR w1 f40) (cwCoordR w2 f40) = n
            · have h3 : max (cwCoordR w1 f40) (cwCoordR w2 f40) < n + 1 := by omega
              rw [if_pos h3, if_neg h1, if_pos h2, Nat.zero_add]; simp only [hb0, h2, ↓reduceIte]
            · have h3 : ¬ max (cwCoordR w1 f40) (cwCoordR w2 f40) < n + 1 := by omega
              rw [if_neg h3, if_neg h1, if_neg h2]
      have hfin := hfold_n (D0Of is0) le_rfl
      rw [if_neg (by simp : ¬ (!true) = true)]
      refine ⟨hfin.1, fun m1h hm1 m2h hm2 o ho => ?_⟩
      rw [hfin.2 m1h hm1 m2h hm2 o ho]; unfold TMath; dsimp only
      refine Finset.sum_congr rfl fun w1 _ => Finset.sum_congr rfl fun w2 _ => ?_
      have hlt0 : max (cwCoordR w1 f40) (cwCoordR w2 f40) < D0Of is0 :=
        max_lt (cwCoordR_lt is0 w1).1 (cwCoordR_lt is0 w2).1
      rw [if_pos hlt0, cVSide_ds3_eq, cVSide_ds3_eq, dOSide_ds3_eq_zero, dOSide_ds3_eq_zero, c0Shared_ds3_eq]
      simp [b0, b1m, b2m] at hb0 ⊢; simp [hb0]
  refine ⟨by
      rw [List.length_flatMap]
      trans ((List.range 8).map fun _ => 4).sum
      · congr 1
      · decide,
    fun mu hmu' m1h hm1 m2h hm2 => ?_⟩
  rw [splitListGet_eq, show mu * 4 + m1h * 2 + m2h = mu * 4 + (m1h * 2 + m2h) by omega,
      listGet_flatMap_range [] 8 4 _ (fun _ _ => rfl) hmu' (by omega)]
  have hm := hmu mu hmu'
  refine ⟨?_, fun o ho => ?_⟩
  · have hl := hm.1
    interval_cases m1h <;> interval_cases m2h
    · exact hl.1
    · exact hl.2.1
    · exact hl.2.2.1
    · exact hl.2.2.2
  · have hs := hm.2 m1h hm1 m2h hm2 o ho
    interval_cases m1h <;> interval_cases m2h <;> simpa [vecOf, PairDPLocalGrids.listGet] using hs


end ClassicalKSplitCert

end ShrincsGolfCandidate.M167_2832.PairDPKSplitCert
