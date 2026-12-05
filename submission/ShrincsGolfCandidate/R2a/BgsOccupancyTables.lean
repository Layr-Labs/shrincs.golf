import ShrincsGolfCandidate.R2a.BgsOccupancyBase

/-!
# R2a BGS-CC exact block-table certificates and final-round (`L = 5`) bound

Ported unchanged in table counts (`N6 = 7,640`, `N5 = 3,150`) onto `R2a.BgsCode`.
-/

namespace ShrincsGolfCandidate.R2a.BgsOccupancy

open ShrincsGolfCandidate.R2a.BgsCode
open ShrincsGolfCandidate.R2a.Occupancy (binom scaledDen)
open BigOperators

/-! ## Exact block table certificates -/

private def box3 (a b c : Nat) : Finset (Nat × Nat × Nat) :=
  ((Finset.range a) ×ˢ (Finset.range b) ×ˢ (Finset.range c)).filter
    (fun p => p.1 + p.2.1 + p.2.2 = 5)

private def box4 (a b c d : Nat) : Finset (Nat × Nat × Nat × Nat) :=
  ((Finset.range a) ×ˢ (Finset.range b) ×ˢ (Finset.range c) ×ˢ (Finset.range d)).filter
    (fun p => p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = 14)

private theorem mem_box3 (a b c : Nat) (p : Nat × Nat × Nat) :
    p ∈ box3 a b c ↔ p.1 < a ∧ p.2.1 < b ∧ p.2.2 < c ∧ p.1 + p.2.1 + p.2.2 = 5 := by
  simp [box3, and_assoc]

private theorem mem_box4 (a b c d : Nat) (p : Nat × Nat × Nat × Nat) :
    p ∈ box4 a b c d ↔ p.1 < a ∧ p.2.1 < b ∧ p.2.2.1 < c ∧ p.2.2.2 < d ∧
      p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = 14 := by
  simp [box4, and_assoc]

private def countBox3 (a b c : Nat) : Nat :=
  sumNat a fun x => sumNat b fun y => if x + y ≤ 5 ∧ 5 - (x + y) < c then 1 else 0

private def countBox4 (a b c d : Nat) : Nat :=
  sumNat a fun x => sumNat b fun y => min c (15 - (x + y)) - (15 - (x + y) - d)

private theorem box3_card (a b c : Nat) : (box3 a b c).card = countBox3 a b c := by
  unfold box3 countBox3
  simp only [Finset.card_filter, Finset.sum_product, sumNat_eq]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : x + y ≤ 5 ∧ 5 - (x + y) < c
  · rw [if_pos h, Finset.sum_eq_single (5 - (x + y))]
    · rw [if_pos (by omega)]
    · intro z _ hz
      rw [if_neg (by omega)]
    · intro hz
      exact False.elim (hz (Finset.mem_range.mpr h.2))
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun z hz => ?_
    have := Finset.mem_range.mp hz
    rw [if_neg (by omega)]

private theorem box4_tail (c d x y : Nat) :
    ((Finset.range c ×ˢ Finset.range d).filter (fun p => x + y + p.1 + p.2 = 14)).card =
      min c (15 - (x + y)) - (15 - (x + y) - d) := by
  rw [← Nat.card_Ico]
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro ⟨u,v⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
    simp only [Finset.mem_Ico]
    have := h.1.1
    have := h.1.2
    have := h.2
    omega
  · intro ⟨u,v⟩ h ⟨u',v'⟩ h' e
    simp only [Finset.mem_filter] at h h'
    have h₁ := h.2
    have h₂ := h'.2
    exact Prod.ext e (by dsimp at *; omega)
  · intro u hu
    simp only [Finset.mem_Ico] at hu
    refine ⟨(u,14 - (x + y + u)), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega

private theorem box4_card (a b c d : Nat) : (box4 a b c d).card = countBox4 a b c d := by
  unfold box4 countBox4
  simp only [Finset.card_filter, Finset.sum_product, sumNat_eq]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  exact (by rw [← box4_tail c d x y, Finset.card_filter, Finset.sum_product])

private def tupleA (i : Fin 20) : Nat × Nat × Nat := (unrankA6 i 0, unrankA6 i 1, unrankA6 i 2)
private def tupleB (i : Fin 382) : Nat × Nat × Nat × Nat :=
  (unrankB6 i 0, unrankB6 i 1, unrankB6 i 2, unrankB6 i 3)

private theorem tupleA_mem (i : Fin 20) : tupleA i ∈ box3 5 6 6 := by
  rw [mem_box3]
  have h0 := unrankA6_bounds i 0
  have h1 := unrankA6_bounds i 1
  have h2 := unrankA6_bounds i 2
  have hs := unrankA6_sum i
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, add_zero] at hs
  change unrankA6 i 0 + (unrankA6 i 1 + unrankA6 i 2) = 5 at hs
  change unrankA6 i 0 ≤ 4 at h0
  change unrankA6 i 1 ≤ 5 at h1
  change unrankA6 i 2 ≤ 5 at h2
  unfold tupleA
  dsimp only
  omega

private theorem tupleB_mem (i : Fin 382) : tupleB i ∈ box4 7 8 8 12 := by
  rw [mem_box4]
  have h0 := unrankB6_bounds i 0
  have h1 := unrankB6_bounds i 1
  have h2 := unrankB6_bounds i 2
  have h3 := unrankB6_bounds i 3
  have hs := unrankB6_sum i
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, add_zero] at hs
  change unrankB6 i 0 + (unrankB6 i 1 + (unrankB6 i 2 + unrankB6 i 3)) = 14 at hs
  change unrankB6 i 0 ≤ 6 at h0
  change unrankB6 i 1 ≤ 7 at h1
  change unrankB6 i 2 ≤ 7 at h2
  change unrankB6 i 3 ≤ 11 at h3
  unfold tupleB
  dsimp only
  omega

private theorem tupleA_inj : Function.Injective tupleA := by
  intro i j h
  apply unrankA6_injective
  funext k
  fin_cases k
  · exact congrArg Prod.fst h
  · exact congrArg (fun x => x.2.1) h
  · exact congrArg (fun x => x.2.2) h

private theorem tupleB_inj : Function.Injective tupleB := by
  intro i j h
  apply unrankB6_injective
  funext k
  fin_cases k
  · exact congrArg Prod.fst h
  · exact congrArg (fun x => x.2.1) h
  · exact congrArg (fun x => x.2.2.1) h
  · exact congrArg (fun x => x.2.2.2) h

private theorem tupleA_surj (t : Nat × Nat × Nat) (ht : t ∈ box3 5 6 6) : ∃ i, tupleA i = t := by
  have h : Function.Surjective (fun i : Fin 20 => (⟨tupleA i, tupleA_mem i⟩ : ↥(box3 5 6 6))) := by
    by_contra hn
    have hc := Fintype.card_lt_of_injective_not_surjective _ (fun _ _ he => tupleA_inj (congrArg Subtype.val he)) hn
    rw [Fintype.card_coe, Fintype.card_fin, box3_card] at hc
    exact (by decide : ¬ 20 < countBox3 5 6 6) hc
  obtain ⟨i,hi⟩ := h ⟨t,ht⟩
  exact ⟨i,congrArg Subtype.val hi⟩

private theorem tupleB_surj (t : Nat × Nat × Nat × Nat) (ht : t ∈ box4 7 8 8 12) : ∃ i, tupleB i = t := by
  have h : Function.Surjective (fun i : Fin 382 => (⟨tupleB i, tupleB_mem i⟩ : ↥(box4 7 8 8 12))) := by
    by_contra hn
    have hc := Fintype.card_lt_of_injective_not_surjective _ (fun _ _ he => tupleB_inj (congrArg Subtype.val he)) hn
    rw [Fintype.card_coe, Fintype.card_fin, box4_card] at hc
    exact (by decide : ¬ 382 < countBox4 7 8 8 12) hc
  obtain ⟨i,hi⟩ := h ⟨t,ht⟩
  exact ⟨i,congrArg Subtype.val hi⟩

private def capFor {a j : Nat} (exp : Fin a → Fin j → Nat) (caps : Fin j → Nat)
    (c : Fin a) (s : Finset (Fin j)) (i : Fin j) : Nat :=
  if i ∈ s then exp c i else caps i

private def capsA : Fin 3 → Nat := ![5, 6, 6]
private def capsB : Fin 4 → Nat := ![7, 8, 8, 12]

private theorem miss_caps {a j : Nat} (exp : Fin a → Fin j → Nat) (caps : Fin j → Nat)
    (hcap : ∀ i w, exp w i < caps i) (c w : Fin a) (s : Finset (Fin j)) :
    (∀ i ∈ s, ¬ blockSame exp c w i) ↔ ∀ i, exp w i < capFor exp caps c s i := by
  constructor
  · intro h i
    by_cases hi : i ∈ s
    · simpa [capFor, hi, blockSame] using h i hi
    · simp [capFor, hi, hcap]
  · intro h i hi
    simpa [capFor, hi, blockSame] using h i

private theorem sameMissA_box (c : Fin 20) (s : Finset (Fin 3)) :
    sameMiss unrankA6 c s =
      countBox3 (capFor unrankA6 capsA c s 0) (capFor unrankA6 capsA c s 1) (capFor unrankA6 capsA c s 2) := by
  have hc : ∀ i w, unrankA6 w i < capsA i := by
    intro i w
    have h := unrankA6_bounds w i
    fin_cases i <;> exact Nat.lt_succ_of_le h
  unfold sameMiss
  rw [← box3_card]
  refine Finset.card_bij (fun w _ => tupleA w) ?_ (fun _ _ _ _ h => tupleA_inj h) ?_
  · intro w hw
    have hl := (miss_caps _ _ hc c w s).mp (Finset.mem_filter.mp hw).2
    exact (mem_box3 _ _ _ _).mpr ⟨hl 0, hl 1, hl 2, (mem_box3 _ _ _ _ |>.mp (tupleA_mem w)).2.2.2⟩
  · intro t ht
    have hb (i : Fin 3) : capFor unrankA6 capsA c s i ≤ capsA i := by
      unfold capFor
      split
      · exact (hc i c).le
      · rfl
    obtain ⟨h0,h1,h2,hs⟩ := (mem_box3 _ _ _ _).mp ht
    obtain ⟨w,rfl⟩ := tupleA_surj t ((mem_box3 _ _ _ _).mpr
      ⟨h0.trans_le (hb 0), h1.trans_le (hb 1), h2.trans_le (hb 2), hs⟩)
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (miss_caps _ _ hc c w s).mpr ?_⟩, rfl⟩
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

private theorem sameMissB_box (c : Fin 382) (s : Finset (Fin 4)) :
    sameMiss unrankB6 c s =
      countBox4 (capFor unrankB6 capsB c s 0) (capFor unrankB6 capsB c s 1)
        (capFor unrankB6 capsB c s 2) (capFor unrankB6 capsB c s 3) := by
  have hc : ∀ i w, unrankB6 w i < capsB i := by
    intro i w
    have h := unrankB6_bounds w i
    fin_cases i <;> exact Nat.lt_succ_of_le h
  unfold sameMiss
  rw [← box4_card]
  refine Finset.card_bij (fun w _ => tupleB w) ?_ (fun _ _ _ _ h => tupleB_inj h) ?_
  · intro w hw
    have hl := (miss_caps _ _ hc c w s).mp (Finset.mem_filter.mp hw).2
    exact (mem_box4 _ _ _ _ _).mpr
      ⟨hl 0, hl 1, hl 2, hl 3, (mem_box4 _ _ _ _ _ |>.mp (tupleB_mem w)).2.2.2.2⟩
  · intro t ht
    have hb (i : Fin 4) : capFor unrankB6 capsB c s i ≤ capsB i := by
      unfold capFor
      split
      · exact (hc i c).le
      · rfl
    obtain ⟨h0,h1,h2,h3,hs⟩ := (mem_box4 _ _ _ _ _).mp ht
    obtain ⟨w,rfl⟩ := tupleB_surj t ((mem_box4 _ _ _ _ _).mpr
      ⟨h0.trans_le (hb 0),h1.trans_le (hb 1),h2.trans_le (hb 2),h3.trans_le (hb 3),hs⟩)
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (miss_caps _ _ hc c w s).mpr ?_⟩, rfl⟩
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3

private def box3A5 (a b c : Nat) : Finset (Nat × Nat × Nat) :=
  ((Finset.range a) ×ˢ (Finset.range b) ×ˢ (Finset.range c)).filter
    (fun p => p.1 + p.2.1 + p.2.2 = 8)

private theorem mem_box3A5 (a b c : Nat) (p : Nat × Nat × Nat) :
    p ∈ box3A5 a b c ↔ p.1 < a ∧ p.2.1 < b ∧ p.2.2 < c ∧ p.1 + p.2.1 + p.2.2 = 8 := by
  simp [box3A5, and_assoc]

private def countBox3A5 (a b c : Nat) : Nat :=
  sumNat a fun x => sumNat b fun y => if x + y ≤ 8 ∧ 8 - (x + y) < c then 1 else 0

private theorem box3_cardA5 (a b c : Nat) : (box3A5 a b c).card = countBox3A5 a b c := by
  unfold box3A5 countBox3A5
  simp only [Finset.card_filter, Finset.sum_product, sumNat_eq]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : x + y ≤ 8 ∧ 8 - (x + y) < c
  · rw [if_pos h, Finset.sum_eq_single (8 - (x + y))]
    · rw [if_pos (by omega)]
    · intro z _ hz
      rw [if_neg (by omega)]
    · intro hz
      exact False.elim (hz (Finset.mem_range.mpr h.2))
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun z hz => ?_
    have := Finset.mem_range.mp hz
    rw [if_neg (by omega)]

private def tupleA5 (i : Fin 35) : Nat × Nat × Nat := (unrankA5 i 0, unrankA5 i 1, unrankA5 i 2)
private theorem tupleA_memA5 (i : Fin 35) : tupleA5 i ∈ box3A5 6 7 8 := by
  rw [mem_box3A5]
  have h0 := unrankA5_bounds i 0
  have h1 := unrankA5_bounds i 1
  have h2 := unrankA5_bounds i 2
  have hs := unrankA5_sum i
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, add_zero] at hs
  change unrankA5 i 0 + (unrankA5 i 1 + unrankA5 i 2) = 8 at hs
  change unrankA5 i 0 ≤ 5 at h0
  change unrankA5 i 1 ≤ 6 at h1
  change unrankA5 i 2 ≤ 7 at h2
  unfold tupleA5
  dsimp only
  omega

private theorem tupleA_injA5 : Function.Injective tupleA5 := by
  intro i j h
  apply unrankA5_injective
  funext k
  fin_cases k
  · exact congrArg Prod.fst h
  · exact congrArg (fun x => x.2.1) h
  · exact congrArg (fun x => x.2.2) h

private theorem tupleA_surjA5 (t : Nat × Nat × Nat) (ht : t ∈ box3A5 6 7 8) : ∃ i, tupleA5 i = t := by
  have h : Function.Surjective (fun i : Fin 35 => (⟨tupleA5 i, tupleA_memA5 i⟩ : ↥(box3A5 6 7 8))) := by
    by_contra hn
    have hc := Fintype.card_lt_of_injective_not_surjective _ (fun _ _ he => tupleA_injA5 (congrArg Subtype.val he)) hn
    rw [Fintype.card_coe, Fintype.card_fin, box3_cardA5] at hc
    exact (by decide : ¬ 35 < countBox3A5 6 7 8) hc
  obtain ⟨i,hi⟩ := h ⟨t,ht⟩
  exact ⟨i,congrArg Subtype.val hi⟩

private def capsA5 : Fin 3 → Nat := ![6, 7, 8]
private theorem sameMissA5_box (c : Fin 35) (s : Finset (Fin 3)) :
    sameMiss unrankA5 c s =
      countBox3A5 (capFor unrankA5 capsA5 c s 0) (capFor unrankA5 capsA5 c s 1) (capFor unrankA5 capsA5 c s 2) := by
  have hc : ∀ i w, unrankA5 w i < capsA5 i := by
    intro i w
    have h := unrankA5_bounds w i
    fin_cases i <;> exact Nat.lt_succ_of_le h
  unfold sameMiss
  rw [← box3_cardA5]
  refine Finset.card_bij (fun w _ => tupleA5 w) ?_ (fun _ _ _ _ h => tupleA_injA5 h) ?_
  · intro w hw
    have hl := (miss_caps _ _ hc c w s).mp (Finset.mem_filter.mp hw).2
    exact (mem_box3A5 _ _ _ _).mpr ⟨hl 0, hl 1, hl 2, (mem_box3A5 _ _ _ _ |>.mp (tupleA_memA5 w)).2.2.2⟩
  · intro t ht
    have hb (i : Fin 3) : capFor unrankA5 capsA5 c s i ≤ capsA5 i := by
      unfold capFor
      split
      · exact (hc i c).le
      · rfl
    obtain ⟨h0,h1,h2,hs⟩ := (mem_box3A5 _ _ _ _).mp ht
    obtain ⟨w,rfl⟩ := tupleA_surjA5 t ((mem_box3A5 _ _ _ _).mpr
      ⟨h0.trans_le (hb 0), h1.trans_le (hb 1), h2.trans_le (hb 2), hs⟩)
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (miss_caps _ _ hc c w s).mpr ?_⟩, rfl⟩
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

private def box3B5 (a b c : Nat) : Finset (Nat × Nat × Nat) :=
  ((Finset.range a) ×ˢ (Finset.range b) ×ˢ (Finset.range c)).filter
    (fun p => p.1 + p.2.1 + p.2.2 = 16)

private theorem mem_box3B5 (a b c : Nat) (p : Nat × Nat × Nat) :
    p ∈ box3B5 a b c ↔ p.1 < a ∧ p.2.1 < b ∧ p.2.2 < c ∧ p.1 + p.2.1 + p.2.2 = 16 := by
  simp [box3B5, and_assoc]

private def countBox3B5 (a b c : Nat) : Nat :=
  sumNat a fun x => sumNat b fun y => if x + y ≤ 16 ∧ 16 - (x + y) < c then 1 else 0

private theorem box3_cardB5 (a b c : Nat) : (box3B5 a b c).card = countBox3B5 a b c := by
  unfold box3B5 countBox3B5
  simp only [Finset.card_filter, Finset.sum_product, sumNat_eq]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : x + y ≤ 16 ∧ 16 - (x + y) < c
  · rw [if_pos h, Finset.sum_eq_single (16 - (x + y))]
    · rw [if_pos (by omega)]
    · intro z _ hz
      rw [if_neg (by omega)]
    · intro hz
      exact False.elim (hz (Finset.mem_range.mpr h.2))
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun z hz => ?_
    have := Finset.mem_range.mp hz
    rw [if_neg (by omega)]

private def tupleB5 (i : Fin 90) : Nat × Nat × Nat := (unrankB5 i 0, unrankB5 i 1, unrankB5 i 2)
private theorem tupleA_memB5 (i : Fin 90) : tupleB5 i ∈ box3B5 9 11 14 := by
  rw [mem_box3B5]
  have h0 := unrankB5_bounds i 0
  have h1 := unrankB5_bounds i 1
  have h2 := unrankB5_bounds i 2
  have hs := unrankB5_sum i
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, add_zero] at hs
  change unrankB5 i 0 + (unrankB5 i 1 + unrankB5 i 2) = 16 at hs
  change unrankB5 i 0 ≤ 8 at h0
  change unrankB5 i 1 ≤ 10 at h1
  change unrankB5 i 2 ≤ 13 at h2
  unfold tupleB5
  dsimp only
  omega

private theorem tupleA_injB5 : Function.Injective tupleB5 := by
  intro i j h
  apply unrankB5_injective
  funext k
  fin_cases k
  · exact congrArg Prod.fst h
  · exact congrArg (fun x => x.2.1) h
  · exact congrArg (fun x => x.2.2) h

private theorem tupleA_surjB5 (t : Nat × Nat × Nat) (ht : t ∈ box3B5 9 11 14) : ∃ i, tupleB5 i = t := by
  have h : Function.Surjective (fun i : Fin 90 => (⟨tupleB5 i, tupleA_memB5 i⟩ : ↥(box3B5 9 11 14))) := by
    by_contra hn
    have hc := Fintype.card_lt_of_injective_not_surjective _ (fun _ _ he => tupleA_injB5 (congrArg Subtype.val he)) hn
    rw [Fintype.card_coe, Fintype.card_fin, box3_cardB5] at hc
    exact (by decide : ¬ 90 < countBox3B5 9 11 14) hc
  obtain ⟨i,hi⟩ := h ⟨t,ht⟩
  exact ⟨i,congrArg Subtype.val hi⟩

private def capsB5 : Fin 3 → Nat := ![9, 11, 14]
private theorem sameMissB5_box (c : Fin 90) (s : Finset (Fin 3)) :
    sameMiss unrankB5 c s =
      countBox3B5 (capFor unrankB5 capsB5 c s 0) (capFor unrankB5 capsB5 c s 1) (capFor unrankB5 capsB5 c s 2) := by
  have hc : ∀ i w, unrankB5 w i < capsB5 i := by
    intro i w
    have h := unrankB5_bounds w i
    fin_cases i <;> exact Nat.lt_succ_of_le h
  unfold sameMiss
  rw [← box3_cardB5]
  refine Finset.card_bij (fun w _ => tupleB5 w) ?_ (fun _ _ _ _ h => tupleA_injB5 h) ?_
  · intro w hw
    have hl := (miss_caps _ _ hc c w s).mp (Finset.mem_filter.mp hw).2
    exact (mem_box3B5 _ _ _ _).mpr ⟨hl 0, hl 1, hl 2, (mem_box3B5 _ _ _ _ |>.mp (tupleA_memB5 w)).2.2.2⟩
  · intro t ht
    have hb (i : Fin 3) : capFor unrankB5 capsB5 c s i ≤ capsB5 i := by
      unfold capFor
      split
      · exact (hc i c).le
      · rfl
    obtain ⟨h0,h1,h2,hs⟩ := (mem_box3B5 _ _ _ _).mp ht
    obtain ⟨w,rfl⟩ := tupleA_surjB5 t ((mem_box3B5 _ _ _ _).mpr
      ⟨h0.trans_le (hb 0), h1.trans_le (hb 1), h2.trans_le (hb 2), hs⟩)
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (miss_caps _ _ hc c w s).mpr ?_⟩, rfl⟩
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

private theorem otherMiss_split {a j z : Nat} (depthOf : Fin z → Nat) (exp : Fin a → Fin j → Nat) (c : Fin a) (s : Finset (Fin j)) :
    otherMiss depthOf exp c s = ∑ z : Fin z,
      if ∃ i ∈ s, i.val = depthOf z then 0 else sameMiss exp c (s.filter (fun i => i.val < depthOf z)) := by
  unfold otherMiss
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : ∃ i ∈ s, i.val = depthOf z
  · rw [if_pos hz]
    obtain ⟨i,hi,he⟩ := hz
    exact Finset.sum_eq_zero (fun w _ => if_neg (fun h => h i hi (Or.inl he)))
  · rw [if_neg hz, sameMiss, Finset.card_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    congr 1
    apply propext
    simp only [Finset.mem_filter, blockOther]
    constructor
    · intro h i hi hp
      exact h i hi.1 (Or.inr ⟨hi.2,hp⟩)
    · intro h i hi hcov
      rcases hcov with he | ⟨he,hc⟩
      · exact hz ⟨i,hi,he⟩
      · exact h i ⟨hi,he⟩ hc

private def maskSet (j : Nat) (k : Nat) : Finset (Fin j) :=
  Finset.univ.filter (fun i => k.testBit i.val)

private theorem maskSet_injective (j : Nat) (hj : j = 3 ∨ j = 4) :
    Function.Injective (fun i : Fin (2 ^ j) => maskSet j i.val) := by
  rcases hj with rfl | rfl
  · intro a b
    revert a b
    decide
  · intro a b
    revert a b
    decide

private theorem maskSet_surjective (j : Nat) (hj : j = 3 ∨ j = 4) :
    Function.Surjective (fun i : Fin (2 ^ j) => maskSet j i.val) := by
  have hc : Fintype.card (Fin (2 ^ j)) = Fintype.card (Finset (Fin j)) := by simp
  exact (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hc)).mp
    (maskSet_injective j hj)

private theorem mask_filter (j : Nat) (hj : j = 3 ∨ j = 4) (k : Fin (2 ^ j)) (z : Fin 3) :
    (maskSet j k.val).filter (fun i => i.val < z.val) = maskSet j (k.val % 2 ^ z.val) := by
  rcases hj with rfl | rfl
  · revert k z
    decide
  · revert k z
    decide

private theorem mask_at_zone (j : Nat) (hj : j = 3 ∨ j = 4) (k : Fin (2 ^ j)) (z : Fin 3) :
    (∃ i ∈ maskSet j k.val, i.val = z.val) ↔ k.val.testBit (z.val) = true := by
  rcases hj with rfl | rfl
  · revert k z
    decide
  · revert k z
    decide

private def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n f + f n

private theorem sumInt_eq (n : Nat) (f : Nat → Int) :
    sumInt n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih => rw [sumInt, ih, Finset.sum_range_succ]

private def blockTerm {a j z : Nat} (depthOf : Fin z → Nat) (exp : Fin a → Fin j → Nat) (c : Fin a) (m v : Nat) : Int :=
  ∑ s ∈ (Finset.univ : Finset (Fin j)).powerset, (-1 : Int) ^ s.card *
    (sameMiss exp c s : Int) ^ v * (otherMiss depthOf exp c s : Int) ^ (m - v)

private theorem blockTerm_nonneg {a j z : Nat} [NeZero z] (depthOf : Fin z → Nat) (exp : Fin a → Fin j → Nat) (c : Fin a)
    (m v : Nat) : 0 ≤ blockTerm depthOf exp c m v := by
  have hz : (0 : ℚ) < z := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne z)
  have ha : (0 : ℚ) < a := by exact_mod_cast (Nat.zero_lt_of_lt c.isLt)
  have he : avg (fun x : (Fin v → Fin a) × (Fin (m-v) → Fin z × Fin a) =>
      indic (blockCovered depthOf exp c x.1 x.2)) =
      (blockTerm depthOf exp c m v : ℚ) / ((a : ℚ) ^ v * ((z : ℚ) * a) ^ (m-v)) := by
    rw [block_avg (ι := Fin v) (κ := Fin (m-v)) depthOf exp c]
    simp only [blockTerm, Fintype.card_fin]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [div_pow, div_pow]
    ring
  have h := avg_nonneg (fun x : (Fin v → Fin a) × (Fin (m-v) → Fin z × Fin a) =>
    indic_nonneg (blockCovered depthOf exp c x.1 x.2))
  rw [he, le_div_iff₀ (by positivity), zero_mul] at h
  exact_mod_cast h

private def profileMiss {z : Nat} [NeZero z] (depthOf : Fin z → Nat) (p k : Nat) : Nat :=
  sumNat z fun i =>
    let l := depthOf (Fin.ofNat z i)
    if k.testBit l then 0 else lane 512 p (k % 2 ^ l)

private def maskSign (k : Nat) : Int :=
  if ((k.testBit 0 ^^ k.testBit 1) ^^ (k.testBit 2 ^^ k.testBit 3)) then -1 else 1

private theorem mask_sign (j : Nat) (hj : j = 3 ∨ j = 4) (k : Fin (2 ^ j)) :
    maskSign k.val = (-1 : Int) ^ (maskSet j k.val).card := by
  rcases hj with rfl | rfl <;> (revert k; decide)

private def profileTerm (j p d m v : Nat) : Nat :=
  (sumInt (2 ^ j) fun k => withNat (lane 512 p k) fun a =>
    if a = 0 ∧ v ≠ 0 then 0 else
      maskSign k * (a : Int) ^ v * (lane 4096 d k : Int) ^ (m - v)).toNat

private theorem profileTerm_eq (j p d m v : Nat) :
    profileTerm j p d m v =
      (sumInt (2 ^ j) fun k => maskSign k * (lane 512 p k : Int) ^ v *
        (lane 4096 d k : Int) ^ (m - v)).toNat := by
  unfold profileTerm
  congr 1
  apply congrArg (sumInt (2 ^ j))
  funext k
  rw [withNat_eq]
  split
  · rename_i h
    simp [h.1, zero_pow h.2]
  · rfl

private def fastTerm {a j z : Nat} [NeZero z] (depthOf : Fin z → Nat) (size : Fin a → Finset (Fin j) → Nat)
    (c : Fin a) (m v : Nat) : Nat :=
  withNat (pack 512 (2 ^ j) (fun k => size c (maskSet j k))) fun p =>
    withNat (pack 4096 (2 ^ j) (profileMiss depthOf p)) fun d => profileTerm j p d m v

private theorem fastTerm_sum_eq {a j z : Nat} [NeZero z] (hz : z ≤ 7)
    (depthOf : Fin z → Nat) (hdepth : ∀ i, depthOf i < 3) (ha : a ≤ 382) (hj : j = 3 ∨ j = 4)
    (exp : Fin a → Fin j → Nat) (size : Fin a → Finset (Fin j) → Nat)
    (hsize : ∀ c s, size c s = sameMiss exp c s) (c : Fin a) (m v : Nat) :
    let p := pack 512 (2 ^ j) (fun k => size c (maskSet j k))
    let d := pack 4096 (2 ^ j) (profileMiss depthOf p)
    (sumInt (2 ^ j) fun k =>
      maskSign k * (lane 512 p k : Int) ^ v * (lane 4096 d k : Int) ^ (m-v)) =
      blockTerm depthOf exp c m v := by
  let p := pack 512 (2 ^ j) (fun k => size c (maskSet j k))
  let d := pack 4096 (2 ^ j) (profileMiss depthOf p)
  have hL (k : Nat) (hk : k < 2 ^ j) :
      lane 512 (pack 512 (2 ^ j) (fun k => size c (maskSet j k))) k =
        sameMiss exp c (maskSet j k) := by
    rw [pack_lane _ _ _ (by decide) _ _ hk, hsize]
    intro i _
    rw [hsize]
    unfold sameMiss
    exact (Finset.card_le_univ _).trans_lt (by simp; omega)
  have hR (k : Fin (2 ^ j)) : profileMiss depthOf p k.val = otherMiss depthOf exp c (maskSet j k.val) := by
    rw [otherMiss_split, profileMiss, sumNat_eq]
    let f (z : Nat) := if k.val.testBit (depthOf (Fin.ofNat _ z)) then 0 else
        lane 512 (pack 512 (2 ^ j) (fun k => size c (maskSet j k))) (k.val % 2 ^ depthOf (Fin.ofNat _ z))
    rw [← Fin.sum_univ_eq_sum_range f]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hl : Fin.ofNat _ z.val = z := Fin.ext (Nat.mod_eq_of_lt z.isLt)
    dsimp only [f]
    rw [hl]
    by_cases h : k.val.testBit (depthOf z) = true
    · simp [h, (mask_at_zone j hj k ⟨depthOf z, hdepth z⟩).mpr h]
    · have hlt : k.val % 2 ^ depthOf z < 2 ^ j := by
        exact (Nat.mod_lt _ (by positivity)).trans_le
          (Nat.pow_le_pow_right (by decide) (by have := hdepth z; omega))
      rw [if_neg h, if_neg (mt (mask_at_zone j hj k ⟨depthOf z, hdepth z⟩).mp h), hL _ hlt, mask_filter j hj k ⟨depthOf z, hdepth z⟩]
  have hD (k : Fin (2 ^ j)) : lane 4096 d k.val = otherMiss depthOf exp c (maskSet j k.val) := by
    rw [pack_lane _ _ _ (by decide) _ _ k.isLt, hR]
    intro i hi
    rw [hR (⟨i,hi⟩ : Fin (2 ^ j))]
    unfold otherMiss
    refine (Finset.card_le_univ _).trans_lt ?_
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact (Nat.mul_le_mul hz ha).trans_lt (by decide)
  have he : (sumInt (2 ^ j) fun k =>
      maskSign k * (lane 512 p k : Int) ^ v * (lane 4096 d k : Int) ^ (m-v)) =
      blockTerm depthOf exp c m v := by
    rw [sumInt_eq, ← Fin.sum_univ_eq_sum_range]
    unfold blockTerm
    refine Finset.sum_bij (fun k _ => maskSet j k.val) ?_ ?_ ?_ ?_
    · exact fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _)
    · exact fun _ _ _ _ h => maskSet_injective j hj h
    · intro s _
      obtain ⟨k,hk⟩ := maskSet_surjective j hj s
      exact ⟨k,Finset.mem_univ _,hk⟩
    · intro k _
      rw [mask_sign j hj k, hL k.val k.isLt, hD k]
  exact he

private theorem fastTerm_eq {a j z : Nat} [NeZero z] (hz : z ≤ 7)
    (depthOf : Fin z → Nat) (hdepth : ∀ i, depthOf i < 3) (ha : a ≤ 382) (hj : j = 3 ∨ j = 4)
    (exp : Fin a → Fin j → Nat) (size : Fin a → Finset (Fin j) → Nat)
    (hsize : ∀ c s, size c s = sameMiss exp c s) (c : Fin a) (m v : Nat) :
    (fastTerm depthOf size c m v : Int) = blockTerm depthOf exp c m v := by
  rw [fastTerm, withNat_eq, withNat_eq, profileTerm_eq,
    fastTerm_sum_eq hz depthOf hdepth ha hj exp size hsize c m v,
    Int.toNat_of_nonneg (blockTerm_nonneg depthOf exp c m v)]

private def blockPairs : Array (Nat × Nat) := #[
  (1,1), (2,1), (2,2), (3,1), (3,2), (3,3), (4,1), (4,2), (4,3), (4,4),
  (5,1), (5,2), (5,3), (5,4), (5,5), (6,1), (6,2), (6,3), (6,4), (6,5), (6,6)]

private def tableIndex (m v : Nat) : Nat := m * (m-1) / 2 + (v-1)

private theorem blockPairs_index (m v : Nat) (hm : m ≤ 6) (hv : 1 ≤ v) (hvm : v ≤ m) :
    tableIndex m v < 21 ∧ blockPairs.getD (tableIndex m v) (1,1) = (m,v) := by
  interval_cases m <;> interval_cases v <;> decide

private theorem blockPairs_valid (k : Nat) (hk : k < 21) :
    let p := blockPairs.getD k (1,1)
    1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 6 := by
  interval_cases k <;> decide

private def packedTableEntry {a j z : Nat} [NeZero a] [NeZero z]
    (depthOf : Fin z → Nat) (size : Fin a → Finset (Fin j) → Nat) (c : Nat) : Nat :=
  let w := Fin.ofNat a c
  withNat (pack 512 (2 ^ j) (fun k => size w (maskSet j k))) fun p =>
    withNat (pack 4096 (2 ^ j) (profileMiss depthOf p)) fun d =>
      pack (2 ^ 128) 21 fun k =>
        profileTerm j p d (blockPairs.getD k (1,1)).1 (blockPairs.getD k (1,1)).2

private def packedTable {a j z : Nat} [NeZero a] [NeZero z]
    (depthOf : Fin z → Nat) (size : Fin a → Finset (Fin j) → Nat) : Nat :=
  sumNat a (packedTableEntry depthOf size)

private theorem pack_sumNat (B n z : Nat) (f : Nat → Nat → Nat) :
    sumNat z (fun k => pack B n (f k)) = pack B n (fun i => sumNat z (fun k => f k i)) := by
  induction z with
  | zero =>
    change 0 = pack B n (fun _ => 0)
    induction n with
    | zero => rfl
    | succ n ih => rw [pack, ih.symm, mul_zero, add_zero]
  | succ z ih => rw [sumNat, ih, ← pack_add]; rfl

private theorem blockTerm_le {a j z : Nat} (hz : z ≤ 7) (depthOf : Fin z → Nat) (ha : a ≤ 382) (hj : j ≤ 4)
    (exp : Fin a → Fin j → Nat) (c : Fin a) (m v : Nat) (hm : m ≤ 6) (hvm : v ≤ m) :
    blockTerm depthOf exp c m v ≤ 16 * (7 * 382 : Int) ^ 6 := by
  have ha' (s : Finset (Fin j)) : sameMiss exp c s ≤ a := by
    unfold sameMiss
    exact (Finset.card_le_univ _).trans (by simp)
  have hb' (s : Finset (Fin j)) : otherMiss depthOf exp c s ≤ z * a := by
    unfold otherMiss
    exact (Finset.card_le_univ _).trans (by simp [Fintype.card_prod])
  unfold blockTerm
  calc
    _ ≤ ∑ _s ∈ (Finset.univ : Finset (Fin j)).powerset, (7 * 382 : Int) ^ 6 := by
      refine Finset.sum_le_sum fun s _ => ?_
      have hs : (-1 : Int) ^ s.card ≤ 1 := by
        have hb : |(-1 : Int) ^ s.card| = 1 := by rw [abs_pow]; norm_num
        exact (le_abs_self _).trans_eq hb
      calc
        _ ≤ 1 * (sameMiss exp c s : Int) ^ v * (otherMiss depthOf exp c s : Int) ^ (m-v) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (by positivity)) (by positivity)
        _ ≤ _ := by
          simp only [one_mul]
          have hA : (sameMiss exp c s : Int) ≤ 7 * 382 := by exact_mod_cast (ha' s).trans (ha.trans (by decide))
          have hB : (otherMiss depthOf exp c s : Int) ≤ 7 * 382 := by
            exact_mod_cast (hb' s).trans (Nat.mul_le_mul hz ha)
          have hh := mul_le_mul (pow_le_pow_left₀ (by positivity) hA v)
            (pow_le_pow_left₀ (by positivity) hB (m-v)) (by positivity) (by positivity)
          rw [← pow_add, Nat.add_sub_of_le hvm] at hh
          exact hh.trans (pow_le_pow_right₀ (by norm_num) hm)
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hj)
        (by positivity)

private theorem packedTable_correct {a j z : Nat} [NeZero a] [NeZero z] (hz : z ≤ 7)
    (depthOf : Fin z → Nat) (hdepth : ∀ i, depthOf i < 3) (ha : a ≤ 382) (hj : j = 3 ∨ j = 4)
    (exp : Fin a → Fin j → Nat) (size : Fin a → Finset (Fin j) → Nat)
    (hsize : ∀ c s, size c s = sameMiss exp c s) (m v : Nat) (hm : m ≤ 6) (hv : 1 ≤ v) (hvm : v ≤ m) :
    (lane (2 ^ 128) (packedTable depthOf size) (tableIndex m v) : Int) = blockCount depthOf exp m v := by
  have hidx := blockPairs_index m v hm hv hvm
  have hsum (k : Nat) (hk : k < 21) :
      sumNat a (fun c => fastTerm depthOf size (Fin.ofNat a c)
          (blockPairs.getD k (1,1)).1 (blockPairs.getD k (1,1)).2) < 2 ^ 128 := by
    have hvalid := blockPairs_valid k hk
    let p := blockPairs.getD k (1,1)
    have hbound (w : Fin a) : fastTerm depthOf size w p.1 p.2 ≤ 16 * (7 * 382) ^ 6 := by
      have hh := blockTerm_le hz depthOf ha (by rcases hj with rfl | rfl <;> decide) exp w p.1 p.2 hvalid.2.2 hvalid.2.1
      rw [← fastTerm_eq hz depthOf hdepth ha hj exp size hsize w p.1 p.2] at hh
      exact_mod_cast hh
    rw [sumNat_eq]
    exact (Finset.sum_le_sum (fun c _ => hbound (Fin.ofNat a c))).trans_lt (by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
      exact (Nat.mul_le_mul_right _ ha).trans_lt (by decide))
  unfold packedTable packedTableEntry
  simp only [withNat_eq]
  rw [pack_sumNat, pack_lane _ _ _ (by decide) _ _ hidx.1]
  · simp only [hidx.2, sumNat_eq, Nat.cast_sum]
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro w _
    have hw : Fin.ofNat a w.val = w := Fin.ext (Nat.mod_eq_of_lt w.isLt)
    rw [hw]
    simpa only [fastTerm, withNat_eq, blockTerm] using fastTerm_eq hz depthOf hdepth ha hj exp size hsize w m v
  · intro k hk
    simpa only [fastTerm, withNat_eq] using hsum k hk

private def triangle (n : Nat) : Int := fastChoose (n + 1) 2
private def tetrahedron (n : Nat) : Int := fastChoose (n + 2) 3

private theorem triangle_diff (n : Nat) : triangle n - triangle (n-1) = n := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [triangle, fastChoose_eq, Nat.add_sub_cancel]
    rw [Nat.choose_succ_succ (n + 1) 1, Nat.cast_add, Nat.choose_one_right]
    ring

private theorem tetrahedron_diff (n : Nat) : tetrahedron n - tetrahedron (n-1) = triangle n := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [tetrahedron, triangle, fastChoose_eq, Nat.add_sub_cancel]
    rw [show n + 1 + 2 = (n+2)+1 by omega, Nat.choose_succ_succ (n+2) 2, Nat.cast_add]
    ring

private theorem sumInt_sub (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i - g i) = sumInt n f - sumInt n g := by
  simp only [sumInt_eq, Finset.sum_sub_distrib]

private theorem sumInt_telescope (n : Nat) (f : Nat → Int) :
    sumInt n (fun i => f i - f (i+1)) = f 0 - f n := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih => rw [sumInt, ih]; ring

private theorem triangle_sum (n a : Nat) :
    sumInt a (fun x => ((n-x : Nat) : Int)) = triangle n - triangle (n-a) := by
  calc
    _ = sumInt a (fun x => triangle (n-x) - triangle (n-(x+1))) := by
      congr 1
      funext x
      rw [← Nat.sub_sub, triangle_diff]
    _ = _ := sumInt_telescope a (fun x => triangle (n-x))

private theorem tetrahedron_sum (n a : Nat) :
    sumInt a (fun x => triangle (n-x)) = tetrahedron n - tetrahedron (n-a) := by
  calc
    _ = sumInt a (fun x => tetrahedron (n-x) - tetrahedron (n-(x+1))) := by
      congr 1
      funext x
      rw [← Nat.sub_sub, tetrahedron_diff]
    _ = _ := sumInt_telescope a (fun x => tetrahedron (n-x))

private def planeSum (n a b : Nat) : Int :=
  tetrahedron n - tetrahedron (n-a) - tetrahedron (n-b) + tetrahedron (n-a-b)

private theorem planeSum_eq (n a b : Nat) :
    sumInt a (fun x => sumInt b (fun y => ((n-(x+y) : Nat) : Int))) = planeSum n a b := by
  conv_lhs =>
    arg 2
    intro x
    simp only [← Nat.sub_sub, triangle_sum]
  rw [sumInt_sub, tetrahedron_sum]
  conv_lhs =>
    arg 2
    arg 2
    intro x
    rw [Nat.sub_right_comm]
  rw [tetrahedron_sum]
  unfold planeSum
  rw [Nat.sub_right_comm n b a]
  ring

private theorem cast_sumNat (n : Nat) (f : Nat → Nat) :
    (sumNat n f : Int) = sumInt n (fun i => f i) := by
  simp only [sumNat_eq, sumInt_eq, Nat.cast_sum]

private def countBox4IE (a b c d : Nat) : Int :=
  planeSum 15 a b - planeSum (15-c) a b - planeSum (15-d) a b + planeSum (15-c-d) a b

private theorem countBox4IE_eq (a b c d : Nat) :
    countBox4IE a b c d = (countBox4 a b c d : Int) := by
  have he (x y : Nat) :
      ((min c (15-(x+y)) - (15-(x+y)-d) : Nat) : Int) =
        ((15-(x+y) : Nat) : Int) - ((15-c-(x+y) : Nat) : Int) -
          ((15-d-(x+y) : Nat) : Int) + ((15-c-d-(x+y) : Nat) : Int) := by
    rw [Nat.sub_right_comm 15 c (x+y), Nat.sub_right_comm 15 d (x+y),
      Nat.sub_right_comm (15-c) d (x+y), Nat.sub_right_comm 15 c (x+y)]
    generalize 15-(x+y) = t
    omega
  unfold countBox4 countBox4IE
  rw [cast_sumNat]
  conv_rhs =>
    arg 2
    intro x
    rw [cast_sumNat]
    arg 2
    intro y
    rw [he]
  have hadd (n : Nat) (f g : Nat → Int) :
      sumInt n (fun i => f i + g i) = sumInt n f + sumInt n g := by
    simp only [sumInt_eq, Finset.sum_add_distrib]
  simp only [hadd, sumInt_sub, planeSum_eq]

private def sizeA (c : Fin 20) (s : Finset (Fin 3)) : Nat :=
  countBox3 (capFor unrankA6 capsA c s 0) (capFor unrankA6 capsA c s 1) (capFor unrankA6 capsA c s 2)

private def sizeB (c : Fin 382) (s : Finset (Fin 4)) : Nat :=
  (countBox4IE (capFor unrankB6 capsB c s 0) (capFor unrankB6 capsB c s 1)
    (capFor unrankB6 capsB c s 2) (capFor unrankB6 capsB c s 3)).toNat

private theorem sizeB_correct (c : Fin 382) (s : Finset (Fin 4)) : sizeB c s = sameMiss unrankB6 c s := by
  rw [sizeB, countBox4IE_eq, Int.toNat_natCast, sameMissB_box]

set_option Elab.async false in
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem area_certificate :
    packedTable zone sizeA = pack (2 ^ 128) 21 (fun k => areaCounts.getD k 0) := by
  decide

private theorem sumNat_add (a b : Nat) (f : Nat → Nat) :
    sumNat (a+b) f = sumNat a f + sumNat b (fun i => f (a+i)) := by
  induction b with
  | zero => simp [sumNat]
  | succ b ih =>
    rw [Nat.add_succ, sumNat, ih, sumNat, Nat.add_assoc]

private theorem sumNat_blocks (n w : Nat) (f : Nat → Nat) :
    sumNat (n*w) f = sumNat n (fun k => sumNat w (fun i => f (k*w+i))) := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => rw [Nat.succ_mul, sumNat_add, ih, sumNat]

-- Unrank each guard word once, then enumerate its upper-cap masks.
private def guardProfile (w : Fin 382) : Nat :=
  match unrankB6LoopE3 7 0 w.val with
  | (a,b,c,d) => pack 512 16 fun k => (countBox4IE
      (if k.testBit 0 then a else 7) (if k.testBit 1 then b else 8)
      (if k.testBit 2 then c else 8) (if k.testBit 3 then d else 12)).toNat

private theorem guardProfile_eq (w : Fin 382) :
    guardProfile w = pack 512 16 (fun k => sizeB w (maskSet 4 k)) := by
  unfold guardProfile sizeB capFor unrankB6
  generalize unrankB6LoopE3 7 0 w.val = t
  rcases t with ⟨a,b,c,d⟩
  apply pack_congr
  intro k _
  simp [capsB, maskSet]

private theorem cast_pack (B n : Nat) (f : Nat → Nat) :
    (pack B n f : Int) = ∑ i ∈ Finset.range n, (B : Int) ^ i * f i := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack_last, Finset.sum_range_succ, Nat.cast_add, ih, Nat.cast_mul, Nat.cast_pow]

private def triangleVector (B a b : Nat) : Nat :=
  withNat a fun r1 =>
  withNat (b * r1 + B ^ 1 * a ^ 2) fun r2 =>
  withNat (b * r2 + B ^ 2 * a ^ 3) fun r3 =>
  withNat (b * r3 + B ^ 3 * a ^ 4) fun r4 =>
  withNat (b * r4 + B ^ 4 * a ^ 5) fun r5 =>
  withNat (b * r5 + B ^ 5 * a ^ 6) fun r6 =>
  r1 + B ^ 1 * r2 + B ^ 3 * r3 + B ^ 6 * r4 + B ^ 10 * r5 + B ^ 15 * r6

private theorem triangleVector_eq (B a b : Nat) :
    triangleVector B a b = pack B 21 (fun k =>
      let p := blockPairs.getD k (1,1)
      a ^ p.2 * b ^ (p.1 - p.2)) := by
  have h0 : blockPairs.getD 0 (1,1) = (1,1) := rfl
  have h1 : blockPairs.getD 1 (1,1) = (2,1) := rfl
  have h2 : blockPairs.getD 2 (1,1) = (2,2) := rfl
  have h3 : blockPairs.getD 3 (1,1) = (3,1) := rfl
  have h4 : blockPairs.getD 4 (1,1) = (3,2) := rfl
  have h5 : blockPairs.getD 5 (1,1) = (3,3) := rfl
  have h6 : blockPairs.getD 6 (1,1) = (4,1) := rfl
  have h7 : blockPairs.getD 7 (1,1) = (4,2) := rfl
  have h8 : blockPairs.getD 8 (1,1) = (4,3) := rfl
  have h9 : blockPairs.getD 9 (1,1) = (4,4) := rfl
  have h10 : blockPairs.getD 10 (1,1) = (5,1) := rfl
  have h11 : blockPairs.getD 11 (1,1) = (5,2) := rfl
  have h12 : blockPairs.getD 12 (1,1) = (5,3) := rfl
  have h13 : blockPairs.getD 13 (1,1) = (5,4) := rfl
  have h14 : blockPairs.getD 14 (1,1) = (5,5) := rfl
  have h15 : blockPairs.getD 15 (1,1) = (6,1) := rfl
  have h16 : blockPairs.getD 16 (1,1) = (6,2) := rfl
  have h17 : blockPairs.getD 17 (1,1) = (6,3) := rfl
  have h18 : blockPairs.getD 18 (1,1) = (6,4) := rfl
  have h19 : blockPairs.getD 19 (1,1) = (6,5) := rfl
  have h20 : blockPairs.getD 20 (1,1) = (6,6) := rfl
  simp only [triangleVector, withNat_eq, pack, Nat.reduceAdd,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20]
  ring


private def guardSigned (p d : Nat) : Int :=
  sumInt 16 fun k => withNat (lane 512 p k) fun a =>
    if a = 0 then 0 else
      maskSign k * triangleVector (2 ^ 128) a (lane 4096 d k)

private theorem guardSigned_eq (p d : Nat) :
    guardSigned p d =
      ∑ i ∈ Finset.range 21, (2 ^ 128 : Int) ^ i *
        (sumInt 16 fun k =>
          maskSign k * (lane 512 p k : Int) ^ (blockPairs.getD i (1,1)).2 *
            (lane 4096 d k : Int) ^ ((blockPairs.getD i (1,1)).1 - (blockPairs.getD i (1,1)).2)) := by
  unfold guardSigned
  simp only [sumInt_eq, withNat_eq, Finset.mul_sum]
  rw [← Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  let a := lane 512 p k
  let b := lane 4096 d k
  change (if a = 0 then 0 else maskSign k * (triangleVector (2 ^ 128) a b : Int)) = _
  by_cases ha : a = 0
  · rw [if_pos ha]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    have hv := (blockPairs_valid i (Finset.mem_range.mp hi)).1
    have ha' : (lane 512 p k : Int) = 0 := by exact_mod_cast ha
    simp only [ha', zero_pow (Nat.ne_of_gt hv), mul_zero, zero_mul]
  · rw [if_neg ha, triangleVector_eq, cast_pack, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring

private def vectorGuardEntry (c : Nat) : Nat :=
  withNat (guardProfile (Fin.ofNat 382 c)) fun p =>
    withNat (pack 4096 16 (profileMiss zone p)) fun d =>
      (guardSigned p d).toNat

private def guardEntry (c : Nat) : Nat :=
  withNat (guardProfile (Fin.ofNat 382 c)) fun p =>
    withNat (pack 4096 16 (profileMiss zone p)) fun d =>
      (guardSigned p d).toNat

private theorem guardPacked_eq (w : Fin 382) :
    let p := pack 512 16 (fun k => sizeB w (maskSet 4 k))
    let d := pack 4096 16 (profileMiss zone p)
    (guardSigned p d).toNat = pack (2 ^ 128) 21 (fun i =>
      profileTerm 4 p d (blockPairs.getD i (1,1)).1 (blockPairs.getD i (1,1)).2) := by
  let p := pack 512 16 (fun k => sizeB w (maskSet 4 k))
  let d := pack 4096 16 (profileMiss zone p)
  let f (i : Nat) := profileTerm 4 p d (blockPairs.getD i (1,1)).1 (blockPairs.getD i (1,1)).2
  change (guardSigned p d).toNat = pack (2 ^ 128) 21 f
  rw [← Int.toNat_natCast (pack (2 ^ 128) 21 f)]
  apply congrArg Int.toNat
  rw [guardSigned_eq, cast_pack]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  let mv := blockPairs.getD i (1,1)
  have he := fastTerm_sum_eq (by decide : 7 ≤ 7) zone depth_bounds le_rfl (Or.inr rfl)
    unrankB6 sizeB sizeB_correct w mv.1 mv.2
  change (sumInt 16 fun k => maskSign k * (lane 512 p k : Int) ^ mv.2 *
    (lane 4096 d k : Int) ^ (mv.1 - mv.2)) = _ at he
  change _ = _ * (profileTerm 4 p d mv.1 mv.2 : Int)
  rw [profileTerm_eq, show (2 : Nat) ^ 4 = 16 by decide, he,
    Int.toNat_of_nonneg (blockTerm_nonneg zone unrankB6 w mv.1 mv.2)]

private theorem guardEntry_eq : guardEntry = packedTableEntry zone sizeB := by
  funext c
  simp only [guardEntry, packedTableEntry, guardProfile_eq, withNat_eq,
    show (2 : Nat) ^ 4 = 16 by decide]
  exact guardPacked_eq (Fin.ofNat 382 c)

-- Packed sums over consecutive chunks of guard codewords.
private def guardChunks : Array Nat := #[
  9377878609352523596453391890898448202126914629410397297154955076108259659677947860699246931188063431902546572560318329426483616488978970932480483032610795972521105577907481958764343391955078529010139491894547338002777996567306107239891727826987703949247635148174699479045832846240991959350899231848016671262365111938282421570214557783750074322668379712592037021088351853726641648422058935511195958218450384613068093144255512873762278579355662733073261377727163712936084585520855257308429535178080764389701625383943449903727016371304340175205665948059947652437945091522211649535432834971679968984623208360554906476577155356182723064761225521307963927002853673621583107313630772962166598763480283655800213757056600135077454230007568875554937367362423229176706127542326990066982517697675280,
  13199927070242461699813245496019767825705763315869710935453254444041682350284149532159054559759905470448436119454011819309503079855391608242748480963374654061220834164903757553405262162682246825374333703706782968850215337907544187176243429891870137698318966238838987576714003284067192084542980719831261536816686734831797203779336360000411912226957971506814877257797095488276298683325955882422479402050607796216299658083084502449884815942690948931781913300951000688109995211502529276374028186984316538136390377236649803778476865290928162525443240287090053429187791077848516246136772274775874698911434284798287049313270017680302869111248564674370076504730033124315037384610140530252050254197972517900866398372294112598015050604775030569133701231988876976193133527810554918840884587367759888,
  14112777094410461020944432058691495407179263053532151426620077789148121668942110989049977444242766921450099895964693934367966521604946581387721044760531160231046535972163310040188957732475585407809519034981925865027364493321392577485569592110046503628062438538031062402255311904283876870703146317088067496922371438239405961163646253986848642547962150474830455864566829922628258393516129158655878506722567623203803387320251710259507740108835472008133990232925232052260947423597666530971082056925151805644872752073052539795837309777552304860223144157890278162324087980967676260141933770479032611457862804423888863592674546141259834649257903873357714049551509844033627529089521499597111766442479639871875659208064501033170843831401467627118408328876789192004711991745556773608505162562797584,
  8673397288490275812027604827246761954859077218949653177878284367547164987955075008621369114521054103240534133813994972300979426901898207964332240702394988996640523229491030541124567204676255638825112785399271586704043860855621674105994852288128268685603421299307772805163107992854941384468864595924705392167237525690426524038402467603604648263115374591719435818822040509884725269766427662506128932912253676945941849879450292583805126838995052689219808852663085034211820883179416901223885513698720639188276953039078882284651949224591502806280707245485098463839144587174477866118447905117449193932955843610384302849576611735611892197398176067299452919866336005432471469255512943625904533465000378927734352282490695146442482944043373110623931551166450284647555814943377124570650630384779280,
  11475297072305351505275572908636597233128178644600840306215419489377012592526547856228341983710107198767513489237053236753031471932919245000536408956049193955082136672552668137319773232504504271697499487845932353341520350184866588701419849847923232014590034821095172603014561015830653876034317298287044052297041806677556357655619999912458098652027406851047875524454893671267113996402064406874375833223263450082852595164224564744735455841762988058932568963837333041205845005822634167146214176946000859256114223738076750635564927754908710098302013641926472960893300430931039468254057569880250218174154177061221606333783575832826929635626903096449372398469170212697292321532913434714776325182785435226368032095732402428420444195446101982807004325026363237734316968529377953242546041983598608,
  15651371164334058599324904282161913023163908687176082141034794072036417336564399047808076069233469489973009062101216931271914511428103853158349376639708927817322380749125098726202986596146919802229798183775116811450776821705611228634993237342409537223292556592160760187370750294518880908018210788867032710478057168310641752404679740756488418664630575952039540976351023475917649001434610275533577649273850788386719832213603094671470398625593614326456421950986322246057348012778586888822930443177202084944790681408993709767943304150477472217603597346318879419628678395580940008286722722628285914774876017701142879905697325955960993873851937013241666000011194376572018487589788564357011884167394604212703178368288632056708993960962815053249740832140454580800960592808818588238296388487610384,
  14284937174854213716740855591382707508767107054071185691402534170826038376962291757515900996138748702470968620343769234228254281829070166444232255104644128425104428263217002872185206829388907155997562564363428049958232434170296805050107835236629105485010592798172943534733304769051640037805474199293346515341522269845310689520351060378142446814441894820148024488309405784642534109995937610017820045245604320936022526186002486197255317272427803539960093102814985247252720410078850256353515664204892031329511620124901680130790623368276589104426921048849155145262491534106916527874587211932142632560802135164213786608636079734195592873744965700781891670678195561091319745258505455908853899783871400511463865617391811055199758721813397916946664320732993567636311417738014166306639583060688912,
  9478390022967726209259665990346319406559488935903064622611135719490827781132564658204418305095273875536441923519257689787495490186473563409758713171382592937297445816287485637932801628918011669568060168384365603405203952440707761913798551061566073227761503666507215590569325151315766828690282487109280075305346435187801303308582841290626806851455842802141187193370460580401064053077299690447154505493677690009229518157771199929824777581729674118829857772948600065153373678729344842779019948121920520149287138813155379781354086366905626550572850700358239994927854673316624300936832142027417860689962847797126746304330167792776045040710744428130747590475755857890414338410784776364791644224939792689814692656674087432897659397591867260681868343102255629672467646043897848052834377974939664,
  14953613646436123582622188849329538222778382236462360131494319376015944973258710953408091762672215887555300774950833356676747965118486871148094135929224752004969769913186100846436120305737386060939353184894967100933339821824259981715944512788718018723504669724557163243892705547746820054001651243593656669675914525462840722069329688279169509754372848677422727828459200569745818981760289848575893788759697409400933945331593007633874054690719880520185614725854648884855898001002660251019407655277498703222397858292393594749820600184273646216264478813553852927776248397089494533358992939459945483252113983594307387346559363739905203002323465157070697025697345136485205189628507768171362146134469677858763695533675350982756849512186214136402400831284415672371700302734873973614907058827558928,
  17253754671228809401716519517394384075563958872326139135858634778359170830471033370278543999183425363402380519432292443982997493930601326952636221721232701372559479469196558355541818902098964962208113150540415662035540761874056286526422847592764031571049168388369819696095588135663741637956898133174712640269375757487286697350693266698092565691694283528447935518987307156908496167002984519082322034112939177068166758344103919648058078675031634608051662406925257505516490048140136282067685616205947002070539976519143249373077265098474000301685938145895564035819202063473019730835731412740227140948247962602105753410480282772943782576794418113049971801225271027568387828891111823325500187192042541674613936805173039293439905184017192049745711956362403835265348596772664037557258815662981136,
  13629388684956813517025023620067036662882272019663464537340314897570910875296733831844719649481877183543567002736429832194012592259689602637288394656420440682752163763933152080774778990559231712734639209850694629433416404454577888007740836474132757726998685474176920219309317091507797640408201617111616334424434894509815405074772249361023989733656891476885887802711462486415008129181265302360196078613847093980985346897557444056145903968057833236403390256238678725010513967392070417264724700632191912780203218117223163297418946009570250386917793230930466530856000106140601683463360988212321870212439828205336736830823357250566235055925023016508332658178955325053841395636135535579384487635778559478945143202807363731322315552692005067185337556980027449186123941973164295949135584407060496,
  12861558430024630637109159482289978758704266014877493918748293143081549472887673558108333261454158071875456919836632017900272662286772811324288147147621696362991175300066748252801075019755479021009413893720117969822035689988911854096463279223360593814115517795040775941567200802438604156886049788156491715259408029710870228907131403619233332650472265846340493814181657499600776724797302115809399611155382441453965970798222764452326646695439425440313201364402594362286483572910708722572234412699962783183066239987477289316989047037999373927954651605322938636645177553096753865189430164155856869736440939448840436692558423900852787576973429672350875956961556960911298867338144777140864235265090694351884717292308557992652375515234471757185976091545294982680398750173384981290643377375674384,
  16812834500247217296715658517469491918500171247782011069182959932597872522798928697485357415740830053239762541242364866176077716556549655324656903718890532244519333951066793433705731522644458209034223365409848646215646506453808853049590644048796401747325228103715557349377674149249444990883695293009535752509707467278701657195768671511011721379233933880812525128492511881387109006965108160943346212841941190371414460852032767892637646470396400105017794824695569076401136250171103700146191961195277007356346284641748578051644619332612066971101845586833344341010308126817788078616889208370222679844008583030930447579433994572289921401336149419276475136577520597726457564910026128196280501359411373768101090090591554351008962637377841052504137939346046495202745878914583812806689374555078672,
  17332358420277519009186960456071204355185569808397839042744025932995194534489828297995620385724991278770949665041129774015354121711898599967607955504943055319238846563578191865715396337918693689644310467321389063077934120927474414044288168850699479616593347602785830965234665521133701726678802945250198267641879306882519853455961457857330543854733731031787436025327697301522469832020772070606535503615189354831732242550953998429828030686692829047634262274288446880571809784798904978847256499959495042621390425842549799312636235265641399064130163929748202511511527926328414742562314807436380458019684612948768997533341176306863444129666252461502930433441777265483325323048575484483746492178739517340352038988672825281037962613341950953280179232778293134407574917496990895919153385597566992,
  12558320232687737856777349099032265974125280717929087672908086581677887077172774812369718568114062981540542157387105573066289867207208573813047861680511930888063495160408504340527569213633645678670230938663570061524806324420511160726789453193167283876703720238661102939080246370817788300730534857892768271103034521283854145478324464452535455378612754256354411267012192356170655091149840670329753125913700346416389957788327170584111381720956442171763160343426475494558342915884932369239866042733110245959776452828928184389504113705623641636171993784142664680973320071678344482024568209788276567817455521390553721941207227819424636836659939846221975865594117466700758672153376594790432399934971478220394073493682599265192434533669699692147799968592034764247830143214772680135693531743256592,
  15938244554772979685693264235930887359595112991011450071942168134123786037653349130422027618343621240268089340786897937992116774278818250510974422775641922255731088467165090910261278288459533557441844397471178971034171910210325322756439227298862445127409646116029844179324213152512862758943107296861001223229327309422921580881673894009942608882672262043096458999285357160416398981412248753395216835103129050722768331032097541464154497760826271023540031790672892058221712458624781450712037549007161805551089616277407671621909494118103321331783653693245942675075575296257902008153973964257723738220903186443165382377221541689772971144661917883053285664156050584134366833438167277020755652542375640517924218176429233935366812369162049236647263449907212622060746237713587650320884861411262480,
  17324126486885001501198114084549893685073141410988927740981985882081462442274381553296898308604630806724387871750004774268176045406673741289796930554979774799994669678645767625577051873504747140004995150765415958028492694748140308362065149672640524035792825741565194671145499804905201383861877132978227073848461851163046373146804141634980707442259550270521965861910466400305247407933952909598591337028480601406738701193383411148923331466538327520635775432113333905444713841296056829310608805732189395068962691088471385603956159412797145421336322163336843622590815565954852890867595277490204179984425760828148284892659690891385847077467301414432023112388051613375645922580958124486513689292009602412678432282472408225082645561326091619841009340219285749939034972205227160869747360125681680,
  15600388031964390779516615619548100178152879838699572534950828954099865532057664504196578717323548277385979706435704562327787273864265709158513061765156285488679136415238893412963043959753770841666466194437079650045720323785881005794984900244377749416400247924086618248256967032328154350912448417642294522361732332029623036799516737122520787970166933956967735386934353657202421238299082827210893024514246906246036451779359949585758518074449532800507365162540833159525805456162309403521837734112092699100497091924539255251811618170195200224158711660600308178935995761118006071671934155919868707744643900534010537078721878320862064136920465259222811149511383384793012006649937481559967727330087573807767467089490701926321865907396538154987010806692839132501376618229485454310666517757296656,
  13454586908510917189351879998196241959257130597315629018083194143854110359986057193490772925519390555491722354955263024200794784649622465174068936023111368056315477017471449418393706720919331499398334998135560602910038859810160108890854026607730601168866372439758545386575754579873671744744345779021103173572741226150340812345631108638594473895266346888527514103733949821487181948156196906404685432617240781932171831157228499844610724075998333538234381470855237878981670795877131984753540129146045142496699030468106793129013970202567833970882956945605493252894708359067497865202360317464409910338567342562479366198894508896563193241524590021412558790465472945660058272035830132566550033548685937811998746151854703168380687761289762898418685423829648145599892212549776120644066730030661648,
  14903393492103569662721860486886083398622901400376159482116174951499740162295298448831902815418628154744652915465189160729234711696479250652111455006880149574886773293864471804116949916226330011641077479107877542617266580742156363877175935444205616780149183411620972239933087555822210069817965022111648029084834000311746927530356375233496916032745456212055766975280001054736504950109923266822937559599518609518017591761035733326324972754128592798130284080223896762273614101947840008713032737251194567095290819411804603207330996871554505115054279469921764481091004615765118343577440083777866452894160231987697993726415804498452387714502381673873439196546905281589234074582791928849223884729511432566259280446381585299299368991266067690080409639658864158282010369788677795659311740677521424,
  14939906423052303990988831041932163075605957732597889443853553929940520743776348930507687207494079082172373305678990808742196652645343210064880970875348232517757827061715222176140665021444203648362646029562255489316076899737455683964019926994784392525314074159192689837945387639848827404844339788053241001285085422080199842478949559303935906587506800101649971086251664362753393964822481842402811547196474859018204713720456123211916303624281321496979878581390855490694277608294921993279105385218683289298147617505616442101970586417275851570640373855382302956988296203828457579599649050801707275285518768100531682328462807171429392608611625839842700453803540120900923540519472379276730518988454336342602614946719602706557480494208358530125139917187157037766438355832606871781377928440315920,
  9066448481916444275955484264524979245607884596957176091555249927715581585206388461587881740954774849740102278539897706420748519730043856376214797188916743091591544669285040323783447888068834691163902746348811314480384210377795179734829819063301648365352580579705286799446967609464560716463875003116178149664617195035768188208365545581587921508552760391011597529363626261279128136232939075199262030194383687849777566291390952085333383459030452232096983419643110560809125754536933330503715616550441439629972024023269639084012437200130767843203857082447687232975348215390614581513292405870254094601054767139955950471176414513484238154364119908802939853891598813431006271911995916996822932812898310555369428578123267753255261574114078799178954649451383797086780079067888271135731488537968656,
  9842703035791721675634747832537002676814128465761081305816995844933618658206482902026845581662410214166278206823235384227823106562966026701639121174852012780564565118505047146846371070242227126801773899307317381341591494104524862598752883420049359644554681241583955375953743876480277778170445592386280812128083594545187652413159291512510983815231270499721922258554922716866165062518700826038950925586901840893208359950159165562536486171645659389036887617587341561257236580188726505200491140652612607349982576282967484397502814306137586771597474421699494883759961727094866166597525632359766908351967922934049284720169593268519044345939476149540754427353799064835092459781238718954635022280174450757653923873012429822652512712623179050490911561909922450238714484315190303970705160930328592,
  7807264320810866287048963635770659932082398014628101183637573271965049317339836915611631885174687322128764305986029806766748203544166851229452375958563174305487383447353037514997585027023695719478792458883038591515757075307051002224952753595896206702497540498114964662560783112479682885100647864357598686394851848048015833702455943322520626865103980026570491081429669036720479335023888228265924496788038845404359017657194409131324986890718699801901289209824060955846781454982331434028666450198244263233763197722247798871743508754793151114882344877238031214023125387848695896157915870477712561167123737807137132668892609580245064764608618916624965995658067504589024597436844647967954912087836317002936684307852343936136157991444623142341117722508382438339702817444277216183033311541592078]

section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 10000

private theorem guard_chunk_0 :
    sumNat 16 (fun i => guardEntry (0 + i)) =
      guardChunks.getD 0 0 := by decide +kernel

private theorem guard_chunk_1 :
    sumNat 16 (fun i => guardEntry (16 + i)) =
      guardChunks.getD 1 0 := by decide +kernel

private theorem guard_chunk_2 :
    sumNat 16 (fun i => guardEntry (32 + i)) =
      guardChunks.getD 2 0 := by decide +kernel

private theorem guard_chunk_3 :
    sumNat 16 (fun i => guardEntry (48 + i)) =
      guardChunks.getD 3 0 := by decide +kernel

private theorem guard_chunk_4 :
    sumNat 16 (fun i => guardEntry (64 + i)) =
      guardChunks.getD 4 0 := by decide +kernel

private theorem guard_chunk_5 :
    sumNat 16 (fun i => guardEntry (80 + i)) =
      guardChunks.getD 5 0 := by decide +kernel

private theorem guard_chunk_6 :
    sumNat 16 (fun i => guardEntry (96 + i)) =
      guardChunks.getD 6 0 := by decide +kernel

private theorem guard_chunk_7 :
    sumNat 16 (fun i => guardEntry (112 + i)) =
      guardChunks.getD 7 0 := by decide +kernel

private theorem guard_chunk_8 :
    sumNat 16 (fun i => guardEntry (128 + i)) =
      guardChunks.getD 8 0 := by decide +kernel

private theorem guard_chunk_9 :
    sumNat 16 (fun i => guardEntry (144 + i)) =
      guardChunks.getD 9 0 := by decide +kernel

private theorem guard_chunk_10 :
    sumNat 16 (fun i => guardEntry (160 + i)) =
      guardChunks.getD 10 0 := by decide +kernel

private theorem guard_chunk_11 :
    sumNat 16 (fun i => guardEntry (176 + i)) =
      guardChunks.getD 11 0 := by decide +kernel

private theorem guard_chunk_12 :
    sumNat 16 (fun i => guardEntry (192 + i)) =
      guardChunks.getD 12 0 := by decide +kernel

private theorem guard_chunk_13 :
    sumNat 16 (fun i => guardEntry (208 + i)) =
      guardChunks.getD 13 0 := by decide +kernel

private theorem guard_chunk_14 :
    sumNat 16 (fun i => guardEntry (224 + i)) =
      guardChunks.getD 14 0 := by decide +kernel

private theorem guard_chunk_15 :
    sumNat 16 (fun i => guardEntry (240 + i)) =
      guardChunks.getD 15 0 := by decide +kernel

private theorem guard_chunk_16 :
    sumNat 16 (fun i => guardEntry (256 + i)) =
      guardChunks.getD 16 0 := by decide +kernel

private theorem guard_chunk_17 :
    sumNat 16 (fun i => guardEntry (272 + i)) =
      guardChunks.getD 17 0 := by decide +kernel

private theorem guard_chunk_18 :
    sumNat 16 (fun i => guardEntry (288 + i)) =
      guardChunks.getD 18 0 := by decide +kernel

private theorem guard_chunk_19 :
    sumNat 16 (fun i => guardEntry (304 + i)) =
      guardChunks.getD 19 0 := by decide +kernel

private theorem guard_chunk_20 :
    sumNat 16 (fun i => guardEntry (320 + i)) =
      guardChunks.getD 20 0 := by decide +kernel

private theorem guard_chunk_21 :
    sumNat 16 (fun i => guardEntry (336 + i)) =
      guardChunks.getD 21 0 := by decide +kernel

private theorem guard_chunk_22 :
    sumNat 16 (fun i => guardEntry (352 + i)) =
      guardChunks.getD 22 0 := by decide +kernel

private theorem guard_chunk_23 :
    sumNat 14 (fun i => guardEntry (368 + i)) =
      guardChunks.getD 23 0 := by decide +kernel

end

private theorem guard_chunks_correct (k : Nat) (hk : k < 23) :
    sumNat 16 (fun i => guardEntry (k*16+i)) =
      guardChunks.getD k 0 := by
  interval_cases k
  · exact guard_chunk_0
  · exact guard_chunk_1
  · exact guard_chunk_2
  · exact guard_chunk_3
  · exact guard_chunk_4
  · exact guard_chunk_5
  · exact guard_chunk_6
  · exact guard_chunk_7
  · exact guard_chunk_8
  · exact guard_chunk_9
  · exact guard_chunk_10
  · exact guard_chunk_11
  · exact guard_chunk_12
  · exact guard_chunk_13
  · exact guard_chunk_14
  · exact guard_chunk_15
  · exact guard_chunk_16
  · exact guard_chunk_17
  · exact guard_chunk_18
  · exact guard_chunk_19
  · exact guard_chunk_20
  · exact guard_chunk_21
  · exact guard_chunk_22

private theorem guard_certificate :
    packedTable zone sizeB = pack (2 ^ 128) 21 (fun k => guardCounts.getD k 0) := by
  change sumNat (23*16+14) (packedTableEntry zone sizeB) = _
  rw [← guardEntry_eq]
  rw [sumNat_add, sumNat_blocks, guard_chunk_23]
  have h : sumNat 23 (fun k => sumNat 16 (fun i => guardEntry (k*16+i))) =
      sumNat 23 (fun k => guardChunks.getD k 0) := by
    rw [sumNat_eq, sumNat_eq]
    exact Finset.sum_congr rfl fun k hk => guard_chunks_correct k (Finset.mem_range.mp hk)
  rw [h]
  decide +kernel

theorem tables_valid : tablesCorrect := by
  intro m v hv hvm hm
  have hi := (blockPairs_index m v hm hv hvm).1
  constructor
  · rw [← packedTable_correct (by decide) zone depth_bounds (by decide : 20 ≤ 382) (Or.inl rfl) unrankA6 sizeA
      (fun c s => (sameMissA_box c s).symm) m v hm hv hvm, area_certificate]
    rw [pack_lane _ _ _ (by decide) _ _ hi]
    · rfl
    · intro k hk
      interval_cases k <;> decide
  · rw [← packedTable_correct (by decide) zone depth_bounds le_rfl (Or.inr rfl) unrankB6 sizeB
      sizeB_correct m v hm hv hvm, guard_certificate]
    rw [pack_lane _ _ _ (by decide) _ _ hi]
    · rfl
    · intro k hk
      interval_cases k <;> decide


private def sizeA5 (c : Fin 35) (s : Finset (Fin 3)) : Nat :=
  countBox3A5 (capFor unrankA5 capsA5 c s 0) (capFor unrankA5 capsA5 c s 1)
    (capFor unrankA5 capsA5 c s 2)

private def sizeB5 (c : Fin 90) (s : Finset (Fin 3)) : Nat :=
  countBox3B5 (capFor unrankB5 capsB5 c s 0) (capFor unrankB5 capsB5 c s 1)
    (capFor unrankB5 capsB5 c s 2)

private theorem nearZone5_bound (i : Fin 3) : nearZone5 i < 3 := by
  unfold nearZone5
  split <;> decide

set_option Elab.async false in
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem area5_certificate :
    packedTable zone sizeA5 = pack (2 ^ 128) 21 (fun k => areaCounts5.getD k 0) := by
  decide +kernel

set_option Elab.async false in
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem guard5_certificate :
    packedTable nearZone5 sizeB5 = pack (2 ^ 128) 21 (fun k => guardCounts5.getD k 0) := by
  decide +kernel

private theorem tables5_valid (m v : Nat) (hv : 1 ≤ v) (hvm : v ≤ m) (hm : m ≤ 6) :
    blockCount zone unrankA5 m v = (countAt areaCounts5 m v : Int) ∧
    blockCount nearZone5 unrankB5 m v = (countAt guardCounts5 m v : Int) := by
  have hi := (blockPairs_index m v hm hv hvm).1
  constructor
  · rw [← packedTable_correct (by decide) zone depth_bounds (by decide : 35 ≤ 382)
      (Or.inl rfl) unrankA5 sizeA5 (fun c s => (sameMissA5_box c s).symm) m v hm hv hvm,
      area5_certificate]
    rw [pack_lane _ _ _ (by decide) _ _ hi]
    · rfl
    · intro k hk
      interval_cases k <;> decide
  · rw [← packedTable_correct (by decide) nearZone5 nearZone5_bound (by decide : 90 ≤ 382)
      (Or.inl rfl) unrankB5 sizeB5 (fun c s => (sameMissB5_box c s).symm) m v hm hv hvm,
      guard5_certificate]
    rw [pack_lane _ _ _ (by decide) _ _ hi]
    · rfl
    · intro k hk
      interval_cases k <;> decide


private theorem roundWays5_eq (m v : Nat) (hv : 1 ≤ v) (hvm : v ≤ m) (hm : m ≤ 6) :
    (roundWays5 m v : ℚ) / (32 ^ m * 3150 ^ (m + 1)) =
      binom (1 / 32) m v * mixedRate5 m v := by
  rw [roundWays5, if_neg (by omega), sumNat_eq]
  push_cast
  rw [fastChoose_eq, Finset.mul_sum, Finset.sum_div, mixedRate5, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb' : b ≤ m - v := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
  have he₁ : v + b - v = b := by omega
  have he₂ : m - (v + b) = m - v - b := by omega
  have he₃ : m - v - b + b = m - v := by omega
  rw [fastChoose_eq, blockRate, blockRate, (tables5_valid m (v+b) (by omega) (by omega) hm).1,
    (tables5_valid (v+b) v hv (by omega) (by omega)).2, he₁, he₂]
  have hw₁ : binom (1 / 32) m v = ((m.choose v * 31 ^ (m-v) : Nat) : ℚ) / 32 ^ m := by
    simpa only [Nat.cast_ofNat, show (31 : ℚ) + 1 = 32 by norm_num] using binom_as_nat 31 m v hvm
  rw [hw₁, binom, show (1 : ℚ) - 3 / 31 = 28 / 31 by norm_num]
  push_cast
  rw [show (360 : ℚ) ^ (m - v - b) = 4 ^ (m - v - b) * 90 ^ (m - v - b) by rw [← mul_pow]; norm_num,
    show (3150 : ℚ) ^ (m + 1) = 35 ^ (m + 1) * 90 ^ (m + 1) by rw [← mul_pow]; norm_num,
    show (90 : ℚ) ^ (m + 1) = 90 ^ (v + b + 1) * 90 ^ (m - v - b) by
      rw [← pow_add]; congr 1; omega,
    show (31 : ℚ) ^ (m - v) = 31 ^ (m - v - b) * 31 ^ b by rw [← pow_add, he₃],
    div_pow, div_pow,
    show (28 : ℚ) ^ (m - v - b) = 4 ^ (m - v - b) * 7 ^ (m - v - b) by rw [← mul_pow]; norm_num]
  field_simp

private theorem avg_active_weighted5 {ι : Type} [Fintype ι] [DecidableEq ι] (lf : Fin 32) (g : Nat → ℚ) :
    avg (fun x : RoundDraw5 ι => indic (coversRound5 Finset.univ lf x) * g (leafHits5 lf x.1).card) =
      ∑ v ∈ Finset.range (Fintype.card ι + 1), activeMass5 (ι := ι) lf v * g v := by
  unfold activeMass5
  simp only [← avg_mul_right, ← avg_sum]
  apply avg_congr
  intro x
  simp only [mul_assoc]
  rw [← Finset.mul_sum]
  rw [Finset.sum_eq_single (leafHits5 lf x.1).card]
  · simp [indic]
  · intro v _ hv
    simp [indic, Ne.symm hv]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _)))).elim

private theorem avg_leaf_count5 {ι : Type} [Fintype ι] [DecidableEq ι] (lf : Fin 32) (g : Nat → ℚ) :
    avg (fun x : ι → LeafWord5 => g (leafHits5 lf x).card) =
      ∑ k ∈ Finset.range (Fintype.card ι + 1), binom (1 / 32) (Fintype.card ι) k * g k := by
  have h := avg_hit_count_eq (ι := ι) lf (by simp) g
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h
  have he (x : ι → LeafWord5) :
      leafHits5 lf x = hitSet (· = lf) (fun i => (x i).1) := by
    ext i
    simp [leafHits5]
  rw [avg_congr (fun x => congrArg (fun t : Finset ι => g t.card) (he x))]
  rw [avg_fun_prod (fun f : ι → Fin 32 => fun _ : ι → Fin 3150 => g (hitSet (· = lf) f).card)]
  simpa only [avg_const] using h

private theorem activeMass_zero5 {ι : Type} [Fintype ι] [DecidableEq ι] (lf : Fin 32) :
    activeMass5 (ι := ι) lf 0 = 0 := by
  unfold activeMass5
  calc
    _ = avg (fun _ : RoundDraw5 ι => 0) := by
      refine avg_congr fun x => ?_
      by_cases h : coversRound5 Finset.univ lf x
      · obtain ⟨i, _, hi⟩ := coversRound5_hasHit Finset.univ lf x h
        have hc : (leafHits5 lf x.1).card ≠ 0 :=
          (Finset.card_pos.mpr ⟨i,hi⟩).ne'
        simp [indic, h, hc]
      · simp [indic,h]
    _ = _ := avg_const 0


theorem finalRound_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (lf : Fin 32) :
    avg (fun x : RoundDraw5 ι => indic (coversRound5 s lf x)) ≤
      (finalRoundUpper s.card : ℚ) / scaledDen := by
  have hD : (0 : ℚ) < scaledDen := by exact_mod_cast scaledDen_pos
  unfold finalRoundUpper
  rw [Nat.cast_min, ← min_div_div_right hD.le, div_self hD.ne']
  refine le_min ((avg_mono (fun x => indic_le_one (coversRound5 s lf x))).trans_eq (avg_const 1)) ?_
  let m := s.card
  have hr :
      avg (fun x : RoundDraw5 ι => indic (coversRound5 s lf x)) =
        avg (fun x : RoundDraw5 s => indic (coversRound5 Finset.univ lf x)) := by
    let F (a : s → LeafWord5) (b : Fin 3150) := indic (coversRound5 Finset.univ lf (a,b))
    rw [avg_prod, avg_prod]
    have h (x : ι → LeafWord5) (y : Fin 3150) :
        indic (coversRound5 s lf (x,y)) = F (fun i : s => x i) y := by
      apply indic_iff
      unfold coversRound5
      exact forall_congr' fun j => by
        simp only [Finset.mem_univ, true_and]
        exact ⟨fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩, fun ⟨i,h⟩ => ⟨i.val,i.2,h⟩⟩
    simp_rw [h]
    exact avg_restrict s (fun a => avg (F a))
  rw [hr]
  by_cases hm : m ≤ 6
  · rw [if_pos hm]
    have hsum : avg (fun x : RoundDraw5 s => indic (coversRound5 Finset.univ lf x)) =
        (sumNat (m + 1) (roundWays5 m) : ℚ) / (32 ^ m * 3150 ^ (m + 1)) := by
      have hh := avg_active_weighted5 (ι := s) lf (fun _ => 1)
      simp only [mul_one, Fintype.card_coe] at hh
      rw [hh, sumNat_eq, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun v hv => ?_
      cases v with
      | zero => rw [activeMass_zero5, roundWays5, if_pos rfl, Nat.cast_zero, zero_div]
      | succ v =>
        rw [activeMass_eq5 _ _ (by rw [Fintype.card_coe]; exact Nat.le_of_lt_succ (Finset.mem_range.mp hv)),
          Fintype.card_coe, roundWays5_eq _ _ (by omega) (Nat.le_of_lt_succ (Finset.mem_range.mp hv)) hm]
    rw [hsum]
    apply (le_div_iff₀ hD).mpr
    have h := div_le_ceilDiv (sumNat (m+1) (roundWays5 m) * scaledDen)
      (32 ^ m * 3150 ^ (m+1)) (by positivity)
    push_cast at h
    rw [div_mul_eq_mul_div]
    exact h
  · rw [if_neg hm]
    have he (x : RoundDraw5 s) : coversRound5 Finset.univ lf x → (leafHits5 lf x.1).card ≠ 0 := by
      intro hx
      obtain ⟨i, _, hi⟩ := coversRound5_hasHit Finset.univ lf x hx
      exact (Finset.card_pos.mpr ⟨i, hi⟩).ne'
    apply le_trans (avg_mono (fun x => indic_mono (he x)))
    have hh : avg (fun x : RoundDraw5 s => indic ((leafHits5 lf x.1).card ≠ 0)) =
        1 - (31 / 32 : ℚ) ^ m := by
      rw [avg_prod]
      have hi (a : s → LeafWord5) :
          (avg fun _ : Fin 3150 => indic ((leafHits5 lf a).card ≠ 0)) =
            indic ((leafHits5 lf a).card ≠ 0) := avg_const _
      simp_rw [hi, indic_not, avg_sub, avg_const]
      congr 1
      rw [avg_leaf_count5 (ι := s) lf (fun k => indic (k = 0))]
      rw [Finset.sum_eq_single 0]
      · simp [indic, binom, Fintype.card_coe, m]
        norm_num
      · intro k _ hk
        simp [indic, hk]
      · simp
    rw [hh]
    have hsub : 31 ^ m ≤ (32 : Nat) ^ m := Nat.pow_le_pow_left (by decide) _
    apply (le_div_iff₀ hD).mpr
    have h := div_le_ceilDiv ((32 ^ m - 31 ^ m) * scaledDen) (32 ^ m) (by positivity)
    push_cast [Nat.cast_sub hsub] at h
    refine le_trans (le_of_eq ?_) h
    rw [div_pow]
    field_simp


end ShrincsGolfCandidate.R2a.BgsOccupancy
