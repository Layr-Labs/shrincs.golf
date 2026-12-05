import ShrincsGolfCandidate.Fable.T1.PairFastV5
import ShrincsGolfCandidate.Fable.T1.PairWeightedJumpV5
import ShrincsGolfCandidate.Fable.T1.PairRowTableV5


/-! List transitions and finite checks for the accelerated pair recurrence. -/

namespace ShrincsGolfCandidate.Fable.T1.PairDP.V5

def nextList {α : Type} (fallback : α) (xs : List α) : List α :=
  xs.tail ++ [xs.getLast?.getD fallback]

def step1Ceil (d : ℕ) (xs : List ℕ) : List ℕ :=
  xs.zipWith (fun x y => ceilDiv ((d - 1) * x + y) d) (nextList 0 xs)

def lin3Ceil (c d : ℕ) : List ℕ → List ℕ → List ℕ → List ℕ
  | x :: xs, right :: rs, down :: ds =>
    ceilDiv ((d - 2 * c) * x + c * right + c * down) d :: lin3Ceil c d xs rs ds
  | _, _, _ => []

def pairRowCeil (c d : ℕ) (row below : List ℕ) : List ℕ :=
  lin3Ceil c d row (nextList 0 row) below

private theorem lin3Ceil_eq_zipWith (c d : ℕ) (xs rs ds : List ℕ) :
    lin3Ceil c d xs rs ds =
      (xs.zipWith (fun x right => (d - 2 * c) * x + c * right) rs).zipWith
        (fun subtotal down => ceilDiv (subtotal + c * down) d) ds := by
  induction xs generalizing rs ds with
  | nil => rfl
  | cons x xs ih =>
    cases rs <;> cases ds <;> simp [lin3Ceil, ih]

def step2WCeil (c d : ℕ) (xs : List (List ℕ)) : List (List ℕ) :=
  xs.zipWith (pairRowCeil c d) (nextList [] xs)

def step2Ceil (d : ℕ) := step2WCeil 1 d

private theorem nextList_getElem? {α : Type} (fallback : α) (xs : List α) (i : ℕ)
    (hi : i < xs.length) :
    (nextList fallback xs)[i]? = xs[min (i + 1) (xs.length - 1)]? := by
  rw [nextList, List.getElem?_append, List.length_tail]
  by_cases h : i < xs.length - 1
  · rw [if_pos h, List.getElem?_tail, Nat.min_eq_left (by omega)]
  · have he : i = xs.length - 1 := by omega
    rw [if_neg h, he, Nat.sub_self, Nat.min_eq_right (by omega)]
    have hl := List.getElem?_eq_getElem (l := xs) (i := xs.length - 1) (by omega)
    simp [List.getLast?_eq_getElem?, hl]

private theorem nextList_length {α : Type} (fallback : α) (xs : List α) (h : 0 < xs.length) :
    (nextList fallback xs).length = xs.length := by
  simp [nextList]
  omega

theorem step1Ceil_toArray (d : ℕ) (xs : List ℕ) (h : xs.length = 12) :
    (step1Ceil d xs).toArray = addSingle d xs.toArray := by
  apply Array.ext'
  apply List.ext_getElem?
  intro i
  simp only [Array.getElem?_toList, addSingle, Array.getElem?_ofFn]
  by_cases hi : i < 12
  · have hx : i < xs.length := by omega
    have hy : min (i + 1) (xs.length - 1) < xs.length := by omega
    have he : min (i + 1) 11 = min (i + 1) (xs.length - 1) := by rw [h]
    simp [step1Ceil, List.getElem?_zipWith, nextList_getElem? _ _ _ hx, hi, value1,
      Nat.min_eq_left (show i ≤ 11 by omega), he, List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hy]
  · have hx : xs.length ≤ i := by omega
    simp [step1Ceil, List.getElem?_zipWith, List.getElem?_eq_none hx, hi]

private theorem pairRowCeil_get (c d j : ℕ) (row below : List ℕ)
    (hr : row.length = 8) (hb : below.length = 8) (hj : j < 8) :
    (pairRowCeil c d row below)[j]? =
      some (ceilDiv ((d - 2 * c) * row[j]?.getD 0 + c * below[j]?.getD 0 +
        c * row[min (j + 1) 7]?.getD 0) d) := by
  have hi : j < row.length := by omega
  have hd : j < below.length := by omega
  have hh : min (j + 1) (row.length - 1) < row.length := by omega
  rw [pairRowCeil, lin3Ceil_eq_zipWith, List.getElem?_zipWith, List.getElem?_zipWith, nextList_getElem? _ _ _ hi,
    List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hd, List.getElem?_eq_getElem hh]
  have he : min (j + 1) (row.length - 1) = min (j + 1) 7 := by rw [hr]
  simp [← he, List.getElem?_eq_getElem hh, Nat.add_right_comm]

theorem step2WCeil_toArray (c d : ℕ) (xs : List (List ℕ))
    (h : xs.length = 8) (hRows : ∀ row ∈ xs, row.length = 8) :
    ((step2WCeil c d xs).map List.toArray).toArray =
      addWeightedPair c d (xs.map List.toArray).toArray := by
  apply Array.ext'
  apply List.ext_getElem?
  intro i
  simp only [Array.getElem?_toList, addWeightedPair, Array.getElem?_ofFn,
    List.getElem?_map, step2WCeil, List.getElem?_zipWith]
  by_cases hi : i < 8
  · have hx : i < xs.length := by omega
    have hy : min (i + 1) (xs.length - 1) < xs.length := by omega
    rw [dif_pos hi, nextList_getElem? _ _ _ hx, List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hy]
    simp only [Option.map_some, Option.bind_some, Option.some.injEq]
    apply Array.ext'
    apply List.ext_getElem?
    intro j
    simp only [Array.getElem?_toList, Array.getElem?_ofFn]
    have hr := hRows _ (List.getElem_mem (l := xs) (n := i) hx)
    have hb := hRows _ (List.getElem_mem (l := xs) (n := min (i + 1) (xs.length - 1)) hy)
    by_cases hj : j < 8
    · rw [dif_pos hj, pairRowCeil_get _ _ _ _ _ hr hb hj]
      have he : min (i + 1) 7 = min (i + 1) (xs.length - 1) := by rw [h]
      simp [value2, Nat.min_eq_left (show i ≤ 7 by omega), Nat.min_eq_left (show j ≤ 7 by omega),
        he, List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hy]
    · have hJ : xs[i].length ≤ j := by omega
      simp [hj, pairRowCeil, lin3Ceil_eq_zipWith, List.getElem?_zipWith, List.getElem?_eq_none hJ]
  · have hx : xs.length ≤ i := by omega
    simp [hi, List.getElem?_eq_none hx]

theorem step2Ceil_toArray (d : ℕ) (xs : List (List ℕ))
    (h : xs.length = 8) (hRows : ∀ row ∈ xs, row.length = 8) :
    ((step2Ceil d xs).map List.toArray).toArray = addPair d (xs.map List.toArray).toArray :=
  step2WCeil_toArray 1 d xs h hRows

def liftHot (k : ℕ) : ℕ := if k < 4 then k else 10

def valuesMonotone (V : Values) : Bool :=
  (List.range 11).all (fun a => decide (value1 V.single a ≤ value1 V.single (a + 1))) &&
    (List.range 11).all (fun k => pairAdjacencyCheck 24 k (V.atHot k))

def valuesSymm (V : Values) : Bool :=
  (List.range 11).all fun k => (List.range 8).all fun a => (List.range 8).all fun b =>
    decide (value2 (V.atHot k) a b = value2 (V.atHot k) b a)

def valuesHotLift4 (V : Values) : Bool :=
  (List.range' 4 6).all fun k => decide (V.atHot k = V.atHot 10)

theorem atHot_liftHot (V : Values) (h : valuesHotLift4 V = true) (k : ℕ) :
    V.atHot (liftHot k) = V.atHot k := by
  by_cases hk : k < 4
  · simp [liftHot, hk]
  · rw [liftHot, if_neg hk]
    by_cases h10 : 10 ≤ k
    · simp [Values.atHot, Nat.min_eq_right h10]
    · have hm : k ∈ List.range' 4 6 := by
        interval_cases k <;> decide
      exact (of_decide_eq_true (List.all_eq_true.mp h k hm)).symm

theorem valuesMonotone_pair (V : Values) (h : valuesMonotone V = true) (k : ℕ) :
    ∀ a b c d, a ≤ c → b ≤ d → value2 (V.atHot k) a b ≤ value2 (V.atHot k) c d := by
  simp only [valuesMonotone, Bool.and_eq_true] at h
  have hk : min k 10 < 11 := by omega
  have hc := List.all_eq_true.mp h.2 (min k 10) (List.mem_range.mpr hk)
  have he : V.atHot (min k 10) = V.atHot k := by simp [Values.atHot]
  rw [he] at hc
  intro a b c d hac hbd
  have hm := feasiblePairMonotone_of_check 24 (min k 10) _ hc
      (min a 7) (min b 7) (min c 7) (min d 7)
      (min_le_min_right _ hac) (min_le_min_right _ hbd)
      (Nat.min_le_right ..) (Nat.min_le_right ..) (by omega)
  simpa only [value2, Nat.min_assoc, Nat.min_self] using hm

private theorem coldCeil_le_warmCeil (x r : ℕ) :
    ceilDiv (124 * x + r) 124 ≤ ceilDiv (32 * x + r) 32 := by
  have cold : 124 * x + r + 124 - 1 = (r + 123) + x * 124 := by omega
  have warm : 32 * x + r + 32 - 1 = (r + 31) + x * 32 := by omega
  simp only [ceilDiv, cold, warm, Nat.add_mul_div_right _ _ (by decide : 0 < 124),
    Nat.add_mul_div_right _ _ (by decide : 0 < 32)]
  omega

theorem addPair_cold_le_warm (M : PairValues)
    (h : ∀ a b c d, a ≤ c → b ≤ d → value2 M a b ≤ value2 M c d)
    (a b : ℕ) : value2 (addPair 124 M) a b ≤ value2 (addPair 32 M) a b := by
  rw [value2_addPair, value2_addPair]
  have hr := h a b a (b + 1) le_rfl (Nat.le_succ _)
  have hd := h a b (a + 1) b (Nat.le_succ _) le_rfl
  let r := value2 M (a + 1) b + value2 M a (b + 1) - 2 * value2 M a b
  have hc : (124 - 2) * value2 M a b + value2 M (a + 1) b + value2 M a (b + 1) =
      124 * value2 M a b + r := by dsimp [r]; omega
  have hw : (32 - 2) * value2 M a b + value2 M (a + 1) b + value2 M a (b + 1) =
      32 * value2 M a b + r := by dsimp [r]; omega
  rw [hc, hw]
  exact coldCeil_le_warmCeil _ _

theorem addSingle_cold_le_warm (M : SingleValues)
    (h : ∀ a, value1 M a ≤ value1 M (a + 1))
    (a : ℕ) : value1 (addSingle 124 M) a ≤ value1 (addSingle 32 M) a := by
  rw [value1_addSingle, value1_addSingle]
  have ha := h a
  let r := value1 M (a + 1) - value1 M a
  have hc : (124 - 1) * value1 M a + value1 M (a + 1) = 124 * value1 M a + r := by
    dsimp [r]
    omega
  have hw : (32 - 1) * value1 M a + value1 M (a + 1) = 32 * value1 M a + r := by
    dsimp [r]
    omega
  rw [hc, hw]
  exact coldCeil_le_warmCeil _ _

theorem addPair_preserves_monotone (d : ℕ) (M : PairValues)
    (h : ∀ a b c e, a ≤ c → b ≤ e → value2 M a b ≤ value2 M c e) :
    ∀ a b c e, a ≤ c → b ≤ e → value2 (addPair d M) a b ≤ value2 (addPair d M) c e := by
  intro a b c e hac hbe
  rw [value2_addPair, value2_addPair]
  exact ceilDiv_mono (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left _ (h _ _ _ _ hac hbe))
      (h _ _ _ _ (Nat.succ_le_succ hac) hbe))
    (h _ _ _ _ hac (Nat.succ_le_succ hbe)))

private theorem iter_swap_step {α : Type} (f : α → α) (n : ℕ) (x : α) :
    iter f n (f x) = f (iter f n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (f x)

private theorem iter_replace_tail {α : Type} (F G : α → α) (R : α → α → Prop)
    (P : α → Prop) (hF : ∀ x, P x → P (F x))
    (hFG : ∀ x, P x → R (F x) (G x))
    (hG : ∀ x y, R x y → R (G x) (G y))
    (hRefl : ∀ x, R x x) (hTrans : ∀ x y z, R x y → R y z → R x z)
    (x : α) (hx : P x) (n l h : ℕ) (hl : l ≤ n) (hh : h ≤ l) :
    R (iter G h (iter F (n - h) x)) (iter G l (iter F (n - l) x)) := by
  have coldOK (r : ℕ) (y : α) (hy : P y) : P (iter F r y) := by
    induction r generalizing y with
    | zero => exact hy
    | succ r ih => exact ih (F y) (hF y hy)
  have warmMono (r : ℕ) (y z : α) (hy : R y z) : R (iter G r y) (iter G r z) := by
    induction r generalizing y z with
    | zero => exact hy
    | succ r ih => exact ih _ _ (hG _ _ hy)
  induction l with
  | zero =>
    have he : h = 0 := by omega
    subst h
    exact hRefl _
  | succ l ih =>
    by_cases he : h = l + 1
    · subst h
      exact hRefl _
    · have hle : h ≤ l := by omega
      refine hTrans _ _ _ (ih (by omega) hle) ?_
      have hn : n - l = n - (l + 1) + 1 := by omega
      rw [hn]
      change R (iter G l (iter F (n - (l + 1)) (F x)))
        (iter G l (G (iter F (n - (l + 1)) x)))
      rw [iter_swap_step]
      exact warmMono _ _ _ (hFG _ (coldOK _ _ hx))

theorem pairWarmLift (M : PairValues)
    (hM : ∀ a b c d, a ≤ c → b ≤ d → value2 M a b ≤ value2 M c d)
    (n l h : ℕ) (hl : l ≤ n) (hh : h ≤ l) (a b : ℕ) :
    value2 (iter (addPair 32) h (iter (addPair 124) (n - h) M)) a b ≤
      value2 (iter (addPair 32) l (iter (addPair 124) (n - l) M)) a b := by
  exact iter_replace_tail (addPair 124) (addPair 32)
    (fun X Y => ∀ i j, value2 X i j ≤ value2 Y i j)
    (fun X => ∀ i j k m, i ≤ k → j ≤ m → value2 X i j ≤ value2 X k m)
    (addPair_preserves_monotone 124) addPair_cold_le_warm
    (fun X Y h i j => iter_addPair_mono 32 1 X Y h i j)
    (fun _ _ _ => le_rfl) (fun _ _ _ h₁ h₂ i j => le_trans (h₁ i j) (h₂ i j))
    M hM n l h hl hh a b

theorem valuesMonotone_single (V : Values) (hV : valuesMonotone V = true) (a : ℕ) :
    value1 V.single a ≤ value1 V.single (a + 1) := by
  simp only [valuesMonotone, Bool.and_eq_true] at hV
  by_cases ha : a < 11
  · exact of_decide_eq_true (List.all_eq_true.mp hV.1 a (List.mem_range.mpr ha))
  · have h₁ : min a 11 = 11 := Nat.min_eq_right (by omega)
    have h₂ : min (a + 1) 11 = 11 := Nat.min_eq_right (by omega)
    simp only [value1, h₁, h₂, le_refl]

private theorem addSingle_value_mono (d : ℕ) (X Y : SingleValues)
    (h : ∀ i, value1 X i ≤ value1 Y i) (i : ℕ) :
    value1 (addSingle d X) i ≤ value1 (addSingle d Y) i := by
  rw [value1_addSingle, value1_addSingle]
  exact ceilDiv_mono (Nat.add_le_add (Nat.mul_le_mul_left _ (h i)) (h (i + 1)))

theorem singleWarmLift (M : SingleValues) (hM : ∀ i, value1 M i ≤ value1 M (i + 1))
    (n l h : ℕ) (hl : l ≤ n) (hh : h ≤ l) (a : ℕ) :
    value1 (iter (addSingle 32) h (iter (addSingle 124) (n - h) M)) a ≤
      value1 (iter (addSingle 32) l (iter (addSingle 124) (n - l) M)) a := by
  have preserve (X : SingleValues) (hX : ∀ i, value1 X i ≤ value1 X (i + 1)) (i : ℕ) :
      value1 (addSingle 124 X) i ≤ value1 (addSingle 124 X) (i + 1) := by
    rw [value1_addSingle, value1_addSingle]
    exact ceilDiv_mono (Nat.add_le_add (Nat.mul_le_mul_left _ (hX i)) (hX (i + 1)))
  exact iter_replace_tail (addSingle 124) (addSingle 32)
    (fun X Y => ∀ i, value1 X i ≤ value1 Y i)
    (fun X => ∀ i, value1 X i ≤ value1 X (i + 1))
    preserve addSingle_cold_le_warm (addSingle_value_mono 32)
    (fun _ _ => le_rfl) (fun _ _ _ h₁ h₂ i => le_trans (h₁ i) (h₂ i))
    M hM n l h hl hh a

def liftedWarm (q s d h : ℕ) : ℕ :=
  if s = 0 then 0 else min (liftHot h) (q - d)

def liftWindows (q s : ℕ) (W : Windows) : Windows :=
  ⟨fun d h a => W.extraSingle d (liftedWarm q s d h) a,
   fun k d h a b => W.extraPair k d (liftedWarm q s d h) a b,
   W.saturatedSingle, W.saturatedPair⟩

private theorem liftedWarm_le (q s d h : ℕ) :
    liftedWarm q s d h ≤ (if s = 0 then 0 else min 10 (q - d)) := by
  unfold liftedWarm liftHot
  split <;> try omega
  split <;> omega

private theorem le_liftedWarm (q s d h : ℕ)
    (hh : h ≤ (if s = 0 then 0 else min 10 (q - d))) :
    h ≤ liftedWarm q s d h := by
  unfold liftedWarm liftHot
  split at hh <;> rename_i hs <;> simp only [hs, if_true, if_false]
  · omega
  · split <;> omega

theorem exactWindows_le_liftWindows (q s : ℕ) (V : Values) (hV : V.pair.size = 11)
    (hM : valuesMonotone V = true) (W : Windows) (hW : WindowLE q s (exactWindows q s V) W) :
    WindowLE q s (exactWindows q s V) (liftWindows q s W) := by
  refine ⟨?_, ?_, hW.satSingle, hW.satPair⟩
  · intro d h a hd hh
    refine le_trans ?_ (hW.single d _ a hd (liftedWarm_le q s d h))
    rw [exact_extraSingle_eq q s V d h a hd hh, exact_extraSingle_eq q s V d _ a hd (liftedWarm_le q s d h)]
    by_cases hs : s = 0
    · have hzero : h = 0 := by simpa [hs] using hh
      simp [liftedWarm, hs, hzero]
    · have hle : liftedWarm q s d h ≤ q - d := by
        have := liftedWarm_le q s d h
        simp only [hs, if_false] at this
        omega
      simp only [hs, if_false]
      exact singleWarmLift V.single (valuesMonotone_single V hM) _ _ _ hle (le_liftedWarm q s d h hh) a
  · intro k d h a b hd hh
    refine le_trans ?_ (hW.pair k d _ a b hd (liftedWarm_le q s d h))
    rw [exact_extraPair_eq q s V hV k d h a b hd hh,
      exact_extraPair_eq q s V hV k d _ a b hd (liftedWarm_le q s d h)]
    by_cases hs : s = 0
    · have hzero : h = 0 := by simpa [hs] using hh
      simp [liftedWarm, hs, hzero]
    · have hle : liftedWarm q s d h ≤ q - d := by
        have := liftedWarm_le q s d h
        simp only [hs, if_false] at this
        omega
      simp only [hs, if_false]
      exact pairWarmLift (V.atHot k) (valuesMonotone_pair V hM k) _ _ _ hle (le_liftedWarm q s d h hh) a b

theorem valuesSymm_pair (V : Values) (h : valuesSymm V = true) (k a b : ℕ) :
    value2 (V.atHot k) a b = value2 (V.atHot k) b a := by
  have hh := List.all_eq_true.mp h (min k 10) (List.mem_range.mpr (by omega))
  have ha := List.all_eq_true.mp hh (min a 7) (List.mem_range.mpr (by omega))
  have hab := of_decide_eq_true (List.all_eq_true.mp ha (min b 7) (List.mem_range.mpr (by omega)))
  simpa only [Values.atHot, value2, Nat.min_assoc, Nat.min_self] using hab

private theorem countSum_eq (n : ℕ) (f : ℕ → ℕ) : countSum n f = ∑ i ∈ Finset.Icc 1 n, f i := by
  induction n with
  | zero => simp [countSum]
  | succ n ih =>
    unfold countSum
    rw [List.range'_concat, List.map_append, List.sum_append]
    have he : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    change countSum n f + _ = _
    rw [ih, he, Finset.sum_insert (by simp)]
    simp [Nat.add_comm]

private theorem countSumZero_eq (n : ℕ) (f : ℕ → ℕ) : countSumZero n f = ∑ i ∈ Finset.range (n + 1), f i := by
  rw [countSumZero, ← ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.finset_sum_range_list]

theorem layerPairBranches_swap (T : LocalTables) (q s k n m : ℕ) (W : Windows)
    (hPair : ∀ k d h a b, W.extraPair k d h a b = W.extraPair k d h b a)
    (hSat : ∀ k d a b, W.saturatedPair k d a b = W.saturatedPair k d b a) :
    layerPairBranches T q s W k n m = layerPairBranches T q s W k m n := by
  unfold layerPairBranches
  have h₀ : (m = 0 ∨ n = 0 ∨ q < m + n) ↔ (n = 0 ∨ m = 0 ∨ q < n + m) := by omega
  have h₁ : (m = 7 ∧ n = 7) ↔ (n = 7 ∧ m = 7) := and_comm
  have h₂ : (m = 7 ∨ n = 7) ↔ (n = 7 ∨ m = 7) := or_comm
  simp only [h₀, h₁, h₂]
  split <;> try rfl
  split <;> try rfl
  rename_i hBoth
  split
  · rename_i hOne
    have equiv (v w j : ℕ) :
        (if n = 7 then W.saturatedPair j (q - min n m) w v
          else W.saturatedPair j (q - min n m) v w) =
        (if m = 7 then W.saturatedPair j (q - min m n) w v
          else W.saturatedPair j (q - min m n) v w) := by
      rw [Nat.min_comm m n]
      split <;> split <;> first | rfl | apply hSat
    simp only [equiv, Nat.min_comm m n]
  · have hAdd : m + n = n + m := Nat.add_comm _ _
    simp only [hAdd, countSum_eq,
      countSumZero_eq]
    apply congrArg₂ Prod.mk
    · congr 2
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
        rw [Nat.mul_comm (T.single n w), Nat.add_comm w v]
      · congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [Nat.mul_comm (T.cross n w y), hPair _ _ _ (w + x) (v + y)]
        rw [show n + m - w - v - y - x = n + m - v - w - x - y by omega]
    · congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
      rw [Nat.mul_comm (T.single n w), hPair _ _ _ w v]
      rw [show n + m - w - v = n + m - v - w by omega]

abbrev PairList := List (List ℕ)

def pairList (M : PairValues) : PairList :=
  (List.range 8).map fun a => (List.range 8).map fun b => value2 M a b

def singleList (M : SingleValues) : List ℕ :=
  (List.range 12).map fun a => value1 M a

def readPairList (M : PairList) (a b : ℕ) : ℕ :=
  (M.getD (min a 7) []).getD (min b 7) 0

def readSingleList (M : List ℕ) (a : ℕ) : ℕ :=
  M.getD (min a 11) 0

theorem readPairList_pairList (M : PairValues) (a b : ℕ) :
    readPairList (pairList M) a b = value2 M a b := by
  have ha : min a 7 < 8 := by omega
  have hb : min b 7 < 8 := by omega
  simp [readPairList, pairList, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, ha, hb,
    value2, Nat.min_assoc, Nat.min_self]

theorem readSingleList_singleList (M : SingleValues) (a : ℕ) :
    readSingleList (singleList M) a = value1 M a := by
  have ha : min a 11 < 12 := by omega
  simp [readSingleList, singleList, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, ha,
    value1, Nat.min_assoc, Nat.min_self]

private theorem pairList_step (c d : ℕ) (M : PairValues) :
    step2WCeil c d (pairList M) = pairList (addWeightedPair c d M) := by
  apply List.ext_getElem?
  intro i
  simp only [step2WCeil, List.getElem?_zipWith]
  by_cases hi : i < 8
  · have hi' : i < (pairList M).length := by simpa [pairList]
    rw [nextList_getElem? _ _ _ hi']
    have hh : min (i + 1) 7 < 8 := by omega
    simp only [pairList, List.length_map, List.length_range, List.getElem?_map, List.getElem?_range,
      hi, hh, ↓reduceIte, Option.map_some, Option.some.injEq]
    apply List.ext_getElem?
    intro j
    by_cases hj : j < 8
    · rw [pairRowCeil_get _ _ _ _ _ (by simp) (by simp) hj]
      have hJ : min (j + 1) 7 < 8 := by omega
      simp only [List.getElem?_map, List.getElem?_range, hj, hJ, ↓reduceIte, Option.map_some,
        Option.getD_some, value2_addWeightedPair, Option.some.injEq]
      have hLeft : value2 M (min (i + 1) 7) j = value2 M (i + 1) j := by simp [value2]
      have hRight : value2 M i (min (j + 1) 7) = value2 M i (j + 1) := by simp [value2]
      rw [hLeft, hRight]
    · have hJ : 8 ≤ j := by omega
      simp [pairRowCeil, lin3Ceil_eq_zipWith, List.getElem?_zipWith, List.getElem?_map, List.getElem?_range, hj, hJ]
  · simp [pairList, List.getElem?_map, List.getElem?_range, hi]

private theorem singleList_step (d : ℕ) (M : SingleValues) :
    step1Ceil d (singleList M) = singleList (addSingle d M) := by
  apply List.ext_getElem?
  intro i
  simp only [step1Ceil, List.getElem?_zipWith]
  by_cases hi : i < 12
  · have hi' : i < (singleList M).length := by simpa [singleList]
    rw [nextList_getElem? _ _ _ hi']
    have hh : min (i + 1) 11 < 12 := by omega
    simp only [singleList, List.length_map, List.length_range, List.getElem?_map, List.getElem?_range,
      hi, hh, ↓reduceIte, Option.map_some, Option.some.injEq, value1_addSingle]
    simp [value1]
  · simp [singleList, List.getElem?_map, List.getElem?_range, hi]

private theorem iter_list {α β : Type} (f : α → α) (g : β → β) (toList : α → β)
    (hf : ∀ x, g (toList x) = toList (f x)) (n : ℕ) (x : α) :
    iter g n (toList x) = toList (iter f n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [iter, iter, hf, ih]

theorem pairList_iter (c d n : ℕ) (M : PairValues) :
    iter (step2WCeil c d) n (pairList M) = pairList (iter (addWeightedPair c d) n M) :=
  iter_list _ _ _ (pairList_step c d) n M

theorem singleList_iter (d n : ℕ) (M : SingleValues) :
    iter (step1Ceil d) n (singleList M) = singleList (iter (addSingle d) n M) :=
  iter_list _ _ _ (singleList_step d) n M

private theorem scanRev_after {α : Type} (f : α → α) (n i : ℕ) (x : α) (acc : List α) :
    (scanRev f n x acc)[n + 1 + i]? = acc[i]? := by
  induction n generalizing i x acc with
  | zero => simp [scanRev, Nat.add_comm]
  | succ n ih =>
    rw [scanRev, show n + 1 + 1 + i = n + 1 + (i + 1) by omega, ih]
    rfl

private theorem scanRev_get {α : Type} (f : α → α) (n i : ℕ) (x : α) (acc : List α)
    (hi : i ≤ n) : (scanRev f n x acc)[i]? = some (iter f (n - i) x) := by
  induction n generalizing x acc with
  | zero =>
    have : i = 0 := by omega
    subst i
    rfl
  | succ n ih =>
    by_cases hn : i ≤ n
    · have he : n + 1 - i = (n - i) + 1 := by omega
      rw [scanRev, ih _ _ hn, he, iter]
    · have he : i = n + 1 := by omega
      subst i
      rw [scanRev, show n + 1 = n + 1 + 0 by rfl, scanRev_after]
      simp [iter]

private def warmDepth (q s d slot : ℕ) : ℕ :=
  if s = 0 then 0 else min (if slot = 4 then 10 else slot) (q - d)

private def warmSlot (h : ℕ) : ℕ := min h 4

private theorem warmDepth_warmSlot (q s d h : ℕ) :
    warmDepth q s d (warmSlot h) = liftedWarm q s d h := by
  by_cases hh : h < 4
  · have hne : h ≠ 4 := by omega
    simp [warmDepth, warmSlot, liftedWarm, liftHot, hh, hne, Nat.min_eq_left (show h ≤ 4 by omega)]
  · simp [warmDepth, warmSlot, liftedWarm, liftHot, hh, Nat.min_eq_right (show 4 ≤ h by omega)]

private def sliceIndex (slot : ℕ) : ℕ := if slot = 4 then 10 else slot

private theorem sliceIndex_slot (k : ℕ) : sliceIndex (min k 4) = liftHot k := by
  by_cases hk : k < 4
  · have hne : k ≠ 4 := by omega
    simp [sliceIndex, liftHot, hk, hne, Nat.min_eq_left (show k ≤ 4 by omega)]
  · simp [sliceIndex, liftHot, hk, Nat.min_eq_right (show 4 ≤ k by omega)]

private def materializeMixed {α : Type} (cold warm : α → α) (q s steps : ℕ) (V : α) (empty : α) :
    List (List α) :=
  let states := scanRev cold steps V []
  (List.range 13).map fun d =>
    (List.range (if s = 0 then 1 else 5)).map fun slot =>
      let h := warmDepth q s d slot
      iter warm h (states[min (d + h) steps]?.getD empty)

private def materializeSaturated {α : Type} (step : α → α) (steps : ℕ) (V : α) : List α :=
  scanRev step steps V []

structure ListWindows where
  single : List (List (List ℕ))
  pair : List (List (List PairList))
  satSingle : List (List ℕ)
  satPair : List (List PairList)
  deriving DecidableEq

def ListWindows.extraSingleAt (W : ListWindows) (s d h : ℕ) : List ℕ :=
  (W.single.getD d []).getD (if s = 0 then 0 else warmSlot h) []

def ListWindows.extraPairAt (W : ListWindows) (s k d h : ℕ) : PairList :=
  ((W.pair.getD (min k 4) []).getD d []).getD (if s = 0 then 0 else warmSlot h) []

def ListWindows.satSingleAt (W : ListWindows) (q n : ℕ) : List ℕ :=
  W.satSingle.getD (q - n) []

def ListWindows.satPairAt (W : ListWindows) (q k n : ℕ) : PairList :=
  (W.satPair.getD (min k 4) []).getD (q - n) []

def ListWindows.toWindows (W : ListWindows) (q s : ℕ) : Windows :=
  ⟨fun d h a => readSingleList (W.extraSingleAt s d h) a,
    fun k d h a b => readPairList (W.extraPairAt s k d h) (min a b) (max a b),
    fun n a => readSingleList (W.satSingleAt q n) a,
    fun k n a b => readPairList (W.satPairAt q k n) (min a b) (max a b)⟩

private def weightedSteps (q : ℕ) : ℕ := if 18 ≤ q then 12 else q

private def weightedSeed (q : ℕ) (M : PairValues) : PairValues :=
  if 18 ≤ q then pairFastJumpFromMass (q - 12) (cappedWeightedPairMass 3 448 (q - 12)) M else M

private theorem iter_split {α : Type} (f : α → α) (j k : ℕ) (x : α) :
    iter f (j + k) x = iter f j (iter f k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact ih (f x)

private theorem weightedCold_le (q d : ℕ) (hd : d ≤ 12) (M : PairValues) (a b : ℕ) :
    value2 (iter (addWeightedPair 3 448) (q - d) M) a b ≤
      value2 (iter (addWeightedPair 3 448) (weightedSteps q - d) (weightedSeed q M)) a b := by
  by_cases hq : 18 ≤ q
  · have hn : q - d = (12 - d) + (q - 12) := by omega
    rw [weightedSteps, weightedSeed, if_pos hq, if_pos hq, hn, iter_split]
    exact iter_weighted_mono 3 448 _ (iter_le_weightedJump 3 448 _ (by decide)
      (by decide) (by omega) M) a b
  · simp [weightedSteps, weightedSeed, hq]

structure ListPairSeeds where
  cold : List PairList
  saturated : List PairList
  deriving DecidableEq

def computeListPairSeeds (q s : ℕ) (V : Values) : ListPairSeeds :=
  let pairColdMass := cappedPairMass 124 (q - 22)
  let pairSatMass := cappedPairMass 32 (q - 6)
  let jump (d n : ℕ) (mass : CappedPairMass) (M : PairValues) :=
    if n < 6 then pairFastJump d n M else pairFastJumpFromMass n mass M
  ⟨(List.range 5).map fun slot =>
      let M := V.atHot (sliceIndex slot)
      let seed := if s = 0 then weightedSeed q M else
        if q ≤ 22 then M else jump 124 (q - 22) pairColdMass M
      pairList seed,
   (List.range 5).map fun slot =>
      let M := V.atHot (sliceIndex slot)
      let seed := if q ≤ 6 then M else jump 32 (q - 6) pairSatMass M
      pairList seed⟩

def computeListWindowsFromSeeds (q s : ℕ) (V : Values) (seeds : ListPairSeeds) : ListWindows :=
  let coldSteps := if s = 0 then weightedSteps q else min q 22
  let satSteps := min q 6
  let cold := if s = 0 then step2WCeil 3 448 else step2Ceil 124
  let pairCold := seeds.cold.map (fun M => materializeMixed cold (step2Ceil 32) q s coldSteps M [])
  let pairSat := seeds.saturated.map (materializeSaturated (step2Ceil 32) satSteps)
  ⟨materializeMixed (step1Ceil (if s = 0 then 160 else 124)) (step1Ceil 32) q s q (singleList V.single) [],
   pairCold, materializeSaturated (step1Ceil 32) q (singleList V.single), pairSat⟩

def computeListWindows (q s : ℕ) (V : Values) : ListWindows :=
  computeListWindowsFromSeeds q s V (computeListPairSeeds q s V)

private theorem materializeMixed_get {α : Type} (cold warm : α → α) (q s steps : ℕ)
    (V empty : α) (d slot : ℕ) (hd : d ≤ 12) (hs : slot < (if s = 0 then 1 else 5)) :
    (((materializeMixed cold warm q s steps V empty)[d]?.getD [])[slot]?).getD empty =
      iter warm (warmDepth q s d slot) (iter cold (steps - d - warmDepth q s d slot) V) := by
  have hd' : d < 13 := by omega
  have ht : min (d + warmDepth q s d slot) steps ≤ steps := Nat.min_le_right .. 
  simp only [materializeMixed, List.getElem?_map, List.getElem?_range, hd', hs, ↓reduceIte,
    Option.map_some, Option.getD_some, scanRev_get _ _ _ _ _ ht]
  congr 2
  omega

private theorem slot_lt (s h : ℕ) : (if s = 0 then 0 else warmSlot h) < (if s = 0 then 1 else 5) := by
  unfold warmSlot
  split <;> omega

private theorem warmDepth_slot (q s d h : ℕ) :
    warmDepth q s d (if s = 0 then 0 else warmSlot h) = liftedWarm q s d h := by
  by_cases hs : s = 0
  · simp [warmDepth, liftedWarm, hs]
  · simpa only [hs, if_false] using warmDepth_warmSlot q s d h

private theorem value2_iter_swap (c d n : ℕ) (M : PairValues)
    (h : ∀ a b, value2 M a b = value2 M b a) (a b : ℕ) :
    value2 (iter (addWeightedPair c d) n M) a b = value2 (iter (addWeightedPair c d) n M) b a := by
  induction n generalizing M with
  | zero => exact h a b
  | succ n ih =>
    apply ih
    intro x y
    rw [value2_addWeightedPair, value2_addWeightedPair, h x y, h (x + 1) y, h x (y + 1)]
    rw [Nat.add_right_comm]

private theorem oriented_le {f g : ℕ → ℕ → ℕ} (h : ∀ a b, f a b ≤ g a b)
    (hs : ∀ a b, f a b = f b a) (a b : ℕ) :
    f a b ≤ g (min a b) (max a b) := by
  by_cases hab : a ≤ b
  · simpa only [Nat.min_eq_left hab, Nat.max_eq_right hab] using h a b
  · have hba : b ≤ a := by omega
    rw [Nat.min_eq_right hba, Nat.max_eq_left hba, hs a b]
    exact h b a

private theorem listWindows_single (q s : ℕ) (V : Values) (d h a : ℕ) (hd : d ≤ 12) :
    ((computeListWindows q s V).toWindows q s).extraSingle d h a =
      (liftWindows q s (fastWindows q s V)).extraSingle d h a := by
  simp only [ListWindows.toWindows, ListWindows.extraSingleAt, ListWindows.extraPairAt,
    ListWindows.satSingleAt, ListWindows.satPairAt, List.getD_eq_getElem?_getD, computeListWindows, computeListWindowsFromSeeds, computeListPairSeeds, materializeMixed_get _ _ _ _ _ _ _ _ _
    hd (slot_lt s h), warmDepth_slot, singleList_iter, readSingleList_singleList, liftWindows, fastWindows]
  rw [exact_extraSingle_eq q s V d _ a hd (liftedWarm_le q s d h)]

private theorem listWindows_satSingle (q s : ℕ) (V : Values) (n a : ℕ) (hn : n ≤ q) :
    ((computeListWindows q s V).toWindows q s).saturatedSingle n a =
      (fastWindows q s V).saturatedSingle n a := by
  have he : q - (q - n) = n := by omega
  simp only [ListWindows.toWindows, ListWindows.extraSingleAt, ListWindows.extraPairAt,
    ListWindows.satSingleAt, ListWindows.satPairAt, List.getD_eq_getElem?_getD, computeListWindows, computeListWindowsFromSeeds, computeListPairSeeds, materializeSaturated,
    scanRev_get _ _ _ _ _ (Nat.sub_le q n), Option.getD_some, he, singleList_iter,
    readSingleList_singleList, fastWindows]
  rw [exact_satSingle_eq q s V n a hn]

private theorem listWindows_pair (q s : ℕ) (V : Values)
    (hFlat : valuesHotLift4 V = true) (k d h a b : ℕ) (hd : d ≤ 12) :
    ((computeListWindows q s V).toWindows q s).extraPair k d h a b =
      if s = 0 then
        value2 (iter (addWeightedPair 3 448) (weightedSteps q - d) (weightedSeed q (V.atHot k))) (min a b) (max a b)
      else (liftWindows q s (fastWindows q s V)).extraPair k d h (min a b) (max a b) := by
  have hk : min k 4 < 5 := by omega
  have hk' : min k 10 < 11 := by omega
  have hEq : V.atHot (min k 10) = V.atHot k := by simp [Values.atHot]
  simp only [ListWindows.toWindows, ListWindows.extraSingleAt, ListWindows.extraPairAt,
    ListWindows.satSingleAt, ListWindows.satPairAt, List.getD_eq_getElem?_getD, computeListWindows, computeListWindowsFromSeeds, computeListPairSeeds, List.getElem?_map, List.getElem?_range, hk,
    ↓reduceIte, Option.map_some, Option.getD_some, sliceIndex_slot, atHot_liftHot _ hFlat,
    materializeMixed_get _ _ _ _ _ _ _ _ _ hd (slot_lt s h), warmDepth_slot, liftWindows]
  by_cases hs : s = 0
  · simp only [hs, if_true, liftedWarm, Nat.sub_zero, iter, pairList_iter, readPairList_pairList]
  · simp only [hs, if_false, false_or, step2Ceil, pairList_iter, readPairList_pairList]
    simp only [fastWindows_eq_fromSeeds, fastWindowsFromSeeds, fastPairSeeds, hs, if_false, false_or,
      Array.getElem?_map, Array.getElem?_ofFn, hk', ↓reduceDIte, Option.map_some, Option.getD_some, hEq,
      pairFastJumpCached]
    have dh : liftedWarm q s d h ≤ (if s = 0 then 0 else min 10 (min q 22 - d)) := by
      have hh := liftedWarm_le q s d h
      simp only [hs, if_false] at hh ⊢
      omega
    rw [mixedWindows_eq _ _ _ _ _ _ _ hd dh, iterates_getElem? _ _ _ _ (by omega), Option.getD_some]
    rfl

private theorem listWindows_satPair (q s : ℕ) (V : Values)
    (hFlat : valuesHotLift4 V = true) (k n a b : ℕ) (hlo : q - 6 ≤ n) (hhi : n ≤ q) :
    ((computeListWindows q s V).toWindows q s).saturatedPair k n a b =
      (fastWindows q s V).saturatedPair k n (min a b) (max a b) := by
  have hk : min k 4 < 5 := by omega
  have hk' : min k 10 < 11 := by omega
  have hEq : V.atHot (min k 10) = V.atHot k := by simp [Values.atHot]
  have hi : q - n ≤ min q 6 := by omega
  have he : min q 6 - (q - n) = n - (q - 6) := by omega
  simp only [ListWindows.toWindows, ListWindows.extraSingleAt, ListWindows.extraPairAt,
    ListWindows.satSingleAt, ListWindows.satPairAt, List.getD_eq_getElem?_getD, computeListWindows, computeListWindowsFromSeeds, computeListPairSeeds, List.getElem?_map, List.getElem?_range, hk,
    ↓reduceIte, Option.map_some, Option.getD_some, sliceIndex_slot, atHot_liftHot _ hFlat,
    materializeSaturated, scanRev_get _ _ _ _ _ hi, he, step2Ceil, pairList_iter, readPairList_pairList,
    fastWindows, Array.getElem?_ofFn, hk', ↓reduceDIte, Option.getD_some, hEq]
  by_cases hq : q ≤ 6
  · have h₀ : q - 6 = 0 := by omega
    simp only [fastSaturatedWindows, hq, if_true, h₀, Nat.sub_zero,
      iterates_getElem? _ _ _ _ hhi, Option.getD_some]
    rfl
  · have h₆ : n - (q - 6) ≤ 6 := by omega
    simp only [fastSaturatedWindows, hq, if_false, pairFastJumpCached,
      iterates_getElem? _ _ _ _ h₆, Option.getD_some]
    rfl

set_option maxHeartbeats 1500000 in
theorem computeListWindows_sound (q s : ℕ) (V : Values)
    (hV : V.pair.size = 11) (hMono : valuesMonotone V = true)
    (hSymm : valuesSymm V = true) (hFlat : valuesHotLift4 V = true) :
    WindowLE q s (exactWindows q s V) ((computeListWindows q s V).toWindows q s) := by
  have hW := exactWindows_le_liftWindows q s V hV hMono _ (exactWindows_le_fast q s V hV)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d h a hd hh
    rw [listWindows_single q s V d h a hd]
    exact hW.single d h a hd hh
  · intro k d h a b hd hh
    rw [listWindows_pair q s V hFlat k d h a b hd]
    have inputSwap := valuesSymm_pair V hSymm k
    by_cases hs : s = 0
    · have hzero : h = 0 := by simpa [hs] using hh
      simp only [if_pos hs]
      refine oriented_le (f := (exactWindows q s V).extraPair k d h) ?_ ?_ a b
      · intro x y
        rw [exact_extraPair_eq q s V hV k d h x y hd hh]
        simpa only [hs, if_true, hzero, Nat.sub_zero, iter] using weightedCold_le q d hd (V.atHot k) x y
      · intro x y
        rw [exact_extraPair_eq q s V hV k d h x y hd hh, exact_extraPair_eq q s V hV k d h y x hd hh]
        simpa only [hs, if_true, hzero, Nat.sub_zero, iter] using
          value2_iter_swap 3 448 (q - d) _ inputSwap x y
    · rw [if_neg hs]
      refine oriented_le (hW.pair k d h · · hd hh) ?_ a b
      intro x y
      rw [exact_extraPair_eq q s V hV k d h x y hd hh, exact_extraPair_eq q s V hV k d h y x hd hh]
      simp only [hs, if_false]
      exact value2_iter_swap 1 32 h _ (value2_iter_swap 1 124 _ _ inputSwap) x y
  · intro n a hlo hhi
    rw [listWindows_satSingle q s V n a hhi]
    exact hW.satSingle n a hlo hhi
  · intro k n a b hlo hhi
    rw [listWindows_satPair q s V hFlat k n a b hlo hhi]
    apply oriented_le (f := (exactWindows q s V).saturatedPair k n)
      (g := (fastWindows q s V).saturatedPair k n) (a := a) (b := b)
    · intro x y
      exact (exactWindows_le_fast q s V hV).satPair k n x y hlo hhi
    · intro x y
      rw [exact_satPair_eq q s V hV k n x y hhi, exact_satPair_eq q s V hV k n y x hhi]
      exact value2_iter_swap 1 32 n _ (valuesSymm_pair V hSymm k) x y

open BgsRhoTables (v5LocalTables)

private def compactSlot (s k : ℕ) : ℕ := if s = 0 then 0 else min k 4

private theorem slot_clamped (q s k d : ℕ) :
    (if s = 0 then 0 else warmSlot (if s = 0 then 0 else min k (q - d))) =
      (if s = 0 then 0 else warmSlot (if s = 0 then 0 else min (sliceIndex (compactSlot s k)) (q - d))) := by
  by_cases hs : s = 0
  · simp [hs]
  · simp only [hs, if_false, compactSlot, sliceIndex_slot, warmSlot, liftHot]
    split <;> omega

private theorem list_layer_slot (q s k n m : ℕ) (W : ListWindows) :
    layerBranchesWithStencil v5Stencil q s (W.toWindows q s) k n m =
      layerBranchesWithStencil v5Stencil q s (W.toWindows q s) (sliceIndex (compactSlot s k)) n m := by
  simp only [layerBranchesWithStencil_eq _ v5Stencil_eq, layerPairBranches]
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  simp only [ListWindows.toWindows, ListWindows.extraSingleAt, ListWindows.extraPairAt, slot_clamped q s k (n + m)]

private theorem list_layer_swap (q s k n m : ℕ) (W : ListWindows) :
    layerBranchesWithStencil v5Stencil q s (W.toWindows q s) k n m =
      layerBranchesWithStencil v5Stencil q s (W.toWindows q s) k m n := by
  simp only [layerBranchesWithStencil_eq _ v5Stencil_eq]
  apply layerPairBranches_swap
  · intros
    simp only [ListWindows.toWindows, Nat.min_comm, Nat.max_comm]
  · intros
    simp only [ListWindows.toWindows, Nat.min_comm, Nat.max_comm]

private def triangle (f : ℕ → ℕ → ℕ × ℕ) : List (List (ℕ × ℕ)) :=
  (List.range 8).map fun a => (List.range' a (8 - a)).map (f a)

def expandTriangle (T : List (List (ℕ × ℕ))) : Array (Array (ℕ × ℕ)) :=
  ((List.range 8).map fun a => ((List.range 8).map fun b =>
    ((T[min a b]?.getD [])[max a b - min a b]?).getD (0, 0)).toArray).toArray

private theorem expandTriangle_eq (f : ℕ → ℕ → ℕ × ℕ) (hs : ∀ a b, f a b = f b a) :
    expandTriangle (triangle f) = Array.ofFn (fun a : Fin 8 => Array.ofFn (fun b : Fin 8 => f a b)) := by
  apply Array.ext'
  apply List.ext_getElem?
  intro a
  simp only [Array.getElem?_toList, expandTriangle, List.getElem?_toArray, List.getElem?_map, List.getElem?_range, Array.getElem?_ofFn]
  by_cases ha : a < 8
  · simp only [List.getElem?_range, ha, ↓reduceDIte, ↓reduceIte, Option.map_some, Option.some.injEq]
    apply Array.ext'
    apply List.ext_getElem?
    intro b
    simp only [Array.getElem?_toList, List.getElem?_toArray, List.getElem?_map, List.getElem?_range, Array.getElem?_ofFn]
    by_cases hb : b < 8
    · have hmin : min a b < 8 := by omega
      have hidx : max a b - min a b < 8 - min a b := by omega
      have hmax : min a b + (max a b - min a b) = max a b := by omega
      simp only [List.getElem?_range, hb, ↓reduceDIte, ↓reduceIte, Option.map_some, Option.some.injEq,
        triangle, List.getElem?_map, List.getElem?_range, hmin, Option.getD_some,
        List.getElem?_range', hidx, hmax]
      by_cases hab : a ≤ b
      · simp [Nat.min_eq_left hab, Nat.max_eq_right hab, show a + (b - a) = b by omega]
      · have hba : b ≤ a := by omega
        simp [Nat.min_eq_right hba, Nat.max_eq_left hba, show b + (a - b) = a by omega, hs b a]
    · simp [hb]
  · simp [ha]

structure CompactRows where
  single : List ℕ
  branches : List (List (List (ℕ × ℕ)))
  deriving DecidableEq

def CompactRows.expand (s : ℕ) (rows : CompactRows) : RowTable :=
  ⟨rows.single.toArray, ((List.range 11).map fun k =>
    expandTriangle (rows.branches[compactSlot s k]?.getD [])).toArray⟩

def computeTerminalRows : CompactRows :=
  ⟨(List.range 12).map (layerSharedEntry v5LocalTables 14 terminalWindows),
   [triangle (layerBranchesWithStencil v5Stencil 14 8 terminalWindows 0)]⟩

theorem computeTerminalRows_eq (q : ℕ) (hq : 14 ≤ q) :
    computeRowTable q 8 (exactWindows q 8 initial) =
      ⟨computeTerminalRows.single.toArray, Array.replicate 11
        (expandTriangle (computeTerminalRows.branches[0]?.getD []))⟩ := by
  rw [computeRowTable_terminal]
  unfold computeRowTable computeTerminalRows
  apply congrArg₂ RowTable.mk
  · apply Array.ext'
    apply List.ext_getElem?
    intro i
    simp only [Array.getElem?_toList, Array.getElem?_ofFn, List.getElem?_toArray, List.getElem?_map]
    by_cases hi : i < 12
    · simp [List.getElem?_range, hi, terminal_shared_stable v5LocalTables q i hq (by omega : i ≤ 11)]
    · simp [List.getElem?_range, hi]
  · have hs (a b : ℕ) :
        layerBranchesWithStencil v5Stencil 14 8 terminalWindows 0 a b =
          layerBranchesWithStencil v5Stencil 14 8 terminalWindows 0 b a := by
      simp only [layerBranchesWithStencil_eq _ v5Stencil_eq]
      exact layerPairBranches_swap _ _ _ _ _ _ _ (by intros; rfl) (by intros; rfl)
    simp only [List.getElem?_cons_zero, Option.getD_some, expandTriangle_eq _ hs]
    apply Array.ext'
    apply List.ext_getElem?
    intro k
    simp only [Array.getElem?_toList, Array.getElem?_ofFn, Array.getElem?_replicate]
    by_cases hk : k < 11
    · simp only [hk, ↓reduceDIte, ↓reduceIte, Option.some.injEq]
      apply congrArg (Array.ofFn : (Fin 8 → Array (ℕ × ℕ)) → Array (Array (ℕ × ℕ)))
      funext a
      apply congrArg (Array.ofFn : (Fin 8 → ℕ × ℕ) → Array (ℕ × ℕ))
      funext b
      simp only [layerBranchesWithStencil_eq _ v5Stencil_eq,
        terminal_branch_stable v5LocalTables q 8 k a b hq (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt)]
      unfold layerPairBranches
      split <;> rfl
    · simp [hk]

def layerListStencil (q s : ℕ) (W : ListWindows) (hot n m : ℕ) : ℕ × ℕ :=
  if n = 0 ∨ m = 0 ∨ q < n + m ∨ 6 < n ∨ 6 < m then
    layerPairBranches v5LocalTables q s (W.toWindows q s) hot n m
  else
    let d := n + m
    let h := if s = 0 then 0 else min hot (q - d)
    let w1 := W.extraSingleAt s d h
    let w2 := (List.range 5).map fun k => W.extraPairAt s k d h
    let read (k a b : ℕ) := readPairList (w2.getD (min k 4) []) (min a b) (max a b)
    let diag := countSum n (fun v => countSum m (fun w => v5LocalTables.single n v * v5LocalTables.single m w *
      readSingleList w1 (v + w)))
    let off := stencilValue (v5Stencil n m) (fun a b => read (d - (a + b)) a b)
    let diff := countSum n (fun v => countSum m (fun w => v5LocalTables.single n v * v5LocalTables.single m w *
      read (d - v - w) v w))
    (ceilDiv (diag + 31 * off) (32 * v5LocalTables.scale ^ 2), ceilDiv diff (v5LocalTables.scale ^ 2))

theorem layerListStencil_eq (q s : ℕ) (W : ListWindows) (hot n m : ℕ) :
    layerListStencil q s W hot n m =
      layerBranchesWithStencil v5Stencil q s (W.toWindows q s) hot n m := by
  have he (k d h : ℕ) :
      ((List.range 5).map fun k => W.extraPairAt s k d h).getD (min k 4) [] = W.extraPairAt s k d h := by
    have hk : min k 4 < 5 := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, hk,
      ListWindows.extraPairAt, Nat.min_assoc, Nat.min_self]
  simp only [layerListStencil, layerBranchesWithStencil]
  split <;> try rfl
  simp only [he, ListWindows.toWindows]

def computeCompactRows (q s : ℕ) (W : ListWindows) : CompactRows :=
  ⟨(List.range 12).map (layerSharedEntry v5LocalTables q (W.toWindows q s)),
   (List.range (if s = 0 then 1 else 5)).map fun slot =>
    triangle (layerListStencil q s W (sliceIndex slot))⟩

def computeCompactRowTable (q s : ℕ) (W : ListWindows) : RowTable :=
  (computeCompactRows q s W).expand s

theorem computeCompactRowTable_eq (q s : ℕ) (W : ListWindows) :
    computeRowTable q s (W.toWindows q s) = computeCompactRowTable q s W := by
  unfold computeRowTable computeCompactRowTable computeCompactRows CompactRows.expand
  apply congrArg₂ RowTable.mk
  · apply Array.ext'
    apply List.ext_getElem?
    intro i
    simp only [Array.getElem?_toList, Array.getElem?_ofFn, List.getElem?_toArray, List.getElem?_map, List.getElem?_range]
    split <;> simp_all
  · apply Array.ext'
    apply List.ext_getElem?
    intro k
    have hk : compactSlot s k < (if s = 0 then 1 else 5) := by
      unfold compactSlot
      split <;> omega
    simp only [Array.getElem?_toList, Array.getElem?_ofFn, List.getElem?_toArray, List.getElem?_map]
    by_cases hK : k < 11
    · simp only [List.getElem?_range, hK, hk, ↓reduceDIte, ↓reduceIte, Option.map_some,
        Option.getD_some, Option.some.injEq]
      have he (j : ℕ) : layerListStencil q s W j =
          layerBranchesWithStencil v5Stencil q s (W.toWindows q s) j :=
        funext fun a => funext fun b => layerListStencil_eq q s W j a b
      rw [he, expandTriangle_eq _ (fun a b => list_layer_swap q s _ a b W)]
      simp only [list_layer_slot q s k _ _ W]
    · simp [List.getElem?_range, hK]

def computeFastRowsFromSeeds (q s : ℕ) (V : Values) (seeds : ListPairSeeds) : CompactRows :=
  computeCompactRows q s (computeListWindowsFromSeeds q s V seeds)

theorem computeFastRows_eq_fromSeeds (q s : ℕ) (V : Values) (seeds : ListPairSeeds)
    (h : computeListPairSeeds q s V = seeds) :
    computeCompactRows q s (computeListWindows q s V) = computeFastRowsFromSeeds q s V seeds :=
  congrArg (computeFastRowsFromSeeds q s V) h

def computeFastRows (q s : ℕ) (V : Values) : CompactRows :=
  computeCompactRows q s (computeListWindows q s V)

def computeRowTableFastList (q s : ℕ) (V : Values) : RowTable :=
  (computeFastRows q s V).expand s

theorem computeRowTableFastList_sound (q s : ℕ) (V : Values)
    (hV : V.pair.size = 11) (hMono : valuesMonotone V = true)
    (hSymm : valuesSymm V = true) (hFlat : valuesHotLift4 V = true) :
    ∃ W, WindowLE q s (exactWindows q s V) W ∧
      computeRowTable q s W = computeRowTableFastList q s V :=
  ⟨_, computeListWindows_sound q s V hV hMono hSymm hFlat, computeCompactRowTable_eq q s _⟩

def fromInitialOwnersFastList (q : ℕ) (V : Values) : ℕ :=
  mixture 16 (readSingleList (iter (step1Ceil 16) q (singleList V.single)) 0)
    (value2 (pairFastJumpCached 16 q (V.atHot 0)) 0 0)

theorem fromInitialOwners_le_fastList (q : ℕ) (V : Values) :
    fromInitialOwners q V ≤ fromInitialOwnersFastList q V := by
  unfold fromInitialOwners fromInitialOwnersFastList
  rw [singleList_iter, readSingleList_singleList, pairFastJumpCached_eq]
  exact mixture_mono le_rfl (iter_le_pairFastJump 16 q (by decide) (V.atHot 0) 0 0)

end ShrincsGolfCandidate.Fable.T1.PairDP.V5
