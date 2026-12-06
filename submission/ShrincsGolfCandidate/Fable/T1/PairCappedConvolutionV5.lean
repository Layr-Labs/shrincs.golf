import ShrincsGolfCandidate.Fable.T1.PairConvolutionV5

/-! A capped convolution over the 64 continuation entries. -/

namespace ShrincsGolfCandidate.Fable.T1.PairDP.V5

open ShrincsGolfCandidate.RhoB2.DeBruijn (pairAverage pairAverage_const_point pairPmf)
open ShrincsGolfCandidate.RhoB2.V5 (dlt2)
open scoped BigOperators

private theorem pairAverage_swap (p : ℚ) (n : ℕ) (f : ℕ → ℕ → ℚ) :
    pairAverage n (fun _ => p) (fun a b => f b a) = pairAverage n (fun _ => p) f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [pairAverage, pairAverage, ih f, ih (fun a b => f a (b + 1)), ih (fun a b => f (a + 1) b)]
    ac_rfl

theorem pairMassNum_swap (d n i j : ℕ) (hd : 2 ≤ d) :
    pairMassNum d n i j = pairMassNum d n j i := by
  have he : (fun a b => dlt2 i j b a) = dlt2 j i := by
    funext a b
    simp only [dlt2, and_comm]
  have hs := pairAverage_swap (1 / (d : ℚ)) n (dlt2 i j)
  rw [he, pairAverage_const_point, pairAverage_const_point,
    pairPmf_eq_num d n j i hd, pairPmf_eq_num d n i j hd] at hs
  have hpos : (0 : ℚ) < (d : ℚ) ^ n := by
    exact pow_pos (by exact_mod_cast (show 0 < d by omega)) _
  have hh : (pairMassNum d n j i : ℚ) = (pairMassNum d n i j : ℚ) := (div_left_inj' hpos.ne').mp hs
  exact_mod_cast hh.symm

def cappedConvolutionInt (d n : ℕ) (V : PairValues) (a b : ℕ) : ℤ :=
  let g (i j : ℕ) : ℤ := value2 V (a + i) (b + j)
  let marginal (i : ℕ) : ℤ := ((fastChoose n i * (d - 1) ^ (n - i) : ℕ) : ℤ)
  (d ^ n : ℕ) * g 7 7 +
    (∑ i ∈ Finset.range 7, marginal i * (g i 7 - g 7 7)) +
    (∑ j ∈ Finset.range 7, marginal j * (g 7 j - g 7 7)) +
    (∑ i ∈ Finset.range 7, ∑ j ∈ Finset.range 7,
      (pairMassNum d n i j : ℤ) * (g i j - g i 7 - g 7 j + g 7 7))

private theorem sum_range_cap (f : ℕ → ℤ) (n : ℕ) (hn : 7 ≤ n + 1) :
    (∑ i ∈ Finset.range (n + 1), if i < 7 then f i else 0) = ∑ i ∈ Finset.range 7, f i := by
  rw [← Finset.sum_filter]
  have he : (Finset.range (n + 1)).filter (· < 7) = Finset.range 7 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [he]

/-- Evaluate capped entries from the joint weights and their two marginals. -/
theorem cappedScalarInt_eq (n : ℕ) (hn : 7 ≤ n + 1) (V : PairValues) (a b : ℕ)
    (w : ℕ → ℕ → ℤ) (m : ℕ → ℤ) (D : ℤ)
    (hw_row : ∀ i, ∑ j ∈ Finset.range (n + 1), w i j = m i)
    (hw_col : ∀ j, ∑ i ∈ Finset.range (n + 1), w i j = m j)
    (hw_sum : ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), w i j = D) :
    let g (i j : ℕ) : ℤ := value2 V (a + i) (b + j)
    D * g 7 7 +
      (∑ i ∈ Finset.range 7, m i * (g i 7 - g 7 7)) +
      (∑ j ∈ Finset.range 7, m j * (g 7 j - g 7 7)) +
      (∑ i ∈ Finset.range 7, ∑ j ∈ Finset.range 7, w i j * (g i j - g i 7 - g 7 j + g 7 7)) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), w i j * g i j := by
  let g (i j : ℕ) : ℤ := value2 V (a + i) (b + j)
  change _ = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), w i j * g i j
  let A (i : ℕ) := if i < 7 then g i 7 - g 7 7 else 0
  let B (j : ℕ) := if j < 7 then g 7 j - g 7 7 else 0
  let C (i j : ℕ) := if i < 7 ∧ j < 7 then g i j - g i 7 - g 7 j + g 7 7 else 0
  have hg (i j : ℕ) : g i j = g 7 7 + A i + B j + C i j := by
    by_cases hi : i < 7 <;> by_cases hj : j < 7
    · simp [A, B, C, hi, hj]
      ring
    · have he (k : ℕ) : g k j = g k 7 := by
        have hmin : min (b + j) 7 = min (b + 7) 7 := by omega
        simp only [g, value2, hmin]
      simp [A, B, C, hi, hj, he]
    · have he (k : ℕ) : g i k = g 7 k := by
        have hmin : min (a + i) 7 = min (a + 7) 7 := by omega
        simp only [g, value2, hmin]
      simp [A, B, C, hi, hj, he]
    · have hleft : min (a + i) 7 = min (a + 7) 7 := by omega
      have hright : min (b + j) 7 = min (b + 7) 7 := by omega
      simp [A, B, C, hi, hj, g, value2, hleft, hright]
  have hA : (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), w i j * A i) =
      ∑ i ∈ Finset.range 7, m i * (g i 7 - g 7 7) := by
    simp only [← Finset.sum_mul, hw_row]
    simpa only [A, mul_ite, mul_zero] using sum_range_cap (fun i => m i * (g i 7 - g 7 7)) n hn
  have hB : (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), w i j * B j) =
      ∑ j ∈ Finset.range 7, m j * (g 7 j - g 7 7) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hw_col]
    simpa only [B, mul_ite, mul_zero] using sum_range_cap (fun j => m j * (g 7 j - g 7 7)) n hn
  have hC : (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), w i j * C i j) =
      ∑ i ∈ Finset.range 7, ∑ j ∈ Finset.range 7, w i j * (g i j - g i 7 - g 7 j + g 7 7) := by
    simp only [C, ite_and, mul_ite, mul_zero]
    have he (i : ℕ) : (∑ j ∈ Finset.range (n + 1), if i < 7 then
        if j < 7 then w i j * (g i j - g i 7 - g 7 j + g 7 7) else 0 else 0) =
          if i < 7 then ∑ j ∈ Finset.range 7, w i j * (g i j - g i 7 - g 7 j + g 7 7) else 0 := by
      by_cases hi : i < 7
      · simp only [hi, if_true]
        exact sum_range_cap _ n hn
      · simp [hi]
    simp only [he, sum_range_cap _ n hn]
  have he : (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), w i j * g i j) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), w i j * (g 7 7 + A i + B j + C i j) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg (w i j * ·) (hg i j)
  conv_rhs =>
    rw [he]
    simp only [mul_add, Finset.sum_add_distrib]
  rw [hA, hB, hC]
  have hbase : (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), w i j * g 7 7) =
      D * g 7 7 := by
    simp only [← Finset.sum_mul, hw_sum]
  rw [hbase]


/-- Sum the continuation exactly using a 7 by 7 interior and row and column
    marginals. Counts of seven or more select the final row or column. -/
theorem cappedConvolutionInt_eq (d n : ℕ) (hd : 2 ≤ d) (hn : 7 ≤ n + 1)
    (V : PairValues) (a b : ℕ) :
    cappedConvolutionInt d n V a b = convolutionNum d n V a b := by
  let w (i j : ℕ) : ℤ := pairMassNum d n i j
  let m (i : ℕ) : ℤ := ((fastChoose n i * (d - 1) ^ (n - i) : ℕ) : ℤ)
  have hw_row (i : ℕ) : ∑ j ∈ Finset.range (n + 1), w i j = m i := by
    unfold w m
    simp only [fastChoose_eq]
    exact_mod_cast pairMassNum_marginal d n i hd
  have hw_col (j : ℕ) : ∑ i ∈ Finset.range (n + 1), w i j = m j := by
    have he (i : ℕ) : w i j = w j i := by
      exact congrArg Int.ofNat (pairMassNum_swap d n i j hd)
    simp only [he, hw_row]
  have hw_sum : ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), w i j = (d ^ n : ℕ) := by
    unfold w
    exact_mod_cast pairMassNum_total d n hd
  rw [cappedConvolutionInt, cappedScalarInt_eq n hn V a b w m _ hw_row hw_col hw_sum]
  simp only [convolutionNum_eq, Nat.cast_sum, Nat.cast_mul]
  simp only [w, ← Fin.sum_univ_eq_sum_range]

def fastConvolutionValue (d n : ℕ) (V : PairValues) (a b : ℕ) : ℕ :=
  if 7 ≤ n + 1 then ceilDiv (cappedConvolutionInt d n V a b).toNat (d ^ n)
  else convolutionValue d n V a b

theorem fastConvolutionValue_eq (d n : ℕ) (hd : 2 ≤ d) (V : PairValues) (a b : ℕ) :
    fastConvolutionValue d n V a b = convolutionValue d n V a b := by
  unfold fastConvolutionValue
  split_ifs with h
  · rw [cappedConvolutionInt_eq d n hd h]
    rfl
  · rfl

/-- A single capped convolution plus one fixed-point unit per step
    bounds the transition rounded at every step. -/
theorem iter_le_fastConvolution_add (d n : ℕ) (hd : 2 ≤ d) (V : PairValues) (a b : ℕ) :
    value2 (iter (addPair d) n V) a b ≤ fastConvolutionValue d n V a b + n := by
  rw [fastConvolutionValue_eq d n hd]
  have hr := iter_addPair_rounding d n hd V a b
  have hs := convolution_bounds d n hd V a b
  have hScale : (0 : ℚ) < scale := by unfold scale; positivity
  let w (x y : ℕ) := (value2 V (a + x) (b + y) : ℚ)
  have he : pairAverage n (fun _ => 1 / (d : ℚ)) (fun x y => w x y / scale) =
      pairAverage n (fun _ => 1 / (d : ℚ)) w / scale := by
    simpa only [zero_mul, add_zero, div_eq_mul_inv, mul_comm ((scale : ℚ)⁻¹)] using
      ShrincsGolfCandidate.RhoB2.DeBruijn.pairAverage_linear
        (fun _ : Fin n => 1 / (d : ℚ)) ((scale : ℚ)⁻¹) 0 w w
  change pairAverage n (fun _ => 1 / (d : ℚ)) (fun x y => w x y / scale) ≤ _ at hs
  rw [he] at hs
  have hu := (div_le_div_iff_of_pos_right hScale).mp hs
  have h := hr.trans (add_le_add hu (le_refl (n : ℚ)))
  exact_mod_cast h

/-- Compute an upper continuation table in a single convolution when a
    large number of priors share the same marginal. -/
def pairFastJump (d n : ℕ) (V : PairValues) : PairValues :=
  Array.ofFn fun a : Fin 8 => Array.ofFn fun b : Fin 8 => fastConvolutionValue d n V a.val b.val + n

theorem iter_le_pairFastJump (d n : ℕ) (hd : 2 ≤ d) (V : PairValues) (a b : ℕ) :
    value2 (iter (addPair d) n V) a b ≤ value2 (pairFastJump d n V) a b := by
  have ha : min a 7 < 8 := by omega
  have hb : min b 7 < 8 := by omega
  have h := iter_le_fastConvolution_add d n hd V (min a 7) (min b 7)
  change value2 (iter (addPair d) n V) a b ≤ _
  have he : value2 (pairFastJump d n V) a b = fastConvolutionValue d n V (min a 7) (min b 7) + n := by
    simp only [pairFastJump, value2, Array.getElem?_ofFn, ha, hb, ↓reduceDIte, Option.getD_some]
  rw [he]
  simpa only [value2, Nat.min_assoc, Nat.min_self] using h

theorem iter_addPair_mono (d r : ℕ) (A B : PairValues) (h : ∀ i j, value2 A i j ≤ value2 B i j)
    (a b : ℕ) : value2 (iter (addPair d) r A) a b ≤ value2 (iter (addPair d) r B) a b := by
  have hMono (A B : PairValues) (h : ∀ i j, value2 A i j ≤ value2 B i j) (i j : ℕ) :
      value2 (addPair d A) i j ≤ value2 (addPair d B) i j := by
    rw [value2_addPair, value2_addPair]
    unfold ceilDiv
    apply Nat.div_le_div_right
    exact Nat.sub_le_sub_right (Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (h i j)) (h (i + 1) j)) (h i (j + 1))) d) 1
  induction r generalizing A B with
  | zero => exact h a b
  | succ r ih => exact ih _ _ (hMono A B h)

/-- Substitute a verified upper table before the remaining ordinary
    fixed-point transitions. -/
theorem iter_pairFastJump_le (d n r : ℕ) (hd : 2 ≤ d) (V : PairValues) (a b : ℕ) :
    value2 (iter (addPair d) (r + n) V) a b ≤ value2 (iter (addPair d) r (pairFastJump d n V)) a b := by
  have hSplit (j k : ℕ) (A : PairValues) : iter (addPair d) (j + k) A =
      iter (addPair d) j (iter (addPair d) k A) := by
    induction k generalizing A with
    | zero => simp [iter]
    | succ k ih =>
      change iter (addPair d) (j + k) (addPair d A) = iter (addPair d) j (iter (addPair d) k (addPair d A))
      exact ih (addPair d A)
  rw [hSplit]
  exact iter_addPair_mono d r _ _ (iter_le_pairFastJump d n hd V) a b

structure CappedPairMass where
  denominator : ℕ
  marginal : Array ℕ
  joint : Array (Array ℕ)
  deriving DecidableEq

/-- Cache the same scalar masses for all input matrices and starting counts. -/
def cappedPairMass (d n : ℕ) : CappedPairMass :=
  ⟨d ^ n, Array.ofFn (fun i : Fin 7 => fastChoose n i.val * (d - 1) ^ (n - i.val)),
    Array.ofFn (fun i : Fin 7 => Array.ofFn (fun j : Fin 7 => pairMassNum d n i.val j.val))⟩

def cachedConvolutionInt (M : CappedPairMass) (V : PairValues) (a b : ℕ) : ℤ :=
  let g (i j : ℕ) : ℤ := value2 V (a + i) (b + j)
  let marginal (i : ℕ) : ℤ := M.marginal[i]?.getD 0
  let joint (i j : ℕ) : ℤ := ((M.joint[i]?.getD #[])[j]?).getD 0
  M.denominator * g 7 7 +
    (((List.range (7 - a)).map fun i => marginal i * (g i 7 - g 7 7)).sum) +
    (((List.range (7 - b)).map fun j => marginal j * (g 7 j - g 7 7)).sum) +
    (((List.range (7 - a)).map fun i =>
      ((List.range (7 - b)).map fun j => joint i j * (g i j - g i 7 - g 7 j + g 7 7)).sum).sum)

def cappedScalarMass (D : ℕ) (m : ℕ → ℕ) (w : ℕ → ℕ → ℕ) : CappedPairMass :=
  ⟨D, Array.ofFn (fun i : Fin 7 => m i.val),
    Array.ofFn (fun i : Fin 7 => Array.ofFn (fun j : Fin 7 => w i.val j.val))⟩

theorem cachedConvolutionInt_scalar (D : ℕ) (m : ℕ → ℕ) (w : ℕ → ℕ → ℕ)
    (V : PairValues) (a b : ℕ) :
    let g (i j : ℕ) : ℤ := value2 V (a + i) (b + j)
    cachedConvolutionInt (cappedScalarMass D m w) V a b =
      (D : ℤ) * g 7 7 +
      (∑ i ∈ Finset.range 7, (m i : ℤ) * (g i 7 - g 7 7)) +
      (∑ j ∈ Finset.range 7, (m j : ℤ) * (g 7 j - g 7 7)) +
      (∑ i ∈ Finset.range 7, ∑ j ∈ Finset.range 7, (w i j : ℤ) * (g i j - g i 7 - g 7 j + g 7 7)) := by
  have truncate (x : ℕ) (f : ℕ → ℤ) (h : ∀ i, 7 - x ≤ i → f i = 0) :
      (∑ i ∈ Finset.range (7 - x), f i) = ∑ i ∈ Finset.range 7, f i :=
    Finset.sum_subset (Finset.range_mono (Nat.sub_le _ _)) (fun i _ hi => h i (by
      simpa only [Finset.mem_range, not_lt] using hi))
  have left (i j : ℕ) (hi : 7 - a ≤ i) : value2 V (a + i) (b + j) = value2 V (a + 7) (b + j) := by
    unfold value2
    rw [Nat.min_eq_right (by omega : 7 ≤ a + i), Nat.min_eq_right (by omega : 7 ≤ a + 7)]
  have right (i j : ℕ) (hj : 7 - b ≤ j) : value2 V (a + i) (b + j) = value2 V (a + i) (b + 7) := by
    unfold value2
    rw [Nat.min_eq_right (by omega : 7 ≤ b + j), Nat.min_eq_right (by omega : 7 ≤ b + 7)]
  simp only [cachedConvolutionInt, 
    ← ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.finset_sum_range_list]
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· + ·)
    · apply congrArg₂ (· + ·)
      · rfl
      · rw [truncate a _ (fun i hi => by rw [left i 7 hi, sub_self, mul_zero])]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.mp hi
        simp only [cappedScalarMass, Array.getElem?_ofFn, hi', ↓reduceDIte, Option.getD_some]
    · rw [truncate b _ (fun j hj => by rw [right 7 j hj, sub_self, mul_zero])]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      simp only [cappedScalarMass, Array.getElem?_ofFn, hj', ↓reduceDIte, Option.getD_some]
  · rw [truncate a _ (fun i hi => Finset.sum_eq_zero (fun j _ => by rw [left i j hi, left i 7 hi]; ring))]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [truncate b _ (fun j hj => by simp only [right _ j hj, sub_self, zero_sub, neg_add_cancel, mul_zero])]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    simp only [cappedScalarMass, Array.getElem?_ofFn, hi', hj', ↓reduceDIte, Option.getD_some]

theorem cachedConvolutionInt_eq (d n : ℕ) (V : PairValues) (a b : ℕ) :
    cachedConvolutionInt (cappedPairMass d n) V a b = cappedConvolutionInt d n V a b :=
  cachedConvolutionInt_scalar (d ^ n) (fun i => fastChoose n i * (d - 1) ^ (n - i))
    (pairMassNum d n) V a b

def pairFastJumpFromMass (n : ℕ) (M : CappedPairMass) (V : PairValues) : PairValues :=
  Array.ofFn fun a : Fin 8 => Array.ofFn fun b : Fin 8 =>
    ceilDiv (cachedConvolutionInt M V a.val b.val).toNat M.denominator + n

def pairFastJumpCached (d n : ℕ) (V : PairValues) : PairValues :=
  if n < 6 then pairFastJump d n V else pairFastJumpFromMass n (cappedPairMass d n) V

theorem pairFastJumpCached_eq (d n : ℕ) (V : PairValues) : pairFastJumpCached d n V = pairFastJump d n V := by
  by_cases hn : n < 6
  · simp only [pairFastJumpCached, if_pos hn]
  · have hn' : 7 ≤ n + 1 := by omega
    simp only [pairFastJumpCached, if_neg hn, pairFastJumpFromMass, cachedConvolutionInt_eq, pairFastJump,
      fastConvolutionValue, hn', ↓reduceIte]
    rfl

/-- A large cold cohort can start with one capped convolution. At most
    twenty-two cold steps are needed after it to serve the mixed windows. -/
def pairFastMixedWindows (d q s : ℕ) (V : PairValues) : ℕ → ℕ → PairValues :=
  if q ≤ 22 then mixedWindows (addPair 32) q s (iterates (addPair d) q V) #[] else
    mixedWindows (addPair 32) 22 s (iterates (addPair d) 22 (pairFastJumpCached d (q - 22) V)) #[]

theorem pairFastMixedWindows_le (d q s : ℕ) (hd : 2 ≤ d) (V : PairValues)
    (active hot a b : ℕ) (ha : active ≤ 12) (hh : hot ≤ (if s = 0 then 0 else min 10 (q - active))) :
    value2 (mixedWindows (addPair 32) q s (iterates (addPair d) q V) #[] active hot) a b ≤
      value2 (pairFastMixedWindows d q s V active hot) a b := by
  by_cases hq : q ≤ 22
  · simp only [pairFastMixedWindows, if_pos hq, le_refl]
  · have hh' : hot ≤ (if s = 0 then 0 else min 10 (22 - active)) := by split at hh <;> split <;> omega
    have hqIdx : q - active - hot ≤ q := by omega
    have h22Idx : 22 - active - hot ≤ 22 := by omega
    simp only [pairFastMixedWindows, if_neg hq, mixedWindows_eq _ _ _ _ _ _ _ ha hh,
      mixedWindows_eq _ _ _ _ _ _ _ ha hh', iterates_getElem? _ _ _ _ hqIdx,
      iterates_getElem? _ _ _ _ h22Idx, Option.getD_some, pairFastJumpCached_eq]
    apply iter_addPair_mono
    have he : q - active - hot = (22 - active - hot) + (q - 22) := by split at hh <;> omega
    rw [he]
    exact iter_pairFastJump_le d (q - 22) (22 - active - hot) hd V

end ShrincsGolfCandidate.Fable.T1.PairDP.V5
