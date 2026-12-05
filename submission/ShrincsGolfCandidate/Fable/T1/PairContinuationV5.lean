import ShrincsGolfCandidate.Fable.T1.PairDP
import ShrincsGolfCandidate.RhoB2.PairAverageV5

/-! Fixed-point rounding bounds for the two-owner continuation. -/

namespace ShrincsGolfCandidate.Fable.T1.PairDP.V5

open ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ (average average_mono divCeil_spec)
open ShrincsGolfCandidate.RhoB2.DeBruijn (pairAverage pairAverage_mono)

theorem average_marginal_mono (p p' : ℚ) (hp : 0 ≤ p) (hpp : p ≤ p') (hp' : p' ≤ 1)
    (n : ℕ) (f : ℕ → ℚ) (hf : Monotone f) : average p n f ≤ average p' n f := by
  induction n generalizing f with
  | zero => exact le_rfl
  | succ n ih =>
    let a := average p' n f
    let b := average p' n (fun x => f (x + 1))
    have h₀ := mul_le_mul_of_nonneg_left (ih f hf) (by linarith : 0 ≤ 1 - p)
    have h₁ := mul_le_mul_of_nonneg_left (ih (fun x => f (x + 1)) (fun _ _ h => hf (by omega))) hp
    have hM : a ≤ b := average_mono (le_trans hp hpp) hp' n (fun x => hf (by omega))
    calc
      _ ≤ (1 - p) * a + p * b := add_le_add h₀ h₁
      _ ≤ (1 - p') * a + p' * b := by nlinarith [mul_nonneg (sub_nonneg.mpr hpp) (sub_nonneg.mpr hM)]
theorem addWeightedPair_bounds (c d : ℕ) (hd : 0 < d) (hc : 2 * c ≤ d)
    (V : PairValues) (a b : ℕ) :
    (1 - 2 * ((c : ℚ) / d)) * ((value2 V a b : ℚ) / scale) +
      ((c : ℚ) / d) * ((value2 V (a + 1) b : ℚ) / scale) +
      ((c : ℚ) / d) * ((value2 V a (b + 1) : ℚ) / scale) ≤
      (value2 (addWeightedPair c d V) a b : ℚ) / scale := by
  let w := (d - 2 * c) * value2 V a b + c * value2 V (a + 1) b + c * value2 V a (b + 1)
  have h := divCeil_spec w d hd
  rw [value2_addWeightedPair]
  change _ ≤ (ceilDiv w d : ℚ) / scale
  have he :
      (1 - 2 * ((c : ℚ) / d)) * ((value2 V a b : ℚ) / scale) +
        ((c : ℚ) / d) * ((value2 V (a + 1) b : ℚ) / scale) +
        ((c : ℚ) / d) * ((value2 V a (b + 1) : ℚ) / scale) = ((w : ℚ) / d) / scale := by
    have hpos : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    unfold w
    push_cast [Nat.cast_sub hc]
    field_simp [hpos] <;> ring
  rw [he]
  exact div_le_div_of_nonneg_right h (by positivity)

theorem addPair_bounds (d : ℕ) (hd : 2 ≤ d) (V : PairValues) (a b : ℕ) :
    (1 - 2 * (1 / (d : ℚ))) * ((value2 V a b : ℚ) / scale) +
      (1 / (d : ℚ)) * ((value2 V (a + 1) b : ℚ) / scale) +
      (1 / (d : ℚ)) * ((value2 V a (b + 1) : ℚ) / scale) ≤
      (value2 (addPair d V) a b : ℚ) / scale := by
  simpa only [addPair, Nat.cast_one] using addWeightedPair_bounds 1 d (by omega) (by omega) V a b

private theorem iter_succ_comm {α : Type} (f : α → α) (n : ℕ) (x : α) :
    iter f (n + 1) x = f (iter f n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change iter f (n + 1) (f x) = f (iter f n (f x))
    exact ih _

private theorem addSingle_bounds (d : ℕ) (hd : 1 ≤ d) (V : SingleValues) (a : ℕ) :
    (1 - 1 / (d : ℚ)) * ((value1 V a : ℚ) / scale) +
      (1 / (d : ℚ)) * ((value1 V (a + 1) : ℚ) / scale) ≤
      (value1 (addSingle d V) a : ℚ) / scale := by
  rw [value1_addSingle]
  let w := (d - 1) * value1 V a + value1 V (a + 1)
  have h := divCeil_spec w d hd
  calc
    _ = ((w : ℚ) / d) / scale := by
      unfold w
      push_cast [Nat.cast_sub hd]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right h (by positivity)

theorem iter_addSingle_bounds (d n : ℕ) (hd : 1 ≤ d) (V : SingleValues) (a : ℕ) :
    average (1 / (d : ℚ)) n (fun x => (value1 V (a + x) : ℚ) / scale) ≤
      (value1 (iter (addSingle d) n V) a : ℚ) / scale := by
  have hp : (0 : ℚ) ≤ 1 / d := by positivity
  have hmiss : (0 : ℚ) ≤ 1 - 1 / (d : ℚ) := by
    have hd' : (1 : ℚ) ≤ d := by exact_mod_cast hd
    have hp' : (0 : ℚ) < d := lt_of_lt_of_le (by norm_num) hd'
    exact sub_nonneg.mpr ((div_le_iff₀ hp').mpr (by simpa using hd'))
  induction n generalizing a with
  | zero => simp [average, iter]
  | succ n ih =>
    rw [average, iter_succ_comm]
    have h₀ := mul_le_mul_of_nonneg_left (ih a) hmiss
    have h₁ := mul_le_mul_of_nonneg_left (ih (a + 1)) hp
    have h := (add_le_add h₀ h₁).trans (addSingle_bounds d hd _ a)
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

/-- Iterating the rounded two-owner transition dominates the exact
    expectation for independent priors with these two marginals. -/
theorem iter_addWeightedPair_bounds (c d : ℕ) (hd : 0 < d) (hc : 2 * c ≤ d)
    (n : ℕ) (V : PairValues) (a b : ℕ) :
    pairAverage n (fun _ => (c : ℚ) / d) (fun x y => (value2 V (a + x) (b + y) : ℚ) / scale) ≤
      (value2 (iter (addWeightedPair c d) n V) a b : ℚ) / scale := by
  have hp : (0 : ℚ) ≤ (c : ℚ) / d := by positivity
  have hmiss : (0 : ℚ) ≤ 1 - 2 * ((c : ℚ) / d) := by
    have hc' : (2 : ℚ) * c ≤ d := by exact_mod_cast hc
    have hd' : (0 : ℚ) < d := by exact_mod_cast hd
    apply sub_nonneg.mpr
    rw [← mul_div_assoc, div_le_iff₀ hd', one_mul]
    exact hc'
  induction n generalizing a b with
  | zero => simp [pairAverage, iter]
  | succ n ih =>
    rw [pairAverage, iter_succ_comm]
    have h₀ := mul_le_mul_of_nonneg_left (ih a b) hmiss
    have h₁ := mul_le_mul_of_nonneg_left (ih (a + 1) b) hp
    have h₂ := mul_le_mul_of_nonneg_left (ih a (b + 1)) hp
    have h := (add_le_add (add_le_add h₀ h₁) h₂).trans (addWeightedPair_bounds c d hd hc _ a b)
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

theorem iter_addPair_bounds (d : ℕ) (hd : 2 ≤ d) (n : ℕ) (V : PairValues) (a b : ℕ) :
    pairAverage n (fun _ => 1 / (d : ℚ)) (fun x y => (value2 V (a + x) (b + y) : ℚ) / scale) ≤
      (value2 (iter (addPair d) n V) a b : ℚ) / scale := by
  rw [show addPair d = addWeightedPair 1 d from rfl]
  simpa only [Nat.cast_one] using iter_addWeightedPair_bounds 1 d (by omega) (by omega) n V a b

/-- Bound the continuation with separate cold and hot marginals. The
    cold numerator can also encode the initial marginal `3/448`. -/
theorem mixed_addWeightedPair_bounds (c dc dh cold hot : ℕ)
    (hcPos : 0 < dc) (hc : 2 * c ≤ dc) (hh : 2 ≤ dh)
    (V : PairValues) (a b : ℕ) :
    pairAverage hot (fun _ => 1 / (dh : ℚ)) (fun x y =>
      pairAverage cold (fun _ => (c : ℚ) / dc)
        (fun i j => (value2 V (a + x + i) (b + y + j) : ℚ) / scale)) ≤
      (value2 (iter (addPair dh) hot (iter (addWeightedPair c dc) cold V)) a b : ℚ) / scale := by
  have hd : (2 : ℚ) ≤ dh := by exact_mod_cast hh
  have hp : (0 : ℚ) < dh := lt_of_lt_of_le (by norm_num) hd
  have h₀ : (0 : ℚ) ≤ 1 / (dh : ℚ) := by positivity
  have h₁ : (1 : ℚ) / dh ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hp (by norm_num : (0 : ℚ) < 2)]
    simpa using hd
  exact (pairAverage_mono _ (fun _ => ⟨h₀, h₁⟩) (fun x y =>
    iter_addWeightedPair_bounds c dc hcPos hc cold V (a + x) (b + y))).trans
      (iter_addPair_bounds dh hh hot (iter (addWeightedPair c dc) cold V) a b)

theorem mixed_addPair_bounds (dc dh cold hot : ℕ) (hc : 2 ≤ dc) (hh : 2 ≤ dh)
    (V : PairValues) (a b : ℕ) :
    pairAverage hot (fun _ => 1 / (dh : ℚ)) (fun x y =>
      pairAverage cold (fun _ => 1 / (dc : ℚ))
        (fun i j => (value2 V (a + x + i) (b + y + j) : ℚ) / scale)) ≤
      (value2 (iter (addPair dh) hot (iter (addPair dc) cold V)) a b : ℚ) / scale := by
  rw [show addPair dc = addWeightedPair 1 dc from rfl]
  simpa only [Nat.cast_one] using mixed_addWeightedPair_bounds 1 dc dh cold hot (by omega) (by omega) hh V a b

/-- Bound the free-prior contribution with the same window that the
    distinct-owner branch of the evaluator reads. -/
theorem mixed_pair_window_bounds (q s active hot a b : ℕ) (V : PairValues)
    (ha : active ≤ 12) (hh : hot ≤ (if s = 0 then 0 else min 10 (q - active))) :
    let c := if s = 0 then (3 : ℚ) / 448 else 1 / 124
    let coldStep := if s = 0 then addWeightedPair 3 448 else addPair 124
    pairAverage hot (fun _ => 1 / 32) (fun x y =>
      pairAverage (q - active - hot) (fun _ => c)
        (fun i j => (value2 V (a + x + i) (b + y + j) : ℚ) / scale)) ≤
      (value2 (mixedWindows (addPair 32) q s (iterates coldStep q V) #[] active hot) a b : ℚ) / scale := by
  have hIndex : q - active - hot ≤ q := by omega
  simp only [mixedWindows_eq _ _ _ _ _ _ _ ha hh, iterates_getElem? _ _ _ _ hIndex, Option.getD_some]
  by_cases hs : s = 0
  · simp only [hs, ↓reduceIte]
    simpa only [Nat.cast_ofNat] using
      mixed_addWeightedPair_bounds 3 448 32 (q - active - hot) hot (by decide) (by decide) (by decide) V a b
  · simp only [hs, ↓reduceIte]
    simpa only [Nat.cast_ofNat] using
      mixed_addPair_bounds 124 32 (q - active - hot) hot (by decide) (by decide) V a b

/-- Bound the continuation when both targets have entered a common
    successor and the free priors have two different marginal bounds. -/
theorem mixed_single_window_bounds (q s active hot a : ℕ) (V : SingleValues)
    (ha : active ≤ 12) (hh : hot ≤ (if s = 0 then 0 else min 10 (q - active))) :
    let d : ℕ := if s = 0 then 160 else 124
    average (1 / 32) hot (fun x =>
      average (1 / (d : ℚ)) (q - active - hot) (fun y => (value1 V (a + x + y) : ℚ) / scale)) ≤
      (value1 (mixedWindows (addSingle 32) q s (iterates (addSingle d) q V) #[] active hot) a : ℚ) / scale := by
  let d : ℕ := if s = 0 then 160 else 124
  have hd : 1 ≤ d := by unfold d; split_ifs <;> decide
  have hi : q - active - hot ≤ q := by omega
  change average (1 / 32) hot (fun x => average (1 / (d : ℚ)) (q - active - hot)
      (fun y => (value1 V (a + x + y) : ℚ) / scale)) ≤
    (value1 (mixedWindows (addSingle 32) q s (iterates (addSingle d) q V) #[] active hot) a : ℚ) / scale
  rw [mixedWindows_eq _ _ _ _ _ _ _ ha hh, iterates_getElem? _ _ _ _ hi, Option.getD_some]
  exact (average_mono (by norm_num) (by norm_num) hot (fun x =>
    iter_addSingle_bounds d _ hd V (a + x))).trans
      (iter_addSingle_bounds 32 hot (by decide) (iter (addSingle d) (q - active - hot) V) a)

private theorem ceilDiv_le_add_one (w d : ℕ) (hd : 0 < d) :
    (ceilDiv w d : ℚ) ≤ (w : ℚ) / d + 1 := by
  have hPos : (0 : ℚ) < d := by exact_mod_cast hd
  have h := Nat.div_mul_le_self (w + d - 1) d
  have hnat : ceilDiv w d * d ≤ w + d := h.trans (Nat.sub_le _ _)
  have hq : (ceilDiv w d : ℚ) * d ≤ (w : ℚ) + d := by exact_mod_cast hnat
  calc
    _ ≤ ((w : ℚ) + d) / d := (le_div_iff₀ hPos).mpr hq
    _ = _ := by rw [add_div, div_self hPos.ne']

private theorem addWeightedPair_rounding (c d : ℕ) (hd0 : 0 < d) (hd : 2 * c ≤ d) (V : PairValues) (a b : ℕ) :
    (value2 (addWeightedPair c d V) a b : ℚ) ≤
      (1 - 2 * ((c : ℚ) / d)) * value2 V a b +
        ((c : ℚ) / d) * value2 V (a + 1) b + ((c : ℚ) / d) * value2 V a (b + 1) + 1 := by
  rw [value2_addWeightedPair]
  have h := ceilDiv_le_add_one ((d - 2 * c) * value2 V a b + c * value2 V (a + 1) b + c * value2 V a (b + 1))
    d hd0
  push_cast [Nat.cast_sub hd] at h
  refine h.trans_eq ?_
  field_simp

/-- At most one unit of fixed-point error is added per rounded transition. -/
theorem iter_addWeightedPair_rounding (c d n : ℕ) (hd0 : 0 < d) (hd : 2 * c ≤ d) (V : PairValues) (a b : ℕ) :
    (value2 (iter (addWeightedPair c d) n V) a b : ℚ) ≤
      pairAverage n (fun _ => (c : ℚ) / d) (fun x y => (value2 V (a + x) (b + y) : ℚ)) + n := by
  let p : ℚ := (c : ℚ) / d
  have hp : 0 ≤ p := by unfold p; positivity
  have hmiss : 0 ≤ 1 - 2 * p := by
    have hd' : (2 : ℚ) * c ≤ d := by exact_mod_cast hd
    have hdpos : (0 : ℚ) < d := by exact_mod_cast hd0
    apply sub_nonneg.mpr
    change (2 : ℚ) * ((c : ℚ) / d) ≤ 1
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hdpos).mpr (by simpa using hd')
  induction n generalizing a b with
  | zero => simp [iter, pairAverage]
  | succ n ih =>
    rw [iter_succ_comm]
    refine (addWeightedPair_rounding c d hd0 hd _ a b).trans ?_
    let F (a b : ℕ) := pairAverage n (fun _ => p) (fun x y => (value2 V (a + x) (b + y) : ℚ))
    have he (a b : ℕ) : (value2 (iter (addWeightedPair c d) n V) a b : ℚ) ≤ F a b + n := ih a b
    have h₀ := mul_le_mul_of_nonneg_left (he a b) hmiss
    have h₁ := mul_le_mul_of_nonneg_left (he (a + 1) b) hp
    have h₂ := mul_le_mul_of_nonneg_left (he a (b + 1)) hp
    refine (add_le_add (add_le_add (add_le_add h₀ h₁) h₂) (le_refl (1 : ℚ))).trans_eq ?_
    simp only [pairAverage, F, p, Nat.cast_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    ring

theorem iter_addPair_rounding (d n : ℕ) (hd : 2 ≤ d) (V : PairValues) (a b : ℕ) :
    (value2 (iter (addPair d) n V) a b : ℚ) ≤
      pairAverage n (fun _ => 1 / (d : ℚ)) (fun x y => (value2 V (a + x) (b + y) : ℚ)) + n := by
  exact iter_addWeightedPair_rounding 1 d n (by omega) (by omega) V a b

end ShrincsGolfCandidate.Fable.T1.PairDP.V5
