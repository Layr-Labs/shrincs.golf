import ShrincsGolfCandidate.Fable.T1.PairCappedConvolutionV5

/-! Upper evaluator using capped convolutions for the long prior windows. -/

namespace ShrincsGolfCandidate.Fable.T1.PairDP.V5

private theorem atHot_min (V : Values) (k : ℕ) : V.atHot (min k 10) = V.atHot k := by
  simp only [Values.atHot, Nat.min_assoc, Nat.min_self]

private theorem iter_single_mono (d r : ℕ) {A B : SingleValues} (h : ∀ i, value1 A i ≤ value1 B i) (i : ℕ) :
    value1 (iter (addSingle d) r A) i ≤ value1 (iter (addSingle d) r B) i := by
  induction r generalizing A B with
  | zero => exact h i
  | succ r ih =>
    apply ih
    intro j
    rw [value1_addSingle, value1_addSingle]
    exact ceilDiv_mono (Nat.add_le_add (Nat.mul_le_mul_left _ (h j)) (h (j + 1)))

theorem iter_weighted_mono (c d r : ℕ) {A B : PairValues} (h : ∀ i j, value2 A i j ≤ value2 B i j)
    (i j : ℕ) : value2 (iter (addWeightedPair c d) r A) i j ≤ value2 (iter (addWeightedPair c d) r B) i j := by
  induction r generalizing A B with
  | zero => exact h i j
  | succ r ih =>
    apply ih
    intro v w
    rw [value2_addWeightedPair, value2_addWeightedPair]
    exact ceilDiv_mono (Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_left _ (h v w)) (Nat.mul_le_mul_left _ (h (v + 1) w)))
      (Nat.mul_le_mul_left _ (h v (w + 1))))

def fastSaturatedWindows (q : ℕ) (M : PairValues) : Array PairValues :=
  if q ≤ 6 then iterates (addPair 32) q M
  else iterates (addPair 32) 6 (pairFastJumpCached 32 (q - 6) M)

def fastWindows (q s : ℕ) (V : Values) : Windows :=
  let W := exactWindows q s V
  let cold := Array.ofFn fun k : Fin 11 => pairFastMixedWindows 124 q s (V.atHot k.val)
  let sat := Array.ofFn fun k : Fin 11 => fastSaturatedWindows q (V.atHot k.val)
  ⟨W.extraSingle,
   (fun k d hot n m => if s = 0 then W.extraPair k d hot n m
     else value2 ((cold[min k 10]?.getD (fun _ _ => #[])) d hot) n m),
   W.saturatedSingle,
   (fun k n v w => value2 (((sat[min k 10]?.getD #[])[n - (q - 6)]?).getD #[]) v w)⟩

structure FastPairSeeds where
  cold : Array PairValues
  saturated : Array PairValues
  deriving DecidableEq

/-- Separate convolution seeds so their checked values can be shared by
    all of the windows in a layer certificate. -/
def fastPairSeeds (q s : ℕ) (V : Values) : FastPairSeeds :=
  ⟨Array.ofFn (fun k : Fin 11 =>
      if s = 0 ∨ q ≤ 22 then V.atHot k.val else pairFastJumpCached 124 (q - 22) (V.atHot k.val)),
    Array.ofFn (fun k : Fin 11 =>
      if q ≤ 6 then V.atHot k.val else pairFastJumpCached 32 (q - 6) (V.atHot k.val))⟩

/-- Use the same convolution masses for the seed matrices of every hot count. -/
def fastPairSeedsFromMasses (q s : ℕ) (V : Values) (cold saturated : CappedPairMass) : FastPairSeeds :=
  let jump (d n : ℕ) (mass : CappedPairMass) (W : PairValues) :=
    if n < 6 then pairFastJump d n W else pairFastJumpFromMass n mass W
  ⟨Array.ofFn (fun k : Fin 11 =>
      if s = 0 ∨ q ≤ 22 then V.atHot k.val else jump 124 (q - 22) cold (V.atHot k.val)),
    Array.ofFn (fun k : Fin 11 =>
      if q ≤ 6 then V.atHot k.val else jump 32 (q - 6) saturated (V.atHot k.val))⟩

theorem fastPairSeeds_eq_fromMasses (q s : ℕ) (V : Values) :
    fastPairSeeds q s V = fastPairSeedsFromMasses q s V (cappedPairMass 124 (q - 22)) (cappedPairMass 32 (q - 6)) := rfl

def fastWindowsFromSeeds (q s : ℕ) (V : Values) (S : FastPairSeeds) : Windows :=
  let W := exactWindows q s V
  let cold := S.cold.map fun M => mixedWindows (addPair 32) (min q 22) s (iterates (addPair 124) (min q 22) M) #[]
  let sat := S.saturated.map fun M => iterates (addPair 32) (min q 6) M
  ⟨W.extraSingle,
   (fun k d hot n m => if s = 0 then W.extraPair k d hot n m
     else value2 ((cold[min k 10]?.getD (fun _ _ => #[])) d hot) n m),
   W.saturatedSingle,
   (fun k n v w => value2 (((sat[min k 10]?.getD #[])[n - (q - 6)]?).getD #[]) v w)⟩

set_option maxHeartbeats 800000 in
theorem fastWindows_eq_fromSeeds (q s : ℕ) (V : Values) :
    fastWindows q s V = fastWindowsFromSeeds q s V (fastPairSeeds q s V) := by
  have hCold (k d hot n m : ℕ) : (fastWindows q s V).extraPair k d hot n m =
      (fastWindowsFromSeeds q s V (fastPairSeeds q s V)).extraPair k d hot n m := by
    have hk : min k 10 < 11 := by omega
    by_cases hs : s = 0
    · simp only [fastWindows, fastWindowsFromSeeds, hs, ↓reduceIte]
    · by_cases hq : q ≤ 22
      · simp only [fastWindows, fastWindowsFromSeeds, hs, ↓reduceIte, Array.getElem?_map, fastPairSeeds,
          Array.getElem?_ofFn, hk, ↓reduceDIte, Option.map_some, Option.getD_some, hq, or_true, Nat.min_eq_left hq,
          pairFastMixedWindows]
      · have hq' : 22 ≤ q := by omega
        simp only [fastWindows, fastWindowsFromSeeds, hs, ↓reduceIte, Array.getElem?_map, fastPairSeeds,
          Array.getElem?_ofFn, hk, ↓reduceDIte, Option.map_some, Option.getD_some, hq, or_self, Nat.min_eq_right hq',
          pairFastMixedWindows]
  have hSat (k n v w : ℕ) : (fastWindows q s V).saturatedPair k n v w =
      (fastWindowsFromSeeds q s V (fastPairSeeds q s V)).saturatedPair k n v w := by
    have hk : min k 10 < 11 := by omega
    by_cases hq : q ≤ 6
    · simp only [fastWindows, fastWindowsFromSeeds, Array.getElem?_map, fastPairSeeds, Array.getElem?_ofFn, hk,
        ↓reduceDIte, Option.map_some, Option.getD_some, hq, ↓reduceIte, Nat.min_eq_left hq, fastSaturatedWindows]
    · have hq' : 6 ≤ q := by omega
      simp only [fastWindows, fastWindowsFromSeeds, Array.getElem?_map, fastPairSeeds, Array.getElem?_ofFn, hk,
        ↓reduceDIte, Option.map_some, Option.getD_some, hq, ↓reduceIte, Nat.min_eq_right hq', fastSaturatedWindows]
  have hc := funext fun k => funext fun d => funext fun hot => funext fun n => funext fun m => hCold k d hot n m
  have hs := funext fun k => funext fun n => funext fun v => funext fun w => hSat k n v w
  cases hA : fastWindows q s V
  cases hB : fastWindowsFromSeeds q s V (fastPairSeeds q s V)
  simp only [hA, hB] at hc hs
  cases hc
  cases hs
  have hSingle : (fastWindows q s V).extraSingle =
      (fastWindowsFromSeeds q s V (fastPairSeeds q s V)).extraSingle := rfl
  have hSatSingle : (fastWindows q s V).saturatedSingle =
      (fastWindowsFromSeeds q s V (fastPairSeeds q s V)).saturatedSingle := rfl
  simp only [hA, hB] at hSingle hSatSingle
  cases hSingle
  cases hSatSingle
  rfl

private theorem fast_satPair_upper (q s : ℕ) (B : Values) (k n a b : ℕ) (hn : n ≤ q) (hmin : q - 6 ≤ n) :
    value2 (iter (addPair 32) n (B.atHot k)) a b ≤ (fastWindows q s B).saturatedPair k n a b := by
  have hk : min k 10 < 11 := by omega
  simp only [fastWindows, Array.getElem?_ofFn, hk, ↓reduceDIte, Option.getD_some, atHot_min]
  by_cases h : q ≤ 6
  · have hq : q - 6 = 0 := by omega
    simp only [fastSaturatedWindows, h, ↓reduceIte, hq, Nat.sub_zero, iterates_getElem? _ _ _ _ hn, Option.getD_some, le_refl]
  · have hr : n - (q - 6) ≤ 6 := by omega
    simp only [fastSaturatedWindows, h, ↓reduceIte, iterates_getElem? _ _ _ _ hr, Option.getD_some, pairFastJumpCached_eq]
    have he : n = (n - (q - 6)) + (q - 6) := by omega
    conv_lhs => rw [he]
    exact iter_pairFastJump_le 32 (q - 6) (n - (q - 6)) (by decide) (B.atHot k) a b

private theorem fast_extraPair_upper (q s : ℕ) (B : Values) (hB : B.pair.size = 11) (k d hot a b : ℕ)
    (hd : d ≤ 12) (hh : hot ≤ (if s = 0 then 0 else min 10 (q - d))) :
    (exactWindows q s B).extraPair k d hot a b ≤ (fastWindows q s B).extraPair k d hot a b := by
  by_cases hs : s = 0
  · simp only [fastWindows, hs, ↓reduceIte, le_refl]
  · have hk : min k 10 < 11 := by omega
    have hi : q - d - hot ≤ q := by omega
    rw [exact_extraPair_eq q s B hB k d hot a b hd hh]
    simp only [fastWindows, hs, ↓reduceIte, Array.getElem?_ofFn, hk, ↓reduceDIte, Option.getD_some, atHot_min]
    have h := pairFastMixedWindows_le 124 q s (by decide) (B.atHot k) d hot a b hd hh
    simpa only [mixedWindows_eq _ _ _ _ _ _ _ hd hh, iterates_getElem? _ _ _ _ hi, Option.getD_some] using h

def layerFast (T : LocalTables) (q s : ℕ) (V : Values) : Values := layerFromWindows T q s (fastWindows q s V)

theorem exactWindows_le_fast (q s : ℕ) (V : Values) (hV : V.pair.size = 11) :
    WindowLE q s (exactWindows q s V) (fastWindows q s V) := by
  refine ⟨fun _ _ _ _ _ => le_rfl, fast_extraPair_upper q s V hV, fun _ _ _ _ => le_rfl, ?_⟩
  intro k n v w hlo hhi
  rw [exact_satPair_eq q s V hV k n v w hhi]
  exact fast_satPair_upper q s V k n v w hhi hlo

theorem layerFast_pair_size (T : LocalTables) (q s : ℕ) (V : Values) : (layerFast T q s V).pair.size = 11 := by
  simp only [layerFast, layerFromWindows, Array.size_ofFn]

set_option maxHeartbeats 800000 in
theorem layer_le_fast (T : LocalTables) (q s : ℕ) {A B : Values} (h : ValuesLE A B)
    (hA : A.pair.size = 11) (hB : B.pair.size = 11) : ValuesLE (layer T q s A) (layerFast T q s B) := by
  apply layerFromWindows_mono
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hot v hd hh
    change (exactWindows q s A).extraSingle d hot v ≤ (exactWindows q s B).extraSingle d hot v
    rw [exact_extraSingle_eq q s A d hot v hd hh, exact_extraSingle_eq q s B d hot v hd hh]
    exact iter_single_mono _ _ (iter_single_mono _ _ h.single) v
  · intro k d hot v w hd hh
    refine le_trans ?_ (fast_extraPair_upper q s B hB k d hot v w hd hh)
    rw [exact_extraPair_eq q s A hA k d hot v w hd hh, exact_extraPair_eq q s B hB k d hot v w hd hh]
    apply iter_addPair_mono
    by_cases hs : s = 0
    · simp only [hs, ↓reduceIte]
      exact iter_weighted_mono 3 448 _ (h.pair k)
    · simp only [hs, ↓reduceIte]
      exact iter_addPair_mono 124 _ _ _ (h.pair k)
  · intro n v _ hn
    change (exactWindows q s A).saturatedSingle n v ≤ (exactWindows q s B).saturatedSingle n v
    rw [exact_satSingle_eq q s A n v hn, exact_satSingle_eq q s B n v hn]
    exact iter_single_mono _ _ h.single v
  · intro k n v w hMin hn
    rw [exact_satPair_eq q s A hA k n v w hn]
    exact (iter_addPair_mono 32 n _ _ (h.pair k) v w).trans (fast_satPair_upper q s B k n v w hn hMin)

def fromInitialOwnersFast (q : ℕ) (V : Values) : ℕ :=
  let diag := value1 (iter (addSingle 16) q V.single) 0
  let off := value2 (pairFastJumpCached 16 q (V.atHot 0)) 0 0
  mixture 16 diag off

def pairNumFast (T : LocalTables) (q : ℕ) : ℕ :=
  fromInitialOwnersFast q ((List.range 9).foldr (layerFast T q) initial)

private theorem foldr_layer_size (T : LocalTables) (q : ℕ) (layers : List ℕ) :
    (layers.foldr (layer T q) initial).pair.size = 11 := by
  cases layers
  · simp only [List.foldr_nil, initial, Array.size_replicate]
  · simp only [List.foldr_cons, layer_pair_size]

private theorem foldr_layerFast_size (T : LocalTables) (q : ℕ) (layers : List ℕ) :
    (layers.foldr (layerFast T q) initial).pair.size = 11 := by
  cases layers
  · simp only [List.foldr_nil, initial, Array.size_replicate]
  · simp only [List.foldr_cons, layerFast_pair_size]

private theorem foldr_layer_le_fast (T : LocalTables) (q : ℕ) (layers : List ℕ) :
    ValuesLE (layers.foldr (layer T q) initial) (layers.foldr (layerFast T q) initial) := by
  induction layers with
  | nil =>
    simp only [List.foldr_nil]
    exact ⟨fun _ => Nat.le_refl _, fun _ _ _ => Nat.le_refl _⟩
  | cons s rest ih =>
    simp only [List.foldr_cons]
    exact layer_le_fast T q s ih (foldr_layer_size T q rest) (foldr_layerFast_size T q rest)

theorem pairNum_le_pairNumFast (T : LocalTables) (q : ℕ) : pairNum T q ≤ pairNumFast T q := by
  have h := foldr_layer_le_fast T q (List.range 9)
  unfold pairNum pairNumFast fromInitialOwners fromInitialOwnersFast
  apply mixture_mono
  · exact iter_single_mono _ _ h.single 0
  · rw [pairFastJumpCached_eq]
    exact (iter_addPair_mono 16 q _ _ (h.pair 0) 0 0).trans (iter_le_pairFastJump 16 q (by decide) _ 0 0)

end ShrincsGolfCandidate.Fable.T1.PairDP.V5
