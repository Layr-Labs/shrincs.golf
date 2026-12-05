import ShrincsGolfCandidate.Fable.T1.PairContinuationV5

/-! The terminal layer starts with constant continuation probability. -/

namespace ShrincsGolfCandidate.Fable.T1.PairDP.V5

def terminalWindows : Windows := ⟨fun _ _ _ => scale, fun _ _ _ _ _ => scale, fun _ _ => scale, fun _ _ _ _ => scale⟩

private theorem ceilDiv_mul_eq (n d : ℕ) (hd : 0 < d) : ceilDiv (d * n) d = n := by
  unfold ceilDiv
  have hr : d - 1 < d := by omega
  rw [show d * n + d - 1 = (d - 1) + n * d by rw [Nat.mul_comm d n]; omega,
    Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hr, zero_add]

private theorem iter_succ_apply {α : Type} (f : α → α) (n : ℕ) (x : α) : iter f (n + 1) x = f (iter f n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (f x)

private theorem terminal_single (d r : ℕ) (hd : 1 ≤ d) (a : ℕ) :
    value1 (iter (addSingle d) r initial.single) a = scale := by
  induction r generalizing a with
  | zero =>
    have ha : min a 11 < 12 := by omega
    simp only [iter, value1, initial, Array.getElem?_replicate, ha, ↓reduceIte, Option.getD_some]
  | succ r ih =>
    rw [iter_succ_apply, value1_addSingle, ih, ih]
    change ceilDiv ((d - 1) * scale + 1 * scale) d = _
    rw [← Nat.add_mul, Nat.sub_add_cancel hd]
    exact ceilDiv_mul_eq scale d (by omega)

private theorem terminal_pair_weighted (c d : ℕ) (hd : 0 < d) (hc : 2 * c ≤ d)
    (r : ℕ) (k a b : ℕ) : value2 (iter (addWeightedPair c d) r (initial.atHot k)) a b = scale := by
  induction r generalizing a b with
  | zero =>
    have hk : min k 10 < 11 := by omega
    have ha : min a 7 < 8 := by omega
    have hb : min b 7 < 8 := by omega
    simp only [iter, value2, Values.atHot, initial, Array.getElem?_replicate, hk, ha, hb, ↓reduceIte, Option.getD_some]
  | succ r ih =>
    rw [iter_succ_apply, value2_addWeightedPair, ih, ih, ih, ← Nat.add_mul, ← Nat.add_mul]
    rw [show d - 2 * c + c + c = d by omega]
    exact ceilDiv_mul_eq scale d hd

private theorem terminal_inner_pair (c d r : ℕ) (hd : 0 < d) (hc : 2 * c ≤ d)
    (h k a b : ℕ) : value2 (iter (addPair 32) h (iter (addWeightedPair c d) r (initial.atHot k))) a b = scale := by
  induction h generalizing a b with
  | zero => exact terminal_pair_weighted c d hd hc r k a b
  | succ h ih =>
    rw [iter_succ_apply, value2_addPair, ih, ih, ih]
    change ceilDiv (32 * scale) 32 = scale
    exact ceilDiv_mul_eq scale 32 (by decide)

private theorem terminal_inner_single (d r : ℕ) (hd : 1 ≤ d) (h a : ℕ) :
    value1 (iter (addSingle 32) h (iter (addSingle d) r initial.single)) a = scale := by
  induction h generalizing a with
  | zero => exact terminal_single d r hd a
  | succ h ih =>
    rw [iter_succ_apply, value1_addSingle, ih, ih]
    change ceilDiv (32 * scale) 32 = scale
    exact ceilDiv_mul_eq scale 32 (by decide)

private theorem terminal_single_eq (q s d h a : ℕ) (hd : d ≤ 12)
    (hh : h ≤ if s = 0 then 0 else min 10 (q - d)) :
    (exactWindows q s initial).extraSingle d h a = terminalWindows.extraSingle d h a := by
  rw [exact_extraSingle_eq q s initial d h a hd hh]
  exact terminal_inner_single _ _ (by split_ifs <;> decide) h a

private theorem terminal_pair_eq (q s k d h a b : ℕ) (hd : d ≤ 12)
    (hh : h ≤ if s = 0 then 0 else min 10 (q - d)) :
    (exactWindows q s initial).extraPair k d h a b = terminalWindows.extraPair k d h a b := by
  rw [exact_extraPair_eq q s initial (by rfl) k d h a b hd hh]
  by_cases hs : s = 0
  · simp only [hs, if_true]
    exact terminal_inner_pair 3 448 (q - d - h) (by decide) (by decide) h k a b
  · simp only [hs, if_false, addPair]
    exact terminal_inner_pair 1 124 (q - d - h) (by decide) (by decide) h k a b

private theorem terminal_sat_single_eq (q s n a : ℕ) (hn : n ≤ q) :
    (exactWindows q s initial).saturatedSingle n a = terminalWindows.saturatedSingle n a := by
  rw [exact_satSingle_eq q s initial n a hn]
  exact terminal_single 32 n (by decide) a

private theorem terminal_sat_pair_eq (q s k n a b : ℕ) (hn : n ≤ q) :
    (exactWindows q s initial).saturatedPair k n a b = terminalWindows.saturatedPair k n a b := by
  rw [exact_satPair_eq q s initial (by rfl) k n a b hn]
  exact terminal_pair_weighted 1 32 (by decide) (by decide) n k a b

theorem terminalWindows_checked (q s : ℕ) :
    WindowLE q s (exactWindows q s initial) terminalWindows ∧ WindowLE q s terminalWindows (exactWindows q s initial) := by
  constructor
  · exact ⟨fun d h a hd hh => (terminal_single_eq q s d h a hd hh).le,
      fun k d h a b hd hh => (terminal_pair_eq q s k d h a b hd hh).le,
      fun n a _ hn => (terminal_sat_single_eq q s n a hn).le,
      fun k n a b _ hn => (terminal_sat_pair_eq q s k n a b hn).le⟩
  · exact ⟨fun d h a hd hh => (terminal_single_eq q s d h a hd hh).ge,
      fun k d h a b hd hh => (terminal_pair_eq q s k d h a b hd hh).ge,
      fun n a _ hn => (terminal_sat_single_eq q s n a hn).ge,
      fun k n a b _ hn => (terminal_sat_pair_eq q s k n a b hn).ge⟩

theorem terminal_branch_eq (T : LocalTables) (q s k a b : ℕ) (hk : k ≤ 10) (ha : a ≤ 7) (hb : b ≤ 7) :
    layerPairBranches T q s (exactWindows q s initial) k a b = layerPairBranches T q s terminalWindows k a b := by
  have h₁ := layerPairBranches_mono T (terminalWindows_checked q s).1 k a b hk ha hb
  have h₂ := layerPairBranches_mono T (terminalWindows_checked q s).2 k a b hk ha hb
  exact Prod.ext (le_antisymm h₁.1 h₂.1) (le_antisymm h₁.2 h₂.2)

theorem terminal_shared_eq (T : LocalTables) (q s a : ℕ) (ha : a ≤ 11) :
    layerSharedEntry T q (exactWindows q s initial) a = layerSharedEntry T q terminalWindows a :=
  le_antisymm (layerSharedEntry_mono T (terminalWindows_checked q s).1 a ha)
    (layerSharedEntry_mono T (terminalWindows_checked q s).2 a ha)

theorem layer_terminal_eq (T : LocalTables) (q s : ℕ) : layer T q s initial = layerFromWindows T q s terminalWindows := by
  unfold layer layerFromWindows
  refine congrArg₂ Values.mk ?_ ?_
  · apply congrArg (Array.ofFn : (Fin 12 → ℕ) → Array ℕ)
    funext a
    exact terminal_shared_eq T q s a.val (Nat.le_of_lt_succ a.isLt)
  · apply congrArg (Array.ofFn : (Fin 11 → PairValues) → Array PairValues)
    funext k
    apply congrArg (Array.ofFn : (Fin 8 → Array ℕ) → PairValues)
    funext a
    apply congrArg (Array.ofFn : (Fin 8 → ℕ) → Array ℕ)
    funext b
    rw [terminal_branch_eq T q s k.val a.val b.val (Nat.le_of_lt_succ k.isLt) (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt)]

theorem terminal_shared_stable (T : LocalTables) (q a : ℕ) (hq : 14 ≤ q) (ha : a ≤ 11) :
    layerSharedEntry T q terminalWindows a = layerSharedEntry T 14 terminalWindows a := by
  by_cases hz : a = 0
  · rw [layerSharedEntry, layerSharedEntry, if_pos (Or.inl hz), if_pos (Or.inl hz)]
  · simp only [layerSharedEntry, if_neg (by omega : ¬ (a = 0 ∨ q < a)),
      if_neg (by omega : ¬ (a = 0 ∨ 14 < a)), terminalWindows]

theorem terminal_branch_stable (T : LocalTables) (q s k a b : ℕ) (hq : 14 ≤ q) (ha : a ≤ 7) (hb : b ≤ 7) :
    layerPairBranches T q s terminalWindows k a b = layerPairBranches T 14 8 terminalWindows k a b := by
  by_cases hz : a = 0 ∨ b = 0
  · unfold layerPairBranches
    rw [if_pos (hz.imp_right Or.inl), if_pos (hz.imp_right Or.inl)]
  · simp only [layerPairBranches, if_neg (by omega : ¬ (a = 0 ∨ b = 0 ∨ q < a + b)),
      if_neg (by omega : ¬ (a = 0 ∨ b = 0 ∨ 14 < a + b)), terminalWindows]

theorem layer_terminal_stable (T : LocalTables) (q s : ℕ) (hq : 14 ≤ q) (hs : s ≠ 0) :
    layer T q s initial = layer T 14 8 initial := by
  rw [layer_terminal_eq, layer_terminal_eq]
  unfold layerFromWindows
  refine congrArg₂ Values.mk ?_ ?_
  · apply congrArg (Array.ofFn : (Fin 12 → ℕ) → Array ℕ)
    funext a
    exact terminal_shared_stable T q a.val hq (Nat.le_of_lt_succ a.isLt)
  · apply congrArg (Array.ofFn : (Fin 11 → PairValues) → Array PairValues)
    funext k
    apply congrArg (Array.ofFn : (Fin 8 → Array ℕ) → PairValues)
    funext a
    apply congrArg (Array.ofFn : (Fin 8 → ℕ) → Array ℕ)
    funext b
    rw [terminal_branch_stable T q s k.val a.val b.val hq (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt)]
    simp only [tagMixture, if_neg hs, Nat.reduceEqDiff, if_false]

end ShrincsGolfCandidate.Fable.T1.PairDP.V5
