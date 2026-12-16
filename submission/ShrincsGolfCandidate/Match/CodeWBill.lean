-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CodeWLaw
import ShrincsGolfCandidate.Match.CodeWTables

/-! Convert the route-specific table bounds to the list of prior choices
used by the load argument. The two light contributions use the same path
weights as the heavy contribution. -/
namespace ShrincsGolfCandidate.CodeW.Route
open Cen (lst lst_ofFn get_ofFn card_path sq_mean)

theorem pathCov_nonneg (U : Nat) [NeZero U] (S : Set Choice) (p : Pth U) :
    0 ≤ pathCov U S p :=
  umean_nonneg fun _ => by split_ifs <;> norm_num

/-- **Heavy and light part** of direct coverage using joint fractional light-pair bound `SplitLe`. -/
theorem split_path_light (U q : Nat) [NeZero U] (hu : Pair54.Lane.Route U) {a b c : ℚ} (hs : SplitLe U q a b c) :
    ∃ lt hv : (Fin q → Choice) → ℚ, (∀ H, 0 ≤ lt H ∧ 0 ≤ hv H ∧ covDir U (Set.range H) = lt H + hv H) ∧
      umean _ hv ≤ a ∧ umean _ (fun H => lt H ^ 2) ≤ (b + c) / (U * 2 ^ 44 : Nat) := by
  obtain ⟨wt, hw, h1, h2, h3⟩ := hs
  refine ⟨fun H => umean (Pth U) fun p => wt H p * pathCov U (Set.range H) p,
    fun H => umean (Pth U) fun p => (1 - wt H p) * pathCov U (Set.range H) p, fun H => ⟨?_, ?_, ?_⟩, h1, ?_⟩
  · exact umean_nonneg fun p => mul_nonneg (hw H p).1 (pathCov_nonneg U _ p)
  · exact umean_nonneg fun p => mul_nonneg (sub_nonneg.mpr (hw H p).2) (pathCov_nonneg U _ p)
  · rw [Pair54.Row.directMean hu H, ← umean_add]
    simp only [Pair54.Row.pathEq17 hu]
    exact umean_congr fun p => by ring
  · have s : ∀ H : Fin q → Choice, _ := fun H =>
      sq_mean (fun p => wt H p * pathCov U (Set.range H) p)
        (fun p => wt H p * pathCov U (Set.range H) p)
        (fun p => mul_nonneg (hw H p).1 (pathCov_nonneg U _ p))
        (fun _ => le_rfl)
    refine (umean_mono s).trans ?_
    simp only [div_eq_mul_inv]
    rw [umean_mul_right, umean_add, card_path]
    exact mul_le_mul_of_nonneg_right (add_le_add h2 h3) (by positivity)

/-- **Light and heavy part** for loads up to 28. -/
theorem class_split {upper : ℕ → ℕ → ℕ} (hT : TableFacts upper) {k : Nat} (hk : k < 3) : ∃ LT HV : List Choice → ℚ,
    (∀ l, 0 ≤ LT l ∧ 0 ≤ HV l) ∧ (∀ l, l.length ≤ 28 → covDir (Sheet.own k) (lst l) = LT l + HV l) ∧ (∀ l, 28 < l.length → LT l = 0 ∧ HV l = 0) ∧
    ∀ q ≤ 28, umean (Fin q → Choice) (fun H => HV (List.ofFn H)) ≤ Sheet.at2 SheetSplit.Hc k q / 2 ^ 140 ∧
      umean (Fin q → Choice) (fun H => LT (List.ofFn H) ^ 2) ≤
        (Sheet.at2 SheetSplit.Lc k q / 2 ^ 165 + Sheet.at2 SheetSplit.Pu k q / 2 ^ 320) / (Sheet.own k * 2 ^ 44 : Nat) := by
  have key : ∀ q ≤ 28, ∃ lt hv : (Fin q → Choice) → ℚ, (∀ H, 0 ≤ lt H ∧ 0 ≤ hv H ∧ covDir (Sheet.own k) (Set.range H) = lt H + hv H) ∧
      umean _ hv ≤ Sheet.at2 SheetSplit.Hc k q / 2 ^ 140 ∧ umean _ (fun H => lt H ^ 2) ≤
        (Sheet.at2 SheetSplit.Lc k q / 2 ^ 165 + Sheet.at2 SheetSplit.Pu k q / 2 ^ 320) / (Sheet.own k * 2 ^ 44 : Nat) := by
    intro q hq
    interval_cases k
    · exact split_path_light 16 q (.inl rfl) (hT.split16 q hq)
    · exact split_path_light 32 q (.inr (.inl rfl)) (hT.split32 q hq)
    · exact split_path_light 64 q (.inr (.inr rfl)) (hT.split64 q hq)
  choose! lt hv h1 h2 h3 using key
  refine ⟨fun l => if l.length ≤ 28 then lt l.length l.get else 0, fun l => if l.length ≤ 28 then hv l.length l.get else 0, fun l => ?_, fun l hl => ?_,
    fun l hl => ?_, fun q hq => ⟨?_, ?_⟩⟩
  · by_cases h : l.length ≤ 28
    · simp only [if_pos h]; exact ⟨(h1 _ h _).1, (h1 _ h _).2.1⟩
    · simp only [if_neg h]; exact ⟨le_rfl, le_rfl⟩
  · simp only [if_pos hl]
    rw [← (h1 _ hl _).2.2, ← lst_ofFn, List.ofFn_get]
  · exact ⟨if_neg (not_le.mpr hl), if_neg (not_le.mpr hl)⟩
  · refine le_trans (le_of_eq (umean_congr fun H => ?_)) (h2 q hq)
    exact (if_pos (show (List.ofFn H).length ≤ 28 by rw [List.length_ofFn]; exact hq)).trans (get_ofFn (G := hv) H)
  · refine le_trans (le_of_eq (umean_congr fun H => ?_)) (h3 q hq)
    exact congrArg (· ^ 2) ((if_pos (show (List.ofFn H).length ≤ 28 by rw [List.length_ofFn]; exact hq)).trans (get_ofFn (G := lt) H))

/-- The load grid reuses the 128 bound strictly above 64. -/
theorem mean_le {upper : ℕ → ℕ → ℕ} (hT : TableFacts upper)
    {k i : Nat} (hk : k < 3) (hi : i ≤ 128) :
    umean (Fin i → Choice) (fun H => covDir (Sheet.own k) (lst (List.ofFn H))) ≤
      Pair54.Loss.units 200 (meanNum upper k i) := by
  simp only [lst_ofFn]
  by_cases small : i ≤ 64
  · exact hT.mean k hk i small
  have far : MeanLe (Sheet.own k) 128 (Pair54.Loss.units 200 (meanNum upper k 128)) :=
    hT.far k hk 2 (by decide)
  have e : meanNum upper k i = meanNum upper k 128 := by
    change meanNum upper k i = upper k 128
    simp only [meanNum, nextLoad, if_neg (show i ≠ 0 by omega),
      if_neg (show ¬ i ≤ 28 by omega), if_neg (show ¬ i ≤ 44 by omega),
      if_neg (show ¬ i ≤ 48 by omega), if_neg (show ¬ i ≤ 52 by omega),
      if_neg (show ¬ i ≤ 56 by omega), if_neg small]
  rw [e]
  exact mean_mono hi far

end ShrincsGolfCandidate.CodeW.Route
