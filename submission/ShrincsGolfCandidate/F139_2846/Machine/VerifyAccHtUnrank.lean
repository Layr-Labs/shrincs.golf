import ShrincsGolfCandidate.F139_2846.Digits

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrank

open ShrincsGolfCandidate.F139_2846.Digits
open private ways ways_zero ways_eq_card ways_eq_layerCount waysRow bucket
  digitChoices digitChoices_eq unrankDigits unrankDigits_step from ShrincsGolfCandidate.F139_2846.Digits
open BigOperators

/-- Exclusive cumulative count of suffixes with sum below `endSum`.  The
    machine queries this with the inclusive bound one less than `endSum`. -/
def cumulative (w bound k endSum : Nat) : Nat :=
  ∑ t ∈ Finset.range endSum, ways w bound k t

private def prefixCount (w bound k s d : Nat) : Nat :=
  ∑ i ∈ Finset.range d, digitChoices (waysRow w bound k) s i

private theorem prefix_mono (w bound k s : Nat) : Monotone (prefixCount w bound k s) := by
  intro a b hab
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)

private theorem prefix_eq_cumulative (w bound k s d : Nat) (hs : s ≤ bound) (hd : d ≤ s + 1) :
    prefixCount w bound k s d = cumulative w bound k (s + 1) - cumulative w bound k (s + 1 - d) := by
  induction d with
  | zero => simp [prefixCount]
  | succ d ih =>
    have hds : d ≤ s := by omega
    have he : s + 1 - d = (s - d) + 1 := by omega
    have he' : s + 1 - (d + 1) = s - d := by omega
    have hm : cumulative w bound k (s - d + 1) ≤ cumulative w bound k (s + 1) := by
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    rw [prefixCount, Finset.sum_range_succ, ← prefixCount, ih (by omega),
      digitChoices_eq _ _ _ _ _ hs, if_pos hds, he, he']
    have hstep : cumulative w bound k (s - d + 1) =
        cumulative w bound k (s - d) + ways w bound k (s - d) := Finset.sum_range_succ ..
    omega

private theorem ways_above_max (w bound k s : Nat) (hs : s ≤ bound)
    (hmax : k * (w - 1) < s) : ways w bound k s = 0 := by
  classical
  rw [ways_eq_card _ _ _ _ hs]
  have hempty : IsEmpty {f : Fin k → Fin w // (∑ i, (f i).val) = s} := by
    refine ⟨fun ⟨f, hf⟩ => ?_⟩
    have hsum : (∑ i : Fin k, (f i).val) ≤ k * (w - 1) := by
      calc
        _ ≤ ∑ _ : Fin k, (w - 1) := Finset.sum_le_sum fun i _ => by have := (f i).isLt; omega
        _ = _ := by simp
    omega
  let := hempty
  exact Fintype.card_eq_zero

def lower (w k s : Nat) : Nat := s - k * (w - 1)
def upper (w s : Nat) : Nat := min w (s + 1)

private theorem prefix_lower (w bound k s : Nat) (hs : s ≤ bound) :
    prefixCount w bound k s (lower w k s) = 0 := by
  apply Finset.sum_eq_zero
  intro d hd
  have hlt : d < lower w k s := Finset.mem_range.mp hd
  unfold lower at hlt
  rw [digitChoices_eq _ _ _ _ _ hs, if_pos (by omega), ways_above_max _ _ _ _ (by omega) (by omega)]

/-- At each comparison the lower endpoint is feasible and the upper endpoint
    is past the rank's bucket. The width halves, rounded up. -/
def search (skip : Nat → Nat) (r : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if lo + 1 < hi then
      let mid := (lo + hi) / 2
      if r < skip mid then search skip r fuel lo mid else search skip r fuel mid hi
    else lo

theorem search_spec (skip : Nat → Nat) (r fuel lo hi : Nat) (hlo : skip lo ≤ r) (hhi : r < skip hi)
    (hlt : lo < hi) (hwidth : hi - lo ≤ 2 ^ fuel) :
    let d := search skip r fuel lo hi
    lo ≤ d ∧ d < hi ∧ skip d ≤ r ∧ r < skip (d + 1) := by
  induction fuel generalizing lo hi with
  | zero =>
    have he : lo + 1 = hi := by simp only [pow_zero] at hwidth; omega
    exact ⟨le_rfl, hlt, hlo, he ▸ hhi⟩
  | succ fuel ih =>
    rw [search]
    split
    · rename_i hwide
      let m := (lo + hi) / 2
      have hp : (2 : Nat) ^ (fuel + 1) = 2 ^ fuel * 2 := pow_succ ..
      rw [hp] at hwidth
      dsimp only
      by_cases h : r < skip m
      · rw [if_pos (show r < skip ((lo + hi) / 2) from h)]
        obtain ⟨h0, h1, h2, h3⟩ := ih lo m hlo h (by dsimp [m]; omega)
          (by dsimp [m]; omega)
        exact ⟨h0, h1.trans (show m < hi by dsimp [m]; omega), h2, h3⟩
      · rw [if_neg (show ¬r < skip ((lo + hi) / 2) from h)]
        obtain ⟨h0, h1, h2, h3⟩ := ih m hi (by omega) hhi (by dsimp [m]; omega)
          (by dsimp [m]; omega)
        exact ⟨(show lo ≤ m by dsimp [m]; omega).trans h0, h1, h2, h3⟩
    · have he : lo + 1 = hi := by omega
      exact ⟨le_rfl, hlt, hlo, he ▸ hhi⟩

/-- The cumulative search used by one iteration of `unrank_wots`. -/
def select (w bound k s r : Nat) : Nat × Nat :=
  let lo := lower w k s
  let hi := upper w s
  let skip d := cumulative w bound k (s + 1 - lo) - cumulative w bound k (s + 1 - d)
  let d := search skip r 7 lo hi
  (d, r - skip d)

theorem select_eq_bucket (w bound k s r : Nat) (hw : w ≤ 70) (hs : s ≤ bound)
    (hr : r < ways w bound (k + 1) s) :
    select w bound k s r = bucket (digitChoices (waysRow w bound k) s) w r := by
  let b := bucket (digitChoices (waysRow w bound k) s) w r
  let lo := lower w k s
  let hi := upper w s
  let skip d := cumulative w bound k (s + 1 - lo) - cumulative w bound k (s + 1 - d)
  obtain ⟨hbw, hbs, hbr, hbEq⟩ := unrankDigits_step w bound k s r hs hr
  change b.1 < w at hbw
  change b.1 ≤ s at hbs
  change b.2 < ways w bound k (s - b.1) at hbr
  change r = prefixCount w bound k s b.1 + b.2 at hbEq
  have hLower : lo ≤ b.1 := by
    change s - k * (w - 1) ≤ b.1
    by_contra hn
    rw [ways_above_max _ _ _ _ (by omega) (by omega)] at hbr
    omega
  have hUpper : b.1 < hi := by dsimp [hi, upper]; omega
  have hLoEq : cumulative w bound k (s + 1 - lo) = cumulative w bound k (s + 1) := by
    have hx := prefix_eq_cumulative w bound k s lo hs (by dsimp [lo, lower]; omega)
    rw [prefix_lower w bound k s hs] at hx
    have hm : cumulative w bound k (s + 1 - lo) ≤ cumulative w bound k (s + 1) :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.sub_le ..))
    omega
  have hEq (d : Nat) (hd : d ≤ hi) : skip d = prefixCount w bound k s d := by
    have h : hi ≤ s + 1 := Nat.min_le_right .. 
    change cumulative w bound k (s + 1 - lo) - cumulative w bound k (s + 1 - d) = _
    rw [hLoEq, prefix_eq_cumulative w bound k s d hs (by omega)]
  have hb₀ : skip b.1 ≤ r := by rw [hEq _ (by omega)]; omega
  have hb₁ : r < skip (b.1 + 1) := by
    rw [hEq _ (by omega), prefixCount, Finset.sum_range_succ, ← prefixCount,
      digitChoices_eq _ _ _ _ _ hs, if_pos hbs]
    omega
  have hHi : r < skip hi := by
    rw [hEq _ le_rfl] at ⊢
    rw [hEq _ (by omega)] at hb₁
    exact hb₁.trans_le (prefix_mono w bound k s (by omega))
  let d := search skip r 7 lo hi
  have hWidth : hi - lo ≤ 2 ^ 7 := by
    have h : hi ≤ w := Nat.min_le_left ..
    omega
  obtain ⟨_, hdHi, hd₀, hd₁⟩ :=
    search_spec skip r 7 lo hi (show skip lo ≤ r by dsimp [skip]; omega) hHi (by omega) hWidth
  change d < hi at hdHi
  change skip d ≤ r at hd₀
  change r < skip (d + 1) at hd₁
  have hUniq : d = b.1 := by
    rw [hEq b.1 (by omega)] at hb₀
    rw [hEq (b.1 + 1) (by omega)] at hb₁
    rw [hEq d (by omega)] at hd₀
    rw [hEq (d + 1) (by omega)] at hd₁
    rcases lt_trichotomy d b.1 with h | h | h
    · have hmon := prefix_mono w bound k s (show d + 1 ≤ b.1 by omega)
      omega
    · exact h
    · have hmon := prefix_mono w bound k s (show b.1 + 1 ≤ d by omega)
      omega
  change (d, r - skip d) = b
  rw [hUniq, hEq _ (by omega), hbEq, Nat.add_sub_cancel_left]

/-- Fixed-sum digits obtained using at most seven cumulative comparisons per
    digit. The remaining sum is the last digit, as in the image. -/
def digits (w bound : Nat) : (n : Nat) → Nat → Nat → (Fin n → Nat)
  | 0, _, _ => Fin.elim0
  | 1, s, _ => fun _ => s
  | k + 2, s, r =>
    let b := select w bound (k + 1) s r
    Fin.cons b.1 (digits w bound (k + 1) (s - b.1) b.2)

private theorem digits_eq (w bound n s r : Nat) (hw : w ≤ 70)
    (hs : s ≤ bound) (hr : r < ways w bound n s) :
    digits w bound n s r = unrankDigits w bound n s r := by
  induction n generalizing s r with
  | zero => rfl
  | succ n ih =>
    obtain ⟨_, hd, hrem, _⟩ := unrankDigits_step w bound n s r hs hr
    cases n with
    | zero =>
      rw [ways_zero _ _ _ ((Nat.sub_le ..).trans hs)] at hrem
      have he : s = (bucket (digitChoices (waysRow w bound 0) s) w r).1 := by
        split_ifs at hrem <;> omega
      funext i
      have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
      subst i
      simpa only [digits, unrankDigits, Fin.cons_zero] using he
    | succ k =>
      rw [digits, unrankDigits, select_eq_bucket _ _ _ _ _ hw hs hr]
      rw [ih _ _ ((Nat.sub_le ..).trans hs) hrem]

theorem digits_eq_unrankWots (l : Fin 4) (r : Fin (layerCount l)) :
    digits (htW l) (htTargetSum l) (htL l) (htTargetSum l) r.val = unrankWots l r := by
  exact digits_eq _ _ _ _ _ (by fin_cases l <;> decide) le_rfl (by rw [ways_eq_layerCount]; exact r.isLt)

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrank
