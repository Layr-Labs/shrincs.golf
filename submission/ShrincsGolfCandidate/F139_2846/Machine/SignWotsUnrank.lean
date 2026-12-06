import ShrincsGolfCandidate.F139_2846.Digits

namespace ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrank

open ShrincsGolfCandidate.F139_2846.Digits BigOperators
open private waysRow ways ways_succ ways_eq_layerCount bucket bucket_spec digitChoices
  digitChoices_eq unrankDigits
  from ShrincsGolfCandidate.F139_2846.Digits

private def prefixCount (counts : Nat → Nat) (i : Nat) : Nat :=
  ∑ j ∈ Finset.range i, counts j

private theorem prefix_mono (counts : Nat → Nat) : Monotone (prefixCount counts) :=
  fun _ _ h => Finset.sum_le_sum_of_subset (Finset.range_mono h)

private def bisect (count : Nat → Nat) (rank : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | n + 1, lo, hi =>
    if lo + 1 < hi then
      let mid := (lo + hi) / 2
      if rank < count mid then bisect count rank n lo mid
      else bisect count rank n mid hi
    else lo

private theorem bisect_bounds (count : Nat → Nat) (rank n lo hi : Nat)
    (hlo : count lo ≤ rank) (hhi : rank < count hi) (hlt : lo < hi)
    (hspan : hi ≤ lo + 2 ^ n) :
    let d := bisect count rank n lo hi
    lo ≤ d ∧ d < hi ∧ count d ≤ rank ∧ rank < count (d + 1) := by
  induction n generalizing lo hi with
  | zero =>
    have he : lo + 1 = hi := by simp at hspan; omega
    exact ⟨le_rfl, hlt, hlo, he.symm ▸ hhi⟩
  | succ n ih =>
    rw [pow_succ] at hspan
    by_cases h : lo + 1 < hi
    · simp only [bisect, if_pos h]
      let mid := (lo + hi) / 2
      have hlm : lo < mid := by dsimp [mid]; omega
      have hmh : mid < hi := by dsimp [mid]; omega
      change (let d := if rank < count mid then bisect count rank n lo mid else
        bisect count rank n mid hi
        lo ≤ d ∧ d < hi ∧ count d ≤ rank ∧ rank < count (d + 1))
      split
      · rename_i hmid
        obtain ⟨h₁, h₂, h₃, h₄⟩ :=
          ih lo mid hlo hmid hlm (by dsimp [mid]; omega)
        exact ⟨h₁, h₂.trans hmh, h₃, h₄⟩
      · rename_i hmid
        obtain ⟨h₁, h₂, h₃, h₄⟩ :=
          ih mid hi (Nat.le_of_not_gt hmid) hhi hmh (by dsimp [mid]; omega)
        exact ⟨hlm.le.trans h₁, h₂, h₃, h₄⟩
    · have he : lo + 1 = hi := by omega
      rw [bisect, if_neg h]
      exact ⟨le_rfl, hlt, hlo, he.symm ▸ hhi⟩

private theorem bucket_interval (counts : Nat → Nat) (w r : Nat)
    (hr : r < prefixCount counts w) :
    let p := bucket counts w r
    prefixCount counts p.1 ≤ r ∧ r < prefixCount counts (p.1 + 1) ∧ r - prefixCount counts p.1 = p.2 := by
  obtain ⟨_, hrem, he⟩ := bucket_spec counts w r hr
  change r = prefixCount counts (bucket counts w r).1 + (bucket counts w r).2 at he
  dsimp only
  have hnext (i : Nat) : prefixCount counts (i + 1) = prefixCount counts i + counts i :=
    Finset.sum_range_succ _ _
  rw [hnext]
  omega

private theorem interval_unique (counts : Nat → Nat) (r i j : Nat)
    (hi : prefixCount counts i ≤ r ∧ r < prefixCount counts (i + 1))
    (hj : prefixCount counts j ≤ r ∧ r < prefixCount counts (j + 1)) : i = j := by
  rcases lt_trichotomy i j with hij | he | hji
  · have hm := prefix_mono counts (show i + 1 ≤ j by omega)
    omega
  · exact he
  · have hm := prefix_mono counts (show j + 1 ≤ i by omega)
    omega

private def selectDigit (counts : Nat → Nat) (w r : Nat) : Nat × Nat :=
  let d := bisect (prefixCount counts) r 7 0 w
  (d, r - prefixCount counts d)

private theorem selectDigit_eq (counts : Nat → Nat) (w r : Nat)
    (hw : w ≤ 128) (hr : r < prefixCount counts w) :
    selectDigit counts w r = bucket counts w r := by
  have hz : prefixCount counts 0 = 0 := by simp [prefixCount]
  have hw' : 0 < w := by
    by_contra! h
    have he : w = 0 := by omega
    rw [he, hz] at hr
    omega
  let d := bisect (prefixCount counts) r 7 0 w
  obtain ⟨_, _, hdl, hdh⟩ := bisect_bounds (prefixCount counts) r 7 0 w
    (by rw [hz]; exact Nat.zero_le _) hr hw' hw
  obtain ⟨hbl, hbh, hsub⟩ := bucket_interval counts w r hr
  have he : d = (bucket counts w r).1 := interval_unique counts r _ _ ⟨hdl, hdh⟩ ⟨hbl, hbh⟩
  exact Prod.ext he (by change r - prefixCount counts d = _; rw [he]; exact hsub)

def binaryUnrank (w bound : Nat) : (k : Nat) → Nat → Nat → Fin k → Nat
  | 0, _, _ => Fin.elim0
  | k + 1, s, r =>
    let b := selectDigit (digitChoices (waysRow w bound k) s) w r
    Fin.cons b.1 (binaryUnrank w bound k (s - b.1) b.2)

private theorem unrank_eq (w bound k s r : Nat) (hw : w ≤ 128)
    (hs : s ≤ bound) (hr : r < ways w bound k s) :
    binaryUnrank w bound k s r = unrankDigits w bound k s r := by
  induction k generalizing s r with
  | zero => rfl
  | succ k ih =>
    let counts := digitChoices (waysRow w bound k) s
    have hsum : ways w bound (k + 1) s = prefixCount counts w := by
      rw [ways_succ _ _ _ _ hs]
      simp only [prefixCount, counts, digitChoices_eq _ _ _ _ _ hs]
    have hr' := hsum ▸ hr
    let b := bucket counts w r
    have hb := selectDigit_eq counts w r hw hr'
    obtain ⟨_, hrem, _⟩ := bucket_spec counts w r hr'
    have htail : b.2 < ways w bound k (s - b.1) := by
      change b.2 < counts b.1 at hrem
      rw [show counts b.1 = (if b.1 ≤ s then ways w bound k (s - b.1) else 0)
        from digitChoices_eq _ _ _ _ _ hs] at hrem
      split_ifs at hrem
      · exact hrem
      · omega
    simp only [binaryUnrank, unrankDigits]
    change Fin.cons (α := fun _ : Fin (k + 1) => Nat) (selectDigit counts w r).1
      (binaryUnrank w bound k (s - (selectDigit counts w r).1) (selectDigit counts w r).2) =
      Fin.cons (α := fun _ : Fin (k + 1) => Nat) b.1 (unrankDigits w bound k (s - b.1) b.2)
    rw [hb, ih _ _ ((Nat.sub_le ..).trans hs) htail]

/-- Binary search over the prefix sums selects the same digit and residual
    rank as the specification's linear bucket selection at every position. -/
theorem binary_unrank_eq (l : Fin 4) (r : Fin (layerCount l)) :
    binaryUnrank (htW l) (htTargetSum l) (htL l) (htTargetSum l) r.val = unrankWots l r :=
  unrank_eq _ _ _ _ _ (by fin_cases l <;> decide) le_rfl
    (by rw [ways_eq_layerCount]; exact r.isLt)

end ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrank
