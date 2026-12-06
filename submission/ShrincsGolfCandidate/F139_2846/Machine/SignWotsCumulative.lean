import ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrank

namespace ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulative

open ShrincsGolfCandidate.F139_2846.Digits BigOperators
open private ways waysRow ways_eq_card ways_succ FixedSum digitChoices digitChoices_eq bucket
  from ShrincsGolfCandidate.F139_2846.Digits
open private prefixCount bisect bisect_bounds interval_unique bucket_interval prefix_mono from ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrank

/-- Count suffixes whose digit sum is at most `s`. -/
def cumulative (w bound k s : Nat) : Nat := ∑ t ∈ Finset.range (s + 1), ways w bound k t

/-- Inclusion-exclusion formula used by the RV64 cumulative-count routine. -/
def inclusionExclusion (w k s : Nat) : Int :=
  ∑ j ∈ Finset.range (k + 1),
    if j * w ≤ s then
      (-1 : Int) ^ j * (Nat.choose k j : Int) * (Nat.choose (s - j * w + k) k : Int)
    else 0

private theorem ways_int (w bound k s : Nat) (hs : s ≤ bound) (hk : 1 ≤ k) :
    (ways w bound k s : Int) = inclExclCount w k s := by
  let S := Finset.univ.filter (fun f : Fin k → Fin w => (∑ i : Fin k, (f i).val) = s)
  have he : FixedSum w k s ≃ S := Equiv.subtypeEquivRight fun f => by simp [S]
  rw [ways_eq_card _ _ _ _ hs, Fintype.card_congr he, Fintype.card_coe]
  exact card_tuples_sum_eq_inclExcl w k s hk

private theorem initial (w k : Nat) (hw : 0 < w) (hk : 1 ≤ k) :
    inclusionExclusion w k 0 = inclExclCount w k 0 := by
  unfold inclusionExclusion inclExclCount
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · have he : j = 0 := by
      by_contra h
      exact (Nat.not_lt_of_ge hj) (Nat.mul_pos (Nat.pos_of_ne_zero h) hw)
    simp [he]
  · rfl

private theorem add_term (w k s : Nat) (hk : 1 ≤ k) :
    inclusionExclusion w k (s + 1) = inclusionExclusion w k s + inclExclCount w k (s + 1) := by
  unfold inclusionExclusion inclExclCount
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j * w ≤ s
  · have h' : j * w ≤ s + 1 := by omega
    rw [if_pos h, if_pos h', if_pos h']
    have hChoose : Nat.choose (s + 1 - j * w + k) k =
        Nat.choose (s - j * w + k) k + Nat.choose (s + 1 - j * w + (k - 1)) (k - 1) := by
      rw [show s + 1 - j * w + k = (s - j * w + k) + 1 by omega,
        show s + 1 - j * w + (k - 1) = s - j * w + k by omega]
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [Nat.choose_succ_succ, Nat.add_comm]
      rfl
    rw [hChoose, Int.natCast_add, mul_add]
  · by_cases h' : j * w ≤ s + 1
    · have he : s + 1 - j * w = 0 := by omega
      simp only [if_neg h, if_pos h', he, Nat.zero_add, Nat.choose_self, Int.natCast_one, mul_one, zero_add]
    · rw [if_neg h, if_neg h', if_neg h', add_zero]

theorem inclusionExclusion_eq (w bound k s : Nat) (hw : 0 < w) (hk : 1 ≤ k) (hs : s ≤ bound) :
    inclusionExclusion w k s = (cumulative w bound k s : Int) := by
  induction s with
  | zero =>
    rw [initial w k hw hk, ← ways_int w bound k 0 hs hk]
    simp [cumulative]
  | succ s ih =>
    rw [add_term w k s hk, ih (by omega), ← ways_int w bound k (s + 1) hs hk]
    simp only [cumulative, Finset.sum_range_succ _ (s + 1), Int.natCast_add]

private theorem prefix_cumulative (w bound k s d : Nat) (hs : s ≤ bound) (hd : d ≤ s) :
    prefixCount (digitChoices (waysRow w bound k) s) d + cumulative w bound k (s - d) =
      cumulative w bound k s := by
  induction d with
  | zero => simp [prefixCount, cumulative]
  | succ d ih =>
    have hPrev := ih (by omega)
    have hSum : cumulative w bound k (s - d) =
        cumulative w bound k (s - (d + 1)) + ways w bound k (s - d) := by
      unfold cumulative
      rw [show s - d + 1 = (s - (d + 1) + 1) + 1 by omega, Finset.sum_range_succ,
        show s - (d + 1) + 1 = s - d by omega]
    unfold prefixCount at hPrev ⊢
    rw [Finset.sum_range_succ, digitChoices_eq w bound k s d hs, if_pos (by omega)]
    omega

/-- The two cumulative counts subtracted by the machine give the number of
    suffixes skipped by moving the lower search bound from `lo` to `mid`. -/
theorem skipped_eq (w bound k s lo mid : Nat) (hs : s ≤ bound) (hlo : lo ≤ mid) (hmid : mid ≤ s) :
    cumulative w bound k (s - lo) - cumulative w bound k (s - mid) =
      prefixCount (digitChoices (waysRow w bound k) s) mid -
        prefixCount (digitChoices (waysRow w bound k) s) lo := by
  have h₀ := prefix_cumulative w bound k s lo hs (hlo.trans hmid)
  have h₁ := prefix_cumulative w bound k s mid hs hmid
  omega

private theorem ways_zero_of_large (w bound k s : Nat) (hs : s ≤ bound) (hSum : k * (w - 1) < s) :
    ways w bound k s = 0 := by
  rw [ways_eq_card _ _ _ _ hs]
  letI : IsEmpty (FixedSum w k s) := ⟨fun ds => by
    have hval (i : Fin k) : (ds.val i).val ≤ w - 1 := by
      have hi := (ds.val i).isLt
      omega
    have hsum : (∑ _ : Fin k, (w - 1)) = k * (w - 1) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      rfl
    have hcap : (∑ i : Fin k, (ds.val i).val) ≤ k * (w - 1) := by
      rw [← hsum]
      exact Finset.sum_le_sum (fun i _ => hval i)
    rw [ds.property] at hcap
    exact (Nat.not_lt_of_ge hcap) hSum⟩
  exact Fintype.card_eq_zero

private theorem prefix_lo (w bound k s : Nat) (hs : s ≤ bound) :
    prefixCount (digitChoices (waysRow w bound k) s) (s - k * (w - 1)) = 0 := by
  apply Finset.sum_eq_zero
  intro d hd
  have hd' := Finset.mem_range.mp hd
  rw [digitChoices_eq w bound k s d hs, if_pos (by omega)]
  exact ways_zero_of_large _ _ _ _ (by omega) (by omega)

private theorem prefix_hi (w bound k s : Nat) (hs : s ≤ bound) :
    prefixCount (digitChoices (waysRow w bound k) s) (min w (s + 1)) =
      ways w bound (k + 1) s := by
  rw [ways_succ _ _ _ _ hs]
  unfold prefixCount
  simp_rw [digitChoices_eq w bound k s _ hs]
  apply Finset.sum_subset (Finset.range_mono (Nat.min_le_left ..))
  intro i hi hnot
  have hi' := Finset.mem_range.mp hi
  rw [Finset.mem_range] at hnot
  have hh : ¬ i ≤ s := by omega
  rw [if_neg hh]

/-- Clipping the search interval to the possible digits and using cumulative
    counts selects the canonical digit and residual rank. -/
theorem clipped_digit (w bound k s rank : Nat) (hs : s ≤ bound) (hw : w ≤ 70)
    (hr : rank < ways w bound (k + 1) s) :
    let lo := s - k * (w - 1)
    let hi := min w (s + 1)
    let counts := digitChoices (waysRow w bound k) s
    let d := bisect (prefixCount counts) rank 7 lo hi
    (d, rank - prefixCount counts d) = bucket counts w rank := by
  dsimp only
  let lo := s - k * (w - 1)
  let hi := min w (s + 1)
  let counts := digitChoices (waysRow w bound k) s
  have hlo : prefixCount counts lo = 0 := prefix_lo w bound k s hs
  have hhi : prefixCount counts hi = ways w bound (k + 1) s := prefix_hi w bound k s hs
  have hlt : lo < hi := by
    by_contra! hle
    have h := prefix_mono counts hle
    omega
  have hspan : hi ≤ lo + 2 ^ 7 := by dsimp [hi]; omega
  let d := bisect (prefixCount counts) rank 7 lo hi
  obtain ⟨_, _, hdl, hdh⟩ :=
    bisect_bounds (prefixCount counts) rank 7 lo hi (by omega) (by omega) hlt hspan
  have hr' : rank < prefixCount counts w := by
    have h := prefix_mono counts
      (show hi ≤ w from Nat.min_le_left ..)
    omega
  obtain ⟨hbl, hbh, hsub⟩ := bucket_interval counts w rank hr'
  have he : d = (bucket counts w rank).1 := interval_unique counts rank _ _ ⟨hdl, hdh⟩ ⟨hbl, hbh⟩
  exact Prod.ext he (by change rank - prefixCount counts d = _; rw [he]; exact hsub)

private theorem ways_le (w bound k t : Nat) (ht : t ≤ bound) : ways w bound k t ≤ w ^ k := by
  rw [ways_eq_card _ _ _ _ ht]
  have h := Fintype.card_le_of_injective (f := fun s : FixedSum w k t => s.val) Subtype.val_injective
  simpa only [Fintype.card_fun, Fintype.card_fin] using h

/-- All the cumulative counts used at a layer fit in the two-limb rank. -/
theorem fits (l : Fin 4) (k s : Nat) (hk : k < htL l) (hs : s ≤ htTargetSum l) :
    cumulative (htW l) (htTargetSum l) k s < 2 ^ 128 := by
  let w := htW l
  let bound := htTargetSum l
  have hp : w ^ k ≤ w ^ (htL l - 1) :=
    Nat.pow_le_pow_right (by fin_cases l <;> decide) (by omega)
  have hTerm (i : Nat) (hi : i ∈ Finset.range (s + 1)) :
      ways w bound k i ≤ w ^ (htL l - 1) := (ways_le _ _ _ _ (by
        have h := Finset.mem_range.mp hi
        dsimp [bound]
        omega)).trans hp
  have hSum : cumulative w bound k s ≤ (s + 1) * w ^ (htL l - 1) := by
    unfold cumulative
    calc
      _ ≤ ∑ _ ∈ Finset.range (s + 1), w ^ (htL l - 1) := Finset.sum_le_sum hTerm
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_range]; rfl
  calc
    _ ≤ (s + 1) * w ^ (htL l - 1) := hSum
    _ ≤ (bound + 1) * w ^ (htL l - 1) := Nat.mul_le_mul_right _ (by dsimp [bound]; omega)
    _ < _ := by dsimp [w, bound]; fin_cases l <;> decide

end ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulative
