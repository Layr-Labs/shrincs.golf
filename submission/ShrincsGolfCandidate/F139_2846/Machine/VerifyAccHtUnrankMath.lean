import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdfTable

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrankMath

open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrank
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdfRows (lowerBound)
open private ways ways_eq_card waysRow digitChoices digitChoices_eq bucket unrankDigits
  unrankDigits_step unrankDigits_valid from ShrincsGolfCandidate.F139_2846.Digits
open private prefixCount prefix_mono prefix_eq_cumulative prefix_lower
  ways_above_max from ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrank

abbrev count (l : Fin 4) (k e : Nat) := cumulative (htW l) (htTargetSum l) k e
abbrev mass (l : Fin 4) (k sum d : Nat) :=
  count l k (sum - lower (htW l) k sum + 1) - count l k (sum - d + 1)
abbrev bucketAt (l : Fin 4) (k sum r : Nat) :=
  bucket (digitChoices (waysRow (htW l) (htTargetSum l) k) sum) (htW l) r

theorem width_le (l : Fin 4) : htW l ≤ 70 := by fin_cases l <;> decide

theorem sum_le (l : Fin 4) : htTargetSum l ≤ 506 := by fin_cases l <;> decide

theorem count_lt (l : Fin 4) (k e : Nat) (hk : k ≤ htL l) (he : e ≤ htTargetSum l + 1) :
    count l k e < 2 ^ 128 := by
  change cumulative (htW l) (htTargetSum l) k e < _
  rw [← VerifyAccHtCdf.count_eq_cumulative _ _ _ _ he]
  exact (VerifyAccHtCdf.count_le_pow _ _ _).trans_lt
    ((Nat.pow_le_pow_right (by fin_cases l <;> decide : 0 < htW l) hk).trans_lt
      (show htW l ^ htL l < 2 ^ 128 by fin_cases l <;> decide))

theorem rank_lt (l : Fin 4) (k sum r : Nat) (hk : k ≤ htL l) (hs : sum ≤ htTargetSum l)
    (hr : r < ways (htW l) (htTargetSum l) k sum) : r < 2 ^ 128 := by
  have hc : ways (htW l) (htTargetSum l) k sum ≤ count l k (sum + 1) := by
    change _ ≤ ∑ t ∈ Finset.range (sum + 1), ways (htW l) (htTargetSum l) k t
    rw [Finset.sum_range_succ]
    omega
  exact (hr.trans_le hc).trans (count_lt l k (sum + 1) hk (by omega))

theorem mass_start (l : Fin 4) (k sum : Nat) : mass l k sum (lower (htW l) k sum) = 0 :=
  Nat.sub_self _

private theorem mass_eq (l : Fin 4) (k sum d : Nat) (hs : sum ≤ htTargetSum l) (hd : d ≤ sum) :
    mass l k sum d = prefixCount (htW l) (htTargetSum l) k sum d := by
  have h := prefix_eq_cumulative (htW l) (htTargetSum l) k sum (lower (htW l) k sum) hs
    (by unfold lower; omega)
  rw [prefix_lower _ _ _ _ hs] at h
  have he : count l k (sum - lower (htW l) k sum + 1) = count l k (sum + 1) := by
    have ha : sum + 1 - lower (htW l) k sum = sum - lower (htW l) k sum + 1 := by unfold lower; omega
    rw [ha] at h
    have hm : count l k (sum - lower (htW l) k sum + 1) ≤ count l k (sum + 1) :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    change 0 = count l k (sum + 1) - count l k (sum - lower (htW l) k sum + 1) at h
    omega
  rw [prefix_eq_cumulative _ _ _ _ _ hs (by omega)]
  have he' : sum + 1 - d = sum - d + 1 := by omega
  simp only [mass, he, he']

theorem bucket_spec (l : Fin 4) (k sum r : Nat) (hs : sum ≤ htTargetSum l)
    (hr : r < ways (htW l) (htTargetSum l) (k + 1) sum) :
    let b := bucketAt l k sum r
    lower (htW l) k sum ≤ b.1 ∧ b.1 < upper (htW l) sum ∧ b.1 ≤ sum ∧
      b.2 < ways (htW l) (htTargetSum l) k (sum - b.1) ∧ r = mass l k sum b.1 + b.2 := by
  let b := bucketAt l k sum r
  obtain ⟨hw, hsum, hrem, he⟩ := unrankDigits_step _ _ _ _ _ hs hr
  change b.1 < htW l at hw
  change b.1 ≤ sum at hsum
  change b.2 < ways (htW l) (htTargetSum l) k (sum - b.1) at hrem
  change r = prefixCount (htW l) (htTargetSum l) k sum b.1 + b.2 at he
  change lower (htW l) k sum ≤ b.1 ∧ b.1 < upper (htW l) sum ∧ b.1 ≤ sum ∧
    b.2 < ways (htW l) (htTargetSum l) k (sum - b.1) ∧ r = mass l k sum b.1 + b.2
  refine ⟨?_, Nat.lt_min.mpr ⟨hw, by omega⟩, hsum, hrem, ?_⟩
  · unfold lower
    by_contra hn
    rw [ways_above_max _ _ _ _ ((Nat.sub_le ..).trans hs) (by omega)] at hrem
    omega
  · rwa [mass_eq _ _ _ _ hs hsum]

theorem compare (l : Fin 4) (k sum r mid : Nat) (hs : sum ≤ htTargetSum l) (hm : mid ≤ sum)
    (hr : r < ways (htW l) (htTargetSum l) (k + 1) sum) :
    r < mass l k sum mid ↔ (bucketAt l k sum r).1 < mid := by
  let b := bucketAt l k sum r
  obtain ⟨_, _, hsum, hrem, he⟩ := bucket_spec l k sum r hs hr
  change b.1 ≤ sum at hsum
  change b.2 < ways (htW l) (htTargetSum l) k (sum - b.1) at hrem
  change r = mass l k sum b.1 + b.2 at he
  change r < mass l k sum mid ↔ b.1 < mid
  have he' : r = prefixCount (htW l) (htTargetSum l) k sum b.1 + b.2 := by
    simpa only [mass_eq _ _ _ _ hs hsum] using he
  rw [mass_eq _ _ _ _ hs hm]
  constructor
  · intro h
    by_contra hn
    have hle := prefix_mono (htW l) (htTargetSum l) k sum (Nat.le_of_not_gt hn)
    omega
  · intro h
    have hle := prefix_mono (htW l) (htTargetSum l) k sum (show b.1 + 1 ≤ mid by omega)
    have hnext : prefixCount (htW l) (htTargetSum l) k sum (b.1 + 1) =
        prefixCount (htW l) (htTargetSum l) k sum b.1 +
          ways (htW l) (htTargetSum l) k (sum - b.1) := by
      rw [prefixCount, Finset.sum_range_succ, ← prefixCount, digitChoices_eq _ _ _ _ _ hs, if_pos hsum]
    omega

theorem lookup_bound (l : Fin 4) (k sum d : Nat)
    (hk : k < htL l) (hs : htTargetSum l ≤ sum + (htL l - (k + 1)) * (htW l - 1))
    (hd : d < htW l) : lowerBound l k ≤ sum - d := by
  have hl : htL l - k = htL l - (k + 1) + 1 := by omega
  unfold lowerBound
  rw [hl, Nat.add_mul, Nat.one_mul]
  omega

theorem sub128 {a b : Nat} (ha : a < 2 ^ 128) (hb : b ≤ a) :
    BitVec.ofNat 128 a - BitVec.ofNat 128 b = BitVec.ofNat 128 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (hb.trans_lt ha), Nat.mod_eq_of_lt ((Nat.sub_le ..).trans_lt ha)]
  rw [show 2 ^ 128 - b + a = a - b + 2 ^ 128 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt ((Nat.sub_le ..).trans_lt ha)]

theorem mass_word (l : Fin 4) (k sum d : Nat) (hk : k ≤ htL l) (hs : sum ≤ htTargetSum l)
    (hd : lower (htW l) k sum ≤ d) :
    BitVec.ofNat 128 (count l k (sum - lower (htW l) k sum + 1)) -
      BitVec.ofNat 128 (count l k (sum - d + 1)) = BitVec.ofNat 128 (mass l k sum d) := by
  apply sub128 (count_lt l k _ hk (by omega))
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrankMath
