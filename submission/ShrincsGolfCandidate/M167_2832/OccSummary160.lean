import ShrincsGolfCandidate.M167_2832.ParamsFts
import ShrincsGolfCandidate.M167_2832.OccReplay0
import ShrincsGolfCandidate.M167_2832.OccReplay0b
import ShrincsGolfCandidate.M167_2832.OccReplay0c
import ShrincsGolfCandidate.M167_2832.OccReplay1
import ShrincsGolfCandidate.M167_2832.OccReplay1a
import ShrincsGolfCandidate.M167_2832.OccReplay1b
import ShrincsGolfCandidate.M167_2832.OccReplay2
import ShrincsGolfCandidate.M167_2832.OccReplay2a
import ShrincsGolfCandidate.M167_2832.OccReplay2b
import ShrincsGolfCandidate.M167_2832.OccReplay3
import ShrincsGolfCandidate.M167_2832.OccReplay3a
import ShrincsGolfCandidate.M167_2832.OccReplay3b
import ShrincsGolfCandidate.M167_2832.OccReplay3c
import ShrincsGolfCandidate.M167_2832.OccReplay4
import ShrincsGolfCandidate.M167_2832.OccReplay4a
import ShrincsGolfCandidate.M167_2832.OccReplay4b
import ShrincsGolfCandidate.Fable.T1.NegAssoc
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Powerset

/-!
# `M167_2832` Certified `2^160` Occupancy Summary & Second-Moment Witnesses (`OccSummary160.lean`)

Combines the 16 low-RAM kernel-verified DP replay shards (`OccReplay0` .. `OccReplay4b`) with:
1. Exact inclusion-exclusion `p16Ub` (`Pr[∃ o, all 16 leaves of owner o hit]`),
2. Exact cascade bound `pCascUb` (via `OccDP.binom16Q_tail_le_b16Tail`),
3. Disjoint per-`r_max` break-up bound `buRow` (`r_max = 1..10`),
4. Exact repeated-squaring load PMF upper bound `pLoad` for `Bin(LOAD_R97, 1/M_PR)`
   (`LOAD_R97 = 2^40 + 2^33 + 2^21`, `M_PR = 199,108,642,961`) + first-order stochastic dominance
   `avg_mono_p` for all surviving position counts `m ≥ M_PR`,
5. Kernel-checked total occupancy mean `MU_TOT_160 / 2^160`, deterministic 6-pair
   bound `EP2_160 / 2^160`, and second-moment witness `M2_B6_256 / 2^256`.
-/

namespace ShrincsGolfCandidate.M167_2832.OccSummary160

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.OccLocalData0 (UNIT UNIT_BITS ZC)
open ShrincsGolfCandidate.M167_2832.OccDP
open ShrincsGolfCandidate.M167_2832.OccReplay0
open ShrincsGolfCandidate.M167_2832.OccReplay0b
open ShrincsGolfCandidate.M167_2832.OccReplay0c
open ShrincsGolfCandidate.M167_2832.OccReplay1
open ShrincsGolfCandidate.M167_2832.OccReplay1a
open ShrincsGolfCandidate.M167_2832.OccReplay1b
open ShrincsGolfCandidate.M167_2832.OccReplay2
open ShrincsGolfCandidate.M167_2832.OccReplay2a
open ShrincsGolfCandidate.M167_2832.OccReplay2b
open ShrincsGolfCandidate.M167_2832.OccReplay3
open ShrincsGolfCandidate.M167_2832.OccReplay3a
open ShrincsGolfCandidate.M167_2832.OccReplay3b
open ShrincsGolfCandidate.M167_2832.OccReplay3c
open ShrincsGolfCandidate.M167_2832.OccReplay4
open ShrincsGolfCandidate.M167_2832.OccReplay4a
open ShrincsGolfCandidate.M167_2832.OccReplay4b
open ShrincsGolfCandidate.Fable.T1.NegAssoc (avg avg_mono_fn avg_le_avg_shift monotone_shift)
open scoped BigOperators

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-! ### 1. Unified Lookup Tables from `OccReplay0` .. `OccReplay4b` -/

def mainRowAt (q : Nat) : List Nat :=
  if q < 20 then listGetListNat mainRows0 q
  else if q < 23 then listGetListNat mainRows0b (q - 20)
  else if q < 26 then listGetListNat mainRows0c (q - 23)
  else if q < 29 then listGetListNat mainRows1 (q - 26)
  else if q < 32 then listGetListNat mainRows1a (q - 29)
  else if q < 35 then listGetListNat mainRows1b (q - 32)
  else if q < 38 then listGetListNat mainRows2 (q - 35)
  else if q < 41 then listGetListNat mainRows2a (q - 38)
  else if q < 44 then listGetListNat mainRows2b (q - 41)
  else if q < 47 then listGetListNat mainRows3 (q - 44)
  else if q < 50 then listGetListNat mainRows3a (q - 47)
  else if q < 53 then listGetListNat mainRows3b (q - 50)
  else if q < 56 then listGetListNat mainRows3c (q - 53)
  else if q < 59 then listGetListNat mainRows4 (q - 56)
  else if q < 62 then listGetListNat mainRows4a (q - 59)
  else listGetListNat mainRows4b (q - 62)

def prefRowAt (q : Nat) : List Nat :=
  if q < 20 then listGetListNat prefRows0 q
  else if q < 23 then listGetListNat prefRows0b (q - 20)
  else if q < 26 then listGetListNat prefRows0c (q - 23)
  else if q < 29 then listGetListNat prefRows1 (q - 26)
  else if q < 32 then listGetListNat prefRows1a (q - 29)
  else if q < 35 then listGetListNat prefRows1b (q - 32)
  else if q < 38 then listGetListNat prefRows2 (q - 35)
  else if q < 41 then listGetListNat prefRows2a (q - 38)
  else if q < 44 then listGetListNat prefRows2b (q - 41)
  else if q < 47 then listGetListNat prefRows3 (q - 44)
  else if q < 50 then listGetListNat prefRows3a (q - 47)
  else if q < 53 then listGetListNat prefRows3b (q - 50)
  else if q < 56 then listGetListNat prefRows3c (q - 53)
  else if q < 59 then listGetListNat prefRows4 (q - 56)
  else if q < 62 then listGetListNat prefRows4a (q - 59)
  else listGetListNat prefRows4b (q - 62)

theorem mainRowAt_eq {q : Nat} (hq : q ≤ Q_CUT) :
    mainRowAt q =
      [diagVal q 0, diagVal q 4, diagVal q 5, diagVal q 6,
       diagVal q 7, diagVal q 8, diagVal q 9, diagVal q 10] := by
  unfold mainRowAt
  by_cases h0 : q < 20
  · rw [if_pos h0]
    simpa [OccReplay0.qStart] using (main_eq_0 (i := q) (by unfold OccReplay0.qCount; omega)).symm
  · rw [if_neg h0]
    by_cases h1 : q < 23
    · rw [if_pos h1]
      have h := (main_eq_0b (i := q - 20) (by unfold OccReplay0b.qCount; omega)).symm
      simpa [OccReplay0b.qStart, show 20 + (q - 20) = q by omega] using h
    · rw [if_neg h1]
      by_cases h2 : q < 26
      · rw [if_pos h2]
        have h := (main_eq_0c (i := q - 23) (by unfold OccReplay0c.qCount; omega)).symm
        simpa [OccReplay0c.qStart, show 23 + (q - 23) = q by omega] using h
      · rw [if_neg h2]
        by_cases h3 : q < 29
        · rw [if_pos h3]
          have h := (main_eq_1 (i := q - 26) (by unfold OccReplay1.qCount; omega)).symm
          simpa [OccReplay1.qStart, show 26 + (q - 26) = q by omega] using h
        · rw [if_neg h3]
          by_cases h4 : q < 32
          · rw [if_pos h4]
            have h := (main_eq_1a (i := q - 29) (by unfold OccReplay1a.qCount; omega)).symm
            simpa [OccReplay1a.qStart, show 29 + (q - 29) = q by omega] using h
          · rw [if_neg h4]
            by_cases h5 : q < 35
            · rw [if_pos h5]
              have h := (main_eq_1b (i := q - 32) (by unfold OccReplay1b.qCount; omega)).symm
              simpa [OccReplay1b.qStart, show 32 + (q - 32) = q by omega] using h
            · rw [if_neg h5]
              by_cases h6 : q < 38
              · rw [if_pos h6]
                have h := (main_eq_2 (i := q - 35) (by unfold OccReplay2.qCount; omega)).symm
                simpa [OccReplay2.qStart, show 35 + (q - 35) = q by omega] using h
              · rw [if_neg h6]
                by_cases h7 : q < 41
                · rw [if_pos h7]
                  have h := (main_eq_2a (i := q - 38) (by unfold OccReplay2a.qCount; omega)).symm
                  simpa [OccReplay2a.qStart, show 38 + (q - 38) = q by omega] using h
                · rw [if_neg h7]
                  by_cases h8 : q < 44
                  · rw [if_pos h8]
                    have h := (main_eq_2b (i := q - 41) (by unfold OccReplay2b.qCount; omega)).symm
                    simpa [OccReplay2b.qStart, show 41 + (q - 41) = q by omega] using h
                  · rw [if_neg h8]
                    by_cases h9 : q < 47
                    · rw [if_pos h9]
                      have h := (main_eq_3 (i := q - 44) (by unfold OccReplay3.qCount; omega)).symm
                      simpa [OccReplay3.qStart, show 44 + (q - 44) = q by omega] using h
                    · rw [if_neg h9]
                      by_cases h10 : q < 50
                      · rw [if_pos h10]
                        have h := (main_eq_3a (i := q - 47) (by unfold OccReplay3a.qCount; omega)).symm
                        simpa [OccReplay3a.qStart, show 47 + (q - 47) = q by omega] using h
                      · rw [if_neg h10]
                        by_cases h11 : q < 53
                        · rw [if_pos h11]
                          have h := (main_eq_3b (i := q - 50) (by unfold OccReplay3b.qCount; omega)).symm
                          simpa [OccReplay3b.qStart, show 50 + (q - 50) = q by omega] using h
                        · rw [if_neg h11]
                          by_cases h12 : q < 56
                          · rw [if_pos h12]
                            have h := (main_eq_3c (i := q - 53) (by unfold OccReplay3c.qCount; omega)).symm
                            simpa [OccReplay3c.qStart, show 53 + (q - 53) = q by omega] using h
                          · rw [if_neg h12]
                            by_cases h13 : q < 59
                            · rw [if_pos h13]
                              have h := (main_eq_4 (i := q - 56) (by unfold OccReplay4.qCount; omega)).symm
                              simpa [OccReplay4.qStart, show 56 + (q - 56) = q by omega] using h
                            · rw [if_neg h13]
                              by_cases h14 : q < 62
                              · rw [if_pos h14]
                                have h := (main_eq_4a (i := q - 59) (by unfold OccReplay4a.qCount; omega)).symm
                                simpa [OccReplay4a.qStart, show 59 + (q - 59) = q by omega] using h
                              · rw [if_neg h14]
                                have h := (main_eq_4b (i := q - 62) (by unfold OccReplay4b.qCount Q_CUT at *; omega)).symm
                                simpa [OccReplay4b.qStart, show 62 + (q - 62) = q by omega] using h

theorem prefRowAt_eq {q : Nat} (hq16 : 16 ≤ q) (hq : q ≤ Q_CUT) :
    prefRowAt q =
      [prefVal q 2, prefVal q 3, prefVal q 4, prefVal q 5, prefVal q 6] := by
  unfold prefRowAt
  by_cases h0 : q < 20
  · rw [if_pos h0]
    simpa [OccReplay0.qStart] using (pref_eq_0 (i := q) (by unfold OccReplay0.qCount; omega) (by unfold OccReplay0.qStart; omega)).symm
  · rw [if_neg h0]
    by_cases h1 : q < 23
    · rw [if_pos h1]
      have h := (pref_eq_0b (i := q - 20) (by unfold OccReplay0b.qCount; omega)).symm
      simpa [OccReplay0b.qStart, show 20 + (q - 20) = q by omega] using h
    · rw [if_neg h1]
      by_cases h2 : q < 26
      · rw [if_pos h2]
        have h := (pref_eq_0c (i := q - 23) (by unfold OccReplay0c.qCount; omega)).symm
        simpa [OccReplay0c.qStart, show 23 + (q - 23) = q by omega] using h
      · rw [if_neg h2]
        by_cases h3 : q < 29
        · rw [if_pos h3]
          have h := (pref_eq_1 (i := q - 26) (by unfold OccReplay1.qCount; omega)).symm
          simpa [OccReplay1.qStart, show 26 + (q - 26) = q by omega] using h
        · rw [if_neg h3]
          by_cases h4 : q < 32
          · rw [if_pos h4]
            have h := (pref_eq_1a (i := q - 29) (by unfold OccReplay1a.qCount; omega)).symm
            simpa [OccReplay1a.qStart, show 29 + (q - 29) = q by omega] using h
          · rw [if_neg h4]
            by_cases h5 : q < 35
            · rw [if_pos h5]
              have h := (pref_eq_1b (i := q - 32) (by unfold OccReplay1b.qCount; omega)).symm
              simpa [OccReplay1b.qStart, show 32 + (q - 32) = q by omega] using h
            · rw [if_neg h5]
              by_cases h6 : q < 38
              · rw [if_pos h6]
                have h := (pref_eq_2 (i := q - 35) (by unfold OccReplay2.qCount; omega)).symm
                simpa [OccReplay2.qStart, show 35 + (q - 35) = q by omega] using h
              · rw [if_neg h6]
                by_cases h7 : q < 41
                · rw [if_pos h7]
                  have h := (pref_eq_2a (i := q - 38) (by unfold OccReplay2a.qCount; omega)).symm
                  simpa [OccReplay2a.qStart, show 38 + (q - 38) = q by omega] using h
                · rw [if_neg h7]
                  by_cases h8 : q < 44
                  · rw [if_pos h8]
                    have h := (pref_eq_2b (i := q - 41) (by unfold OccReplay2b.qCount; omega)).symm
                    simpa [OccReplay2b.qStart, show 41 + (q - 41) = q by omega] using h
                  · rw [if_neg h8]
                    by_cases h9 : q < 47
                    · rw [if_pos h9]
                      have h := (pref_eq_3 (i := q - 44) (by unfold OccReplay3.qCount; omega)).symm
                      simpa [OccReplay3.qStart, show 44 + (q - 44) = q by omega] using h
                    · rw [if_neg h9]
                      by_cases h10 : q < 50
                      · rw [if_pos h10]
                        have h := (pref_eq_3a (i := q - 47) (by unfold OccReplay3a.qCount; omega)).symm
                        simpa [OccReplay3a.qStart, show 47 + (q - 47) = q by omega] using h
                      · rw [if_neg h10]
                        by_cases h11 : q < 53
                        · rw [if_pos h11]
                          have h := (pref_eq_3b (i := q - 50) (by unfold OccReplay3b.qCount; omega)).symm
                          simpa [OccReplay3b.qStart, show 50 + (q - 50) = q by omega] using h
                        · rw [if_neg h11]
                          by_cases h12 : q < 56
                          · rw [if_pos h12]
                            have h := (pref_eq_3c (i := q - 53) (by unfold OccReplay3c.qCount; omega)).symm
                            simpa [OccReplay3c.qStart, show 53 + (q - 53) = q by omega] using h
                          · rw [if_neg h12]
                            by_cases h13 : q < 59
                            · rw [if_pos h13]
                              have h := (pref_eq_4 (i := q - 56) (by unfold OccReplay4.qCount; omega)).symm
                              simpa [OccReplay4.qStart, show 56 + (q - 56) = q by omega] using h
                            · rw [if_neg h13]
                              by_cases h14 : q < 62
                              · rw [if_pos h14]
                                have h := (pref_eq_4a (i := q - 59) (by unfold OccReplay4a.qCount; omega)).symm
                                simpa [OccReplay4a.qStart, show 59 + (q - 59) = q by omega] using h
                              · rw [if_neg h14]
                                have h := (pref_eq_4b (i := q - 62) (by unfold OccReplay4b.qCount Q_CUT at *; omega)).symm
                                simpa [OccReplay4b.qStart, show 62 + (q - 62) = q by omega] using h

private def listGetN : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: as, n + 1 => listGetN as n

def diagTbl (q r : Nat) : Nat :=
  match r with
  | 0  => listGetN (mainRowAt q) 0
  | 4  => listGetN (mainRowAt q) 1
  | 5  => listGetN (mainRowAt q) 2
  | 6  => listGetN (mainRowAt q) 3
  | 7  => listGetN (mainRowAt q) 4
  | 8  => listGetN (mainRowAt q) 5
  | 9  => listGetN (mainRowAt q) 6
  | 10 => listGetN (mainRowAt q) 7
  | _  => UNIT

def prefTbl (q k : Nat) : Nat :=
  match k with
  | 2 => listGetN (prefRowAt q) 0
  | 3 => listGetN (prefRowAt q) 1
  | 4 => listGetN (prefRowAt q) 2
  | 5 => listGetN (prefRowAt q) 3
  | 6 => listGetN (prefRowAt q) 4
  | _ => UNIT

private theorem listGetN_0 (a : Nat) (as : List Nat) : listGetN (a :: as) 0 = a := rfl
private theorem listGetN_succ (a : Nat) (as : List Nat) (n : Nat) :
    listGetN (a :: as) (n + 1) = listGetN as n := rfl

private theorem diagTbl_0 (q : Nat) : diagTbl q 0 = listGetN (mainRowAt q) 0 := rfl
private theorem diagTbl_4 (q : Nat) : diagTbl q 4 = listGetN (mainRowAt q) 1 := rfl
private theorem diagTbl_5 (q : Nat) : diagTbl q 5 = listGetN (mainRowAt q) 2 := rfl
private theorem diagTbl_6 (q : Nat) : diagTbl q 6 = listGetN (mainRowAt q) 3 := rfl
private theorem diagTbl_7 (q : Nat) : diagTbl q 7 = listGetN (mainRowAt q) 4 := rfl
private theorem diagTbl_8 (q : Nat) : diagTbl q 8 = listGetN (mainRowAt q) 5 := rfl
private theorem diagTbl_9 (q : Nat) : diagTbl q 9 = listGetN (mainRowAt q) 6 := rfl
private theorem diagTbl_10 (q : Nat) : diagTbl q 10 = listGetN (mainRowAt q) 7 := rfl

private theorem prefTbl_2 (q : Nat) : prefTbl q 2 = listGetN (prefRowAt q) 0 := rfl
private theorem prefTbl_3 (q : Nat) : prefTbl q 3 = listGetN (prefRowAt q) 1 := rfl
private theorem prefTbl_4 (q : Nat) : prefTbl q 4 = listGetN (prefRowAt q) 2 := rfl
private theorem prefTbl_5 (q : Nat) : prefTbl q 5 = listGetN (prefRowAt q) 3 := rfl
private theorem prefTbl_6 (q : Nat) : prefTbl q 6 = listGetN (prefRowAt q) 4 := rfl

theorem diagTbl_eq_diagVal {q r : Nat} (hq : q ≤ Q_CUT)
    (hr : r = 0 ∨ (4 ≤ r ∧ r ≤ 10)) : diagTbl q r = diagVal q r := by
  have hm := mainRowAt_eq hq
  rcases hr with rfl | ⟨h4, h10⟩
  · rw [diagTbl_0, hm, listGetN_0]
  · interval_cases r
    · rw [diagTbl_4, hm, listGetN_succ, listGetN_0]
    · rw [diagTbl_5, hm, listGetN_succ, listGetN_succ, listGetN_0]
    · rw [diagTbl_6, hm, listGetN_succ, listGetN_succ, listGetN_succ, listGetN_0]
    · rw [diagTbl_7, hm, listGetN_succ, listGetN_succ, listGetN_succ, listGetN_succ, listGetN_0]
    · rw [diagTbl_8, hm, listGetN_succ, listGetN_succ, listGetN_succ, listGetN_succ, listGetN_succ, listGetN_0]
    · rw [diagTbl_9, hm, listGetN_succ, listGetN_succ, listGetN_succ, listGetN_succ, listGetN_succ, listGetN_succ, listGetN_0]
    · rw [diagTbl_10, hm, listGetN_succ, listGetN_succ, listGetN_succ, listGetN_succ, listGetN_succ, listGetN_succ, listGetN_succ, listGetN_0]

theorem prefTbl_eq_prefVal {q k : Nat} (hq16 : 16 ≤ q) (hq : q ≤ Q_CUT)
    (hk2 : 2 ≤ k) (hk6 : k ≤ 6) : prefTbl q k = prefVal q k := by
  have hp := prefRowAt_eq hq16 hq
  interval_cases k
  · rw [prefTbl_2, hp, listGetN_0]
  · rw [prefTbl_3, hp, listGetN_succ, listGetN_0]
  · rw [prefTbl_4, hp, listGetN_succ, listGetN_succ, listGetN_0]
  · rw [prefTbl_5, hp, listGetN_succ, listGetN_succ, listGetN_succ, listGetN_0]
  · rw [prefTbl_6, hp, listGetN_succ, listGetN_succ, listGetN_succ, listGetN_succ, listGetN_0]

/-! ### 2. Exact Inclusion-Exclusion `p16Ub`, Cascade `pCascUb`, and Break-up `buRow` -/

private def choose16 : Nat → Nat
  | 0 => 1 | 1 => 16 | 2 => 120 | 3 => 560 | 4 => 1820 | 5 => 4368
  | 6 => 8008 | 7 => 11440 | 8 => 12870 | 9 => 11440 | 10 => 8008
  | 11 => 4368 | 12 => 1820 | 13 => 560 | 14 => 120 | 15 => 16 | 16 => 1
  | _ => 0

private theorem choose16_eq {j : Nat} (hj : j < 17) : choose16 j = Nat.choose 16 j := by
  interval_cases j <;> decide +kernel

def surj256Int (q : Nat) : Int :=
  (List.range 17).foldl (fun acc j =>
    acc + (if j % 2 = 1 then (-1 : Int) else 1) * ((choose16 j * (256 - j) ^ q : Nat) : Int)) 0

def p16Ub (q : Nat) : Nat :=
  if q < 16 then 0 else min UNIT (cdiv (16 * (surj256Int q).toNat * UNIT) (256 ^ q))

/-- Fast kernel-friendly `b16Tail n t` using Pascal recurrence (no `Finset.sum` or `Nat.choose`). -/
private def b16PartialSum (n : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | steps + 1, k, ch, acc =>
    b16PartialSum n steps (k + 1) (ch * (n - k) / (k + 1)) (acc + ch * 15 ^ (n - k))

def b16TailFast (n t : Nat) : Nat :=
  if t < n then cdiv ((16 ^ n - b16PartialSum n (t + 1) 0 1 0) * UNIT) (16 ^ n) else 0

private theorem b16PartialSum_eq (n : Nat) :
    ∀ steps k acc,
      b16PartialSum n steps k (n.choose k) acc =
        acc + ∑ j ∈ Finset.range steps, n.choose (k + j) * 15 ^ (n - (k + j))
  | 0, k, acc => by simp [b16PartialSum]
  | steps + 1, k, acc => by
    rw [b16PartialSum]
    have hnext : n.choose k * (n - k) / (k + 1) = n.choose (k + 1) := by
      have h := Nat.choose_succ_right_eq n k
      rw [Nat.mul_comm] at h
      rw [← h, Nat.mul_div_cancel_left _ (Nat.succ_pos k)]
    rw [hnext, b16PartialSum_eq n steps (k + 1) (acc + n.choose k * 15 ^ (n - k)),
      Finset.sum_range_succ', Nat.add_zero]
    have hshift : ∑ j ∈ Finset.range steps, n.choose (k + 1 + j) * 15 ^ (n - (k + 1 + j)) =
        ∑ j ∈ Finset.range steps, n.choose (k + (j + 1)) * 15 ^ (n - (k + (j + 1))) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show k + 1 + j = k + (j + 1) by omega]
    rw [hshift]; simp only [Nat.add_zero]; omega

theorem b16TailFast_eq (n t : Nat) : b16TailFast n t = b16Tail n t := by
  unfold b16TailFast b16Tail
  by_cases htn : t < n
  · rw [if_pos htn, if_pos htn]
    have hps := b16PartialSum_eq n (t + 1) 0 0
    simp only [Nat.choose_zero_right, Nat.zero_add] at hps
    rw [hps]
  · rw [if_neg htn, if_neg htn]

def pCascUb (q : Nat) : Nat :=
  if q < 16 then 0
  else
    ((List.range' 1 (q / 16)).map fun k =>
      let rem := q - 16 * k
      let need := 16 - k
      if need ≤ rem then min UNIT (16 * b16TailFast rem (need - 1)) else 0).foldl max 0

def buRow (q : Nat) : Nat :=
  if q < 16 then 0
  else
    let p := p16Ub q
    let pc := pCascUb q
    let t1  := rnd1 (p * diagTbl q 4)
    let t2  := rnd1 (p * diagTbl q 5)
    let t3  := rnd1 (p * diagTbl q 6)
    let t4  := rnd1 (p * rnd1 (min UNIT (pc + 2 * p + prefTbl q 2) * diagTbl q 7))
    let t5  := rnd1 (p * rnd1 (min UNIT (pc + 3 * p + prefTbl q 3) * diagTbl q 8))
    let t6  := rnd1 (p * rnd1 (min UNIT (pc + 4 * p + prefTbl q 4) * diagTbl q 9))
    let t7  := rnd1 (p * rnd1 (min UNIT (pc + 5 * p + prefTbl q 5) * diagTbl q 10))
    let t8  := rnd1 (p * min UNIT (pc + 6 * p + prefTbl q 6))
    let t9  := rnd1 (p * min UNIT (pc + 7 * p + prefTbl q 6))
    let t10 := rnd1 (p * min UNIT (pc + 8 * p + prefTbl q 6))
    min UNIT (t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8 + t9 + t10)

theorem p16Ub_le_unit (q : Nat) : p16Ub q ≤ UNIT := by
  unfold p16Ub; split_ifs
  · exact Nat.zero_le _
  · exact min_le_left _ _

theorem buRow_le_unit (q : Nat) : buRow q ≤ UNIT := by
  unfold buRow; split_ifs
  · exact Nat.zero_le _
  · exact min_le_left _ _

private theorem unit_pos_q : (0 : ℚ) < (UNIT : ℚ) := by
  change (0 : ℚ) < ((2 ^ 160 : Nat) : ℚ)
  rw [Nat.cast_pow]; exact pow_pos (by norm_num) 160

private theorem foldl_max_ge (l : List Nat) (a : Nat) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x xs ih => exact (le_max_left a x).trans (ih (max a x))

private theorem foldl_max_ge_mem (l : List Nat) (a : Nat) {x : Nat} (hx : x ∈ l) :
    x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hys
    · exact (le_max_right a x).trans (foldl_max_ge ys (max a x))
    · exact ih (max a y) hys

/-- Soundness of `pCascUb`: for any `k ≥ 1` with `16*k ≤ q` and `16 - k ≤ q - 16*k`,
    `min 1 (16 * Pr[Bin(q - 16*k, 1/16) ≥ 16 - k]) ≤ pCascUb q / UNIT`. -/
theorem pCascUb_sound {q k : Nat} (hk1 : 1 ≤ k) (hkq : 16 * k ≤ q) (hneed : 16 - k ≤ q - 16 * k) :
    min (1 : ℚ) ((16 : ℚ) * ∑ j ∈ Finset.Ioc (16 - k - 1) (q - 16 * k), binom16Q (q - 16 * k) j) ≤
      (pCascUb q : ℚ) / (UNIT : ℚ) := by
  have hq16 : ¬ (q < 16) := by omega
  have hmem : min UNIT (16 * b16TailFast (q - 16 * k) (16 - k - 1)) ∈
      ((List.range' 1 (q / 16)).map fun k' =>
        let rem := q - 16 * k'
        let need := 16 - k'
        if need ≤ rem then min UNIT (16 * b16TailFast rem (need - 1)) else 0) := by
    refine List.mem_map.mpr ⟨k, ?_, ?_⟩
    · rw [List.mem_range']; exact ⟨k - 1, by omega, by omega⟩
    · simp only [hneed, ↓reduceIte]
  have hle_nat : min UNIT (16 * b16Tail (q - 16 * k) (16 - k - 1)) ≤ pCascUb q := by
    unfold pCascUb; rw [if_neg hq16, ← b16TailFast_eq]
    exact foldl_max_ge_mem _ 0 hmem
  have hle_q : ((min UNIT (16 * b16Tail (q - 16 * k) (16 - k - 1)) : Nat) : ℚ) ≤ (pCascUb q : ℚ) :=
    Nat.cast_le.mpr hle_nat
  refine le_trans ?_ (div_le_div_of_nonneg_right hle_q unit_pos_q.le)
  have hbt := binom16Q_tail_le_b16Tail (q - 16 * k) (16 - k - 1)
  have h16 : (16 : ℚ) * (∑ j ∈ Finset.Ioc (16 - k - 1) (q - 16 * k), binom16Q (q - 16 * k) j) ≤
      ((16 * b16Tail (q - 16 * k) (16 - k - 1) : Nat) : ℚ) / (UNIT : ℚ) := by
    have := mul_le_mul_of_nonneg_left hbt (by norm_num : (0 : ℚ) ≤ 16)
    simpa [mul_div_assoc, Nat.cast_mul] using this
  by_cases hcap : UNIT ≤ 16 * b16Tail (q - 16 * k) (16 - k - 1)
  · rw [Nat.min_eq_left hcap, div_self unit_pos_q.ne']
    exact min_le_left _ _
  · rw [Nat.min_eq_right (Nat.le_of_not_ge hcap)]
    exact (min_le_right _ _).trans h16

private theorem foldl_add_range_int (n : Nat) (f : Nat → Int) :
    (List.range n).foldl (fun acc i => acc + f i) 0 = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ, ih]

private theorem neg_one_pow_if (j : Nat) :
    (if j % 2 = 1 then (-1 : Int) else 1) = (-1 : Int) ^ j := by
  rcases Nat.even_or_odd j with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · simp [← two_mul, pow_mul]
  · simp [show (2 * t + 1) % 2 = 1 by omega, pow_succ, pow_mul]

/-- Exact inclusion-exclusion count of `f : Fin q → Fin 16 × Fin 16` covering all 16 leaves of
    a fixed owner `o : Fin 16`. -/
theorem card_hitAll16_owner (q : Nat) (o : Fin 16) :
    ((Finset.univ.filter fun f : Fin q → Fin 16 × Fin 16 =>
        ∀ x : Fin 16, ∃ i : Fin q, f i = (o, x)).card : Int) = surj256Int q := by
  classical
  have hfilt : ∀ f : Fin q → Fin 16 × Fin 16,
      (if ∀ x : Fin 16, ∃ i : Fin q, f i = (o, x) then (1 : Int) else 0) =
      ∑ S ∈ (Finset.univ : Finset (Fin 16)).powerset,
        (-1 : Int) ^ S.card * (if ∀ x ∈ S, ∀ i : Fin q, f i ≠ (o, x) then (1 : Int) else 0) := by
    intro f
    let miss : Finset (Fin 16) := Finset.univ.filter fun x => ∀ i : Fin q, f i ≠ (o, x)
    have hsub : ∀ S : Finset (Fin 16),
        (∀ x ∈ S, ∀ i : Fin q, f i ≠ (o, x)) ↔ S ⊆ miss := by
      intro S; simp only [miss, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    have hrhs : ∑ S ∈ (Finset.univ : Finset (Fin 16)).powerset,
          (-1 : Int) ^ S.card * (if ∀ x ∈ S, ∀ i : Fin q, f i ≠ (o, x) then (1 : Int) else 0) =
        ∑ S ∈ miss.powerset, (-1 : Int) ^ S.card := by
      have h1 : ∀ S ∈ (Finset.univ : Finset (Fin 16)).powerset,
          (-1 : Int) ^ S.card * (if ∀ x ∈ S, ∀ i : Fin q, f i ≠ (o, x) then (1 : Int) else 0) =
          if S ∈ miss.powerset then (-1 : Int) ^ S.card else 0 := by
        intro S _
        by_cases hS : S ⊆ miss
        · rw [if_pos ((hsub S).mpr hS), if_pos (Finset.mem_powerset.mpr hS), mul_one]
        · rw [if_neg (mt (hsub S).mp hS), if_neg (mt Finset.mem_powerset.mp hS), mul_zero]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
      congr 1; ext S; simp
    rw [hrhs]
    by_cases hcov : ∀ x : Fin 16, ∃ i : Fin q, f i = (o, x)
    · have hempty : miss = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        obtain ⟨i, hi⟩ := hcov x
        exact (Finset.mem_filter.mp hx).2 i hi
      rw [if_pos hcov, hempty]; simp
    · have hne : miss.Nonempty := by
        push Not at hcov; obtain ⟨x, hx⟩ := hcov
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
      rw [if_neg hcov]
      have hzero : ∑ S ∈ miss.powerset, (-1 : Int) ^ S.card = 0 := by
        obtain ⟨a, ha⟩ := hne
        have hpart := Finset.sum_powerset_insert (Finset.notMem_erase a miss)
          (fun S => (-1 : Int) ^ S.card)
        rw [Finset.insert_erase ha] at hpart
        rw [hpart]
        have hneg : ∀ S ∈ (miss.erase a).powerset,
            (-1 : Int) ^ (insert a S).card = - ((-1 : Int) ^ S.card) := by
          intro S hS
          have hna : a ∉ S := fun h => Finset.notMem_erase a miss (Finset.mem_powerset.mp hS h)
          rw [Finset.card_insert_of_notMem hna, pow_succ]; ring
        rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib, add_neg_cancel]
      exact hzero.symm
  have hsum : ((Finset.univ.filter fun f : Fin q → Fin 16 × Fin 16 =>
        ∀ x : Fin 16, ∃ i : Fin q, f i = (o, x)).card : Int) =
      ∑ f : Fin q → Fin 16 × Fin 16,
        if ∀ x : Fin 16, ∃ i : Fin q, f i = (o, x) then (1 : Int) else 0 := by
    rw [← Finset.sum_filter]; simp
  rw [hsum]
  simp_rw [hfilt]
  rw [Finset.sum_comm]
  have hcardS : ∀ S : Finset (Fin 16),
      (∑ f : Fin q → Fin 16 × Fin 16,
        (-1 : Int) ^ S.card * (if ∀ x ∈ S, ∀ i : Fin q, f i ≠ (o, x) then (1 : Int) else 0)) =
      (-1 : Int) ^ S.card * (((256 - S.card) ^ q : Nat) : Int) := by
    intro S
    rw [← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    let allowed : Finset (Fin 16 × Fin 16) := Finset.univ.filter fun p => ¬ (p.1 = o ∧ p.2 ∈ S)
    have hcardA : allowed.card = 256 - S.card := by
      have hbad : (Finset.univ.filter fun p : Fin 16 × Fin 16 => p.1 = o ∧ p.2 ∈ S).card = S.card := by
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp; exact (Finset.mem_filter.mp hp).2.2
        · intro p1 hp1 p2 hp2 h2
          exact Prod.ext ((Finset.mem_filter.mp hp1).2.1.trans (Finset.mem_filter.mp hp2).2.1.symm) h2
        · intro x hx; exact ⟨(o, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hx⟩, rfl⟩
      have hcompl := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 16 × Fin 16)))
        (p := fun p : Fin 16 × Fin 16 => p.1 = o ∧ p.2 ∈ S)
      have huniv : (Finset.univ : Finset (Fin 16 × Fin 16)).card = 256 := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      rw [hbad, huniv] at hcompl
      change (Finset.univ.filter fun p : Fin 16 × Fin 16 => ¬ (p.1 = o ∧ p.2 ∈ S)).card = 256 - S.card
      omega
    have hbij : (Finset.univ.filter fun f : Fin q → Fin 16 × Fin 16 => ∀ x ∈ S, ∀ i : Fin q, f i ≠ (o, x)).card =
        Fintype.card (Fin q → {p : Fin 16 × Fin 16 // p ∈ allowed}) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun f hf => fun i => ⟨f i, ?_⟩) ?_ ?_ ?_
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rintro ⟨h1, h2⟩
        exact (Finset.mem_filter.mp hf).2 (f i).2 h2 i (Prod.ext h1 rfl)
      · intro _ _; exact Finset.mem_univ _
      · intro f1 _ f2 _ h; funext i; exact congrArg Subtype.val (congrFun h i)
      · intro g _
        refine ⟨fun i => (g i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx i heq => ?_⟩, ?_⟩
        · have hmem := (Finset.mem_filter.mp (g i).2).2
          dsimp only at heq; rw [heq] at hmem; exact hmem ⟨rfl, hx⟩
        · funext i; rfl
    rw [hbij, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hcardA]
  rw [Finset.sum_congr rfl (fun S _ => hcardS S)]
  have hpart : (Finset.univ : Finset (Fin 16)).powerset =
      (Finset.range 17).biUnion (fun j => (Finset.univ : Finset (Fin 16)).powersetCard j) := by
    ext S
    simp only [Finset.mem_powerset, Finset.subset_univ, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, true_and, true_iff]
    exact ⟨S.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S), rfl⟩
  rw [hpart, Finset.sum_biUnion]
  · unfold surj256Int
    rw [foldl_add_range_int]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j < 17 := Finset.mem_range.mp hj
    have hconst : ∀ S ∈ (Finset.univ : Finset (Fin 16)).powersetCard j,
        (-1 : Int) ^ S.card * (((256 - S.card) ^ q : Nat) : Int) =
        (-1 : Int) ^ j * (((256 - j) ^ q : Nat) : Int) := by
      intro S hS; rw [(Finset.mem_powersetCard.mp hS).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, neg_one_pow_if, choose16_eq hjlt]
    push_cast; ring
  · intro i _ j _ hij
    change Disjoint _ _; rw [Finset.disjoint_left]; intro S hSi hSj
    exact hij ((Finset.mem_powersetCard.mp hSi).2.symm.trans (Finset.mem_powersetCard.mp hSj).2)

/-- Union bound over all 16 owners: `Pr[∃ o : Fin 16, all 16 leaves of o hit in q draws] ≤ p16Ub q / UNIT`. -/
theorem card_existsOwnerAll16_le_p16Ub (q : Nat) :
    ((Finset.univ.filter fun f : Fin q → Fin 16 × Fin 16 =>
        ∃ o : Fin 16, ∀ x : Fin 16, ∃ i : Fin q, f i = (o, x)).card : ℚ) / (256 : ℚ) ^ q ≤
      (p16Ub q : ℚ) / (UNIT : ℚ) := by
  classical
  by_cases hq16 : q < 16
  · have hempty : (Finset.univ.filter fun f : Fin q → Fin 16 × Fin 16 =>
        ∃ o : Fin 16, ∀ x : Fin 16, ∃ i : Fin q, f i = (o, x)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro f hf
      obtain ⟨o, ho⟩ := (Finset.mem_filter.mp hf).2
      have hsurj : Function.Surjective (fun i : Fin q => (f i).2) := fun x => by
        obtain ⟨i, hi⟩ := ho x; exact ⟨i, congrArg Prod.snd hi⟩
      have hle := Fintype.card_le_of_surjective _ hsurj
      simp only [Fintype.card_fin] at hle; omega
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    exact div_nonneg (Nat.cast_nonneg _) unit_pos_q.le
  · have hnat_le : (Finset.univ.filter fun f : Fin q → Fin 16 × Fin 16 =>
        ∃ o : Fin 16, ∀ x : Fin 16, ∃ i : Fin q, f i = (o, x)).card ≤ 16 * (surj256Int q).toNat := by
      have hsub : (Finset.univ.filter fun f : Fin q → Fin 16 × Fin 16 =>
            ∃ o : Fin 16, ∀ x : Fin 16, ∃ i : Fin q, f i = (o, x)) ⊆
          (Finset.univ : Finset (Fin 16)).biUnion (fun o =>
            Finset.univ.filter fun f : Fin q → Fin 16 × Fin 16 =>
              ∀ x : Fin 16, ∃ i : Fin q, f i = (o, x)) := by
        intro f hf
        obtain ⟨o, ho⟩ := (Finset.mem_filter.mp hf).2
        exact Finset.mem_biUnion.mpr ⟨o, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩⟩
      refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
      have hcard_o (o : Fin 16) : (Finset.univ.filter fun f : Fin q → Fin 16 × Fin 16 =>
            ∀ x : Fin 16, ∃ i : Fin q, f i = (o, x)).card = (surj256Int q).toNat := by
        have h := card_hitAll16_owner q o
        omega
      simp_rw [hcard_o]; simp
    have hle1 : ((Finset.univ.filter fun f : Fin q → Fin 16 × Fin 16 =>
          ∃ o : Fin 16, ∀ x : Fin 16, ∃ i : Fin q, f i = (o, x)).card : ℚ) / (256 : ℚ) ^ q ≤ 1 := by
      rw [div_le_one (pow_pos (by norm_num) _)]
      have hcu := Finset.card_le_univ (Finset.univ.filter fun f : Fin q → Fin 16 × Fin 16 =>
        ∃ o : Fin 16, ∀ x : Fin 16, ∃ i : Fin q, f i = (o, x))
      have hcardF : Fintype.card (Fin q → Fin 16 × Fin 16) = 256 ^ q := by
        rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      rw [hcardF] at hcu; exact_mod_cast hcu
    unfold p16Ub; rw [if_neg hq16]
    by_cases hcap : UNIT ≤ cdiv (16 * (surj256Int q).toNat * UNIT) (256 ^ q)
    · rw [Nat.min_eq_left hcap, div_self unit_pos_q.ne']; exact hle1
    · rw [Nat.min_eq_right (Nat.le_of_not_ge hcap)]
      have hc := cdiv_le_rat (16 * (surj256Int q).toNat * UNIT) (256 ^ q) (Nat.pow_pos (by decide))
      have h1 : ((Finset.univ.filter fun f : Fin q → Fin 16 × Fin 16 =>
            ∃ o : Fin 16, ∀ x : Fin 16, ∃ i : Fin q, f i = (o, x)).card : ℚ) / (256 : ℚ) ^ q ≤
          ((16 * (surj256Int q).toNat : Nat) : ℚ) / (256 : ℚ) ^ q :=
        div_le_div_of_nonneg_right (by exact_mod_cast hnat_le) (pow_nonneg (by norm_num) _)
      refine h1.trans ?_
      have h2 := div_le_div_of_nonneg_right hc unit_pos_q.le
      refine le_trans (le_of_eq ?_) h2
      push_cast; field_simp [unit_pos_q.ne']

/-! ### 3. Repeated-Squaring Load PMF `pLoad`, Stochastic Dominance, and `tail65` -/

/-- `⌈((inst - 1)/inst)^(2^k) · 2^160⌉` by repeated squaring. -/
def yPowI (inst : Nat) : Nat → Nat
  | 0 => cdiv ((inst - 1) * UNIT) inst
  | k + 1 => let y := yPowI inst k; cdiv (y * y) UNIT

/-- Upper bound on `(1 - 1/M_PR)^(2^40 + 2^33 + 2^21) · 2^160`. -/
def yLoad : Nat :=
  cdiv (cdiv (yPowI M_PR 40 * yPowI M_PR 32) UNIT * yPowI M_PR 20) UNIT

abbrev yLoadVal : Nat := 5716370571060103828571505096786842513031630745

theorem yLoad_eq : yLoad = yLoadVal := by decide +kernel

/-- Upper bound on `Pr[Bin(LOAD_R97, 1/M_PR) = q] · 2^160` (uses cached `yLoadVal`). -/
def pLoad (q : Nat) : Nat :=
  cdiv (yLoadVal * LOAD_R97 ^ q) (q.factorial * (M_PR - 1) ^ q)

abbrev Q_SPLIT : Nat := 20
abbrev tail65_160 : Nat := 394818
abbrev MU_MAIN_160 : Nat := 503099204074495
abbrev MU_LO_160 : Nat := 500486517516915
abbrev MU_LO_W_160 : Nat := 500487513999397
abbrev MU_HI_MAIN_160 : Nat := 2612686557580
abbrev MU_BU_160 : Nat := 467569356
abbrev MU_HI_160 : Nat := 2613154521754
abbrev MU_TOT_160 : Nat := 503099672038669
abbrev EP2_160 : Nat := 733091640
abbrev M2_B6_256 : Nat := 291714968811675874981188761

private def sumRangeNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumRangeNat n f + f n

private theorem sumRangeNat_eq (n : Nat) (f : Nat → Nat) :
    sumRangeNat n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumRangeNat, Finset.sum_range_succ, ih]

/-- Certified `MU_MAIN_160` bound (`q = 1..64`). -/
theorem mu_main_cert :
    cdiv (sumRangeNat Q_CUT (fun i => pLoad (i + 1) * diagTbl (i + 1) 0)) UNIT ≤ MU_MAIN_160 := by
  decide +kernel

/-- Certified `MU_BU_160` bound (`q = 16..64`). -/
theorem mu_bu_cert :
    cdiv (sumRangeNat Q_CUT (fun i => pLoad (i + 1) * buRow (i + 1))) UNIT ≤ MU_BU_160 := by
  decide +kernel

/-- Certified `tail65_160` bound: `LOAD_R97^65 / (65! · M_PR^65) ≤ tail65_160 / UNIT`. -/
theorem tail65_cert :
    LOAD_R97 ^ 65 * UNIT ≤ Nat.factorial 65 * M_PR ^ 65 * tail65_160 := by
  decide +kernel

/-- Certified `MU_LO_160` bound (`q = 1..20` clean). -/
theorem mu_lo_cert :
    cdiv (sumRangeNat Q_SPLIT (fun i => pLoad (i + 1) * diagTbl (i + 1) 0)) UNIT ≤ MU_LO_160 := by
  decide +kernel

/-- Certified weighted `MU_LO_W_160` bound (`q = 1..20`, weight `1001` for `q ≤ 5`, `1000` for `q ≥ 6`). -/
theorem mu_lo_w_cert :
    cdiv (sumRangeNat Q_SPLIT (fun i =>
      (if 6 ≤ i + 1 then 1000 else 1001) * pLoad (i + 1) * diagTbl (i + 1) 0)) (1000 * UNIT) ≤
      MU_LO_W_160 := by
  decide +kernel

/-- Certified `MU_HI_MAIN_160` bound (`q = 21..64` clean). -/
theorem mu_hi_main_cert :
    cdiv (sumRangeNat (Q_CUT - Q_SPLIT) (fun i => pLoad (Q_SPLIT + i + 1) * diagTbl (Q_SPLIT + i + 1) 0)) UNIT ≤
      MU_HI_MAIN_160 := by
  decide +kernel

/-- Exact `MU_HI_160` sum (`q = 21..64` clean + `MU_BU_160` + `tail65_160`). -/
theorem mu_hi_cert : MU_HI_MAIN_160 + MU_BU_160 + tail65_160 = MU_HI_160 := by decide +kernel

/-- Exact `MU_LO_160 + MU_HI_160 = MU_TOT_160` split identity. -/
theorem mu_lo_hi_sum_cert : MU_LO_160 + MU_HI_160 = MU_TOT_160 := by decide +kernel

/-- Exact `MU_TOT_160` sum. -/
theorem mu_tot_cert : MU_MAIN_160 + MU_BU_160 + tail65_160 = MU_TOT_160 := by decide +kernel

/-- Certified `EP2_160` deterministic 6-pair bound (`q = 1..64` + `tail65_160`). -/
theorem ep2_cert :
    cdiv (sumRangeNat Q_CUT (fun i =>
      let q := i + 1
      let a := min 256 (q + 16 * (q / 15))
      let b := min 256 q
      let b6d := cdiv (a ^ 5 * b * diagTbl q 0) (256 ^ 6)
      pLoad q * min UNIT (b6d + buRow q))) UNIT + tail65_160 ≤ EP2_160 := by
  decide +kernel

/-- Certified `256`-bit second-moment numerator `M2_B6_256`:
    `(MU_TOT_160 / UNIT)^2 + (EP2_160 / UNIT) / M_PR ≤ M2_B6_256 / 2^256`. -/
theorem m2_b6_cert :
    (MU_TOT_160 * MU_TOT_160 * M_PR + EP2_160 * UNIT) * 2 ^ 256 ≤
      M2_B6_256 * (M_PR * UNIT * UNIT) := by
  decide +kernel

private theorem mpr_ge_2 : 2 ≤ M_PR := by decide +kernel
private theorem qcut_le_load : Q_CUT ≤ LOAD_R97 := by decide +kernel
private theorem unit_pos_nat : 0 < UNIT := Nat.pow_pos (by decide)

/-! ### 4. Analytic Binomial Expectation & Stochastic-Dominance Theorems (over `ℝ`) -/

noncomputable section RealBounds

private theorem unit_pos_r : (0 : ℝ) < (UNIT : ℝ) := by
  change (0 : ℝ) < ((2 ^ 160 : Nat) : ℝ)
  rw [Nat.cast_pow]; exact pow_pos (by norm_num) 160

private theorem cdiv_le_real (a b : Nat) (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ (cdiv a b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  have hnat : a ≤ cdiv a b * b := by
    unfold cdiv
    have hdiv := Nat.div_add_mod (a + b - 1) b
    have hmod := Nat.mod_lt (a + b - 1) hb
    rw [Nat.mul_comm] at hdiv; omega
  exact_mod_cast hnat

private theorem mul_div_unit_le (x y : Nat) :
    ((x : ℝ) / (UNIT : ℝ)) * ((y : ℝ) / (UNIT : ℝ)) ≤ (cdiv (x * y) UNIT : ℝ) / (UNIT : ℝ) := by
  have h := cdiv_le_real (x * y) UNIT unit_pos_nat
  calc ((x : ℝ) / (UNIT : ℝ)) * ((y : ℝ) / (UNIT : ℝ))
      = (((x * y : Nat) : ℝ) / (UNIT : ℝ)) / (UNIT : ℝ) := by rw [Nat.cast_mul, div_mul_div_comm, div_div]
    _ ≤ (cdiv (x * y) UNIT : ℝ) / (UNIT : ℝ) := div_le_div_of_nonneg_right h unit_pos_r.le

/-- First-order stochastic dominance: if `0 ≤ p₁ ≤ p₂ ≤ 1` and `g` is monotone, then
    `avg p₁ n g ≤ avg p₂ n g`. -/
theorem avg_mono_p {p₁ p₂ : ℝ} (hp1 : 0 ≤ p₁) (h12 : p₁ ≤ p₂) (hp2 : p₂ ≤ 1) :
    ∀ (n : Nat) {g : Nat → ℝ}, Monotone g → avg p₁ n g ≤ avg p₂ n g
  | 0, _, _ => le_rfl
  | n + 1, g, hg => by
    have ih1 := avg_mono_p hp1 h12 hp2 n (monotone_shift hg)
    have ih0 := avg_mono_p hp1 h12 hp2 n hg
    have hsh := avg_le_avg_shift (le_trans hp1 h12) hp2 n hg
    simp only [avg]
    nlinarith [mul_le_mul_of_nonneg_left ih1 hp1,
      mul_le_mul_of_nonneg_left ih0 (sub_nonneg.mpr (le_trans h12 hp2)),
      mul_nonneg (sub_nonneg.mpr h12) (sub_nonneg.mpr hsh)]

/-- Exact binomial PMF `C(n, k) · p^k · (1 - p)^(n - k)`. -/
def binomPmfR (p : ℝ) (n k : Nat) : ℝ := (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)

theorem binomPmfR_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n k : Nat) :
    0 ≤ binomPmfR p n k :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 k)) (pow_nonneg (sub_nonneg.mpr hp1) _)

theorem avg_eq_sum_binom (p : ℝ) (n : Nat) (f : Nat → ℝ) :
    avg p n f = ∑ k ∈ Finset.range (n + 1), binomPmfR p n k * f k := by
  induction n generalizing f with
  | zero => simp [avg, binomPmfR]
  | succ n ih =>
    rw [avg, ih f, ih (fun r => f (r + 1)), Finset.mul_sum, Finset.mul_sum]
    rw [Finset.sum_range_succ' (fun k => (1 - p) * (binomPmfR p n k * f k)) n]
    rw [Finset.sum_range_succ (fun k => p * (binomPmfR p n k * f (k + 1))) n]
    rw [Finset.sum_range_succ' (fun k => binomPmfR p (n + 1) k * f k) (n + 1)]
    rw [Finset.sum_range_succ (fun k => binomPmfR p (n + 1) (k + 1) * f (k + 1)) n]
    have h0 : (1 - p) * (binomPmfR p n 0 * f 0) = binomPmfR p (n + 1) 0 * f 0 := by
      simp only [binomPmfR, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul,
        Nat.sub_zero, pow_succ]; ring
    have hn : p * (binomPmfR p n n * f (n + 1)) = binomPmfR p (n + 1) (n + 1) * f (n + 1) := by
      simp only [binomPmfR, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero,
        mul_one, pow_succ]; ring
    have hmid :
        (∑ k ∈ Finset.range n, (1 - p) * (binomPmfR p n (k + 1) * f (k + 1))) +
        (∑ k ∈ Finset.range n, p * (binomPmfR p n k * f (k + 1))) =
        ∑ k ∈ Finset.range n, binomPmfR p (n + 1) (k + 1) * f (k + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k < n := Finset.mem_range.mp hk
      unfold binomPmfR
      have hsub1 : n - k = (n - (k + 1)) + 1 := by omega
      have hsub2 : n + 1 - (k + 1) = n - k := by omega
      rw [Nat.choose_succ_succ n k, hsub2, hsub1, pow_succ, pow_succ]
      push_cast; ring
    linarith

private theorem avg_congr (p : ℝ) (n : Nat) {f g : Nat → ℝ} (h : ∀ r, f r = g r) :
    avg p n f = avg p n g := by congr 1; exact funext h

private theorem avg_const (p c : ℝ) (n : Nat) : avg p n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [avg, ih]; ring

private theorem avg_add (p : ℝ) (n : Nat) (f g : Nat → ℝ) :
    avg p n (fun r => f r + g r) = avg p n f + avg p n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [avg, ih]; ring

private theorem avg_mul (p c : ℝ) (n : Nat) (f : Nat → ℝ) :
    avg p n (fun r => c * f r) = c * avg p n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [avg, ih]; ring

private theorem falling_step (r j : Nat) :
    ((r + 1).descFactorial (j + 1) : ℝ) =
      (r.descFactorial (j + 1) : ℝ) + ((j + 1 : Nat) : ℝ) * (r.descFactorial j : ℝ) := by
  by_cases h : j ≤ r
  · rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ]
    have hsub : ((r - j : Nat) : ℝ) = (r : ℝ) - (j : ℝ) := Nat.cast_sub h
    push_cast; rw [hsub]; ring
  · have h1 : r.descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    have h2 : r.descFactorial (j + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    have h3 : (r + 1).descFactorial (j + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [h1, h2, h3]; norm_num

private theorem avg_falling (p : ℝ) (n j : Nat) :
    avg p n (fun r => (r.descFactorial j : ℝ)) = (n.descFactorial j : ℝ) * p ^ j := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => simp [avg]
    | succ j => simp [avg, Nat.descFactorial_succ]
  | succ n ih =>
    cases j with
    | zero => simp [avg_const]
    | succ j =>
      rw [avg, avg_congr p n (fun r => falling_step r j), avg_add, avg_mul,
          ih (j + 1), ih j, falling_step n j, pow_succ]
      ring

theorem avg_tail_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n Q : Nat) :
    avg p n (fun r => if Q < r then (1 : ℝ) else 0) ≤
      ((n : ℝ) * p) ^ (Q + 1) / ((Q + 1).factorial : ℝ) := by
  have hfacPos : (0 : ℝ) < ((Q + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (Q + 1)
  have hpt : ∀ r : Nat, (if Q < r then (1 : ℝ) else 0) ≤
      (((Q + 1).factorial : ℝ)⁻¹) * (r.descFactorial (Q + 1) : ℝ) := by
    intro r
    by_cases hr : Q < r
    · rw [if_pos hr, inv_mul_eq_div, le_div_iff₀ hfacPos, one_mul]
      have hch : 1 ≤ r.choose (Q + 1) := Nat.choose_pos (by omega)
      have hmul : (Q + 1).factorial ≤ r.descFactorial (Q + 1) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.le_mul_of_pos_right _ hch
      exact_mod_cast hmul
    · rw [if_neg hr]; exact mul_nonneg (inv_nonneg.mpr hfacPos.le) (Nat.cast_nonneg _)
  have h1 := avg_mono_fn hp0 hp1 n _ _ hpt
  rw [avg_mul, avg_falling, inv_mul_eq_div] at h1
  refine h1.trans ?_
  rw [mul_pow]
  have hdesc : (n.descFactorial (Q + 1) : ℝ) ≤ (n : ℝ) ^ (Q + 1) := by
    exact_mod_cast n.descFactorial_le_pow (Q + 1)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdesc (pow_nonneg hp0 _)) hfacPos.le

theorem yPowI_spec (inst : Nat) (h1 : 1 ≤ inst) (k : Nat) :
    (1 - (1 : ℝ) / (inst : ℝ)) ^ (2 ^ k) ≤ (yPowI inst k : ℝ) / (UNIT : ℝ) := by
  have hinst : (0 : ℝ) < (inst : ℝ) := by exact_mod_cast h1
  have hbase : 0 ≤ 1 - (1 : ℝ) / (inst : ℝ) := by rw [sub_nonneg, div_le_one hinst]; exact_mod_cast h1
  induction k with
  | zero =>
    simp only [pow_zero, pow_one, yPowI]
    have hsub : 1 - (1 : ℝ) / (inst : ℝ) = ((inst - 1 : Nat) : ℝ) / (inst : ℝ) := by
      rw [Nat.cast_sub h1, Nat.cast_one]; field_simp
    rw [hsub, le_div_iff₀ unit_pos_r]
    have hce := cdiv_le_real ((inst - 1) * UNIT) inst (by omega)
    rw [Nat.cast_mul] at hce
    rw [div_mul_eq_mul_div]; exact hce
  | succ k ih =>
    have hnn : 0 ≤ (1 - (1 : ℝ) / (inst : ℝ)) ^ (2 ^ k) := pow_nonneg hbase _
    have hsq : (1 - (1 : ℝ) / (inst : ℝ)) ^ (2 ^ (k + 1)) =
        (1 - (1 : ℝ) / (inst : ℝ)) ^ (2 ^ k) * (1 - (1 : ℝ) / (inst : ℝ)) ^ (2 ^ k) := by
      rw [pow_succ, mul_two, pow_add]
    rw [hsq]
    exact (mul_le_mul ih ih hnn (div_nonneg (Nat.cast_nonneg _) unit_pos_r.le)).trans
      (mul_div_unit_le _ _)

theorem yLoad_spec :
    (1 - (1 : ℝ) / (M_PR : ℝ)) ^ LOAD_R97 ≤ (yLoadVal : ℝ) / (UNIT : ℝ) := by
  rw [← yLoad_eq]
  have hm1 : 1 ≤ M_PR := le_trans (by decide) mpr_ge_2
  have hmpos : (0 : ℝ) < (M_PR : ℝ) := by exact_mod_cast hm1
  have hbase : 0 ≤ 1 - (1 : ℝ) / (M_PR : ℝ) := by rw [sub_nonneg, div_le_one hmpos]; exact_mod_cast hm1
  have h40 := yPowI_spec M_PR hm1 40
  have h32 := yPowI_spec M_PR hm1 32
  have h20 := yPowI_spec M_PR hm1 20
  have hexp : LOAD_R97 = 2 ^ 40 + 2 ^ 32 + 2 ^ 20 := rfl
  rw [hexp, pow_add, pow_add]
  have h12 : (1 - (1 : ℝ) / (M_PR : ℝ)) ^ (2 ^ 40) * (1 - (1 : ℝ) / (M_PR : ℝ)) ^ (2 ^ 32) ≤
      (cdiv (yPowI M_PR 40 * yPowI M_PR 32) UNIT : ℝ) / (UNIT : ℝ) :=
    (mul_le_mul h40 h32 (pow_nonneg hbase _) (div_nonneg (Nat.cast_nonneg _) unit_pos_r.le)).trans
      (mul_div_unit_le _ _)
  exact (mul_le_mul h12 h20 (pow_nonneg hbase _) (div_nonneg (Nat.cast_nonneg _) unit_pos_r.le)).trans
    (mul_div_unit_le _ _)

theorem binomPmfR_le_pLoad {q : Nat} (hq : q ≤ LOAD_R97) :
    binomPmfR (1 / (M_PR : ℝ)) LOAD_R97 q ≤ (pLoad q : ℝ) / (UNIT : ℝ) := by
  unfold binomPmfR pLoad
  have hm2 : 2 ≤ M_PR := mpr_ge_2
  have hm1 : 1 ≤ M_PR := by omega
  have hmpos : (0 : ℝ) < (M_PR : ℝ) := by exact_mod_cast hm1
  have hsubPos : (0 : ℝ) < ((M_PR - 1 : Nat) : ℝ) := by exact_mod_cast (show 0 < M_PR - 1 by omega)
  have hfacPos : (0 : ℝ) < (q.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos q
  have hdxPos : (0 : ℝ) < ((M_PR - 1 : Nat) : ℝ) ^ q := pow_pos hsubPos q
  have hch : (LOAD_R97.choose q : ℝ) ≤ (LOAD_R97 : ℝ) ^ q / (q.factorial : ℝ) := by
    rw [le_div_iff₀ hfacPos]
    have hnat : LOAD_R97.choose q * q.factorial ≤ LOAD_R97 ^ q := by
      rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow LOAD_R97 q
    exact_mod_cast hnat
  have hsub : 1 - (1 : ℝ) / (M_PR : ℝ) = ((M_PR - 1 : Nat) : ℝ) / (M_PR : ℝ) := by
    rw [Nat.cast_sub hm1, Nat.cast_one]; field_simp
  have hcancel : ((1 : ℝ) / (M_PR : ℝ)) ^ q * (1 - (1 : ℝ) / (M_PR : ℝ)) ^ (LOAD_R97 - q) =
      (1 - (1 : ℝ) / (M_PR : ℝ)) ^ LOAD_R97 / (((M_PR - 1 : Nat) : ℝ) ^ q) := by
    rw [eq_div_iff hdxPos.ne', mul_right_comm]
    have hmul : ((1 : ℝ) / (M_PR : ℝ)) ^ q * ((M_PR - 1 : Nat) : ℝ) ^ q =
        (1 - (1 : ℝ) / (M_PR : ℝ)) ^ q := by
      rw [hsub, ← mul_pow]; congr 1; field_simp
    rw [hmul, ← pow_add, show q + (LOAD_R97 - q) = LOAD_R97 by omega]
  rw [mul_assoc, hcancel]
  have hbase0 : 0 ≤ 1 - (1 : ℝ) / (M_PR : ℝ) := by rw [hsub]; exact div_nonneg hsubPos.le hmpos.le
  have h1 := mul_le_mul hch (div_le_div_of_nonneg_right yLoad_spec hdxPos.le)
    (div_nonneg (pow_nonneg hbase0 _) hdxPos.le) (div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hfacPos.le)
  refine h1.trans ?_
  have hcomb : ((LOAD_R97 : ℝ) ^ q / (q.factorial : ℝ)) *
        (((yLoadVal : ℝ) / (UNIT : ℝ)) / ((M_PR - 1 : Nat) : ℝ) ^ q) =
      (((yLoadVal * LOAD_R97 ^ q : Nat) : ℝ) / ((q.factorial * (M_PR - 1) ^ q : Nat) : ℝ)) / (UNIT : ℝ) := by
    simp only [Nat.cast_mul, Nat.cast_pow]; ring
  rw [hcomb]
  exact div_le_div_of_nonneg_right
    (cdiv_le_real _ _ (Nat.mul_pos (Nat.factorial_pos q) (Nat.pow_pos (by omega)))) unit_pos_r.le

theorem avg_tail65_le :
    avg (1 / (M_PR : ℝ)) LOAD_R97 (fun r => if Q_CUT < r then (1 : ℝ) else 0) ≤
      (tail65_160 : ℝ) / (UNIT : ℝ) := by
  have hm1 : 1 ≤ M_PR := le_trans (by decide) mpr_ge_2
  have hmpos : (0 : ℝ) < (M_PR : ℝ) := by exact_mod_cast hm1
  have hp0 : (0 : ℝ) ≤ 1 / (M_PR : ℝ) := div_nonneg zero_le_one hmpos.le
  have hp1 : (1 : ℝ) / (M_PR : ℝ) ≤ 1 := by rw [div_le_one hmpos]; exact_mod_cast hm1
  refine (avg_tail_le hp0 hp1 LOAD_R97 Q_CUT).trans ?_
  have hden : (0 : ℝ) < (M_PR : ℝ) ^ 65 * ((Nat.factorial 65 : Nat) : ℝ) :=
    mul_pos (pow_pos hmpos 65) (by exact_mod_cast Nat.factorial_pos 65)
  have hcert : ((LOAD_R97 ^ 65 * UNIT : Nat) : ℝ) ≤
      ((Nat.factorial 65 * M_PR ^ 65 * tail65_160 : Nat) : ℝ) := by exact_mod_cast tail65_cert
  change ((LOAD_R97 : ℝ) * (1 / (M_PR : ℝ))) ^ 65 / ((Nat.factorial 65 : Nat) : ℝ) ≤ _
  rw [mul_one_div, div_pow, div_div, div_le_div_iff₀ hden unit_pos_r]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow LOAD_R97 65, Nat.cast_pow M_PR 65] at hcert
  linarith

/-- Split `avg (1 / M_PR) LOAD_R97 f` into head `q = 1..64` + tail `q > 64` (for `0 ≤ f ≤ 1`, `f 0 = 0`). -/
theorem avg_split_head_tail {f : Nat → ℝ} (hf0 : f 0 = 0) (hf_nn : ∀ q, 0 ≤ f q) (hf1 : ∀ q, f q ≤ 1)
    (b : Nat → Nat) (hb : ∀ q, 1 ≤ q → q ≤ Q_CUT → f q ≤ (b q : ℝ) / (UNIT : ℝ)) :
    avg (1 / (M_PR : ℝ)) LOAD_R97 f ≤
      (cdiv (sumRangeNat Q_CUT (fun i => pLoad (i + 1) * b (i + 1))) UNIT : ℝ) / (UNIT : ℝ) +
      (tail65_160 : ℝ) / (UNIT : ℝ) := by
  have hm1 : 1 ≤ M_PR := le_trans (by decide) mpr_ge_2
  have hmpos : (0 : ℝ) < (M_PR : ℝ) := by exact_mod_cast hm1
  have hp0 : (0 : ℝ) ≤ 1 / (M_PR : ℝ) := div_nonneg zero_le_one hmpos.le
  have hp1 : (1 : ℝ) / (M_PR : ℝ) ≤ 1 := by rw [div_le_one hmpos]; exact_mod_cast hm1
  have hpt : ∀ r, f r ≤ (if r ≤ Q_CUT then f r else 0) + (if Q_CUT < r then (1 : ℝ) else 0) := by
    intro r
    by_cases hr : r ≤ Q_CUT
    · rw [if_pos hr, if_neg (by omega), add_zero]
    · rw [if_neg hr, if_pos (by omega), zero_add]; exact hf1 r
  refine (avg_mono_fn hp0 hp1 LOAD_R97 _ _ hpt).trans ?_
  rw [avg_add]
  refine add_le_add ?_ avg_tail65_le
  rw [avg_eq_sum_binom]
  have hle_load : Q_CUT + 1 ≤ LOAD_R97 + 1 := Nat.succ_le_succ qcut_le_load
  have htrunc : ∑ k ∈ Finset.range (LOAD_R97 + 1), binomPmfR (1 / (M_PR : ℝ)) LOAD_R97 k *
        (if k ≤ Q_CUT then f k else 0) =
      ∑ k ∈ Finset.range (Q_CUT + 1), binomPmfR (1 / (M_PR : ℝ)) LOAD_R97 k * f k := by
    rw [← Finset.sum_subset (Finset.range_mono hle_load)]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    · intro k _ hnk
      rw [if_neg (by rw [Finset.mem_range] at hnk; omega), mul_zero]
  rw [htrunc, Finset.sum_range_succ', hf0, mul_zero, add_zero]
  have hsum_le : ∑ i ∈ Finset.range Q_CUT, binomPmfR (1 / (M_PR : ℝ)) LOAD_R97 (i + 1) * f (i + 1) ≤
      ∑ i ∈ Finset.range Q_CUT, ((pLoad (i + 1) : ℝ) / (UNIT : ℝ)) * ((b (i + 1) : ℝ) / (UNIT : ℝ)) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hiq : i + 1 ≤ Q_CUT := Finset.mem_range.mp hi
    have hqL : i + 1 ≤ LOAD_R97 := le_trans hiq qcut_le_load
    exact mul_le_mul (binomPmfR_le_pLoad hqL) (hb (i + 1) (by omega) hiq)
      (hf_nn (i + 1)) (div_nonneg (Nat.cast_nonneg _) unit_pos_r.le)
  refine hsum_le.trans ?_
  have hcomb : ∑ i ∈ Finset.range Q_CUT, ((pLoad (i + 1) : ℝ) / (UNIT : ℝ)) * ((b (i + 1) : ℝ) / (UNIT : ℝ)) =
      (((sumRangeNat Q_CUT (fun i => pLoad (i + 1) * b (i + 1)) : Nat) : ℝ) / (UNIT : ℝ)) / (UNIT : ℝ) := by
    rw [sumRangeNat_eq, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.cast_mul, div_mul_div_comm, div_div]
  rw [hcomb]
  exact div_le_div_of_nonneg_right (cdiv_le_real _ UNIT unit_pos_nat) unit_pos_r.le

/-- Certified mean occupancy bound for any surviving position count `m ≥ M_PR`. -/
theorem avg_occ_mean_le {m : Nat} (hm : M_PR ≤ m) {f : Nat → ℝ}
    (hf_mono : Monotone f) (hf0 : f 0 = 0) (hf_nn : ∀ q, 0 ≤ f q) (hf1 : ∀ q, f q ≤ 1)
    (hf_le : ∀ q, 1 ≤ q → q ≤ Q_CUT → f q ≤ ((diagTbl q 0 : ℝ) + (buRow q : ℝ)) / (UNIT : ℝ)) :
    avg (1 / (m : ℝ)) LOAD_R97 f ≤ (MU_TOT_160 : ℝ) / (UNIT : ℝ) := by
  have hm1 : 1 ≤ M_PR := le_trans (by decide) mpr_ge_2
  have hmpos : (0 : ℝ) < (M_PR : ℝ) := by exact_mod_cast hm1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hp0m : (0 : ℝ) ≤ 1 / (m : ℝ) := div_nonneg zero_le_one hm_pos.le
  have hp12 : (1 : ℝ) / (m : ℝ) ≤ 1 / (M_PR : ℝ) :=
    one_div_le_one_div_of_le hmpos (by exact_mod_cast hm)
  have hp0 : (0 : ℝ) ≤ 1 / (M_PR : ℝ) := div_nonneg zero_le_one hmpos.le
  have hp2_le : (1 : ℝ) / (M_PR : ℝ) ≤ 1 := by rw [div_le_one hmpos]; exact_mod_cast hm1
  refine (avg_mono_p hp0m hp12 hp2_le LOAD_R97 hf_mono).trans ?_
  have hpt : ∀ r, f r ≤ (if r ≤ Q_CUT then f r else 0) + (if Q_CUT < r then (1 : ℝ) else 0) := by
    intro r; by_cases hr : r ≤ Q_CUT
    · rw [if_pos hr, if_neg (by omega), add_zero]
    · rw [if_neg hr, if_pos (by omega), zero_add]; exact hf1 r
  refine (avg_mono_fn hp0 hp2_le LOAD_R97 _ _ hpt).trans ?_
  rw [avg_add]
  have hhead : avg (1 / (M_PR : ℝ)) LOAD_R97 (fun r => if r ≤ Q_CUT then f r else 0) ≤
      (MU_MAIN_160 : ℝ) / (UNIT : ℝ) + (MU_BU_160 : ℝ) / (UNIT : ℝ) := by
    rw [avg_eq_sum_binom]
    have hle_load : Q_CUT + 1 ≤ LOAD_R97 + 1 := Nat.succ_le_succ qcut_le_load
    have htrunc : ∑ k ∈ Finset.range (LOAD_R97 + 1), binomPmfR (1 / (M_PR : ℝ)) LOAD_R97 k *
          (if k ≤ Q_CUT then f k else 0) =
        ∑ k ∈ Finset.range (Q_CUT + 1), binomPmfR (1 / (M_PR : ℝ)) LOAD_R97 k * f k := by
      rw [← Finset.sum_subset (Finset.range_mono hle_load)]
      · refine Finset.sum_congr rfl fun k hk => ?_
        rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      · intro k _ hnk
        rw [if_neg (by rw [Finset.mem_range] at hnk; omega), mul_zero]
    rw [htrunc, Finset.sum_range_succ', hf0, mul_zero, add_zero]
    have hsplit : ∑ i ∈ Finset.range Q_CUT, binomPmfR (1 / (M_PR : ℝ)) LOAD_R97 (i + 1) * f (i + 1) ≤
        (∑ i ∈ Finset.range Q_CUT, ((pLoad (i + 1) : ℝ) / (UNIT : ℝ)) * ((diagTbl (i + 1) 0 : ℝ) / (UNIT : ℝ))) +
        (∑ i ∈ Finset.range Q_CUT, ((pLoad (i + 1) : ℝ) / (UNIT : ℝ)) * ((buRow (i + 1) : ℝ) / (UNIT : ℝ))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i hi => ?_
      have hiq : i + 1 ≤ Q_CUT := Finset.mem_range.mp hi
      have hqL : i + 1 ≤ LOAD_R97 := le_trans hiq qcut_le_load
      have h1 := mul_le_mul (binomPmfR_le_pLoad hqL) (hf_le (i + 1) (by omega) hiq)
        (hf_nn (i + 1)) (div_nonneg (Nat.cast_nonneg _) unit_pos_r.le)
      refine h1.trans (le_of_eq ?_)
      rw [add_div, mul_add]
    refine hsplit.trans (add_le_add ?_ ?_)
    · have hc : ∑ i ∈ Finset.range Q_CUT, ((pLoad (i + 1) : ℝ) / (UNIT : ℝ)) * ((diagTbl (i + 1) 0 : ℝ) / (UNIT : ℝ)) =
          (((sumRangeNat Q_CUT (fun i => pLoad (i + 1) * diagTbl (i + 1) 0) : Nat) : ℝ) / (UNIT : ℝ)) / (UNIT : ℝ) := by
        rw [sumRangeNat_eq, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.cast_mul, div_mul_div_comm, div_div]
      rw [hc]
      exact (div_le_div_of_nonneg_right (cdiv_le_real _ UNIT unit_pos_nat) unit_pos_r.le).trans
        (div_le_div_of_nonneg_right (by exact_mod_cast mu_main_cert) unit_pos_r.le)
    · have hc : ∑ i ∈ Finset.range Q_CUT, ((pLoad (i + 1) : ℝ) / (UNIT : ℝ)) * ((buRow (i + 1) : ℝ) / (UNIT : ℝ)) =
          (((sumRangeNat Q_CUT (fun i => pLoad (i + 1) * buRow (i + 1)) : Nat) : ℝ) / (UNIT : ℝ)) / (UNIT : ℝ) := by
        rw [sumRangeNat_eq, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.cast_mul, div_mul_div_comm, div_div]
      rw [hc]
      exact (div_le_div_of_nonneg_right (cdiv_le_real _ UNIT unit_pos_nat) unit_pos_r.le).trans
        (div_le_div_of_nonneg_right (by exact_mod_cast mu_bu_cert) unit_pos_r.le)
  refine (add_le_add hhead avg_tail65_le).trans (le_of_eq ?_)
  rw [← add_div, ← add_div]
  have htot : (MU_MAIN_160 : ℝ) + (MU_BU_160 : ℝ) + (tail65_160 : ℝ) = (MU_TOT_160 : ℝ) := by
    exact_mod_cast mu_tot_cert
  rw [htot]

/-- Certified `EP2_160` bound on `E[pairCoverR]` for any surviving position count `m ≥ M_PR`. -/
theorem avg_occ_ep2_le {m : Nat} (hm : M_PR ≤ m) {g : Nat → ℝ}
    (hg_mono : Monotone g) (hg0 : g 0 = 0) (hg_nn : ∀ q, 0 ≤ g q) (hg1 : ∀ q, g q ≤ 1)
    (hg_le : ∀ q, 1 ≤ q → q ≤ Q_CUT →
      g q ≤ (((min 256 (q + 16 * (q / 15)) : Nat) : ℝ) ^ 5 * ((min 256 q : Nat) : ℝ) / (256 : ℝ) ^ 6) *
        ((diagTbl q 0 : ℝ) / (UNIT : ℝ)) + (buRow q : ℝ) / (UNIT : ℝ)) :
    avg (1 / (m : ℝ)) LOAD_R97 g ≤ (EP2_160 : ℝ) / (UNIT : ℝ) := by
  have hm1 : 1 ≤ M_PR := le_trans (by decide) mpr_ge_2
  have hmpos : (0 : ℝ) < (M_PR : ℝ) := by exact_mod_cast hm1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hp0m : (0 : ℝ) ≤ 1 / (m : ℝ) := div_nonneg zero_le_one hm_pos.le
  have hp12 : (1 : ℝ) / (m : ℝ) ≤ 1 / (M_PR : ℝ) :=
    one_div_le_one_div_of_le hmpos (by exact_mod_cast hm)
  have hp2_le : (1 : ℝ) / (M_PR : ℝ) ≤ 1 := by rw [div_le_one hmpos]; exact_mod_cast hm1
  refine (avg_mono_p hp0m hp12 hp2_le LOAD_R97 hg_mono).trans ?_
  let b : Nat → Nat := fun q =>
    let a := min 256 (q + 16 * (q / 15))
    let c := min 256 q
    min UNIT (cdiv (a ^ 5 * c * diagTbl q 0) (256 ^ 6) + buRow q)
  have hb : ∀ q, 1 ≤ q → q ≤ Q_CUT → g q ≤ (b q : ℝ) / (UNIT : ℝ) := by
    intro q h1 hq
    dsimp only [b]
    by_cases hcap : UNIT ≤ cdiv (min 256 (q + 16 * (q / 15)) ^ 5 * min 256 q * diagTbl q 0) (256 ^ 6) + buRow q
    · rw [Nat.min_eq_left hcap, div_self unit_pos_r.ne']; exact hg1 q
    · rw [Nat.min_eq_right (Nat.le_of_not_ge hcap)]
      refine (hg_le q h1 hq).trans ?_
      rw [Nat.cast_add, add_div]
      refine add_le_add ?_ le_rfl
      have hcd := cdiv_le_real (min 256 (q + 16 * (q / 15)) ^ 5 * min 256 q * diagTbl q 0) (256 ^ 6) (Nat.pow_pos (by decide))
      have hdiv := div_le_div_of_nonneg_right hcd unit_pos_r.le
      refine le_trans (le_of_eq ?_) hdiv
      simp only [Nat.cast_mul, Nat.cast_pow]; ring
  refine (avg_split_head_tail hg0 hg_nn hg1 b hb).trans ?_
  rw [← add_div]
  have hcert : ((cdiv (sumRangeNat Q_CUT (fun i => pLoad (i + 1) * b (i + 1))) UNIT : Nat) : ℝ) +
      (tail65_160 : ℝ) ≤ (EP2_160 : ℝ) := by exact_mod_cast ep2_cert
  exact div_le_div_of_nonneg_right hcert unit_pos_r.le

/-- Assemble `(mean)^2 + (1 / m) * ep2 ≤ M2_B6_256 / 2^256` from `MU_TOT_160` and `EP2_160`. -/
theorem m2_from_mean_ep2 {m : Nat} (hm : M_PR ≤ m) {μ ep2 : ℝ}
    (hμ0 : 0 ≤ μ) (hμ : μ ≤ (MU_TOT_160 : ℝ) / (UNIT : ℝ))
    (hep2 : ep2 ≤ (EP2_160 : ℝ) / (UNIT : ℝ)) :
    μ ^ 2 + (1 / (m : ℝ)) * ep2 ≤ (M2_B6_256 : ℝ) / (2 : ℝ) ^ 256 := by
  have hm1 : 1 ≤ M_PR := le_trans (by decide) mpr_ge_2
  have hmpos : (0 : ℝ) < (M_PR : ℝ) := by exact_mod_cast hm1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hinv : (1 : ℝ) / (m : ℝ) ≤ 1 / (M_PR : ℝ) :=
    one_div_le_one_div_of_le hmpos (by exact_mod_cast hm)
  have hsq : μ ^ 2 ≤ ((MU_TOT_160 : ℝ) / (UNIT : ℝ)) ^ 2 := by
    nlinarith [div_nonneg (Nat.cast_nonneg MU_TOT_160) unit_pos_r.le]
  have hvar : (1 / (m : ℝ)) * ep2 ≤ (1 / (M_PR : ℝ)) * ((EP2_160 : ℝ) / (UNIT : ℝ)) := by
    by_cases hep0 : 0 ≤ ep2
    · exact mul_le_mul hinv hep2 hep0 (div_nonneg zero_le_one hmpos.le)
    · have h1 : (1 / (m : ℝ)) * ep2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_one hm_pos.le) (le_of_not_ge hep0)
      exact h1.trans (mul_nonneg (div_nonneg zero_le_one hmpos.le) (div_nonneg (Nat.cast_nonneg _) unit_pos_r.le))
  refine (add_le_add hsq hvar).trans ?_
  have hden1 : (0 : ℝ) < (M_PR : ℝ) * (UNIT : ℝ) * (UNIT : ℝ) :=
    mul_pos (mul_pos hmpos unit_pos_r) unit_pos_r
  have hden2 : (0 : ℝ) < (2 : ℝ) ^ 256 := pow_pos (by norm_num) 256
  have hlhs : ((MU_TOT_160 : ℝ) / (UNIT : ℝ)) ^ 2 + (1 / (M_PR : ℝ)) * ((EP2_160 : ℝ) / (UNIT : ℝ)) =
      ((MU_TOT_160 : ℝ) * (MU_TOT_160 : ℝ) * (M_PR : ℝ) + (EP2_160 : ℝ) * (UNIT : ℝ)) /
        ((M_PR : ℝ) * (UNIT : ℝ) * (UNIT : ℝ)) := by
    field_simp [unit_pos_r.ne', hmpos.ne']
  rw [hlhs, div_le_div_iff₀ hden1 hden2]
  have hcert : (((MU_TOT_160 * MU_TOT_160 * M_PR + EP2_160 * UNIT) * 2 ^ 256 : Nat) : ℝ) ≤
      ((M2_B6_256 * (M_PR * UNIT * UNIT) : Nat) : ℝ) := by exact_mod_cast m2_b6_cert
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow 2 256, Nat.cast_ofNat] at hcert
  exact hcert

/-- Certified `MU_LO_160` clean-head sum (`q = 1..22`) at `p = 1 / M_PR`. -/
theorem sum_binom_lo_le {f : Nat → ℝ} (hf_nn : ∀ q, 0 ≤ f q)
    (hf_le : ∀ q, 1 ≤ q → q ≤ Q_SPLIT → f q ≤ (diagTbl q 0 : ℝ) / (UNIT : ℝ)) :
    ∑ i ∈ Finset.range Q_SPLIT, binomPmfR (1 / (M_PR : ℝ)) LOAD_R97 (i + 1) * f (i + 1) ≤
      (MU_LO_160 : ℝ) / (UNIT : ℝ) := by
  have hle : ∑ i ∈ Finset.range Q_SPLIT, binomPmfR (1 / (M_PR : ℝ)) LOAD_R97 (i + 1) * f (i + 1) ≤
      ∑ i ∈ Finset.range Q_SPLIT, ((pLoad (i + 1) : ℝ) / (UNIT : ℝ)) * ((diagTbl (i + 1) 0 : ℝ) / (UNIT : ℝ)) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hiq : i + 1 ≤ Q_SPLIT := Finset.mem_range.mp hi
    have hqL : i + 1 ≤ LOAD_R97 := le_trans (le_trans hiq (by decide : Q_SPLIT ≤ Q_CUT)) qcut_le_load
    exact mul_le_mul (binomPmfR_le_pLoad hqL) (hf_le (i + 1) (by omega) hiq)
      (hf_nn (i + 1)) (div_nonneg (Nat.cast_nonneg _) unit_pos_r.le)
  have hc : ∑ i ∈ Finset.range Q_SPLIT, ((pLoad (i + 1) : ℝ) / (UNIT : ℝ)) * ((diagTbl (i + 1) 0 : ℝ) / (UNIT : ℝ)) =
      (((sumRangeNat Q_SPLIT (fun i => pLoad (i + 1) * diagTbl (i + 1) 0) : Nat) : ℝ) / (UNIT : ℝ)) / (UNIT : ℝ) := by
    rw [sumRangeNat_eq, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.cast_mul, div_mul_div_comm, div_div]
  refine hle.trans ?_
  rw [hc]
  exact (div_le_div_of_nonneg_right (cdiv_le_real _ UNIT unit_pos_nat) unit_pos_r.le).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast mu_lo_cert) unit_pos_r.le)

/-- Certified weighted `MU_LO_W_160` clean-head sum (`q = 1..20`) at `p = 1 / M_PR`. -/
theorem sum_binom_lo_w_le {f : Nat → ℝ} (hf_nn : ∀ q, 0 ≤ f q)
    (hf_le : ∀ q, 1 ≤ q → q ≤ Q_SPLIT → f q ≤ (diagTbl q 0 : ℝ) / (UNIT : ℝ)) :
    ∑ i ∈ Finset.range Q_SPLIT,
      (if 6 ≤ i + 1 then (1 : ℝ) else (1001 : ℝ) / 1000) *
        (binomPmfR (1 / (M_PR : ℝ)) LOAD_R97 (i + 1) * f (i + 1)) ≤
      (MU_LO_W_160 : ℝ) / (UNIT : ℝ) := by
  have hle : ∑ i ∈ Finset.range Q_SPLIT,
        (if 6 ≤ i + 1 then (1 : ℝ) else (1001 : ℝ) / 1000) *
          (binomPmfR (1 / (M_PR : ℝ)) LOAD_R97 (i + 1) * f (i + 1)) ≤
      ∑ i ∈ Finset.range Q_SPLIT,
        (((if 6 ≤ i + 1 then 1000 else 1001 : Nat) : ℝ) / 1000) *
          (((pLoad (i + 1) : ℝ) / (UNIT : ℝ)) * ((diagTbl (i + 1) 0 : ℝ) / (UNIT : ℝ))) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hiq : i + 1 ≤ Q_SPLIT := Finset.mem_range.mp hi
    have hqL : i + 1 ≤ LOAD_R97 := le_trans (le_trans hiq (by decide : Q_SPLIT ≤ Q_CUT)) qcut_le_load
    have hw : (if 6 ≤ i + 1 then (1 : ℝ) else (1001 : ℝ) / 1000) =
        (((if 6 ≤ i + 1 then 1000 else 1001 : Nat) : ℝ) / 1000) := by
      split_ifs <;> norm_num
    rw [hw]
    have hwnn : (0 : ℝ) ≤ (((if 6 ≤ i + 1 then 1000 else 1001 : Nat) : ℝ) / 1000) := by positivity
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (binomPmfR_le_pLoad hqL) (hf_le (i + 1) (by omega) hiq)
        (hf_nn (i + 1)) (div_nonneg (Nat.cast_nonneg _) unit_pos_r.le)) hwnn
  have hc : ∑ i ∈ Finset.range Q_SPLIT,
        (((if 6 ≤ i + 1 then 1000 else 1001 : Nat) : ℝ) / 1000) *
          (((pLoad (i + 1) : ℝ) / (UNIT : ℝ)) * ((diagTbl (i + 1) 0 : ℝ) / (UNIT : ℝ))) =
      (((sumRangeNat Q_SPLIT (fun i =>
        (if 6 ≤ i + 1 then 1000 else 1001) * pLoad (i + 1) * diagTbl (i + 1) 0) : Nat) : ℝ) /
        ((1000 * UNIT : Nat) : ℝ)) / (UNIT : ℝ) := by
    rw [sumRangeNat_eq, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    ring
  refine hle.trans ?_
  rw [hc]
  exact (div_le_div_of_nonneg_right
    (cdiv_le_real _ (1000 * UNIT) (Nat.mul_pos (by decide) unit_pos_nat)) unit_pos_r.le).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast mu_lo_w_cert) unit_pos_r.le)

/-- Certified `MU_HI_160` high-load + BU + tail bound for any surviving position count `m ≥ M_PR`. -/
theorem avg_occ_mean_hi_le {m : Nat} (hm : M_PR ≤ m) {g : Nat → ℝ}
    (hg_mono : Monotone g) (hg0 : g 0 = 0) (hg_nn : ∀ q, 0 ≤ g q) (hg1 : ∀ q, g q ≤ 1)
    (hg_lo : ∀ q, 1 ≤ q → q ≤ Q_SPLIT → g q ≤ (buRow q : ℝ) / (UNIT : ℝ))
    (hg_hi : ∀ q, Q_SPLIT < q → q ≤ Q_CUT → g q ≤ ((diagTbl q 0 : ℝ) + (buRow q : ℝ)) / (UNIT : ℝ)) :
    avg (1 / (m : ℝ)) LOAD_R97 g ≤ (MU_HI_160 : ℝ) / (UNIT : ℝ) := by
  have hm1 : 1 ≤ M_PR := le_trans (by decide) mpr_ge_2
  have hmpos : (0 : ℝ) < (M_PR : ℝ) := by exact_mod_cast hm1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hp0m : (0 : ℝ) ≤ 1 / (m : ℝ) := div_nonneg zero_le_one hm_pos.le
  have hp12 : (1 : ℝ) / (m : ℝ) ≤ 1 / (M_PR : ℝ) :=
    one_div_le_one_div_of_le hmpos (by exact_mod_cast hm)
  have hp0 : (0 : ℝ) ≤ 1 / (M_PR : ℝ) := div_nonneg zero_le_one hmpos.le
  have hp2_le : (1 : ℝ) / (M_PR : ℝ) ≤ 1 := by rw [div_le_one hmpos]; exact_mod_cast hm1
  refine (avg_mono_p hp0m hp12 hp2_le LOAD_R97 hg_mono).trans ?_
  have hpt : ∀ r, g r ≤ (if r ≤ Q_CUT then g r else 0) + (if Q_CUT < r then (1 : ℝ) else 0) := by
    intro r; by_cases hr : r ≤ Q_CUT
    · rw [if_pos hr, if_neg (by omega), add_zero]
    · rw [if_neg hr, if_pos (by omega), zero_add]; exact hg1 r
  refine (avg_mono_fn hp0 hp2_le LOAD_R97 _ _ hpt).trans ?_
  rw [avg_add]
  have hhead : avg (1 / (M_PR : ℝ)) LOAD_R97 (fun r => if r ≤ Q_CUT then g r else 0) ≤
      (MU_HI_MAIN_160 : ℝ) / (UNIT : ℝ) + (MU_BU_160 : ℝ) / (UNIT : ℝ) := by
    rw [avg_eq_sum_binom]
    have hle_load : Q_CUT + 1 ≤ LOAD_R97 + 1 := Nat.succ_le_succ qcut_le_load
    have htrunc : ∑ k ∈ Finset.range (LOAD_R97 + 1), binomPmfR (1 / (M_PR : ℝ)) LOAD_R97 k *
          (if k ≤ Q_CUT then g k else 0) =
        ∑ k ∈ Finset.range (Q_CUT + 1), binomPmfR (1 / (M_PR : ℝ)) LOAD_R97 k * g k := by
      rw [← Finset.sum_subset (Finset.range_mono hle_load)]
      · refine Finset.sum_congr rfl fun k hk => ?_
        rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      · intro k _ hnk
        rw [if_neg (by rw [Finset.mem_range] at hnk; omega), mul_zero]
    rw [htrunc, Finset.sum_range_succ', hg0, mul_zero, add_zero]
    have hsplit_q : Q_CUT = Q_SPLIT + (Q_CUT - Q_SPLIT) := by decide
    have hsum_le : ∑ i ∈ Finset.range Q_CUT, binomPmfR (1 / (M_PR : ℝ)) LOAD_R97 (i + 1) * g (i + 1) ≤
        (∑ i ∈ Finset.range (Q_CUT - Q_SPLIT),
          ((pLoad (Q_SPLIT + i + 1) : ℝ) / (UNIT : ℝ)) * ((diagTbl (Q_SPLIT + i + 1) 0 : ℝ) / (UNIT : ℝ))) +
        (∑ i ∈ Finset.range Q_CUT, ((pLoad (i + 1) : ℝ) / (UNIT : ℝ)) * ((buRow (i + 1) : ℝ) / (UNIT : ℝ))) := by
      conv_lhs => rw [hsplit_q, Finset.sum_range_add]
      conv_rhs => rw [hsplit_q, Finset.sum_range_add]
      have hlo_part : ∑ i ∈ Finset.range Q_SPLIT, binomPmfR (1 / (M_PR : ℝ)) LOAD_R97 (i + 1) * g (i + 1) ≤
          ∑ i ∈ Finset.range Q_SPLIT, ((pLoad (i + 1) : ℝ) / (UNIT : ℝ)) * ((buRow (i + 1) : ℝ) / (UNIT : ℝ)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hiq : i + 1 ≤ Q_SPLIT := Finset.mem_range.mp hi
        have hqL : i + 1 ≤ LOAD_R97 := le_trans (le_trans hiq (by decide : Q_SPLIT ≤ Q_CUT)) qcut_le_load
        exact mul_le_mul (binomPmfR_le_pLoad hqL) (hg_lo (i + 1) (by omega) hiq)
          (hg_nn (i + 1)) (div_nonneg (Nat.cast_nonneg _) unit_pos_r.le)
      have hhi_part : ∑ i ∈ Finset.range (Q_CUT - Q_SPLIT),
            binomPmfR (1 / (M_PR : ℝ)) LOAD_R97 (Q_SPLIT + i + 1) * g (Q_SPLIT + i + 1) ≤
          (∑ i ∈ Finset.range (Q_CUT - Q_SPLIT),
            ((pLoad (Q_SPLIT + i + 1) : ℝ) / (UNIT : ℝ)) * ((diagTbl (Q_SPLIT + i + 1) 0 : ℝ) / (UNIT : ℝ))) +
          (∑ i ∈ Finset.range (Q_CUT - Q_SPLIT),
            ((pLoad (Q_SPLIT + i + 1) : ℝ) / (UNIT : ℝ)) * ((buRow (Q_SPLIT + i + 1) : ℝ) / (UNIT : ℝ))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i hi => ?_
        have hiq : Q_SPLIT + i + 1 ≤ Q_CUT := by have := Finset.mem_range.mp hi; omega
        have hqL : Q_SPLIT + i + 1 ≤ LOAD_R97 := le_trans hiq qcut_le_load
        have h1 := mul_le_mul (binomPmfR_le_pLoad hqL) (hg_hi (Q_SPLIT + i + 1) (by omega) hiq)
          (hg_nn (Q_SPLIT + i + 1)) (div_nonneg (Nat.cast_nonneg _) unit_pos_r.le)
        refine h1.trans (le_of_eq ?_)
        rw [add_div, mul_add]
      linarith
    refine hsum_le.trans (add_le_add ?_ ?_)
    · have hc : ∑ i ∈ Finset.range (Q_CUT - Q_SPLIT),
            ((pLoad (Q_SPLIT + i + 1) : ℝ) / (UNIT : ℝ)) * ((diagTbl (Q_SPLIT + i + 1) 0 : ℝ) / (UNIT : ℝ)) =
          (((sumRangeNat (Q_CUT - Q_SPLIT) (fun i => pLoad (Q_SPLIT + i + 1) * diagTbl (Q_SPLIT + i + 1) 0) : Nat) : ℝ) / (UNIT : ℝ)) / (UNIT : ℝ) := by
        rw [sumRangeNat_eq, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.cast_mul, div_mul_div_comm, div_div]
      rw [hc]
      exact (div_le_div_of_nonneg_right (cdiv_le_real _ UNIT unit_pos_nat) unit_pos_r.le).trans
        (div_le_div_of_nonneg_right (by exact_mod_cast mu_hi_main_cert) unit_pos_r.le)
    · have hc : ∑ i ∈ Finset.range Q_CUT, ((pLoad (i + 1) : ℝ) / (UNIT : ℝ)) * ((buRow (i + 1) : ℝ) / (UNIT : ℝ)) =
          (((sumRangeNat Q_CUT (fun i => pLoad (i + 1) * buRow (i + 1)) : Nat) : ℝ) / (UNIT : ℝ)) / (UNIT : ℝ) := by
        rw [sumRangeNat_eq, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.cast_mul, div_mul_div_comm, div_div]
      rw [hc]
      exact (div_le_div_of_nonneg_right (cdiv_le_real _ UNIT unit_pos_nat) unit_pos_r.le).trans
        (div_le_div_of_nonneg_right (by exact_mod_cast mu_bu_cert) unit_pos_r.le)
  refine (add_le_add hhead avg_tail65_le).trans (le_of_eq ?_)
  rw [← add_div, ← add_div]
  have htot : (MU_HI_MAIN_160 : ℝ) + (MU_BU_160 : ℝ) + (tail65_160 : ℝ) = (MU_HI_160 : ℝ) := by
    exact_mod_cast mu_hi_cert
  rw [htot]

end RealBounds

end ShrincsGolfCandidate.M167_2832.OccSummary160
