import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdfRows0
import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdfRows1
import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdfRows2
import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdfRows3

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdfTable

open ShrincsGolfCandidate.F139_2846.Digits
open VerifyAccHtCdfRows

export VerifyAccHtCdfRows (dataBase rowsBase entriesBase imageNat rowAddress offset first size total
  maximum lowerBound upperBound firstIndex lastIndex entryAddress entry index_bounds lookup)

/-- The nonempty suffix rows are exactly the rows read by the search. -/
private theorem checked (l : Fin 4) (k : Nat) (hk : 0 < k) (hL : k < htL l) :
    rowChecks l k = true := by
  fin_cases l
  exacts [checked0 k hk hL, checked1 k hk hL, checked2 k hk hL, checked3 k hk hL]

theorem row_spec (l : Fin 4) (k : Nat) (hk : 0 < k) (hL : k < htL l) :
    (0 < size l k ∧ size l k ≤ 16 ∧ firstIndex l k ≤ lastIndex l k ∧
      entriesBase + offset l k + (lastIndex l k - firstIndex l k + 1) * size l k + 16 ≤
        0xfffff7) ∧ first l k = firstIndex l k ∧ total l k = htW l ^ k ∧
    ∀ i, firstIndex l k ≤ i → i ≤ lastIndex l k →
      (entry l k i : Int) = VerifyAccHtCdf.closedCount (htW l) k (i + 1) :=
  row_spec_of_check l k (checked l k hk hL)

theorem lookup_eq_cumulative (l : Fin 4) (k : Nat) (b : Int)
    (hk : 0 < k) (hL : k < htL l) (hlo : lowerBound l k ≤ b.toNat)
    (hhi : b.toNat ≤ htTargetSum l) :
    lookup l k b = VerifyAccHtUnrank.cumulative (htW l) (htTargetSum l) k (b + 1).toNat :=
  lookup_eq_cumulative_of_check l k b hk (checked l k hk hL) hlo hhi

/-- The suffix sum and a candidate digit determine a covered table lookup. -/
theorem lookup_for_digit (l : Fin 4) (k s d : Nat)
    (hk : 0 < k) (hL : k < htL l) (hs : s ≤ htTargetSum l)
    (hused : htTargetSum l ≤ s + (htL l - (k + 1)) * (htW l - 1))
    (hd : d < VerifyAccHtUnrank.upper (htW l) s) :
    lookup l k ((s : Int) - d) =
      VerifyAccHtUnrank.cumulative (htW l) (htTargetSum l) k (s + 1 - d) := by
  have hdw : d < htW l := hd.trans_le (Nat.min_le_left ..)
  have hds : d ≤ s := Nat.lt_succ_iff.mp (hd.trans_le (Nat.min_le_right ..))
  have hspan : htL l - k = (htL l - (k + 1)) + 1 := by omega
  have hused' : htTargetSum l ≤ (s - d) + (htL l - k) * (htW l - 1) := by
    rw [hspan, Nat.add_mul, Nat.one_mul]
    omega
  have h₀ : ((s : Int) - d).toNat = s - d := by omega
  have h₁ : ((s : Int) - d + 1).toNat = s + 1 - d := by omega
  rw [← h₁]
  apply lookup_eq_cumulative l k _ hk hL
  · rw [h₀, lowerBound]
    omega
  · rw [h₀]
    omega

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdfTable
