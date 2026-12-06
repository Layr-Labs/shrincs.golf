import ShrincsGolfCandidate.F139_2846.Digits

namespace ShrincsGolfCandidate.F139_2846.Machine.WotsRank

open ShrincsGolfCandidate.F139_2846.Digits

/-- Test shifted multiples from the highest quotient bit to the lowest. -/
def reduceRank (modulus : Nat) : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n =>
    let m := modulus * 2 ^ k
    reduceRank modulus k (if m ≤ n then n - m else n)

theorem reduceRank_eq_mod (modulus bits n : Nat) (bound : n < modulus * 2 ^ bits) :
    reduceRank modulus bits n = n % modulus := by
  induction bits generalizing n with
  | zero =>
    simp only [pow_zero, Nat.mul_one] at bound
    rw [reduceRank, Nat.mod_eq_of_lt bound]
  | succ k ih =>
    let m := modulus * 2 ^ k
    have hbound : n < m * 2 := by simpa only [m, pow_succ, Nat.mul_assoc] using bound
    change reduceRank modulus k (if m ≤ n then n - m else n) = _
    by_cases h : m ≤ n
    · rw [if_pos h, ih _ (by change n - m < m; omega)]
      calc
        (n - m) % modulus = ((n - m) + m) % modulus := by
          simp [m, Nat.add_mul_mod_self_left]
        _ = n % modulus := by rw [Nat.sub_add_cancel h]
    · rw [if_neg h, ih _ (Nat.lt_of_not_ge h)]

theorem shifted_divisor_fits (l : Fin 4) : layerCount l * 2 ^ 16 < 2 ^ 128 := by
  fin_cases l <;> decide

theorem decoded_rank (l : Fin 4) (a : BitVec 256) (valid : wotsValidAns l a = true) :
    reduceRank (layerCount l) 17 (lo128 a) = (wotsRank l a).val := by
  have hc : htKr l ≤ 2 ^ 17 := by fin_cases l <;> decide
  have hv := (wotsValidAns_iff l a).mp valid
  refine (reduceRank_eq_mod _ _ _ (hv.1.trans_le ?_)).trans rfl
  simpa only [Nat.mul_comm] using Nat.mul_le_mul_right (layerCount l) hc

end ShrincsGolfCandidate.F139_2846.Machine.WotsRank
