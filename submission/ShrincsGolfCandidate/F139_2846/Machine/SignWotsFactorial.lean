import ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulative

namespace ShrincsGolfCandidate.F139_2846.Machine.SignWotsFactorial

set_option maxRecDepth 10000
set_option maxHeartbeats 600000

/-- Count divisions by two and compute the odd part. The machine uses this
    only on a positive integer no larger than 526. -/
def strip : Nat → Nat → Nat × Nat
  | 0, n => (n, 0)
  | fuel + 1, n =>
    if n % 2 = 0 then
      let p := strip fuel (n / 2)
      (p.1, p.2 + 1)
    else (n, 0)

def parts (n : Nat) := strip 10 n

def oddFactorial : Nat → Nat
  | 0 => 1
  | n + 1 => oddFactorial n * (parts (n + 1)).1

def valuation : Nat → Nat
  | 0 => 0
  | n + 1 => valuation n + (parts (n + 1)).2

def inverseLast : BitVec 128 := 0x68bbc8b61389c8abb0afd7def309b427#128

def inverseFrom (count : Nat) : BitVec 128 :=
  match count with
  | 0 => inverseLast
  | n + 1 => inverseFrom n * BitVec.ofNat 128 (parts (526 - n)).1

def inverse (n : Nat) : BitVec 128 := inverseFrom (526 - n)

theorem strip_spec (n fuel : Nat) (hn : 0 < n) (hcap : n < 2 ^ fuel) :
    let a := strip fuel n
    a.1 % 2 = 1 ∧ a.1 * 2 ^ a.2 = n := by
  induction fuel generalizing n with
  | zero => simp at hcap; omega
  | succ fuel ih =>
    by_cases h : n % 2 = 0
    · have hpos : 0 < n / 2 := by omega
      have hh : n / 2 < 2 ^ fuel := by rw [pow_succ] at hcap; omega
      have ha := ih (n / 2) hpos hh
      simp only [strip, if_pos h]
      refine ⟨ha.1, ?_⟩
      rw [pow_succ, ← Nat.mul_assoc, ha.2]
      omega
    · simp [strip, h, show n % 2 = 1 by omega]

theorem oddFactorial_spec (n : Nat) (hn : n ≤ 526) :
    oddFactorial n % 2 = 1 ∧ oddFactorial n * 2 ^ valuation n = n.factorial := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨hOdd, hFac⟩ := ih (by omega)
    have h := strip_spec (n + 1) 10 (by omega) (by omega)
    change (parts (n + 1)).1 % 2 = 1 ∧ (parts (n + 1)).1 * 2 ^ (parts (n + 1)).2 = n + 1 at h
    constructor
    · rw [oddFactorial, Nat.mul_mod, hOdd, h.1]
    · rw [oddFactorial, valuation, pow_add, Nat.factorial_succ]
      calc
        _ = (oddFactorial n * 2 ^ valuation n) * ((parts (n + 1)).1 * 2 ^ (parts (n + 1)).2) := by ac_rfl
        _ = _ := by rw [hFac, h.2, Nat.mul_comm]

private theorem inverseLast_spec : BitVec.ofNat 128 (oddFactorial 526) * inverseLast = 1#128 := by
  decide

/-- The descending table pass starts at the modular inverse of the last odd
    factorial and stays synchronized with the ascending table. -/
theorem inverse_spec (n : Nat) (hn : n ≤ 526) :
    BitVec.ofNat 128 (oddFactorial n) * inverse n = 1#128 := by
  have inv (count : Nat) (h : count ≤ 526) :
      BitVec.ofNat 128 (oddFactorial (526 - count)) * inverseFrom count = 1#128 := by
    induction count with
    | zero => exact inverseLast_spec
    | succ k ih =>
      have he : 526 - k = (526 - (k + 1)) + 1 := by omega
      have hnext := ih (by omega)
      simp only [inverseFrom]
      calc
        _ = (BitVec.ofNat 128 (oddFactorial (526 - (k + 1))) *
            BitVec.ofNat 128 (parts (526 - k)).1) * inverseFrom k := by ac_rfl
        _ = _ := by
          rw [← BitVec.ofNat_mul]
          have he' : oddFactorial (526 - k) =
              oddFactorial (526 - (k + 1)) * (parts (526 - k)).1 := by
            conv_lhs => rw [he, oddFactorial]
            rw [← he]
          rw [← he']
          exact hnext
  unfold inverse
  have h := inv (526 - n) (Nat.sub_le ..)
  rwa [show 526 - (526 - n) = n by omega] at h

private theorem valuation_le (n k : Nat) (hk : k ≤ n) (hn : n ≤ 526)
    (hFac : (Nat.choose n k) * (n - k).factorial * k.factorial = n.factorial) :
    valuation (n - k) + valuation k ≤ valuation n := by
  obtain ⟨ha, haF⟩ := oddFactorial_spec (n - k) (by omega)
  obtain ⟨hb, hbF⟩ := oddFactorial_spec k (by omega)
  obtain ⟨hc, hcF⟩ := oddFactorial_spec n hn
  by_contra! h
  have he : valuation (n - k) + valuation k = valuation n + (valuation (n - k) + valuation k - valuation n) := by
    omega
  have hp := Nat.pow_pos (a := 2) (n := valuation n) (by decide)
  have heq : oddFactorial n * 2 ^ valuation n =
      (Nat.choose n k * oddFactorial (n - k) * oddFactorial k) *
        2 ^ (valuation (n - k) + valuation k) := by
    rw [hcF, ← hFac, ← haF, ← hbF, pow_add]
    ac_rfl
  rw [he, pow_add] at heq
  have hcanc : oddFactorial n =
      (Nat.choose n k * oddFactorial (n - k) * oddFactorial k) *
        2 ^ (valuation (n - k) + valuation k - valuation n) := by
    apply Nat.eq_of_mul_eq_mul_right hp
    rw [heq, ← Nat.mul_assoc]
    exact Nat.mul_right_comm _ _ _
  have hm := congrArg (· % 2) hcanc
  have hpos : 0 < valuation (n - k) + valuation k - valuation n := by omega
  obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [hc, he, pow_succ, ← Nat.mul_assoc, Nat.mul_mod_left] at hm
  omega

theorem valuation_ge (n k : Nat) (hk : k ≤ n) (hn : n ≤ 526) :
    valuation (n - k) + valuation k ≤ valuation n := by
  apply valuation_le n k hk hn
  first
  | exact Nat.choose_mul_factorial_mul_factorial hk
  | simpa only [Nat.mul_right_comm] using Nat.choose_mul_factorial_mul_factorial hk

/-- Restore the power of two using the factorial valuations. Multiplication
    by the two odd-part inverses gives the binomial coefficient modulo 2^128. -/
theorem binomial (n k : Nat) (hk : k ≤ n) (hn : n ≤ 526)
    :
    BitVec.ofNat 128 (oddFactorial n) * inverse (n - k) *
      BitVec.ofNat 128 (2 ^ (valuation n - valuation (n - k) - valuation k)) * inverse k =
      BitVec.ofNat 128 (Nat.choose n k) := by
  have hFac : Nat.choose n k * (n - k).factorial * k.factorial = n.factorial := by
    first
    | exact Nat.choose_mul_factorial_mul_factorial hk
    | simpa only [Nat.mul_right_comm] using Nat.choose_mul_factorial_mul_factorial hk
  obtain ⟨_, haF⟩ := oddFactorial_spec (n - k) (by omega)
  obtain ⟨_, hbF⟩ := oddFactorial_spec k (by omega)
  obtain ⟨_, hcF⟩ := oddFactorial_spec n hn
  have hov := valuation_le n k hk hn hFac
  let e := valuation n - valuation (n - k) - valuation k
  have he : valuation n = e + (valuation (n - k) + valuation k) := by dsimp [e]; omega
  have hNat : oddFactorial n * 2 ^ e = Nat.choose n k * oddFactorial (n - k) * oddFactorial k := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 2))
    calc
      _ = oddFactorial n * 2 ^ valuation n := by
        rw [Nat.mul_assoc, ← pow_add, ← he]
      _ = (Nat.choose n k * oddFactorial (n - k) * oddFactorial k) *
          2 ^ (valuation (n - k) + valuation k) := by
        rw [hcF, ← hFac, ← haF, ← hbF, pow_add]
        ac_rfl
  have hWord := congrArg (BitVec.ofNat 128) hNat
  simp only [BitVec.ofNat_mul] at hWord
  change BitVec.ofNat 128 (oddFactorial n) * inverse (n - k) *
    BitVec.ofNat 128 (2 ^ e) * inverse k = _
  calc
    _ = (BitVec.ofNat 128 (oddFactorial n) * BitVec.ofNat 128 (2 ^ e)) *
        inverse (n - k) * inverse k := by ac_rfl
    _ = BitVec.ofNat 128 (Nat.choose n k) *
          (BitVec.ofNat 128 (oddFactorial (n - k)) * inverse (n - k)) *
          (BitVec.ofNat 128 (oddFactorial k) * inverse k) := by rw [hWord]; ac_rfl
    _ = _ := by rw [inverse_spec _ (by omega), inverse_spec _ (by omega)]; simp

private def valuationClosed (n : Nat) : Nat :=
  n / 2 + n / 4 + n / 8 + n / 16 + n / 32 + n / 64 + n / 128 + n / 256 + n / 512

private theorem valuation_closed_step :
    (List.range 526).all (fun n => decide (valuationClosed (n + 1) =
      valuationClosed n + (parts (n + 1)).2)) = true := by
  decide

private theorem valuation_closed (n : Nat) (hn : n ≤ 526) :
    valuation n = valuationClosed n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [valuation, ih (by omega)]
    exact (of_decide_eq_true ((List.all_eq_true.mp valuation_closed_step) n
      (List.mem_range.mpr (by omega)))).symm

/-- The factor restored by the machine fits in the RV64 shift count for
    every factorial-table entry and supported suffix length. -/
theorem valuation_shift_lt (n k : Nat) (hn : n ≤ 526) (hk : k ≤ 22) :
    valuation n - valuation (n - k) - valuation k < 64 := by
  have h2 : n / 2 ≤ (n - k) / 2 + 11 := by omega
  have h4 : n / 4 ≤ (n - k) / 4 + 6 := by omega
  have h8 : n / 8 ≤ (n - k) / 8 + 3 := by omega
  have h16 : n / 16 ≤ (n - k) / 16 + 2 := by omega
  have h32 : n / 32 ≤ (n - k) / 32 + 1 := by omega
  have h64 : n / 64 ≤ (n - k) / 64 + 1 := by omega
  have h128 : n / 128 ≤ (n - k) / 128 + 1 := by omega
  have h256 : n / 256 ≤ (n - k) / 256 + 1 := by omega
  have h512 : n / 512 ≤ (n - k) / 512 + 1 := by omega
  have hLe : valuationClosed n ≤ valuationClosed (n - k) + 27 :=
    calc
      _ ≤ ((n - k) / 2 + 11) + ((n - k) / 4 + 6) + ((n - k) / 8 + 3) + ((n - k) / 16 + 2) +
          ((n - k) / 32 + 1) + ((n - k) / 64 + 1) + ((n - k) / 128 + 1) + ((n - k) / 256 + 1) +
          ((n - k) / 512 + 1) :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h2 h4) h8) h16) h32) h64) h128) h256) h512
      _ = _ := by unfold valuationClosed; omega
  rw [valuation_closed n hn, valuation_closed (n - k) (by omega)]
  omega

end ShrincsGolfCandidate.F139_2846.Machine.SignWotsFactorial
