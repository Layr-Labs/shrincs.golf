import ShrincsGolfCandidate.F5_2871.OccNumeric

set_option Elab.async false

namespace F5Caps2839.BiasedLaw
open ShrincsGolfCandidate.F5_2871.OccNumeric
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- `a` counts the supported atom, `b` counts all other atoms. -/
abbrev prob (a b : Nat) : ℚ := (a : ℚ) / ((a : ℚ) + b)
abbrev pmf (a b k : Nat) : ℚ := binomPmf (prob a b) life k

theorem complement (a b : Nat) (hb : 0 < b) : 1 - prob a b = (b : ℚ) / ((a : ℚ) + b) := by
  have h : (0 : ℚ) < (a : ℚ) + b := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (by exact_mod_cast hb)
  unfold prob; field_simp; ring

theorem mass_nonneg (a b k : Nat) (hb : 0 < b) : 0 ≤ pmf a b k := by
  apply binomPmf_nonneg (by positivity)
  have t := complement a b hb
  have h : 0 ≤ (b : ℚ) / ((a : ℚ) + b) := by positivity
  linarith

theorem pmf_step (a b k : Nat) (hb : 0 < b) (hk : k < life) :
    pmf a b (k+1) * ((k+1 : Nat) : ℚ) * b = pmf a b k * ((life-k : Nat) : ℚ) * a := by
  have hc : (life.choose (k+1) : ℚ) * ((k+1 : Nat) : ℚ) = (life.choose k : ℚ) * ((life-k : Nat) : ℚ) := by
    exact_mod_cast Nat.choose_succ_right_eq life k
  have he : (1 - prob a b)^(life-k) = (1 - prob a b)^(life-(k+1))*(1-prob a b) := by
    rw [← pow_succ, show life-(k+1)+1=life-k by omega]
  have hp : prob a b * b = (1 - prob a b) * a := by
    rw [complement a b hb]; unfold prob; ring
  unfold pmf binomPmf
  rw [pow_succ (prob a b) k, he]
  calc
    _ = ((life.choose (k+1) : ℚ) * ((k+1 : Nat) : ℚ)) * (prob a b ^ k * (1-prob a b)^(life-(k+1))) * (prob a b*b) := by ring
    _ = _ := by rw [hc,hp]; ring

/-- A chain of upward-rounded squares supplies an upper bound on the zero-count event. -/
theorem zero_bound (a b : Nat) (hb : 0 < b) (x : Nat → Nat) (m : Nat)
    (h0 : unit * b ≤ x 0 * (a+b)) (hs : ∀ i < m, x i * x i ≤ x (i+1) * unit) :
    (1 - prob a b)^(2^m) ≤ interp (x m) := by
  induction m with
  | zero =>
    simp only [pow_zero,pow_one]
    rw [complement a b hb]; unfold interp
    have H : (0 : ℚ) < (a : ℚ) + b := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (by exact_mod_cast hb)
    apply (div_le_div_iff₀ H unit_pos).2
    rw [mul_comm (b : ℚ)]; exact_mod_cast h0
  | succ k ih =>
    have base := ih (fun i hi => hs i (Nat.lt_succ_of_lt hi))
    have hn : (0 : ℚ) ≤ (1-prob a b)^(2^k) := by rw [complement a b hb]; positivity
    have hs' : ((x k : ℚ) * x k) ≤ (x (k+1) : ℚ) * unit := by exact_mod_cast hs k (Nat.lt_succ_self k)
    rw [pow_succ, pow_mul, sq]; apply (mul_le_mul base base hn (interp_nonneg _)).trans
    unfold interp
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos unit_pos unit_pos) unit_pos]
    calc
      _ ≤ ((x (k+1) : ℚ) * unit) * unit := mul_le_mul_of_nonneg_right hs' unit_pos.le
      _ = _ := by ring

/-- The probability of each binomial load, bounded by the supplied integer recurrence. -/
theorem mass_bound (a b : Nat) (hb : 0 < b) (xs ms : Nat → Nat) (limit : Nat)
    (h0 : unit*b ≤ xs 0*(a+b)) (hs : ∀ i < 40, xs i*xs i ≤ xs (i+1)*unit)
    (hz : ms 0 = xs 40) (hm : ∀ i < limit, ms i * (life-i) * a ≤ ms (i+1) * ((i+1)*b))
    (k : Nat) (hk : k ≤ limit) (hl : k ≤ life) : pmf a b k ≤ interp (ms k) := by
  induction k with
  | zero =>
    rw [hz]; simpa only [pmf, binomPmf,Nat.choose_zero_right,Nat.cast_one,pow_zero,one_mul,Nat.sub_zero,life]
      using zero_bound a b hb xs 40 h0 hs
  | succ k ih =>
    have hk' : k < life := by omega
    have hr := pmf_step a b k hb hk'
    have hd : (0 : ℚ) < ((k+1 : Nat) : ℚ) * b := mul_pos (by positivity) (by exact_mod_cast hb)
    apply le_of_mul_le_mul_right _ hd
    rw [← mul_assoc, hr]
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ih (by omega) (by omega)) (Nat.cast_nonneg (life-k) : (0 : ℚ) ≤ _)) (Nat.cast_nonneg a)
    refine h.trans ?_
    have hM : (ms k : ℚ) * ((life-k : Nat) : ℚ) * a ≤ (ms (k+1) : ℚ) * (((k+1 : Nat) : ℚ) * b) := by exact_mod_cast hm k (by omega)
    unfold interp
    simpa only [div_mul_eq_mul_div] using div_le_div_of_nonneg_right hM unit_pos.le

/-- From load 68 onward the exact PMF decreases at least geometrically. -/
theorem halves (a b : Nat) (hb : 0 < b) (hc : 2*(life-68)*a ≤ 69*b)
    (k : Nat) (hk : 68 ≤ k) : 2 * pmf a b (k+1) ≤ pmf a b k := by
  by_cases hh : k < life
  · have hc' := (Nat.mul_le_mul_right a (Nat.mul_le_mul_left 2 (Nat.sub_le_sub_left hk life))).trans hc
    have ht : 2*(life-k)*a ≤ (k+1)*b := hc'.trans (Nat.mul_le_mul_right b (by omega))
    have hr := pmf_step a b k hb hh
    apply le_of_mul_le_mul_right _ (mul_pos (by positivity : 0 < ((k+1 : Nat) : ℚ)) (by exact_mod_cast hb : (0:ℚ)<b))
    calc
      _ = 2 * (pmf a b (k+1) * ((k+1 : Nat) : ℚ) * b) := by ring
      _ = pmf a b k * (2 * ((life-k : Nat) : ℚ) * a) := by rw [hr]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (mass_nonneg a b k hb)
  · have hz : pmf a b (k+1)=0 := by simp [pmf,binomPmf,Nat.choose_eq_zero_of_lt (show life < k+1 by omega)]
    rw [hz,mul_zero]; exact mass_nonneg a b k hb

theorem tail (a b : Nat) (hb : 0 < b) (hc : 2*(life-68)*a ≤ 69*b)
    (k n : Nat) (hk : 68 ≤ k) : (∑ i ∈ Finset.range n, pmf a b (k+i)) ≤ 2 * pmf a b k := by
  induction n generalizing k with
  | zero => simpa using mul_nonneg (by norm_num : (0:ℚ) ≤ 2) (mass_nonneg a b k hb)
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have h : (∑ i ∈ Finset.range n, pmf a b (k+(i+1))) ≤ 2 * pmf a b (k+1) := by
      simpa only [Nat.add_right_comm k 1,Nat.add_assoc,Nat.add_comm 1] using ih (k+1) (by omega)
    simp only [Nat.add_zero]
    exact (add_le_add (h.trans (halves a b hb hc k hk)) (le_refl _)).trans_eq (by ring)

#print axioms mass_bound
#print axioms tail
end F5Caps2839.BiasedLaw
