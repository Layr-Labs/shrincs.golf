import ShrincsGolfCandidate.S2795.Sheet
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.ENNReal.Real

/-!
# Load weights (`CenLoad.lean`)

Binomial mass of load `j` at a position of weight `s` when the usable weight is anywhere between `Y y` and `Z`, against the table `pe`.
-/

namespace ShrincsGolfCandidate.S2795.Cen

open scoped BigOperators ENNReal

set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

/-- `p^j e^(-mp)` is largest at an end of `[a, b]` if its peak `j/m` is not inside. -/
theorem peak {m a b p : ℝ} (j : Nat) (hm : 0 ≤ m) (ha : 0 < a) (h1 : a ≤ p) (h2 : p ≤ b) (h : (j : ℝ) ≤ m * a ∨ m * b ≤ j) :
    p ^ j * Real.exp (-(m * p)) ≤ max (a ^ j * Real.exp (-(m * a))) (b ^ j * Real.exp (-(m * b))) := by
  have key : ∀ c : ℝ, 0 < c → (j : ℝ) * (p / c - 1) ≤ m * (p - c) → p ^ j * Real.exp (-(m * p)) ≤ c ^ j * Real.exp (-(m * c)) := by
    intro c hc hle
    have h3 : (p / c) ^ j ≤ Real.exp (m * (p - c)) := by
      calc (p / c) ^ j ≤ Real.exp (p / c - 1) ^ j :=
            pow_le_pow_left₀ (div_nonneg (ha.le.trans h1) hc.le) (by linarith [Real.add_one_le_exp (p / c - 1)]) _
        _ = Real.exp (j * (p / c - 1)) := by rw [← Real.exp_nat_mul]
        _ ≤ _ := Real.exp_le_exp.mpr hle
    have e : p ^ j = c ^ j * (p / c) ^ j := by rw [← mul_pow, mul_div_cancel₀ _ hc.ne']
    calc p ^ j * Real.exp (-(m * p)) ≤ c ^ j * Real.exp (m * (p - c)) * Real.exp (-(m * p)) := by rw [e]; gcongr
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rcases h with h | h
  · refine (key a ha ?_).trans (le_max_left _ _)
    have : (j : ℝ) * (p / a - 1) = j * ((p - a) / a) := by field_simp
    rw [this]
    calc (j : ℝ) * ((p - a) / a) ≤ m * a * ((p - a) / a) := mul_le_mul_of_nonneg_right h (div_nonneg (by linarith) ha.le)
      _ = _ := by field_simp
  · have hb : 0 < b := ha.trans_le (h1.trans h2)
    refine (key b hb ?_).trans (le_max_right _ _)
    have : (j : ℝ) * (p / b - 1) = -(j * ((b - p) / b)) := by field_simp; ring
    rw [this]
    have h4 : m * b * ((b - p) / b) ≤ j * ((b - p) / b) := mul_le_mul_of_nonneg_right h (div_nonneg (by linarith) hb.le)
    have h5 : m * b * ((b - p) / b) = m * (b - p) := by field_simp
    linarith

/-- Binomial mass by the Poisson form. -/
theorem binom_le {n j d : Nat} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hj : j ≤ d) (hd : d ≤ n) :
    (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) ≤ (n : ℝ) ^ j / (j.factorial : ℝ) * (p ^ j * Real.exp (-(((n - d : Nat) : ℝ) * p))) := by
  have a : (n.choose j : ℝ) ≤ (n : ℝ) ^ j / (j.factorial : ℝ) := Nat.choose_le_pow_div j n
  have b : (1 - p) ^ (n - j) ≤ Real.exp (-(((n - d : Nat) : ℝ) * p)) := by
    calc (1 - p) ^ (n - j) ≤ (1 - p) ^ (n - d) := pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
      _ ≤ Real.exp (-p) ^ (n - d) := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  rw [mul_assoc]
  exact mul_le_mul a (mul_le_mul_of_nonneg_left b (by positivity)) (by have : 0 ≤ 1 - p := by linarith
                                                                       positivity) (by positivity)

theorem cdv_le {a b : Nat} (hb : 0 < b) : (a : ℝ) / b ≤ Sheet.cdv a b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  have : a ≤ Sheet.cdv a b * b := by
    unfold Sheet.cdv
    have h := Nat.lt_div_mul_add (a := a + b - 1) hb
    omega
  exact_mod_cast this

theorem expsum_le (X : Nat) : (Sheet.expsum X : ℝ) ≤ (Nat.factorial 89 * 2 ^ (80 * 89) : Nat) * Real.exp ((X : ℝ) / 2 ^ 80) := by
  have hg : ∀ (g : Nat → Nat) (n : Nat), (List.range n).foldl (fun s k => s + g k) 0 = ∑ k ∈ Finset.range n, g k := fun g n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]; rfl
  unfold Sheet.expsum
  rw [hg]
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (X : ℝ) / 2 ^ 80 by positivity) 90
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (by positivity))
  rw [Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk : k ≤ 89 := by have := Finset.mem_range.mp hk; omega
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_div (Nat.factorial_dvd_factorial hk) hf]
  have e : ((2 ^ (80 * 89) : Nat) : ℝ) = (2 ^ 80) ^ k * ((2 ^ (80 * (89 - k)) : Nat) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_pow, ← pow_mul, Nat.cast_ofNat, ← pow_add]; congr 1; omega
  rw [Nat.cast_mul, e, Nat.cast_pow]
  generalize ((2 ^ (80 * (89 - k)) : Nat) : ℝ) = B
  generalize (Nat.factorial 89 : ℝ) = F
  have : ((2 : ℝ) ^ 80) ≠ 0 := by positivity
  generalize (2 : ℝ) ^ 80 = T at *
  rw [div_pow]; field_simp

/-- `ex` bounds the exponential. -/
theorem ex_le {k y : Nat} (hk : k < 3) (hy : y < 3) (hY : 0 < Sheet.Y y) :
    Real.exp (-(((Sheet.LD - 128 : Nat) : ℝ) * ((Sheet.slot k : ℝ) / Sheet.Y y))) ≤ ((Sheet.ex.getD (3 * k + y) (0, 0)).2 : ℝ) / 2 ^ 160 := by
  obtain ⟨h1, h2⟩ := Sheet.ex_ok k hk y hy
  revert h1 h2
  generalize Sheet.ex.getD (3 * k + y) (0, 0) = x
  generalize Sheet.slot k = s
  generalize Sheet.Y y = Y at *
  generalize Sheet.LD - 128 = m
  intro h1 h2
  have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
  have a : (x.1 : ℝ) / 2 ^ 80 ≤ (m : ℝ) * ((s : ℝ) / Y) := by
    have : (x.1 : ℝ) * Y ≤ m * s * 2 ^ 80 := by exact_mod_cast h1
    rw [div_le_iff₀ (by positivity), ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ hY']; exact this
  have b : (2 : ℝ) ^ 160 * (Nat.factorial 89 * 2 ^ (80 * 89) : Nat) ≤ x.2 * Sheet.expsum x.1 := by
    have := (Nat.cast_le (α := ℝ)).mpr h2
    rwa [Nat.cast_mul, Nat.cast_mul x.2, Nat.cast_pow, Nat.cast_ofNat] at this
  have c := expsum_le x.1
  have hF : (0 : ℝ) < (Nat.factorial 89 * 2 ^ (80 * 89) : Nat) := by
    rw [Nat.cast_pos]; exact Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos (by decide))
  generalize ((Nat.factorial 89 * 2 ^ (80 * 89) : Nat) : ℝ) = F at *
  have d : (2 : ℝ) ^ 160 ≤ x.2 * Real.exp ((x.1 : ℝ) / 2 ^ 80) := by
    have := b.trans (mul_le_mul_of_nonneg_left c (Nat.cast_nonneg x.2))
    rw [mul_left_comm, mul_comm F] at this
    exact le_of_mul_le_mul_right this hF
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by
    have : (0 : ℝ) < x.2 := by
      rcases Nat.eq_zero_or_pos x.2 with h | h
      · rw [h] at d; norm_num at d
      · exact_mod_cast h
    positivity), inv_div]
  rw [div_le_iff₀ (by
      rcases Nat.eq_zero_or_pos x.2 with h | h
      · rw [h] at d; norm_num at d
      · exact_mod_cast h), mul_comm]
  exact d.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr a) (Nat.cast_nonneg _))

/-- One end of the interval, in the units of `pe`. -/
theorem pe_le {k y j : Nat} (hk : k < 3) (hy : y < 3) (hY : 0 < Sheet.Y y) :
    (Sheet.LD : ℝ) ^ j / (j.factorial : ℝ) * (((Sheet.slot k : ℝ) / Sheet.Y y) ^ j *
      Real.exp (-(((Sheet.LD - 128 : Nat) : ℝ) * ((Sheet.slot k : ℝ) / Sheet.Y y)))) ≤ (Sheet.pe y k j : ℝ) / 2 ^ 120 := by
  have h := ex_le hk hy hY
  have hc := cdv_le (a := (Sheet.LD * Sheet.slot k) ^ j * (Sheet.ex.getD (3 * k + y) (0, 0)).2) (b := Nat.factorial j * Sheet.Y y ^ j * 2 ^ 40)
    (by positivity)
  unfold Sheet.pe
  generalize Sheet.cdv ((Sheet.LD * Sheet.slot k) ^ j * (Sheet.ex.getD (3 * k + y) (0, 0)).2) (Nat.factorial j * Sheet.Y y ^ j * 2 ^ 40) = R at *
  generalize Real.exp _ = E at *
  generalize (Sheet.ex.getD (3 * k + y) (0, 0)).2 = x at *
  generalize Sheet.slot k = s at *
  generalize Sheet.LD = n at *
  generalize Sheet.Y y = Y at *
  have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
  have hf : (0 : ℝ) < j.factorial := by positivity
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ hc
  push_cast
  calc (n : ℝ) ^ j / j.factorial * ((s / Y) ^ j * E) * 2 ^ 120 ≤ (n : ℝ) ^ j / j.factorial * ((s / Y) ^ j * (x / 2 ^ 160)) * 2 ^ 120 := by gcongr
    _ = _ := by rw [div_pow, mul_pow]; field_simp; ring

/-- The peak is outside of the interval, also for the weak tier. -/
theorem ends' : ∀ k < 3, ∀ y < 3, (Sheet.LD - 128) * Sheet.slot k ≤ ((Sheet.LD - 128) * Sheet.slot k / Sheet.Z + 1) * Sheet.Y y := by decide +kernel

theorem Y_facts : ∀ y < 3, 0 < Sheet.Y y ∧ Sheet.Y y ≤ Sheet.Z ∧ 36 < Sheet.Y y := by decide +kernel

/-- **Load weight** in real numbers. -/
theorem load_le {k y j V : Nat} (hk : k < 3) (hy : y < 3) (hj : j ≤ 128) (h1 : Sheet.Y y ≤ V) (h2 : V ≤ Sheet.Z) :
    (Sheet.LD.choose j : ℝ) * ((Sheet.slot k : ℝ) / V) ^ j * (1 - (Sheet.slot k : ℝ) / V) ^ (Sheet.LD - j) ≤
      ((max (Sheet.pe 0 k j) (Sheet.pe y k j) : Nat) : ℝ) / 2 ^ 120 := by
  obtain ⟨hY, -, h36⟩ := Y_facts y hy
  have hZ : 0 < Sheet.Y 0 := (Y_facts 0 (by decide)).1
  have he := ends' k hk y hy
  have hs : 0 < Sheet.slot k ∧ Sheet.slot k ≤ 36 := by
    have : ∀ k < 3, 0 < Sheet.slot k ∧ Sheet.slot k ≤ 36 := by decide
    exact this k hk
  have hn : 128 ≤ Sheet.LD := by decide +kernel
  have p0 := pe_le (j := j) hk (by decide : 0 < 3) hZ
  have p1 := pe_le (j := j) hk hy hY
  have hV : (0 : ℝ) < V := by exact_mod_cast hY.trans_le h1
  have hs0 : (0 : ℝ) < Sheet.slot k := by exact_mod_cast hs.1
  have hp1 : (Sheet.slot k : ℝ) / V ≤ 1 := by
    rw [div_le_one hV]; exact_mod_cast hs.2.trans (h36.le.trans h1)
  refine (binom_le (by positivity) hp1 hj hn).trans ?_
  have hY0 : Sheet.Y 0 = Sheet.Z := rfl
  rw [hY0] at p0 hZ
  generalize Sheet.slot k = s at *
  generalize Sheet.pe 0 k j = A at *
  generalize Sheet.pe y k j = B at *
  generalize Sheet.Y y = Y at *
  generalize Sheet.Z = Z at *
  have hZ' : (0 : ℝ) < Z := by exact_mod_cast hZ
  have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
  have hpk := peak (m := ((Sheet.LD - 128 : Nat) : ℝ)) (a := (s : ℝ) / Z) (b := (s : ℝ) / Y) (p := (s : ℝ) / V) j (Nat.cast_nonneg _) (by positivity)
    (div_le_div_of_nonneg_left hs0.le hV (by exact_mod_cast h2)) (div_le_div_of_nonneg_left hs0.le hY' (by exact_mod_cast h1)) (by
      generalize Sheet.LD - 128 = m at *
      rcases Nat.lt_or_ge (m * s / Z) j with h | h
      · right
        rw [← mul_div_assoc, div_le_iff₀ hY']
        exact_mod_cast he.trans (Nat.mul_le_mul_right _ h)
      · left
        rw [← mul_div_assoc, le_div_iff₀ hZ']
        exact_mod_cast (Nat.mul_le_mul_right _ h).trans (Nat.div_mul_le_self _ _))
  refine (mul_le_mul_of_nonneg_left hpk (by positivity)).trans ?_
  rw [mul_max_of_nonneg _ _ (by positivity), Nat.cast_max, ← max_div_div_right (by positivity)]
  exact max_le_max p0 p1

/-- **Load weight** for `Law.le_loads`. -/
theorem load_enn {k y j V : Nat} (hk : k < 3) (hy : y < 3) (hj : j ≤ 128) (h1 : Sheet.Y y ≤ V) (h2 : V ≤ Sheet.Z) {r o : ℝ≥0∞}
    (hr' : r = ENNReal.ofReal ((Sheet.slot k : ℝ) / V) ∨ r = 0) (hro : r + o = 1) (h0 : 0 < j) :
    (Sheet.LD.choose j : ℝ≥0∞) * r ^ j * o ^ (Sheet.LD - j) ≤
      ENNReal.ofReal (((max (Sheet.pe 0 k j) (Sheet.pe y k j) : Nat) : ℝ) / 2 ^ 120) := by
  rcases hr' with h | h
  · have hp : (Sheet.slot k : ℝ) / V ≤ 1 := by
      have a : ENNReal.ofReal ((Sheet.slot k : ℝ) / V) ≤ ENNReal.ofReal 1 := by rw [← h, ENNReal.ofReal_one, ← hro]; exact le_self_add
      exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp a
    have h3 : (0 : ℝ) ≤ (Sheet.slot k : ℝ) / V := by positivity
    have ho : o = ENNReal.ofReal (1 - (Sheet.slot k : ℝ) / V) := by
      have : r + o = r + ENNReal.ofReal (1 - (Sheet.slot k : ℝ) / V) := by
        rw [hro, h, ← ENNReal.ofReal_add h3 (by linarith), add_sub_cancel, ENNReal.ofReal_one]
      exact (ENNReal.add_right_inj (by rw [h]; exact ENNReal.ofReal_ne_top)).mp this
    rw [h, ho, ← ENNReal.ofReal_pow h3, ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (load_le hk hy hj h1 h2)
  · rw [h, zero_pow (by omega), mul_zero, zero_mul]; exact zero_le

end ShrincsGolfCandidate.S2795.Cen
