-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CodeWJ9Rows
import ShrincsGolfCandidate.Match.CodeWBill

/-! Load estimates for the actual tape at each stride cap. Both the
first and the diagonal second moment use the same conditional law. -/
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 100000
set_option maxRecDepth 10000

namespace ShrincsGolfCandidate.J9.Stride91.Price.Input
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769
open S54 (ReferenceKey)
open CodeW (Choice umean umean_nonneg)
open KeyW
open KeyW.Cen Routes
open CodeW.Security (ofQ)
open scoped ENNReal

variable {d : Input} {S : Finset HTPos} {P : J4.Params} {y : ℕ}

theorem exponential (hc : d.Checked) {k y : Nat} (hk : k < 3) (hy : y < 3) (hY : 0 < Sheet.Y y) :
    Real.exp (-(((d.len - 128 : Nat) : ℝ) * ((Sheet.slot k : ℝ) / Sheet.Y y))) ≤ (d.high k y : ℝ) / 2 ^ 160 := by
  obtain ⟨h1, h2⟩ := hc.exp_ok k hk y hy
  revert h1 h2
  generalize d.low k y = x1
  generalize d.high k y = x2
  generalize Sheet.slot k = s
  generalize Sheet.Y y = Y at *
  generalize d.len - 128 = m
  intro h1 h2
  have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
  have a : (x1 : ℝ) / 2 ^ 80 ≤ (m : ℝ) * ((s : ℝ) / Y) := by
    have : (x1 : ℝ) * Y ≤ m * s * 2 ^ 80 := by exact_mod_cast h1
    rw [div_le_iff₀ (by positivity), ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ hY']; exact this
  have b : (2 : ℝ) ^ 160 * (Nat.factorial 89 * 2 ^ (80 * 89) : Nat) ≤ x2 * Sheet.expsum x1 := by
    have := (Nat.cast_le (α := ℝ)).mpr h2
    rwa [Nat.cast_mul, Nat.cast_mul x2, Nat.cast_pow, Nat.cast_ofNat] at this
  have c := expsum_le x1
  have hF : (0 : ℝ) < (Nat.factorial 89 * 2 ^ (80 * 89) : Nat) := by
    rw [Nat.cast_pos]; exact Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos (by decide))
  generalize ((Nat.factorial 89 * 2 ^ (80 * 89) : Nat) : ℝ) = F at *
  have hd : (2 : ℝ) ^ 160 ≤ x2 * Real.exp ((x1 : ℝ) / 2 ^ 80) := by
    have := b.trans (mul_le_mul_of_nonneg_left c (Nat.cast_nonneg x2))
    rw [mul_left_comm, mul_comm F] at this
    exact le_of_mul_le_mul_right this hF
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by
    have : (0 : ℝ) < x2 := by
      rcases Nat.eq_zero_or_pos x2 with h | h
      · rw [h] at hd; norm_num at hd
      · exact_mod_cast h
    positivity), inv_div]
  rw [div_le_iff₀ (by
      rcases Nat.eq_zero_or_pos x2 with h | h
      · rw [h] at hd; norm_num at hd
      · exact_mod_cast h), mul_comm]
  exact hd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr a) (Nat.cast_nonneg _))

theorem endpoint_le (hc : d.Checked) {k y j : Nat} (hk : k < 3) (hy : y < 3) (hY : 0 < Sheet.Y y) :
    (d.len : ℝ) ^ j / (j.factorial : ℝ) * (((Sheet.slot k : ℝ) / Sheet.Y y) ^ j *
      Real.exp (-(((d.len - 128 : Nat) : ℝ) * ((Sheet.slot k : ℝ) / Sheet.Y y)))) ≤ ((d.endpoint y k j : ℚ) : ℝ) := by
  have h := exponential hc hk hy hY
  unfold endpoint
  generalize Real.exp _ = E at *
  generalize d.high k y = x at *
  generalize Sheet.slot k = s at *
  generalize d.len = n at *
  generalize Sheet.Y y = Y at *
  have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
  have hf : (0 : ℝ) < j.factorial := by positivity
  push_cast
  calc (n : ℝ) ^ j / j.factorial * ((s / Y) ^ j * E) ≤ (n : ℝ) ^ j / j.factorial * ((s / Y) ^ j * (x / 2 ^ 160)) := by gcongr
    _ = _ := by rw [div_pow, mul_pow]; field_simp; norm_num
/-- **Peak of the load**: in place of `ends'` of the 2,790 proof, which is false for the weak tier. -/
theorem peak_at (hc : d.Checked) {k y j V : Nat} (hk : k < 3) (hy : y < 3) (h1 : Sheet.Y y ≤ V) (h2 : V ≤ Sheet.Z) :
    ((Sheet.slot k : ℝ) / V) ^ j * Real.exp (-(((d.len - 128 : Nat) : ℝ) * ((Sheet.slot k : ℝ) / V))) ≤ (slk y : ℝ) *
      max (((Sheet.slot k : ℝ) / Sheet.Z) ^ j * Real.exp (-(((d.len - 128 : Nat) : ℝ) * ((Sheet.slot k : ℝ) / Sheet.Z))))
        (((Sheet.slot k : ℝ) / Sheet.Y y) ^ j * Real.exp (-(((d.len - 128 : Nat) : ℝ) * ((Sheet.slot k : ℝ) / Sheet.Y y)))) := by
  have hY := (Y_facts y hy).1
  have hZ := hY.trans_le (Y_facts y hy).2.1
  have hs := (slot_facts k hk).1
  have he := hc.weak k hk y hy
  have hst : y < 2 → _ := (hc.strong k hk).2.1 y
  have h1s : (1 : ℝ) ≤ (slk y : ℝ) := by exact_mod_cast slk_one y
  have h2s : y = 2 → (slk y : ℝ) = 501 / 500 := fun h => by unfold slk; rw [if_pos h]; norm_num
  generalize (slk y : ℝ) = f at *
  generalize Sheet.slot k = s at *
  generalize Sheet.Y y = Y at *
  generalize Sheet.Z = Z at *
  generalize d.len - 128 = m at *
  have hZ' : (0 : ℝ) < Z := by exact_mod_cast hZ
  have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
  have hV : (0 : ℝ) < V := by exact_mod_cast hY.trans_le h1
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have a1 : (s : ℝ) / Z ≤ s / V := div_le_div_of_nonneg_left hs0.le hV (by exact_mod_cast h2)
  have a2 : (s : ℝ) / V ≤ s / Y := div_le_div_of_nonneg_left hs0.le hY' (by exact_mod_cast h1)
  have out : ((j : ℝ) ≤ m * (s / Z) ∨ (m : ℝ) * (s / Y) ≤ j) → _ := fun h =>
    (peak (m := (m : ℝ)) j (Nat.cast_nonneg _) (by positivity) a1 a2 h).trans (le_mul_of_one_le_left (by positivity) h1s)
  rcases Nat.lt_or_ge (m * s / Z) j with h | h
  · by_cases hc : m * s ≤ j * Y
    · exact out (.inr (by rw [← mul_div_assoc, div_le_iff₀ hY']; exact_mod_cast hc))
    · have hn : ¬ m * s ≤ (m * s / Z + 1) * Y := fun h' => hc (h'.trans (Nat.mul_le_mul_right _ h))
      obtain ⟨b1, b2⟩ := he.resolve_right hn
      have hj : j = m * s / Z + 1 := by
        by_contra hne
        exact hc (b1.trans (Nat.mul_le_mul_right _ (by omega)))
      have y2 : y = 2 := by
        by_contra hne
        exact hn (hst (by omega))
      rw [h2s y2]
      have l1 : (m : ℝ) * (s / Z) ≤ j := by
        rw [← mul_div_assoc, div_le_iff₀ hZ', hj]
        exact_mod_cast ((Nat.div_lt_iff_lt_mul hZ).mp (Nat.lt_succ_self (m * s / Z))).le
      refine (Match2769.peak_slack (m := (m : ℝ)) j (by positivity) a1 a2 l1 ?_).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
      rw [← hj] at b2
      have b3 : ((((Z : ℚ) / Y - 1) * ((j : ℚ) - (m * s : Nat) / (Z : ℚ)) : ℚ) : ℝ) ≤ ((1 / 501 : ℚ) : ℝ) := by exact_mod_cast b2
      push_cast at b3
      have e1 : (s : ℝ) / Y / (s / Z) = Z / Y := by field_simp
      rw [e1, ← mul_div_assoc]; exact b3
  · exact out (.inl (by rw [← mul_div_assoc, le_div_iff₀ hZ']; exact_mod_cast (Nat.mul_le_mul_right _ h).trans (Nat.div_mul_le_self _ _)))

/-- Binomial mass against bounds `A`, `B` at the two ends. -/
theorem load_at (hc : d.Checked) {k y j V : Nat} (hk : k < 3) (hy : y < 3) (hj : j ≤ 128) (h1 : Sheet.Y y ≤ V) (h2 : V ≤ Sheet.Z) {A B : ℝ}
    (p0 : (d.len : ℝ) ^ j / (j.factorial : ℝ) * (((Sheet.slot k : ℝ) / Sheet.Z) ^ j *
      Real.exp (-(((d.len - 128 : Nat) : ℝ) * ((Sheet.slot k : ℝ) / Sheet.Z)))) ≤ A)
    (p1 : (d.len : ℝ) ^ j / (j.factorial : ℝ) * (((Sheet.slot k : ℝ) / Sheet.Y y) ^ j *
      Real.exp (-(((d.len - 128 : Nat) : ℝ) * ((Sheet.slot k : ℝ) / Sheet.Y y)))) ≤ B) :
    (d.len.choose j : ℝ) * ((Sheet.slot k : ℝ) / V) ^ j * (1 - (Sheet.slot k : ℝ) / V) ^ (d.len - j) ≤ (slk y : ℝ) * max A B := by
  obtain ⟨hY, -, h36⟩ := Y_facts y hy
  have hV : (0 : ℝ) < V := by exact_mod_cast hY.trans_le h1
  have hp1 : (Sheet.slot k : ℝ) / V ≤ 1 := by
    rw [div_le_one hV]; exact_mod_cast (slot_facts k hk).2.trans (h36.le.trans h1)
  have h1s : (0 : ℝ) ≤ (slk y : ℝ) := by exact_mod_cast zero_le_one.trans (slk_one y)
  refine (binom_le (by positivity) hp1 hj (show 128 ≤ d.len from le_trans (by decide : 128 ≤ S2795.LIFETIME) (Nat.le_add_right _ _))).trans ((mul_le_mul_of_nonneg_left (peak_at hc hk hy h1 h2) (by positivity)).trans ?_)
  rw [mul_left_comm, mul_max_of_nonneg _ _ (by positivity)]
  exact mul_le_mul_of_nonneg_left (max_le_max p0 p1) h1s

def rate (d : Input) (y k j : ℕ) : ℚ :=
  slk y * max (d.endpoint 0 k j) (d.endpoint y k j)

theorem rate_nn (d : Input) (y k j : ℕ) : 0 ≤ d.rate y k j :=
  mul_nonneg (zero_le_one.trans (slk_one y)) (le_max_of_le_left (by unfold endpoint; positivity))

theorem rate_weak (d : Input) (k j : ℕ) : d.rate 2 k j = d.weight k j := rfl

theorem rate_le (hc : d.Checked) {k j V : Nat} (hk : k < 3) (hy : y < 3)
    (hj : j ≤ 128) (h1 : Sheet.Y y ≤ V) (h2 : V ≤ Sheet.Z) :
    (d.len.choose j : ℝ) * ((Sheet.slot k : ℝ) / V) ^ j * (1 - (Sheet.slot k : ℝ) / V) ^ (d.len - j) ≤
      ((d.rate y k j : ℚ) : ℝ) := by
  have p0 := endpoint_le hc (j := j) hk (by decide : 0 < 3) (Y_facts 0 (by decide)).1
  have p1 := endpoint_le hc (j := j) hk hy (Y_facts y hy).1
  unfold rate
  rw [Rat.cast_mul,Rat.cast_max]
  exact load_at hc hk hy hj h1 h2 p0 p1

theorem rate_enn (hc : d.Checked) (hy : y < 3) {k j V : Nat} (hk : k < 3) (hj : j ≤ 128) (h1 : Sheet.Y y ≤ V) (h2 : V ≤ Sheet.Z) {r o : ℝ≥0∞}
    (hr' : r = ENNReal.ofReal ((Sheet.slot k : ℝ) / V) ∨ r = 0) (hro : r + o = 1) (h0 : 0 < j) :
    (d.len.choose j : ℝ≥0∞) * r ^ j * o ^ (d.len - j) ≤ ofQ (d.rate y k j) := by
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
    exact ENNReal.ofReal_le_ofReal (rate_le hc hk hy hj h1 h2)
  · rw [h, zero_pow (by omega), mul_zero, zero_mul]; exact zero_le

def ticket (d : Input) (y k K : ℕ) (B : ℕ → ℚ) : ℚ :=
  ∑ i ∈ Finset.range K, d.rate y k (i+1) * B (i+1)

theorem ticket_nn {k K : ℕ} {B : ℕ → ℚ} (h : ∀ i < K, 0 ≤ B (i+1)) :
    0 ≤ d.ticket y k K B :=
  Finset.sum_nonneg fun i hi => mul_nonneg (rate_nn _ _ _ _) (h i (Finset.mem_range.mp hi))

theorem loads (hc : d.Checked) (hP : ReferenceKey S P) (hy : y < 3)
    (hS : Sheet.Y y ≤ wgt S) (p : HTPos) (h : List Choice → ℚ)
    (h0 : ∀ l, 0 ≤ h l) (hn : h [] = 0)
    {K : Nat} (hK : K ≤ 128) (hz : ∀ l, K < l.length → h l = 0) (B : Nat → ℚ)
    (hB : ∀ i < K, umean (Fin (i + 1) → Choice) (fun H => h (List.ofFn H)) ≤ B (i + 1)) :
    expectedValue (tape P d.w.cap) (fun t => ofQ (h (chs p t))) ≤ ofQ (d.ticket y p.sh K B) := by
  have L := law hP ((Y_facts y hy).1.trans_le hS)
  have hb0 : ∀ i < K, 0 ≤ B (i + 1) := fun i hi => (umean_nonneg fun H => h0 _).trans (hB i hi)
  have hr := L.add_oth p
  refine (L.le_loads p d.len K (fun l => ofQ (h l)) (by rw [hn, qzero]) (fun l hl => by rw [hz l hl, qzero])
    (fun j => ofQ (d.rate y p.sh j)) fun i hi =>
    rate_enn hc hy (sh_lt p) (by omega) hS (wgt_le S) (rr_cases S p) hr (Nat.succ_pos i)).trans ?_
  unfold ticket
  rw [qsum _ _ fun i hi => mul_nonneg (rate_nn _ _ _ _) (hb0 i (Finset.mem_range.mp hi))]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [mL_ofQ _ _ h0, ← qmul (rate_nn _ _ _ _)]
  exact qmono (mul_le_mul_of_nonneg_left (hB i (Finset.mem_range.mp hi)) (rate_nn _ _ _ _))

/-- Loads above 128. -/
theorem ev_last (d : Input) (hP : ReferenceKey S P) (hy : y < 3) (hS : Sheet.Y y ≤ wgt S) (p : HTPos) :
    expectedValue (tape P d.w.cap) (fun t => if 129 ≤ (chs p t).length then (1 : ℝ≥0∞) else 0) ≤ ofQ (d.tail y) := by
  have L := law hP ((Y_facts y hy).1.trans_le hS)
  refine (L.ge_load p d.len 129).trans ?_
  have hY : (0 : ℚ) < Sheet.Y y := by exact_mod_cast (Y_facts y hy).1
  have h36 : Sheet.slot p.sh ≤ 36 := (by decide : ∀ k < 3, Sheet.slot k ≤ 36) _ (sh_lt p)
  have hc : ((d.len.choose 129 : Nat) : ℚ) ≤ (d.len : ℚ) ^ 129 / (Nat.factorial 129 : Nat) := Nat.choose_le_pow_div 129 d.len
  have hr : rr S p ≤ ofQ (36 / Sheet.Y y) := (rr_le hy hS p).trans (qmono (div_le_div_of_nonneg_right (by exact_mod_cast h36) hY.le))
  have hp : ∀ (n : Nat) (a : ℚ), 0 ≤ a → ofQ (a ^ n) = ofQ a ^ n := fun n a ha => by
    unfold ofQ; rw [Rat.cast_pow, ENNReal.ofReal_pow (by exact_mod_cast ha)]
  calc _ ≤ ofQ ((d.len : ℚ) ^ 129 / (Nat.factorial 129 : Nat)) * ofQ (36 / Sheet.Y y) ^ 129 :=
        mul_le_mul' ((qnat _).symm.le.trans (qmono hc)) (pow_le_pow_left' hr _)
    _ = ofQ (d.tail y) := by
        rw [← hp _ _ (by positivity), ← qmul (by positivity)]
        unfold tail
        generalize d.len = n
        generalize Nat.factorial 129 = f
        generalize Sheet.Y y = Y
        generalize 129 = e
        congr 1
        rw [div_pow, div_mul_div_comm]; push_cast; rw [mul_pow]
/-- **First moment** over all positions. -/
theorem ev_all (d : Input) (hy : y < 3) (hS : Sheet.Y y ≤ wgt S) (f : HTPos → List GoodDigest → ℝ≥0∞) (X : Nat → ℚ) (hX : ∀ k < 3, 0 ≤ X k)
    (h : ∀ p, expectedValue (tape P d.w.cap) (f p) ≤ ofQ (X p.sh)) :
    expectedValue (tape P d.w.cap) (fun t => ∑ p, rr S p * f p t) ≤ ofQ (Sheet.s3 fun k => Sheet.sh y k * X k) := by
  rw [ev_sum]; simp only [ev_mul]
  refine (Finset.sum_le_sum fun p _ => mul_le_mul' le_rfl (h p)).trans ((sum_class hy hS fun k => ofQ (X k)).trans (le_of_eq ?_))
  rw [← s3_eq, qsum _ _ fun k hk => mul_nonneg (sh_nonneg y k) (hX k (Finset.mem_range.mp hk))]
  exact Finset.sum_congr rfl fun k _ => (qmul (sh_nonneg y k) _).symm

/-- **Diagonal** of the second moment over all positions. -/
theorem ev_diag (d : Input) (hy : y < 3) (hS : Sheet.Y y ≤ wgt S) (f : HTPos → List GoodDigest → ℝ≥0∞) (X : Nat → ℚ) (hX : ∀ k < 3, 0 ≤ X k)
    (h : ∀ p, expectedValue (tape P d.w.cap) (f p) ≤ ofQ (X p.sh)) :
    ∑ p, rr S p ^ 2 * expectedValue (tape P d.w.cap) (f p) ≤ ofQ (Sheet.s3 fun k => Sheet.sh y k * (Sheet.slot k / Sheet.Y y * X k)) := by
  have e : ∀ p, rr S p ^ 2 * expectedValue (tape P d.w.cap) (f p) ≤ rr S p * ofQ (Sheet.slot p.sh / Sheet.Y y * X p.sh) := fun p => by
    rw [sq, mul_assoc, qmul (by positivity)]
    exact mul_le_mul' le_rfl (mul_le_mul' (rr_le hy hS p) (h p))
  refine (Finset.sum_le_sum fun p _ => e p).trans ((sum_class hy hS fun k => ofQ (Sheet.slot k / Sheet.Y y * X k)).trans (le_of_eq ?_))
  rw [← s3_eq, qsum _ _ fun k hk => mul_nonneg (sh_nonneg y k) (mul_nonneg (by positivity) (hX k (Finset.mem_range.mp hk)))]
  exact Finset.sum_congr rfl fun k _ => (qmul (sh_nonneg y k) _).symm

noncomputable def overflow (S : Finset HTPos) (t : List GoodDigest) : ℝ≥0∞ :=
  ∑ p, rr S p * if 129 ≤ (chs p t).length then 1 else 0

theorem ev_overflow (d : Input) (hP : ReferenceKey S P) (hy : y < 3)
    (hS : Sheet.Y y ≤ wgt S) :
    expectedValue (tape P d.w.cap) (overflow S) ≤ ofQ (d.tail y) := by
  unfold overflow
  rw [ev_sum]; simp only [ev_mul]
  refine (Finset.sum_le_sum fun p _ => mul_le_mul' le_rfl (ev_last d hP hy hS p)).trans (le_of_eq ?_)
  rw [← Finset.sum_mul,rr_sum ((Y_facts y hy).1.trans_le hS),one_mul]

end ShrincsGolfCandidate.J9.Stride91.Price.Input

namespace ShrincsGolfCandidate.J9.Stride91.Routes
open CodeW (Choice owner opened child roundL umean umean_add umean_mono umean_mul_right
  umean_nonneg umean_congr avgSig umean_le_one_of_ind)
open CodeW.Route
open CodeW.Cen CodeW.Cross

open scoped Classical
noncomputable section

variable {U : ℕ} {l : List Choice}

def total (U : ℕ) (H : Set Choice) : ℚ := umean Choice fun t => if covered U H t then 1 else 0

theorem direct_nn (U : ℕ) (H : Set Choice) : 0 ≤ covDir U H :=
  umean_nonneg fun _ => by split_ifs <;> norm_num

theorem gap_nn (U : ℕ) (H : Set Choice) : 0 ≤ gap U H :=
  umean_nonneg fun _ => by split_ifs <;> norm_num

theorem total_eq (U : ℕ) (H : Set Choice) : total U H = covDir U H + gap U H := by
  unfold total covDir gap
  rw [← umean_add]
  refine umean_congr fun t => ?_
  by_cases h : coveredD U H t
  · simp [h, covered_of_direct h]
  · by_cases h' : covered U H t <;> simp [h, h']

theorem total_nn (U : ℕ) (H : Set Choice) : 0 ≤ total U H := by
  rw [total_eq]; exact add_nonneg (direct_nn _ _) (gap_nn _ _)

theorem total_one (U : ℕ) (H : Set Choice) : total U H ≤ 1 := umean_le_one_of_ind _

theorem total_nil (U : ℕ) : total U (lst []) = 0 := by
  rw [show lst [] = ∅ by ext; simp]
  simp only [total, if_neg not_covered_empty]
  exact CodeW.umean_const _ _

theorem parts_nil (U : ℕ) : covDir U (lst []) = 0 ∧ gap U (lst []) = 0 := by
  have e := total_nil U
  rw [total_eq] at e
  exact ⟨le_antisymm ((le_add_of_nonneg_right (gap_nn _ _)).trans_eq e) (direct_nn _ _),
    le_antisymm ((le_add_of_nonneg_left (direct_nn _ _)).trans_eq e) (gap_nn _ _)⟩

/-! Each test of a digit requires an opened owner. The geometric bounds
therefore apply whichever book supplied that digit. -/
theorem use_direct {U : Nat} {l : List Choice} {t : Choice} (c : coveredD U {c | c ∈ l} t) {r : Nat} (h1 : 2 ≤ r) (h2 : r < 14) : owner U t r ∈ use U l r := by
  by_cases ho : opened U {c | c ∈ l} r (owner U t r)
  · exact Finset.mem_union_left _ (mem_opn.mpr ho)
  refine Finset.mem_union_right _ (mem_ful.mpr ⟨?_, fun x hx => mem_opn.mpr ?_⟩)
  · obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    exact owner_lt U t (by omega)
  have hL : roundL r = 3 := by unfold roundL; rw [if_neg (by omega), if_pos h2]
  obtain ⟨ca, cb⟩ := c.1 r h2
  have hch : ∀ z, child r (owner U t r) z = (owner U t r * 8 + z) % 512 := fun z => by unfold child; rw [hL]; rfl
  rw [← hch]
  by_cases hxa : x = t.leaf r
  · rw [hxa, ← owner_succ U t (by omega)]; exact cb.resolve_left ho
  · obtain ⟨d, hd, e1, e2⟩ := levels (t.leaf r) ((choice_lt t).2.2.2.1 r h1 h2) x hx hxa
    unfold coveredAt at ca
    rw [hL] at ca
    rcases ca d hd with ⟨h, hh, e, -⟩ | a
    · exact absurd ⟨h, hh, e⟩ ho
    · exact a x hx e1 e2
theorem use_total {t : Choice} (c : covered U {c | c ∈ l} t) {r : Nat} (h1 : 2 ≤ r) (h2 : r < 14) : owner U t r ∈ usT U l r := by
  by_cases ho : opened U {c | c ∈ l} r (owner U t r)
  · exact Finset.mem_union_left _ (mem_opn.mpr ho)
  have hlt : owner U t r < 512 := by
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    exact owner_lt U t (by omega)
  have hL : roundL r = 3 := CodeW.Fire.roundL_mid h1 h2
  have hl := (choice_lt t).2.2.2.1 r h1 h2
  refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by decide)), t.leaf r, hl, fun x hx hxa => ?_⟩⟩)
  obtain ⟨d, hd, e1, e2⟩ := levels (t.leaf r) hl x hx hxa
  have ca := c.1 r h2
  unfold coveredAt at ca
  rw [hL] at ca
  rcases ca d hd with ⟨h, hh, e, -⟩ | a
  · exact absurd ⟨h, hh, e⟩ ho
  · have := a x hx e1 e2
    rwa [show child r (owner U t r) x = 8 * (owner U t r % 64) + x by unfold child; rw [hL]; omega] at this

theorem use_last {t : Choice} (c : covered U {c | c ∈ l} t) : owner U t 14 ∈ opn U l 14 := by
  obtain ⟨h, hh, e, -⟩ := c.2 0 (by decide)
  exact mem_opn.mpr ⟨h, hh, e⟩
/-- **True coverage without four full groups.** -/
theorem total_le {m : Nat} (hU : 2 * m = U) (hF : ¬ CodeW.Fire.F4 U {c | c ∈ l}) : total U {c | c ∈ l} ≤ cT l.length := by
  refine five_le hU (fun r => if r = 14 then opn U l 14 else usT U l r) _ (fun r hr => ?_) (opn_card U l 14) fun t c r hr => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [if_neg (by omega)]; exact usT_card hF (by omega) (by omega)
  · split_ifs with h
    · rw [h]; exact use_last c
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      exact use_total c (by omega) (by omega)

/-- **True coverage in every case.** -/
theorem total_last {m : Nat} (hU : 2 * m = U) (l : List Choice) : total U {c | c ∈ l} ≤ (l.length : ℚ) / 512 := by
  refine (five_le (A := 512) hU (fun r => if r = 14 then opn U l 14 else Finset.range 512) _ (fun r hr => ?_) (opn_card U l 14) fun t c r hr => ?_).trans (le_of_eq ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [if_neg (by omega), Finset.card_range]
  · split_ifs with h
    · rw [h]; exact use_last c
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      exact Finset.mem_range.mpr (owner_lt U t (by omega))
  · push_cast; ring

theorem even_own : ∀ k < 3, 2 * (CodeW.Sheet.own k / 2) = CodeW.Sheet.own k := by decide

theorem direct_fr {k : ℕ} (hk : k < 3) (l : List Choice) :
    covDir (CodeW.Sheet.own k) (lst l) ≤ S2795.Sheet.fr l.length / 2 ^ 45 := by
  unfold S2795.Sheet.fr
  rw [Nat.cast_min, ← min_div_div_right (by positivity)]
  refine le_min ?_ ?_
  · rw [Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]
    exact umean_le_one_of_ind _
  · let U := CodeW.Sheet.own k
    refine five_le (even_own _ hk) (fun r => if r = 14 then opn U l 14 else use U l r)
      (coveredD U (lst l)) (fun r hr => ?_) (opn_card U l 14) fun t c r hr => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rw [if_neg (by omega)]; exact use_card _ _ _
    · split_ifs with h
      · rw [h]; exact use_last (covered_of_direct c)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        exact use_direct c (by omega) (by omega)

def mixed (U : ℕ) (l : List Choice) : ℚ :=
  gap U (lst l) * (2 * covDir U (lst l) + gap U (lst l))

theorem mixed_nn (U : ℕ) (l : List Choice) : 0 ≤ mixed U l :=
  mul_nonneg (gap_nn _ _) (add_nonneg (mul_nonneg zero_le_two (direct_nn _ _)) (gap_nn _ _))

theorem mixed_nil (U : ℕ) : mixed U [] = 0 := by rw [mixed, (parts_nil U).2, zero_mul]

theorem total_sq {k : ℕ} (hk : k < 3) (l : List Choice) :
    let U := CodeW.Sheet.own k
    total U (lst l) ^ 2 ≤ covDir U (lst l) * (S2795.Sheet.fr l.length / 2 ^ 45) + mixed U l := by
  dsimp only
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (direct_fr hk l) (direct_nn _ _)) le_rfl)
  rw [total_eq, mixed]
  exact le_of_eq (by ring)

theorem mixed_pt {k : ℕ} (hk : k < 3) (l : List Choice) :
    let U := CodeW.Sheet.own k
    mixed U l ≤ gap U (lst l) * (2 * cT l.length) +
      (if CodeW.Fire.F4 U (lst l) then 1 else 0) * ((l.length : ℚ) / 512) ^ 2 := by
  let U := CodeW.Sheet.own k
  have a := direct_nn U (lst l)
  have b := gap_nn U (lst l)
  have t := total_eq U (lst l)
  change mixed U l ≤ gap U (lst l) * _ + (if CodeW.Fire.F4 U (lst l) then 1 else 0) * _
  unfold mixed
  split_ifs with hf
  · have h := pow_le_pow_left₀ (total_nn _ _) (total_last (even_own _ hk) l) 2
    have e := mul_nonneg b (mul_nonneg zero_le_two (cT_nonneg l.length))
    rw [t] at h
    nlinarith
  · rw [zero_mul, add_zero]
    have h := total_le (even_own _ hk) hf
    rw [t] at h
    exact mul_le_mul_of_nonneg_left (by linarith) b

/-- A single grid for every cap. Only the fire sum at M uses the extra factor. -/
def GapGrid : Prop :=
  ∀ k < 3, ∀ q, 1 ≤ q → q ≤ 128 →
    avgSig q (gap (CodeW.Sheet.own k)) ≤ Match2769.gB k q * (if q = 28 then 3/5 else 1)

theorem GapGrid.atWindow (g : GapGrid) (d : Price.Input) {k q : ℕ}
    (hk : k < 3) (h1 : 1 ≤ q) (h2 : q ≤ 128) :
    avgSig q (gap (CodeW.Sheet.own k)) ≤ d.gap k q ∧ d.gap k q ≤ Match2769.gB k q := by
  have z : 0 ≤ Match2769.gB k q := by unfold Match2769.gB; split <;> positivity
  have f := g k hk q h1 h2
  unfold Price.Input.gap
  split_ifs at * <;> constructor <;> first | linarith | tauto

theorem mixed_mean (g : GapGrid) (d : Price.Input) {k q : ℕ} (hk : k < 3) (h1 : 1 ≤ q)
    (h2 : q ≤ 128) :
    umean (Fin q → Choice) (fun H => mixed (CodeW.Sheet.own k) (List.ofFn H)) ≤ Match2769.xB k q := by
  have a := g.atWindow d hk h1 h2
  have f := CodeW.Fire.f4_le (4+k) q
  rw [CodeW.Fire.pb_eq, ← (by decide : ∀ i < 3, CodeW.Sheet.own i = 2 ^ (4+i)) k hk] at f
  refine (umean_mono fun H => mixed_pt hk (List.ofFn H)).trans ?_
  simp only [List.length_ofFn, lst_ofFn]
  rw [umean_add, umean_mul_right, umean_mul_right]
  refine add_le_add (mul_le_mul_of_nonneg_right (a.1.trans a.2) (mul_nonneg zero_le_two (cT_nonneg q)))
    (mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) f) (by positivity))
  exact umean_congr fun H => by split_ifs <;> rfl

end
end ShrincsGolfCandidate.J9.Stride91.Routes

namespace ShrincsGolfCandidate.J9.Stride91.Price.Input
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769 KeyW KeyW.Cen Routes
open S54 (ReferenceKey)
open CodeW (Choice umean umean_nonneg umean_mono umean_mul_right)
open CodeW.Route (covDir)
open CodeW.Security (ofQ)
open scoped ENNReal
noncomputable section

variable {d : Input} {S : Finset HTPos} {P : J4.Params} {y K : ℕ}
abbrev Rates := ℕ → ℕ → ℚ
abbrev CostFn := ℕ → List Choice → ℚ

def sumCost (S : Finset HTPos) (f : CostFn) (t : List GoodDigest) : ℝ≥0∞ :=
  ∑ p, rr S p * ofQ (f p.sh (chs p t))

def diagCost (d : Input) (S : Finset HTPos) (P : J4.Params) (f : CostFn) : ℝ≥0∞ :=
  ∑ p, rr S p ^ 2 * expectedValue (tape P d.w.cap) (fun t => ofQ (f p.sh (chs p t)))

def first (d : Input) (y K : ℕ) (B : Rates) :=
  Sheet.s3 fun k => Sheet.sh y k * d.ticket y k K (B k)

def diag (d : Input) (y K : ℕ) (B : Rates) :=
  Sheet.s3 fun k => Sheet.sh y k * (Sheet.slot k / Sheet.Y y * d.ticket y k K (B k))

structure Local (K : ℕ) (f : CostFn) (B : Rates) : Prop where
  nn : ∀ k < 3, ∀ l, 0 ≤ f k l
  nil : ∀ k < 3, f k [] = 0
  cut : ∀ k < 3, ∀ l, K < l.length → f k l = 0
  bound : ∀ k < 3, ∀ i < K, umean (Fin (i+1) → Choice) (fun H => f k (List.ofFn H)) ≤ B k (i+1)

variable {f : CostFn} {B : Rates}

theorem Local.nnB (h : Local K f B) {k : ℕ} (hk : k < 3) (i : ℕ) (hi : i < K) : 0 ≤ B k (i+1) :=
  (umean_nonneg fun _ => h.nn k hk _).trans (h.bound k hk i hi)

theorem Local.first_nn (h : Local K f B) (d : Input) (y : ℕ) : 0 ≤ d.first y K B := by
  unfold first
  rw [← s3_eq]
  exact Finset.sum_nonneg fun k hk => mul_nonneg (sh_nonneg _ _) (ticket_nn (h.nnB (Finset.mem_range.mp hk)))

theorem Local.diag_nn (h : Local K f B) (d : Input) (y : ℕ) : 0 ≤ d.diag y K B := by
  unfold diag
  rw [← s3_eq]
  exact Finset.sum_nonneg fun k hk => mul_nonneg (sh_nonneg _ _)
    (mul_nonneg (by positivity) (ticket_nn (h.nnB (Finset.mem_range.mp hk))))

theorem Local.ev (h : Local K f B) (hc : d.Checked) (hP : ReferenceKey S P)
    (hy : y < 3) (hS : Sheet.Y y ≤ wgt S) (hK : K ≤ 128) :
    expectedValue (tape P d.w.cap) (sumCost S f) ≤ ofQ (d.first y K B) :=
  d.ev_all hy hS _ _ (fun _ hk => ticket_nn (h.nnB hk)) fun p =>
    loads hc hP hy hS p _ (h.nn _ (sh_lt p)) (h.nil _ (sh_lt p)) hK (h.cut _ (sh_lt p))
      _ (h.bound _ (sh_lt p))

theorem Local.ev_diag (h : Local K f B) (hc : d.Checked) (hP : ReferenceKey S P)
    (hy : y < 3) (hS : Sheet.Y y ≤ wgt S) (hK : K ≤ 128) :
    d.diagCost S P f ≤ ofQ (d.diag y K B) :=
  d.ev_diag hy hS _ _ (fun _ hk => ticket_nn (h.nnB hk)) fun p =>
    loads hc hP hy hS p _ (h.nn _ (sh_lt p)) (h.nil _ (sh_lt p)) hK (h.cut _ (sh_lt p))
      _ (h.bound _ (sh_lt p))

def lost (k : ℕ) (l : List Choice) : ℚ :=
  if l.length ≤ 128 then Routes.gap (Sheet.own k) (lst l) else 0

def extra (k : ℕ) (l : List Choice) : ℚ :=
  if l.length ≤ 128 then mixed (Sheet.own k) l else 0

theorem lost_local (g : GapGrid) (d : Input) : Local 128 lost d.gap := by
  refine ⟨fun _ _ _ => ?_,fun k _ => ?_,fun _ _ _ hl => if_neg (not_le.mpr hl),fun k hk i hi => ?_⟩
  · unfold lost; split; exact gap_nn _ _; exact le_rfl
  · exact (if_pos (by decide : ([] : List Choice).length ≤ 128)).trans (parts_nil _).2
  · simp only [lost, List.length_ofFn, if_pos (show i + 1 ≤ 128 by omega), lst_ofFn]
    exact (g.atWindow d hk (by omega) (by omega)).1

theorem extra_local (g : GapGrid) (d : Input) : Local 128 extra Match2769.xB := by
  refine ⟨fun _ _ _ => ?_,fun k _ => ?_,fun _ _ _ hl => if_neg (not_le.mpr hl),fun k hk i hi => ?_⟩
  · unfold extra; split; exact mixed_nn _ _; exact le_rfl
  · exact (if_pos (by decide : ([] : List Choice).length ≤ 128)).trans (mixed_nil _)
  · simp only [extra,List.length_ofFn,if_pos (show i + 1 ≤ 128 by omega)]
    exact mixed_mean g d hk (by omega) (by omega)

theorem fireK_eq (d : Input) (k : ℕ) : d.fireK k = d.ticket 2 k 128 (d.gap k) := by
  unfold fireK
  rw [CodeW.Fire.foldl_sum]
  rfl

theorem crossK_eq (d : Input) (k : ℕ) : d.crossK k = d.ticket 2 k 128 (Match2769.xB k) := by
  unfold crossK
  rw [CodeW.Fire.foldl_sum]
  rfl

theorem acc_pos : 0 < Sheet.acc := by decide +kernel

theorem fire_bound (hc : d.Checked) :
    d.first 2 128 d.gap + d.tail 2 ≤ d.fire / Sheet.acc := by
  rw [le_div_iff₀' acc_pos]
  simpa only [first,fireK_eq] using hc.fire_ok

theorem cross_bound (hc : d.Checked) :
    d.diag 2 128 Match2769.xB ≤ d.cross := by
  simpa only [diag,crossK_eq] using hc.cross_ok

theorem cross_sum (hc : d.Checked) (g : GapGrid) (hP : ReferenceKey S P)
    (hw : Sheet.Zw ≤ wgt S) : d.diagCost S P extra ≤ ofQ d.cross :=
  ((extra_local g d).ev_diag hc hP (by decide : 2 < 3) hw le_rfl).trans (qmono (cross_bound hc))

theorem fire_sum (hc : d.Checked) (g : GapGrid) (hP : ReferenceKey S P)
    (hw : Sheet.Zw ≤ wgt S) :
    expectedValue (tape P d.w.cap) (indirect S) ≤ ofQ (d.fire / Sheet.acc) := by
  have a := lost_local g d
  refine le_trans ?_ (qmono (fire_bound hc))
  rw [qadd (a.first_nn _ _) (by unfold tail; positivity)]
  refine le_trans ?_ (add_le_add (a.ev hc hP (by decide : 2 < 3) hw le_rfl)
    (d.ev_overflow hP (by decide : 2 < 3) hw))
  rw [← expectedValue_add]
  refine expectedValue_mono _ fun t => ?_
  unfold indirect mass sumCost overflow
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [← mul_add,← own_sh]
  refine mul_le_mul' le_rfl ?_
  generalize chs p t = l
  unfold lost
  split_ifs with h h
  · exact le_self_add
  · exact le_self_add
  · have a := total_one (Sheet.own p.sh) (lst l)
    rw [total_eq] at a
    exact ((qmono ((le_add_of_nonneg_left (direct_nn _ _)).trans a)).trans_eq qone).trans le_add_self
  · omega

/-- For computations an upper table can be replaced by any certified
majorant, without repeating the probabilistic argument. -/
def MeanGrid (B : Rates) : Prop :=
  ∀ k < 3, ∀ q, 1 ≤ q → q ≤ 128 →
    CodeW.avgSig q (covDir (Sheet.own k)) ≤ B k q

theorem of_table {upper : ℕ → ℕ → ℕ} (ht : CodeW.TableFacts upper)
    (h : ∀ k < 3, ∀ q, 1 ≤ q → q ≤ 128 → Pair54.Loss.units 200 (CodeW.meanNum upper k q) ≤ B k q) :
    MeanGrid B := by
  intro k hk q hq hq'
  have a := (CodeW.Route.mean_le ht hk hq').trans (h k hk q hq hq')
  simp only [lst_ofFn] at a
  exact a

def body (a k : ℕ) (l : List Choice) : ℚ :=
  if a < l.length ∧ l.length ≤ 128 then covDir (Sheet.own k) (lst l) else 0

def fromLoad (a : ℕ) (B : Rates) (k q : ℕ) : ℚ := if a < q then B k q else 0

theorem body_local (m : MeanGrid B) (a : ℕ) : Local 128 (body a) (fromLoad a B) := by
  refine ⟨fun _ _ _ => ?_,fun _ _ => if_neg (by simp),fun _ _ _ hl => if_neg (by omega),fun k hk i hi => ?_⟩
  · unfold body; split; exact direct_nn _ _; exact le_rfl
  · simp only [body,List.length_ofFn,lst_ofFn, show i+1 ≤ 128 by omega,and_true,fromLoad]
    by_cases h : a < i+1
    · simp only [if_pos h]; exact m k hk _ (by omega) (by omega)
    · simp only [if_neg h]; exact (CodeW.umean_const _ _).le

def slope (q : ℕ) : ℚ := Sheet.fr q / 2^45
def sqRate (B : Rates) (k q : ℕ) := B k q * slope q
def diagonal (k : ℕ) (l : List Choice) := body 0 k l * slope l.length

theorem diagonal_local (m : MeanGrid B) : Local 128 diagonal (sqRate B) := by
  have b := body_local m 0
  refine ⟨fun k hk l => mul_nonneg (b.nn k hk l) (by unfold slope; positivity),
    fun k hk => by rw [diagonal,b.nil k hk,zero_mul],
    fun k hk l hl => by rw [diagonal,b.cut k hk l hl,zero_mul],fun k hk i hi => ?_⟩
  simp only [diagonal,List.length_ofFn]
  rw [umean_mul_right]
  have h := b.bound k hk i hi
  rw [fromLoad, if_pos (by omega)] at h
  exact mul_le_mul_of_nonneg_right h (by unfold slope; positivity)

def limited (k : ℕ) (l : List Choice) :=
  if l.length ≤ 128 then total (Sheet.own k) (lst l) else 0

theorem limited_nn (k : ℕ) (l : List Choice) : 0 ≤ limited k l := by
  unfold limited; split; exact total_nn _ _; exact le_rfl

theorem body_zero (k : ℕ) (l : List Choice) (hl : l.length ≤ 128) :
    body 0 k l = covDir (Sheet.own k) (lst l) := by
  cases l with
  | nil => simp [body,(parts_nil (Sheet.own k)).1]
  | cons => exact if_pos ⟨by simp,hl⟩

theorem limited_sq {k : ℕ} (hk : k < 3) (l : List Choice) :
    limited k l ^ 2 ≤ diagonal k l + extra k l := by
  unfold limited diagonal extra
  split_ifs with h
  · rw [body_zero _ _ h]; exact total_sq hk l
  · simp [body,h]

theorem limited_mean (hc : d.Checked) (g : GapGrid) (m : MeanGrid B)
    (hP : ReferenceKey S P) (hy : y < 3) (hS : Sheet.Y y ≤ wgt S) (hw : Sheet.Zw ≤ wgt S) :
    expectedValue (tape P d.w.cap) (sumCost S limited) ≤
      ofQ (d.first y 128 (fromLoad 0 B) + d.fire / Sheet.acc) := by
  have b := body_local m 0
  rw [qadd (b.first_nn _ _) (div_nonneg (by unfold fire; positivity) acc_pos.le)]
  refine le_trans ?_ (add_le_add (b.ev hc hP hy hS le_rfl) (fire_sum hc g hP hw))
  rw [← expectedValue_add]
  refine expectedValue_mono _ fun t => ?_
  unfold sumCost indirect mass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [← mul_add,← own_sh]
  refine mul_le_mul' le_rfl ?_
  generalize chs p t = l
  unfold limited
  split_ifs with h
  · rw [total_eq,body_zero _ _ h,qadd (direct_nn _ _) (gap_nn _ _)]; exact le_rfl
  · rw [qzero]; exact zero_le

theorem split_total (S : Finset HTPos) (t : List GoodDigest) :
    direct S t + indirect S t ≤ sumCost S limited t + overflow S t := by
  unfold direct indirect mass sumCost overflow
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [← mul_add,← mul_add,← own_sh,← S2795.Security.ofQ_add (direct_nn _ _) (gap_nn _ _),← total_eq]
  refine mul_le_mul' le_rfl ?_
  generalize chs p t = l
  unfold limited
  by_cases h : l.length ≤ 128
  · rw [if_pos h]; exact le_self_add
  · rw [if_pos (show 129 ≤ l.length by omega)]
    exact ((qmono (total_one _ _)).trans_eq qone).trans le_add_self

theorem split_sq (hP : ReferenceKey S P) (hW : 0 < wgt S) (t : List GoodDigest) :
    (direct S t + indirect S t)^2 ≤ sumCost S limited t ^ 2 + (overflow S t + overflow S t) := by
  let A := sumCost S limited t
  let C := direct S t + indirect S t
  let T := overflow S t
  have c : C ≤ 1 := by
    unfold C
    rw [← cov_split hP hW]
    exact (expectedValue_mono _ fun _ => Bgs4.Ext2899.R97.ind_le_one _).trans_eq (ev_const _ 1)
  have a : A ≤ 1 := by
    rw [← rr_sum hW]
    refine Finset.sum_le_sum fun p _ => mul_le_of_le_one_right zero_le ?_
    rw [← qone]
    apply qmono
    unfold limited
    split; exact total_one _ _; exact zero_le_one
  have h := split_total S t
  calc C^2 = C*C := sq _
    _ ≤ (A+T)*C := mul_le_mul' h le_rfl
    _ = A*C + T*C := add_mul _ _ _
    _ ≤ A*(A+T) + T*1 := add_le_add (mul_le_mul' le_rfl h) (mul_le_mul' le_rfl c)
    _ = A^2 + (A*T+T) := by ring
    _ ≤ _ := add_le_add le_rfl (add_le_add (mul_le_of_le_one_left zero_le a) le_rfl)

theorem others (hc : d.Checked) {S : Finset HTPos} {y : Nat} (hy : y < 3) (hS : Sheet.Y y ≤ wgt S) (p : HTPos) : 1 ≤ gam * oth (rr S) p := by
  have h1 : rr S p + oth (rr S) p = 1 := by
    rw [← rr_sum ((Y_facts y hy).1.trans_le hS)]; exact Finset.add_sum_erase _ _ (Finset.mem_univ p)
  have hY : (0 : ℚ) < Sheet.Y y := by exact_mod_cast (Y_facts y hy).1
  have h36 : Sheet.slot p.sh ≤ 36 := (by decide : ∀ k < 3, Sheet.slot k ≤ 36) _ (sh_lt p)
  have h2 : gam * rr S p ≤ ofQ (1 / 10 ^ 9) := by
    refine (mul_le_mul' le_rfl ((rr_le hy hS p).trans (qmono (div_le_div_of_nonneg_right (c := (Sheet.Y y : ℚ)) (b := 36) (by exact_mod_cast h36) hY.le)))).trans ?_
    unfold gam; rw [← qmul (by norm_num)]
    exact qmono ((hc.strong 0 (by decide)).2.2 y hy).2.2
  have h3 : ofQ (1 / 10 ^ 9) + 1 ≤ ofQ (1 / 10 ^ 9) + gam * oth (rr S) p := by
    calc ofQ (1 / 10 ^ 9) + 1 = gam := by unfold gam; rw [qadd (by norm_num) (by norm_num), qone, add_comm]
      _ = gam * rr S p + gam * oth (rr S) p := by rw [← mul_add, h1, mul_one]
      _ ≤ _ := add_le_add h2 le_rfl
  exact (ENNReal.add_le_add_iff_left (qtop _)).mp h3

theorem inflation : (1 + 1 / 10 ^ 9 : ℚ) ^ (2 * 128) ≤ 1 + 1 / 10 ^ 6 := by decide +kernel

def bulk (d : Input) (y : ℕ) (B : Rates) := d.first y 128 (fromLoad 0 B) + d.fire / Sheet.acc

def secondCost (d : Input) (y : ℕ) (B : Rates) :=
  d.diag y 128 (sqRate B) + d.cross + (1 + 1 / 10^6) * (d.bulk y B)^2 + (d.tail y + d.tail y)

theorem bulk_nn (m : MeanGrid B) (d : Input) (y : ℕ) : 0 ≤ d.bulk y B :=
  add_nonneg ((body_local m 0).first_nn d y) (div_nonneg (by unfold fire; positivity) acc_pos.le)

theorem second (hc : d.Checked) (g : GapGrid) (m : MeanGrid B) (hy : y < 3)
    (hw : Sheet.Zw ≤ Sheet.Y y) {b : ℚ} (cost : d.secondCost y B ≤ b) :
    Second d.w.cap (Sheet.Y y) b := by
  intro S P hP hS
  have hW := (Y_facts y hy).1.trans_le hS
  have a := diagonal_local m
  have b0 := a.diag_nn d y
  have c0 : 0 ≤ d.cross := by unfold cross; positivity
  have t0 : 0 ≤ d.tail y := by unfold tail; positivity
  have v0 : 0 ≤ (1 + 1 / 10^6) * (d.bulk y B)^2 := by positivity
  have hs := hw.trans hS
  have m1 := limited_mean hc g m hP hy hS hs
  have m2 : expectedValue (tape P d.w.cap) (fun t => sumCost S limited t ^ 2) ≤
      ofQ (d.diag y 128 (sqRate B) + d.cross) + ofQ ((1 + 1 / 10^6) * (d.bulk y B)^2) := by
    refine ((law hP hW).second gam_one (others hc hy hS) d.len 128 (fun p l => ofQ (limited p.sh l))
      fun p l hl => by unfold limited; rw [if_neg (not_le.mpr hl),qzero]).trans (add_le_add ?_ ?_)
    · rw [qadd b0 c0]
      refine le_trans ?_ (add_le_add (a.ev_diag hc hP hy hS le_rfl) (cross_sum hc g hP hs))
      unfold diagCost
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [← mul_add,← expectedValue_add]
      refine mul_le_mul' le_rfl (expectedValue_mono _ fun t => ?_)
      rw [qpow (limited_nn _ _),← qadd (a.nn _ (sh_lt p) _) ((extra_local g d).nn _ (sh_lt p) _)]
      exact qmono (limited_sq (sh_lt p) _)
    · rw [qmul (by norm_num),← qpow (bulk_nn m _ _)]
      refine mul_le_mul' ?_ (pow_le_pow_left' m1 2)
      unfold gam; rw [qpow (by norm_num)]; exact qmono inflation
  have mt := ev_overflow d hP hy hS
  refine (expectedValue_mono _ (split_sq hP hW)).trans ?_
  rw [expectedValue_add,expectedValue_add]
  refine (add_le_add m2 (add_le_add mt mt)).trans (le_trans ?_ (qmono cost))
  rw [← qadd t0 t0,← qadd (add_nonneg b0 c0) v0,← qadd (add_nonneg (add_nonneg b0 c0) v0) (add_nonneg t0 t0)]
  exact le_rfl

theorem weak (hc : d.Checked) (g : GapGrid) (m : MeanGrid B) (e : d.w = rowO)
    (cost : Sheet.c + Sheet.acc * (d.bulk 2 B + d.tail 2) ≤ 3 * Sheet.c) : Weak := by
  intro S P hP hS
  rw [← e,← expectedValue_add]
  have h := expectedValue_mono (tape P d.w.cap) (split_total S)
  rw [expectedValue_add (tape P d.w.cap) (sumCost S limited) (overflow S)] at h
  have b := h.trans (add_le_add (limited_mean hc g m hP (by decide : 2 < 3) hS hS)
    (ev_overflow d hP (by decide : 2 < 3) hS))
  refine le_trans ?_ (qmono cost)
  have t0 : 0 ≤ d.tail 2 := by unfold tail; positivity
  rw [qadd (by decide +kernel : 0 ≤ Sheet.c) (mul_nonneg acc_pos.le (add_nonneg (bulk_nn m _ _) t0)),
      qmul acc_pos.le,qadd (bulk_nn m _ _) t0]
  exact add_le_add le_rfl (mul_le_mul' le_rfl b)

theorem ev_max_le_joint {α : Type} (mx : ProbComp α)
    {cR aR muR hR vR muHiR s : ℝ} (ha : 0 ≤ aR) (hh : 0 ≤ hR) (hlo : hR ≤ muR) (hloc : aR * muR < cR)
    (hv : 0 ≤ vR) (hhi : 0 ≤ muHiR) (hs : 0 ≤ s) (_hq : 2 * s + aR * hR ≤ 4 * (cR - aR * (muR - hR) + s))
    (f fLo fH fR : α → ℝ≥0∞)
    (hsplit : ∀ x, f x ≤ fLo x + (fH x + fR x))
    (hJ : expectedValue mx fLo + expectedValue mx fH ≤ ENNReal.ofReal muR)
    (hLo2 : expectedValue mx (fun x => fLo x ^ 2) ≤ expectedValue mx fLo ^ 2 + ENNReal.ofReal vR)
    (hH : expectedValue mx fH ≤ ENNReal.ofReal hR)
    (hHi : expectedValue mx fR ≤ ENNReal.ofReal muHiR) :
    expectedValue mx (fun x => max (ENNReal.ofReal cR) (ENNReal.ofReal aR * f x)) ≤
      ENNReal.ofReal (cR + (aR ^ 2 * vR + s ^ 2) / (4 * (cR - aR * (muR - hR) + s)) + aR * hR + aR * muHiR) := by
  obtain ⟨x, hx0, hxE⟩ : ∃ x : ℝ, 0 ≤ x ∧ expectedValue mx fH = ENNReal.ofReal x :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hH)).symm⟩
  rw [hxE] at hJ hH
  have hxh : x ≤ hR := (ENNReal.ofReal_le_ofReal_iff hh).mp hH
  have hm0 : 0 ≤ muR := hh.trans hlo
  have hxm : x ≤ muR := (ENNReal.ofReal_le_ofReal_iff hm0).mp (le_add_self.trans hJ)
  have hL1 : expectedValue mx fLo ≤ ENNReal.ofReal (muR - x) := by
    rw [ENNReal.ofReal_sub _ hx0]
    exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hJ
  have hax : 0 ≤ aR * x := mul_nonneg ha hx0
  have hau : 0 ≤ aR * (hR - x) := mul_nonneg ha (by linarith)
  have hamx : aR * (muR - x) ≤ aR * muR := mul_le_mul_of_nonneg_left (by linarith) ha
  have hamh : aR * (muR - hR) ≤ aR * muR := mul_le_mul_of_nonneg_left (by linarith) ha
  have hmu : 0 ≤ aR * (muR - x) := mul_nonneg ha (by linarith)
  have hmuc : aR * (muR - x) < cR := lt_of_le_of_lt hamx hloc
  have hs' : 0 ≤ s + aR * (hR - x) := by linarith
  have hc : 0 ≤ cR := le_trans (mul_nonneg ha hm0) hloc.le
  have ht : 0 < cR - aR * (muR - hR) + s := by linarith
  have hden : cR - aR * (muR - x) + (s + aR * (hR - x)) = cR - aR * (muR - hR) + s := by ring
  have hpt : ∀ y, max (ENNReal.ofReal cR) (ENNReal.ofReal aR * f y) ≤
      max (ENNReal.ofReal cR) (ENNReal.ofReal aR * fLo y) + ENNReal.ofReal aR * (fH y + fR y) := fun y =>
    max_le ((le_max_left _ _).trans le_self_add)
      ((mul_le_mul' le_rfl (hsplit y)).trans
        (by rw [mul_add]; exact add_le_add (le_max_right _ _) le_rfl))
  have hmain := ShrincsGolfCandidate.S2795.Cen.ev_max_le_shift mx hmu hmuc (by positivity : 0 ≤ aR ^ 2 * vR) hs'
    (fun y => ENNReal.ofReal aR * fLo y)
    (by rw [ev_mul, ENNReal.ofReal_mul ha]; gcongr)
    (by
      simp only [mul_pow]
      rw [ev_mul, ev_mul, mul_pow, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow ha, ← mul_add]
      gcongr)
  rw [hden] at hmain
  have hR' : ENNReal.ofReal aR * (expectedValue mx fH + expectedValue mx fR) ≤ ENNReal.ofReal (aR * (x + muHiR)) := by
    rw [hxE, ENNReal.ofReal_mul ha, ENNReal.ofReal_add hx0 hhi]; gcongr
  refine (expectedValue_mono mx hpt).trans ?_
  rw [expectedValue_add, ev_mul, expectedValue_add]
  have hA : 0 ≤ cR + (aR ^ 2 * vR + (s + aR * (hR - x)) ^ 2) / (4 * (cR - aR * (muR - hR) + s)) :=
    add_nonneg hc (div_nonneg (by positivity) (by linarith))
  refine (add_le_add hmain hR').trans ?_
  rw [← ENNReal.ofReal_add hA (mul_nonneg ha (by linarith))]
  apply ENNReal.ofReal_le_ofReal
  have key : (aR ^ 2 * vR + (s + aR * (hR - x)) ^ 2) / (4 * (cR - aR * (muR - hR) + s)) ≤
      (aR ^ 2 * vR + s ^ 2) / (4 * (cR - aR * (muR - hR) + s)) + aR * (hR - x) := by
    have h4p : (0 : ℝ) < 4 * (cR - aR * (muR - hR) + s) := by linarith
    rw [div_add' _ _ _ h4p.ne', div_le_div_iff_of_pos_right h4p]
    have h4 : 0 ≤ 4 * (cR - aR * (muR - hR) + s) - 2 * s - aR * (hR - x) := by nlinarith
    nlinarith [mul_nonneg hau h4]
  nlinarith [key]

def heavyRate (k q : ℕ) : ℚ := Sheet.at2 Sheet.Hc k q / 2^140
def lightRate (k q : ℕ) : ℚ :=
  (Sheet.at2 Sheet.Lc k q / 2^165 + Sheet.at2 Sheet.Pu k q / 2^320) / (Sheet.own k * 2^44 : ℕ)

/-- The same light weights pay both the joint mean and the variance. -/
structure Parts (B : Rates) (L H : CostFn) : Prop where
  joint : Local 28 (fun k l => L k l + H k l) B
  heavy : Local 28 H heavyRate
  light : Local 28 (fun k l => L k l ^ 2) lightRate
  nn : ∀ k < 3, ∀ l, 0 ≤ L k l
  eq : ∀ k < 3, ∀ l, l.length ≤ 28 → covDir (Sheet.own k) (lst l) = L k l + H k l
  cut : ∀ k < 3, ∀ l, 28 < l.length → L k l = 0

theorem parts {upper : ℕ → ℕ → ℕ} (ht : CodeW.TableFacts upper) (m : MeanGrid B) :
    ∃ L H, Parts B L H := by
  choose! L H h0 hsp hz hm using fun k (hk : k < 3) => CodeW.Route.class_split ht hk
  have hn : ∀ k < 3, L k [] = 0 ∧ H k [] = 0 := fun k hk => by
    have e := hsp k hk [] (by simp)
    rw [(parts_nil _).1] at e
    have a := h0 k hk []
    constructor <;> linarith [a.1,a.2]
  refine ⟨L,H,⟨?_,?_,?_,fun k hk l => (h0 k hk l).1,hsp,fun k hk l hl => (hz k hk l hl).1⟩⟩
  · refine ⟨fun k hk l => add_nonneg (h0 k hk l).1 (h0 k hk l).2,
      fun k hk => by rw [(hn k hk).1,(hn k hk).2,add_zero],
      fun k hk l hl => by rw [(hz k hk l hl).1,(hz k hk l hl).2,add_zero],fun k hk i hi => ?_⟩
    refine le_trans (le_of_eq (CodeW.umean_congr fun T => ?_)) (m k hk _ (by omega) (by omega))
    rw [← hsp k hk _ (by rw [List.length_ofFn]; omega),lst_ofFn]
  · exact ⟨fun k hk l => (h0 k hk l).2,fun k hk => (hn k hk).2,
      fun k hk l hl => (hz k hk l hl).2,fun k hk i hi => (hm k hk (i+1) hi).1⟩
  · exact ⟨fun _ _ _ => sq_nonneg _,fun k hk => by rw [(hn k hk).1]; norm_num,
      fun k hk l hl => by rw [(hz k hk l hl).1]; norm_num,fun k hk i hi => (hm k hk (i+1) hi).2⟩

variable {L H : CostFn}

open scoped Classical in
theorem Parts.split (h : Parts B L H) (S : Finset HTPos) (t : List GoodDigest) :
    direct S t ≤ sumCost S L t + (sumCost S H t + (sumCost S (body 28) t + overflow S t)) := by
  unfold direct mass sumCost overflow
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [← mul_add,← mul_add,← mul_add,← own_sh]
  refine mul_le_mul' le_rfl ?_
  generalize chs p t = l
  by_cases lo : l.length ≤ 28
  · rw [h.eq _ (sh_lt p) l lo,S2795.Security.ofQ_add (h.nn _ (sh_lt p) _) (h.heavy.nn _ (sh_lt p) _)]
    exact add_le_add le_rfl le_self_add
  · by_cases mid : l.length ≤ 128
    · rw [body,if_pos (show 28 < l.length ∧ l.length ≤ 128 by omega)]
      exact le_self_add.trans (le_add_self.trans le_add_self)
    · rw [if_pos (show 129 ≤ l.length by omega)]
      have z : covDir (Sheet.own p.sh) (lst l) ≤ 1 := CodeW.umean_le_one_of_ind _
      exact ((qmono z).trans_eq qone).trans (le_add_self.trans (le_add_self.trans le_add_self))

theorem Parts.mean (h : Parts B L H) (hc : d.Checked) (hP : ReferenceKey S P) (hS : Sheet.Zm ≤ wgt S) :
    expectedValue (tape P d.w.cap) (sumCost S L) + expectedValue (tape P d.w.cap) (sumCost S H) ≤
      ofQ (d.first 1 28 B) := by
  rw [← expectedValue_add]
  refine le_trans ?_ (h.joint.ev hc hP (by decide : 1 < 3) hS (by decide))
  refine expectedValue_mono _ fun t => ?_
  unfold sumCost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [qadd (h.nn _ (sh_lt p) _) (h.heavy.nn _ (sh_lt p) _),mul_add]

theorem Parts.variance (h : Parts B L H) (hc : d.Checked) (hP : ReferenceKey S P)
    (hS : Sheet.Zm ≤ wgt S) {a v : ℚ} (ha : d.first 1 28 B ≤ a) (hv : d.diag 1 28 lightRate ≤ v) :
    expectedValue (tape P d.w.cap) (fun t => sumCost S L t ^ 2) ≤
      expectedValue (tape P d.w.cap) (sumCost S L) ^ 2 + ofQ (v + a ^ 2 / 10 ^ 6) := by
  have hy : 1 < 3 := by decide
  have m1 := le_self_add.trans ((h.mean hc hP hS).trans (qmono ha))
  have m2 := (h.light.ev_diag hc hP hy hS (by decide)).trans (qmono hv)
  have a0 := (h.joint.first_nn _ _).trans ha
  have v0 := (h.light.diag_nn _ _).trans hv
  have l := law hP ((Y_facts 1 hy).1.trans_le hS)
  refine (l.second gam_one (others hc hy hS) d.len 28 (fun p l => ofQ (L p.sh l))
    fun p l hl => by rw [h.cut _ (sh_lt p) l hl,qzero]).trans ?_
  have hk : gam ^ (2 * 28) ≤ 1 + ofQ (1 / 10 ^ 6) := by
    unfold gam
    rw [qpow (by norm_num),← qone,← qadd (by norm_num) (by norm_num)]
    exact qmono (by decide +kernel)
  unfold diagCost at m2
  simp only [← qpow (h.nn _ (sh_lt _) _) 2] at m2
  refine (add_le_add m2 (mul_le_mul' hk le_rfl)).trans ?_
  rw [add_mul,one_mul,qadd v0 (by positivity),add_left_comm]
  refine add_le_add le_rfl (add_le_add le_rfl ?_)
  rw [show a ^ 2 / 10 ^ 6 = 1 / 10 ^ 6 * a ^ 2 by ring,qmul (by norm_num),← qpow a0]
  exact mul_le_mul' le_rfl (pow_le_pow_left' m1 2)

/-- Rational upper endpoints allow rounding the four sums independently
before applying the shifted variance inequality. -/
structure MaxCost (d : Input) (B : Rates) (a h v b s : ℚ) : Prop where
  low : d.first 1 28 B ≤ a
  heavy : d.first 1 28 heavyRate ≤ h
  variance : d.diag 1 28 lightRate ≤ v
  high : d.first 1 128 (fromLoad 28 B) + d.tail 1 ≤ b
  order : h ≤ a
  small : Sheet.acc * a < Sheet.c
  shift : 0 ≤ s
  side : 2*s + Sheet.acc*h ≤ 4 * (Sheet.c - Sheet.acc * (a-h) + s)
  bill : Sheet.c + (Sheet.acc^2 * (v + a^2 / 10^6) + s^2) /
      (4 * (Sheet.c - Sheet.acc * (a-h) + s)) + Sheet.acc*h + Sheet.acc*b + d.fire ≤
      Sheet.c + d.w.excess

theorem strong (hc : d.Checked) (g : GapGrid) (m : MeanGrid B) (p : Parts B L H)
    {a h v b s : ℚ} (cost : MaxCost d B a h v b s) : Strong d.w := by
  intro S P hP hS
  have hy : 1 < 3 := by decide
  have hw : Sheet.Zw ≤ wgt S := (by decide : Sheet.Zw ≤ Sheet.Zm).trans hS
  have a0 := (p.joint.first_nn _ _).trans cost.low
  have h0 := (p.heavy.first_nn _ _).trans cost.heavy
  have v0 := (p.light.diag_nn _ _).trans cost.variance
  have f := body_local m 28
  have t0 : 0 ≤ d.tail 1 := by unfold tail; positivity
  have b0 := (add_nonneg (f.first_nn _ _) t0).trans cost.high
  have hi : expectedValue (tape P d.w.cap) (fun t => sumCost S (body 28) t + overflow S t) ≤ ofQ b := by
    refine le_trans ?_ (qmono cost.high)
    rw [expectedValue_add,qadd (f.first_nn _ _) t0]
    exact add_le_add (f.ev hc hP hy hS le_rfl) (d.ev_overflow hP hy hS)
  have main := ev_max_le_joint (tape P d.w.cap)
    (cR := (Sheet.c : ℝ)) (aR := (Sheet.acc : ℝ)) (muR := (a : ℝ)) (hR := (h : ℝ))
    (vR := ((v + a ^ 2 / 10 ^ 6 : ℚ) : ℝ)) (muHiR := (b : ℝ)) (s := (s : ℝ))
    (by exact_mod_cast acc_pos.le) (by exact_mod_cast h0) (by exact_mod_cast cost.order)
    (by exact_mod_cast cost.small) (by exact_mod_cast (by positivity : 0 ≤ v + a ^ 2 / 10 ^ 6))
    (by exact_mod_cast b0) (by exact_mod_cast cost.shift) (by exact_mod_cast cost.side)
    _ _ _ _ (p.split S) ((p.mean hc hP hS).trans (qmono cost.low)) (p.variance hc hP hS cost.low cost.variance)
    ((p.heavy.ev hc hP hy hS (by decide)).trans (qmono cost.heavy)) hi
  have fire : ofQ Sheet.acc * expectedValue (tape P d.w.cap) (indirect S) ≤ ofQ d.fire := by
    refine (mul_le_mul' le_rfl (fire_sum hc g hP hw)).trans ?_
    rw [← qmul acc_pos.le,mul_div_cancel₀ _ acc_pos.ne']
  have z : 0 ≤ Sheet.c := (mul_nonneg acc_pos.le a0).trans cost.small.le
  have z' : 0 < Sheet.c - Sheet.acc * (a-h) + s := by
    have le := mul_le_mul_of_nonneg_left (sub_le_self a h0) acc_pos.le
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr (le.trans_lt cost.small)) cost.shift
  have base : 0 ≤ Sheet.c + (Sheet.acc^2 * (v + a^2 / 10^6) + s^2) /
      (4 * (Sheet.c - Sheet.acc * (a-h) + s)) + Sheet.acc*h + Sheet.acc*b :=
    add_nonneg (add_nonneg (add_nonneg z (div_nonneg (by positivity) (by positivity)))
      (mul_nonneg acc_pos.le h0)) (mul_nonneg acc_pos.le b0)
  refine le_trans ?_ (qmono cost.bill)
  rw [qadd base (by unfold Input.fire; positivity)]
  exact add_le_add (main.trans_eq (by unfold ofQ; push_cast; rfl)) fire

/-- All remaining price checks are rational inequalities. The same
per-load means and the same firewall bounds apply to every window. -/
structure Costs (B : Rates) : Prop where
  max : ∀ d ∈ inputs, ∃ a h v b s, MaxCost d B a h v b s
  moment : ∀ d ∈ inputs, rowH.cap ≤ d.w.cap → d.secondCost 1 B ≤ J7.m2Cap92 d.w.cap
  weak : Sheet.c + Sheet.acc * (inputO.bulk 2 B + inputO.tail 2) ≤ 3 * Sheet.c
  weakMoment : inputO.secondCost 2 B ≤ 5 * J7.m2Cap92 rowG.cap

theorem bounds_of_costs (hc : Costs B) (g : GapGrid) (m : MeanGrid B) (p : Parts B L H) :
    Routes.Bounds := by
  refine ⟨?_,weak checkedO g m rfl hc.weak,?_,second checkedO g m (by decide : 2 < 3) le_rfl hc.weakMoment⟩
  · intro w hw
    obtain ⟨d,hd,rfl,ch⟩ := checked w hw
    obtain ⟨a,h,v,b,s,k⟩ := hc.max d hd
    exact strong ch g m p k
  · intro w hw hh
    obtain ⟨d,hd,rfl,ch⟩ := checked w hw
    exact second ch g m (by decide : 1 < 3) (by decide) (hc.moment d hd hh)

theorem coverage_of_table {upper : ℕ → ℕ → ℕ} (ht : CodeW.TableFacts upper)
    (h : ∀ k < 3, ∀ q, 1 ≤ q → q ≤ 128 → Pair54.Loss.units 200 (CodeW.meanNum upper k q) ≤ B k q)
    (g : GapGrid) (hc : Costs B) : Coverage := by
  have m := of_table ht h
  obtain ⟨L,H,p⟩ := parts ht m
  exact (bounds_of_costs hc g m p).coverage

end
end ShrincsGolfCandidate.J9.Stride91.Price.Input
