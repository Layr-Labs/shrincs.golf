-- Modified 2026-12-18 by Kasimir for paired selection counts and routed coverage.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.CodeWJ9Rows
import ShrincsGolfCandidate.Match.CodeWBill
set_option debug.skipKernelTC true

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
open CodeW.Paired (Selection)
open CodeW (umean umean_nonneg)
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
    (hS : Sheet.Y y ≤ wgt S) (p : HTPos) (h : List Selection → ℚ)
    (h0 : ∀ l, 0 ≤ h l) (hn : h [] = 0)
    {K : Nat} (hK : K ≤ 128) (hz : ∀ l, K < l.length → h l = 0) (B : Nat → ℚ)
    (hB : ∀ i < K, umean (Fin (i + 1) → Selection) (fun H => h (List.ofFn H)) ≤ B (i + 1)) :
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
theorem ev_all (d : Input) (hy : y < 3) (hS : Sheet.Y y ≤ wgt S) (f : HTPos → List S2769.PairedVerify.Item → ℝ≥0∞) (X : Nat → ℚ) (hX : ∀ k < 3, 0 ≤ X k)
    (h : ∀ p, expectedValue (tape P d.w.cap) (f p) ≤ ofQ (X p.sh)) :
    expectedValue (tape P d.w.cap) (fun t => ∑ p, rr S p * f p t) ≤ ofQ (Sheet.s3 fun k => Sheet.sh y k * X k) := by
  rw [ev_sum]; simp only [ev_mul]
  refine (Finset.sum_le_sum fun p _ => mul_le_mul' le_rfl (h p)).trans ((sum_class hy hS fun k => ofQ (X k)).trans (le_of_eq ?_))
  rw [← s3_eq, qsum _ _ fun k hk => mul_nonneg (sh_nonneg y k) (hX k (Finset.mem_range.mp hk))]
  exact Finset.sum_congr rfl fun k _ => (qmul (sh_nonneg y k) _).symm

/-- **Diagonal** of the second moment over all positions. -/
theorem ev_diag (d : Input) (hy : y < 3) (hS : Sheet.Y y ≤ wgt S) (f : HTPos → List S2769.PairedVerify.Item → ℝ≥0∞) (X : Nat → ℚ) (hX : ∀ k < 3, 0 ≤ X k)
    (h : ∀ p, expectedValue (tape P d.w.cap) (f p) ≤ ofQ (X p.sh)) :
    ∑ p, rr S p ^ 2 * expectedValue (tape P d.w.cap) (f p) ≤ ofQ (Sheet.s3 fun k => Sheet.sh y k * (Sheet.slot k / Sheet.Y y * X k)) := by
  have e : ∀ p, rr S p ^ 2 * expectedValue (tape P d.w.cap) (f p) ≤ rr S p * ofQ (Sheet.slot p.sh / Sheet.Y y * X p.sh) := fun p => by
    rw [sq, mul_assoc, qmul (by positivity)]
    exact mul_le_mul' le_rfl (mul_le_mul' (rr_le hy hS p) (h p))
  refine (Finset.sum_le_sum fun p _ => e p).trans ((sum_class hy hS fun k => ofQ (Sheet.slot k / Sheet.Y y * X k)).trans (le_of_eq ?_))
  rw [← s3_eq, qsum _ _ fun k hk => mul_nonneg (sh_nonneg y k) (mul_nonneg (by positivity) (hX k (Finset.mem_range.mp hk)))]
  exact Finset.sum_congr rfl fun k _ => (qmul (sh_nonneg y k) _).symm

noncomputable def overflow (S : Finset HTPos) (t : List S2769.PairedVerify.Item) : ℝ≥0∞ :=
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
open CodeW.View (owner opened avgSig)
open CodeW.Paired (Selection)
open CodeW (child roundL umean umean_add umean_mono umean_mul_right
  umean_nonneg umean_congr umean_le_one_of_ind)
open CodeW.View.Route
open CodeW.Cen CodeW.Cross

open scoped Classical
noncomputable section

variable {U : ℕ} {l : List Selection}

def total (U : ℕ) (H : Set Selection) : ℚ := umean Selection fun t => if covered U H t then 1 else 0

theorem direct_nn (U : ℕ) (H : Set Selection) : 0 ≤ covDir U H :=
  umean_nonneg fun _ => by split_ifs <;> norm_num

theorem gap_nn (U : ℕ) (H : Set Selection) : 0 ≤ gap U H :=
  umean_nonneg fun _ => by split_ifs <;> norm_num

theorem total_eq (U : ℕ) (H : Set Selection) : total U H = covDir U H + gap U H := by
  unfold total covDir gap
  rw [← umean_add]
  refine umean_congr fun t => ?_
  by_cases h : coveredD U H t
  · simp [h, covered_of_direct h]
  · by_cases h' : covered U H t <;> simp [h, h']

theorem total_nn (U : ℕ) (H : Set Selection) : 0 ≤ total U H := by
  rw [total_eq]; exact add_nonneg (direct_nn _ _) (gap_nn _ _)

theorem total_one (U : ℕ) (H : Set Selection) : total U H ≤ 1 := umean_le_one_of_ind _

theorem total_nil (U : ℕ) : total U (lst []) = 0 := by
  rw [show lst [] = ∅ by ext; simp]
  simp only [total, if_neg not_covered_empty]
  exact CodeW.umean_const _ _

theorem parts_nil (U : ℕ) : covDir U (lst []) = 0 ∧ gap U (lst []) = 0 := by
  have e := total_nil U
  rw [total_eq] at e
  exact ⟨le_antisymm ((le_add_of_nonneg_right (gap_nn _ _)).trans_eq e) (direct_nn _ _),
    le_antisymm ((le_add_of_nonneg_left (direct_nn _ _)).trans_eq e) (gap_nn _ _)⟩

end
end ShrincsGolfCandidate.J9.Stride91.Routes

namespace ShrincsGolfCandidate.J9.Stride91.Price.Input
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769 KeyW KeyW.Cen Routes
open S54 (ReferenceKey)
open CodeW.Paired (Selection)
open CodeW (umean umean_nonneg umean_mono umean_mul_right)
open CodeW.View.Route (covDir)
open CodeW.Security (ofQ)
open scoped ENNReal
noncomputable section

variable {d : Input} {S : Finset HTPos} {P : J4.Params} {y K : ℕ}
abbrev Rates := ℕ → ℕ → ℚ
abbrev CostFn := ℕ → List Selection → ℚ

def sumCost (S : Finset HTPos) (f : CostFn) (t : List S2769.PairedVerify.Item) : ℝ≥0∞ :=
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
  bound : ∀ k < 3, ∀ i < K, umean (Fin (i+1) → Selection) (fun H => f k (List.ofFn H)) ≤ B k (i+1)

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

theorem acc_pos : 0 < Sheet.acc := by decide +kernel

/-- For computations an upper table can be replaced by any certified
majorant, without repeating the probabilistic argument. -/
def MeanGrid (B : Rates) : Prop :=
  ∀ k < 3, ∀ q, 1 ≤ q → q ≤ 128 →
    CodeW.View.avgSig q (covDir (Sheet.own k)) ≤ B k q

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

end
end ShrincsGolfCandidate.J9.Stride91.Price.Input
