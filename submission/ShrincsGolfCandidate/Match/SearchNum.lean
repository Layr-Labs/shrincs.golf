import ShrincsGolfCandidate.Match.SearchNode

/-! Integer evaluation of the node bound, checked by the kernel. Fixed point with scale `S = 2 ^ 160`. -/

open Finset BigOperators

namespace ShrincsGolfCandidate.Match

namespace Num

def S : ℕ := 2 ^ 160
/-- Denominator of the parameters `μ` and `z`. -/
def D : ℕ := 4096

/-- Upper bound for an exponential series with argument `x / S`. -/
def expU (x : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, t => 2 * t
  | f + 1, j, t => t + expU x f (j + 1) (t * x / (S * (j + 1)) + 1)

/-- Upper bound for `phi`. -/
def phiU (mn zn g : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, a, y => 2 * (a * expU y g 0 S / S + 1)
  | f + 1, k, a, y => (a * expU y g 0 S / S + 1) +
      phiU mn zn g f (k + 1) (a * mn / (D * (k + 1)) + 1) (y * zn / D + 1)

/-- `b` squarings, rounded up. -/
def powU : ℕ → ℕ → ℕ
  | 0, x => x
  | b + 1, x => powU b (x * x / S + 1)

/-- Lower bound for `ex`. -/
def exL (ln : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, t => t
  | f + 1, j, t => t + exL ln f (j + 1) (t * ln / (D * (j + 1)))

/-- `pT` at `2 ^ b` residues, lists of `n`, `T + 1` pairs is at most `1023 / 2 ^ (e + 10)`. -/
def check (b n T mn zn f e : ℕ) : Bool :=
  let L := exL (2 ^ b * mn) n 0 S
  Nat.ble (powU b (phiU mn zn f f 0 S (S * mn / D + 1)) * S * D ^ T * 2 ^ (e + 10))
    (1023 * zn ^ T * (L * L)) && Nat.ble 1 L && Nat.ble 1 zn && Nat.ble zn D &&
    Nat.ble (2 * mn) ((f + 1) * D)

lemma S_pos : (0 : ℝ) < S := by norm_num [S]
lemma D_pos : (0 : ℝ) < D := by norm_num [D]

lemma le_div_succ (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ ((a / b + 1 : ℕ) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have : a ≤ (a / b + 1) * b := by
    have h1 := Nat.div_add_mod a b
    have h2 := Nat.mod_lt a hb
    nlinarith
  exact_mod_cast this

/-- A series that at least halves from `J` on. -/
lemma tail_le (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (J : ℕ) (h : ∀ i, J ≤ i → 2 * a (i + 1) ≤ a i) (M : ℕ) :
    ∑ i ∈ Ico J M, a i ≤ 2 * a J := by
  rcases le_total M J with hM | hM
  · rw [Ico_eq_empty (by omega), sum_empty]; linarith [ha J]
  · have : ∀ d, ∑ i ∈ Ico J (J + d), a i + 2 * a (J + d) ≤ 2 * a J := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← add_assoc, sum_Ico_succ_top (by omega)]
        linarith [h (J + d) (by omega)]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hM
    linarith [this d, ha (J + d)]

lemma half_term {x : ℝ} (hx : 0 ≤ x) {i : ℕ} (h : 2 * x ≤ i + 1) :
    2 * (x ^ (i + 1) / (i + 1).factorial) ≤ x ^ i / i.factorial := by
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  have : 2 * (x ^ i * x / ((i + 1) * i.factorial)) = x ^ i / i.factorial * (2 * x / (i + 1)) := by
    field_simp
  rw [this]
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [div_le_one (by positivity)]; exact h

lemma expU_sound (x : ℕ) (X : ℝ) (hX : 0 ≤ X) (hx : X * S ≤ x) (M : ℕ) : ∀ f j t : ℕ,
    X ^ j / j.factorial * S ≤ t → 2 * X ≤ (j + f : ℕ) + 1 →
    (∑ i ∈ Ico j M, X ^ i / i.factorial) * S ≤ expU x f j t := by
  intro f
  induction f with
  | zero =>
    intro j t ht hj
    have := tail_le (fun i => X ^ i / (i.factorial : ℝ)) (fun i => by positivity) j
      (fun i hi => half_term hX (hj.trans (by push_cast; have : (j : ℝ) ≤ i := by exact_mod_cast hi
                                              linarith))) M
    simp only [expU]; push_cast
    nlinarith [S_pos]
  | succ f ih =>
    intro j t ht hj
    simp only [expU]; push_cast
    rcases le_or_gt M j with hM | hM
    · rw [Ico_eq_empty (by omega), sum_empty, zero_mul]; positivity
    · rw [sum_eq_sum_Ico_succ_bot hM, add_mul]
      refine add_le_add ht (ih (j + 1) _ ?_ (hj.trans (le_of_eq (by push_cast; ring))))
      refine le_trans ?_ (le_div_succ (t * x) (S * (j + 1)) (by unfold S; positivity))
      rw [Nat.factorial_succ, le_div_iff₀ (by push_cast; have := S_pos; positivity)]
      push_cast
      calc X ^ (j + 1) / ((j + 1) * (j.factorial : ℝ)) * S * (S * (j + 1))
          = (X ^ j / j.factorial * S) * (X * S) := by rw [pow_succ]; field_simp
        _ ≤ t * x := by have := S_pos; gcongr

lemma ex_le_expU (x : ℕ) (X : ℝ) (hX : 0 ≤ X) (hx : X * S ≤ x) (m g : ℕ) (hg : 2 * X ≤ g + 1) :
    ex m X * S ≤ expU x g 0 S := by
  have := expU_sound x X hX hx (m + 1) g 0 S (by simp) (by simpa using hg)
  rwa [← range_eq_Ico] at this

lemma phiU_sound (mn zn g m M : ℕ) (hz : zn ≤ D) (hg : 2 * ((mn : ℝ) / D) ≤ g + 1) : ∀ f k a y : ℕ,
    ((mn : ℝ) / D) ^ k / k.factorial * S ≤ a → (mn : ℝ) / D * ((zn : ℝ) / D) ^ k * S ≤ y →
    2 * ((mn : ℝ) / D) ≤ (k + f : ℕ) + 1 →
    (∑ i ∈ Ico k M, ((mn : ℝ) / D) ^ i / i.factorial * ex m ((mn : ℝ) / D * ((zn : ℝ) / D) ^ i)) * S
      ≤ phiU mn zn g f k a y := by
  set μ : ℝ := (mn : ℝ) / D
  set z : ℝ := (zn : ℝ) / D
  have hμ : 0 ≤ μ := by positivity
  have hz0 : 0 ≤ z := by positivity
  have hz1 : z ≤ 1 := by rw [div_le_one D_pos]; exact_mod_cast hz
  have hS := S_pos
  have term : ∀ k a y : ℕ, μ ^ k / k.factorial * S ≤ a → μ * z ^ k * S ≤ y →
      μ ^ k / k.factorial * ex m (μ * z ^ k) * S ≤ ((a * expU y g 0 S / S + 1 : ℕ) : ℝ) := by
    intro k a y ha hy
    have h1 := ex_le_expU y (μ * z ^ k) (by positivity) hy m g
      (le_trans (by have : μ * z ^ k ≤ μ := mul_le_of_le_one_right hμ (pow_le_one₀ hz0 hz1)
                    linarith) hg)
    refine le_trans ?_ (le_div_succ _ _ (by unfold S; positivity))
    rw [le_div_iff₀ hS]
    push_cast
    calc _ = (μ ^ k / k.factorial * S) * (ex m (μ * z ^ k) * S) := by ring
      _ ≤ _ := mul_le_mul ha h1 (mul_nonneg (ex_nonneg _ (by positivity)) hS.le) (by positivity)
  intro f
  induction f with
  | zero =>
    intro k a y ha hy hk
    have hE : ∀ i, 0 ≤ ex m (μ * z ^ i) := fun i => ex_nonneg _ (by positivity)
    have := tail_le (fun i => μ ^ i / (i.factorial : ℝ) * ex m (μ * z ^ i))
      (fun i => mul_nonneg (by positivity) (hE i)) k (fun i hi => by
        have h1 := half_term (i := i) hμ (hk.trans (by
          push_cast; have : (k : ℝ) ≤ i := by exact_mod_cast hi
          linarith))
        have h2 : ex m (μ * z ^ (i + 1)) ≤ ex m (μ * z ^ i) := ex_mono m (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hz0 hz1 (Nat.le_succ i)) hμ)
        calc _ = (2 * (μ ^ (i + 1) / ((i + 1).factorial : ℝ))) * ex m (μ * z ^ (i + 1)) := by ring
          _ ≤ _ := mul_le_mul h1 h2 (hE _) (by positivity)) M
    have t := term k a y ha hy
    simp only [phiU]; push_cast at t ⊢
    nlinarith
  | succ f ih =>
    intro k a y ha hy hk
    rcases le_or_gt M k with hM | hM
    · rw [Ico_eq_empty (by omega), sum_empty, zero_mul]; positivity
    · rw [sum_eq_sum_Ico_succ_bot hM, add_mul]
      simp only [phiU]
      rw [Nat.cast_add]
      refine add_le_add (term k a y ha hy) (ih (k + 1) _ _ ?_ ?_ (hk.trans (le_of_eq (by push_cast; ring))))
      · refine le_trans ?_ (le_div_succ _ _ (by unfold D; positivity))
        have hD := D_pos
        rw [Nat.factorial_succ, le_div_iff₀ (by push_cast; positivity)]
        push_cast
        calc μ ^ (k + 1) / ((k + 1) * (k.factorial : ℝ)) * S * (D * (k + 1))
            = (μ ^ k / k.factorial * S) * (μ * D) := by rw [pow_succ]; field_simp
          _ = (μ ^ k / k.factorial * S) * mn := by rw [div_mul_cancel₀ _ hD.ne']
          _ ≤ a * mn := by gcongr
      · refine le_trans ?_ (le_div_succ _ _ (by unfold D; positivity))
        have hD := D_pos
        rw [le_div_iff₀ hD]
        push_cast
        calc μ * z ^ (k + 1) * S * D = (μ * z ^ k * S) * (z * D) := by ring
          _ = (μ * z ^ k * S) * zn := by rw [div_mul_cancel₀ _ hD.ne']
          _ ≤ y * zn := by gcongr

lemma powU_sound : ∀ (b x : ℕ) (X : ℝ), 0 ≤ X → X * S ≤ x → X ^ 2 ^ b * S ≤ powU b x
  | 0, x, X, _, h => by simpa [powU] using h
  | b + 1, x, X, h0, h => by
    have hS := S_pos
    rw [pow_succ', pow_mul]
    refine powU_sound b _ (X ^ 2) (by positivity) (le_trans ?_ (le_div_succ _ _ (by unfold S; positivity)))
    rw [le_div_iff₀ hS]
    push_cast
    calc X ^ 2 * S * S = (X * S) * (X * S) := by ring
      _ ≤ _ := by gcongr

lemma exL_sound (ln : ℕ) : ∀ f j t : ℕ, (t : ℝ) ≤ ((ln : ℝ) / D) ^ j / j.factorial * S →
    (exL ln f j t : ℝ) ≤ (∑ i ∈ Ico j (j + f + 1), ((ln : ℝ) / D) ^ i / i.factorial) * S
  | 0, j, t, h => by simpa [exL] using h
  | f + 1, j, t, h => by
    have hD := D_pos
    rw [sum_eq_sum_Ico_succ_bot (by omega), add_mul]
    simp only [exL]; rw [Nat.cast_add]
    have e : j + (f + 1) + 1 = j + 1 + f + 1 := by ring
    rw [e]
    refine add_le_add h (exL_sound ln f (j + 1) _ ?_)
    refine (Nat.cast_div_le).trans ?_
    rw [div_le_iff₀ (by unfold D; positivity), Nat.factorial_succ]
    push_cast
    calc (t : ℝ) * ln ≤ (((ln : ℝ) / D) ^ j / j.factorial * S) * ln := by gcongr
      _ = _ := by rw [pow_succ]; field_simp

theorem check_sound (b n T mn zn f e : ℕ) (h : check b n T mn zn f e = true) :
    pT (Fin (2 ^ b)) n n (T + 1) ≤ 1023 / 2 ^ (e + 10) := by
  simp only [check, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨h1, hL⟩, hz⟩, hzD⟩, hf⟩ := h
  have hS := S_pos
  have hD := D_pos
  set L := exL (2 ^ b * mn) n 0 S
  set P := powU b (phiU mn zn f f 0 S (S * mn / D + 1))
  have hz' : (0 : ℝ) < zn := by exact_mod_cast hz
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  set p := pT (Fin (2 ^ b)) n n (T + 1)
  have hp : 0 ≤ p := pr_nonneg _
  have hf' : 2 * ((mn : ℝ) / D) ≤ f + 1 := by
    rw [← mul_div_assoc, div_le_iff₀ hD]; exact_mod_cast hf
  have : Nonempty (Fin (2 ^ b)) := ⟨⟨0, by positivity⟩⟩
  have main := pT_le (R := Fin (2 ^ b)) ((zn : ℝ) / D) ((mn : ℝ) / D) (by positivity)
    (by rw [div_le_one hD]; exact_mod_cast hzD) (by positivity) n n T
  rw [Fintype.card_fin] at main
  have a1 : phi ((zn : ℝ) / D) ((mn : ℝ) / D) n n * S ≤ phiU mn zn f f 0 S (S * mn / D + 1) := by
    have := phiU_sound mn zn f n (n + 1) hzD hf' f 0 S (S * mn / D + 1) (by simp) (by
      refine le_trans (le_of_eq ?_) (le_div_succ _ _ (by unfold D; positivity))
      push_cast; ring) (by simpa using hf')
    rwa [← range_eq_Ico] at this
  have phi0 : 0 ≤ phi ((zn : ℝ) / D) ((mn : ℝ) / D) n n :=
    sum_nonneg fun k _ => mul_nonneg (by positivity) (ex_nonneg _ (by positivity))
  have a2 := powU_sound b _ _ phi0 a1
  have a3 : (L : ℝ) ≤ ex n (((2 ^ b : ℕ) : ℝ) * ((mn : ℝ) / D)) * S := by
    have := exL_sound (2 ^ b * mn) n 0 S (by simp)
    rw [← range_eq_Ico, zero_add] at this
    convert this using 2
    unfold ex
    refine sum_congr rfl fun i _ => ?_
    congr 2
    push_cast; ring
  set E := ex n (((2 ^ b : ℕ) : ℝ) * ((mn : ℝ) / D))
  have hE : 0 ≤ E := ex_nonneg _ (by positivity)
  have h1' : (P : ℝ) * S * D ^ T * 2 ^ (e + 10) ≤ 1023 * zn ^ T * (L * L) := by exact_mod_cast h1
  have key : p * 2 ^ (e + 10) * ((zn : ℝ) ^ T * (L * L)) ≤ 1023 * ((zn : ℝ) ^ T * (L * L)) := by
    calc p * 2 ^ (e + 10) * ((zn : ℝ) ^ T * (L * L))
        ≤ p * 2 ^ (e + 10) * ((zn : ℝ) ^ T * ((E * S) * (E * S))) := by gcongr
      _ = (p * ((zn : ℝ) / D) ^ T * (E * E)) * (S * S * D ^ T * 2 ^ (e + 10)) := by
          rw [div_pow]; field_simp
      _ ≤ phi ((zn : ℝ) / D) ((mn : ℝ) / D) n n ^ 2 ^ b * (S * S * D ^ T * 2 ^ (e + 10)) := by
          exact mul_le_mul_of_nonneg_right main (by positivity)
      _ = (phi ((zn : ℝ) / D) ((mn : ℝ) / D) n n ^ 2 ^ b * S) * (S * D ^ T * 2 ^ (e + 10)) := by ring
      _ ≤ P * (S * D ^ T * 2 ^ (e + 10)) := mul_le_mul_of_nonneg_right a2 (by positivity)
      _ = P * S * D ^ T * 2 ^ (e + 10) := by ring
      _ ≤ 1023 * zn ^ T * (L * L) := h1'
      _ = _ := by ring
  rw [le_div_iff₀ (by positivity)]
  exact le_of_mul_le_mul_right key (by positivity)

section certs
set_option maxRecDepth 100000
theorem c0 : check 2 147 169 156659 3678 141 180 = true := by decide +kernel
theorem c1 : check 3 170 213 90336 3495 102 179 = true := by decide +kernel
theorem c2 : check 4 214 293 56633 3380 82 178 = true := by decide +kernel
theorem c3 : check 5 294 450 38716 3379 71 177 = true := by decide +kernel
theorem c4 : check 6 451 833 29535 3493 65 176 = true := by decide +kernel
theorem c5 : check 7 834 2193 27144 3709 63 175 = true := by decide +kernel
theorem c6 : check 8 2194 11274 35474 3947 69 174 = true := by decide +kernel
/-! The same with two entries fewer, for the term with one coincidence. -/
theorem d0 : check 2 145 169 156659 3678 141 170 = true := by decide +kernel
theorem d1 : check 3 168 213 90336 3495 102 170 = true := by decide +kernel
theorem d2 : check 4 212 293 56633 3380 82 170 = true := by decide +kernel
theorem d3 : check 5 292 450 38716 3379 71 170 = true := by decide +kernel
theorem d4 : check 6 449 833 29535 3493 65 170 = true := by decide +kernel
theorem d5 : check 7 832 2193 27144 3709 63 170 = true := by decide +kernel
theorem d6 : check 8 2192 11274 35474 3947 69 170 = true := by decide +kernel
end certs

/-- Root pair: `t` in units of `2 ^ -64`, the base of the power in units of `2 ^ -84`. -/
def checkRoot (n t e : ℕ) : Bool :=
  Nat.ble ((2 ^ 20 - 1) ^ n * 2 ^ 64) (t * (2 ^ 20) ^ n) && Nat.ble t (2 ^ 64) && Nat.ble n (2 ^ 20) &&
    Nat.ble ((t * 2 ^ 20 + (2 ^ 64 - t) * n) ^ n * 2 ^ (e + 10)) (1023 * (2 ^ 84) ^ n)

theorem checkRoot_sound (n t e : ℕ) (h : checkRoot n t e = true) :
    pT (Fin (2 ^ 20)) n n 1 ≤ 1023 / 2 ^ (e + 10) := by
  simp only [checkRoot, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h1' : ((2 : ℝ) ^ 20 - 1) ^ n * 2 ^ 64 ≤ t * (2 ^ 20) ^ n := by
    have : (((2 ^ 20 - 1) ^ n * 2 ^ 64 : ℕ) : ℝ) ≤ ((t * (2 ^ 20) ^ n : ℕ) : ℝ) := Nat.cast_le.2 h1
    push_cast at this; norm_num at this ⊢; exact this
  have h2' : (t : ℝ) ≤ 2 ^ 64 := by exact_mod_cast h2
  have h4' : (((t : ℝ) * 2 ^ 20 + (2 ^ 64 - t) * n) ^ n * 2 ^ (e + 10)) ≤ 1023 * (2 ^ 84) ^ n := by
    have : (((t * 2 ^ 20 + (2 ^ 64 - t) * n) ^ n * 2 ^ (e + 10) : ℕ) : ℝ) ≤
      ((1023 * (2 ^ 84) ^ n : ℕ) : ℝ) := Nat.cast_le.2 h4
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h2] at this
    push_cast at this; norm_num at this ⊢; exact this
  have := pT_one_le (R := Fin (2 ^ 20)) n n (by simpa using h3) (t / 2 ^ 64)
    (by rw [div_le_one (by positivity)]; exact h2') (by
      rw [Fintype.card_fin, le_div_iff₀ (by positivity)]
      have e1 : (1 - 1 / (((2 ^ 20 : ℕ)) : ℝ)) = ((2 : ℝ) ^ 20 - 1) / 2 ^ 20 := by norm_num
      rw [e1, div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact h1')
  refine this.trans ?_
  rw [Fintype.card_fin, le_div_iff₀ (by positivity)]
  have e2 : (t : ℝ) / 2 ^ 64 + (1 - t / 2 ^ 64) * (n / ((2 ^ 20 : ℕ) : ℝ))
      = (t * 2 ^ 20 + (2 ^ 64 - t) * n) / 2 ^ 84 := by push_cast; field_simp; ring
  rw [e2, div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact h4'

theorem c7 : checkRoot 11275 18249454677532574116 173 = true := by decide +kernel
theorem d7 : checkRoot 11273 18249489485654796292 170 = true := by decide +kernel

end Num

end ShrincsGolfCandidate.Match
