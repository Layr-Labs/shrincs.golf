-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.SearchNode

/-! Integer evaluation of the node bound, checked by the kernel. Fixed point with scale `S = 2 ^ 160`. -/

open Finset BigOperators

namespace ShrincsGolfCandidate.Match

namespace Num

def S : ℕ := 2 ^ 160
/-- Denominator of the parameters `μ` and `z`. -/
def D : ℕ := 2 ^ 24

/-- Upper bound for an exponential series with argument `x / S`. -/
def expU (x : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, t => 2 * t
  | f + 1, j, t => t + expU x f (j + 1) (t * x / (S * (j + 1)) + 1)

/-- Upper bound for `phi`. -/
def phiU (mn zn g : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, a, y => 2 * (a * expU y g 0 S / S + 1)
  | f + 1, k, a, y => (a * expU y g 0 S / S + 1) +
      phiU mn zn g f (k + 1) (a * mn / (D * (k + 1)) + 1) (y * zn / D + 1)

/-- Exponentiation for any modulus, rounding up after every multiplication.
Stop squaring as soon as the remaining exponent is zero. -/
def powAcc : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, y => y
  | f+1, n, x, y => if n = 0 then y else
      powAcc f (n/2) (x*x/S + 1) (if n%2 = 1 then y*x/S + 1 else y)

def powU (b x : ℕ) := powAcc 24 b x S

/-- Lower bound for `ex`. -/
def exL (ln : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, t => t
  | f + 1, j, t => t + exL ln f (j + 1) (t * ln / (D * (j + 1)))

/-- `pT` at `b` residues, lists of `n`, `T + 1` pairs is at most `1023 / 2 ^ (e + 10)`. -/
def check (b n T mn zn f e : ℕ) : Bool :=
  let L := exL (b * mn) n 0 S
  Nat.ble (powU b (phiU mn zn f f 0 S (S * mn / D + 1)) * S * D ^ T * 2 ^ (e + 10))
    (1023 * zn ^ T * (L * L)) && Nat.ble 1 L && Nat.ble 1 zn && Nat.ble zn D &&
    Nat.ble (2 * mn) ((f + 1) * D) && Nat.blt 0 b && Nat.blt b (2^24)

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

/-- The outer sum can use any certified upper bound for the inner exponential. -/
private def phiBy (E : ℕ → ℕ) (mn zn : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, a, y => 2 * (a * E y / S + 1)
  | f + 1, k, a, y => (a * E y / S + 1) +
      phiBy E mn zn f (k + 1) (a * mn / (D * (k + 1)) + 1) (y * zn / D + 1)

private lemma phiBy_sound (E : ℕ → ℕ) (mn zn m M : ℕ) (hz : zn ≤ D)
    (hE : ∀ (y : ℕ) (X : ℝ), 0 ≤ X → X * S ≤ y → X ≤ (mn : ℝ) / D → ex m X * S ≤ E y) : ∀ f k a y : ℕ,
    ((mn : ℝ) / D) ^ k / k.factorial * S ≤ a → (mn : ℝ) / D * ((zn : ℝ) / D) ^ k * S ≤ y →
    2 * ((mn : ℝ) / D) ≤ (k + f : ℕ) + 1 →
    (∑ i ∈ Ico k M, ((mn : ℝ) / D) ^ i / i.factorial * ex m ((mn : ℝ) / D * ((zn : ℝ) / D) ^ i)) * S
      ≤ phiBy E mn zn f k a y := by
  set μ : ℝ := (mn : ℝ) / D
  set z : ℝ := (zn : ℝ) / D
  have hμ : 0 ≤ μ := by positivity
  have hz0 : 0 ≤ z := by positivity
  have hz1 : z ≤ 1 := by rw [div_le_one D_pos]; exact_mod_cast hz
  have hS := S_pos
  have term : ∀ k a y : ℕ, μ ^ k / k.factorial * S ≤ a → μ * z ^ k * S ≤ y →
      μ ^ k / k.factorial * ex m (μ * z ^ k) * S ≤ ((a * E y / S + 1 : ℕ) : ℝ) := by
    intro k a y ha hy
    have h1 := hE y (μ * z ^ k) (by positivity) hy
      (mul_le_of_le_one_right hμ (pow_le_one₀ hz0 hz1))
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
    simp only [phiBy]; push_cast at t ⊢
    nlinarith
  | succ f ih =>
    intro k a y ha hy hk
    rcases le_or_gt M k with hM | hM
    · rw [Ico_eq_empty (by omega), sum_empty, zero_mul]; positivity
    · rw [sum_eq_sum_Ico_succ_bot hM, add_mul]
      simp only [phiBy]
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

lemma phiU_sound (mn zn g m M : ℕ) (hz : zn ≤ D) (hg : 2 * ((mn : ℝ) / D) ≤ g + 1) : ∀ f k a y : ℕ,
    ((mn : ℝ) / D) ^ k / k.factorial * S ≤ a → (mn : ℝ) / D * ((zn : ℝ) / D) ^ k * S ≤ y →
    2 * ((mn : ℝ) / D) ≤ (k + f : ℕ) + 1 →
    (∑ i ∈ Ico k M, ((mn : ℝ) / D) ^ i / i.factorial * ex m ((mn : ℝ) / D * ((zn : ℝ) / D) ^ i)) * S
      ≤ phiU mn zn g f k a y := by
  have eq (f k a y : ℕ) :
      phiU mn zn g f k a y = phiBy (fun x => expU x g 0 S) mn zn f k a y := by
    induction f generalizing k a y with
    | zero => rfl
    | succ f ih => rw [phiU, phiBy, ih]
  intro f k a y
  rw [eq]
  exact phiBy_sound _ mn zn m M hz
    (fun x X hx hu hb => ex_le_expU x X hx hu m g (by linarith)) f k a y

private lemma mulU {x y : ℕ} {X Y : ℝ} (_hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hx : X*S ≤ x) (hy : Y*S ≤ y) : X*Y*S ≤ ((x*y/S+1 : ℕ) : ℝ) := by
  refine le_trans ?_ (le_div_succ _ _ (by unfold S; positivity))
  rw [le_div_iff₀ S_pos, Nat.cast_mul]
  calc X*Y*S*S = (X*S)*(Y*S) := by ring
       _ ≤ _ := mul_le_mul hx hy (mul_nonneg hY S_pos.le) (by positivity)

lemma powAcc_sound (f n x y : ℕ) (hn : n < 2^f) {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hu : X*S ≤ x) (hv : Y*S ≤ y) : Y * X^n * S ≤ powAcc f n x y := by
  induction f generalizing n x y X Y with
  | zero =>
    have : n = 0 := by simpa using hn
    simpa [powAcc, this] using hv
  | succ f ih =>
    rw [pow_succ] at hn
    have hn' : n/2 < 2^f := by omega
    by_cases h : n = 0
    · simpa [powAcc, h] using hv
    rw [powAcc, if_neg h]
    split
    · have e : Y * X^n = (Y*X)*(X*X)^(n/2) := by
        rw [mul_pow, mul_assoc Y, ← pow_add, ← pow_succ']
        congr 2
        omega
      rw [e]
      exact ih _ _ _ hn' (mul_nonneg hx hx) (mul_nonneg hy hx) (mulU hx hx hu hu) (mulU hy hx hv hu)
    · have e : X^n = (X*X)^(n/2) := by
        rw [mul_pow, ← pow_add]
        congr 1
        omega
      rw [e]
      exact ih _ _ _ hn' (mul_nonneg hx hx) hy (mulU hx hx hu hu) hv

lemma powU_sound (b x : ℕ) (hb : b < 2^24) (X : ℝ) (hx : 0 ≤ X) (hu : X*S ≤ x) :
    X^b * S ≤ powU b x := by
  simpa only [one_mul, powU] using powAcc_sound 24 b x S hb hx zero_le_one hu (one_mul _).le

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

private theorem tail_of_phi (b n T mn zn e A : ℕ)
    (h1 : powU b A * S * D ^ T * 2 ^ (e + 10) ≤ 1023 * zn ^ T * (exL (b * mn) n 0 S * exL (b * mn) n 0 S))
    (hL : 1 ≤ exL (b * mn) n 0 S) (hz : 1 ≤ zn) (hzD : zn ≤ D)
    (hb : 0 < b) (hB : b < 2 ^ 24)
    (a1 : phi ((zn : ℝ) / D) ((mn : ℝ) / D) n n * S ≤ A) :
    pT (Fin b) n n (T + 1) ≤ 1023 / 2 ^ (e + 10) := by
  have hS := S_pos
  have hD := D_pos
  set L := exL (b * mn) n 0 S
  set P := powU b A
  have hz' : (0 : ℝ) < zn := by exact_mod_cast hz
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  set p := pT (Fin b) n n (T + 1)
  have hp : 0 ≤ p := pr_nonneg _
  have : Nonempty (Fin b) := ⟨⟨0, by positivity⟩⟩
  have main := pT_le (R := Fin b) ((zn : ℝ) / D) ((mn : ℝ) / D) (by positivity)
    (by rw [div_le_one hD]; exact_mod_cast hzD) (by positivity) n n T
  rw [Fintype.card_fin] at main
  have phi0 : 0 ≤ phi ((zn : ℝ) / D) ((mn : ℝ) / D) n n :=
    sum_nonneg fun k _ => mul_nonneg (by positivity) (ex_nonneg _ (by positivity))
  have a2 := powU_sound b _ hB _ phi0 a1
  have a3 : (L : ℝ) ≤ ex n ((b : ℝ) * ((mn : ℝ) / D)) * S := by
    have := exL_sound (b * mn) n 0 S (by simp)
    rw [← range_eq_Ico, zero_add] at this
    convert this using 2
    unfold ex
    refine sum_congr rfl fun i _ => ?_
    congr 2
    push_cast; ring
  set E := ex n ((b : ℝ) * ((mn : ℝ) / D))
  have hE : 0 ≤ E := ex_nonneg _ (by positivity)
  have h1' : (P : ℝ) * S * D ^ T * 2 ^ (e + 10) ≤ 1023 * zn ^ T * (L * L) := by exact_mod_cast h1
  have key : p * 2 ^ (e + 10) * ((zn : ℝ) ^ T * (L * L)) ≤ 1023 * ((zn : ℝ) ^ T * (L * L)) := by
    calc p * 2 ^ (e + 10) * ((zn : ℝ) ^ T * (L * L))
        ≤ p * 2 ^ (e + 10) * ((zn : ℝ) ^ T * ((E * S) * (E * S))) := by gcongr
      _ = (p * ((zn : ℝ) / D) ^ T * (E * E)) * (S * S * D ^ T * 2 ^ (e + 10)) := by
          rw [div_pow]; field_simp
      _ ≤ phi ((zn : ℝ) / D) ((mn : ℝ) / D) n n ^ b * (S * S * D ^ T * 2 ^ (e + 10)) := by
          exact mul_le_mul_of_nonneg_right main (by positivity)
      _ = (phi ((zn : ℝ) / D) ((mn : ℝ) / D) n n ^ b * S) * (S * D ^ T * 2 ^ (e + 10)) := by ring
      _ ≤ P * (S * D ^ T * 2 ^ (e + 10)) := mul_le_mul_of_nonneg_right a2 (by positivity)
      _ = P * S * D ^ T * 2 ^ (e + 10) := by ring
      _ ≤ 1023 * zn ^ T * (L * L) := h1'
      _ = _ := by ring
  rw [le_div_iff₀ (by positivity)]
  exact le_of_mul_le_mul_right key (by positivity)

theorem check_sound (b n T mn zn f e : ℕ) (h : check b n T mn zn f e = true) :
    pT (Fin b) n n (T + 1) ≤ 1023 / 2 ^ (e + 10) := by
  simp only [check, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, hL⟩, hz⟩, hzD⟩, hf⟩, hb⟩, hB⟩ := h
  have hf' : 2 * ((mn : ℝ) / D) ≤ f + 1 := by
    rw [← mul_div_assoc, div_le_iff₀ D_pos]; exact_mod_cast hf
  have a1 : phi ((zn : ℝ) / D) ((mn : ℝ) / D) n n * S ≤ phiU mn zn f f 0 S (S * mn / D + 1) := by
    have := phiU_sound mn zn f n (n + 1) hzD hf' f 0 S (S * mn / D + 1) (by simp) (by
      refine le_trans (le_of_eq ?_) (le_div_succ _ _ (by unfold D; positivity))
      push_cast; ring) (by simpa using hf')
    rwa [← range_eq_Ico] at this
  exact tail_of_phi b n T mn zn e _ h1 hL hz hzD hb hB a1

/-- Square at fixed precision, rounding each product upwards. -/
private def squares (x : ℕ) : ℕ → ℕ
  | 0 => x
  | n+1 => Nat.succ (Nat.div (Nat.mul (squares x n) (squares x n)) S)

private lemma squares_ok (n : ℕ) {x : ℕ} {X : ℝ} (hx : 0 ≤ X) (hu : X * S ≤ x) :
    X ^ (2 ^ n) * S ≤ squares x n := by
  induction n with
  | zero => simpa [squares] using hu
  | succ n ih =>
    rw [pow_succ, pow_mul, sq, squares]
    exact mulU (by positivity) (by positivity) ih ih

/-- Split the argument into 4096 equal parts. Four Taylor steps and
twelve upward-rounded squarings bound the original truncated sum. -/
private def smallExp (y : ℕ) := squares (expU (y / 4096 + 1) 4 0 S) 12

private lemma smallExp_ok (m y : ℕ) (X : ℝ) (hx : 0 ≤ X) (hu : X * S ≤ y)
    (hb : X ≤ 10240) : ex m X * S ≤ smallExp y := by
  have h := ex_sum_le m (range 4096) (fun _ => X / 4096) (fun _ => by positivity)
  rw [sum_const, nsmul_eq_mul, prod_const, card_range, Nat.cast_ofNat,
    show (4096 : ℝ) * (X / 4096) = X by ring] at h
  apply (mul_le_mul_of_nonneg_right h S_pos.le).trans
  apply squares_ok 12 (ex_nonneg m (show 0 ≤ X / 4096 by positivity))
  apply ex_le_expU _ _ (by positivity) _ _ _ (by norm_num; linarith)
  apply le_trans _ (le_div_succ y 4096 (by decide))
  push_cast
  linarith

def scaledCheck (b n T mn zn f e : ℕ) : Bool :=
  let L := exL (b * mn) n 0 S
  Nat.ble (powU b (phiBy smallExp mn zn f 0 S (S * mn / D + 1)) * S * D ^ T * 2 ^ (e + 10))
    (1023 * zn ^ T * (L * L)) && Nat.ble 1 L && Nat.ble 1 zn && Nat.ble zn D &&
    Nat.ble (2 * mn) ((f + 1) * D) && Nat.blt 0 b && Nat.blt b (2^24) && Nat.ble mn (10240 * D)

theorem scaledCheck_sound (b n T mn zn f e : ℕ) (h : scaledCheck b n T mn zn f e = true) :
    pT (Fin b) n n (T + 1) ≤ 1023 / 2 ^ (e + 10) := by
  simp only [scaledCheck, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, hL⟩, hz⟩, hzD⟩, hf⟩, hb⟩, hB⟩, hμ⟩ := h
  apply tail_of_phi b n T mn zn e _ h1 hL hz hzD hb hB
  have hf' : 2 * ((mn : ℝ) / D) ≤ f + 1 := by
    rw [← mul_div_assoc, div_le_iff₀ D_pos]; exact_mod_cast hf
  have hm : (mn : ℝ) / D ≤ 10240 := by rw [div_le_iff₀ D_pos]; exact_mod_cast hμ
  have hs := phiBy_sound smallExp mn zn n (n + 1) hzD
    (fun y X hx hu h => smallExp_ok n y X hx hu (h.trans hm)) f 0 S (S * mn / D + 1)
    (by simp) (by
      refine le_trans (le_of_eq ?_) (le_div_succ _ _ (by unfold D; positivity))
      push_cast; ring) (by simpa using hf')
  rwa [← range_eq_Ico] at hs

end Num
end ShrincsGolfCandidate.Match
