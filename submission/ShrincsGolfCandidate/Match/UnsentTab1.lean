import ShrincsGolfCandidate.Match.CostRoot

/-!
# Joint search cost in the kernel (`UnsentTab1.lean`)

`rtU` is `Cost.rt` for a tree whose counter is not sent: the root pair must also have an accepted message answer. `uv` bounds the chance that no pair of the first `s` entries is
accepted, from the closed formula `sv_le`. Only this file does arithmetic. The model enters through `P` in `rtU_ok`; `UnsentTab2.lean` puts in the real one.
-/

open Finset BigOperators

namespace ShrincsGolfCandidate.Match.Cost

open Shp Pair

/-- The factor `1 + ...` of `svF`, over `σ`. -/
def fa (σ K r m : ℕ) : ℕ := σ + (K - σ) * (r + m - 1) / (r * m) + 1

/-- Chance, over `W`, of no accepted pair after `s` entries, with `r` residues. `E0` bounds `exp (-y / r)`, `E1` bounds `exp (y ^ 2 / (2 r))`, both over `S`. -/
noncomputable def uv (r E0 E1 s : ℕ) : ℕ := fn ((s + 1) / 2) fun n => fn (s / 2) fun m => cond (Nat.blt 0 m && Nat.ble n 8191)
  (fn (pwU E1 39 (n * (m * m))) fun K => fn (fa S K r m) fun F => up (pwU E0 26 (n * m)) F / W + 1) W

/-- The closed formula `sv_le`. -/
noncomputable def svF (y r : ℝ) (n m : ℕ) : ℝ :=
  Real.exp (-(y * n * m / r)) * (1 + (Real.exp (y ^ 2 * n / (2 * r) * m ^ 2) - 1) / m ^ 2 * (m + m * (m - 1) / r))

lemma fa_ge {X σ : ℝ} {σn K r m : ℕ} (hσ : σ = σn) (hr : 0 < r) (m0 : 0 < m) (x1 : 1 ≤ X) (g1 : X * σ ≤ K) :
    (1 + (X - 1) / m ^ 2 * (m + m * (m - 1) / r)) * σ ≤ (fa σn K r m : ℕ) ∧ 0 ≤ 1 + (X - 1) / (m : ℝ) ^ 2 * (m + m * (m - 1) / r) := by
  subst hσ
  have r0 : (0 : ℝ) < r := by exact_mod_cast hr
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast m0
  have m0' : (0 : ℝ) < m := by linarith
  have SK : σn ≤ K := by
    have : (σn : ℝ) ≤ K := le_trans (by nlinarith [Nat.cast_nonneg (α := ℝ) σn]) g1
    exact_mod_cast this
  constructor
  · have d : (((K - σn) * (r + m - 1) : ℕ) : ℝ) ≤ ((r * m : ℕ) : ℝ) * (((K - σn) * (r + m - 1) / (r * m) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.lt_mul_div_succ _ (Nat.mul_pos hr m0)).le
    have c1 : ((r + m - 1 : ℕ) : ℝ) = r + m - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    have d' : (X - 1) * σn * (r + m - 1) / (r * m) ≤ (((K - σn) * (r + m - 1) / (r * m) + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      refine le_trans ?_ (d.trans (le_of_eq (by rw [Nat.cast_mul r m]; ring)))
      rw [Nat.cast_mul, Nat.cast_sub SK, c1]
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have q : (1 + (X - 1) / m ^ 2 * (m + m * (m - 1) / r)) * σn = σn + (X - 1) * σn * (r + m - 1) / (r * m) := by field_simp; ring
    rw [q, fa, Nat.add_assoc, Nat.cast_add σn]
    linarith
  · have a : 0 ≤ (m : ℝ) * (m - 1) / r := div_nonneg (mul_nonneg m0'.le (by linarith)) r0.le
    have b : 0 ≤ (X - 1) / (m : ℝ) ^ 2 := div_nonneg (by linarith) (by positivity)
    positivity

/-- Not by `rfl` for `simp`: the kernel would unfold `n`. -/
lemma fn_eq' {β : Type} (n : ℕ) (k : ℕ → β) : fn n k = k n := by have h := fn_eq n k; exact h

lemma uv_ok {y p : ℝ} {r E0 E1 s : ℕ} (hr : 0 < r) (h0 : Real.exp (-(y / r)) * S ≤ E0) (h1 : Real.exp (y ^ 2 / (2 * r)) * S ≤ E1) (p1 : p ≤ 1)
    (hp : 0 < s / 2 → p ≤ svF y r ((s + 1) / 2) (s / 2)) : p ≤ (uv r E0 E1 s : ℕ) / W := by
  have w := W_pos
  have S0 := S_pos
  unfold uv
  simp only [fn_eq']
  have mn : s / 2 ≤ (s + 1) / 2 := by omega
  generalize (s + 1) / 2 = n at hp mn ⊢
  generalize s / 2 = m at hp mn ⊢
  cases h : (Nat.blt 0 m && Nat.ble n 8191)
  · rw [cond_false, div_self w.ne']; exact p1
  rw [Bool.and_eq_true] at h
  have m0 : 0 < m := Nat.le_of_ble_eq_true h.1
  have n1 : n ≤ 8191 := Nat.le_of_ble_eq_true h.2
  have b1 : n * m < 2 ^ 26 := lt_of_le_of_lt (Nat.mul_le_mul n1 (mn.trans n1)) (by norm_num)
  have b2 : n * (m * m) < 2 ^ 39 := lt_of_le_of_lt (Nat.mul_le_mul n1 (Nat.mul_le_mul (mn.trans n1) (mn.trans n1))) (by norm_num)
  have g0 := pwU_ge (Real.exp_pos _).le h0 26 (n * m) b1
  have g1 := pwU_ge (Real.exp_pos _).le h1 39 (n * (m * m)) b2
  rw [← Real.exp_nat_mul] at g0 g1
  have e0 : ((n * m : ℕ) : ℝ) * -(y / r) = -(y * n * m / r) := by push_cast; ring
  have e1 : ((n * (m * m) : ℕ) : ℝ) * (y ^ 2 / (2 * r)) = y ^ 2 * n / (2 * r) * m ^ 2 := by push_cast; ring
  rw [e0] at g0
  rw [e1] at g1
  obtain ⟨gF, f0⟩ := fa_ge rfl hr m0 (Real.one_le_exp (by positivity)) g1
  have hp := hp m0
  have key := up_ge (Real.exp_pos _).le f0 g0 gF
  change p ≤ _ at hp
  unfold svF at hp
  generalize up (pwU E0 26 (n * m)) (fa S (pwU E1 39 (n * (m * m))) r m) = Q at key ⊢
  have h3 : (Q : ℝ) ≤ W * ((Q / W + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_mul_div_succ Q (by decide : 0 < W)).le
  have SW : (S : ℝ) = W * W := by norm_num [S, W]
  rw [cond_true, le_div_iff₀ w]
  have : p * W * W ≤ ((Q / W + 1 : ℕ) : ℝ) * W := by
    rw [mul_assoc, ← SW]
    have := mul_le_mul_of_nonneg_right hp S0.le
    linarith
  exact le_of_mul_le_mul_right this w

/-! ### Numbers of one tree -/

/-- Numbers of one tree: matched bits `b` of the root pair, longest lists `C`, accepted share `B / 2 ^ 144` of the message answers, bounds `yn ≤ y ≤ yu` for
`y = 1 - (1 - x) z`, `E0`, `E1` as in `uv`, bound `R0` for the lists, bound `R` for the whole search; all but `b`, `C`, `B` over `S`. -/
structure Jn where
  (b C B yn yu E0 E1 R0 R : ℕ)

/-- `1` over the scale of the accepted share. -/
def Tt : ℕ := 2 ^ 144

/-- The rate lies between `za` and `zn`. -/
noncomputable def Jn.ok (J : Jn) (za zn : ℕ) : Bool :=
  Nat.ble J.B Tt && (Nat.blt 0 J.yn && (Nat.ble (J.yn * Tt + (Tt - J.B) * zn) (S * Tt) && (Nat.ble (S * Tt) (J.yu * Tt + (Tt - J.B) * za) &&
  (Nat.ble J.yu S && (Nat.ble (2 ^ J.b * 2 ^ J.b * S * S + J.yn * J.yn) (2 ^ J.b * 2 ^ J.b * J.E0 * S + 2 ^ J.b * S * J.yn) &&
  (Nat.ble (S * ((2 * 2 ^ J.b * S * S) * (2 * 2 ^ J.b * S * S) + (2 * 2 ^ J.b * S * S) * (J.yu * J.yu) + (J.yu * J.yu) * (J.yu * J.yu)))
    (J.E1 * ((2 * 2 ^ J.b * S * S) * (2 * 2 ^ J.b * S * S))) &&
  Nat.ble (J.B * zn * J.R0) (J.R * Tt * J.yn)))))))

theorem num_core {σ T r B yn yu E0 E1 R0 R za zn : ℕ} (σ0 : 0 < σ) (T0 : 0 < T) (r0 : 0 < r) (h1 : B ≤ T) (h2 : 0 < yn) (h3 : yn * T + (T - B) * zn ≤ σ * T) (h4 : σ * T ≤ yu * T + (T - B) * za)
    (h5 : yu ≤ σ) (h6 : r * r * σ * σ + yn * yn ≤ r * r * E0 * σ + r * σ * yn)
    (h7 : σ * ((2 * r * σ * σ) * (2 * r * σ * σ) + (2 * r * σ * σ) * (yu * yu) + (yu * yu) * (yu * yu)) ≤ E1 * ((2 * r * σ * σ) * (2 * r * σ * σ))) (h8 : B * zn * R0 ≤ R * T * yn)
    {z x y : ℝ} (hz : 0 ≤ z) (ha : za ≤ z * σ) (hn : z * σ ≤ zn) (hx : x = (B : ℝ) / T) (hy : y = 1 - (1 - x) * z) :
    (x ≤ 1 ∧ 0 < y ∧ y ≤ 1) ∧ Real.exp (-(y / r)) * σ ≤ E0 ∧ Real.exp (y ^ 2 / (2 * r)) * σ ≤ E1 ∧ x * z / y * (R0 / σ) ≤ R / σ := by
  have h3 : (yn : ℝ) * T + (T - B) * zn ≤ σ * T := by rw [← Nat.cast_sub h1]; exact_mod_cast h3
  have h4 : (σ : ℝ) * T ≤ yu * T + (T - B) * za := by rw [← Nat.cast_sub h1]; exact_mod_cast h4
  have h5 : (yu : ℝ) ≤ σ := by exact_mod_cast h5
  have h6 : (r : ℝ) * r * σ * σ + yn * yn ≤ r * r * E0 * σ + r * σ * yn := by exact_mod_cast h6
  have h7 : (σ : ℝ) * ((2 * r * σ * σ) * (2 * r * σ * σ) + (2 * r * σ * σ) * (yu * yu) + (yu * yu) * (yu * yu)) ≤ E1 * ((2 * r * σ * σ) * (2 * r * σ * σ)) := by exact_mod_cast h7
  have h8 : (B : ℝ) * zn * R0 ≤ R * T * yn := by exact_mod_cast h8
  have h1 : (B : ℝ) ≤ T := by exact_mod_cast h1
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast r0
  have r0 : (0 : ℝ) < r := by linarith
  have s : (0 : ℝ) < σ := by exact_mod_cast σ0
  have T0 : (0 : ℝ) < T := by exact_mod_cast T0
  have h2 : (0 : ℝ) < yn := by exact_mod_cast h2
  have x1 : x ≤ 1 := by rw [hx]; exact (div_le_one T0).2 h1
  have x0 : 0 ≤ x := by rw [hx]; positivity
  have eB : (B : ℝ) = x * T := by rw [hx, div_mul_cancel₀ _ T0.ne']
  rw [eB] at h3 h4 h8
  -- `yn ≤ y ≤ yu` over `S`
  have l1 : (yn : ℝ) ≤ y * σ := by
    have a : (1 - x) * (z * σ) ≤ (1 - x) * zn := mul_le_mul_of_nonneg_left hn (by linarith)
    have b : T * (yn + (1 - x) * zn) ≤ T * σ := by linarith
    have := le_of_mul_le_mul_left b T0
    rw [hy]; linarith
  have l2 : y * σ ≤ yu := by
    have a : (1 - x) * (za : ℝ) ≤ (1 - x) * (z * σ) := mul_le_mul_of_nonneg_left ha (by linarith)
    have b : T * (σ : ℝ) ≤ T * (yu + (1 - x) * za) := by linarith
    have := le_of_mul_le_mul_left b T0
    rw [hy]; linarith
  have y0 : 0 < y := pos_of_mul_pos_left (h2.trans_le l1) s.le
  have y1 : y ≤ 1 := le_of_mul_le_mul_right ((l2.trans h5).trans (one_mul _).ge) s
  have ynσ : (yn : ℝ) ≤ σ := (l1.trans l2).trans h5
  have ex : ∀ t : ℝ, |t| ≤ 1 → Real.exp t ≤ 1 + t + t ^ 2 := fun t ht => by have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le ht)).2; linarith
  refine ⟨⟨x1, y0, y1⟩, ?_, ?_, ?_⟩
  · obtain ⟨t, ht⟩ : ∃ t : ℝ, t = yn / σ / r := ⟨_, rfl⟩
    have t0 : 0 ≤ t := by rw [ht]; positivity
    have t1 : t ≤ 1 := by rw [ht, div_le_one r0]; exact ((div_le_one s).2 ynσ).trans r1
    have a : Real.exp (-(y / r)) ≤ Real.exp (-t) := Real.exp_le_exp.2 (neg_le_neg (by rw [ht]; exact div_le_div_of_nonneg_right ((div_le_iff₀ s).2 l1) r0.le))
    refine (mul_le_mul_of_nonneg_right (a.trans (ex (-t) (by rw [abs_neg, abs_of_nonneg t0]; exact t1))) s.le).trans ?_
    have q : (1 + -t + (-t) ^ 2) * σ = ((r : ℝ) * r * σ * σ + yn * yn - r * σ * yn) / (r * r * σ) := by rw [ht]; field_simp; ring
    rw [q, div_le_iff₀ (by positivity)]
    linarith
  · obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 2 * r * σ * σ := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = yu * yu := ⟨_, rfl⟩
    rw [← hd, ← hc] at h7
    have d0 : 0 < d := by rw [hd]; positivity
    have c0 : 0 ≤ c := by rw [hc]; positivity
    have cd : c ≤ d := by
      have : c ≤ σ * σ := by rw [hc]; exact mul_le_mul h5 h5 (Nat.cast_nonneg _) s.le
      rw [hd]; nlinarith [mul_pos s s]
    have a : y ^ 2 / (2 * r) ≤ c / d := by
      have : (y * σ) * (y * σ) ≤ c := by rw [hc]; exact mul_le_mul l2 l2 (by positivity) (Nat.cast_nonneg _)
      rw [div_le_div_iff₀ (by positivity) d0, hd]
      have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 2 * r)
      exact (le_of_eq (by ring)).trans this
    have t0 : 0 ≤ c / d := by positivity
    refine (mul_le_mul_of_nonneg_right ((Real.exp_le_exp.2 a).trans (ex _ (by rw [abs_of_nonneg t0]; exact (div_le_one d0).2 cd))) s.le).trans ?_
    have q : (1 + c / d + (c / d) ^ 2) * σ = σ * (d * d + d * c + c * c) / (d * d) := by field_simp
    rw [q, div_le_iff₀ (by positivity)]
    exact h7
  · have a : x * z * R0 * T ≤ R * y * T := by
      have b1 : x * T * (z * σ) * R0 ≤ x * T * zn * R0 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by positivity)) (Nat.cast_nonneg _)
      have b2 : (R : ℝ) * T * yn ≤ R * T * (y * σ) := mul_le_mul_of_nonneg_left l1 (by positivity)
      have : (x * z * R0 * T) * σ ≤ (R * y * T) * σ := by linarith
      exact le_of_mul_le_mul_right this s
    have a := le_of_mul_le_mul_right a T0
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right s, div_mul_eq_mul_div, div_le_iff₀ y0]
    exact a

structure Jn.Good (J : Jn) (z x y : ℝ) : Prop where
  x1 : x ≤ 1
  y0 : 0 < y
  y1 : y ≤ 1
  e0 : Real.exp (-(y / (2 ^ J.b : ℕ))) * S ≤ J.E0
  e1 : Real.exp (y ^ 2 / (2 * (2 ^ J.b : ℕ))) * S ≤ J.E1
  mul : x * z / y * (J.R0 / S) ≤ J.R / S

theorem Jn.good {J : Jn} {za zn : ℕ} (h : J.ok za zn = true) {z x y : ℝ} (hz : 1 ≤ z) (ha : za ≤ z * S) (hn : z * S ≤ zn) (hx : x = (J.B : ℝ) / Tt) (hy : y = 1 - (1 - x) * z) : J.Good z x y := by
  obtain ⟨h1, h⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨h2, h⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨h3, h⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨h4, h⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨h5, h⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨h6, h⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨h7, h8⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨⟨a, b, c⟩, d, e, f⟩ := num_core (by decide : 0 < S) (by decide : 0 < Tt) (pow_pos (by decide) J.b) (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2) (Nat.le_of_ble_eq_true h3)
    (Nat.le_of_ble_eq_true h4) (Nat.le_of_ble_eq_true h5) (Nat.le_of_ble_eq_true h6) (Nat.le_of_ble_eq_true h7) (Nat.le_of_ble_eq_true h8) (by linarith) ha hn hx hy
  exact ⟨a, b, c, d, e, f⟩

/-! ### The sum -/

/-- The sum of `MoU_tab` for the tables `A`, `D` of the two halves. -/
noncomputable def rtU (za zn : ℕ) (J : Jn) (A D : List ℕ) : Bool :=
  J.ok za zn && (Nat.blt J.C A.length && Nat.blt J.C D.length && Nat.blt 0 J.C &&
    (fun G => Nat.ble (run (uv (2 ^ J.b) J.E0 J.E1) (lastG G 0) (thin 400 G 2 2) W 0) (J.R0 * W)) (grid Nat.add zn J.C A D))

/-- **Soundness**, for any falling chances `P` with the closed formula. -/
theorem rtU_ok {za zn : ℕ} {J : Jn} {A D : List ℕ} (h : rtU za zn J A D = true) {z x y : ℝ} (hz : 1 ≤ z) (ha : za ≤ z * S) (hn : z * S ≤ zn) (hx : x = (J.B : ℝ) / Tt)
    (hy : y = 1 - (1 - x) * z) (hA : Mon A) (hD : Mon D) {P : ℕ → ℝ} (P1 : P 0 ≤ 1) (hP : ∀ s t, s ≤ t → P t ≤ P s)
    (hF : ∀ s, 0 < s / 2 → P s ≤ svF y (2 ^ J.b : ℕ) ((s + 1) / 2) (s / 2)) :
    (J.C < A.length ∧ J.C < D.length) ∧ x * z / y * (cost z A D 0 + ∑ s ∈ range (2 * J.C), P s * (cost z A D (s + 1) - cost z A D s)) ≤ J.R / S := by
  obtain ⟨h0, h⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨h, h4⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨h, h3⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  have g := J.good h0 hz ha hn hx hy
  have h1 : J.C < A.length := Nat.le_of_ble_eq_true h1
  have h2 : J.C < D.length := Nat.le_of_ble_eq_true h2
  have h3 : 0 < J.C := Nat.le_of_ble_eq_true h3
  have w := W_pos
  have s0 := S_pos
  have K1 : ∀ s, 2 ≤ s → Ky Nat.add s < Ky Nat.add (s + 1) := fun s _ => by rw [Kadd, Kadd]; omega
  have hg := grid_ok Nat.add (by linarith) hn h3 h1 h2
  have c0 : 0 ≤ cost z A D 0 := by unfold cost; positivity
  have key := run_ok (cost_mono hz hA hD h1 h2) hP (u := uv (2 ^ J.b) J.E0 J.E1) (fun s _ => by
      rw [Kadd]; exact uv_ok (by positivity) g.e0 g.e1 ((hP 0 s (Nat.zero_le s)).trans P1) (hF s)) (lastG_ok 0 hg (Or.inr (by omega)))
    (fun s t h => by rw [Kadd, Kadd] at h; exact h.le) _ 0 0 W 0 (thin_ok K1 400 2 le_rfl (by rw [Kadd]; omega) hg)
    (by rw [Kadd]) (Nat.zero_le _) (by rw [div_self w.ne']; exact P1)
  have h4 : ((run (uv (2 ^ J.b) J.E0 J.E1) (lastG (grid Nat.add zn J.C A D) 0) (thin 400 (grid Nat.add zn J.C A D) 2 2) W 0 : ℕ) : ℝ) ≤ ((J.R0 * W : ℕ) : ℝ) :=
    Nat.cast_le.2 (Nat.le_of_ble_eq_true h4)
  have key := le_trans key h4
  rw [Nat.cast_zero, zero_add, div_self w.ne', one_mul, Dd, ← range_eq_Ico, Nat.cast_mul] at key
  have k2 : cost z A D 0 + ∑ s ∈ range (2 * J.C), P s * (cost z A D (s + 1) - cost z A D s) ≤ J.R0 / S := by
    rw [le_div_iff₀ s0]
    refine le_of_mul_le_mul_left ?_ w
    linarith
  have x0 : 0 ≤ x := by rw [hx]; positivity
  exact ⟨⟨h1, h2⟩, (mul_le_mul_of_nonneg_left k2 (div_nonneg (mul_nonneg x0 (by linarith)) g.y0.le)).trans g.mul⟩

end ShrincsGolfCandidate.Match.Cost
