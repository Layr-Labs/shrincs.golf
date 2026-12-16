-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CostRoot
import ShrincsGolfCandidate.Match.UnsentBudFail

/-!
# Signing cost without a sent counter: the two-stage search (`Unsent3.lean`)

A tree whose counter is not sent offers top pairs, one message call each, until a message answer is accepted (share `x` of the answers) or `C` pairs are
used. This is the node `join b C l r` with the message hash as its own function: `m` tries cost `m` message calls and `lzy (join b C l r) m` list calls.

* `MoU_eq`: the exact moment, on good trees: the mean of `z ^ m * Mo m` over `m = min (Geom x) C`.
* `geo_tilt`, `MoU_le`: it is at most `z ^ eff * X`, where `z ^ eff = x z / y` is the moment of the message calls alone and `X` is the moment of the lists for the
  **smaller** success chance `y = 1 - (1 - x) z`.
* `geo_assoc`, `plain_false`: with the plain list cost (chance `x`) instead of `X` the bound is false: long searches are long in both stages.
* `sv_le`: the chance of no accepted pair after `n` left and `m` right entries, as a closed formula.
* `searchU`, `V_searchU_le`: the real search with the random oracle. Hypotheses: the message hash is the root call of the context, and the second phase `rest` keeps a hard cap.
-/

open Finset BigOperators

namespace ShrincsGolfCandidate.Match

open Shp

/-! ### Number of tries -/

/-- Mean of `F` over `min (Geom x) C`. -/
noncomputable def geo (x : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, F => F 0
  | C + 1, F => x * F 1 + (1 - x) * geo x C fun m => F (m + 1)

theorem geo_mono {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : ∀ (C : ℕ) {F G : ℕ → ℝ}, (∀ m ≤ C, F m ≤ G m) → geo x C F ≤ geo x C G
  | 0, _, _, h => h 0 le_rfl
  | C + 1, _, _, h => add_le_add (mul_le_mul_of_nonneg_left (h 1 (by omega)) h0)
      (mul_le_mul_of_nonneg_left (geo_mono h0 h1 C fun m hm => h (m + 1) (by omega)) (by linarith))

theorem geo_lin {ι : Type*} (x a : ℝ) (S : Finset ι) (d : ι → ℝ) : ∀ (C : ℕ) (p : ι → ℕ → ℝ),
    geo x C (fun m => a + ∑ s ∈ S, p s m * d s) = a + ∑ s ∈ S, geo x C (p s) * d s
  | 0, _ => rfl
  | C + 1, p => by
    simp only [geo]
    rw [geo_lin x a S d C fun s m => p s (m + 1)]
    simp only [add_mul, sum_add_distrib, mul_add, mul_sum, mul_assoc]
    ring

theorem geo_ex {Ω : Type*} [Fintype Ω] (x : ℝ) : ∀ (C : ℕ) (F : Ω → ℕ → ℝ), 𝔼 o, geo x C (F o) = geo x C fun m => 𝔼 o, F o m
  | 0, _ => rfl
  | C + 1, F => by
    simp only [geo]
    rw [expect_add_distrib, ← mul_expect, ← mul_expect, geo_ex x C fun o m => F o (m + 1)]

theorem geo_smul (x c : ℝ) : ∀ (C : ℕ) (F : ℕ → ℝ), geo x C (fun m => c * F m) = c * geo x C F
  | 0, _ => rfl
  | C + 1, F => by simp only [geo]; rw [geo_smul x c C fun m => F (m + 1)]; ring

theorem geo_zero (x : ℝ) : ∀ C : ℕ, geo x C (fun _ => 0) = 0
  | 0 => rfl
  | C + 1 => by simp [geo, geo_zero x C]

/-- **The tilt**: the weight `z ^ m` is the factor `x z / y` and a smaller success chance `y`. Equality but for the last term. -/
theorem geo_tilt {x z y : ℝ} (hx : x ≤ 1) (hz : 1 ≤ z) (hy : y = 1 - (1 - x) * z) (y0 : 0 < y) : ∀ (C : ℕ) (F : ℕ → ℝ), (∀ m, 0 ≤ F m) →
    geo x C (fun m => z ^ m * F m) ≤ x * z / y * geo y C F
  | 0, F, h => by
    have : 1 ≤ x * z / y := by rw [le_div_iff₀ y0]; nlinarith
    simpa [geo] using le_mul_of_one_le_left (h 0) this
  | C + 1, F, h => by
    have ih := geo_tilt hx hz hy y0 C (fun m => F (m + 1)) fun m => h _
    have e : (fun m => z ^ (m + 1) * F (m + 1)) = fun m => z * (z ^ m * F (m + 1)) := funext fun m => by ring
    simp only [geo]
    rw [e, geo_smul]
    have e2 : (1 - x) * z = 1 - y := by linarith
    have e3 : x * z / y * (y * F 1) = x * z * F 1 := by field_simp
    have h1 : 0 ≤ (1 - x) * z := mul_nonneg (by linarith) (by linarith)
    calc x * (z ^ 1 * F 1) + (1 - x) * (z * geo x C fun m => z ^ m * F (m + 1))
        = x * z * F 1 + (1 - x) * z * geo x C fun m => z ^ m * F (m + 1) := by ring
      _ ≤ x * z * F 1 + (1 - x) * z * (x * z / y * geo y C fun m => F (m + 1)) := by gcongr
      _ = _ := by rw [mul_add, e3, e2]; ring

/-- Two costs that both grow with the number of tries: the moment of the sum is at least the product of the moments. -/
theorem geo_assoc {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : ∀ (C : ℕ) {F G : ℕ → ℝ}, Monotone F → Monotone G →
    geo x C F * geo x C G ≤ geo x C fun m => F m * G m
  | 0, _, _, _, _ => le_rfl
  | 1, F, G, _, _ => by simp only [geo]; nlinarith
  | C + 2, F, G, hF, hG => by
    have low : ∀ (C : ℕ) (a : ℝ) (H : ℕ → ℝ), (∀ m, a ≤ H m) → a ≤ geo x C H := fun C => by
      induction C with
      | zero => exact fun a H h => h 0
      | succ C ih => intro a H h; simp only [geo]; nlinarith [h 1, ih a (fun m => H (m + 1)) fun m => h _]
    have ih := geo_assoc h0 h1 (C + 1) (F := fun m => F (m + 1)) (G := fun m => G (m + 1)) (fun a b h => hF (by omega)) fun a b h => hG (by omega)
    have f := low (C + 1) (F 1) (fun m => F (m + 1)) fun m => hF (by omega)
    have g := low (C + 1) (G 1) (fun m => G (m + 1)) fun m => hG (by omega)
    change (x * F 1 + (1 - x) * geo x (C + 1) fun m => F (m + 1)) * (x * G 1 + (1 - x) * geo x (C + 1) fun m => G (m + 1)) ≤
      x * (F 1 * G 1) + (1 - x) * geo x (C + 1) fun m => F (m + 1) * G (m + 1)
    generalize geo x (C + 1) (fun m => F (m + 1)) = a at *
    generalize geo x (C + 1) (fun m => G (m + 1)) = b at *
    have := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 - x)
    have := mul_nonneg (mul_nonneg h0 (by linarith : 0 ≤ 1 - x)) (mul_nonneg (sub_nonneg.2 f) (sub_nonneg.2 g))
    nlinarith

/-- **The plain list cost is not enough**, even with the moment `x z / y` of an endless search for the message calls. -/
theorem plain_false : ∃ (x z y : ℝ) (C : ℕ) (F : ℕ → ℝ), 0 < x ∧ x ≤ 1 ∧ 1 ≤ z ∧ y = 1 - (1 - x) * z ∧ 0 < y ∧ Monotone F ∧ (∀ m, 0 ≤ F m) ∧
    x * z / y * geo x C F < geo x C fun m => z ^ m * F m :=
  ⟨1 / 2, 3 / 2, 1 / 4, 6, fun m => m, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun _ _ h => Nat.cast_le.2 h, fun m => Nat.cast_nonneg m, by norm_num [geo]⟩

/-- Pairs used until the first accepted answer. -/
def tries {ι V : Type*} (A : V → Bool) (f : ι → V) : List ι → ℕ
  | [] => 0
  | i :: I => if A (f i) then 1 else tries A f I + 1

theorem tries_congr {ι V : Type*} (A : V → Bool) {f g : ι → V} : ∀ {I : List ι}, (∀ i ∈ I, f i = g i) → tries A f I = tries A g I
  | [], _ => rfl
  | i :: I, h => by rw [tries, tries, h i (by simp), tries_congr A fun j hj => h j (by simp [hj])]

theorem tries_le {ι V : Type*} (A : V → Bool) (f : ι → V) : ∀ I : List ι, tries A f I ≤ I.length
  | [] => le_rfl
  | i :: I => by have := tries_le A f I; rw [tries, List.length_cons]; split_ifs <;> omega

section
variable {V ι : Type} [Fintype V] [Nonempty V] [Fintype ι] [DecidableEq ι]

/-- One coordinate is independent of the others. -/
theorem ex_coord (i : ι) (φ : V → ℝ) (H : (ι → V) → ℝ) (hH : ∀ f v, H (Function.update f i v) = H f) : 𝔼 f, φ (f i) * H f = (𝔼 v, φ v) * 𝔼 f, H f := by
  obtain ⟨v0⟩ := ‹Nonempty V›
  set e := (Equiv.funSplitAt i V).symm
  have e1 : ∀ p, e p i = p.1 := fun p => by simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
  have e2 : ∀ p, H (e p) = H (e (v0, p.2)) := fun p => by
    rw [← hH (e p) v0]
    congr 1
    funext j
    by_cases h : j = i
    · subst h; simp [e1]
    · simp [e, Equiv.funSplitAt, Equiv.piSplitAt, h]
  rw [← ex_equiv e, ← ex_equiv e H, ex_prod, ex_prod]
  simp only [e1]
  have : ∀ v, 𝔼 g, H (e (v, g)) = 𝔼 g, H (e (v0, g)) := fun v => expect_congr rfl fun g _ => e2 (v, g)
  simp only [this, ← mul_expect, ← expect_mul, Fintype.expect_const]

/-- **The tries of a search** over different inputs. -/
theorem ex_tries (A : V → Bool) {x : ℝ} (hx : (𝔼 v, if A v then (1 : ℝ) else 0) = x) : ∀ (I : List ι), I.Nodup → ∀ F : ℕ → ℝ, 𝔼 f : ι → V, F (tries A f I) = geo x I.length F
  | [], _, F => by simp only [tries, geo, List.length_nil, Fintype.expect_const]
  | i :: I, h, F => by
    obtain ⟨hi, hI⟩ := List.nodup_cons.1 h
    have hc : ∀ f v, F (tries A (Function.update f i v) I + 1) = F (tries A f I + 1) := fun f v => by
      rw [tries_congr A (f := Function.update f i v) (g := f) fun j hj => Function.update_of_ne (fun e : j = i => hi (e ▸ hj)) v f]
    have e : ∀ f : ι → V, F (tries A f (i :: I)) = (if A (f i) then (1 : ℝ) else 0) * F 1 + (1 - if A (f i) then (1 : ℝ) else 0) * F (tries A f I + 1) := fun f => by
      rw [tries]; split_ifs <;> simp
    rw [expect_congr rfl fun f _ => e f, expect_add_distrib, ex_coord i (fun v => if A v then (1 : ℝ) else 0) (fun _ => F 1) fun _ _ => rfl,
      ex_coord i (fun v => 1 - if A v then (1 : ℝ) else 0) _ hc, expect_sub_distrib, hx, Fintype.expect_const, Fintype.expect_const, ex_tries A hx I hI fun m => F (m + 1)]
    rfl
end

/-! ### One tree -/

section
variable {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V] (π : V → N) (res : ∀ b, N → Fin (bins b)) (A : V → Bool)

/-- Message calls and list calls of the search on a good tree. -/
def lzyU (s : Shp) (p : Orc N V s × (Inp N s → V)) : ℕ := tries A p.2 (lst π res s p.1) + lzy π res s (tries A p.2 (lst π res s p.1)) p.1

open Classical in
/-- Moment of `lzyU` on good trees. -/
noncomputable def MoU (z : ℝ) (s : Shp) : ℝ := 𝔼 p : Orc N V s × (Inp N s → V), if Goodn π res s p.1 then z ^ lzyU π res A s p else 0

/-- **Exact moment.** -/
theorem MoU_eq [Nonempty V] {x : ℝ} (hx : (𝔼 v, if A v then (1 : ℝ) else 0) = x) (z : ℝ) (s : Shp) :
    MoU π res A z s = geo x s.cap fun m => z ^ m * Mo π res z s m := by
  classical
  have e : ∀ o : Orc N V s, (𝔼 f : Inp N s → V, if Goodn π res s o then z ^ lzyU π res A s (o, f) else 0) =
      geo x s.cap fun m => z ^ m * if Goodn π res s o then z ^ lzy π res s m o else 0 := fun o => by
    by_cases h : Goodn π res s o
    · simp only [h, if_true, lzyU]
      rw [ex_tries A hx _ h.nodup fun m => z ^ (m + lzy π res s m o), h.len]
      simp only [pow_add]
    · simp only [h, if_false, mul_zero, geo_zero, Fintype.expect_const]
  rw [MoU, ex_prod, expect_congr rfl fun o _ => e o, geo_ex]
  simp only [← mul_expect, Mo]

/-- Mean of `(1 - y) ^ (equal pairs)`: no pair of two lists of `n` and `m` uniform residues is accepted. -/
noncomputable def sv (R : Type*) [Fintype R] [DecidableEq R] (y : ℝ) (n m : ℕ) : ℝ := 𝔼 p : (Fin n → R) × (Fin m → R), (1 - y) ^ cnt p.1 p.2

theorem geo_ind {y : ℝ} (h1 : y ≤ 1) : ∀ C k : ℕ, geo y C (fun T => if k < T then 1 else 0) ≤ (1 - y) ^ k
  | 0, k => by simpa [geo] using pow_nonneg (by linarith) k
  | C + 1, 0 => by
    have : ∀ C, geo y C (fun _ => 1) = 1 := fun C => by
      induction C with
      | zero => rfl
      | succ C ih => simp only [geo, ih]; ring
    simp [geo, this]
  | C + 1, k + 1 => by
    have := mul_le_mul_of_nonneg_left (geo_ind h1 C k) (by linarith : 0 ≤ 1 - y)
    simpa [geo, pow_succ'] using this

theorem geo_pT {R : Type*} [Fintype R] [DecidableEq R] {y : ℝ} (h1 : y ≤ 1) (n m C : ℕ) : geo y C (pT R n m) ≤ sv R y n m := by
  classical
  have e : geo y C (pT R n m) = 𝔼 p : (Fin n → R) × (Fin m → R), geo y C fun T => if cnt p.1 p.2 < T then 1 else 0 := by
    rw [geo_ex]; congr 1; funext T; exact expect_congr rfl fun p _ => by congr
  rw [e]
  exact ex_le_ex fun p => geo_ind h1 C _

/-- **Closed formula for `sv`**: with `r` residues, `exp (- y n m / r)` times a factor close to 1. -/
theorem sv_le {R : Type} [Fintype R] [DecidableEq R] [Nonempty R] {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) (n m : ℕ) (hm : 0 < m) {r : ℝ} (hr : r = Fintype.card R) :
    sv R y n m ≤ Real.exp (-(y * n * m / r)) * (1 + (Real.exp (y ^ 2 * n / (2 * r) * m ^ 2) - 1) / m ^ 2 * (m + m * (m - 1) / r)) := by
  classical
  have r0 : 0 < r := by rw [hr]; exact_mod_cast Fintype.card_pos
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  set lam := y ^ 2 * n / (2 * r)
  have lam0 : 0 ≤ lam := by positivity
  let d : (Fin m → R) → R → ℕ := fun g a => #{j | g j = a}
  let S : (Fin m → R) → ℝ := fun g => ∑ a, (d g a : ℝ) ^ 2
  have d1 : ∀ g, ∑ a, (d g a : ℝ) = m := fun g => by
    have := card_eq_sum_card_fiberwise (f := g) (s := univ) (t := univ) fun _ _ => mem_univ _
    rw [card_univ, Fintype.card_fin] at this
    exact_mod_cast this.symm
  have S0 : ∀ g, 0 ≤ S g := fun g => sum_nonneg fun _ _ => by positivity
  have S1 : ∀ g, S g ≤ m ^ 2 := fun g => by
    rw [← d1 g]; exact sum_sq_le_sq_sum_of_nonneg fun _ _ => Nat.cast_nonneg _
  -- the left list, for a fixed right list
  have left : ∀ g : Fin m → R, 𝔼 f : Fin n → R, (1 - y) ^ cnt f g ≤ Real.exp (-(y * n * m / r)) * Real.exp (lam * S g) := fun g => by
    have e1 : ∀ f : Fin n → R, (1 - y) ^ cnt f g = ∏ i, (1 - y) ^ d g (f i) := fun f => by
      rw [prod_pow_eq_pow_sum]
      congr 1
      rw [cnt, card_filter, ← univ_product_univ, sum_product]
      exact sum_congr rfl fun i _ => by
        change _ = #{j | g j = f i}
        rw [card_filter]; exact sum_congr rfl fun j _ => by simp only [eq_comm]
    have e2 : 𝔼 f : Fin n → R, (1 - y) ^ cnt f g = (𝔼 a, (1 - y) ^ d g a) ^ n := by
      rw [expect_congr rfl fun f _ => e1 f, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, div_pow, Fintype.sum_pow]
      simp
    have e3 : 𝔼 a, (1 - y) ^ d g a ≤ Real.exp (-(y * m / r) + y ^ 2 * S g / (2 * r)) := by
      refine (ex_le_ex fun a => Cost.bonf y h0 h1 (d g a)).trans (le_trans (le_of_eq ?_) (Real.add_one_le_exp _))
      rw [Fintype.expect_eq_sum_div_card, ← hr, sum_add_distrib, sum_sub_distrib, ← sum_mul, d1, ← sum_div, ← sum_mul]
      simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, ← hr]
      field_simp
      ring
    rw [e2, ← Real.exp_add]
    refine (pow_le_pow_left₀ (expect_nonneg fun a _ => pow_nonneg (by linarith) _) e3 n).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]
    congr 1
    simp only [lam]
    ring
  -- the exponential lies below its chord
  have chord : ∀ g, Real.exp (lam * S g) ≤ 1 + (Real.exp (lam * m ^ 2) - 1) / m ^ 2 * S g := fun g => by
    have t0 : 0 ≤ S g / m ^ 2 := div_nonneg (S0 g) (by positivity)
    have t1 : S g / m ^ 2 ≤ 1 := (div_le_one (by positivity)).2 (S1 g)
    have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (lam * m ^ 2)) (sub_nonneg.2 t1) t0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at this
    rw [show S g / m ^ 2 * (lam * m ^ 2) = lam * S g by field_simp] at this
    refine this.trans (le_of_eq ?_)
    ring
  have mean : 𝔼 g, S g = m + m * (m - 1) / r := by
    have a1 : ∀ g, S g = ∑ i : Fin m, ∑ j : Fin m, if g i = g j then (1 : ℝ) else 0 := fun g => by
      have : ∀ a, (d g a : ℝ) ^ 2 = ∑ i : Fin m, ∑ j : Fin m, if g i = a ∧ g j = a then (1 : ℝ) else 0 := fun a => by
        simp only [d, card_filter]
        push_cast
        rw [sq, sum_mul_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split_ifs <;> simp_all
      simp only [S, this]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_eq_single (g i)]
      · simp only [true_and, eq_comm]
      · intro a _ ha; rw [if_neg fun h => ha h.1.symm]
      · simp
    have a2 : ∀ i j : Fin m, (𝔼 g : Fin m → R, if g i = g j then (1 : ℝ) else 0) = if i = j then 1 else 1 / r := fun i j => by
      by_cases h : i = j
      · simp [h]
      rw [if_neg h]
      have he : Function.Injective ![i, j] := by
        intro a b; fin_cases a <;> fin_cases b <;> simp [h, Ne.symm h]
      refine Eq.trans (expect_congr rfl fun g _ => ?_) ((ex_pull (V := R) (R := R) id (fun a => by simp [filter_eq']) ![i, j] he fun f => if f 0 = f 1 then (1 : ℝ) else 0).trans ?_)
      · rfl
      rw [← ex_equiv (finTwoArrowEquiv R).symm, ex_prod]
      have : ∀ a : R, (𝔼 b : R, if (finTwoArrowEquiv R).symm (a, b) 0 = (finTwoArrowEquiv R).symm (a, b) 1 then (1 : ℝ) else 0) = 1 / r := fun a => by
        simp [finTwoArrowEquiv, hr]
      simp only [this, Fintype.expect_const]
    simp only [a1]
    rw [expect_sum_comm]
    simp only [expect_sum_comm, a2]
    have : ∀ i : Fin m, (∑ j : Fin m, if i = j then (1 : ℝ) else 1 / r) = 1 + (m - 1) / r := fun i => by
      rw [← add_sum_erase _ _ (mem_univ i), if_pos rfl, sum_congr rfl fun j hj => if_neg (ne_of_mem_erase hj).symm, sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub hm]
      push_cast; ring
    simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have c0 : 0 ≤ (Real.exp (lam * m ^ 2) - 1) / m ^ 2 := div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity))) (by positivity)
  rw [sv, ex_prod, expect_comm]
  refine (ex_le_ex fun g => (left g).trans (mul_le_mul_of_nonneg_left (chord g) (Real.exp_pos _).le)).trans (le_of_eq ?_)
  rw [← mul_expect, expect_add_distrib, ← mul_expect, mean, Fintype.expect_const]

/-- **Cost of one tree**: the message calls alone, times the lists for the success chance `y`. `Al`, `Ar` bound the moments of the two halves, `q s` the chance of
no accepted pair after `s` half-steps. -/
theorem MoU_le [Nonempty V] {x z y : ℝ} (hx : (𝔼 v, if A v then (1 : ℝ) else 0) = x) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hz : 1 ≤ z) (hy : y = 1 - (1 - x) * z) (y0 : 0 < y) (b C : ℕ) (l r : Shp)
    (hb : Bal fun v => res b (π v)) (hc : l.cap = r.cap) (Al Ar : ℕ → ℝ) (hA : ∀ j ≤ l.cap, Mo π res z l j ≤ Al j) (hB : ∀ j ≤ l.cap, Mo π res z r j ≤ Ar j) (q : ℕ → ℝ)
    (hq : ∀ s < l.cap + l.cap, sv (Fin (bins b)) y ((s + 1) / 2) (s / 2) ≤ q s)
    (hG : ∀ s < l.cap + l.cap, z ^ s * (Al ((s + 1) / 2) * Ar (s / 2)) ≤ z ^ (s + 1) * (Al ((s + 1 + 1) / 2) * Ar ((s + 1) / 2))) :
    MoU π res A z (join b C l r) ≤ x * z / y * (Al 0 * Ar 0 + ∑ s ∈ range (l.cap + l.cap), q s *
      (z ^ (s + 1) * (Al ((s + 1 + 1) / 2) * Ar ((s + 1) / 2)) - z ^ s * (Al ((s + 1) / 2) * Ar (s / 2)))) := by
  classical
  have y1 : y ≤ 1 := by rw [hy]; nlinarith
  rw [MoU_eq π res A hx]
  refine (geo_tilt hx1 hz hy y0 _ _ fun m => expect_nonneg fun o _ => by split_ifs <;> positivity).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (geo_mono y0.le y1 _ fun m _ => Mo_join π res z hz b C m l r hb hc Al Ar hA hB (fun s => pT (Fin (bins b)) ((s + 1) / 2) (s / 2) m) (fun _ _ => le_rfl) hG).trans ?_
  rw [geo_lin y _ _ _ _ fun s m => pT (Fin (bins b)) ((s + 1) / 2) (s / 2) m]
  refine add_le_add_right (sum_le_sum fun s hs => mul_le_mul_of_nonneg_right ((geo_pT y1 _ _ _).trans (hq s (mem_range.1 hs))) (sub_nonneg.2 (hG s (mem_range.1 hs)))) _
end

end ShrincsGolfCandidate.Match

/-! ### The real search -/

namespace ShrincsGolfCandidate.S2769.Signer

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Red (asked asked_bind asked_hQuery)
open ShrincsGolfCandidate.S2795.Scheme (hQuery compBlocks compBlocks_bind compBlocks_pure evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.Match (Shp Goodn lzy errG lst vls Mo MoU lzyU tries tauH disc eqr pr TailAt good_fail_of_tail lt_tauH ex_pull ex_equiv ex_le_ex)
open ShrincsGolfCandidate.Match.Shp (Inp Orc)
open scoped ENNReal BigOperators

attribute [local irreducible] merkleNodeOf

section
variable (h : Hash) (c : Ctx)

theorem qs_blocks (h1 : One c) : ∀ (L : Lt) (k i : Nat), ((L.qs c k i).map Query.blocks).sum = L.sz
  | .tip l, k, i => by
    have : ∀ n : Nat, (c.ask k i n (c.lv k i).1 (c.lv k i).2).blocks = 1 := fun n => h1 ..
    simp [Lt.qs, Lt.sz, Function.comp_def, this]
  | .join J a b, k, i => by
    have : ∀ p : Node × Node, (c.ask k i 0 p.1 p.2).blocks = 1 := fun n => h1 ..
    simp [Lt.qs, Lt.sz, Function.comp_def, this, qs_blocks h1 a, qs_blocks h1 b]

/-- The state invariant accounts for the complete log of both children.
This includes every query of a finishing chain, even on a repeated guard.
Only the root itself must have unit cost. -/
theorem try_account (h1 : One c) (A : Judge)
    (rest : Nat → Half → OracleComp HashSpec (Option (VT × VT)))
    {b N : Nat} {tl tr : Tr} {k : Nat} (hw : WFt (.join b N tl tr))
    (hg : Gd h c (.join b N tl tr) k 0) (total : Nat → Nat)
    (st : ∀ {m s : Nat} {H : Half}, Flt h c b tl tr k 0 m s H → Bud.spent h c k H = total s) :
    ∀ (n j m : Nat) (H : Half), Flt h c b tl tr k 0 m (ta h c b tl tr k 0 m) H →
    m + n ≤ (D h c b tl tr k 0).length →
    compBlocks h (tryM c A rest b tl tr k n j H) + Bud.spent h c k H ≤
      (fun T => T + total (ta h c b tl tr k 0 (m + T)))
      (tries A (fun p : Node × Node => h (c.ask k 0 0 p.1 p.2)) (((D h c b tl tr k 0).drop m).take n)) := by
  intro n
  induction n with
  | zero =>
    intro j m H e _
    simp only [tryM, compBlocks_pure, List.take_zero, tries, Nat.add_zero, Nat.zero_add]
    exact (st e).le
  | succ n ih =>
    intro j m H e hm
    obtain ⟨p1, p2⟩ := fill_spec h c (b := b) (next_spec h c tl (k - 1) (2 * 0)) (next_spec h c tr (k - 1) (2 * 0 + 1)) m (tl.cap + tr.cap) H _ e
      (fun s' hs' => (((lt_tauH _ _ _ _ _).1 hs').2).le) (Nat.le_add_right _ _)
    rw [tryM, compBlocks_bind, compBlocks_asked h (fillM _ _ _ _ _)]
    have p3 := (p1.map Query.blocks).sum_eq
    rw [List.map_append, List.sum_append] at p3
    generalize (List.map Query.blocks (asked h (fillM b (nextM c tl (k - 1) (2 * 0)) (nextM c tr (k - 1) (2 * 0 + 1)) (tl.cap + tr.cap) H))).sum = K at p3 ⊢
    generalize evalWithAnswerFn h (fillM b (nextM c tl (k - 1) (2 * 0)) (nextM c tr (k - 1) (2 * 0 + 1)) (tl.cap + tr.cap) H) = y at p2 p3 ⊢
    obtain ⟨ok, ⟨l', r', xs', ys', q'⟩⟩ := y
    change K + Bud.spent h c k H = Bud.spent h c k ⟨l', r', xs', ys', q'⟩ at p3
    rcases p2 with ⟨_, o2, s, f1, f2⟩ | ⟨_, _, _, _, f3⟩
    swap
    · have := f3 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2 hg.1.1 hg.1.2 hg.2.1 hg.2.2.1
      omega
    dsimp only at o2 f1 p3
    obtain ⟨t1, t2, t3⟩ := fl_ta h c f1 o2 f2
    obtain ⟨p, q', rfl⟩ := List.exists_cons_of_ne_nil o2
    have hq := f1.q
    rw [List.drop_eq_getElem_cons (by omega), List.map_cons] at hq
    obtain ⟨hp, hq'⟩ := List.cons.inj hq
    have hD : (D h c b tl tr k 0)[m]? = some (p.1.val, p.2.val) := by
      have a : ((D h c b tl tr k 0).take (m + 1))[m]? = (D h c b tl tr k 0)[m]? := List.getElem?_take_of_lt (Nat.lt_succ_self m)
      have tk : (D h c b tl tr k 0).take (m + 1) = (disc (agree b) (E h c tl (k - 1) (2 * 0)) (E h c tr (k - 1) (2 * 0 + 1)) s).take (m + 1) := take_disc _ _ _ t1 t2
      rw [← a, tk, List.getElem?_take_of_lt (Nat.lt_succ_self m), List.getElem?_eq_getElem (by omega), ← hp]; rfl
    obtain ⟨hm', eD⟩ := List.getElem?_eq_some_iff.1 hD
    rw [List.drop_eq_getElem_cons hm', eD, List.take_succ_cons, tries]
    have fl : Flt h c b tl tr k 0 (m + 1) (ta h c b tl tr k 0 (m + 1)) ⟨l', r', xs', ys', q'⟩ := by
      rw [t3]
      exact ⟨f1.l, f1.r, f1.xs, f1.ys, hq', f1.gx, f1.gy, fun p hp => f1.gq p (List.mem_cons_of_mem _ hp), f1.lx, f1.ly, t2⟩
    change K + Bud.spent h c k H = Bud.spent h c k ⟨l', r', xs', ys', q'⟩ at p3
    have s1 := st fl
    have b1 : (c.ask k 0 0 p.1.val p.2.val).blocks = 1 := h1 ..
    have bq : compBlocks h (hQuery (c.ask k 0 0 p.1.val p.2.val)) = 1 := by rw [compBlocks_asked]; simp [b1]
    dsimp only
    rw [compBlocks_bind, bq, evalWithAnswerFn_hQuery]
    by_cases hA : A (h (c.ask k 0 0 p.1.val p.2.val)) = true
    · simp only [hA, if_true, compBlocks_pure]
      omega
    · simp only [hA, if_false, Bool.false_eq_true]
      have := ih (A.left j (h (c.ask k 0 0 p.1.val p.2.val))) (m + 1) _ fl (by omega)
      dsimp only at this ⊢
      rw [show m + (tries A (fun p : Node × Node => h (c.ask k 0 0 p.1 p.2)) (((D h c b tl tr k 0).drop (m + 1)).take n) + 1) =
        m + 1 + tries A (fun p : Node × Node => h (c.ask k 0 0 p.1 p.2)) (((D h c b tl tr k 0).drop (m + 1)).take n) by omega]
      split_ifs
      · rw [compBlocks_pure]; omega
      · omega

/-- Cost of the two lazy lists after reading s entries in total. -/
def listCharge (tl tr : Tr) (k s : Nat) : Nat :=
  Bud.charge ((Lz h c tl (k-1) 0 ((s+1)/2)).log h c (k-1) 0) +
  Bud.charge ((Lz h c tr (k-1) 1 (s/2)).log h c (k-1) 1)

theorem searchU_log (h1 : One c) (A : Judge)
    {b n : Nat} {tl tr : Tr} {k : Nat} (hw : WFt (.join b n tl tr))
    (hg : Gd h c (.join b n tl tr) k 0) :
    let T := tries A (fun p : Node × Node => h (c.ask k 0 0 p.1 p.2))
      ((D h c b tl tr k 0).take n)
    compBlocks h (fullU c A (.join b n tl tr) k) ≤ T + listCharge h c tl tr k (ta h c b tl tr k 0 T) := by
  obtain ⟨_, _, _, _, i0⟩ := inv_init h c (.join b n tl tr) k 0
  have st : ∀ {m s : Nat} {H : Half}, Flt h c b tl tr k 0 m s H →
      Bud.spent h c k H = listCharge h c tl tr k s := by
    intro m s H e
    rw [Bud.spent, Bud.charge_append, e.l.lt, e.r.lt]
    rfl
  have key := try_account h c h1 A restU hw hg _ st n SKIP_K 0 _ i0
    (by have := hg.2.2.2; omega)
  simp only [List.drop_zero, Nat.zero_add] at key
  exact (Nat.le_add_right _ _).trans key

/-- Calls of the search from a state with `m` used pairs, and what the state has already cost: at most the model, which does not stop at refused words. -/
theorem try_blocks (plain : Plain c) (h1 : One c) (A : Judge) (rest : Nat → Half → OracleComp HashSpec (Option (VT × VT))) {b N : Nat} {tl tr : Tr} {k : Nat} (hw : WFt (.join b N tl tr))
    (hg : Gd h c (.join b N tl tr) k 0) : ∀ (n j m : Nat) (H : Half), Flt h c b tl tr k 0 m (ta h c b tl tr k 0 m) H → m + n ≤ (D h c b tl tr k 0).length →
    compBlocks h (tryM c A rest b tl tr k n j H) + ((lt H.l).sz + (lt H.r).sz) ≤
      (fun T => T + (((ta h c b tl tr k 0 (m + T) + 1) / 2 + lzy merkleNodeOf rsd (shp tl) ((ta h c b tl tr k 0 (m + T) + 1) / 2) (orcT h c tl (k - 1) (2 * 0)).1) +
        (ta h c b tl tr k 0 (m + T) / 2 + lzy merkleNodeOf rsd (shp tr) (ta h c b tl tr k 0 (m + T) / 2) (orcT h c tr (k - 1) (2 * 0 + 1)).1)))
      (tries A (fun p : Node × Node => h (c.ask k 0 0 p.1 p.2)) (((D h c b tl tr k 0).drop m).take n)) := by
  -- the cost of a state
  have st : ∀ {m s : Nat} {H : Half}, Flt h c b tl tr k 0 m s H → (lt H.l).sz + (lt H.r).sz =
      ((s + 1) / 2 + lzy merkleNodeOf rsd (shp tl) ((s + 1) / 2) (orcT h c tl (k - 1) (2 * 0)).1) + (s / 2 + lzy merkleNodeOf rsd (shp tr) (s / 2) (orcT h c tr (k - 1) (2 * 0 + 1)).1) :=
    fun e => by rw [e.l.lt, e.r.lt, sz_Lz h c plain e.l, sz_Lz h c plain e.r]
  have pay : ∀ H : Half, Bud.spent h c k H = (lt H.l).sz + (lt H.r).sz := by
    intro H
    simp only [Bud.spent, Bud.charge, List.map_append, List.sum_append,
      Lt.log_plain h c plain, qs_blocks c h1]
  intro n j m H e hm
  rw [← pay]
  exact try_account h c h1 A rest hw hg (fun s =>
    ((s + 1) / 2 + lzy merkleNodeOf rsd (shp tl) ((s + 1) / 2) (orcT h c tl (k - 1) (2 * 0)).1) +
    (s / 2 + lzy merkleNodeOf rsd (shp tr) (s / 2) (orcT h c tr (k - 1) (2 * 0 + 1)).1))
    (fun f => (pay _).trans (st f)) n j m H e hm

/-- **On a good hash the calls are at most those of the model.** -/
theorem searchU_lazy (plain : Plain c) (h1 : One c) (A : Judge) (rest : Nat → Half → OracleComp HashSpec (Option (VT × VT))) {b n : Nat} {tl tr : Tr} {k : Nat} (hw : WFt (.join b n tl tr))
    (hg : Gd h c (.join b n tl tr) k 0) :
    compBlocks h (searchU c A rest (.join b n tl tr) k) ≤ lzyU merkleNodeOf rsd A (shp (.join b n tl tr)) (orcT h c (.join b n tl tr) k 0) := by
  obtain ⟨_, _, _, _, i0⟩ := inv_init h c (.join b n tl tr) k 0
  have key := try_blocks h c plain h1 A rest hw hg n SKIP_K 0 _ i0 (by have := hg.2.2.2; omega)
  have z2 : ∀ t : Tr, (lt (St.init t)).sz = 0 := by
    intro t
    induction t with
    | tip r => rfl
    | join b n l r hl hr => simp [St.init, lt, Lt.sz, hl, hr]
  have eL : lst merkleNodeOf rsd (shp (.join b n tl tr)) (orcT h c (.join b n tl tr) k 0).1 = (D h c b tl tr k 0).take n := by
    rw [D, E_eq h c plain tl, E_eq h c plain tr, agree_eq]; rfl
  have eT : ∀ T, ta h c b tl tr k 0 T = tauH (eqr (rsd b)) (vls merkleNodeOf rsd (shp tl) (orcT h c tl (k - 1) (2 * 0))) (vls merkleNodeOf rsd (shp tr) (orcT h c tr (k - 1) (2 * 0 + 1))) T :=
    fun T => by rw [ta, E_eq h c plain tl, E_eq h c plain tr, agree_eq]
  have eZ : ∀ T, lzy merkleNodeOf rsd (shp (.join b n tl tr)) T (orcT h c (.join b n tl tr) k 0).1 = ta h c b tl tr k 0 T +
      lzy merkleNodeOf rsd (shp tl) ((ta h c b tl tr k 0 T + 1) / 2) (orcT h c tl (k - 1) (2 * 0)).1 +
      lzy merkleNodeOf rsd (shp tr) (ta h c b tl tr k 0 T / 2) (orcT h c tr (k - 1) (2 * 0 + 1)).1 := fun T => by rw [eT]; rfl
  simp only [z2, List.drop_zero, Nat.zero_add, Nat.add_zero] at key
  obtain ⟨T, hT⟩ : ∃ T, tries A (fun p : Node × Node => h (c.ask k 0 0 p.1 p.2)) ((D h c b tl tr k 0).take n) = T := ⟨_, rfl⟩
  have hT' : tries A (orcT h c (.join b n tl tr) k 0).2 (lst merkleNodeOf rsd (shp (.join b n tl tr)) (orcT h c (.join b n tl tr) k 0).1) = T := by rw [eL]; exact hT
  rw [hT] at key
  rw [searchU, lzyU, hT', eZ]
  omega
end

section
variable {α : Type} (c : Ctx)

open Classical in
/-- The functions below the root and the message function are uniform and independent. -/
theorem mean_orcU {t : Tr} {k : Nat} (hc : AskInjAt c t k 0) (hf : Fits t k) {c0 : RCache} (h0 : Fresh c t k c0) (h2 : ∀ x, c0 (iq c t k 0 x) = none) (Q : Finset Query)
    (hQ : ∀ x, cq c t k 0 x ∈ Q) (hQ2 : ∀ x, iq c t k 0 x ∈ Q) (F : Orc Node Ans (shp t) × (Inp Node (shp t) → Ans) → ℝ) :
    (𝔼 g : Q → Ans, F (orcT (extend Q c0 g) c t k 0)) = 𝔼 o, F o := by
  let E := (Equiv.sumArrowEquivProdArrow (Cel (shp t)) (Inp Node (shp t)) Ans).trans ((ce (shp t)).prodCongr (Equiv.refl _))
  have he : Function.Injective (Sum.elim (fun x => (⟨cq c t k 0 x, hQ x⟩ : Q)) fun x => ⟨iq c t k 0 x, hQ2 x⟩) := by
    refine Function.Injective.sumElim (fun x y e => cq_inj c t k 0 hc hf (Subtype.ext_iff.1 e)) (fun x y e => iq_inj c t k 0 hc (Subtype.ext_iff.1 e)) fun x y e => ?_
    obtain ⟨j, i', n, a, b, g, g', e1⟩ := cq_at c t k 0 hf x
    obtain ⟨n', a', b', g2, e2⟩ := iq_at c t k 0 y
    have e := Subtype.ext_iff.1 e
    simp only [e1, e2] at e
    have := (hc _ _ _ _ _ _ _ _ _ _ g' g2 e).1
    omega
  rw [← ex_equiv E F, ← ex_pull (V := Ans) id bal_id _ he fun f => F (E f)]
  refine Finset.expect_congr rfl fun g _ => congrArg F ?_
  rw [orcT_eq]
  refine Prod.ext (congrArg (ce (shp t)) (funext fun x => ?_)) (funext fun x => ?_)
  · simp [extend, h0 x, hQ x]
  · simp [extend, h2 x, hQ2 x, E]

theorem ev_orcU {t : Tr} {k : Nat} (hc : AskInjAt c t k 0) (hf : Fits t k) {c0 : RCache} (h0 : Fresh c t k c0) (h2 : ∀ x, c0 (iq c t k 0 x) = none) (Q : Finset Query)
    (hQ : ∀ x, cq c t k 0 x ∈ Q) (hQ2 : ∀ x, iq c t k 0 x ∈ Q) (F : Orc Node Ans (shp t) × (Inp Node (shp t) → Ans) → ℝ) (hF : ∀ o, 0 ≤ F o) :
    expectedValue (tableDraw Q) (fun g => ENNReal.ofReal (F (orcT (extend Q c0 g) c t k 0))) = ENNReal.ofReal (Finset.univ.expect F) := by
  rw [ev_table Q (fun g => F (orcT (extend Q c0 g) c t k 0)) fun _ => hF _]
  congr 1
  exact mean_orcU c hc hf h0 h2 Q hQ hQ2 F

open Classical in
/-- **Cost of one tree without a sent counter**, for any program that does no worse than the model on a good hash and never makes more than `C` calls. -/
theorem V_unsent_of_tail (plain : Plain c) (A : Ans → Bool) (p : OracleComp HashSpec α) {t : Tr} {k C : Nat} (hc : AskInjAt c t k 0) (hf : Fits t k) (hw : WFt t)
    (ρ : ℝ) (hρ : 1 ≤ ρ) (hb : TailAt merkleNodeOf rsd ρ (shp t))
    (hg : ∀ h : Hash, Gd h c t k 0 → compBlocks h p ≤ lzyU merkleNodeOf rsd A (shp t) (orcT h c t k 0)) (hh : ∀ h : Hash, compBlocks h p ≤ C) {c0 : RCache}
    (h0 : Fresh c t k c0) (h2 : ∀ x, c0 (iq c t k 0 x) = none) (z : ℝ) (hz : 1 ≤ z) :
    V (ENNReal.ofReal z) p c0 ≤ ENNReal.ofReal (MoU merkleNodeOf rsd A z (shp t) + ρ * errG (1 / 2 ^ 126) (shp t) * z ^ C) := by
  have z0 : 0 ≤ z := by linarith
  set Q := footprint (countBlocks p) ∪ (Finset.univ.image (cq c t k 0) ∪ Finset.univ.image (iq c t k 0))
  set N : Orc Node Ans (shp t) × (Inp Node (shp t) → Ans) → ℝ := fun o => (if Goodn merkleNodeOf rsd (shp t) o.1 then z ^ lzyU merkleNodeOf rsd A (shp t) o else 0) +
    (if ¬ Goodn merkleNodeOf rsd (shp t) o.1 then 1 else 0) * z ^ C
  unfold V
  rw [ev_run (countBlocks p) Q Finset.subset_union_left c0 fun r => ENNReal.ofReal z ^ r.2]
  refine le_trans (expectedValue_mono _ fun g => ?_) ((ev_orcU c hc hf h0 h2 Q (fun x => Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))))
    (fun x => Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))) N fun o => by
      simp only [N]; split_ifs <;> positivity).le.trans (ENNReal.ofReal_le_ofReal ?_))
  · rw [evalWithAnswerFn_countBlocks, ← ENNReal.ofReal_pow z0]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [N]
    by_cases g1 : Goodn merkleNodeOf rsd (shp t) (orcT (extend Q c0 g) c t k 0).1
    · simp only [g1, if_true, not_true, if_false, zero_mul, add_zero]
      exact pow_le_pow_right₀ hz (hg _ ((Gd_iff _ c plain t k 0).2 g1))
    · simp only [g1, if_false, not_false_iff, if_true, one_mul, zero_add]
      exact pow_le_pow_right₀ hz (hh _)
  · simp only [N]
    rw [Finset.expect_add_distrib, ← Finset.expect_mul]
    refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_)
      (good_fail_of_tail merkleNodeOf rsd (1 / 2 ^ 126) share_merkle ρ hρ (shp t) hw.shp hb)) (by positivity))
    · rw [MoU]
    · rw [ShrincsGolfCandidate.Match.ex_prod, pr]
      exact Finset.expect_congr rfl fun o _ => by by_cases g : Goodn merkleNodeOf rsd (shp t) o <;> simp [g]

theorem V_unsent_le (plain : Plain c) (A : Ans → Bool) (p : OracleComp HashSpec α) {t : Tr} {k C : Nat} (hc : AskInjAt c t k 0) (hf : Fits t k) (hw : WFt t) (hb : Bits t)
    (hg : ∀ h : Hash, Gd h c t k 0 → compBlocks h p ≤ lzyU merkleNodeOf rsd A (shp t) (orcT h c t k 0)) (hh : ∀ h : Hash, compBlocks h p ≤ C) {c0 : RCache}
    (h0 : Fresh c t k c0) (h2 : ∀ x, c0 (iq c t k 0 x) = none) (z : ℝ) (hz : 1 ≤ z) :
    V (ENNReal.ofReal z) p c0 ≤ ENNReal.ofReal (MoU merkleNodeOf rsd A z (shp t) + errG (1 / 2 ^ 126) (shp t) * z ^ C) := by
  simpa only [one_mul] using
    V_unsent_of_tail c plain A p hc hf hw 1 le_rfl hb.bal.tail hg hh h0 h2 z hz

/-- **The real search**: `searchU` with any second phase `rest` that keeps the hard cap `C`. `MoU_le` bounds `MoU`. -/
theorem V_searchU_le (plain : Plain c) (h1 : One c) (A : Judge) (rest : Nat → Half → OracleComp HashSpec (Option (VT × VT))) {b n : Nat} {tl tr : Tr} {k C : Nat} (hc : AskInjAt c (.join b n tl tr) k 0)
    (hf : Fits (.join b n tl tr) k) (hw : WFt (.join b n tl tr)) (hb : Bits (.join b n tl tr)) (hh : ∀ h : Hash, compBlocks h (searchU c A rest (.join b n tl tr) k) ≤ C) {c0 : RCache}
    (h0 : ∀ k' i n a b, c0 (c.ask k' i n a b) = none) (z : ℝ) (hz : 1 ≤ z) :
    V (ENNReal.ofReal z) (searchU c A rest (.join b n tl tr) k) c0 ≤
      ENNReal.ofReal (MoU merkleNodeOf rsd A z (shp (.join b n tl tr)) + errG (1 / 2 ^ 126) (shp (.join b n tl tr)) * z ^ C) :=
  V_unsent_le c plain A _ hc hf hw hb (fun h hg => searchU_lazy h c plain h1 A rest hw hg) hh (BudU.fresh_at h0 _ k) (fun _ => h0 ..) z hz

end

end ShrincsGolfCandidate.S2769.Signer
