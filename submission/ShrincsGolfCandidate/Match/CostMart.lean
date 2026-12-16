-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CostLevel

/-! A stopped pair-count bound for the existing cost cells. -/

open Finset BigOperators
namespace ShrincsGolfCandidate.Match.Cost.Mart
open Pair

noncomputable section

/-- Product of the two prefix lengths. -/
def prodAt (s : ℕ) : ℝ := ((s + 1) / 2 : ℕ) * ((s / 2 : ℕ) : ℝ)

/-- Expectation against n independent trials of success probability 1/c. -/
def binMean (c : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | n+1, f => binMean c n (fun k => f k + (f (k+1) - f k) / c)

variable {R : Type} [DecidableEq R]

def hits {j : ℕ} (x : R) (g : Fin j → R) : ℕ :=
  ∑ r, if x = g r then 1 else 0

def cut {i n : ℕ} (h : i ≤ n) (f : Fin n → R) (r : Fin i) : R := f (Fin.castLE h r)

private lemma rect {i j t n m : ℕ} (hi : i ≤ n) (hj : j ≤ m)
    (a : (t+1)/2 = i) (b : t/2 = j) (f : Fin n → R) (g : Fin m → R) :
    cntP t f g = cnt (cut hi f) (cut hj g) := by
  subst i
  subst j
  exact cntP_eq hi hj f g

private lemma cnt_sum {n m : ℕ} (f : Fin n → R) (g : Fin m → R) :
    cnt f g = ∑ i, ∑ j, if f i = g j then 1 else 0 := by
  rw [← Fintype.sum_prod_type' (f := fun i j => if f i = g j then (1 : ℕ) else 0),
    sum_boole]
  rfl

private lemma flip_cnt {n m : ℕ} (f : Fin n → R) (g : Fin m → R) :
    cnt f g = cnt g f := by
  rw [cnt_sum, cnt_sum, sum_comm]
  simp only [eq_comm]

variable [Fintype R] [Nonempty R]

private lemma extend {i j n m : ℕ} (hi : i+1 ≤ n) (hj : j ≤ m) (F : ℕ → ℕ → ℝ) :
    (𝔼 f : Fin n → R, 𝔼 g : Fin m → R,
      F (cnt (cut (show i ≤ n by omega) f) (cut hj g)) (cnt (cut hi f) (cut hj g))) =
    𝔼 f : Fin i → R, 𝔼 g : Fin j → R, 𝔼 x : R, F (cnt f g) (cnt f g + hits x g) := by
  let L := fun (f : Fin (i+1) → R) (g : Fin j → R) =>
    F (cnt (fun k : Fin i => f k.castSucc) g) (cnt f g)
  change (𝔼 f, 𝔼 g, L (cut hi f) (cut hj g)) = _
  refine (ex_pre hi (fun f => 𝔼 g : Fin m → R, L f (cut hj g))).trans ?_
  have hpre (f : Fin (i+1) → R) : (𝔼 g, L f (cut hj g)) = 𝔼 g, L f g :=
    ex_pre hj (L f)
  simp only [hpre]
  rw [← ex_equiv (Fin.snocEquiv fun _ : Fin (i+1) => R), ex_prod, expect_comm]
  refine expect_congr rfl fun f _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun g _ => expect_congr rfl fun x _ => ?_
  change L (Fin.snoc (α := fun _ => R) f x) g = _
  unfold L
  simp only [Fin.snoc_castSucc]
  rw [cnt_sum (Fin.snoc (α := fun _ => R) f x), Fin.sum_univ_castSucc, cnt_sum f]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, hits]

abbrev Draw (R : Type) (N : ℕ) := (Fin ((N+1)/2) → R) × (Fin (N/2) → R)

def D {N : ℕ} (p : Draw R N) (t : ℕ) := cntP t p.1 p.2

/-- Reorient the two lists so that the newest entry is appended on the left. -/
private lemma step {N t : ℕ} (ht : t < N) (F : ℕ → ℕ → ℝ) :
    (𝔼 p : Draw R N, F (D p t) (D p (t+1))) =
    𝔼 f : Fin (t/2) → R, 𝔼 g : Fin ((t+1)/2) → R, 𝔼 x : R,
      F (cnt f g) (cnt f g + hits x g) := by
  unfold D
  rw [ex_prod]
  by_cases he : t % 2 = 0
  · refine Eq.trans ?_ (extend (R := R) (i := t/2) (j := (t+1)/2)
      (n := (N+1)/2) (m := N/2) (by omega) (by omega) F)
    refine expect_congr rfl fun f _ => expect_congr rfl fun g _ => ?_
    exact congrArg₂ F (rect _ _ (by omega) (by omega) f g)
      (rect _ _ (by omega) (by omega) f g)
  · rw [expect_comm]
    refine Eq.trans ?_ (extend (R := R) (i := t/2) (j := (t+1)/2)
      (n := N/2) (m := (N+1)/2) (by omega) (by omega) F)
    refine expect_congr rfl fun g _ => expect_congr rfl fun f _ => ?_
    rw [flip_cnt (cut _ g), flip_cnt (cut _ g)]
    exact congrArg₂ F (rect _ _ (by omega) (by omega) f g)
      (rect _ _ (by omega) (by omega) f g)

omit [Nonempty R] in
private lemma hit_mean {j : ℕ} (g : Fin j → R) :
    (𝔼 x : R, (hits x g : ℝ)) = j / (Fintype.card R : ℝ) := by
  simp only [hits, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [expect_sum_comm]
  simp only [ex_hit, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma hit_law (x : R) (j : ℕ) (F : ℕ → ℝ) :
    (𝔼 g : Fin j → R, F (hits x g)) = binMean (Fintype.card R) j F := by
  induction j generalizing F with
  | zero => simp [hits, binMean]
  | succ j ih =>
    rw [ex_cons j, expect_comm, binMean, ← ih]
    refine expect_congr rfl fun g _ => ?_
    have aux (v : R) : F (hits x (Fin.cons v g)) =
        F (hits x g) + (if v = x then (1 : ℝ) else 0) *
          (F (hits x g+1) - F (hits x g)) := by
      unfold hits
      rw [Fin.sum_univ_succ]
      by_cases h : v = x
      · subst v
        simp [add_comm]
      · simp [h, Ne.symm h]
    simp only [aux]
    rw [expect_add_distrib, Fintype.expect_const, ← expect_mul, ex_hit]
    ring

private lemma prod_step (t : ℕ) :
    prodAt (t+1) - prodAt t = (((t+1)/2 : ℕ) : ℝ) := by
  unfold prodAt
  rw [show (t+1+1)/2 = t/2+1 by omega]
  push_cast
  ring

private lemma drift {N t : ℕ} (ht : t < N) (T : ℕ) :
    (𝔼 p : Draw R N, (if t < used N T p then (1 : ℝ) else 0) *
      ((prodAt (t+1) - Fintype.card R * (D p (t+1) : ℝ)) -
       (prodAt t - Fintype.card R * (D p t : ℝ)))) = 0 := by
  let c : ℝ := Fintype.card R
  let F := fun a b : ℕ => (if a < T then (1 : ℝ) else 0) *
    ((prodAt (t+1) - c*b) - (prodAt t - c*a))
  have h : (𝔼 p : Draw R N, F (D p t) (D p (t+1))) = 0 := by
    rw [step ht]
    have h0 (a : ℕ) (g : Fin ((t+1)/2) → R) :
        (𝔼 x : R, F a (a + hits x g)) = 0 := by
      have hc : (Fintype.card R : ℝ) ≠ 0 := by positivity
      have e (x : R) : F a (a + hits x g) = (if a < T then (1 : ℝ) else 0) *
          ((prodAt (t+1) - prodAt t) - c * hits x g) := by
        unfold F
        push_cast
        ring
      simp only [e]
      rw [← mul_expect, expect_sub_distrib, Fintype.expect_const, ← mul_expect,
        hit_mean, prod_step]
      simp [c, mul_div_cancel₀ _ hc]
    simp only [h0, Finset.expect_const_zero]
  refine Eq.trans ?_ h
  refine expect_congr rfl fun p _ => ?_
  simp only [lt_used, ht, true_and, F, D, c]

omit [Fintype R] [Nonempty R] in
private lemma cap {N T : ℕ} (p : Draw R N) : used N T p ≤ N :=
  (card_filter_le _ _).trans (card_range _).le

/-- Stop the compensated pair count at the target, including exhaustion. -/
theorem stopped (N T : ℕ) :
    (𝔼 p : Draw R N, prodAt (used N T p)) =
      Fintype.card R * (𝔼 p : Draw R N, (D p (used N T p) : ℝ)) := by
  let M := fun (p : Draw R N) (s : ℕ) => prodAt s - Fintype.card R * (D p s : ℝ)
  have init (p : Draw R N) : M p 0 = 0 := by simp [M, prodAt, D, cntP]
  rw [← sub_eq_zero, mul_expect, ← expect_sub_distrib]
  change (𝔼 p : Draw R N, M p (used N T p)) = 0
  rw [expect_congr rfl (fun p _ => abel (M p) N _ (cap p)), expect_add_distrib,
    expect_sum_comm]
  simp only [init, Finset.expect_const_zero, zero_add]
  exact sum_eq_zero fun t ht => drift (mem_range.mp ht) T

/-- Unconditional charge for the step from t to t+1. -/
def charge (c : ℝ) (a : ℕ → ℝ) (t : ℕ) : ℝ :=
  binMean c ((t+1)/2) (fun k => max ((k : ℝ) - a (t+1)) 0)

def excess {N : ℕ} (a : ℕ → ℝ) (p : Draw R N) (t : ℕ) : ℝ :=
  max ((D p (t+1) : ℝ) - D p t - a (t+1)) 0

theorem over_mean {N t : ℕ} (ht : t < N) (a : ℕ → ℝ) :
    (𝔼 p : Draw R N, excess a p t) = charge (Fintype.card R) a t := by
  refine (step (R := R) ht (fun i j => max ((j : ℝ) - i - a (t+1)) 0)).trans ?_
  simp only [Nat.cast_add, add_sub_cancel_left]
  have e (x : R) : (𝔼 g : Fin ((t+1)/2) → R, max ((hits x g : ℝ) - a (t+1)) 0) =
      charge (Fintype.card R) a t :=
    hit_law x _ (fun k => max ((k : ℝ) - a (t+1)) 0)
  rw [Fintype.expect_const, expect_comm]
  simp only [e, Fintype.expect_const]

omit [Fintype R] [Nonempty R] in
private lemma path {N T : ℕ} (hN : 0 < N) (hT : 0 < T) (p : Draw R N)
    (a G : ℕ → ℝ) (H β c : ℝ) (hβ : 0 ≤ β) (hc : 0 ≤ c)
    (hG : ∀ s, 0 < s → s ≤ N → G s - β * prodAt s + β * c * a s ≤ H) :
    G (used N T p) - β * (prodAt (used N T p) - c * D p (used N T p)) ≤
      H + β * c * ((T : ℝ) - 1 + ∑ t ∈ range N, excess a p t) := by
  have hu := cap (T := T) p
  have hp : 0 < used N T p := (lt_used p).2 ⟨hN, by simpa [cntP] using hT⟩
  generalize he : used N T p = s at hu hp ⊢
  cases s with
  | zero => omega
  | succ t =>
    have hprev : D p t < T := ((lt_used (T := T) (t := t) p).1 (by omega)).2
    have h1 : (D p t : ℝ) + 1 ≤ T := by exact_mod_cast Nat.succ_le_of_lt hprev
    have h2 : (D p (t+1) : ℝ) - D p t - a (t+1) ≤ ∑ j ∈ range N, excess a p j :=
      (le_max_left _ 0).trans (single_le_sum (f := excess a p)
        (fun _ _ => le_max_right _ _) (mem_range.2 (by omega)))
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (mul_nonneg hβ hc)
    linarith only [h3, hG (t+1) hp hu]

/-- A single affine majorant bounds the whole cell. -/
theorem rhsM_mart {N b T : ℕ} (hN : 0 < N) (hT : 0 < T)
    (a G : ℕ → ℝ) (H β : ℝ) (hβ : 0 ≤ β)
    (hG : ∀ s, 0 < s → s ≤ N →
      G s - β * prodAt s + β * (bins b : ℝ) * a s ≤ H) :
    rhsM N b G T ≤ H + β * (bins b : ℝ) *
      ((T : ℝ) - 1 + ∑ t ∈ range N, charge (bins b) a t) := by
  have hb : (0 : ℝ) < bins b := by exact_mod_cast bins_pos b
  have h := ex_le_ex (fun p : Draw (Fin (bins b)) N =>
    path hN hT p a G H β (bins b) hβ (by positivity) hG)
  rw [expect_sub_distrib, ← mul_expect, expect_sub_distrib, ← mul_expect, stopped,
    expect_add_distrib, Fintype.expect_const, ← mul_expect, expect_add_distrib,
    Fintype.expect_const, expect_sum_comm, ex_used] at h
  simp only [Fintype.card_fin, sub_self, mul_zero,
    sub_zero] at h
  have e (t : ℕ) (ht : t ∈ range N) :
      (𝔼 p : Draw (Fin (bins b)) N, excess a p t) = charge (bins b) a t := by
    rw [over_mean (mem_range.mp ht), Fintype.card_fin]
  rw [sum_congr rfl e] at h
  simpa only [rhsM, prM, mul_comm] using h

theorem rhs_mart {N b T : ℕ} (hN : 0 < N) (hT : 0 < T)
    (a G : ℕ → ℝ) (H β : ℝ) (hβ : 0 ≤ β)
    (hG : ∀ s, 0 < s → s ≤ N →
      G s - β * prodAt s + β * (2 : ℝ)^b * a s ≤ H) :
    rhs N b G T ≤ H + β * (2 : ℝ)^b *
      ((T : ℝ) - 1 + ∑ t ∈ range N, charge (2^b) a t) := by
  have he : bins (2^b) = 2^b := if_neg (by positivity)
  have hg : ∀ s, 0 < s → s ≤ N →
      G s - β * prodAt s + β * (bins (2^b) : ℝ) * a s ≤ H := by simpa [he] using hG
  simpa only [rhsM, prM_pow, rhs, he, Nat.cast_pow, Nat.cast_ofNat] using rhsM_mart hN hT a G H β hβ hg

end
end ShrincsGolfCandidate.Match.Cost.Mart

/-! Exponential certificates for the binomial overshoot of a single step.
Each step may use a different base and a different integer threshold. -/
open Finset
namespace ShrincsGolfCandidate.Match.Cost.Mart

private lemma bin_le {c q : ℝ} (hc : 1 ≤ c) (n : ℕ)
    (f : ℕ → ℝ) (v : ℝ) (hf : ∀ k, f k ≤ v * q^k) :
    binMean c n f ≤ v * ((c + q - 1) / c)^n := by
  induction n generalizing f v with
  | zero => simpa [binMean] using hf 0
  | succ n ih =>
    have c0 : 0 < c := by linarith
    rw [binMean, pow_succ', ← mul_assoc]
    apply ih
    intro k
    have h1 := mul_le_mul_of_nonneg_left (hf k) (sub_nonneg.mpr hc)
    have h2 := hf (k+1)
    rw [pow_succ] at h2
    field_simp
    linarith only [h1,h2]

private lemma excess_pow {a q : ℕ} (hq : 2 ≤ q) (k : ℕ) :
    max ((k : ℝ) - a) 0 ≤ (1 / (q : ℝ)^(a+1)) * (q : ℝ)^k := by
  have q2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have q0 : (0 : ℝ) < q := by linarith
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  rcases le_or_gt k a with h|h
  · rw [max_eq_right (sub_nonpos.mpr (by exact_mod_cast h)), zero_mul]
    positivity
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt h
  clear h
  have step : (j : ℝ) + 1 ≤ (q : ℝ)^j := by
    induction j with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, Nat.cast_succ]
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
  rw [show a + j + 1 = a + 1 + j by omega, pow_add _ (a+1) j, Nat.cast_add, Nat.cast_add,
    Nat.cast_one, show (a : ℝ) + 1 + j - a = j + 1 by ring, max_eq_left (by positivity),
    mul_comm]
  exact mul_le_mul_of_nonneg_left step (by positivity)

def tailOK (N c n a q : ℕ) : Bool :=
  Nat.ble 2 q && Nat.ble (N * (c + q - 1)^n) (q^(a+1) * c^n)

lemma tail_ok {N c n a q : ℕ} (hN : 0 < N) (hc : 1 ≤ c)
    (h : tailOK N c n a q = true) :
    binMean c n (fun k => max ((k : ℝ) - a) 0) ≤ 1 / (N : ℝ) := by
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  have hq : 2 ≤ q := Nat.le_of_ble_eq_true h1
  have hn : N * (c + q - 1)^n ≤ q^(a+1) * c^n := Nat.le_of_ble_eq_true h2
  have hq0 : 0 < q := by omega
  have hc0 : 0 < c := hc
  refine (bin_le (q := (q : ℝ)) (by exact_mod_cast hc) n _ _
    (excess_pow hq)).trans ?_
  have h' : (N : ℝ) * ((c + q - 1 : ℕ) : ℝ)^n ≤ (q : ℝ)^(a+1) * (c : ℝ)^n :=
    by exact_mod_cast hn
  rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at h'
  rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity),
      one_mul, one_mul, mul_comm]
  exact h'

/-- Two bytes per prefix, low byte for the threshold, high byte for the base. -/
def entry (w s : ℕ) := Nat.shiftRight w (16 * s)
def cutAt (w s : ℕ) := entry w s % 256
def baseAt (w s : ℕ) := entry w s / 256 % 256

theorem chargesM {N b w : ℕ} (hN : 0 < N)
    (h : ∀ s, 0 < s → s ≤ N → tailOK N (bins b) (s/2) (cutAt w s) (baseAt w s) = true) :
    ∑ t ∈ range N, charge (bins b) (fun s => cutAt w s) t ≤ 1 := by
  have hn : (N : ℝ) ≠ 0 := by positivity
  refine (sum_le_sum (g := fun _ => 1 / (N : ℝ)) ?_).trans ?_
  · intro t ht
    have hh := tail_ok hN (bins_pos b)
      (h (t+1) (by omega) (mem_range.mp ht))
    exact hh
  · simp [hn]

theorem charges {N b w : ℕ} (hN : 0 < N)
    (h : ∀ s, 0 < s → s ≤ N → tailOK N (2^b) (s/2) (cutAt w s) (baseAt w s) = true) :
    ∑ t ∈ range N, charge (2^b) (fun s => cutAt w s) t ≤ 1 := by
  have hn : (N : ℝ) ≠ 0 := by positivity
  refine (sum_le_sum (g := fun _ => 1 / (N : ℝ)) ?_).trans ?_
  · intro t ht
    have hh := tail_ok hN (Nat.one_le_pow b 2 (by decide))
      (h (t+1) (by omega) (mem_range.mp ht))
    push_cast at hh
    exact hh
  · simp [hn]

end ShrincsGolfCandidate.Match.Cost.Mart
