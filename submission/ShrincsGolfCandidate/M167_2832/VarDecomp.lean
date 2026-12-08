import ShrincsGolfCandidate.Fable.T1.NegAssoc
import VCVio.OracleComp.ProbComp
import VCVio.EvalDist.Expectation

/-!
# `M167_2832` Self-Contained `ProbComp` Thinning & Second-Moment Decomposition (`VarDecomp.lean`)

Zero `PairDP` / `RhoB2` / `MaxFormBound` dependencies — imports only `Fable.T1.NegAssoc` and `VCVio`.
Provides:
- `digestD posD bd`, `bodiesAt`, `cfun`, `covDen`, `cover1`, `pairCover`, `cover1R`, `pairCoverR`.
- `mean_covDen_eq`: `expectedValue (sampleList (digestD posD bd) n) (covDen posD bd cov) = ENNReal.ofReal (avg (1 / |Pos|) n (cover1R bd cov))`.
- `secondMoment_covDen_le`:
  `expectedValue (sampleList (digestD posD bd) n) (fun t => covDen posD bd cov t ^ 2) ≤ ENNReal.ofReal ((avg (1 / |Pos|) n (cover1R bd cov)) ^ 2 + (1 / |Pos|) * avg (1 / |Pos|) n (pairCoverR bd cov))`.
- `ev_sampleList_map`, `ev_tape_eq_of_rec`.
-/

namespace ShrincsGolfCandidate.M167_2832.VarDecomp

open OracleComp OracleComp.EvalDist
open ShrincsGolfCandidate.Fable.T1.NegAssoc (avg avg2 avg2_le_mul)
open scoped ENNReal

set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

/-! ### 0. `ProbComp` Expectation Helpers -/

noncomputable def ind (P : Prop) : ℝ≥0∞ := by classical exact if P then 1 else 0

theorem ind_le_one (P : Prop) : ind P ≤ 1 := by unfold ind; split_ifs <;> simp

theorem ind_mono {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  unfold ind; split_ifs with hp hq <;> simp_all

theorem ind_false {P : Prop} (h : ¬ P) : ind P = 0 := by unfold ind; simp [h]

theorem probFailure_probComp {α : Type} (mx : ProbComp α) : Pr[⊥ | mx] = 0 := by simp

theorem ev_const' {α : Type} (mx : ProbComp α) (c : ℝ≥0∞) : expectedValue mx (fun _ => c) = c :=
  expectedValue_const (probFailure_probComp mx) c

theorem ev_const_mul {α : Type} (mx : ProbComp α) (c : ℝ≥0∞) (g : α → ℝ≥0∞) :
    expectedValue mx (fun x => c * g x) = c * expectedValue mx g := by
  rw [show (fun x => c * g x) = fun x => g x * c from funext fun x => mul_comm _ _,
    expectedValue_mul_const, mul_comm]

theorem ev_comm {α β : Type} (mx : ProbComp α) (my : ProbComp β) (f : α → β → ℝ≥0∞) :
    expectedValue mx (fun x => expectedValue my (fun y => f x y)) =
      expectedValue my (fun y => expectedValue mx (fun x => f x y)) := by
  simp only [expectedValue_def, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun y => tsum_congr fun x => by ring

def sampleList {D : Type} (dist : ProbComp D) : ℕ → ProbComp (List D)
  | 0 => pure []
  | n + 1 => do
      let x ← dist
      let xs ← sampleList dist n
      pure (x :: xs)

theorem ev_sampleList_zero {D : Type} (dist : ProbComp D) (g : List D → ℝ≥0∞) :
    expectedValue (sampleList dist 0) g = g [] := by
  simp only [sampleList, expectedValue_pure]

theorem ev_sampleList_succ {D : Type} (dist : ProbComp D) (n : ℕ) (g : List D → ℝ≥0∞) :
    expectedValue (sampleList dist (n + 1)) g =
      expectedValue dist (fun x => expectedValue (sampleList dist n) (fun xs => g (x :: xs))) := by
  simp only [sampleList, expectedValue_bind, expectedValue_pure]

theorem ev_tape_eq_of_rec {D : Type} (dist : ProbComp D) (tape : ℕ → ProbComp (List D))
    (h0 : tape 0 = pure [])
    (hs : ∀ n, tape (n + 1) = dist >>= fun x => tape n >>= fun xs => pure (x :: xs)) :
    ∀ n (g : List D → ℝ≥0∞), expectedValue (tape n) g = expectedValue (sampleList dist n) g
  | 0, g => by rw [h0, ev_sampleList_zero, expectedValue_pure]
  | n + 1, g => by
      rw [hs, ev_sampleList_succ]
      simp only [expectedValue_bind, expectedValue_pure]
      congr 1; funext x
      exact ev_tape_eq_of_rec dist tape h0 hs n _

theorem ev_snoc {B : Type} (bd : ProbComp B) :
    ∀ (k : ℕ) (φ : List B → ℝ≥0∞),
      expectedValue (sampleList bd k) (fun pre => expectedValue bd (fun b => φ (pre ++ [b]))) =
        expectedValue (sampleList bd (k + 1)) φ
  | 0, φ => by simp only [ev_sampleList_zero, ev_sampleList_succ, List.nil_append]
  | k + 1, φ => by
      rw [ev_sampleList_succ, ev_sampleList_succ bd (k + 1)]
      congr 1; funext x
      simp only [List.cons_append]
      exact ev_snoc bd k (fun l => φ (x :: l))

theorem ev_sampleList_map {D D' : Type} (d : ProbComp D) (f : D → D') :
    ∀ (n : ℕ) (G : List D' → ℝ≥0∞),
      expectedValue (sampleList (f <$> d) n) G = expectedValue (sampleList d n) (fun t => G (t.map f))
  | 0, G => by simp only [ev_sampleList_zero, List.map_nil]
  | n + 1, G => by
      rw [ev_sampleList_succ, ev_sampleList_succ, expectedValue_map]
      congr 1; funext x
      rw [ev_sampleList_map d f n]
      simp only [List.map_cons]

/-! ### 1. First-Trial Recursions in `ℝ≥0∞` and Real Bridges -/

noncomputable def eAvg1 (a c : ℝ≥0∞) : ℕ → (ℕ → ℝ≥0∞) → ℝ≥0∞
  | 0, f => f 0
  | n + 1, f => a * eAvg1 a c n (fun k => f (k + 1)) + c * eAvg1 a c n f

noncomputable def eAvg2 (a c : ℝ≥0∞) : ℕ → (ℕ → ℝ≥0∞) → (ℕ → ℝ≥0∞) → ℝ≥0∞
  | 0, g, h => g 0 * h 0
  | n + 1, g, h =>
      a * eAvg2 a c n (fun k => g (k + 1)) h + a * eAvg2 a c n g (fun k => h (k + 1)) + c * eAvg2 a c n g h

theorem avg_nonneg' {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (n : ℕ) {f : ℕ → ℝ}, (∀ k, 0 ≤ f k) → 0 ≤ avg p n f
  | 0, _, hf => hf 0
  | n + 1, f, hf => by
      simp only [avg]
      exact add_nonneg (mul_nonneg hp0 (avg_nonneg' hp0 hp1 n fun k => hf (k + 1)))
        (mul_nonneg (sub_nonneg.mpr hp1) (avg_nonneg' hp0 hp1 n hf))

theorem avg2_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p + p ≤ 1) :
    ∀ (n : ℕ) (g h : ℕ → ℝ), (∀ k, 0 ≤ g k) → (∀ k, 0 ≤ h k) → 0 ≤ avg2 p p n g h
  | 0, g, h, hg, hh => mul_nonneg (hg 0) (hh 0)
  | n + 1, g, h, hg, hh => by
      simp only [avg2]
      have h1 := avg2_nonneg hp0 hp1 n (fun k => g (k + 1)) h (fun k => hg (k + 1)) hh
      have h2 := avg2_nonneg hp0 hp1 n g (fun k => h (k + 1)) hg (fun k => hh (k + 1))
      have h3 := avg2_nonneg hp0 hp1 n g h hg hh
      have hc : 0 ≤ 1 - p - p := by linarith
      positivity

theorem eAvg1_ofReal {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (n : ℕ) (f : ℕ → ℝ), (∀ k, 0 ≤ f k) →
      eAvg1 (ENNReal.ofReal p) (ENNReal.ofReal (1 - p)) n (fun k => ENNReal.ofReal (f k)) =
        ENNReal.ofReal (avg p n f)
  | 0, _, _ => rfl
  | n + 1, f, hf => by
      have h1 := eAvg1_ofReal hp0 hp1 n (fun k => f (k + 1)) (fun k => hf (k + 1))
      have h2 := eAvg1_ofReal hp0 hp1 n f hf
      beta_reduce at h1
      simp only [eAvg1, avg]
      rw [h1, h2, ← ENNReal.ofReal_mul hp0, ← ENNReal.ofReal_mul (sub_nonneg.mpr hp1),
        ← ENNReal.ofReal_add (mul_nonneg hp0 (avg_nonneg' hp0 hp1 n fun k => hf (k + 1)))
          (mul_nonneg (sub_nonneg.mpr hp1) (avg_nonneg' hp0 hp1 n hf))]

theorem eAvg2_ofReal {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p + p ≤ 1) :
    ∀ (n : ℕ) (g h : ℕ → ℝ), (∀ k, 0 ≤ g k) → (∀ k, 0 ≤ h k) →
      eAvg2 (ENNReal.ofReal p) (ENNReal.ofReal (1 - p - p)) n
          (fun k => ENNReal.ofReal (g k)) (fun k => ENNReal.ofReal (h k)) =
        ENNReal.ofReal (avg2 p p n g h)
  | 0, g, h, hg, _ => by simp only [eAvg2, avg2, ENNReal.ofReal_mul (hg 0)]
  | n + 1, g, h, hg, hh => by
      have h1 := eAvg2_ofReal hp0 hp1 n (fun k => g (k + 1)) h (fun k => hg (k + 1)) hh
      have h2 := eAvg2_ofReal hp0 hp1 n g (fun k => h (k + 1)) hg (fun k => hh (k + 1))
      have h3 := eAvg2_ofReal hp0 hp1 n g h hg hh
      beta_reduce at h1 h2
      have hc : 0 ≤ 1 - p - p := by linarith
      have n1 := avg2_nonneg hp0 hp1 n (fun k => g (k + 1)) h (fun k => hg (k + 1)) hh
      have n2 := avg2_nonneg hp0 hp1 n g (fun k => h (k + 1)) hg (fun k => hh (k + 1))
      have n3 := avg2_nonneg hp0 hp1 n g h hg hh
      simp only [eAvg2, avg2]
      rw [h1, h2, h3, ← ENNReal.ofReal_mul hp0, ← ENNReal.ofReal_mul hp0, ← ENNReal.ofReal_mul hc,
        ← ENNReal.ofReal_add (mul_nonneg hp0 n1) (mul_nonneg hp0 n2),
        ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hp0 n1) (mul_nonneg hp0 n2)) (mul_nonneg hc n3)]

/-! ### 2. Position / Body Model -/

section Model

variable {Pos Body : Type} [Fintype Pos] [DecidableEq Pos]

noncomputable def wN (N : ℕ) : ℝ≥0∞ := (N : ℝ≥0∞)⁻¹
noncomputable def c1N (N : ℕ) : ℝ≥0∞ := ((N - 1 : ℕ) : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹
noncomputable def c2N (N : ℕ) : ℝ≥0∞ := ((N - 2 : ℕ) : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹

theorem wN_eq {N : ℕ} (hN : 1 ≤ N) : wN N = ENNReal.ofReal (1 / (N : ℝ)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [wN, one_div, ENNReal.ofReal_inv_of_pos hN0, ENNReal.ofReal_natCast]

theorem c1N_eq {N : ℕ} (hN : 1 ≤ N) : c1N N = ENNReal.ofReal (1 - 1 / (N : ℝ)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN0' : (N : ℝ) ≠ 0 := hN0.ne'
  have e : 1 - 1 / (N : ℝ) = ((N - 1 : ℕ) : ℝ) * (1 / (N : ℝ)) := by
    rw [Nat.cast_sub hN, Nat.cast_one]; field_simp
  rw [e, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ← wN_eq hN]; rfl

theorem c2N_eq {N : ℕ} (hN : 2 ≤ N) : c2N N = ENNReal.ofReal (1 - 1 / (N : ℝ) - 1 / (N : ℝ)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN0' : (N : ℝ) ≠ 0 := hN0.ne'
  have e : 1 - 1 / (N : ℝ) - 1 / (N : ℝ) = ((N - 2 : ℕ) : ℝ) * (1 / (N : ℝ)) := by
    rw [Nat.cast_sub hN]; push_cast; field_simp; try ring
  rw [e, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ← wN_eq (by omega)]; rfl

theorem natCast_mul_wN {N : ℕ} (hN : 1 ≤ N) : (N : ℝ≥0∞) * wN N = 1 :=
  ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top N)

def digestD (posD : ProbComp Pos) (bd : ProbComp Body) : ProbComp (Pos × Body) := do
  let p ← posD
  let b ← bd
  pure (p, b)

def bodiesAt (p : Pos) : List (Pos × Body) → List Body
  | [] => []
  | x :: t => if x.1 = p then x.2 :: bodiesAt p t else bodiesAt p t

noncomputable def cfun (bd : ProbComp Body) (cov : List Body → Body → Prop) (l : List Body) : ℝ≥0∞ :=
  expectedValue bd (fun b => ind (cov l b))

noncomputable def covDen (posD : ProbComp Pos) (bd : ProbComp Body) (cov : List Body → Body → Prop)
    (t : List (Pos × Body)) : ℝ≥0∞ :=
  expectedValue (digestD posD bd) (fun g => ind (cov (bodiesAt g.1 t) g.2))

noncomputable def cover1 (bd : ProbComp Body) (cov : List Body → Body → Prop) (q : ℕ) : ℝ≥0∞ :=
  expectedValue (sampleList bd q) (cfun bd cov)

noncomputable def pairCover (bd : ProbComp Body) (cov : List Body → Body → Prop) (q : ℕ) : ℝ≥0∞ :=
  expectedValue (sampleList bd q) (fun l => cfun bd cov l ^ 2)

theorem cfun_le_one (bd : ProbComp Body) (cov : List Body → Body → Prop) (l : List Body) :
    cfun bd cov l ≤ 1 := expectedValue_le_of_le bd fun _ => ind_le_one _

theorem cover1_le_one (bd : ProbComp Body) (cov : List Body → Body → Prop) (q : ℕ) : cover1 bd cov q ≤ 1 :=
  expectedValue_le_of_le _ fun l => cfun_le_one bd cov l

theorem pairCover_le_one (bd : ProbComp Body) (cov : List Body → Body → Prop) (q : ℕ) :
    pairCover bd cov q ≤ 1 :=
  expectedValue_le_of_le _ fun l => pow_le_one₀ (by simp) (cfun_le_one bd cov l)

theorem covDen_le_one (posD : ProbComp Pos) (bd : ProbComp Body) (cov : List Body → Body → Prop)
    (t : List (Pos × Body)) : covDen posD bd cov t ≤ 1 :=
  expectedValue_le_of_le _ fun _ => ind_le_one _

variable {cov : List Body → Body → Prop}

theorem cfun_cons_ge (bd : ProbComp Body)
    (hmono : ∀ (l l' : List Body) (b : Body), (∀ y ∈ l, y ∈ l') → cov l b → cov l' b)
    (x : Body) (l : List Body) : cfun bd cov l ≤ cfun bd cov (x :: l) :=
  expectedValue_mono bd fun b => ind_mono (hmono l (x :: l) b fun _ hy => List.mem_cons.mpr (Or.inr hy))

theorem cover1_mono (bd : ProbComp Body)
    (hmono : ∀ (l l' : List Body) (b : Body), (∀ y ∈ l, y ∈ l') → cov l b → cov l' b) (q : ℕ) :
    cover1 bd cov q ≤ cover1 bd cov (q + 1) := by
  unfold cover1
  rw [ev_sampleList_succ]
  calc expectedValue (sampleList bd q) (cfun bd cov)
      = expectedValue bd (fun _ => expectedValue (sampleList bd q) (cfun bd cov)) := (ev_const' _ _).symm
    _ ≤ expectedValue bd (fun x => expectedValue (sampleList bd q) (fun xs => cfun bd cov (x :: xs))) :=
        expectedValue_mono bd fun x => expectedValue_mono _ fun l => cfun_cons_ge bd hmono x l

theorem pairCover_mono (bd : ProbComp Body)
    (hmono : ∀ (l l' : List Body) (b : Body), (∀ y ∈ l, y ∈ l') → cov l b → cov l' b) (q : ℕ) :
    pairCover bd cov q ≤ pairCover bd cov (q + 1) := by
  unfold pairCover
  rw [ev_sampleList_succ]
  calc expectedValue (sampleList bd q) (fun l => cfun bd cov l ^ 2)
      = expectedValue bd (fun _ => expectedValue (sampleList bd q) (fun l => cfun bd cov l ^ 2)) :=
        (ev_const' _ _).symm
    _ ≤ expectedValue bd (fun x => expectedValue (sampleList bd q) (fun xs => cfun bd cov (x :: xs) ^ 2)) :=
        expectedValue_mono bd fun x => expectedValue_mono _ fun l =>
          pow_le_pow_left₀ (by simp) (cfun_cons_ge bd hmono x l) 2

theorem cover1_zero (bd : ProbComp Body) (hnil : ∀ b, ¬ cov [] b) : cover1 bd cov 0 = 0 := by
  unfold cover1 cfun
  rw [ev_sampleList_zero]
  simp only [ind_false (hnil _)]
  rw [ev_const']

theorem pairCover_zero (bd : ProbComp Body) (hnil : ∀ b, ¬ cov [] b) : pairCover bd cov 0 = 0 := by
  unfold pairCover cfun
  rw [ev_sampleList_zero]
  simp only [ind_false (hnil _)]
  rw [ev_const']
  simp

noncomputable def pairCoverR (bd : ProbComp Body) (cov : List Body → Body → Prop) (q : ℕ) : ℝ :=
  (pairCover bd cov q).toReal

noncomputable def cover1R (bd : ProbComp Body) (cov : List Body → Body → Prop) (q : ℕ) : ℝ :=
  (cover1 bd cov q).toReal

theorem pairCover_ne_top (bd : ProbComp Body) (q : ℕ) : pairCover bd cov q ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (pairCover_le_one bd cov q)

theorem cover1_ne_top (bd : ProbComp Body) (q : ℕ) : cover1 bd cov q ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (cover1_le_one bd cov q)

theorem pairCoverR_nonneg (bd : ProbComp Body) (q : ℕ) : 0 ≤ pairCoverR bd cov q := ENNReal.toReal_nonneg
theorem cover1R_nonneg (bd : ProbComp Body) (q : ℕ) : 0 ≤ cover1R bd cov q := ENNReal.toReal_nonneg

theorem cover1R_le_one (bd : ProbComp Body) (q : ℕ) : cover1R bd cov q ≤ 1 := by
  have h := ENNReal.toReal_mono ENNReal.one_ne_top (cover1_le_one bd cov q)
  simpa [cover1R] using h

theorem pairCoverR_le_one (bd : ProbComp Body) (q : ℕ) : pairCoverR bd cov q ≤ 1 := by
  have h := ENNReal.toReal_mono ENNReal.one_ne_top (pairCover_le_one bd cov q)
  simpa [pairCoverR] using h

theorem pairCoverR_mono (bd : ProbComp Body)
    (hmono : ∀ (l l' : List Body) (b : Body), (∀ y ∈ l, y ∈ l') → cov l b → cov l' b) :
    Monotone (pairCoverR bd cov) :=
  monotone_nat_of_le_succ fun q =>
    ENNReal.toReal_mono (pairCover_ne_top bd (q + 1)) (pairCover_mono bd hmono q)

theorem cover1R_mono (bd : ProbComp Body)
    (hmono : ∀ (l l' : List Body) (b : Body), (∀ y ∈ l, y ∈ l') → cov l b → cov l' b) :
    Monotone (cover1R bd cov) :=
  monotone_nat_of_le_succ fun q =>
    ENNReal.toReal_mono (cover1_ne_top bd (q + 1)) (cover1_mono bd hmono q)

theorem cover1R_zero (bd : ProbComp Body) (hnil : ∀ b, ¬ cov [] b) : cover1R bd cov 0 = 0 := by
  simp [cover1R, cover1_zero bd hnil]

theorem pairCoverR_zero (bd : ProbComp Body) (hnil : ∀ b, ¬ cov [] b) : pairCoverR bd cov 0 = 0 := by
  simp [pairCoverR, pairCover_zero bd hnil]

end Model

/-! ### 3. Thinning & Second Moment -/

section Thinning

variable {Pos Body : Type} [Fintype Pos] [DecidableEq Pos]

theorem ev_digestD (posD : ProbComp Pos) (bd : ProbComp Body)
    (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹) (F : Pos × Body → ℝ≥0∞) :
    expectedValue (digestD posD bd) F =
      ∑ p, wN (Fintype.card Pos) * expectedValue bd (fun b => F (p, b)) := by
  simp only [digestD, expectedValue_bind, expectedValue_pure]
  rw [expectedValue_def, tsum_fintype]
  simp only [hpos, wN]

theorem sum_split1 (p : Pos) (G : Pos → ℝ≥0∞) (B : ℝ≥0∞) (hG : ∀ p', p' ≠ p → G p' = B) :
    ∑ p', G p' = G p + ((Fintype.card Pos - 1 : ℕ) : ℝ≥0∞) * B := by
  rw [← Finset.add_sum_erase Finset.univ G (Finset.mem_univ p)]
  congr 1
  rw [Finset.sum_congr rfl (fun p' hp' => hG p' (Finset.ne_of_mem_erase hp')), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, nsmul_eq_mul]

theorem sum_split2 (p1 p2 : Pos) (hne : p1 ≠ p2) (G : Pos → ℝ≥0∞) (B : ℝ≥0∞)
    (hG : ∀ p', p' ≠ p1 → p' ≠ p2 → G p' = B) :
    ∑ p', G p' = G p1 + G p2 + ((Fintype.card Pos - 2 : ℕ) : ℝ≥0∞) * B := by
  have hm2 : p2 ∈ Finset.univ.erase p1 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ p2⟩
  rw [← Finset.add_sum_erase Finset.univ G (Finset.mem_univ p1),
    ← Finset.add_sum_erase (Finset.univ.erase p1) G hm2,
    Finset.sum_congr rfl (fun p' hp' => hG p' (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp'))
      (Finset.ne_of_mem_erase hp')),
    Finset.sum_const, Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem (Finset.mem_univ p1),
    Finset.card_univ, nsmul_eq_mul, show Fintype.card Pos - 1 - 1 = Fintype.card Pos - 2 by omega, add_assoc]

noncomputable def H1 (posD : ProbComp Pos) (bd : ProbComp Body) (p : Pos) (φ : List Body → ℝ≥0∞)
    (n : ℕ) : List Body → ℝ≥0∞ :=
  fun pre => expectedValue (sampleList (digestD posD bd) n) (fun t => φ (pre ++ bodiesAt p t))

theorem H1_succ (posD : ProbComp Pos) (bd : ProbComp Body)
    (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹) (p : Pos) (φ : List Body → ℝ≥0∞)
    (n : ℕ) :
    H1 posD bd p φ (n + 1) = fun pre =>
      wN (Fintype.card Pos) * expectedValue bd (fun b => H1 posD bd p φ n (pre ++ [b])) +
        c1N (Fintype.card Pos) * H1 posD bd p φ n pre := by
  funext pre; unfold H1
  rw [ev_sampleList_succ, ev_digestD posD bd hpos,
    sum_split1 p _ (wN (Fintype.card Pos) *
      expectedValue (sampleList (digestD posD bd) n) (fun t => φ (pre ++ bodiesAt p t)))]
  · simp only [bodiesAt, ↓reduceIte, List.append_assoc, List.singleton_append, c1N, wN]
    ring
  · intro p' hp'; simp only [bodiesAt, if_neg hp']; rw [ev_const']

theorem thin1 (posD : ProbComp Pos) (bd : ProbComp Body)
    (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹) (p : Pos) (φ : List Body → ℝ≥0∞) :
    ∀ n k, expectedValue (sampleList bd k) (H1 posD bd p φ n) =
      eAvg1 (wN (Fintype.card Pos)) (c1N (Fintype.card Pos)) n
        (fun j => expectedValue (sampleList bd (k + j)) φ) := by
  intro n
  induction n with
  | zero => intro k; unfold H1; simp only [ev_sampleList_zero, bodiesAt, List.append_nil, eAvg1, Nat.add_zero]
  | succ n ih =>
    intro k
    simp only [H1_succ posD bd hpos]
    rw [expectedValue_add, ev_const_mul, ev_const_mul, ev_snoc bd k (H1 posD bd p φ n), ih (k + 1), ih k]
    have hf : (fun j => expectedValue (sampleList bd (k + 1 + j)) φ) =
        fun j => expectedValue (sampleList bd (k + (j + 1))) φ :=
      funext fun j => by rw [show k + 1 + j = k + (j + 1) by omega]
    rw [hf]; rfl

noncomputable def H2 (posD : ProbComp Pos) (bd : ProbComp Body) (p1 p2 : Pos) (φ ψ : List Body → ℝ≥0∞)
    (n : ℕ) : List Body → List Body → ℝ≥0∞ :=
  fun pre1 pre2 => expectedValue (sampleList (digestD posD bd) n)
    (fun t => φ (pre1 ++ bodiesAt p1 t) * ψ (pre2 ++ bodiesAt p2 t))

theorem H2_succ (posD : ProbComp Pos) (bd : ProbComp Body)
    (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹) (p1 p2 : Pos) (hne : p1 ≠ p2)
    (φ ψ : List Body → ℝ≥0∞) (n : ℕ) :
    H2 posD bd p1 p2 φ ψ (n + 1) = fun pre1 pre2 =>
      wN (Fintype.card Pos) * expectedValue bd (fun b => H2 posD bd p1 p2 φ ψ n (pre1 ++ [b]) pre2) +
        wN (Fintype.card Pos) * expectedValue bd (fun b => H2 posD bd p1 p2 φ ψ n pre1 (pre2 ++ [b])) +
          c2N (Fintype.card Pos) * H2 posD bd p1 p2 φ ψ n pre1 pre2 := by
  funext pre1 pre2; unfold H2
  rw [ev_sampleList_succ, ev_digestD posD bd hpos,
    sum_split2 p1 p2 hne _ (wN (Fintype.card Pos) * expectedValue (sampleList (digestD posD bd) n)
      (fun t => φ (pre1 ++ bodiesAt p1 t) * ψ (pre2 ++ bodiesAt p2 t)))]
  · simp only [bodiesAt, ↓reduceIte, if_neg hne, if_neg (Ne.symm hne),
      List.append_assoc, List.singleton_append, c2N, wN]
    ring
  · intro p' h1 h2; simp only [bodiesAt, if_neg h1, if_neg h2]; rw [ev_const']

theorem thin2 (posD : ProbComp Pos) (bd : ProbComp Body)
    (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹) (p1 p2 : Pos) (hne : p1 ≠ p2)
    (φ ψ : List Body → ℝ≥0∞) :
    ∀ n k1 k2, expectedValue (sampleList bd k1) (fun pre1 =>
        expectedValue (sampleList bd k2) (fun pre2 => H2 posD bd p1 p2 φ ψ n pre1 pre2)) =
      eAvg2 (wN (Fintype.card Pos)) (c2N (Fintype.card Pos)) n
        (fun i => expectedValue (sampleList bd (k1 + i)) φ)
        (fun j => expectedValue (sampleList bd (k2 + j)) ψ) := by
  intro n
  induction n with
  | zero =>
    intro k1 k2
    simp only [H2, ev_sampleList_zero, bodiesAt, List.append_nil, eAvg2, Nat.add_zero]
    simp only [ev_const_mul, expectedValue_mul_const]
  | succ n ih =>
    intro k1 k2
    simp only [H2_succ posD bd hpos p1 p2 hne]
    simp only [expectedValue_add, ev_const_mul]
    have hA1 : expectedValue (sampleList bd k1) (fun pre1 => expectedValue (sampleList bd k2) (fun pre2 =>
          expectedValue bd (fun b => H2 posD bd p1 p2 φ ψ n (pre1 ++ [b]) pre2))) =
        expectedValue (sampleList bd (k1 + 1)) (fun pre1 =>
          expectedValue (sampleList bd k2) (fun pre2 => H2 posD bd p1 p2 φ ψ n pre1 pre2)) := by
      have e : ∀ pre1, expectedValue (sampleList bd k2) (fun pre2 =>
            expectedValue bd (fun b => H2 posD bd p1 p2 φ ψ n (pre1 ++ [b]) pre2)) =
          expectedValue bd (fun b => expectedValue (sampleList bd k2) (fun pre2 =>
            H2 posD bd p1 p2 φ ψ n (pre1 ++ [b]) pre2)) := fun pre1 => ev_comm _ _ _
      simp only [e]
      exact ev_snoc bd k1 (fun l => expectedValue (sampleList bd k2) (fun pre2 => H2 posD bd p1 p2 φ ψ n l pre2))
    have hA2 : expectedValue (sampleList bd k1) (fun pre1 => expectedValue (sampleList bd k2) (fun pre2 =>
          expectedValue bd (fun b => H2 posD bd p1 p2 φ ψ n pre1 (pre2 ++ [b])))) =
        expectedValue (sampleList bd k1) (fun pre1 =>
          expectedValue (sampleList bd (k2 + 1)) (fun pre2 => H2 posD bd p1 p2 φ ψ n pre1 pre2)) := by
      congr 1; funext pre1
      exact ev_snoc bd k2 (fun l => H2 posD bd p1 p2 φ ψ n pre1 l)
    rw [hA1, hA2, ih (k1 + 1) k2, ih k1 (k2 + 1), ih k1 k2]
    have hf1 : (fun i => expectedValue (sampleList bd (k1 + 1 + i)) φ) =
        fun i => expectedValue (sampleList bd (k1 + (i + 1))) φ :=
      funext fun i => by rw [show k1 + 1 + i = k1 + (i + 1) by omega]
    have hf2 : (fun j => expectedValue (sampleList bd (k2 + 1 + j)) ψ) =
        fun j => expectedValue (sampleList bd (k2 + (j + 1))) ψ :=
      funext fun j => by rw [show k2 + 1 + j = k2 + (j + 1) by omega]
    rw [hf1, hf2]; rfl

end Thinning

section Moments

variable {Pos Body : Type} [Fintype Pos] [DecidableEq Pos]
variable (posD : ProbComp Pos) (bd : ProbComp Body) (cov : List Body → Body → Prop)

theorem covDen_eq_sum (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹)
    (t : List (Pos × Body)) :
    covDen posD bd cov t = ∑ p, wN (Fintype.card Pos) * cfun bd cov (bodiesAt p t) := by
  unfold covDen; rw [ev_digestD posD bd hpos]; rfl

theorem ev_at (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹) (p : Pos)
    (φ : List Body → ℝ≥0∞) (n : ℕ) :
    expectedValue (sampleList (digestD posD bd) n) (fun t => φ (bodiesAt p t)) =
      eAvg1 (wN (Fintype.card Pos)) (c1N (Fintype.card Pos)) n
        (fun j => expectedValue (sampleList bd j) φ) := by
  have h := thin1 posD bd hpos p φ n 0
  simp only [ev_sampleList_zero, Nat.zero_add] at h
  unfold H1 at h; simp only [List.nil_append] at h; exact h

theorem ev_at2 (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹) (p1 p2 : Pos) (hne : p1 ≠ p2)
    (φ ψ : List Body → ℝ≥0∞) (n : ℕ) :
    expectedValue (sampleList (digestD posD bd) n) (fun t => φ (bodiesAt p1 t) * ψ (bodiesAt p2 t)) =
      eAvg2 (wN (Fintype.card Pos)) (c2N (Fintype.card Pos)) n
        (fun i => expectedValue (sampleList bd i) φ) (fun j => expectedValue (sampleList bd j) ψ) := by
  have h := thin2 posD bd hpos p1 p2 hne φ ψ n 0 0
  simp only [ev_sampleList_zero, Nat.zero_add] at h
  unfold H2 at h; simp only [List.nil_append] at h; exact h

/-- Exact mean of `covDen` as `ENNReal.ofReal (avg (1 / |Pos|) n (cover1R bd cov))`. -/
theorem mean_covDen_eq (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹)
    (hN : 1 ≤ Fintype.card Pos) (n : ℕ) :
    expectedValue (sampleList (digestD posD bd) n) (covDen posD bd cov) =
      ENNReal.ofReal (avg (1 / (Fintype.card Pos : ℝ)) n (cover1R bd cov)) := by
  have hN0 : (0 : ℝ) < Fintype.card Pos := by exact_mod_cast hN
  have hp0 : 0 ≤ 1 / (Fintype.card Pos : ℝ) := by positivity
  have hp1 : 1 / (Fintype.card Pos : ℝ) ≤ 1 := by rw [div_le_one hN0]; exact_mod_cast hN
  have hmean : expectedValue (sampleList (digestD posD bd) n) (covDen posD bd cov) =
      eAvg1 (wN (Fintype.card Pos)) (c1N (Fintype.card Pos)) n (cover1 bd cov) := by
    rw [funext (covDen_eq_sum posD bd cov hpos), expectedValue_finsetSum]
    have hat : ∀ p : Pos, expectedValue (sampleList (digestD posD bd) n)
        (fun t => wN (Fintype.card Pos) * cfun bd cov (bodiesAt p t)) =
          wN (Fintype.card Pos) * eAvg1 (wN (Fintype.card Pos)) (c1N (Fintype.card Pos)) n
            (fun j => expectedValue (sampleList bd j) (cfun bd cov)) := fun p => by
      rw [ev_const_mul]; congr 1; exact ev_at posD bd hpos p (cfun bd cov) n
    simp only [hat]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, natCast_mul_wN hN, one_mul]; rfl
  have hc1 : cover1 bd cov = fun k => ENNReal.ofReal (cover1R bd cov k) :=
    funext fun k => (ENNReal.ofReal_toReal (cover1_ne_top bd k)).symm
  rw [hmean, hc1, wN_eq hN, c1N_eq hN, eAvg1_ofReal hp0 hp1 n _ (cover1R_nonneg bd)]

/-- Direct second-moment upper bound:
    `E[C²] ≤ ofReal (E[C]² + (1 / |Pos|) · E_{Bin(n, 1/|Pos|)}[pairCoverR])`. -/
theorem secondMoment_covDen_le (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹)
    (hN : 2 ≤ Fintype.card Pos)
    (hmono : ∀ (l l' : List Body) (b : Body), (∀ y ∈ l, y ∈ l') → cov l b → cov l' b) (n : ℕ) :
    expectedValue (sampleList (digestD posD bd) n) (fun t => covDen posD bd cov t ^ 2) ≤
      ENNReal.ofReal (avg (1 / (Fintype.card Pos : ℝ)) n (cover1R bd cov) ^ 2 +
        (1 / (Fintype.card Pos : ℝ)) * avg (1 / (Fintype.card Pos : ℝ)) n (pairCoverR bd cov)) := by
  set N := Fintype.card Pos
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hp0 : 0 ≤ 1 / (N : ℝ) := by positivity
  have hpp : 1 / (N : ℝ) + 1 / (N : ℝ) ≤ 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    rw [← add_div, div_le_one hN0]; linarith
  have hp1 : 1 / (N : ℝ) ≤ 1 := by linarith
  have ha0 : 0 ≤ avg (1 / (N : ℝ)) n (cover1R bd cov) := avg_nonneg' hp0 hp1 n (cover1R_nonneg bd)
  have hs0 : 0 ≤ avg (1 / (N : ℝ)) n (pairCoverR bd cov) := avg_nonneg' hp0 hp1 n (pairCoverR_nonneg bd)
  have hc1 : cover1 bd cov = fun k => ENNReal.ofReal (cover1R bd cov k) :=
    funext fun k => (ENNReal.ofReal_toReal (cover1_ne_top bd k)).symm
  have hc2 : pairCover bd cov = fun k => ENNReal.ofReal (pairCoverR bd cov k) :=
    funext fun k => (ENNReal.ofReal_toReal (pairCover_ne_top bd k)).symm
  set S := eAvg1 (wN N) (c1N N) n (pairCover bd cov)
  set D := eAvg2 (wN N) (c2N N) n (cover1 bd cov) (cover1 bd cov)
  have h2exact : expectedValue (sampleList (digestD posD bd) n) (fun t => covDen posD bd cov t ^ 2) =
      wN N * S + c1N N * D := by
    have hsq : ∀ t, covDen posD bd cov t ^ 2 =
        ∑ p1, ∑ p2, (wN N * wN N) * (cfun bd cov (bodiesAt p1 t) * cfun bd cov (bodiesAt p2 t)) := by
      intro t; rw [covDen_eq_sum posD bd cov hpos, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => by ring
    simp only [hsq]
    rw [expectedValue_finsetSum]
    simp only [expectedValue_finsetSum, ev_const_mul]
    have hrow : ∀ p1 : Pos,
        ∑ p2, (wN N * wN N) * expectedValue (sampleList (digestD posD bd) n)
          (fun t => cfun bd cov (bodiesAt p1 t) * cfun bd cov (bodiesAt p2 t)) =
        (wN N * wN N) * S + ((N - 1 : ℕ) : ℝ≥0∞) * ((wN N * wN N) * D) := by
      intro p1
      rw [sum_split1 p1 _ ((wN N * wN N) * D)]
      · congr 2
        calc expectedValue (sampleList (digestD posD bd) n)
              (fun t => cfun bd cov (bodiesAt p1 t) * cfun bd cov (bodiesAt p1 t))
            = expectedValue (sampleList (digestD posD bd) n) (fun t => cfun bd cov (bodiesAt p1 t) ^ 2) := by
              congr 1; funext t; ring
          _ = S := ev_at posD bd hpos p1 (fun l => cfun bd cov l ^ 2) n
      · intro p2 hp2; congr 1
        exact ev_at2 posD bd hpos p1 p2 (Ne.symm hp2) (cfun bd cov) (cfun bd cov) n
    simp only [hrow]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hNw := natCast_mul_wN hN1
    calc (N : ℝ≥0∞) * ((wN N * wN N) * S + ((N - 1 : ℕ) : ℝ≥0∞) * ((wN N * wN N) * D))
        = ((N : ℝ≥0∞) * wN N) * (wN N * S) + ((N : ℝ≥0∞) * wN N) * (((N - 1 : ℕ) : ℝ≥0∞) * wN N * D) := by ring
      _ = wN N * S + c1N N * D := by rw [hNw, one_mul, one_mul]; rfl
  have hS : S = ENNReal.ofReal (avg (1 / (N : ℝ)) n (pairCoverR bd cov)) := by
    dsimp only [S]; rw [hc2, wN_eq hN1, c1N_eq hN1, eAvg1_ofReal hp0 hp1 n _ (pairCoverR_nonneg bd)]
  have hD : D ≤ ENNReal.ofReal (avg (1 / (N : ℝ)) n (cover1R bd cov) ^ 2) := by
    dsimp only [D]
    rw [hc1, wN_eq hN1, c2N_eq hN, eAvg2_ofReal hp0 hpp n _ _ (cover1R_nonneg bd) (cover1R_nonneg bd)]
    apply ENNReal.ofReal_le_ofReal
    have h := avg2_le_mul hp0 hp0 hpp n _ _ (cover1R_mono bd hmono) (cover1R_mono bd hmono)
    rw [sq]; exact h
  rw [h2exact, hS]
  calc wN N * ENNReal.ofReal (avg (1 / (N : ℝ)) n (pairCoverR bd cov)) + c1N N * D
      ≤ wN N * ENNReal.ofReal (avg (1 / (N : ℝ)) n (pairCoverR bd cov)) +
          c1N N * ENNReal.ofReal (avg (1 / (N : ℝ)) n (cover1R bd cov) ^ 2) := by gcongr
    _ = ENNReal.ofReal ((1 / (N : ℝ)) * avg (1 / (N : ℝ)) n (pairCoverR bd cov) +
          (1 - 1 / (N : ℝ)) * avg (1 / (N : ℝ)) n (cover1R bd cov) ^ 2) := by
        rw [wN_eq hN1, c1N_eq hN1, ← ENNReal.ofReal_mul hp0, ← ENNReal.ofReal_mul (sub_nonneg.mpr hp1),
          ← ENNReal.ofReal_add (mul_nonneg hp0 hs0) (mul_nonneg (sub_nonneg.mpr hp1) (sq_nonneg _))]
    _ ≤ ENNReal.ofReal (avg (1 / (N : ℝ)) n (cover1R bd cov) ^ 2 +
          (1 / (N : ℝ)) * avg (1 / (N : ℝ)) n (pairCoverR bd cov)) := by
        apply ENNReal.ofReal_le_ofReal
        nlinarith [mul_nonneg hp0 (sq_nonneg (avg (1 / (N : ℝ)) n (cover1R bd cov)))]

end Moments

end ShrincsGolfCandidate.M167_2832.VarDecomp
