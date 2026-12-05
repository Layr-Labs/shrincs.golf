import Mathlib.Data.Rat.Init
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# RHO-B2 · linear shift operators, binomial/multinomial identities, and Butterfly probability domination

Provides `opA` / `opB` (`op1` / `op2`), exact binomial/multinomial indicator expansions (`dlt`, `dlt2`,
`sum_hits1`, `sum_hits2`), monotonicity (`Mono1`, `Mono2`), symmetry (`Symm2`), diagonal skew
(`Skew2`), clamping (`Clamped1`, `Clamped2`), and probability-comparison lemmas for Butterfly layer bounds.
-/

namespace ShrincsGolfCandidate.RhoB2

open scoped BigOperators
open Finset

/-! ### Linear shift operators -/

def opA (a b : ℚ) (g : ℕ → ℚ) (c : ℕ) : ℚ := a * g c + b * g (c + 1)

def opB (a b1 b2 : ℚ) (M : ℕ → ℕ → ℚ) (c1 c2 : ℕ) : ℚ :=
  a * M c1 c2 + b1 * M (c1 + 1) c2 + b2 * M c1 (c2 + 1)

theorem opA_def (a b : ℚ) (g : ℕ → ℚ) (c : ℕ) : opA a b g c = a * g c + b * g (c + 1) := rfl

theorem opB_def (a b1 b2 : ℚ) (M : ℕ → ℕ → ℚ) (c1 c2 : ℕ) :
    opB a b1 b2 M c1 c2 = a * M c1 c2 + b1 * M (c1 + 1) c2 + b2 * M c1 (c2 + 1) := rfl

abbrev op1 (w : ℚ) : (ℕ → ℚ) → (ℕ → ℚ) := opA w 1
abbrev op2 (w : ℚ) : (ℕ → ℕ → ℚ) → (ℕ → ℕ → ℚ) := opB w 1 1

theorem opA_scale (K a b : ℚ) (g : ℕ → ℚ) : opA (K * a) (K * b) g = fun c => K * opA a b g c := by
  funext c; unfold opA; ring

theorem opB_scale (K a b1 b2 : ℚ) (M : ℕ → ℕ → ℚ) :
    opB (K * a) (K * b1) (K * b2) M = fun c1 c2 => K * opB a b1 b2 M c1 c2 := by
  funext c1 c2; unfold opB; ring

theorem opA_mul_const (K a b : ℚ) (g : ℕ → ℚ) :
    opA a b (fun c => K * g c) = fun c => K * opA a b g c := by
  funext c; unfold opA; ring

theorem opB_mul_const (K a b1 b2 : ℚ) (M : ℕ → ℕ → ℚ) :
    opB a b1 b2 (fun c1 c2 => K * M c1 c2) = fun c1 c2 => K * opB a b1 b2 M c1 c2 := by
  funext c1 c2; unfold opB; ring

theorem opA_iter_scale (K a b : ℚ) (g : ℕ → ℚ) :
    ∀ n c, (opA (K * a) (K * b))^[n] g c = K ^ n * (opA a b)^[n] g c
  | 0, c => by simp
  | n + 1, c => by
      simp only [Function.iterate_succ_apply']
      rw [opA_scale]
      dsimp only
      rw [opA_def, opA_def, opA_iter_scale K a b g n c, opA_iter_scale K a b g n (c + 1), pow_succ]
      ring

theorem opB_iter_scale (K a b1 b2 : ℚ) (M : ℕ → ℕ → ℚ) :
    ∀ n c1 c2, (opB (K * a) (K * b1) (K * b2))^[n] M c1 c2 = K ^ n * (opB a b1 b2)^[n] M c1 c2
  | 0, c1, c2 => by simp
  | n + 1, c1, c2 => by
      simp only [Function.iterate_succ_apply']
      rw [opB_scale]
      dsimp only
      rw [opB_def, opB_def, opB_iter_scale K a b1 b2 M n c1 c2,
        opB_iter_scale K a b1 b2 M n (c1 + 1) c2,
        opB_iter_scale K a b1 b2 M n c1 (c2 + 1), pow_succ]
      ring

theorem opA_pointwise_le {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) {g g' : ℕ → ℚ}
    (h : ∀ c, g c ≤ g' c) (c : ℕ) : opA a b g c ≤ opA a b g' c := by
  rw [opA_def, opA_def]
  exact add_le_add (mul_le_mul_of_nonneg_left (h c) ha) (mul_le_mul_of_nonneg_left (h (c + 1)) hb)

theorem opB_pointwise_le {a b1 b2 : ℚ} (ha : 0 ≤ a) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) {M M' : ℕ → ℕ → ℚ}
    (h : ∀ c1 c2, M c1 c2 ≤ M' c1 c2) (c1 c2 : ℕ) : opB a b1 b2 M c1 c2 ≤ opB a b1 b2 M' c1 c2 := by
  rw [opB_def, opB_def]
  exact add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left (h c1 c2) ha) (mul_le_mul_of_nonneg_left (h (c1 + 1) c2) hb1))
    (mul_le_mul_of_nonneg_left (h c1 (c2 + 1)) hb2)

theorem opA_iter_pointwise_le {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) {g g' : ℕ → ℚ}
    (h : ∀ c, g c ≤ g' c) : ∀ n c, (opA a b)^[n] g c ≤ (opA a b)^[n] g' c
  | 0, c => h c
  | n + 1, c => by
      simp only [Function.iterate_succ_apply']
      exact opA_pointwise_le ha hb (opA_iter_pointwise_le ha hb h n) c

theorem opB_iter_pointwise_le {a b1 b2 : ℚ} (ha : 0 ≤ a) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2)
    {M M' : ℕ → ℕ → ℚ} (h : ∀ c1 c2, M c1 c2 ≤ M' c1 c2) :
    ∀ n c1 c2, (opB a b1 b2)^[n] M c1 c2 ≤ (opB a b1 b2)^[n] M' c1 c2
  | 0, c1, c2 => h c1 c2
  | n + 1, c1, c2 => by
      simp only [Function.iterate_succ_apply']
      exact opB_pointwise_le ha hb1 hb2 (opB_iter_pointwise_le ha hb1 hb2 h n) c1 c2

theorem opB_comm (a b1 b2 a' b1' b2' : ℚ) (M : ℕ → ℕ → ℚ) :
    opB a b1 b2 (opB a' b1' b2' M) = opB a' b1' b2' (opB a b1 b2 M) := by
  funext c1 c2; unfold opB; ring

theorem opB_iter_comm (a b1 b2 a' b1' b2' : ℚ) (M : ℕ → ℕ → ℚ) :
    ∀ n, opB a b1 b2 ((opB a' b1' b2')^[n] M) = (opB a' b1' b2')^[n] (opB a b1 b2 M)
  | 0 => rfl
  | n + 1 => by
      simp only [Function.iterate_succ_apply']
      rw [opB_comm, opB_iter_comm a b1 b2 a' b1' b2' M n]

/-! ### Clamping, monotonicity, symmetry, and skew -/

def Clamped1 (L : ℕ) (g : ℕ → ℚ) : Prop := ∀ c, g (min c L) = g c
def Clamped2 (L : ℕ) (M : ℕ → ℕ → ℚ) : Prop := ∀ c1 c2, M (min c1 L) (min c2 L) = M c1 c2
def Mono1 (g : ℕ → ℚ) : Prop := ∀ c, g c ≤ g (c + 1)
def Mono2 (M : ℕ → ℕ → ℚ) : Prop := (∀ a b, M a b ≤ M (a + 1) b) ∧ (∀ a b, M a b ≤ M a (b + 1))
def Symm2 (M : ℕ → ℕ → ℚ) : Prop := ∀ a b, M a b = M b a
def Skew2 (M : ℕ → ℕ → ℚ) : Prop := ∀ a b, 2 * M a b ≤ M (a + 1) b + M a (b + 1)

theorem mono1_le {g : ℕ → ℚ} (hg : Mono1 g) {c1 c2 : ℕ} (h : c1 ≤ c2) : g c1 ≤ g c2 := by
  induction c2 with
  | zero => rw [Nat.le_zero.mp h]
  | succ k ih =>
      rcases eq_or_lt_of_le h with rfl | hlt
      · exact le_rfl
      · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (hg k)

theorem mono2_le {M : ℕ → ℕ → ℚ} (hM : Mono2 M) {a1 a2 b1 b2 : ℕ} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    M a1 b1 ≤ M a2 b2 :=
  (mono1_le (fun a => hM.1 a b1) ha).trans (mono1_le (fun b => hM.2 a2 b) hb)

theorem opA_nonneg {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) {g : ℕ → ℚ} (hg : ∀ c, 0 ≤ g c) (c : ℕ) :
    0 ≤ opA a b g c := by
  rw [opA_def]; have h1 := hg c; have h2 := hg (c + 1); positivity

theorem opB_nonneg {a b1 b2 : ℚ} (ha : 0 ≤ a) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) {M : ℕ → ℕ → ℚ}
    (hM : ∀ c1 c2, 0 ≤ M c1 c2) (c1 c2 : ℕ) : 0 ≤ opB a b1 b2 M c1 c2 := by
  rw [opB_def]; have h1 := hM c1 c2; have h2 := hM (c1 + 1) c2; have h3 := hM c1 (c2 + 1); positivity

theorem opA_iter_nonneg {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) {g : ℕ → ℚ} (hg : ∀ c, 0 ≤ g c) :
    ∀ n c, 0 ≤ (opA a b)^[n] g c
  | 0, c => hg c
  | n + 1, c => by
      simp only [Function.iterate_succ_apply']
      exact opA_nonneg ha hb (opA_iter_nonneg ha hb hg n) c

theorem opB_iter_nonneg {a b1 b2 : ℚ} (ha : 0 ≤ a) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) {M : ℕ → ℕ → ℚ}
    (hM : ∀ c1 c2, 0 ≤ M c1 c2) : ∀ n c1 c2, 0 ≤ (opB a b1 b2)^[n] M c1 c2
  | 0, c1, c2 => hM c1 c2
  | n + 1, c1, c2 => by
      simp only [Function.iterate_succ_apply']
      exact opB_nonneg ha hb1 hb2 (opB_iter_nonneg ha hb1 hb2 hM n) c1 c2

theorem opA_clamped {L : ℕ} {a b : ℚ} {g : ℕ → ℚ} (h : Clamped1 L g) : Clamped1 L (opA a b g) := by
  intro c; rw [opA_def, opA_def]
  have e : min (min c L + 1) L = min (c + 1) L := by omega
  have m1 : g (min c L) = g c := h c
  have m2 : g (min c L + 1) = g (c + 1) := by rw [← h (min c L + 1), e, h (c + 1)]
  rw [m1, m2]

theorem opB_clamped {L : ℕ} {a b1 b2 : ℚ} {M : ℕ → ℕ → ℚ} (h : Clamped2 L M) :
    Clamped2 L (opB a b1 b2 M) := by
  intro c1 c2; rw [opB_def, opB_def]
  have e1 : min (min c1 L + 1) L = min (c1 + 1) L := by omega
  have e2 : min (min c2 L + 1) L = min (c2 + 1) L := by omega
  have m1 : M (min c1 L) (min c2 L) = M c1 c2 := h c1 c2
  have m2 : M (min c1 L + 1) (min c2 L) = M (c1 + 1) c2 := by
    rw [← h (min c1 L + 1) (min c2 L), e1, min_assoc, min_self, h (c1 + 1) c2]
  have m3 : M (min c1 L) (min c2 L + 1) = M c1 (c2 + 1) := by
    rw [← h (min c1 L) (min c2 L + 1), e2, min_assoc, min_self, h c1 (c2 + 1)]
  rw [m1, m2, m3]

theorem opA_iter_clamped {L : ℕ} {a b : ℚ} {g : ℕ → ℚ} (h : Clamped1 L g) :
    ∀ n, Clamped1 L ((opA a b)^[n] g)
  | 0 => h
  | n + 1 => by simp only [Function.iterate_succ_apply']; exact opA_clamped (opA_iter_clamped h n)

theorem opB_iter_clamped {L : ℕ} {a b1 b2 : ℚ} {M : ℕ → ℕ → ℚ} (h : Clamped2 L M) :
    ∀ n, Clamped2 L ((opB a b1 b2)^[n] M)
  | 0 => h
  | n + 1 => by simp only [Function.iterate_succ_apply']; exact opB_clamped (opB_iter_clamped h n)

theorem opA_mono1 {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) {g : ℕ → ℚ} (hg : Mono1 g) :
    Mono1 (opA a b g) := by
  intro c; rw [opA_def, opA_def]
  exact add_le_add (mul_le_mul_of_nonneg_left (hg c) ha) (mul_le_mul_of_nonneg_left (hg (c + 1)) hb)

theorem opB_mono2 {a b1 b2 : ℚ} (ha : 0 ≤ a) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) {M : ℕ → ℕ → ℚ}
    (hM : Mono2 M) : Mono2 (opB a b1 b2 M) := by
  constructor <;> intro x y <;> rw [opB_def, opB_def]
  · exact add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left (hM.1 x y) ha) (mul_le_mul_of_nonneg_left (hM.1 (x + 1) y) hb1))
      (mul_le_mul_of_nonneg_left (hM.1 x (y + 1)) hb2)
  · exact add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left (hM.2 x y) ha) (mul_le_mul_of_nonneg_left (hM.2 (x + 1) y) hb1))
      (mul_le_mul_of_nonneg_left (hM.2 x (y + 1)) hb2)

theorem opA_iter_mono1 {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) {g : ℕ → ℚ} (hg : Mono1 g) :
    ∀ n, Mono1 ((opA a b)^[n] g)
  | 0 => hg
  | n + 1 => by simp only [Function.iterate_succ_apply']; exact opA_mono1 ha hb (opA_iter_mono1 ha hb hg n)

theorem opB_iter_mono2 {a b1 b2 : ℚ} (ha : 0 ≤ a) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) {M : ℕ → ℕ → ℚ}
    (hM : Mono2 M) : ∀ n, Mono2 ((opB a b1 b2)^[n] M)
  | 0 => hM
  | n + 1 => by simp only [Function.iterate_succ_apply']; exact opB_mono2 ha hb1 hb2 (opB_iter_mono2 ha hb1 hb2 hM n)

theorem opB_symm2 {a b : ℚ} {M : ℕ → ℕ → ℚ} (hM : Symm2 M) : Symm2 (opB a b b M) := by
  intro x y; rw [opB_def, opB_def, hM x y, hM (x + 1) y, hM x (y + 1)]; ring

theorem opB_iter_symm2 {a b : ℚ} {M : ℕ → ℕ → ℚ} (hM : Symm2 M) :
    ∀ n, Symm2 ((opB a b b)^[n] M)
  | 0 => hM
  | n + 1 => by simp only [Function.iterate_succ_apply']; exact opB_symm2 (opB_iter_symm2 hM n)

theorem opB_skew2 {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) {M : ℕ → ℕ → ℚ} (hM : Skew2 M) :
    Skew2 (opB a b b M) := by
  intro x y; rw [opB_def, opB_def, opB_def]
  have h0 := hM x y
  have h1 := hM (x + 1) y
  have h2 := hM x (y + 1)
  nlinarith

theorem opB_iter_skew2 {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) {M : ℕ → ℕ → ℚ} (hM : Skew2 M) :
    ∀ n, Skew2 ((opB a b b)^[n] M)
  | 0 => hM
  | n + 1 => by simp only [Function.iterate_succ_apply']; exact opB_skew2 ha hb (opB_iter_skew2 ha hb hM n)

theorem skew2_of_mono2 {M : ℕ → ℕ → ℚ} (hM : Mono2 M) : Skew2 M := by
  intro a b; linarith [hM.1 a b, hM.2 a b]

/-! ### Probability-comparison lemmas for Butterfly layer domination -/

theorem opA_prob_le {a b a' b' : ℚ} (hsum : a + b = a' + b') (hb : b ≤ b') {g : ℕ → ℚ}
    (hg : Mono1 g) (c : ℕ) : opA a b g c ≤ opA a' b' g c := by
  rw [opA_def, opA_def]
  have ha : a' = a + (b - b') := by linarith
  rw [ha]
  have hdiff := hg c
  nlinarith

theorem opB_prob_le {a b1 b2 a' b1' b2' : ℚ} (hsum : a + b1 + b2 = a' + b1' + b2')
    (hb1 : b1 ≤ b1') (hb2 : b2 ≤ b2') {M : ℕ → ℕ → ℚ} (hM : Mono2 M) (c1 c2 : ℕ) :
    opB a b1 b2 M c1 c2 ≤ opB a' b1' b2' M c1 c2 := by
  rw [opB_def, opB_def]
  have ha : a' = a + (b1 - b1') + (b2 - b2') := by linarith
  rw [ha]
  have h1 := hM.1 c1 c2
  have h2 := hM.2 c1 c2
  nlinarith

theorem opB_prob_le_skew {a b a' b' : ℚ} (hsum : a + 2 * b = a' + 2 * b') (hb : b ≤ b')
    {M : ℕ → ℕ → ℚ} (hM : Skew2 M) (c1 c2 : ℕ) : opB a b b M c1 c2 ≤ opB a' b' b' M c1 c2 := by
  rw [opB_def, opB_def]
  have ha : a' = a + 2 * (b - b') := by linarith
  rw [ha]
  have hsk := hM c1 c2
  nlinarith

/-- Any `122/124` clean Butterfly step is bounded by a `30/32` dirty step on monotone matrices. -/
theorem opB_cleanTd_le_dirtyTd {M : ℕ → ℕ → ℚ} (hM : Mono2 M) (c1 c2 : ℕ) :
    opB (122 / 124) (1 / 124) (1 / 124) M c1 c2 ≤ opB (30 / 32) (1 / 32) (1 / 32) M c1 c2 :=
  opB_prob_le (by norm_num) (by norm_num) (by norm_num) hM c1 c2

/-- Iterated `K_E` dirty vs clean comparison: `k ≤ K` dirty steps (`opB 30/32`) and `r - k` clean
steps (`opB 122/124`) are bounded by `min r K` dirty steps followed by `r - min r K` clean steps. -/
theorem opB_dirty_clean_le (K : ℕ) {M : ℕ → ℕ → ℚ} (hM : Mono2 M) :
    ∀ k r c1 c2, k ≤ r → k ≤ K →
      ((opB (30 / 32) (1 / 32) (1 / 32))^[k] ((opB (122 / 124) (1 / 124) (1 / 124))^[r - k] M)) c1 c2 ≤
        ((opB (30 / 32) (1 / 32) (1 / 32))^[min r K]
          ((opB (122 / 124) (1 / 124) (1 / 124))^[r - min r K] M)) c1 c2 := by
  intro k r c1 c2 hkr hkK
  set d := min r K - k
  have h1 : k + d = min r K := by omega
  have h2 : r - k = d + (r - min r K) := by omega
  let A : (ℕ → ℕ → ℚ) → (ℕ → ℕ → ℚ) := opB (30 / 32) (1 / 32) (1 / 32)
  let B : (ℕ → ℕ → ℚ) → (ℕ → ℕ → ℚ) := opB (122 / 124) (1 / 124) (1 / 124)
  have hMono : ∀ N, Mono2 N → ∀ m a b, (B^[m] N) a b ≤ (A^[m] N) a b := by
    intro N hN m
    induction m generalizing N with
    | zero => intro a b; exact le_rfl
    | succ m ih =>
        intro a b
        simp only [Function.iterate_succ_apply']
        have h1' : A ((B^[m] N)) a b ≤ A ((A^[m] N)) a b :=
          opB_pointwise_le (a := 30 / 32) (b1 := 1 / 32) (b2 := 1 / 32)
            (by norm_num) (by norm_num) (by norm_num) (ih N hN) a b
        have h2' : B ((B^[m] N)) a b ≤ A ((B^[m] N)) a b :=
          opB_cleanTd_le_dirtyTd
            (opB_iter_mono2 (by norm_num) (by norm_num) (by norm_num) hN m) a b
        exact h2'.trans h1'
  calc
    (A^[k] (B^[r - k] M)) c1 c2
        = (A^[k] (B^[d + (r - min r K)] M)) c1 c2 := by rw [h2]
    _ = (A^[k] (B^[d] (B^[r - min r K] M))) c1 c2 := by rw [Function.iterate_add_apply]
    _ ≤ (A^[k] (A^[d] (B^[r - min r K] M))) c1 c2 :=
        opB_iter_pointwise_le (by norm_num) (by norm_num) (by norm_num)
          (hMono _ (opB_iter_mono2 (by norm_num) (by norm_num) (by norm_num) hM (r - min r K)) d)
          k c1 c2
    _ = (A^[k + d] (B^[r - min r K] M)) c1 c2 := by rw [← Function.iterate_add_apply]
    _ = (A^[min r K] (B^[r - min r K] M)) c1 c2 := by rw [h1]

/-! ### Exact binomial and multinomial hit sums -/

section Hits

theorem sum_hits1 {ι Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y]
    (P : Y → Prop) [DecidablePred P] (g : ℕ → ℚ) (c : ℕ) :
    ∑ p : ι → Y, g (c + ∑ a : ι, if P (p a) then 1 else 0) =
      (opA ((univ.filter fun y : Y => ¬ P y).card : ℚ)
        ((univ.filter fun y : Y => P y).card : ℚ))^[Fintype.card ι] g c := by
  have hpart : ∀ n : ℕ, ∀ (c : ℕ) (g : ℕ → ℚ),
      ∑ p : Fin n → Y, g (c + ∑ a : Fin n, if P (p a) then 1 else 0) =
        (opA ((univ.filter fun y : Y => ¬ P y).card : ℚ)
          ((univ.filter fun y : Y => P y).card : ℚ))^[n] g c := by
    intro n c g
    induction n generalizing c g with
    | zero => simp
    | succ n ih =>
        rw [Fintype.sum_equiv (Fin.consEquiv (fun _ => Y)).symm _
          (fun x => g (c + (if P x.1 then 1 else 0) + ∑ a : Fin n, if P (x.2 a) then 1 else 0))
          (fun p => by
            dsimp only [Fin.consEquiv, Equiv.coe_fn_symm_mk, Fin.tail]
            apply congr_arg g
            rw [Fin.sum_univ_succ, ← add_assoc]
            rfl)]
        rw [Fintype.sum_prod_type]
        have hstep : ∀ y : Y,
            (∑ p : Fin n → Y, g (c + (if P y then 1 else 0) + ∑ a : Fin n, if P (p a) then 1 else 0)) =
              (opA ((univ.filter fun y : Y => ¬ P y).card : ℚ)
                ((univ.filter fun y : Y => P y).card : ℚ))^[n] g (c + if P y then 1 else 0) :=
          fun y => ih (c + if P y then 1 else 0) g
        simp_rw [hstep, Function.iterate_succ_apply']
        set F := (opA ((univ.filter fun y : Y => ¬ P y).card : ℚ)
          ((univ.filter fun y : Y => P y).card : ℚ))^[n] g
        have hsplit : ∀ y : Y, F (c + if P y then 1 else 0) =
            (if P y then F (c + 1) else 0) + (if ¬ P y then F c else 0) := by
          intro y; by_cases hy : P y <;> simp [hy]
        simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [opA_def]; ring
  let e := Fintype.equivFin ι
  rw [← Equiv.sum_comp (Equiv.arrowCongr e (Equiv.refl Y)).symm]
  have hr : ∀ p : Fin (Fintype.card ι) → Y,
      g (c + ∑ a : ι, if P (((Equiv.arrowCongr e (Equiv.refl Y)).symm p) a) then 1 else 0) =
        g (c + ∑ a : Fin (Fintype.card ι), if P (p a) then 1 else 0) := by
    intro p; congr 2; exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  simp_rw [hr]
  exact hpart (Fintype.card ι) c g

theorem sum_hits2 {ι Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y]
    (P Q : Y → Prop) [DecidablePred P] [DecidablePred Q] (hdisj : ∀ y, P y → Q y → False)
    (M : ℕ → ℕ → ℚ) (c1 c2 : ℕ) :
    ∑ p : ι → Y, M (c1 + ∑ a : ι, if P (p a) then 1 else 0) (c2 + ∑ a : ι, if Q (p a) then 1 else 0) =
      (opB ((univ.filter fun y : Y => ¬ P y ∧ ¬ Q y).card : ℚ)
        ((univ.filter fun y : Y => P y).card : ℚ)
        ((univ.filter fun y : Y => Q y).card : ℚ))^[Fintype.card ι] M c1 c2 := by
  have hpart : ∀ n : ℕ, ∀ (c1 c2 : ℕ) (M : ℕ → ℕ → ℚ),
      ∑ p : Fin n → Y,
          M (c1 + ∑ a : Fin n, if P (p a) then 1 else 0) (c2 + ∑ a : Fin n, if Q (p a) then 1 else 0) =
        (opB ((univ.filter fun y : Y => ¬ P y ∧ ¬ Q y).card : ℚ)
          ((univ.filter fun y : Y => P y).card : ℚ)
          ((univ.filter fun y : Y => Q y).card : ℚ))^[n] M c1 c2 := by
    intro n c1 c2 M
    induction n generalizing c1 c2 M with
    | zero => simp
    | succ n ih =>
        rw [Fintype.sum_equiv (Fin.consEquiv (fun _ => Y)).symm _
          (fun x => M (c1 + (if P x.1 then 1 else 0) + ∑ a : Fin n, if P (x.2 a) then 1 else 0)
            (c2 + (if Q x.1 then 1 else 0) + ∑ a : Fin n, if Q (x.2 a) then 1 else 0))
          (fun p => by
            dsimp only [Fin.consEquiv, Equiv.coe_fn_symm_mk, Fin.tail]
            congr 1
            · rw [Fin.sum_univ_succ, ← add_assoc]; rfl
            · rw [Fin.sum_univ_succ, ← add_assoc]; rfl)]
        rw [Fintype.sum_prod_type]
        have hstep : ∀ y : Y,
            (∑ p : Fin n → Y,
              M (c1 + (if P y then 1 else 0) + ∑ a : Fin n, if P (p a) then 1 else 0)
                (c2 + (if Q y then 1 else 0) + ∑ a : Fin n, if Q (p a) then 1 else 0)) =
              (opB ((univ.filter fun y : Y => ¬ P y ∧ ¬ Q y).card : ℚ)
                ((univ.filter fun y : Y => P y).card : ℚ)
                ((univ.filter fun y : Y => Q y).card : ℚ))^[n]
                  M (c1 + if P y then 1 else 0) (c2 + if Q y then 1 else 0) :=
          fun y => ih (c1 + if P y then 1 else 0) (c2 + if Q y then 1 else 0) M
        simp_rw [hstep, Function.iterate_succ_apply']
        set F := (opB ((univ.filter fun y : Y => ¬ P y ∧ ¬ Q y).card : ℚ)
          ((univ.filter fun y : Y => P y).card : ℚ)
          ((univ.filter fun y : Y => Q y).card : ℚ))^[n] M
        have hsplit : ∀ y : Y, F (c1 + if P y then 1 else 0) (c2 + if Q y then 1 else 0) =
            (if P y then F (c1 + 1) c2 else 0) +
            (if Q y then F c1 (c2 + 1) else 0) +
            (if ¬ P y ∧ ¬ Q y then F c1 c2 else 0) := by
          intro y
          by_cases hp : P y <;> by_cases hq : Q y
          · exact False.elim (hdisj y hp hq)
          · simp [hp, hq]
          · simp [hp, hq]
          · simp [hp, hq]
        simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [opB_def]; ring
  let e := Fintype.equivFin ι
  rw [← Equiv.sum_comp (Equiv.arrowCongr e (Equiv.refl Y)).symm]
  have hr : ∀ p : Fin (Fintype.card ι) → Y,
      M (c1 + ∑ a : ι, if P (((Equiv.arrowCongr e (Equiv.refl Y)).symm p) a) then 1 else 0)
        (c2 + ∑ a : ι, if Q (((Equiv.arrowCongr e (Equiv.refl Y)).symm p) a) then 1 else 0) =
        M (c1 + ∑ a : Fin (Fintype.card ι), if P (p a) then 1 else 0)
          (c2 + ∑ a : Fin (Fintype.card ι), if Q (p a) then 1 else 0) := by
    intro p; congr 2 <;> exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  simp_rw [hr]
  exact hpart (Fintype.card ι) c1 c2 M

end Hits

end ShrincsGolfCandidate.RhoB2
