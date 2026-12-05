import ShrincsGolfCandidate.RhoB2.PairTree
import ShrincsGolfCandidate.RhoB2.PairChainSound

/-!
# RHO-B2 · abstract table interface for RHO-B1: `TablesSound` + `KernelFold` ⇒ `TKSound`

RHO-B1 supplies integer tables at scale `2^K` (`fUb`, `f2Ub` indexed `[n][v]`, `JUb`, `F3Ub` indexed
`[n][v1][v2][d]` / `[n][v][x][d]`) and proves

* `TablesSound dig K fUb f2Ub JUb F3Ub` — each table entry dominates the exact local count of the
  codebook, normalised by the number of leaf configurations (`cfg1`, `cfg2`) and codewords, POINTWISE
  in the target leaves (LCA depth `d` given by `divergesAt d ℓ2 ℓ1`);
* `KernelFold T fUb f2Ub JUb F3Ub` — each kernel literal of `T` dominates the `py/pair_exact.py`
  fold (`build_kernels` + `build_tkernels`) of the tables (all `ℕ`, bounded quantifiers: decidable).

Then `TKSound_of_tables` gives `TKSound dig T`, hence `exactPairCover_le`.
-/

namespace ShrincsGolfCandidate.RhoB2

open scoped BigOperators
open Finset
open ShrincsGolfCandidate.Fable.T1.PairDP

set_option linter.unusedSectionVars false

/-! ### Leaf-configuration weights and the Python fold -/

/-- `C(n,v) · 63^(n-v)`: leaf configurations with `v` priors at the target leaf. -/
def cfg1 (n v : ℕ) : ℕ := n.choose v * 63 ^ (n - v)

/-- `n! / (a! b! (n-a-b)!) · 62^(n-a-b)`: configurations with `a`, `b` priors at two given leaves. -/
def cfg2 (n a b : ℕ) : ℕ := n.choose a * (n - a).choose b * 62 ^ (n - a - b)

/-- `kX[d][n](v, x)` of `pair_exact.py` (zero outside `1 ≤ v`, `v + x ≤ n`). -/
def kXd (F3Ub : ℕ → ℕ → ℕ → ℕ → ℕ) (n v x d : ℕ) : ℕ :=
  if 1 ≤ v ∧ v + x ≤ n then cfg2 n v x * F3Ub n v x d else 0

def foldSJ (JUb : ℕ → ℕ → ℕ → ℕ → ℕ) (Kc n p r : ℕ) : ℕ :=
  ∑ v ∈ range (n + 1), ∑ x ∈ range (n + 1),
    if 1 ≤ v ∧ 1 ≤ x ∧ v + x ≤ n ∧ min v Kc = p ∧ min x Kc = r then
      cfg2 n v x * ∑ d ∈ range 6, 2 ^ (5 - d) * JUb n v x d
    else 0

def foldM (fUb : ℕ → ℕ → ℕ) (n1 n2 t : ℕ) : ℕ :=
  ∑ v1 ∈ range (n1 + 1), ∑ v2 ∈ range (n2 + 1),
    if 1 ≤ v1 ∧ 1 ≤ v2 ∧ min (v1 + v2) 11 = t then (cfg1 n1 v1 * fUb n1 v1) * (cfg1 n2 v2 * fUb n2 v2) else 0

def foldX (F3Ub : ℕ → ℕ → ℕ → ℕ → ℕ) (Kc n1 n2 p r : ℕ) : ℕ :=
  ∑ v1 ∈ range (n1 + 1), ∑ x1 ∈ range (n1 + 1), ∑ v2 ∈ range (n2 + 1), ∑ x2 ∈ range (n2 + 1),
    if min (v1 + x2) Kc = p ∧ min (x1 + v2) Kc = r then
      ∑ d ∈ range 6, 2 ^ (5 - d) * (kXd F3Ub n1 v1 x1 d * kXd F3Ub n2 v2 x2 d)
    else 0

def foldXA (F3Ub : ℕ → ℕ → ℕ → ℕ → ℕ) (Kc n p r : ℕ) : ℕ :=
  ∑ v ∈ range (n + 1), ∑ x ∈ range (n + 1),
    if min v Kc = p ∧ min x Kc = r then ∑ d ∈ range 6, 2 ^ (5 - d) * kXd F3Ub n v x d else 0

def foldXB (F3Ub : ℕ → ℕ → ℕ → ℕ → ℕ) (Kc n p r : ℕ) : ℕ :=
  ∑ v ∈ range (n + 1), ∑ x ∈ range (n + 1),
    if min x Kc = p ∧ min v Kc = r then ∑ d ∈ range 6, 2 ^ (5 - d) * kXd F3Ub n v x d else 0

/-- **RHO-B1 obligation 1**: table soundness, pointwise in the target leaves (all `ℕ`). -/
structure TablesSound {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 7 → ℕ) (K : ℕ)
    (fUb f2Ub : ℕ → ℕ → ℕ) (JUb F3Ub : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop where
  f : ∀ (n v : ℕ) (ℓ : Fin 64), 1 ≤ n → n ≤ 10 → 1 ≤ v → v ≤ n →
    locf dig n ℓ v * 2 ^ K ≤ cfg1 n v * Fintype.card C ^ (n + 1) * fUb n v
  f2 : ∀ (n v : ℕ) (ℓ : Fin 64), 1 ≤ n → n ≤ 10 → 1 ≤ v → v ≤ n →
    locf2 dig n ℓ v * 2 ^ K ≤ cfg1 n v * Fintype.card C ^ (n + 2) * f2Ub n v
  J : ∀ (n v1 v2 : ℕ) (ℓ1 ℓ2 : Fin 64) (d : Fin 6), n ≤ 10 → 1 ≤ v1 → 1 ≤ v2 → v1 + v2 ≤ n →
    divergesAt d ℓ2 ℓ1 →
      locJ dig n ℓ1 ℓ2 v1 v2 * 2 ^ K ≤ cfg2 n v1 v2 * Fintype.card C ^ (n + 2) * JUb n v1 v2 d.val
  F3 : ∀ (n v x : ℕ) (ℓ ℓ' : Fin 64) (d : Fin 6), n ≤ 10 → 1 ≤ v → v + x ≤ n →
    divergesAt d ℓ' ℓ →
      locF dig n ℓ ℓ' v x * 2 ^ K ≤ cfg2 n v x * Fintype.card C ^ (n + 1) * F3Ub n v x d.val

/-- **RHO-B1 obligation 2**: the kernel literals dominate the exact Python fold of the tables. -/
structure KernelFold (T : TK) (fUb f2Ub : ℕ → ℕ → ℕ) (JUb F3Ub : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop where
  S1 : ∀ n, n < 11 → 1 ≤ n → ∀ v, v < 12 → 1 ≤ v → v ≤ n → cfg1 n v * fUb n v ≤ (T.S1.getD n []).getD v 0
  S2 : ∀ n, n < 11 → 1 ≤ n → ∀ v, v < 12 → 1 ≤ v → v ≤ n → cfg1 n v * f2Ub n v ≤ (T.S2.getD n []).getD v 0
  SJ : ∀ n, n < 11 → 1 ≤ n → ∀ p, p < T.mc2 + 2 → ∀ r, r < T.mc2 + 2 →
    foldSJ JUb (T.mc2 + 1) n p r ≤ ((T.SJ.getD n []).getD p []).getD r 0
  M : ∀ n1, n1 < 11 → 1 ≤ n1 → ∀ n2, n2 < 11 → 1 ≤ n2 → ∀ t, t < 12 →
    foldM fUb n1 n2 t ≤ ((T.M.getD n1 []).getD n2 []).getD t 0
  X : ∀ n1, n1 < 11 → 1 ≤ n1 → ∀ n2, n2 < 11 → 1 ≤ n2 → ∀ p, p < T.mc2 + 2 → ∀ r, r < T.mc2 + 2 →
    foldX F3Ub (T.mc2 + 1) n1 n2 p r ≤ (((T.X.getD n1 []).getD n2 []).getD p []).getD r 0
  XA : ∀ n, n < 11 → 1 ≤ n → ∀ p, p < T.mc2 + 2 → ∀ r, r < T.mc2 + 2 →
    foldXA F3Ub (T.mc2 + 1) n p r ≤ ((T.XA.getD n []).getD p []).getD r 0
  XB : ∀ n, n < 11 → 1 ≤ n → ∀ p, p < T.mc2 + 2 → ∀ r, r < T.mc2 + 2 →
    foldXB F3Ub (T.mc2 + 1) n p r ≤ ((T.XB.getD n []).getD p []).getD r 0

section Zero

variable {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 7 → ℕ)

theorem covAll_hit {n : ℕ} (ℓ : Fin 64) (e : C) (p : Fin n → LR C) (h : covAll dig (ℓ, e) p) :
    1 ≤ hitL p ℓ := by
  rcases h ⟨6, by decide⟩ with ⟨a, ha⟩
  unfold req reqV at ha
  simp only [lt_self_iff_false, ↓reduceDIte] at ha
  unfold hitL
  calc 1 = (if (p a).1 = ℓ then 1 else 0) := by rw [if_pos ha.1]
    _ ≤ ∑ i, if (p i).1 = ℓ then 1 else 0 :=
        Finset.single_le_sum (f := fun i => if (p i).1 = ℓ then 1 else 0) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ a)

theorem hitL_two_le {n : ℕ} (p : Fin n → LR C) (ℓ1 ℓ2 : Fin 64) (h : ℓ1 ≠ ℓ2) :
    hitL p ℓ1 + hitL p ℓ2 ≤ n := by
  unfold hitL
  rw [← Finset.sum_add_distrib]
  calc (∑ i, ((if (p i).1 = ℓ1 then 1 else 0) + if (p i).1 = ℓ2 then 1 else 0)) ≤ ∑ _i : Fin n, 1 := by
        apply Finset.sum_le_sum; intro i _
        by_cases h1 : (p i).1 = ℓ1
        · rw [if_pos h1, if_neg (fun h2 => h (h1.symm.trans h2))]
        · rw [if_neg h1]; split_ifs <;> omega
    _ = n := by simp

theorem locf_eq_zero (n : ℕ) (ℓ : Fin 64) (v : ℕ) (h : v = 0 ∨ n < v) : locf dig n ℓ v = 0 := by
  unfold locf
  apply Finset.sum_eq_zero; intro y _
  rw [if_neg]; rintro ⟨hh, hc⟩
  have h1 := covAll_hit dig ℓ y.1 y.2 hc
  have h2 := hitL_le y.2 ℓ
  simp at h2; omega

theorem locJ_eq_zero (n : ℕ) (ℓ1 ℓ2 : Fin 64) (v x : ℕ) (hne : ℓ1 ≠ ℓ2)
    (h : v = 0 ∨ x = 0 ∨ n < v + x) : locJ dig n ℓ1 ℓ2 v x = 0 := by
  unfold locJ
  apply Finset.sum_eq_zero; intro y _
  rw [if_neg]; rintro ⟨h1, h2, hc1, hc2⟩
  have a1 := covAll_hit dig ℓ1 y.1 y.2.2 hc1
  have a2 := covAll_hit dig ℓ2 y.2.1 y.2.2 hc2
  have a3 := hitL_two_le y.2.2 ℓ1 ℓ2 hne
  omega

theorem locf2_eq_zero (n : ℕ) (ℓ : Fin 64) (v : ℕ) (h : v = 0 ∨ n < v) : locf2 dig n ℓ v = 0 := by
  unfold locf2 locJ
  apply Finset.sum_eq_zero; intro y _
  rw [if_neg]; rintro ⟨h1, _, hc1, _⟩
  have a1 := covAll_hit dig ℓ y.1 y.2.2 hc1
  have a2 := hitL_le y.2.2 ℓ
  simp at a2; omega

theorem locF_eq_zero (n : ℕ) (ℓ ℓ' : Fin 64) (v x : ℕ) (hne : ℓ ≠ ℓ') (h : v = 0 ∨ n < v + x) :
    locF dig n ℓ ℓ' v x = 0 := by
  unfold locF
  apply Finset.sum_eq_zero; intro y _
  rw [if_neg]; rintro ⟨h1, h2, hc⟩
  have a1 := covAll_hit dig ℓ y.1 y.2 hc
  have a3 := hitL_two_le y.2 ℓ ℓ' hne
  omega

end Zero

/-! ### From tables to `TKSound` -/

section Derive

variable {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 7 → ℕ)

theorem sum_fin6 (g : ℕ → ℚ) : ∑ d : Fin 6, g d.val = ∑ d ∈ range 6, g d := Fin.sum_univ_eq_sum_range g 6

variable (T : TK) (fUb f2Ub : ℕ → ℕ → ℕ) (JUb F3Ub : ℕ → ℕ → ℕ → ℕ → ℕ)
  (hTS : TablesSound dig T.K fUb f2Ub JUb F3Ub)

include hTS in
theorem offJ_le (n v x : ℕ) (hn : n ≤ 10) :
    offJ dig n v x * scB T ≤ 64 * (Fintype.card C : ℚ) ^ (n + 2) *
      ((if 1 ≤ v ∧ 1 ≤ x ∧ v + x ≤ n then cfg2 n v x * ∑ d ∈ range 6, 2 ^ (5 - d) * JUb n v x d else 0 : ℕ) : ℚ) := by
  have hB := scB_pos T
  by_cases hv : 1 ≤ v ∧ 1 ≤ x ∧ v + x ≤ n
  · rw [if_pos hv]
    unfold offJ
    rw [Finset.sum_mul]
    have h := off_sum_le (fun ℓ1 ℓ2 => (locJ dig n ℓ1 ℓ2 v x : ℚ) * scB T)
      (fun d => (cfg2 n v x : ℚ) * (Fintype.card C : ℚ) ^ (n + 2) * (JUb n v x d.val : ℚ)) (by
        intro ℓ1 ℓ2 d hd
        have := hTS.J n v x ℓ1 ℓ2 d hn hv.1 hv.2.1 hv.2.2 hd
        unfold scB
        exact_mod_cast this)
    have e : (∑ ℓ1 : Fin 64, (∑ ℓ2 : Fin 64, if ℓ1 = ℓ2 then 0 else (locJ dig n ℓ1 ℓ2 v x : ℚ)) * scB T) =
        ∑ ℓ1 : Fin 64, ∑ ℓ2 : Fin 64, (if ℓ1 = ℓ2 then 0 else (locJ dig n ℓ1 ℓ2 v x : ℚ) * scB T) := by
      apply Finset.sum_congr rfl; intro ℓ1 _
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro ℓ2 _
      split_ifs <;> simp
    rw [e]
    refine h.trans (le_of_eq ?_)
    rw [sum_fin6 (fun d => (2 : ℚ) ^ (5 - d) * ((cfg2 n v x : ℚ) * (Fintype.card C : ℚ) ^ (n + 2) *
      (JUb n v x d : ℚ)))]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro d _
    ring
  · rw [if_neg hv]
    have h0 : offJ dig n v x = 0 := by
      unfold offJ
      apply Finset.sum_eq_zero; intro ℓ1 _
      apply Finset.sum_eq_zero; intro ℓ2 _
      split_ifs with he
      · rfl
      · rw [locJ_eq_zero dig n ℓ1 ℓ2 v x he (by omega)]; simp
    rw [h0]; simp

include hTS in
theorem offF1_le (n v x : ℕ) (hn : n ≤ 10) :
    offF1 dig n v x * scB T ≤ 64 * (Fintype.card C : ℚ) ^ (n + 1) *
      ((∑ d ∈ range 6, 2 ^ (5 - d) * kXd F3Ub n v x d : ℕ) : ℚ) := by
  have hB := scB_pos T
  by_cases hv : 1 ≤ v ∧ v + x ≤ n
  · unfold offF1
    rw [Finset.sum_mul]
    have h := off_sum_le (fun ℓ1 ℓ2 => (locF dig n ℓ1 ℓ2 v x : ℚ) * scB T)
      (fun d => (cfg2 n v x : ℚ) * (Fintype.card C : ℚ) ^ (n + 1) * (F3Ub n v x d.val : ℚ)) (by
        intro ℓ1 ℓ2 d hd
        have := hTS.F3 n v x ℓ1 ℓ2 d hn hv.1 hv.2 hd
        unfold scB
        exact_mod_cast this)
    have e : (∑ ℓ1 : Fin 64, (∑ ℓ2 : Fin 64, if ℓ1 = ℓ2 then 0 else (locF dig n ℓ1 ℓ2 v x : ℚ)) * scB T) =
        ∑ ℓ1 : Fin 64, ∑ ℓ2 : Fin 64, (if ℓ1 = ℓ2 then 0 else (locF dig n ℓ1 ℓ2 v x : ℚ) * scB T) := by
      apply Finset.sum_congr rfl; intro ℓ1 _
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro ℓ2 _
      split_ifs <;> simp
    rw [e]
    refine h.trans (le_of_eq ?_)
    rw [sum_fin6 (fun d => (2 : ℚ) ^ (5 - d) * ((cfg2 n v x : ℚ) * (Fintype.card C : ℚ) ^ (n + 1) *
      (F3Ub n v x d : ℚ)))]
    unfold kXd
    simp only [if_pos hv]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro d _
    ring
  · have h0 : offF1 dig n v x = 0 := by
      unfold offF1
      apply Finset.sum_eq_zero; intro ℓ1 _
      apply Finset.sum_eq_zero; intro ℓ2 _
      split_ifs with he
      · rfl
      · rw [locF_eq_zero dig n ℓ1 ℓ2 v x he (by omega)]; simp
    rw [h0]; simp only [zero_mul]
    positivity

include hTS in
theorem offF2_le (n1 n2 v1 x1 v2 x2 : ℕ) (hn1 : n1 ≤ 10) (hn2 : n2 ≤ 10) :
    offF2 dig n1 n2 v1 x1 v2 x2 * scB T ^ 2 ≤ 64 * (Fintype.card C : ℚ) ^ (n1 + n2 + 2) *
      ((∑ d ∈ range 6, 2 ^ (5 - d) * (kXd F3Ub n1 v1 x1 d * kXd F3Ub n2 v2 x2 d) : ℕ) : ℚ) := by
  have hB := scB_pos T
  by_cases hv : (1 ≤ v1 ∧ v1 + x1 ≤ n1) ∧ (1 ≤ v2 ∧ v2 + x2 ≤ n2)
  · unfold offF2
    rw [Finset.sum_mul]
    have h := off_sum_le
      (fun ℓ1 ℓ2 => (locF dig n1 ℓ1 ℓ2 v1 x1 : ℚ) * (locF dig n2 ℓ2 ℓ1 v2 x2 : ℚ) * scB T ^ 2)
      (fun d => ((cfg2 n1 v1 x1 : ℚ) * (Fintype.card C : ℚ) ^ (n1 + 1) * (F3Ub n1 v1 x1 d.val : ℚ)) *
        ((cfg2 n2 v2 x2 : ℚ) * (Fintype.card C : ℚ) ^ (n2 + 1) * (F3Ub n2 v2 x2 d.val : ℚ))) (by
        intro ℓ1 ℓ2 d hd
        have a1 := hTS.F3 n1 v1 x1 ℓ1 ℓ2 d hn1 hv.1.1 hv.1.2 hd
        have a2 := hTS.F3 n2 v2 x2 ℓ2 ℓ1 d hn2 hv.2.1 hv.2.2 ((divergesAt_symm d ℓ2 ℓ1).mp hd)
        have b1 : (locF dig n1 ℓ1 ℓ2 v1 x1 : ℚ) * scB T ≤
            (cfg2 n1 v1 x1 : ℚ) * (Fintype.card C : ℚ) ^ (n1 + 1) * (F3Ub n1 v1 x1 d.val : ℚ) := by
          unfold scB; exact_mod_cast a1
        have b2 : (locF dig n2 ℓ2 ℓ1 v2 x2 : ℚ) * scB T ≤
            (cfg2 n2 v2 x2 : ℚ) * (Fintype.card C : ℚ) ^ (n2 + 1) * (F3Ub n2 v2 x2 d.val : ℚ) := by
          unfold scB; exact_mod_cast a2
        calc (locF dig n1 ℓ1 ℓ2 v1 x1 : ℚ) * (locF dig n2 ℓ2 ℓ1 v2 x2 : ℚ) * scB T ^ 2
            = ((locF dig n1 ℓ1 ℓ2 v1 x1 : ℚ) * scB T) * ((locF dig n2 ℓ2 ℓ1 v2 x2 : ℚ) * scB T) := by ring
          _ ≤ _ := mul_le_mul b1 b2 (by positivity) (by positivity))
    have e : (∑ ℓ1 : Fin 64, (∑ ℓ2 : Fin 64, if ℓ1 = ℓ2 then 0 else
          (locF dig n1 ℓ1 ℓ2 v1 x1 : ℚ) * (locF dig n2 ℓ2 ℓ1 v2 x2 : ℚ)) * scB T ^ 2) =
        ∑ ℓ1 : Fin 64, ∑ ℓ2 : Fin 64, (if ℓ1 = ℓ2 then 0 else
          (locF dig n1 ℓ1 ℓ2 v1 x1 : ℚ) * (locF dig n2 ℓ2 ℓ1 v2 x2 : ℚ) * scB T ^ 2) := by
      apply Finset.sum_congr rfl; intro ℓ1 _
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro ℓ2 _
      split_ifs <;> simp
    rw [e]
    refine h.trans (le_of_eq ?_)
    rw [sum_fin6 (fun d => (2 : ℚ) ^ (5 - d) *
      (((cfg2 n1 v1 x1 : ℚ) * (Fintype.card C : ℚ) ^ (n1 + 1) * (F3Ub n1 v1 x1 d : ℚ)) *
        ((cfg2 n2 v2 x2 : ℚ) * (Fintype.card C : ℚ) ^ (n2 + 1) * (F3Ub n2 v2 x2 d : ℚ))))]
    unfold kXd
    simp only [if_pos hv.1, if_pos hv.2]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro d _
    rw [show n1 + n2 + 2 = (n1 + 1) + (n2 + 1) by omega, pow_add]
    ring
  · have h0 : offF2 dig n1 n2 v1 x1 v2 x2 = 0 := by
      unfold offF2
      apply Finset.sum_eq_zero; intro ℓ1 _
      apply Finset.sum_eq_zero; intro ℓ2 _
      split_ifs with he
      · rfl
      · by_cases h1 : 1 ≤ v1 ∧ v1 + x1 ≤ n1
        · have h2 : ¬ (1 ≤ v2 ∧ v2 + x2 ≤ n2) := fun h2 => hv ⟨h1, h2⟩
          rw [locF_eq_zero dig n2 ℓ2 ℓ1 v2 x2 (Ne.symm he) (by omega)]; simp
        · rw [locF_eq_zero dig n1 ℓ1 ℓ2 v1 x1 he (by omega)]; simp
    rw [h0]; simp only [zero_mul]
    positivity

include hTS in
theorem diagF2_le (n1 n2 v1 v2 : ℕ) (hn1 : 1 ≤ n1) (hn1' : n1 ≤ 10) (hn2 : 1 ≤ n2) (hn2' : n2 ≤ 10) :
    diagF2 dig n1 n2 v1 v2 * scB T ^ 2 ≤ 64 * (Fintype.card C : ℚ) ^ (n1 + n2 + 2) *
      ((if 1 ≤ v1 ∧ 1 ≤ v2 then (cfg1 n1 v1 * fUb n1 v1) * (cfg1 n2 v2 * fUb n2 v2) else 0 : ℕ) : ℚ) := by
  have hB := scB_pos T
  by_cases hv : (1 ≤ v1 ∧ v1 ≤ n1) ∧ (1 ≤ v2 ∧ v2 ≤ n2)
  · rw [if_pos ⟨hv.1.1, hv.2.1⟩]
    unfold diagF2
    rw [Finset.sum_mul]
    calc (∑ ℓ : Fin 64, (locf dig n1 ℓ v1 : ℚ) * (locf dig n2 ℓ v2 : ℚ) * scB T ^ 2)
        ≤ ∑ _ℓ : Fin 64, ((cfg1 n1 v1 : ℚ) * (Fintype.card C : ℚ) ^ (n1 + 1) * (fUb n1 v1 : ℚ)) *
            ((cfg1 n2 v2 : ℚ) * (Fintype.card C : ℚ) ^ (n2 + 1) * (fUb n2 v2 : ℚ)) := by
          apply Finset.sum_le_sum; intro ℓ _
          have a1 := hTS.f n1 v1 ℓ hn1 hn1' hv.1.1 hv.1.2
          have a2 := hTS.f n2 v2 ℓ hn2 hn2' hv.2.1 hv.2.2
          have b1 : (locf dig n1 ℓ v1 : ℚ) * scB T ≤
              (cfg1 n1 v1 : ℚ) * (Fintype.card C : ℚ) ^ (n1 + 1) * (fUb n1 v1 : ℚ) := by
            unfold scB; exact_mod_cast a1
          have b2 : (locf dig n2 ℓ v2 : ℚ) * scB T ≤
              (cfg1 n2 v2 : ℚ) * (Fintype.card C : ℚ) ^ (n2 + 1) * (fUb n2 v2 : ℚ) := by
            unfold scB; exact_mod_cast a2
          calc (locf dig n1 ℓ v1 : ℚ) * (locf dig n2 ℓ v2 : ℚ) * scB T ^ 2
              = ((locf dig n1 ℓ v1 : ℚ) * scB T) * ((locf dig n2 ℓ v2 : ℚ) * scB T) := by ring
            _ ≤ _ := mul_le_mul b1 b2 (by positivity) (by positivity)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [show n1 + n2 + 2 = (n1 + 1) + (n2 + 1) by omega, pow_add]
          push_cast; ring
  · have h0 : diagF2 dig n1 n2 v1 v2 = 0 := by
      unfold diagF2
      apply Finset.sum_eq_zero; intro ℓ _
      by_cases h1 : 1 ≤ v1 ∧ v1 ≤ n1
      · have h2 : ¬ (1 ≤ v2 ∧ v2 ≤ n2) := fun h2 => hv ⟨h1, h2⟩
        rw [locf_eq_zero dig n2 ℓ v2 (by omega)]; simp
      · rw [locf_eq_zero dig n1 ℓ v1 (by omega)]; simp
    rw [h0]; simp only [zero_mul]
    positivity

theorem sum2_bound (s t : Finset ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P] (F : ℕ → ℕ → ℚ) (G : ℕ → ℕ → ℚ)
    (c K : ℚ) (h : ∀ v x, P v x → F v x * c ≤ K * G v x) :
    (∑ v ∈ s, ∑ x ∈ t, if P v x then F v x else 0) * c ≤
      K * ∑ v ∈ s, ∑ x ∈ t, if P v x then G v x else 0 := by
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum; intro v _
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum; intro x _
  split_ifs with hp
  · exact h v x hp
  · simp

theorem sum4_bound (s1 t1 s2 t2 : Finset ℕ) (P : ℕ → ℕ → ℕ → ℕ → Prop) [∀ a b c d, Decidable (P a b c d)]
    (F G : ℕ → ℕ → ℕ → ℕ → ℚ) (c K : ℚ)
    (h : ∀ a b e f, P a b e f → F a b e f * c ≤ K * G a b e f) :
    (∑ a ∈ s1, ∑ b ∈ t1, ∑ e ∈ s2, ∑ f ∈ t2, if P a b e f then F a b e f else 0) * c ≤
      K * ∑ a ∈ s1, ∑ b ∈ t1, ∑ e ∈ s2, ∑ f ∈ t2, if P a b e f then G a b e f else 0 := by
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum; intro a _
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum; intro b _
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum; intro e _
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum; intro f _
  split_ifs with hp
  · exact h a b e f hp
  · simp

/-- **Tables + fold ⇒ kernel soundness.** -/
theorem TKSound_of_tables (hTS : TablesSound dig T.K fUb f2Ub JUb F3Ub)
    (hKF : KernelFold T fUb f2Ub JUb F3Ub) : TKSound dig T where
  hS1 := by
    intro n hn1 hn10 v hv
    by_cases hvn : 1 ≤ v ∧ v ≤ n
    · calc (∑ ℓ : Fin 64, (locf dig n ℓ v : ℚ)) * scB T = ∑ ℓ : Fin 64, (locf dig n ℓ v : ℚ) * scB T :=
            Finset.sum_mul _ _ _
        _ ≤ ∑ _ℓ : Fin 64, (cfg1 n v : ℚ) * (Fintype.card C : ℚ) ^ (n + 1) * (fUb n v : ℚ) := by
            apply Finset.sum_le_sum; intro ℓ _
            have := hTS.f n v ℓ hn1 hn10 hvn.1 hvn.2
            unfold scB; exact_mod_cast this
        _ = 64 * (Fintype.card C : ℚ) ^ (n + 1) * ((cfg1 n v * fUb n v : ℕ) : ℚ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
        _ ≤ 64 * (Fintype.card C : ℚ) ^ (n + 1) * kS1 T n v := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            unfold kS1; exact_mod_cast hKF.S1 n (by omega) hn1 v (by omega) hvn.1 hvn.2
    · have h0 : ∀ ℓ : Fin 64, locf dig n ℓ v = 0 := fun ℓ => locf_eq_zero dig n ℓ v (by omega)
      simp only [h0, Nat.cast_zero, Finset.sum_const_zero, zero_mul]
      have := kS1_nonneg T n v; positivity
  hS2 := by
    intro n hn1 hn10 v hv
    by_cases hvn : 1 ≤ v ∧ v ≤ n
    · calc (∑ ℓ : Fin 64, (locf2 dig n ℓ v : ℚ)) * scB T = ∑ ℓ : Fin 64, (locf2 dig n ℓ v : ℚ) * scB T :=
            Finset.sum_mul _ _ _
        _ ≤ ∑ _ℓ : Fin 64, (cfg1 n v : ℚ) * (Fintype.card C : ℚ) ^ (n + 2) * (f2Ub n v : ℚ) := by
            apply Finset.sum_le_sum; intro ℓ _
            have := hTS.f2 n v ℓ hn1 hn10 hvn.1 hvn.2
            unfold scB; exact_mod_cast this
        _ = 64 * (Fintype.card C : ℚ) ^ (n + 2) * ((cfg1 n v * f2Ub n v : ℕ) : ℚ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
        _ ≤ 64 * (Fintype.card C : ℚ) ^ (n + 2) * kS2 T n v := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            unfold kS2; exact_mod_cast hKF.S2 n (by omega) hn1 v (by omega) hvn.1 hvn.2
    · have h0 : ∀ ℓ : Fin 64, locf2 dig n ℓ v = 0 := fun ℓ => locf2_eq_zero dig n ℓ v (by omega)
      simp only [h0, Nat.cast_zero, Finset.sum_const_zero, zero_mul]
      have := kS2_nonneg T n v; positivity
  hSJ := by
    intro n hn1 hn10 p hp r hr
    refine (sum2_bound _ _ _ _ _ _ _ (fun v x _ => offJ_le dig T fUb f2Ub JUb F3Ub hTS n v x hn10)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hk : ((foldSJ JUb (T.mc2 + 1) n p r : ℕ) : ℚ) ≤ kSJ T n p r := by
      unfold kSJ; exact_mod_cast hKF.SJ n (by omega) hn1 p (by omega) r (by omega)
    refine le_trans (le_of_eq ?_) hk
    unfold foldSJ; push_cast
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro x _
    by_cases hc : min v (T.mc2 + 1) = p ∧ min x (T.mc2 + 1) = r
    · rw [if_pos hc]
      by_cases hv : 1 ≤ v ∧ 1 ≤ x ∧ v + x ≤ n
      · rw [if_pos hv, if_pos ⟨hv.1, hv.2.1, hv.2.2, hc.1, hc.2⟩]
      · rw [if_neg hv, if_neg (fun h => hv ⟨h.1, h.2.1, h.2.2.1⟩)]
    · rw [if_neg hc, if_neg (fun h => hc ⟨h.2.2.2.1, h.2.2.2.2⟩)]
  hM := by
    intro n1 hn1 hn1' n2 hn2 hn2' t ht
    refine (sum2_bound _ _ _ _ _ _ _ (fun v1 v2 _ =>
      diagF2_le dig T fUb f2Ub JUb F3Ub hTS n1 n2 v1 v2 hn1 hn1' hn2 hn2')).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hk : ((foldM fUb n1 n2 t : ℕ) : ℚ) ≤ kM T n1 n2 t := by
      unfold kM; exact_mod_cast hKF.M n1 (by omega) hn1 n2 (by omega) hn2 t (by omega)
    refine le_trans (le_of_eq ?_) hk
    unfold foldM; push_cast
    apply Finset.sum_congr rfl; intro v1 _
    apply Finset.sum_congr rfl; intro v2 _
    by_cases hc : min (v1 + v2) 11 = t
    · rw [if_pos hc]
      by_cases hv : 1 ≤ v1 ∧ 1 ≤ v2
      · rw [if_pos hv, if_pos ⟨hv.1, hv.2, hc⟩]
      · rw [if_neg hv, if_neg (fun h => hv ⟨h.1, h.2.1⟩)]
    · rw [if_neg hc, if_neg (fun h => hc h.2.2)]
  hX := by
    intro n1 hn1 hn1' n2 hn2 hn2' p hp r hr
    refine (sum4_bound _ _ _ _ _ _ _ _ _ (fun v1 x1 v2 x2 _ =>
      offF2_le dig T fUb f2Ub JUb F3Ub hTS n1 n2 v1 x1 v2 x2 hn1' hn2')).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hk : ((foldX F3Ub (T.mc2 + 1) n1 n2 p r : ℕ) : ℚ) ≤ kX T n1 n2 p r := by
      unfold kX; exact_mod_cast hKF.X n1 (by omega) hn1 n2 (by omega) hn2 p (by omega) r (by omega)
    refine le_trans (le_of_eq ?_) hk
    unfold foldX; push_cast; rfl
  hXA := by
    intro n hn1 hn10 p hp r hr
    refine (sum2_bound _ _ _ _ _ _ _ (fun v x _ => offF1_le dig T fUb f2Ub JUb F3Ub hTS n v x hn10)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hk : ((foldXA F3Ub (T.mc2 + 1) n p r : ℕ) : ℚ) ≤ kXA T n p r := by
      unfold kXA; exact_mod_cast hKF.XA n (by omega) hn1 p (by omega) r (by omega)
    refine le_trans (le_of_eq ?_) hk
    unfold foldXA; push_cast; rfl
  hXB := by
    intro n hn1 hn10 p hp r hr
    refine (sum2_bound _ _ _ _ _ _ _ (fun v x _ => offF1_le dig T fUb f2Ub JUb F3Ub hTS n v x hn10)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hk : ((foldXB F3Ub (T.mc2 + 1) n p r : ℕ) : ℚ) ≤ kXB T n p r := by
      unfold kXB; exact_mod_cast hKF.XB n (by omega) hn1 p (by omega) r (by omega)
    refine le_trans (le_of_eq ?_) hk
    unfold foldXB; push_cast; rfl

/-- **Bridge 2, table form**: what RHO-B1's certified tables plug into. -/
theorem exactPairCover_le_of_tables [Nonempty C] (hTS : TablesSound dig T.K fUb f2Ub JUb F3Ub)
    (hKF : KernelFold T fUb f2Ub JUb F3Ub) (hS : TKShape T) (hu : 1 ≤ T.u) (q : ℕ) :
    exactPairCover dig (2 ^ T.u) q ≤ (pairNum T q : ℝ) / (pairDen T q : ℝ) :=
  exactPairCover_le dig T (TKSound_of_tables dig T fUb f2Ub JUb F3Ub hTS hKF) hS hu q

end Derive

end ShrincsGolfCandidate.RhoB2
