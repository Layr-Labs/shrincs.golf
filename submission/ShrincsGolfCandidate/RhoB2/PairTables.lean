import ShrincsGolfCandidate.RhoB2.PairChainSound

/-!
# RHO-B2 · Table interface for RHO-B1: `TablesSound` + `KernelFold` ⇒ `TKSound` (`9L5` Butterfly)

Factorizes `TKSound` (`PairKernel.lean`, `9L5` Butterfly on `Fin 32`, `Fin 5`, `Fin 6`) into:
* `TablesSound dig K fUb f2Ub JUb F3Ub` — pointwise local upper bounds over `(dig, Fin 32, K = 96)`.
* `KernelFold fUb f2Ub JUb F3Ub` — exact pure-arithmetic fold of the tables into `tkD180_*`,
  partitioning `Fin 32 × Fin 32` off-diagonal pairs into same-group (`wTs = [16, 8, 4, 0, 0]`)
  and cross-group (`wTd = [48, 24, 12, 8, 4]`) divergence sums.

Then `TKSound_of_tables` proves `TKSound dig`, hence `exactPairCover_le_of_tables`.
-/

namespace ShrincsGolfCandidate.RhoB2

open scoped BigOperators
open Finset
open ShrincsGolfCandidate.Fable.T1.PairDP

/-! ### Combinatorial weights and mod-4 `Fin 32` off-diagonal summation -/

section FoldDefs

def cfg1 (n v : ℕ) : ℕ := n.choose v * 31 ^ (n - v)

def cfg2 (n v x : ℕ) : ℕ := n.choose v * (n - v).choose x * 30 ^ (n - v - x)

/-- Per-target mod-4 counts at divergence depth `d : Fin 5` (`[4, 2, 1, 0, 0]` vs `[12, 6, 3, 2, 1]`). -/
def cTs (d : Fin 5) : ℕ := if d.val < 3 then 2 ^ (2 - d.val) else 0
def cTd (d : Fin 5) : ℕ := 2 ^ (4 - d.val) - cTs d

/-- Scaled `8`-normalized `Fin 32` weights (`32 / 8 = 4` times `cTs`/`cTd`: `[16, 8, 4, 0, 0]` / `[48, 24, 12, 8, 4]`). -/
def wTs (d : ℕ) : ℕ := if d < 3 then 2 ^ (4 - d) else 0
def wTd (d : ℕ) : ℕ := 4 * (2 ^ (4 - d) - (if d < 3 then 2 ^ (2 - d) else 0))

theorem wTs_eq (d : Fin 5) : wTs d.val = 4 * cTs d := by
  revert d; decide

theorem wTd_eq (d : Fin 5) : wTd d.val = 4 * cTd d := by
  revert d; decide

theorem card_divergesAt_ts (ℓ1 : Fin 32) (d : Fin 5) :
    (Finset.univ.filter fun ℓ2 : Fin 32 => divergesAt d ℓ2 ℓ1 ∧ grp ℓ2.val = grp ℓ1.val).card = cTs d := by
  revert ℓ1 d; decide

theorem card_divergesAt_td (ℓ1 : Fin 32) (d : Fin 5) :
    (Finset.univ.filter fun ℓ2 : Fin 32 => divergesAt d ℓ2 ℓ1 ∧ grp ℓ2.val ≠ grp ℓ1.val).card = cTd d := by
  revert ℓ1 d; decide

def foldSJ (w : ℕ → ℕ) (JUb : ℕ → ℕ → ℕ → ℕ → ℕ) (n p r : ℕ) : ℕ :=
  ∑ v ∈ Ico 1 (n + 1), ∑ x ∈ Ico 1 (n + 1),
    if v + x ≤ n ∧ min v 8 = p ∧ min x 8 = r then
      cfg2 n v x * ∑ d ∈ range 5, w d * JUb n v x d
    else 0

def foldM (fUb : ℕ → ℕ → ℕ) (n1 n2 t : ℕ) : ℕ :=
  4 * ∑ v1 ∈ Ico 1 (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1),
    if min (v1 + v2) 11 = t then (cfg1 n1 v1 * fUb n1 v1) * (cfg1 n2 v2 * fUb n2 v2) else 0

def foldX (w : ℕ → ℕ) (F3Ub : ℕ → ℕ → ℕ → ℕ → ℕ) (n1 n2 p r : ℕ) : ℕ :=
  ∑ d ∈ range 5, w d *
    ∑ v1 ∈ Ico 1 (n1 + 1), ∑ x1 ∈ range (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1), ∑ x2 ∈ range (n2 + 1),
      if v1 + x1 ≤ n1 ∧ v2 + x2 ≤ n2 ∧ min (v1 + x2) 8 = p ∧ min (x1 + v2) 8 = r then
        (cfg2 n1 v1 x1 * F3Ub n1 v1 x1 d) * (cfg2 n2 v2 x2 * F3Ub n2 v2 x2 d)
      else 0

def foldXA (w : ℕ → ℕ) (F3Ub : ℕ → ℕ → ℕ → ℕ → ℕ) (n p r : ℕ) : ℕ :=
  cfg2 n p r * ∑ d ∈ range 5, w d * F3Ub n p r d

end FoldDefs

/-! ### Abstract RHO-B1 soundness interfaces -/

structure TablesSound {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ) (K : ℕ)
    (fUb f2Ub : ℕ → ℕ → ℕ) (JUb F3Ub : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop where
  hK : K = 96
  hf : ∀ n, 1 ≤ n → n ≤ 7 → ∀ v, 1 ≤ v → v ≤ n → ∀ ℓ : Fin 32,
    (locf dig n ℓ v : ℚ) ≤
      (Fintype.card C : ℚ) ^ (n + 1) / (2 : ℚ) ^ K * ((cfg1 n v * fUb n v : ℕ) : ℚ)
  hf2 : ∀ n, 1 ≤ n → n ≤ 10 → ∀ v, 1 ≤ v → v ≤ n → ∀ ℓ : Fin 32,
    (locf2 dig n ℓ v : ℚ) ≤
      (Fintype.card C : ℚ) ^ (n + 2) / (2 : ℚ) ^ K * ((cfg1 n v * f2Ub n v : ℕ) : ℚ)
  hJ : ∀ n, 1 ≤ n → n ≤ 10 → ∀ v, 1 ≤ v → v ≤ n → ∀ x, 1 ≤ x → x ≤ n - v →
    ∀ (d : Fin 5) (ℓ1 ℓ2 : Fin 32), divergesAt d ℓ2 ℓ1 →
      (locJ dig n ℓ1 ℓ2 v x : ℚ) ≤
        (Fintype.card C : ℚ) ^ (n + 2) / (2 : ℚ) ^ K * ((cfg2 n v x * JUb n v x d.val : ℕ) : ℚ)
  hF3 : ∀ n, 1 ≤ n → n ≤ 7 → ∀ v, 1 ≤ v → v ≤ n → ∀ x, x ≤ n - v →
    ∀ (d : Fin 5) (ℓ ℓ' : Fin 32), divergesAt d ℓ' ℓ →
      (locF dig n ℓ ℓ' v x : ℚ) ≤
        (Fintype.card C : ℚ) ^ (n + 1) / (2 : ℚ) ^ K * ((cfg2 n v x * F3Ub n v x d.val : ℕ) : ℚ)

structure KernelFold (fUb f2Ub : ℕ → ℕ → ℕ) (JUb F3Ub : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop where
  hS1 : ∀ n, 1 ≤ n → n ≤ 7 → ∀ v, 1 ≤ v → v ≤ n →
    ((cfg1 n v * fUb n v : ℕ) : ℚ) ≤ kS1_1 n v
  hS2 : ∀ n, 1 ≤ n → n ≤ 10 → ∀ v, 1 ≤ v → v ≤ n →
    ((4 * (cfg1 n v * f2Ub n v) : ℕ) : ℚ) ≤ kS2_4 n v
  hSJts : ∀ n, 1 ≤ n → n ≤ 10 → ∀ p, 1 ≤ p → p ≤ 8 → ∀ r, 1 ≤ r → r ≤ 8 →
    ((foldSJ wTs JUb n p r : ℕ) : ℚ) ≤ kSJts n p r
  hSJtd : ∀ n, 1 ≤ n → n ≤ 10 → ∀ p, 1 ≤ p → p ≤ 8 → ∀ r, 1 ≤ r → r ≤ 8 →
    ((foldSJ wTd JUb n p r : ℕ) : ℚ) ≤ kSJtd n p r
  hM : ∀ n1, 1 ≤ n1 → n1 ≤ 7 → ∀ n2, n1 ≤ n2 → n2 ≤ 7 → ∀ t, 1 ≤ t → t ≤ 11 →
    ((foldM fUb n1 n2 t : ℕ) : ℚ) ≤ kM_tri n1 n2 t
  hXts : ∀ n1, 1 ≤ n1 → n1 ≤ 7 → ∀ n2, n1 ≤ n2 → n2 ≤ 7 →
    ∀ p, 1 ≤ p → p ≤ 8 → ∀ r, 1 ≤ r → r ≤ 8 →
    ((foldX wTs F3Ub n1 n2 p r : ℕ) : ℚ) ≤ kXts_tri n1 n2 p r
  hXtd : ∀ n1, 1 ≤ n1 → n1 ≤ 7 → ∀ n2, n1 ≤ n2 → n2 ≤ 7 →
    ∀ p, 1 ≤ p → p ≤ 8 → ∀ r, 1 ≤ r → r ≤ 8 →
    ((foldX wTd F3Ub n1 n2 p r : ℕ) : ℚ) ≤ kXtd_tri n1 n2 p r
  hXAs : ∀ n, 1 ≤ n → n ≤ 7 → ∀ p, 1 ≤ p → p ≤ n → ∀ r, r < n →
    ((foldXA wTs F3Ub n p r : ℕ) : ℚ) ≤ kXAs n p r
  hXAd : ∀ n, 1 ≤ n → n ≤ 7 → ∀ p, 1 ≤ p → p ≤ n → ∀ r, r < n →
    ((foldXA wTd F3Ub n p r : ℕ) : ℚ) ≤ kXAd n p r

/-! ### Off-diagonal group-partitioned bounds on `Fin 32` -/

section OffSum

private theorem off_ts_sum_le (F : Fin 32 → Fin 32 → ℚ) (G : Fin 5 → ℚ)
    (hF : ∀ (d : Fin 5) (ℓ1 ℓ2 : Fin 32), divergesAt d ℓ2 ℓ1 → F ℓ1 ℓ2 ≤ G d) :
    ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, (if ℓ1 ≠ ℓ2 ∧ grp ℓ1.val = grp ℓ2.val then F ℓ1 ℓ2 else 0) ≤
      32 * ∑ d : Fin 5, (cTs d : ℚ) * G d := by
  have hcell : ∀ ℓ1 ℓ2 : Fin 32,
      (if ℓ1 ≠ ℓ2 ∧ grp ℓ1.val = grp ℓ2.val then F ℓ1 ℓ2 else 0) ≤
        ∑ d : Fin 5, if divergesAt d ℓ2 ℓ1 ∧ grp ℓ2.val = grp ℓ1.val then G d else 0 := by
    intro ℓ1 ℓ2
    by_cases h : ℓ1 ≠ ℓ2 ∧ grp ℓ1.val = grp ℓ2.val
    · rw [if_pos h]
      obtain ⟨d0, hd0, huniq⟩ := exists_unique_divergesAt ℓ1 ℓ2 h.1.symm
      have heq : (∑ d : Fin 5, if divergesAt d ℓ2 ℓ1 ∧ grp ℓ2.val = grp ℓ1.val then G d else 0) =
          G d0 := by
        rw [Finset.sum_eq_single d0]
        · rw [if_pos ⟨hd0, h.2.symm⟩]
        · intro d _ hne
          rw [if_neg (fun h' => hne (huniq d h'.1))]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [heq]
      exact hF d0 ℓ1 ℓ2 hd0
    · rw [if_neg h]
      have h0 : (∑ d : Fin 5, if divergesAt d ℓ2 ℓ1 ∧ grp ℓ2.val = grp ℓ1.val then G d else 0) = 0 := by
        apply Finset.sum_eq_zero; intro d _
        rw [if_neg]
        rintro ⟨hd, hg⟩
        exact h ⟨fun he => not_divergesAt_self d ℓ1 (he ▸ hd), hg.symm⟩
      rw [h0]
  calc ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, (if ℓ1 ≠ ℓ2 ∧ grp ℓ1.val = grp ℓ2.val then F ℓ1 ℓ2 else 0)
      ≤ ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, ∑ d : Fin 5,
          if divergesAt d ℓ2 ℓ1 ∧ grp ℓ2.val = grp ℓ1.val then G d else 0 :=
        Finset.sum_le_sum fun ℓ1 _ => Finset.sum_le_sum fun ℓ2 _ => hcell ℓ1 ℓ2
    _ = ∑ ℓ1 : Fin 32, ∑ d : Fin 5, ∑ ℓ2 : Fin 32,
          if divergesAt d ℓ2 ℓ1 ∧ grp ℓ2.val = grp ℓ1.val then G d else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ _ℓ1 : Fin 32, ∑ d : Fin 5, (cTs d : ℚ) * G d := by
        refine Finset.sum_congr rfl fun ℓ1 _ => Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, card_divergesAt_ts, nsmul_eq_mul]
    _ = 32 * ∑ d : Fin 5, (cTs d : ℚ) * G d := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

private theorem off_td_sum_le (F : Fin 32 → Fin 32 → ℚ) (G : Fin 5 → ℚ)
    (hF : ∀ (d : Fin 5) (ℓ1 ℓ2 : Fin 32), divergesAt d ℓ2 ℓ1 → F ℓ1 ℓ2 ≤ G d) :
    ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, (if grp ℓ1.val ≠ grp ℓ2.val then F ℓ1 ℓ2 else 0) ≤
      32 * ∑ d : Fin 5, (cTd d : ℚ) * G d := by
  have hcell : ∀ ℓ1 ℓ2 : Fin 32,
      (if grp ℓ1.val ≠ grp ℓ2.val then F ℓ1 ℓ2 else 0) ≤
        ∑ d : Fin 5, if divergesAt d ℓ2 ℓ1 ∧ grp ℓ2.val ≠ grp ℓ1.val then G d else 0 := by
    intro ℓ1 ℓ2
    by_cases h : grp ℓ1.val ≠ grp ℓ2.val
    · rw [if_pos h]
      have hne : ℓ2 ≠ ℓ1 := fun he => h (he ▸ rfl)
      obtain ⟨d0, hd0, huniq⟩ := exists_unique_divergesAt ℓ1 ℓ2 hne
      have heq : (∑ d : Fin 5, if divergesAt d ℓ2 ℓ1 ∧ grp ℓ2.val ≠ grp ℓ1.val then G d else 0) =
          G d0 := by
        rw [Finset.sum_eq_single d0]
        · rw [if_pos ⟨hd0, h.symm⟩]
        · intro d _ hne'
          rw [if_neg (fun h' => hne' (huniq d h'.1))]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [heq]
      exact hF d0 ℓ1 ℓ2 hd0
    · rw [if_neg h]
      have h0 : (∑ d : Fin 5, if divergesAt d ℓ2 ℓ1 ∧ grp ℓ2.val ≠ grp ℓ1.val then G d else 0) = 0 := by
        apply Finset.sum_eq_zero; intro d _
        rw [if_neg]
        rintro ⟨_, hg⟩
        exact h hg.symm
      rw [h0]
  calc ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, (if grp ℓ1.val ≠ grp ℓ2.val then F ℓ1 ℓ2 else 0)
      ≤ ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, ∑ d : Fin 5,
          if divergesAt d ℓ2 ℓ1 ∧ grp ℓ2.val ≠ grp ℓ1.val then G d else 0 :=
        Finset.sum_le_sum fun ℓ1 _ => Finset.sum_le_sum fun ℓ2 _ => hcell ℓ1 ℓ2
    _ = ∑ ℓ1 : Fin 32, ∑ d : Fin 5, ∑ ℓ2 : Fin 32,
          if divergesAt d ℓ2 ℓ1 ∧ grp ℓ2.val ≠ grp ℓ1.val then G d else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ _ℓ1 : Fin 32, ∑ d : Fin 5, (cTd d : ℚ) * G d := by
        refine Finset.sum_congr rfl fun ℓ1 _ => Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, card_divergesAt_td, nsmul_eq_mul]
    _ = 32 * ∑ d : Fin 5, (cTd d : ℚ) * G d := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

private theorem locJ_sum_gt_zero {C : Type} [Fintype C] (dig : C → Fin 6 → ℕ)
    {n v x : ℕ} (h : n < v + x) {ℓ1 ℓ2 : Fin 32} (hne : ℓ1 ≠ ℓ2) :
    locJ dig n ℓ1 ℓ2 v x = 0 := by
  unfold locJ
  apply Finset.sum_eq_zero; intro y _
  rw [if_neg]
  rintro ⟨rfl, rfl, _⟩
  exact absurd (hitL_two_le y.2.2 ℓ1 ℓ2 hne) (by omega)

end OffSum

/-! ### `TablesSound` + `KernelFold` ⇒ `TKSound` ⇒ `exactPairCover_le_of_tables` -/

section Reduce

private theorem scB96_eq_pow (K : ℕ) (hK : K = 96) : scB96 = (2 : ℚ) ^ K := by
  rw [hK, scB96_eq]

private theorem pow_96_pos : (0 : ℚ) < (2 : ℚ) ^ 96 := by positivity

private theorem sum_four_swap_fin5 (n1 n2 : ℕ) (g : Fin 5 → ℕ → ℕ → ℕ → ℕ → ℚ) :
    (∑ v1 ∈ Ico 1 (n1 + 1), ∑ x1 ∈ range (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1), ∑ x2 ∈ range (n2 + 1),
        ∑ d : Fin 5, g d v1 x1 v2 x2) =
      ∑ d : Fin 5, ∑ v1 ∈ Ico 1 (n1 + 1), ∑ x1 ∈ range (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1),
        ∑ x2 ∈ range (n2 + 1), g d v1 x1 v2 x2 := by
  simp_rw [Finset.sum_comm (s := range (n2 + 1)) (t := (univ : Finset (Fin 5)))]
  simp_rw [Finset.sum_comm (s := Ico 1 (n2 + 1)) (t := (univ : Finset (Fin 5)))]
  simp_rw [Finset.sum_comm (s := range (n1 + 1)) (t := (univ : Finset (Fin 5)))]
  exact Finset.sum_comm

private theorem mul_sum_four (c : ℚ) (n1 n2 : ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℚ) :
    c * (∑ v1 ∈ Ico 1 (n1 + 1), ∑ x1 ∈ range (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1),
        ∑ x2 ∈ range (n2 + 1), g v1 x1 v2 x2) =
      ∑ v1 ∈ Ico 1 (n1 + 1), ∑ x1 ∈ range (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1),
        ∑ x2 ∈ range (n2 + 1), c * g v1 x1 v2 x2 := by
  simp_rw [Finset.mul_sum]

private theorem tk_hS1_aux {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ)
    (K : ℕ) (fUb f2Ub : ℕ → ℕ → ℕ) (JUb F3Ub : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hTS : TablesSound dig K fUb f2Ub JUb F3Ub)
    (hKF : KernelFold fUb f2Ub JUb F3Ub) :
    ∀ n, 1 ≤ n → n ≤ 7 → ∀ v, 1 ≤ v → v ≤ n →
      (∑ ℓ : Fin 32, (locf dig n ℓ v : ℚ)) * scB96 ≤
        32 * (Fintype.card C : ℚ) ^ (n + 1) * kS1_1 n v := by
  have h2K : (2 : ℚ) ^ K = scB96 := (scB96_eq_pow K hTS.hK).symm
  have hsB := scB96_pos
  have hsB0 : (scB96 : ℚ) ≠ 0 := ne_of_gt hsB
  intro n hn1 hn7 v hv1 hvn
  have hsum : ∑ ℓ : Fin 32, (locf dig n ℓ v : ℚ) ≤
      32 * ((Fintype.card C : ℚ) ^ (n + 1) / scB96 * ((cfg1 n v * fUb n v : ℕ) : ℚ)) := by
    calc ∑ ℓ : Fin 32, (locf dig n ℓ v : ℚ)
        ≤ ∑ _ℓ : Fin 32, (Fintype.card C : ℚ) ^ (n + 1) / scB96 * ((cfg1 n v * fUb n v : ℕ) : ℚ) := by
          apply Finset.sum_le_sum; intro ℓ _
          simpa [h2K] using hTS.hf n hn1 hn7 v hv1 hvn ℓ
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  calc (∑ ℓ : Fin 32, (locf dig n ℓ v : ℚ)) * scB96
      ≤ (32 * ((Fintype.card C : ℚ) ^ (n + 1) / scB96 * ((cfg1 n v * fUb n v : ℕ) : ℚ))) * scB96 :=
        mul_le_mul_of_nonneg_right hsum hsB.le
    _ = 32 * (Fintype.card C : ℚ) ^ (n + 1) * ((cfg1 n v * fUb n v : ℕ) : ℚ) := by
        field_simp
    _ ≤ 32 * (Fintype.card C : ℚ) ^ (n + 1) * kS1_1 n v :=
        mul_le_mul_of_nonneg_left (hKF.hS1 n hn1 hn7 v hv1 hvn) (by positivity)

private theorem tk_hS2_aux {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ)
    (K : ℕ) (fUb f2Ub : ℕ → ℕ → ℕ) (JUb F3Ub : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hTS : TablesSound dig K fUb f2Ub JUb F3Ub)
    (hKF : KernelFold fUb f2Ub JUb F3Ub) :
    ∀ n, 1 ≤ n → n ≤ 10 → ∀ v, 1 ≤ v → v ≤ n →
      4 * (∑ ℓ : Fin 32, (locf2 dig n ℓ v : ℚ)) * scB96 ≤
        32 * (Fintype.card C : ℚ) ^ (n + 2) * kS2_4 n v := by
  have h2K : (2 : ℚ) ^ K = scB96 := (scB96_eq_pow K hTS.hK).symm
  have hsB := scB96_pos
  have hsB0 : (scB96 : ℚ) ≠ 0 := ne_of_gt hsB
  intro n hn1 hn10 v hv1 hvn
  have hsum : ∑ ℓ : Fin 32, (locf2 dig n ℓ v : ℚ) ≤
      32 * ((Fintype.card C : ℚ) ^ (n + 2) / scB96 * ((cfg1 n v * f2Ub n v : ℕ) : ℚ)) := by
    calc ∑ ℓ : Fin 32, (locf2 dig n ℓ v : ℚ)
        ≤ ∑ _ℓ : Fin 32, (Fintype.card C : ℚ) ^ (n + 2) / scB96 * ((cfg1 n v * f2Ub n v : ℕ) : ℚ) := by
          apply Finset.sum_le_sum; intro ℓ _
          simpa [h2K] using hTS.hf2 n hn1 hn10 v hv1 hvn ℓ
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  calc 4 * (∑ ℓ : Fin 32, (locf2 dig n ℓ v : ℚ)) * scB96
      ≤ 4 * (32 * ((Fintype.card C : ℚ) ^ (n + 2) / scB96 * ((cfg1 n v * f2Ub n v : ℕ) : ℚ))) * scB96 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by norm_num)) hsB.le
    _ = 32 * (Fintype.card C : ℚ) ^ (n + 2) * ((4 * (cfg1 n v * f2Ub n v) : ℕ) : ℚ) := by
        push_cast; field_simp
    _ ≤ 32 * (Fintype.card C : ℚ) ^ (n + 2) * kS2_4 n v :=
        mul_le_mul_of_nonneg_left (hKF.hS2 n hn1 hn10 v hv1 hvn) (by positivity)

private theorem tk_hSJ_gen {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ)
    (K : ℕ) (fUb f2Ub : ℕ → ℕ → ℕ) (JUb F3Ub : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hTS : TablesSound dig K fUb f2Ub JUb F3Ub)
    (cD : Fin 5 → ℕ) (wD : ℕ → ℕ)
    (offSum : (Fin 32 → Fin 32 → ℚ) → ℚ)
    (offJD : (C → Fin 6 → ℕ) → ℕ → ℕ → ℕ → ℚ)
    (kSJ : ℕ → ℕ → ℕ → ℚ)
    (hw : ∀ d : Fin 5, wD d.val = 4 * cD d)
    (hoff_def : ∀ n v x, offJD dig n v x = offSum (fun ℓ1 ℓ2 => (locJ dig n ℓ1 ℓ2 v x : ℚ)))
    (hoff_le : ∀ (F : Fin 32 → Fin 32 → ℚ) (G : Fin 5 → ℚ),
      (∀ (d : Fin 5) (ℓ1 ℓ2 : Fin 32), divergesAt d ℓ2 ℓ1 → F ℓ1 ℓ2 ≤ G d) →
      offSum F ≤ 32 * ∑ d : Fin 5, (cD d : ℚ) * G d)
    (hoff_zero : ∀ n v x, n < v + x → offJD dig n v x = 0)
    (hk : ∀ n, 1 ≤ n → n ≤ 10 → ∀ p, 1 ≤ p → p ≤ 8 → ∀ r, 1 ≤ r → r ≤ 8 →
      ((foldSJ wD JUb n p r : ℕ) : ℚ) ≤ kSJ n p r)
    (hk_nn : ∀ n p r, 0 ≤ kSJ n p r) :
    ∀ n, 1 ≤ n → n ≤ 10 → ∀ p, 1 ≤ p → p ≤ 8 → ∀ r, 1 ≤ r → r ≤ 8 →
      (∑ v ∈ Ico 1 (n + 1), ∑ x ∈ Ico 1 (n + 1),
          if min v 8 = p ∧ min x 8 = r then offJD dig n v x else 0) * scB96 ≤
        8 * (Fintype.card C : ℚ) ^ (n + 2) * kSJ n p r := by
  have h2K : (2 : ℚ) ^ K = scB96 := (scB96_eq_pow K hTS.hK).symm
  have hsB := scB96_pos
  have hsB0 : (scB96 : ℚ) ≠ 0 := ne_of_gt hsB
  intro n hn1 hn10 p hp1 hp8 r hr1 hr8
  have hterm : ∀ v ∈ Ico 1 (n + 1), ∀ x ∈ Ico 1 (n + 1),
      (if min v 8 = p ∧ min x 8 = r then offJD dig n v x else 0) * scB96 ≤
        8 * (Fintype.card C : ℚ) ^ (n + 2) *
          ((if v + x ≤ n ∧ min v 8 = p ∧ min x 8 = r then
              cfg2 n v x * ∑ d ∈ range 5, wD d * JUb n v x d else 0 : ℕ) : ℚ) := by
    intro v hv x hx
    rw [Finset.mem_Ico] at hv hx
    by_cases hpr : min v 8 = p ∧ min x 8 = r
    · by_cases hsum : v + x ≤ n
      · rw [if_pos hpr, if_pos ⟨hsum, hpr⟩, hoff_def]
        have hoff := hoff_le (fun ℓ1 ℓ2 => (locJ dig n ℓ1 ℓ2 v x : ℚ))
          (fun d => (Fintype.card C : ℚ) ^ (n + 2) / scB96 * ((cfg2 n v x * JUb n v x d.val : ℕ) : ℚ))
          (fun d ℓ1 ℓ2 hd => by
            simpa [h2K] using hTS.hJ n hn1 hn10 v hv.1 (by omega) x hx.1 (by omega) d ℓ1 ℓ2 hd)
        have hrw : 32 * ∑ d : Fin 5, (cD d : ℚ) *
            ((Fintype.card C : ℚ) ^ (n + 2) / scB96 * ((cfg2 n v x * JUb n v x d.val : ℕ) : ℚ)) =
            8 * (Fintype.card C : ℚ) ^ (n + 2) / scB96 *
              ((cfg2 n v x * ∑ d ∈ range 5, wD d * JUb n v x d : ℕ) : ℚ) := by
          rw [← Fin.sum_univ_eq_sum_range]
          simp_rw [hw]
          push_cast
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          field_simp
          ring
        rw [hrw] at hoff
        calc offSum (fun ℓ1 ℓ2 => (locJ dig n ℓ1 ℓ2 v x : ℚ)) * scB96
            ≤ (8 * (Fintype.card C : ℚ) ^ (n + 2) / scB96 *
                ((cfg2 n v x * ∑ d ∈ range 5, wD d * JUb n v x d : ℕ) : ℚ)) * scB96 :=
              mul_le_mul_of_nonneg_right hoff hsB.le
          _ = _ := by field_simp
      · rw [if_pos hpr, if_neg (fun h' => hsum h'.1), hoff_zero n v x (by omega),
          zero_mul, Nat.cast_zero, mul_zero]
    · have h0 : ¬ (v + x ≤ n ∧ min v 8 = p ∧ min x 8 = r) := fun h' => hpr h'.2
      rw [if_neg hpr, if_neg h0, zero_mul, Nat.cast_zero, mul_zero]
  calc (∑ v ∈ Ico 1 (n + 1), ∑ x ∈ Ico 1 (n + 1),
          if min v 8 = p ∧ min x 8 = r then offJD dig n v x else 0) * scB96
      = ∑ v ∈ Ico 1 (n + 1), ∑ x ∈ Ico 1 (n + 1),
          (if min v 8 = p ∧ min x 8 = r then offJD dig n v x else 0) * scB96 := by
        simp_rw [Finset.sum_mul]
    _ ≤ ∑ v ∈ Ico 1 (n + 1), ∑ x ∈ Ico 1 (n + 1),
          8 * (Fintype.card C : ℚ) ^ (n + 2) *
            ((if v + x ≤ n ∧ min v 8 = p ∧ min x 8 = r then
                cfg2 n v x * ∑ d ∈ range 5, wD d * JUb n v x d else 0 : ℕ) : ℚ) :=
        Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun x hx => hterm v hv x hx
    _ = 8 * (Fintype.card C : ℚ) ^ (n + 2) * ((foldSJ wD JUb n p r : ℕ) : ℚ) := by
        unfold foldSJ; push_cast; simp_rw [Finset.mul_sum]
    _ ≤ 8 * (Fintype.card C : ℚ) ^ (n + 2) * kSJ n p r :=
        mul_le_mul_of_nonneg_left (hk n hn1 hn10 p hp1 hp8 r hr1 hr8) (by positivity)

private theorem tk_hM_aux {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ)
    (K : ℕ) (fUb f2Ub : ℕ → ℕ → ℕ) (JUb F3Ub : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hTS : TablesSound dig K fUb f2Ub JUb F3Ub)
    (hKF : KernelFold fUb f2Ub JUb F3Ub) :
    ∀ n1, 1 ≤ n1 → n1 ≤ 7 → ∀ n2, n1 ≤ n2 → n2 ≤ 7 → ∀ t, 1 ≤ t → t ≤ 11 →
      4 * (∑ v1 ∈ Ico 1 (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1),
          if min (v1 + v2) 11 = t then diagF2 dig n1 n2 v1 v2 else 0) * scB96 ^ 2 ≤
        32 * (Fintype.card C : ℚ) ^ (n1 + n2 + 2) * kM_tri n1 n2 t := by
  have h2K : (2 : ℚ) ^ K = scB96 := (scB96_eq_pow K hTS.hK).symm
  have hsB := scB96_pos
  have hsB0 : (scB96 : ℚ) ≠ 0 := ne_of_gt hsB
  intro n1 hn1 hn17 n2 hn12 hn27 t ht1 ht11
  have hterm : ∀ v1 ∈ Ico 1 (n1 + 1), ∀ v2 ∈ Ico 1 (n2 + 1),
      4 * (if min (v1 + v2) 11 = t then diagF2 dig n1 n2 v1 v2 else 0) * scB96 ^ 2 ≤
        32 * (Fintype.card C : ℚ) ^ (n1 + n2 + 2) *
          ((4 * (if min (v1 + v2) 11 = t then
              (cfg1 n1 v1 * fUb n1 v1) * (cfg1 n2 v2 * fUb n2 v2) else 0) : ℕ) : ℚ) := by
    intro v1 hv1 v2 hv2
    rw [Finset.mem_Ico] at hv1 hv2
    by_cases ht : min (v1 + v2) 11 = t
    · rw [if_pos ht, if_pos ht]
      unfold diagF2
      have hsum : ∑ ℓ : Fin 32, (locf dig n1 ℓ v1 : ℚ) * (locf dig n2 ℓ v2 : ℚ) ≤
          32 * ((Fintype.card C : ℚ) ^ (n1 + n2 + 2) / scB96 ^ 2 *
            (((cfg1 n1 v1 * fUb n1 v1) * (cfg1 n2 v2 * fUb n2 v2) : ℕ) : ℚ)) := by
        calc ∑ ℓ : Fin 32, (locf dig n1 ℓ v1 : ℚ) * (locf dig n2 ℓ v2 : ℚ)
            ≤ ∑ _ℓ : Fin 32, (Fintype.card C : ℚ) ^ (n1 + n2 + 2) / scB96 ^ 2 *
                (((cfg1 n1 v1 * fUb n1 v1) * (cfg1 n2 v2 * fUb n2 v2) : ℕ) : ℚ) := by
              apply Finset.sum_le_sum; intro ℓ _
              have hf1 := hTS.hf n1 hn1 hn17 v1 hv1.1 (by omega) ℓ
              have hf2 := hTS.hf n2 (by omega) hn27 v2 hv2.1 (by omega) ℓ
              rw [h2K] at hf1 hf2
              have hm := mul_le_mul hf1 hf2 (Nat.cast_nonneg _) (by positivity)
              refine hm.trans_eq ?_
              push_cast; rw [pow_add]; field_simp; ring
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
      calc 4 * (∑ ℓ : Fin 32, (locf dig n1 ℓ v1 : ℚ) * (locf dig n2 ℓ v2 : ℚ)) * scB96 ^ 2
          ≤ 4 * (32 * ((Fintype.card C : ℚ) ^ (n1 + n2 + 2) / scB96 ^ 2 *
              (((cfg1 n1 v1 * fUb n1 v1) * (cfg1 n2 v2 * fUb n2 v2) : ℕ) : ℚ))) * scB96 ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by norm_num)) (by positivity)
        _ = _ := by push_cast; field_simp
    · rw [if_neg ht, if_neg ht, mul_zero, zero_mul, mul_zero, Nat.cast_zero, mul_zero]
  calc 4 * (∑ v1 ∈ Ico 1 (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1),
          if min (v1 + v2) 11 = t then diagF2 dig n1 n2 v1 v2 else 0) * scB96 ^ 2
      = ∑ v1 ∈ Ico 1 (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1),
          4 * (if min (v1 + v2) 11 = t then diagF2 dig n1 n2 v1 v2 else 0) * scB96 ^ 2 := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ ∑ v1 ∈ Ico 1 (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1),
          32 * (Fintype.card C : ℚ) ^ (n1 + n2 + 2) *
            ((4 * (if min (v1 + v2) 11 = t then
                (cfg1 n1 v1 * fUb n1 v1) * (cfg1 n2 v2 * fUb n2 v2) else 0) : ℕ) : ℚ) :=
        Finset.sum_le_sum fun v1 hv1 => Finset.sum_le_sum fun v2 hv2 => hterm v1 hv1 v2 hv2
    _ = 32 * (Fintype.card C : ℚ) ^ (n1 + n2 + 2) * ((foldM fUb n1 n2 t : ℕ) : ℚ) := by
        unfold foldM; push_cast; simp_rw [Finset.mul_sum]
    _ ≤ 32 * (Fintype.card C : ℚ) ^ (n1 + n2 + 2) * kM_tri n1 n2 t :=
        mul_le_mul_of_nonneg_left (hKF.hM n1 hn1 hn17 n2 hn12 hn27 t ht1 ht11) (by positivity)

private theorem tk_hX_gen {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ)
    (K : ℕ) (fUb f2Ub : ℕ → ℕ → ℕ) (JUb F3Ub : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hTS : TablesSound dig K fUb f2Ub JUb F3Ub)
    (cD : Fin 5 → ℕ) (wD : ℕ → ℕ)
    (offSum : (Fin 32 → Fin 32 → ℚ) → ℚ)
    (offF2D : (C → Fin 6 → ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℚ)
    (kX : ℕ → ℕ → ℕ → ℕ → ℚ)
    (hw : ∀ d : Fin 5, wD d.val = 4 * cD d)
    (hoff_def : ∀ n1 n2 v1 x1 v2 x2,
      offF2D dig n1 n2 v1 x1 v2 x2 =
        offSum (fun ℓ1 ℓ2 => (locF dig n1 ℓ1 ℓ2 v1 x1 : ℚ) * (locF dig n2 ℓ2 ℓ1 v2 x2 : ℚ)))
    (hoff_le : ∀ (F : Fin 32 → Fin 32 → ℚ) (G : Fin 5 → ℚ),
      (∀ (d : Fin 5) (ℓ1 ℓ2 : Fin 32), divergesAt d ℓ2 ℓ1 → F ℓ1 ℓ2 ≤ G d) →
      offSum F ≤ 32 * ∑ d : Fin 5, (cD d : ℚ) * G d)
    (hoff_zero : ∀ n1 n2 v1 x1 v2 x2,
      (n1 < v1 + x1 ∨ n2 < v2 + x2) → offF2D dig n1 n2 v1 x1 v2 x2 = 0)
    (hk : ∀ n1, 1 ≤ n1 → n1 ≤ 7 → ∀ n2, n1 ≤ n2 → n2 ≤ 7 →
      ∀ p, 1 ≤ p → p ≤ 8 → ∀ r, 1 ≤ r → r ≤ 8 →
      ((foldX wD F3Ub n1 n2 p r : ℕ) : ℚ) ≤ kX n1 n2 p r) :
    ∀ n1, 1 ≤ n1 → n1 ≤ 7 → ∀ n2, n1 ≤ n2 → n2 ≤ 7 →
      ∀ p, 1 ≤ p → p ≤ 8 → ∀ r, 1 ≤ r → r ≤ 8 →
      (∑ v1 ∈ Ico 1 (n1 + 1), ∑ x1 ∈ range (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1), ∑ x2 ∈ range (n2 + 1),
          if min (v1 + x2) 8 = p ∧ min (x1 + v2) 8 = r then
            offF2D dig n1 n2 v1 x1 v2 x2 else 0) * scB96 ^ 2 ≤
        8 * (Fintype.card C : ℚ) ^ (n1 + n2 + 2) * kX n1 n2 p r := by
  have h2K : (2 : ℚ) ^ K = scB96 := (scB96_eq_pow K hTS.hK).symm
  have hsB := scB96_pos
  have hsB0 : (scB96 : ℚ) ≠ 0 := ne_of_gt hsB
  intro n1 hn1 hn17 n2 hn12 hn27 p hp1 hp8 r hr1 hr8
  have hterm : ∀ v1 ∈ Ico 1 (n1 + 1), ∀ x1 ∈ range (n1 + 1),
      ∀ v2 ∈ Ico 1 (n2 + 1), ∀ x2 ∈ range (n2 + 1),
      (if min (v1 + x2) 8 = p ∧ min (x1 + v2) 8 = r then
          offF2D dig n1 n2 v1 x1 v2 x2 else 0) * scB96 ^ 2 ≤
        8 * (Fintype.card C : ℚ) ^ (n1 + n2 + 2) *
          ∑ d : Fin 5, ((wD d.val *
            if v1 + x1 ≤ n1 ∧ v2 + x2 ≤ n2 ∧ min (v1 + x2) 8 = p ∧ min (x1 + v2) 8 = r then
              (cfg2 n1 v1 x1 * F3Ub n1 v1 x1 d.val) * (cfg2 n2 v2 x2 * F3Ub n2 v2 x2 d.val)
            else 0 : ℕ) : ℚ) := by
    intro v1 hv1 x1 hx1 v2 hv2 x2 hx2
    rw [Finset.mem_Ico] at hv1 hv2
    rw [Finset.mem_range] at hx1 hx2
    by_cases hpr : min (v1 + x2) 8 = p ∧ min (x1 + v2) 8 = r
    · by_cases hsum : v1 + x1 ≤ n1 ∧ v2 + x2 ≤ n2
      · have hcond : v1 + x1 ≤ n1 ∧ v2 + x2 ≤ n2 ∧ min (v1 + x2) 8 = p ∧ min (x1 + v2) 8 = r :=
          ⟨hsum.1, hsum.2, hpr.1, hpr.2⟩
        rw [if_pos hpr, hoff_def]
        have hoff := hoff_le
          (fun ℓ1 ℓ2 => (locF dig n1 ℓ1 ℓ2 v1 x1 : ℚ) * (locF dig n2 ℓ2 ℓ1 v2 x2 : ℚ))
          (fun d => (Fintype.card C : ℚ) ^ (n1 + n2 + 2) / scB96 ^ 2 *
            (((cfg2 n1 v1 x1 * F3Ub n1 v1 x1 d.val) * (cfg2 n2 v2 x2 * F3Ub n2 v2 x2 d.val) : ℕ) : ℚ))
          (fun d ℓ1 ℓ2 hd => by
            have h1 := hTS.hF3 n1 hn1 hn17 v1 hv1.1 (by omega) x1 (by omega) d ℓ1 ℓ2 hd
            have h2 := hTS.hF3 n2 (by omega) hn27 v2 hv2.1 (by omega) x2 (by omega) d ℓ2 ℓ1
              ((divergesAt_symm d ℓ2 ℓ1).mp hd)
            rw [h2K] at h1 h2
            have hm := mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
            refine hm.trans_eq ?_
            push_cast; rw [pow_add]; field_simp; ring)
        have hrw : 32 * ∑ d : Fin 5, (cD d : ℚ) *
            ((Fintype.card C : ℚ) ^ (n1 + n2 + 2) / scB96 ^ 2 *
              (((cfg2 n1 v1 x1 * F3Ub n1 v1 x1 d.val) * (cfg2 n2 v2 x2 * F3Ub n2 v2 x2 d.val) : ℕ) : ℚ)) =
            8 * (Fintype.card C : ℚ) ^ (n1 + n2 + 2) / scB96 ^ 2 *
              ∑ d : Fin 5, ((wD d.val *
                if v1 + x1 ≤ n1 ∧ v2 + x2 ≤ n2 ∧ min (v1 + x2) 8 = p ∧ min (x1 + v2) 8 = r then
                  (cfg2 n1 v1 x1 * F3Ub n1 v1 x1 d.val) * (cfg2 n2 v2 x2 * F3Ub n2 v2 x2 d.val)
                else 0 : ℕ) : ℚ) := by
          simp_rw [if_pos hcond, hw]
          push_cast
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          field_simp
          ring
        rw [hrw] at hoff
        calc offSum (fun ℓ1 ℓ2 => (locF dig n1 ℓ1 ℓ2 v1 x1 : ℚ) * (locF dig n2 ℓ2 ℓ1 v2 x2 : ℚ)) * scB96 ^ 2
            ≤ (8 * (Fintype.card C : ℚ) ^ (n1 + n2 + 2) / scB96 ^ 2 *
                ∑ d : Fin 5, _) * scB96 ^ 2 :=
              mul_le_mul_of_nonneg_right hoff (by positivity)
          _ = _ := by field_simp
      · have hneg : ¬ (v1 + x1 ≤ n1 ∧ v2 + x2 ≤ n2 ∧ min (v1 + x2) 8 = p ∧ min (x1 + v2) 8 = r) :=
          fun h' => hsum ⟨h'.1, h'.2.1⟩
        rw [if_pos hpr, hoff_zero n1 n2 v1 x1 v2 x2 (by omega), zero_mul]
        simp only [if_neg hneg, mul_zero, Nat.cast_zero, Finset.sum_const_zero, le_refl]
    · have hneg : ¬ (v1 + x1 ≤ n1 ∧ v2 + x2 ≤ n2 ∧ min (v1 + x2) 8 = p ∧ min (x1 + v2) 8 = r) :=
        fun h' => hpr h'.2.2
      rw [if_neg hpr, zero_mul]
      simp only [if_neg hneg, mul_zero, Nat.cast_zero, Finset.sum_const_zero, le_refl]
  calc (∑ v1 ∈ Ico 1 (n1 + 1), ∑ x1 ∈ range (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1), ∑ x2 ∈ range (n2 + 1),
          if min (v1 + x2) 8 = p ∧ min (x1 + v2) 8 = r then
            offF2D dig n1 n2 v1 x1 v2 x2 else 0) * scB96 ^ 2
      = ∑ v1 ∈ Ico 1 (n1 + 1), ∑ x1 ∈ range (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1), ∑ x2 ∈ range (n2 + 1),
          (if min (v1 + x2) 8 = p ∧ min (x1 + v2) 8 = r then
            offF2D dig n1 n2 v1 x1 v2 x2 else 0) * scB96 ^ 2 := by
        simp_rw [Finset.sum_mul]
    _ ≤ ∑ v1 ∈ Ico 1 (n1 + 1), ∑ x1 ∈ range (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1), ∑ x2 ∈ range (n2 + 1),
          8 * (Fintype.card C : ℚ) ^ (n1 + n2 + 2) *
            ∑ d : Fin 5, ((wD d.val *
              if v1 + x1 ≤ n1 ∧ v2 + x2 ≤ n2 ∧ min (v1 + x2) 8 = p ∧ min (x1 + v2) 8 = r then
                (cfg2 n1 v1 x1 * F3Ub n1 v1 x1 d.val) * (cfg2 n2 v2 x2 * F3Ub n2 v2 x2 d.val)
              else 0 : ℕ) : ℚ) :=
        Finset.sum_le_sum fun v1 hv1 => Finset.sum_le_sum fun x1 hx1 =>
          Finset.sum_le_sum fun v2 hv2 => Finset.sum_le_sum fun x2 hx2 =>
            hterm v1 hv1 x1 hx1 v2 hv2 x2 hx2
    _ = 8 * (Fintype.card C : ℚ) ^ (n1 + n2 + 2) * ((foldX wD F3Ub n1 n2 p r : ℕ) : ℚ) := by
        rw [← mul_sum_four, sum_four_swap_fin5]
        congr 1
        symm
        unfold foldX
        rw [← Fin.sum_univ_eq_sum_range, Nat.cast_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Nat.cast_mul]
        simp_rw [Nat.cast_sum]
        rw [mul_sum_four]
        refine Finset.sum_congr rfl fun v1 _ => Finset.sum_congr rfl fun x1 _ =>
          Finset.sum_congr rfl fun v2 _ => Finset.sum_congr rfl fun x2 _ => ?_
        rw [Nat.cast_mul]
    _ ≤ 8 * (Fintype.card C : ℚ) ^ (n1 + n2 + 2) * kX n1 n2 p r :=
        mul_le_mul_of_nonneg_left (hk n1 hn1 hn17 n2 hn12 hn27 p hp1 hp8 r hr1 hr8) (by positivity)

private theorem tk_hXA_gen {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ)
    (K : ℕ) (fUb f2Ub : ℕ → ℕ → ℕ) (JUb F3Ub : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hTS : TablesSound dig K fUb f2Ub JUb F3Ub)
    (cD : Fin 5 → ℕ) (wD : ℕ → ℕ)
    (offSum : (Fin 32 → Fin 32 → ℚ) → ℚ)
    (offF1D : (C → Fin 6 → ℕ) → ℕ → ℕ → ℕ → ℚ)
    (kXA : ℕ → ℕ → ℕ → ℚ)
    (hw : ∀ d : Fin 5, wD d.val = 4 * cD d)
    (hoff_def : ∀ n p r, offF1D dig n p r = offSum (fun ℓ1 ℓ2 => (locF dig n ℓ1 ℓ2 p r : ℚ)))
    (hoff_le : ∀ (F : Fin 32 → Fin 32 → ℚ) (G : Fin 5 → ℚ),
      (∀ (d : Fin 5) (ℓ1 ℓ2 : Fin 32), divergesAt d ℓ2 ℓ1 → F ℓ1 ℓ2 ≤ G d) →
      offSum F ≤ 32 * ∑ d : Fin 5, (cD d : ℚ) * G d)
    (hoff_zero : ∀ n p r, n < p + r → offF1D dig n p r = 0)
    (hk : ∀ n, 1 ≤ n → n ≤ 7 → ∀ p, 1 ≤ p → p ≤ n → ∀ r, r < n →
      ((foldXA wD F3Ub n p r : ℕ) : ℚ) ≤ kXA n p r)
    (hk_nn : ∀ n p r, 0 ≤ kXA n p r) :
    ∀ n, 1 ≤ n → n ≤ 7 → ∀ p, 1 ≤ p → p ≤ n → ∀ r, r < n →
      offF1D dig n p r * scB96 ≤ 8 * (Fintype.card C : ℚ) ^ (n + 1) * kXA n p r := by
  have h2K : (2 : ℚ) ^ K = scB96 := (scB96_eq_pow K hTS.hK).symm
  have hsB := scB96_pos
  have hsB0 : (scB96 : ℚ) ≠ 0 := ne_of_gt hsB
  intro n hn1 hn7 p hp1 hpn r hrn
  by_cases hpr : p + r ≤ n
  · rw [hoff_def]
    have hoff := hoff_le (fun ℓ1 ℓ2 => (locF dig n ℓ1 ℓ2 p r : ℚ))
      (fun d => (Fintype.card C : ℚ) ^ (n + 1) / scB96 * ((cfg2 n p r * F3Ub n p r d.val : ℕ) : ℚ))
      (fun d ℓ1 ℓ2 hd => by
        simpa [h2K] using hTS.hF3 n hn1 hn7 p hp1 hpn r (by omega) d ℓ1 ℓ2 hd)
    have hrw : 32 * ∑ d : Fin 5, (cD d : ℚ) *
        ((Fintype.card C : ℚ) ^ (n + 1) / scB96 * ((cfg2 n p r * F3Ub n p r d.val : ℕ) : ℚ)) =
        8 * (Fintype.card C : ℚ) ^ (n + 1) / scB96 * ((foldXA wD F3Ub n p r : ℕ) : ℚ) := by
      unfold foldXA
      rw [← Fin.sum_univ_eq_sum_range]
      simp_rw [hw]
      push_cast
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      field_simp
      ring
    rw [hrw] at hoff
    calc offSum (fun ℓ1 ℓ2 => (locF dig n ℓ1 ℓ2 p r : ℚ)) * scB96
        ≤ (8 * (Fintype.card C : ℚ) ^ (n + 1) / scB96 * ((foldXA wD F3Ub n p r : ℕ) : ℚ)) * scB96 :=
          mul_le_mul_of_nonneg_right hoff hsB.le
      _ = 8 * (Fintype.card C : ℚ) ^ (n + 1) * ((foldXA wD F3Ub n p r : ℕ) : ℚ) := by field_simp
      _ ≤ 8 * (Fintype.card C : ℚ) ^ (n + 1) * kXA n p r :=
          mul_le_mul_of_nonneg_left (hk n hn1 hn7 p hp1 hpn r hrn) (by positivity)
  · rw [hoff_zero n p r (by omega), zero_mul]
    exact mul_nonneg (by positivity) (hk_nn n p r)

theorem TKSound_of_tables {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ)
    (K : ℕ) (fUb f2Ub : ℕ → ℕ → ℕ) (JUb F3Ub : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hTS : TablesSound dig K fUb f2Ub JUb F3Ub)
    (hKF : KernelFold fUb f2Ub JUb F3Ub) :
    TKSound dig := by
  refine ⟨tk_hS1_aux dig K fUb f2Ub JUb F3Ub hTS hKF,
    tk_hS2_aux dig K fUb f2Ub JUb F3Ub hTS hKF,
    ?_, ?_,
    tk_hM_aux dig K fUb f2Ub JUb F3Ub hTS hKF,
    ?_, ?_, ?_, ?_⟩
  · exact tk_hSJ_gen dig K fUb f2Ub JUb F3Ub hTS cTs wTs
      (fun F => ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, if ℓ1 ≠ ℓ2 ∧ grp ℓ1.val = grp ℓ2.val then F ℓ1 ℓ2 else 0)
      offJ_ts kSJts wTs_eq (fun _ _ _ => rfl) (fun F G hF => off_ts_sum_le F G hF)
      (fun n v x hlt => by
        unfold offJ_ts; apply Finset.sum_eq_zero; intro ℓ1 _; apply Finset.sum_eq_zero; intro ℓ2 _
        split_ifs with hc
        · rw [locJ_sum_gt_zero dig hlt hc.1]; rfl
        · rfl)
      hKF.hSJts kSJts_nonneg
  · exact tk_hSJ_gen dig K fUb f2Ub JUb F3Ub hTS cTd wTd
      (fun F => ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, if grp ℓ1.val ≠ grp ℓ2.val then F ℓ1 ℓ2 else 0)
      offJ_td kSJtd wTd_eq (fun _ _ _ => rfl) (fun F G hF => off_td_sum_le F G hF)
      (fun n v x hlt => by
        unfold offJ_td; apply Finset.sum_eq_zero; intro ℓ1 _; apply Finset.sum_eq_zero; intro ℓ2 _
        split_ifs with hc
        · have hne : ℓ1 ≠ ℓ2 := fun he => hc (he ▸ rfl)
          rw [locJ_sum_gt_zero dig hlt hne]; rfl
        · rfl)
      hKF.hSJtd kSJtd_nonneg
  · exact tk_hX_gen dig K fUb f2Ub JUb F3Ub hTS cTs wTs
      (fun F => ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, if ℓ1 ≠ ℓ2 ∧ grp ℓ1.val = grp ℓ2.val then F ℓ1 ℓ2 else 0)
      offF2_ts kXts_tri wTs_eq (fun _ _ _ _ _ _ => rfl) (fun F G hF => off_ts_sum_le F G hF)
      (fun n1 n2 v1 x1 v2 x2 hlt => by
        unfold offF2_ts; apply Finset.sum_eq_zero; intro ℓ1 _; apply Finset.sum_eq_zero; intro ℓ2 _
        split_ifs with hc
        · rcases hlt with h1 | h2
          · rw [locF_sum_gt_zero dig h1 hc.1]; simp
          · rw [locF_sum_gt_zero dig h2 hc.1.symm]; simp
        · rfl)
      hKF.hXts
  · exact tk_hX_gen dig K fUb f2Ub JUb F3Ub hTS cTd wTd
      (fun F => ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, if grp ℓ1.val ≠ grp ℓ2.val then F ℓ1 ℓ2 else 0)
      offF2_td kXtd_tri wTd_eq (fun _ _ _ _ _ _ => rfl) (fun F G hF => off_td_sum_le F G hF)
      (fun n1 n2 v1 x1 v2 x2 hlt => by
        unfold offF2_td; apply Finset.sum_eq_zero; intro ℓ1 _; apply Finset.sum_eq_zero; intro ℓ2 _
        split_ifs with hc
        · have hne : ℓ1 ≠ ℓ2 := fun he => hc (he ▸ rfl)
          rcases hlt with h1 | h2
          · rw [locF_sum_gt_zero dig h1 hne]; simp
          · rw [locF_sum_gt_zero dig h2 hne.symm]; simp
        · rfl)
      hKF.hXtd
  · exact tk_hXA_gen dig K fUb f2Ub JUb F3Ub hTS cTs wTs
      (fun F => ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, if ℓ1 ≠ ℓ2 ∧ grp ℓ1.val = grp ℓ2.val then F ℓ1 ℓ2 else 0)
      offF1_ts kXAs wTs_eq (fun _ _ _ => rfl) (fun F G hF => off_ts_sum_le F G hF)
      (fun n p r hlt => by
        unfold offF1_ts; apply Finset.sum_eq_zero; intro ℓ1 _; apply Finset.sum_eq_zero; intro ℓ2 _
        split_ifs with hc
        · rw [locF_sum_gt_zero dig hlt hc.1]; rfl
        · rfl)
      hKF.hXAs kXAs_nonneg
  · exact tk_hXA_gen dig K fUb f2Ub JUb F3Ub hTS cTd wTd
      (fun F => ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, if grp ℓ1.val ≠ grp ℓ2.val then F ℓ1 ℓ2 else 0)
      offF1_td kXAd wTd_eq (fun _ _ _ => rfl) (fun F G hF => off_td_sum_le F G hF)
      (fun n p r hlt => by
        unfold offF1_td; apply Finset.sum_eq_zero; intro ℓ1 _; apply Finset.sum_eq_zero; intro ℓ2 _
        split_ifs with hc
        · have hne : ℓ1 ≠ ℓ2 := fun he => hc (he ▸ rfl)
          rw [locF_sum_gt_zero dig hlt hne]; rfl
        · rfl)
      hKF.hXAd kXAd_nonneg

theorem exactPairCover_le_of_tables {C : Type} [Fintype C] [DecidableEq C]
    (dig : C → Fin 6 → ℕ) (fUb f2Ub : ℕ → ℕ → ℕ) (JUb F3Ub : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hTS : TablesSound dig 96 fUb f2Ub JUb F3Ub)
    (hKF : KernelFold fUb f2Ub JUb F3Ub) (q : ℕ) :
    exactPairCover dig 16 q ≤ (pairNum q : ℝ) / (pairDen q : ℝ) :=
  exactPairCover_le_dp dig (TKSound_of_tables dig 96 fUb f2Ub JUb F3Ub hTS hKF) q

end Reduce

end ShrincsGolfCandidate.RhoB2
