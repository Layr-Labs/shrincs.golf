import ShrincsGolf
import Mathlib.Data.BitVec
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# V3 Two-Block Constant-Sum BGS-CC Codes (`6c × 7 + 5e × 1`) and 1-Block `H_MSG` Decoding

- Rounds `0..6` (`L = 6`, 64 leaves): `c6 = [4, 5, 5 | 6, 7, 7, 11]`, `E_A6 = 5` (`N_A6 = 20`),
  `E_B6 = 14` (`N_B6 = 382`), `N6 = 7,640`, total sum `19`.
- Round `7` (`L = 5`, 32 leaves): `c5 = [5, 6, 7 | 8, 10, 13]`, `E_A5 = 8` (`N_A5 = 35`),
  `E_B5 = 16` (`N_B5 = 90`), `N5 = 3,150`, total sum `24`.
- 1-block 256-bit `H_MSG` acceptance (ZERO `BGS_K` division!):
    `(w0 % 2^32 < 152,000) ∧ ((w0 / 2^32) % 512 < 384) ∧ (w2 % 2^52 < 7640^4) ∧ (w3 % 2^51 < 7640^3 * 3150)`
  giving exact independent uniform `(treeIdx : Fin (384 * 2^28), uIdx : Fin 16, leaves6, leaf7, cws6, cw7)`.
-/

namespace ShrincsGolfCandidate.V3.BgsCode

open BigOperators

def bgsC6 : Fin 7 → Nat
  | ⟨0, _⟩ => 4
  | ⟨1, _⟩ => 5
  | ⟨2, _⟩ => 5
  | ⟨3, _⟩ => 6
  | ⟨4, _⟩ => 7
  | ⟨5, _⟩ => 7
  | ⟨6, _⟩ => 11

def bgsC5 : Fin 6 → Nat
  | ⟨0, _⟩ => 5
  | ⟨1, _⟩ => 6
  | ⟨2, _⟩ => 7
  | ⟨3, _⟩ => 8
  | ⟨4, _⟩ => 10
  | ⟨5, _⟩ => 13

def BGS_NA6 : Nat := 20
def BGS_NB6 : Nat := 382
def BGS_N6 : Nat := 7640

def BGS_NA5 : Nat := 35
def BGS_NB5 : Nat := 90
def BGS_N5 : Nat := 3150

def BGS_N6_4 : Nat := BGS_N6 ^ 4                 -- 3,407,010,204,160,000 (< 2^52)
def BGS_N6_3_N5 : Nat := BGS_N6 ^ 3 * BGS_N5     -- 1,404,722,793,600,000 (< 2^51)
def BGS_DELTA : Nat := 152000
def BGS_GM : Nat := 2 ^ 25 - 1                   -- 33,554,431
def HT_TOTAL_TREES : Nat := 384 * 2 ^ 28         -- 103,079,215,104

theorem bgs_n6_4_lt : BGS_N6_4 < 2 ^ 52 := by decide
theorem bgs_n6_3_n5_lt : BGS_N6_3_N5 < 2 ^ 51 := by decide

/-! ### Round 0..6 (`L = 6`, `N6 = 7,640`) Unranking -/

def unrankA6Loop : Nat → Nat → Nat → Nat × Nat × Nat
  | 0, e0, idx => (e0, idx, 5 - e0 - idx)
  | fuel + 1, e0, idx =>
    let lim := 6 - e0
    if idx < lim then (e0, idx, 5 - e0 - idx)
    else unrankA6Loop fuel (e0 + 1) (idx - lim)

def unrankA6 (idx : Fin 20) : Fin 3 → Nat :=
  let (e0, e1, e2) := unrankA6Loop 5 0 idx.val
  ![e0, e1, e2]

def unrankB6LoopE4 : Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat × Nat) × Nat
  | 0, _, _, idx => (none, idx)
  | fuel + 1, e3, e4, idx =>
    let rem := 14 - e3 - e4
    let lo5 := if rem < 12 then 0 else rem - 11
    let hi5 := if rem < 7 then rem else 7
    let cnt := hi5 - lo5 + 1
    if idx < cnt then
      let e5 := lo5 + idx
      (some (e3, e4, e5, rem - e5), 0)
    else
      unrankB6LoopE4 fuel e3 (e4 + 1) (idx - cnt)

def unrankB6LoopE3 : Nat → Nat → Nat → Nat × Nat × Nat × Nat
  | 0, _, _ => (0, 0, 0, 0)
  | fuel + 1, e3, idx =>
    match unrankB6LoopE4 8 e3 0 idx with
    | (some t, _) => t
    | (none, idx') => unrankB6LoopE3 fuel (e3 + 1) idx'

def unrankB6 (idx : Fin 382) : Fin 4 → Nat :=
  let (e3, e4, e5, e6) := unrankB6LoopE3 7 0 idx.val
  ![e3, e4, e5, e6]

def unrankCw6 (cw : Fin 7640) : Fin 7 → Nat :=
  let a := unrankA6 ⟨cw.val / 382, by omega⟩
  let b := unrankB6 ⟨cw.val % 382, Nat.mod_lt _ (by decide)⟩
  fun j => if h : j.val < 3 then a ⟨j.val, h⟩ else b ⟨j.val - 3, by omega⟩

theorem unrankA6_bounds (i : Fin 20) (j : Fin 3) :
    unrankA6 i j ≤ bgsC6 ⟨j.val, by omega⟩ := by
  revert i j; decide

theorem unrankA6_sum (i : Fin 20) : (∑ j : Fin 3, unrankA6 i j) = 5 := by
  revert i; decide

theorem unrankA6_injective : Function.Injective unrankA6 := by
  intro i₁ i₂ h
  have : ∀ a b : Fin 20, (∀ j : Fin 3, unrankA6 a j = unrankA6 b j) → a = b := by decide
  exact this i₁ i₂ (fun j => congrFun h j)

def blockCntB6 (e3 e4 : Nat) : Nat :=
  let rem := 14 - e3 - e4
  let lo5 := if rem < 12 then 0 else rem - 11
  let hi5 := if rem < 7 then rem else 7
  hi5 - lo5 + 1

private theorem unrankB6LoopE4_spec (e3 : Nat) (he3 : e3 ≤ 6) :
    ∀ (fuel e4 idx : Nat), e4 + fuel = 8 →
      match unrankB6LoopE4 fuel e3 e4 idx with
      | (some (a, b, c, d), _) =>
        a = e3 ∧ e4 ≤ b ∧ b ≤ 7 ∧ c ≤ 7 ∧ d ≤ 11 ∧ a + b + c + d = 14 ∧
        idx = (∑ k ∈ Finset.Ico e4 b, blockCntB6 e3 k) + (c - (if 14 - e3 - b < 12 then 0 else 14 - e3 - b - 11))
      | (none, idx') =>
        idx = idx' + ∑ k ∈ Finset.Ico e4 8, blockCntB6 e3 k
  | 0, e4, idx, h => by
    have he4 : e4 = 8 := by omega
    subst he4; simp [unrankB6LoopE4]
  | fuel + 1, e4, idx, h => by
    unfold unrankB6LoopE4
    dsimp only
    set rem := 14 - e3 - e4
    set lo5 := if rem < 12 then 0 else rem - 11
    set hi5 := if rem < 7 then rem else 7
    set cnt := hi5 - lo5 + 1
    have hcnt : cnt = blockCntB6 e3 e4 := rfl
    by_cases hlt : idx < cnt
    · rw [if_pos hlt]
      refine ⟨rfl, le_refl _, by omega, ?_, ?_, ?_, ?_⟩
      · by_cases h12 : rem < 12 <;> by_cases h7 : rem < 7 <;>
          simp only [lo5, hi5, cnt, rem, h12, h7, ite_true, ite_false] at hlt ⊢ <;> omega
      · by_cases h12 : rem < 12 <;> by_cases h7 : rem < 7 <;>
          simp only [lo5, hi5, cnt, rem, h12, h7, ite_true, ite_false] at hlt ⊢ <;> omega
      · by_cases h12 : rem < 12 <;> by_cases h7 : rem < 7 <;>
          simp only [lo5, hi5, cnt, rem, h12, h7, ite_true, ite_false] at hlt ⊢ <;> omega
      · simp only [Finset.Ico_self, Finset.sum_empty, zero_add]
        by_cases h12 : rem < 12 <;>
          simp only [lo5, rem, h12, ite_true, ite_false] at hlt ⊢ <;> omega
    · rw [if_neg hlt]
      have ih := unrankB6LoopE4_spec e3 he3 fuel (e4 + 1) (idx - cnt) (by omega)
      cases hrec : unrankB6LoopE4 fuel e3 (e4 + 1) (idx - cnt) with
      | mk opt idx' =>
        rw [hrec] at ih
        cases opt with
        | none =>
          have hsum : ∑ k ∈ Finset.Ico e4 8, blockCntB6 e3 k =
              blockCntB6 e3 e4 + ∑ k ∈ Finset.Ico (e4 + 1) 8, blockCntB6 e3 k := by
            rw [← Finset.sum_eq_sum_Ico_succ_bot (by omega : e4 < 8)]
          omega
        | some t =>
          rcases t with ⟨a, b, c, d⟩
          rcases ih with ⟨ha, hb1, hb2, hc, hd, hsum14, hidx⟩
          refine ⟨ha, by omega, hb2, hc, hd, hsum14, ?_⟩
          have hsum : ∑ k ∈ Finset.Ico e4 b, blockCntB6 e3 k =
              blockCntB6 e3 e4 + ∑ k ∈ Finset.Ico (e4 + 1) b, blockCntB6 e3 k := by
            rw [← Finset.sum_eq_sum_Ico_succ_bot (by omega : e4 < b)]
          omega

def rowCntB6 (e3 : Nat) : Nat := ∑ k ∈ Finset.Ico 0 8, blockCntB6 e3 k

private theorem total_rowCntB6 : (∑ e3 ∈ Finset.Ico 0 7, rowCntB6 e3) = 382 := by decide

private theorem unrankB6LoopE3_spec :
    ∀ (fuel e3 idx : Nat), e3 + fuel = 7 → idx < ∑ k ∈ Finset.Ico e3 7, rowCntB6 k →
      let (a, b, c, d) := unrankB6LoopE3 fuel e3 idx
      e3 ≤ a ∧ a ≤ 6 ∧ b ≤ 7 ∧ c ≤ 7 ∧ d ≤ 11 ∧ a + b + c + d = 14 ∧
      idx = (∑ r ∈ Finset.Ico e3 a, rowCntB6 r) + (∑ k ∈ Finset.Ico 0 b, blockCntB6 a k) +
            (c - (if 14 - a - b < 12 then 0 else 14 - a - b - 11))
  | 0, e3, idx, h, hlt => by
    have he3 : e3 = 7 := by omega
    subst he3; simp at hlt
  | fuel + 1, e3, idx, h, hlt => by
    unfold unrankB6LoopE3
    have h4 := unrankB6LoopE4_spec e3 (by omega) 8 0 idx (by omega)
    cases hrec : unrankB6LoopE4 8 e3 0 idx with
    | mk opt idx' =>
      rw [hrec] at h4
      cases opt with
      | some t =>
        rcases t with ⟨a, b, c, d⟩
        rcases h4 with ⟨ha, _, hb2, hc, hd, hsum14, hidx⟩
        subst ha
        refine ⟨le_refl _, by omega, hb2, hc, hd, hsum14, ?_⟩
        simp only [Finset.Ico_self, Finset.sum_empty, zero_add]
        exact hidx
      | none =>
        have hsum : ∑ k ∈ Finset.Ico e3 7, rowCntB6 k =
            rowCntB6 e3 + ∑ k ∈ Finset.Ico (e3 + 1) 7, rowCntB6 k := by
          rw [← Finset.sum_eq_sum_Ico_succ_bot (by omega : e3 < 7)]
        have hrow : rowCntB6 e3 = ∑ k ∈ Finset.Ico 0 8, blockCntB6 e3 k := rfl
        have hidx' : idx' < ∑ k ∈ Finset.Ico (e3 + 1) 7, rowCntB6 k := by omega
        have ih := unrankB6LoopE3_spec fuel (e3 + 1) idx' (by omega) hidx'
        dsimp only
        rcases hrec3 : unrankB6LoopE3 fuel (e3 + 1) idx' with ⟨a, b, c, d⟩
        rw [hrec3] at ih
        rcases ih with ⟨ha1, ha2, hb2, hc, hd, hsum14, hidx3⟩
        refine ⟨by omega, ha2, hb2, hc, hd, hsum14, ?_⟩
        have hsumA : ∑ r ∈ Finset.Ico e3 a, rowCntB6 r =
            rowCntB6 e3 + ∑ r ∈ Finset.Ico (e3 + 1) a, rowCntB6 r := by
          rw [← Finset.sum_eq_sum_Ico_succ_bot (by omega : e3 < a)]
        dsimp only at h4 ⊢
        rw [← hrow] at h4
        omega

theorem unrankB6_bounds (i : Fin 382) (j : Fin 4) :
    unrankB6 i j ≤ bgsC6 ⟨j.val + 3, by omega⟩ := by
  have hspec := unrankB6LoopE3_spec 7 0 i.val rfl (by rw [total_rowCntB6]; exact i.isLt)
  unfold unrankB6
  rcases hrec : unrankB6LoopE3 7 0 i.val with ⟨a, b, c, d⟩
  rw [hrec] at hspec
  rcases hspec with ⟨_, ha, hb, hc, hd, _, _⟩
  fin_cases j <;> simp [bgsC6] <;> omega

theorem unrankB6_sum (i : Fin 382) : (∑ j : Fin 4, unrankB6 i j) = 14 := by
  have hspec := unrankB6LoopE3_spec 7 0 i.val rfl (by rw [total_rowCntB6]; exact i.isLt)
  unfold unrankB6
  rcases hrec : unrankB6LoopE3 7 0 i.val with ⟨a, b, c, d⟩
  rw [hrec] at hspec
  rcases hspec with ⟨_, _, _, _, _, hsum, _⟩
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
  omega

theorem unrankB6_injective : Function.Injective unrankB6 := by
  intro i₁ i₂ h
  have h1 := unrankB6LoopE3_spec 7 0 i₁.val rfl (by rw [total_rowCntB6]; exact i₁.isLt)
  have h2 := unrankB6LoopE3_spec 7 0 i₂.val rfl (by rw [total_rowCntB6]; exact i₂.isLt)
  unfold unrankB6 at h
  rcases r1 : unrankB6LoopE3 7 0 i₁.val with ⟨a₁, b₁, c₁, d₁⟩
  rcases r2 : unrankB6LoopE3 7 0 i₂.val with ⟨a₂, b₂, c₂, d₂⟩
  rw [r1] at h1 h; rw [r2] at h2 h
  have ha : a₁ = a₂ := by simpa using congrFun h 0
  have hb : b₁ = b₂ := by simpa using congrFun h 1
  have hc : c₁ = c₂ := by simpa using congrFun h 2
  subst ha hb hc
  exact Fin.ext (h1.2.2.2.2.2.2.trans h2.2.2.2.2.2.2.symm)

theorem unrankCw6_bounds (cw : Fin 7640) (j : Fin 7) : unrankCw6 cw j ≤ bgsC6 j := by
  unfold unrankCw6
  split_ifs with h
  · exact unrankA6_bounds ⟨cw.val / 382, by omega⟩ ⟨j.val, h⟩
  · have hb := unrankB6_bounds ⟨cw.val % 382, Nat.mod_lt _ (by decide)⟩ ⟨j.val - 3, by omega⟩
    have hj : (⟨(⟨j.val - 3, by omega⟩ : Fin 4).val + 3, by omega⟩ : Fin 7) = j := by
      ext; dsimp; omega
    rwa [hj] at hb

theorem unrankCw6_sum (cw : Fin 7640) : (∑ j : Fin 7, unrankCw6 cw j) = 19 := by
  have hA := unrankA6_sum ⟨cw.val / 382, by omega⟩
  have hB := unrankB6_sum ⟨cw.val % 382, Nat.mod_lt _ (by decide)⟩
  rw [Fin.sum_univ_three] at hA
  rw [Fin.sum_univ_four] at hB
  rw [Fin.sum_univ_seven]
  simp only [unrankCw6, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 7).val = 3 from rfl, show (4 : Fin 7).val = 4 from rfl,
    show (5 : Fin 7).val = 5 from rfl, show (6 : Fin 7).val = 6 from rfl,
    Nat.reduceLT, dite_true, dite_false]
  change unrankA6 _ 0 + unrankA6 _ 1 + unrankA6 _ 2 +
    unrankB6 _ 0 + unrankB6 _ 1 + unrankB6 _ 2 + unrankB6 _ 3 = 19
  omega

theorem sum_bgsC6_lt6 : (∑ d : Fin 6, bgsC6 ⟨d.val, by omega⟩) = 34 := by decide

/-! ### Round 7 (`L = 5`, `N5 = 3,150`) Unranking (`c5 = [5, 6, 7 | 8, 10, 13]`, `E = 8 + 16`) -/

def unrankA5Loop : Nat → Nat → Nat → Nat × Nat × Nat
  | 0, _, _ => (0, 0, 0)
  | fuel + 1, e0, idx =>
    let rem := 8 - e0
    let lo1 := if rem < 8 then 0 else rem - 7
    let hi1 := if rem < 6 then rem else 6
    let cnt := hi1 - lo1 + 1
    if idx < cnt then
      let e1 := lo1 + idx
      (e0, e1, rem - e1)
    else unrankA5Loop fuel (e0 + 1) (idx - cnt)

def unrankA5 (idx : Fin 35) : Fin 3 → Nat :=
  let (e0, e1, e2) := unrankA5Loop 6 0 idx.val
  ![e0, e1, e2]

def unrankB5Loop : Nat → Nat → Nat → Nat × Nat × Nat
  | 0, _, _ => (0, 0, 0)
  | fuel + 1, e3, idx =>
    let rem := 16 - e3
    let lo4 := if rem < 14 then 0 else rem - 13
    let hi4 := if rem < 10 then rem else 10
    let cnt := hi4 - lo4 + 1
    if idx < cnt then
      let e4 := lo4 + idx
      (e3, e4, rem - e4)
    else unrankB5Loop fuel (e3 + 1) (idx - cnt)

def unrankB5 (idx : Fin 90) : Fin 3 → Nat :=
  let (e3, e4, e5) := unrankB5Loop 9 0 idx.val
  ![e3, e4, e5]

def unrankCw5 (cw : Fin 3150) : Fin 6 → Nat :=
  let a := unrankA5 ⟨cw.val / 90, by omega⟩
  let b := unrankB5 ⟨cw.val % 90, Nat.mod_lt _ (by decide)⟩
  fun j => if h : j.val < 3 then a ⟨j.val, h⟩ else b ⟨j.val - 3, by omega⟩

theorem unrankA5_bounds (i : Fin 35) (j : Fin 3) :
    unrankA5 i j ≤ bgsC5 ⟨j.val, by omega⟩ := by
  revert i j; decide

theorem unrankA5_sum (i : Fin 35) : (∑ j : Fin 3, unrankA5 i j) = 8 := by
  revert i; decide

theorem unrankA5_injective : Function.Injective unrankA5 := by
  intro i₁ i₂ h
  have : ∀ a b : Fin 35, (∀ j : Fin 3, unrankA5 a j = unrankA5 b j) → a = b := by decide
  exact this i₁ i₂ (fun j => congrFun h j)

theorem unrankB5_bounds (i : Fin 90) (j : Fin 3) :
    unrankB5 i j ≤ bgsC5 ⟨j.val + 3, by omega⟩ := by
  revert i j; decide

theorem unrankB5_sum (i : Fin 90) : (∑ j : Fin 3, unrankB5 i j) = 16 := by
  revert i; decide

private def rankB5 (e3 e4 : Nat) : Nat :=
  (∑ k ∈ Finset.range e3,
    let rem := 16 - k
    let lo := if rem < 14 then 0 else rem - 13
    let hi := if rem < 10 then rem else 10
    hi - lo + 1) +
  (e4 - (let rem := 16 - e3; if rem < 14 then 0 else rem - 13))

private theorem rankB5_unrankB5 (i : Fin 90) : rankB5 (unrankB5 i 0) (unrankB5 i 1) = i.val := by
  revert i; decide

theorem unrankB5_injective : Function.Injective unrankB5 := by
  intro i₁ i₂ h
  apply Fin.ext
  rw [← rankB5_unrankB5 i₁, ← rankB5_unrankB5 i₂, congrFun h 0, congrFun h 1]

theorem unrankCw5_bounds (cw : Fin 3150) (j : Fin 6) : unrankCw5 cw j ≤ bgsC5 j := by
  unfold unrankCw5
  split_ifs with h
  · exact unrankA5_bounds ⟨cw.val / 90, by omega⟩ ⟨j.val, h⟩
  · have hb := unrankB5_bounds ⟨cw.val % 90, Nat.mod_lt _ (by decide)⟩ ⟨j.val - 3, by omega⟩
    have hj : (⟨(⟨j.val - 3, by omega⟩ : Fin 3).val + 3, by omega⟩ : Fin 6) = j := by
      ext; dsimp; omega
    rwa [hj] at hb

theorem unrankCw5_sum (cw : Fin 3150) : (∑ j : Fin 6, unrankCw5 cw j) = 24 := by
  have hA := unrankA5_sum ⟨cw.val / 90, by omega⟩
  have hB := unrankB5_sum ⟨cw.val % 90, Nat.mod_lt _ (by decide)⟩
  rw [Fin.sum_univ_three] at hA hB
  rw [Fin.sum_univ_six]
  simp only [unrankCw5, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
    show (5 : Fin 6).val = 5 from rfl, Nat.reduceLT, dite_true, dite_false]
  change unrankA5 _ 0 + unrankA5 _ 1 + unrankA5 _ 2 +
    unrankB5 _ 0 + unrankB5 _ 1 + unrankB5 _ 2 = 24
  omega

theorem sum_bgsC5_lt5 : (∑ d : Fin 5, bgsC5 ⟨d.val, by omega⟩) = 36 := by decide

/-! ### 1-block `H_MSG` acceptance and decoding (mask-based, ZERO `BGS_K`!) -/

def hmsgAccept (ans : BitVec 256) : Bool :=
  let w0 := ans.extractLsb' 0 64
  let w2 := ans.extractLsb' 128 64
  let w3 := ans.extractLsb' 192 64
  decide ((w0.toNat % 2 ^ 32) < BGS_DELTA) &&
  decide (((w0.toNat / 2 ^ 32) % 512) < 384) &&
  decide ((w2.toNat % 2 ^ 52) < BGS_N6_4) &&
  decide ((w3.toNat % 2 ^ 51) < BGS_N6_3_N5)

structure HMsgDecoded where
  treeIdx : Fin HT_TOTAL_TREES
  uIdx : Fin 16
  leaves6 : Fin 7 → Fin 64
  leaf7 : Fin 32
  cws6 : Fin 7 → Fin 7640
  cw7 : Fin 3150
  deriving DecidableEq

/-- Helper: leaf index at round `ri : Fin 8` as a `Nat`. -/
def HMsgDecoded.leafAt (dec : HMsgDecoded) (ri : Fin 8) : Nat :=
  if h : ri.val < 7 then (dec.leaves6 ⟨ri.val, h⟩).val else dec.leaf7.val

def decodeHMsg (ans : BitVec 256) : HMsgDecoded :=
  let w0 := ans.extractLsb' 0 64
  let w1 := ans.extractLsb' 64 64
  let w2 := ans.extractLsb' 128 64
  let w3 := ans.extractLsb' 192 64
  let idx3Raw := (w0.toNat / 2 ^ 32) % 512
  let idx3 := if idx3Raw < 384 then idx3Raw else 0
  let idx2 := (w0.toNat / 2 ^ 41) % 512
  let idx1 := (w0.toNat / 2 ^ 50) % 1024
  let uIdx := (w0.toNat / 2 ^ 60) % 16
  let idx0 := w1.toNat % 512
  let tIdx := idx0 + 2 ^ 9 * idx1 + 2 ^ 19 * idx2 + 2 ^ 28 * idx3
  let rem2 := w2.toNat % 2 ^ 52
  let rem3 := w3.toNat % 2 ^ 51
  { treeIdx := ⟨tIdx, by
      unfold HT_TOTAL_TREES
      have h0 : idx0 < 512 := Nat.mod_lt _ (by decide)
      have h1 : idx1 < 1024 := Nat.mod_lt _ (by decide)
      have h2 : idx2 < 512 := Nat.mod_lt _ (by decide)
      have h3 : idx3 < 384 := by dsimp [idx3]; split_ifs with h <;> omega
      omega⟩
    uIdx := ⟨uIdx, Nat.mod_lt _ (by decide)⟩
    leaves6 := fun i => ⟨(w1.toNat / 2 ^ (9 + 6 * i.val)) % 64, Nat.mod_lt _ (by decide)⟩
    leaf7 := ⟨(w1.toNat / 2 ^ 51) % 32, Nat.mod_lt _ (by decide)⟩
    cws6 := fun i =>
      if i.val < 4 then
        ⟨(rem2 / BGS_N6 ^ i.val) % BGS_N6, Nat.mod_lt _ (by decide)⟩
      else
        ⟨(rem3 / BGS_N6 ^ (i.val - 4)) % BGS_N6, Nat.mod_lt _ (by decide)⟩
    cw7 := ⟨(rem3 / BGS_N6 ^ 3) % BGS_N5, Nat.mod_lt _ (by decide)⟩ }

/-- Exact number of accepted 256-bit `H_MSG` outputs:
    `BGS_DELTA * (384 * 2^23) * 2^64 * (BGS_N6_4 * 2^12) * (BGS_N6_3_N5 * 2^13)`
    `= BGS_DELTA * 2^33 * (HT_TOTAL_TREES * 16 * 64^7 * 32 * 7640^7 * 3150)`. -/
def HMSG_ACCEPT_COUNT : Nat :=
  (BGS_DELTA * 384 * 2 ^ 23) * 2 ^ 64 * (BGS_N6_4 * 2 ^ 12) * (BGS_N6_3_N5 * 2 ^ 13)

set_option linter.constructorNameAsVariable false in
/-- Exact cardinality of accepted 256-bit `H_MSG` outputs. -/
theorem card_hmsgAccept :
    (Finset.univ.filter (fun x : BitVec 256 => hmsgAccept x = true)).card = HMSG_ACCEPT_COUNT := by
  let split : BitVec 256 ≃ (BitVec 64 × BitVec 64) × (BitVec 64 × BitVec 64) :=
    { toFun := fun x =>
        ((x.extractLsb' 0 64, x.extractLsb' 64 64),
         (x.extractLsb' 128 64, x.extractLsb' 192 64))
      invFun := fun ⟨⟨w0, w1⟩, ⟨w2, w3⟩⟩ => (w3 ++ w2) ++ (w1 ++ w0)
      left_inv := fun x => by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        rw [BitVec.getLsbD_append]
        by_cases h1 : i < 128
        · rw [if_pos h1, BitVec.getLsbD_append]
          by_cases h2 : i < 64
          · rw [if_pos h2, BitVec.getLsbD_extractLsb']; simp [h2]
          · rw [if_neg h2, BitVec.getLsbD_extractLsb']
            have h3 : i - 64 < 64 := by omega
            have h4 : 64 + (i - 64) = i := by omega
            simp [h3, h4]
        · rw [if_neg h1, BitVec.getLsbD_append]
          by_cases h2 : i - 128 < 64
          · rw [if_pos h2, BitVec.getLsbD_extractLsb']
            have h4 : 128 + (i - 128) = i := by omega
            simp [h2, h4]
          · rw [if_neg h2, BitVec.getLsbD_extractLsb']
            have h3 : i - 128 - 64 < 64 := by omega
            have h4 : 192 + (i - 128 - 64) = i := by omega
            simp [h3, h4]
      right_inv := fun ⟨⟨w0, w1⟩, ⟨w2, w3⟩⟩ => by
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
        · apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
          rw [BitVec.getLsbD_append, if_pos (by omega : i < 128),
              BitVec.getLsbD_append, if_pos hi]
        · apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
          rw [BitVec.getLsbD_append, if_pos (by omega : 64 + i < 128),
              BitVec.getLsbD_append, if_neg (by omega : ¬ (64 + i < 64)),
              Nat.add_sub_cancel_left]
        · apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
          rw [BitVec.getLsbD_append, if_neg (by omega : ¬ (128 + i < 128)),
              Nat.add_sub_cancel_left,
              BitVec.getLsbD_append, if_pos hi]
        · apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
          have h1 : 192 + i - 128 = 64 + i := by omega
          rw [BitVec.getLsbD_append, if_neg (by omega : ¬ (192 + i < 128)), h1,
              BitVec.getLsbD_append, if_neg (by omega : ¬ (64 + i < 64)),
              Nat.add_sub_cancel_left] }
  have hbij :
      (Finset.univ.filter (fun x : BitVec 256 => hmsgAccept x = true)).card =
      ((Finset.univ.filter (fun w0 : BitVec 64 =>
          w0.toNat % 2 ^ 32 < BGS_DELTA ∧ (w0.toNat / 2 ^ 32) % 512 < 384)) ×ˢ
       (Finset.univ : Finset (BitVec 64)) ×ˢ
       (Finset.univ.filter (fun w2 : BitVec 64 => w2.toNat % 2 ^ 52 < BGS_N6_4)) ×ˢ
       (Finset.univ.filter (fun w3 : BitVec 64 => w3.toNat % 2 ^ 51 < BGS_N6_3_N5))).card := by
    refine Finset.card_bij
      (fun x _ => (x.extractLsb' 0 64, x.extractLsb' 64 64, x.extractLsb' 128 64, x.extractLsb' 192 64))
      ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmsgAccept, Bool.and_eq_true,
        decide_eq_true_eq] at hx
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hx.1.1.1, hx.1.1.2⟩, hx.1.2, hx.2⟩
    · intro x₁ _ x₂ _ h
      apply split.injective
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Prod.ext h.1 h.2.1) (Prod.ext h.2.2.1 h.2.2.2)
    · intro ⟨w0, w1, w2, w3⟩ hy
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      let x := split.symm ((w0, w1), (w2, w3))
      have hs := split.apply_symm_apply ((w0, w1), (w2, w3))
      have h0 : x.extractLsb' 0 64 = w0 := congrArg (fun z => z.1.1) hs
      have h1 : x.extractLsb' 64 64 = w1 := congrArg (fun z => z.1.2) hs
      have h2 : x.extractLsb' 128 64 = w2 := congrArg (fun z => z.2.1) hs
      have h3 : x.extractLsb' 192 64 = w3 := congrArg (fun z => z.2.2) hs
      refine ⟨x, ?_, by simp [h0, h1, h2, h3]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmsgAccept, Bool.and_eq_true,
        decide_eq_true_eq, h0, h2, h3]
      exact ⟨⟨⟨hy.1.1, hy.1.2⟩, hy.2.1⟩, hy.2.2⟩
  rw [hbij, Finset.card_product, Finset.card_product, Finset.card_product]
  have hc0 : (Finset.univ.filter (fun w0 : BitVec 64 =>
      w0.toNat % 2 ^ 32 < BGS_DELTA ∧ (w0.toNat / 2 ^ 32) % 512 < 384)).card =
      BGS_DELTA * 384 * 2 ^ 23 := by
    have hbij0 :
        (Finset.univ.filter (fun w0 : BitVec 64 =>
          w0.toNat % 2 ^ 32 < BGS_DELTA ∧ (w0.toNat / 2 ^ 32) % 512 < 384)).card =
        (Finset.range BGS_DELTA ×ˢ Finset.range 384 ×ˢ Finset.range (2 ^ 23)).card := by
      refine Finset.card_bij
        (fun w0 _ => (w0.toNat % 2 ^ 32, (w0.toNat / 2 ^ 32) % 512, w0.toNat / 2 ^ 41)) ?_ ?_ ?_
      · intro w0 hw0
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw0
        simp only [Finset.mem_product, Finset.mem_range]
        exact ⟨hw0.1, hw0.2, by have := w0.isLt; omega⟩
      · intro a _ b _ h
        simp only [Prod.mk.injEq] at h
        apply BitVec.eq_of_toNat_eq; omega
      · intro ⟨lo, mid, hi⟩ hp
        simp only [Finset.mem_product, Finset.mem_range] at hp
        have hlt : lo + mid * 2 ^ 32 + hi * 2 ^ 41 < 2 ^ 64 := by unfold BGS_DELTA at *; omega
        refine ⟨BitVec.ofNat 64 (lo + mid * 2 ^ 32 + hi * 2 ^ 41), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hlt]
          unfold BGS_DELTA at *; omega
        · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Prod.mk.injEq]
          unfold BGS_DELTA at *; omega
    rw [hbij0, Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range,
      Finset.card_range, mul_assoc]
  have hcMod : ∀ (b lim : Nat), b ≤ 64 → lim ≤ 2 ^ b →
      (Finset.univ.filter (fun w : BitVec 64 => w.toNat % 2 ^ b < lim)).card =
        lim * 2 ^ (64 - b) := by
    intro b lim hb hlim
    have hbijM :
        (Finset.univ.filter (fun w : BitVec 64 => w.toNat % 2 ^ b < lim)).card =
        (Finset.range lim ×ˢ Finset.range (2 ^ (64 - b))).card := by
      refine Finset.card_bij
        (fun w _ => (w.toNat % 2 ^ b, w.toNat / 2 ^ b)) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        simp only [Finset.mem_product, Finset.mem_range]
        refine ⟨hw, ?_⟩
        have hlt := w.isLt
        have hpow : 2 ^ 64 = 2 ^ b * 2 ^ (64 - b) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hb]
        rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← hpow]
        exact hlt
      · intro a _ b' _ h
        simp only [Prod.mk.injEq] at h
        apply BitVec.eq_of_toNat_eq
        have h1 := Nat.div_add_mod a.toNat (2 ^ b)
        have h2 := Nat.div_add_mod b'.toNat (2 ^ b)
        rw [← h1, ← h2, h.1, h.2]
      · intro ⟨lo, hi⟩ hp
        simp only [Finset.mem_product, Finset.mem_range] at hp
        have hlo : lo < 2 ^ b := lt_of_lt_of_le hp.1 hlim
        have hpow : 2 ^ 64 = 2 ^ b * 2 ^ (64 - b) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hb]
        have hlt : lo + hi * 2 ^ b < 2 ^ 64 := by
          rw [hpow]
          have hhi : hi + 1 ≤ 2 ^ (64 - b) := hp.2
          calc lo + hi * 2 ^ b < 2 ^ b + hi * 2 ^ b := Nat.add_lt_add_right hlo _
            _ = 2 ^ b * (hi + 1) := by ring
            _ ≤ 2 ^ b * 2 ^ (64 - b) := Nat.mul_le_mul_left _ hhi
        refine ⟨BitVec.ofNat 64 (lo + hi * 2 ^ b), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hlt]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo]
          exact hp.1
        · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Prod.mk.injEq]
          exact ⟨by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo],
                 by rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo, Nat.zero_add]⟩
    rw [hbijM, Finset.card_product, Finset.card_range, Finset.card_range]
  have hc2 := hcMod 52 BGS_N6_4 (by decide) (le_of_lt bgs_n6_4_lt)
  have hc3 := hcMod 51 BGS_N6_3_N5 (by decide) (le_of_lt bgs_n6_3_n5_lt)
  have hcard64 : (Finset.univ : Finset (BitVec 64)).card = 2 ^ 64 := by simp
  rw [hc0, hc2, hc3, hcard64]
  unfold HMSG_ACCEPT_COUNT
  ring

end ShrincsGolfCandidate.V3.BgsCode
