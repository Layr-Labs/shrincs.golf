import ShrincsGolfCandidate.RhoB2.PairStep
import ShrincsGolfCandidate.Fable.T1.PairDP

/-!
# RhoB2 · Kernel soundness interface (`TKSound`) and 4-state `PairDP` rational formulas

Connects the concrete integer tables in `Fable.T1.RhoKernelsD180` (`K96_v3443`, scale `B = 2^96`)
and exact-step formulas in `Fable.T1.PairDP` (`fSame`, `fTwoTs`, `fTwoTd`, `fTwoTdSat`, `fOneATs`,
`fOneATd`, `fSatSame`, `fSatDiff`, `fTop`) to the `Fin 32` local counts (`locf`, `locf2`, `locJ`,
`locF`).
-/

namespace ShrincsGolfCandidate.RhoB2

open scoped BigOperators
open Finset
open ShrincsGolfCandidate.Fable.T1.RhoKernelsD180
open ShrincsGolfCandidate.Fable.T1.PairDP

set_option linter.unusedSectionVars false

section Accessors

def kS1_1 (n v : ℕ) : ℚ := ((tkD180_S1_1.getD n []).getD (v - 1) 0 : ℕ)
def kS1a_1 (n v : ℕ) : ℚ := ((tkD180_S1a_1.getD n []).getD (v - 1) 0 : ℕ)
def kS2_4 (n v : ℕ) : ℚ := ((tkD180_S2_4.getD n []).getD (v - 1) 0 : ℕ)
def kSJts (n p r : ℕ) : ℚ := (((tkD180_SJts.getD n []).getD (p - 1) []).getD (r - 1) 0 : ℕ)
def kSJtd (n p r : ℕ) : ℚ := (((tkD180_SJtd.getD n []).getD (p - 1) []).getD (r - 1) 0 : ℕ)
def kM_tri (n1 n2 t : ℕ) : ℚ :=
  (((tkD180_M_tri.getD (n1 - 1) []).getD (n2 - n1) []).getD (t - 1) 0 : ℕ)
def kP11_tri (n1 n2 p r : ℕ) : ℚ :=
  ((((tkD180_P11_tri.getD (n1 - 1) []).getD (n2 - n1) []).getD (p - 1) []).getD (r - 1) 0 : ℕ)
def kXts_tri (n1 n2 p r : ℕ) : ℚ :=
  ((((tkD180_Xts_tri.getD (n1 - 1) []).getD (n2 - n1) []).getD (p - 1) []).getD (r - 1) 0 : ℕ)
def kXtd_tri (n1 n2 p r : ℕ) : ℚ :=
  ((((tkD180_Xtd_tri.getD (n1 - 1) []).getD (n2 - n1) []).getD (p - 1) []).getD (r - 1) 0 : ℕ)
def kXAs (n p r : ℕ) : ℚ := (((tkD180_XAs.getD n []).getD (p - 1) []).getD r 0 : ℕ)
def kXAd (n p r : ℕ) : ℚ := (((tkD180_XAd.getD n []).getD (p - 1) []).getD r 0 : ℕ)

def kM (n1 n2 t : ℕ) : ℚ := if n1 ≤ n2 then kM_tri n1 n2 t else kM_tri n2 n1 t
def kP11 (n1 n2 p r : ℕ) : ℚ := if n1 ≤ n2 then kP11_tri n1 n2 p r else kP11_tri n2 n1 r p
def kXts (n1 n2 p r : ℕ) : ℚ := if n1 ≤ n2 then kXts_tri n1 n2 p r else kXts_tri n2 n1 r p
def kXtd (n1 n2 p r : ℕ) : ℚ := if n1 ≤ n2 then kXtd_tri n1 n2 p r else kXtd_tri n2 n1 r p

theorem kS1_1_nonneg (n v : ℕ) : 0 ≤ kS1_1 n v := by unfold kS1_1; positivity
theorem kS1a_1_nonneg (n v : ℕ) : 0 ≤ kS1a_1 n v := by unfold kS1a_1; positivity
theorem kS2_4_nonneg (n v : ℕ) : 0 ≤ kS2_4 n v := by unfold kS2_4; positivity
theorem kSJts_nonneg (n p r : ℕ) : 0 ≤ kSJts n p r := by unfold kSJts; positivity
theorem kSJtd_nonneg (n p r : ℕ) : 0 ≤ kSJtd n p r := by unfold kSJtd; positivity
theorem kM_nonneg (n1 n2 t : ℕ) : 0 ≤ kM n1 n2 t := by
  unfold kM kM_tri; split_ifs <;> positivity
theorem kP11_nonneg (n1 n2 p r : ℕ) : 0 ≤ kP11 n1 n2 p r := by
  unfold kP11 kP11_tri; split_ifs <;> positivity
theorem kXts_nonneg (n1 n2 p r : ℕ) : 0 ≤ kXts n1 n2 p r := by
  unfold kXts kXts_tri; split_ifs <;> positivity
theorem kXtd_nonneg (n1 n2 p r : ℕ) : 0 ≤ kXtd n1 n2 p r := by
  unfold kXtd kXtd_tri; split_ifs <;> positivity
theorem kXAs_nonneg (n p r : ℕ) : 0 ≤ kXAs n p r := by unfold kXAs; positivity
theorem kXAd_nonneg (n p r : ℕ) : 0 ≤ kXAd n p r := by unfold kXAd; positivity

def scB96 : ℚ := (B96 : ℚ)

theorem scB96_eq : scB96 = (2 : ℚ) ^ 96 := by unfold scB96 B96; norm_num
theorem scB96_pos : 0 < scB96 := by rw [scB96_eq]; positivity
theorem scB96sq_eq : (B96sq : ℚ) = scB96 ^ 2 := by unfold scB96 B96 B96sq; norm_num

end Accessors

section Formulas

def fSame (m n : ℕ) (gs : ℕ → ℚ) (gts gtd : ℕ → ℕ → ℚ) : ℚ :=
  (∑ v ∈ Ico 1 12, kS2_4 n v * (op1 127)^[m] gs v) +
    ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9,
      (kSJts n p r * (op2 126)^[m] gts p r + kSJtd n p r * (op2 126)^[m] gtd p r)

def fTwoTs (m n1 n2 : ℕ) (gs : ℕ → ℚ) (gts gtd : ℕ → ℕ → ℚ) : ℚ :=
  (∑ t ∈ Ico 1 12, kM n1 n2 t * (op1 127)^[m] gs t) +
    ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9,
      (kXts n1 n2 p r * (op2 126)^[m] gts p r + kXtd n1 n2 p r * (op2 126)^[m] gtd p r)

def fTwoTd (m n1 n2 : ℕ) (gts gtd : ℕ → ℕ → ℚ) : ℚ :=
  ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9,
    kP11 n1 n2 p r *
      ((op2 30)^[min m 12] ((op2 122)^[m - min m 12] (fun x y => gts x y + 3 * gtd x y))) p r

def fTwoTdSat (m n1 n2 : ℕ) (gts gtdSat : ℕ → ℕ → ℚ) : ℚ :=
  ∑ p ∈ Ico 1 9, ∑ r ∈ Ico 1 9,
    kP11 n1 n2 p r * ((op2 30)^[m] (fun x y => gts x y + 3 * gtdSat x y)) p r

def fOneATs (m n : ℕ) (gs : ℕ → ℚ) (gts gtdSat : ℕ → ℕ → ℚ) : ℚ :=
  (∑ v ∈ Ico 1 12, kS1a_1 n v * (op1 31)^[m] gs v) +
    ∑ p ∈ Ico 1 9, ∑ r ∈ range 9,
      (kXAs n p r * (op2 30)^[m] gts p r + kXAd n p r * (op2 30)^[m] gtdSat p r)

def fOneATd (m n : ℕ) (gts gtdSat : ℕ → ℕ → ℚ) : ℚ :=
  ∑ p ∈ Ico 1 8, kS1_1 n p * ((op2 30)^[m] gts p 0 + 3 * (op2 30)^[m] gtdSat p 0)

def fSatSame (m : ℕ) (gs : ℕ → ℚ) (gts gtdSat : ℕ → ℕ → ℚ) : ℚ :=
  (op1 31)^[m] gs 0 + 7 * (op2 30)^[m] gts 0 0 + 24 * (op2 30)^[m] gtdSat 0 0

def fSatDiff (m : ℕ) (gts gtdSat : ℕ → ℕ → ℚ) : ℚ :=
  (op2 30)^[m] gts 0 0 + 3 * (op2 30)^[m] gtdSat 0 0

def fTop (q : ℕ) (gs : ℕ → ℚ) (gts gtd : ℕ → ℕ → ℚ) : ℚ :=
  (op1 15)^[q] gs 0 + 3 * (op2 14)^[q] gts 0 0 + 12 * (op2 14)^[q] gtd 0 0

end Formulas

section Agg

variable {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ)

def offJ_ts (n v x : ℕ) : ℚ :=
  ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
    if ℓ1 ≠ ℓ2 ∧ grp ℓ1.val = grp ℓ2.val then (locJ dig n ℓ1 ℓ2 v x : ℚ) else 0

def offJ_td (n v x : ℕ) : ℚ :=
  ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
    if grp ℓ1.val ≠ grp ℓ2.val then (locJ dig n ℓ1 ℓ2 v x : ℚ) else 0

def diagF2 (n1 n2 v1 v2 : ℕ) : ℚ :=
  ∑ ℓ : Fin 32, (locf dig n1 ℓ v1 : ℚ) * (locf dig n2 ℓ v2 : ℚ)

def offF2_ts (n1 n2 v1 x1 v2 x2 : ℕ) : ℚ :=
  ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
    if ℓ1 ≠ ℓ2 ∧ grp ℓ1.val = grp ℓ2.val then
      (locF dig n1 ℓ1 ℓ2 v1 x1 : ℚ) * (locF dig n2 ℓ2 ℓ1 v2 x2 : ℚ) else 0

def offF2_td (n1 n2 v1 x1 v2 x2 : ℕ) : ℚ :=
  ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
    if grp ℓ1.val ≠ grp ℓ2.val then
      (locF dig n1 ℓ1 ℓ2 v1 x1 : ℚ) * (locF dig n2 ℓ2 ℓ1 v2 x2 : ℚ) else 0

def offF1_ts (n v x : ℕ) : ℚ :=
  ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
    if ℓ1 ≠ ℓ2 ∧ grp ℓ1.val = grp ℓ2.val then (locF dig n ℓ1 ℓ2 v x : ℚ) else 0

def offF1_td (n v x : ℕ) : ℚ :=
  ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32,
    if grp ℓ1.val ≠ grp ℓ2.val then (locF dig n ℓ1 ℓ2 v x : ℚ) else 0

theorem diagF2_symm (n1 n2 v1 v2 : ℕ) :
    diagF2 dig n2 n1 v2 v1 = diagF2 dig n1 n2 v1 v2 := by
  unfold diagF2
  apply Finset.sum_congr rfl; intro ℓ _; ring

theorem offF2_ts_symm (n1 n2 v1 x1 v2 x2 : ℕ) :
    offF2_ts dig n2 n1 v2 x2 v1 x1 = offF2_ts dig n1 n2 v1 x1 v2 x2 := by
  unfold offF2_ts
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro ℓ1 _
  apply Finset.sum_congr rfl; intro ℓ2 _
  by_cases h : ℓ1 ≠ ℓ2 ∧ grp ℓ1.val = grp ℓ2.val
  · have h' : ℓ2 ≠ ℓ1 ∧ grp ℓ2.val = grp ℓ1.val := ⟨h.1.symm, h.2.symm⟩
    rw [if_pos h', if_pos h, mul_comm]
  · have h' : ¬(ℓ2 ≠ ℓ1 ∧ grp ℓ2.val = grp ℓ1.val) := fun x => h ⟨x.1.symm, x.2.symm⟩
    rw [if_neg h', if_neg h]

theorem offF2_td_symm (n1 n2 v1 x1 v2 x2 : ℕ) :
    offF2_td dig n2 n1 v2 x2 v1 x1 = offF2_td dig n1 n2 v1 x1 v2 x2 := by
  unfold offF2_td
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro ℓ1 _
  apply Finset.sum_congr rfl; intro ℓ2 _
  by_cases h : grp ℓ1.val ≠ grp ℓ2.val
  · rw [if_pos h.symm, if_pos h, mul_comm]
  · rw [if_neg (fun h' => h h'.symm), if_neg h]

end Agg

/-- **Kernel soundness** of `tkD180_*` (`K96_v3443`) for a codebook `dig : C → Fin 6 → ℕ`. -/
structure TKSound {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ) : Prop where
  hS1 : ∀ n, 1 ≤ n → n ≤ 7 → ∀ v, 1 ≤ v → v ≤ n →
    (∑ ℓ : Fin 32, (locf dig n ℓ v : ℚ)) * scB96 ≤
      32 * (Fintype.card C : ℚ) ^ (n + 1) * kS1_1 n v
  hS2 : ∀ n, 1 ≤ n → n ≤ 10 → ∀ v, 1 ≤ v → v ≤ n →
    4 * (∑ ℓ : Fin 32, (locf2 dig n ℓ v : ℚ)) * scB96 ≤
      32 * (Fintype.card C : ℚ) ^ (n + 2) * kS2_4 n v
  hSJts : ∀ n, 1 ≤ n → n ≤ 10 → ∀ p, 1 ≤ p → p ≤ 8 → ∀ r, 1 ≤ r → r ≤ 8 →
    (∑ v ∈ Ico 1 (n + 1), ∑ x ∈ Ico 1 (n + 1),
      if min v 8 = p ∧ min x 8 = r then offJ_ts dig n v x else 0) * scB96 ≤
      8 * (Fintype.card C : ℚ) ^ (n + 2) * kSJts n p r
  hSJtd : ∀ n, 1 ≤ n → n ≤ 10 → ∀ p, 1 ≤ p → p ≤ 8 → ∀ r, 1 ≤ r → r ≤ 8 →
    (∑ v ∈ Ico 1 (n + 1), ∑ x ∈ Ico 1 (n + 1),
      if min v 8 = p ∧ min x 8 = r then offJ_td dig n v x else 0) * scB96 ≤
      8 * (Fintype.card C : ℚ) ^ (n + 2) * kSJtd n p r
  hM : ∀ n1, 1 ≤ n1 → n1 ≤ 7 → ∀ n2, n1 ≤ n2 → n2 ≤ 7 → ∀ t, 1 ≤ t → t ≤ 11 →
    4 * (∑ v1 ∈ Ico 1 (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1),
      if min (v1 + v2) 11 = t then diagF2 dig n1 n2 v1 v2 else 0) * scB96 ^ 2 ≤
      32 * (Fintype.card C : ℚ) ^ (n1 + n2 + 2) * kM_tri n1 n2 t
  hXts : ∀ n1, 1 ≤ n1 → n1 ≤ 7 → ∀ n2, n1 ≤ n2 → n2 ≤ 7 →
    ∀ p, 1 ≤ p → p ≤ 8 → ∀ r, 1 ≤ r → r ≤ 8 →
    (∑ v1 ∈ Ico 1 (n1 + 1), ∑ x1 ∈ range (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1), ∑ x2 ∈ range (n2 + 1),
      if min (v1 + x2) 8 = p ∧ min (x1 + v2) 8 = r then
        offF2_ts dig n1 n2 v1 x1 v2 x2 else 0) * scB96 ^ 2 ≤
      8 * (Fintype.card C : ℚ) ^ (n1 + n2 + 2) * kXts_tri n1 n2 p r
  hXtd : ∀ n1, 1 ≤ n1 → n1 ≤ 7 → ∀ n2, n1 ≤ n2 → n2 ≤ 7 →
    ∀ p, 1 ≤ p → p ≤ 8 → ∀ r, 1 ≤ r → r ≤ 8 →
    (∑ v1 ∈ Ico 1 (n1 + 1), ∑ x1 ∈ range (n1 + 1), ∑ v2 ∈ Ico 1 (n2 + 1), ∑ x2 ∈ range (n2 + 1),
      if min (v1 + x2) 8 = p ∧ min (x1 + v2) 8 = r then
        offF2_td dig n1 n2 v1 x1 v2 x2 else 0) * scB96 ^ 2 ≤
      8 * (Fintype.card C : ℚ) ^ (n1 + n2 + 2) * kXtd_tri n1 n2 p r
  hXAs : ∀ n, 1 ≤ n → n ≤ 7 → ∀ p, 1 ≤ p → p ≤ n → ∀ r, r < n →
    offF1_ts dig n p r * scB96 ≤ 8 * (Fintype.card C : ℚ) ^ (n + 1) * kXAs n p r
  hXAd : ∀ n, 1 ≤ n → n ≤ 7 → ∀ p, 1 ≤ p → p ≤ n → ∀ r, r < n →
    offF1_td dig n p r * scB96 ≤ 8 * (Fintype.card C : ℚ) ^ (n + 1) * kXAd n p r

section Helpers

theorem split_32_pairs (F : Fin 32 → Fin 32 → ℚ) :
    ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, F ℓ1 ℓ2 =
      ∑ ℓ : Fin 32, F ℓ ℓ +
        ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, (if ℓ1 ≠ ℓ2 ∧ grp ℓ1.val = grp ℓ2.val then F ℓ1 ℓ2 else 0) +
        ∑ ℓ1 : Fin 32, ∑ ℓ2 : Fin 32, (if grp ℓ1.val ≠ grp ℓ2.val then F ℓ1 ℓ2 else 0) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro ℓ1 _
  have h : ∀ ℓ2 : Fin 32,
      F ℓ1 ℓ2 =
        (if ℓ1 = ℓ2 then F ℓ1 ℓ2 else 0) +
        (if ℓ1 ≠ ℓ2 ∧ grp ℓ1.val = grp ℓ2.val then F ℓ1 ℓ2 else 0) +
        (if grp ℓ1.val ≠ grp ℓ2.val then F ℓ1 ℓ2 else 0) := by
    intro ℓ2
    by_cases h1 : ℓ1 = ℓ2
    · subst h1; simp
    · by_cases h2 : grp ℓ1.val = grp ℓ2.val
      · simp [h1, h2]
      · simp [h1, h2]
  rw [Finset.sum_congr rfl (fun ℓ2 _ => h ℓ2), Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq]
  simp [add_assoc]

theorem sum_clamp1_Ico (s : Finset ℕ) (a b : ℕ) (φ : ℕ → ℕ)
    (hφ : ∀ v ∈ s, φ v ∈ Ico a b) (F : ℕ → ℚ) (G : ℕ → ℚ) :
    ∑ v ∈ s, G (φ v) * F v =
      ∑ t ∈ Ico a b, G t * ∑ v ∈ s, (if φ v = t then F v else 0) := by
  have h : ∀ v ∈ s, G (φ v) * F v = ∑ t ∈ Ico a b, if φ v = t then G t * F v else 0 := by
    intro v hv
    rw [Finset.sum_ite_eq, if_pos (hφ v hv)]
  calc ∑ v ∈ s, G (φ v) * F v
      = ∑ v ∈ s, ∑ t ∈ Ico a b, if φ v = t then G t * F v else 0 :=
        Finset.sum_congr rfl h
    _ = ∑ t ∈ Ico a b, ∑ v ∈ s, if φ v = t then G t * F v else 0 := Finset.sum_comm
    _ = _ := by
        apply Finset.sum_congr rfl; intro t _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _
        split_ifs <;> simp

theorem sum_clamp2_Ico (s t : Finset ℕ) (a1 b1 a2 b2 : ℕ) (φ ψ : ℕ → ℕ → ℕ)
    (hφ : ∀ v ∈ s, ∀ x ∈ t, φ v x ∈ Ico a1 b1)
    (hψ : ∀ v ∈ s, ∀ x ∈ t, ψ v x ∈ Ico a2 b2)
    (F : ℕ → ℕ → ℚ) (G : ℕ → ℕ → ℚ) :
    ∑ v ∈ s, ∑ x ∈ t, G (φ v x) (ψ v x) * F v x =
      ∑ p ∈ Ico a1 b1, ∑ r ∈ Ico a2 b2,
        G p r * ∑ v ∈ s, ∑ x ∈ t, (if φ v x = p ∧ ψ v x = r then F v x else 0) := by
  have h : ∀ v ∈ s, ∀ x ∈ t, G (φ v x) (ψ v x) * F v x =
      ∑ p ∈ Ico a1 b1, ∑ r ∈ Ico a2 b2,
        if φ v x = p ∧ ψ v x = r then G p r * F v x else 0 := by
    intro v hv x hx
    have e1 : ∀ p, (∑ r ∈ Ico a2 b2, if φ v x = p ∧ ψ v x = r then G p r * F v x else 0) =
        if φ v x = p then G p (ψ v x) * F v x else 0 := by
      intro p
      by_cases hp : φ v x = p
      · rw [if_pos hp, Finset.sum_eq_single (ψ v x)]
        · rw [if_pos ⟨hp, rfl⟩]
        · intro r _ hr; rw [if_neg]; rintro ⟨_, h2⟩; exact hr h2.symm
        · intro hr; exact absurd (hψ v hv x hx) hr
      · rw [if_neg hp]
        exact Finset.sum_eq_zero fun r _ => if_neg fun ⟨h1, _⟩ => hp h1
    simp_rw [e1]
    rw [Finset.sum_ite_eq, if_pos (hφ v hv x hx)]
  calc ∑ v ∈ s, ∑ x ∈ t, G (φ v x) (ψ v x) * F v x
      = ∑ v ∈ s, ∑ x ∈ t, ∑ p ∈ Ico a1 b1, ∑ r ∈ Ico a2 b2,
          if φ v x = p ∧ ψ v x = r then G p r * F v x else 0 := by
        apply Finset.sum_congr rfl; intro v hv
        apply Finset.sum_congr rfl; intro x hx
        exact h v hv x hx
    _ = ∑ v ∈ s, ∑ p ∈ Ico a1 b1, ∑ x ∈ t, ∑ r ∈ Ico a2 b2,
          if φ v x = p ∧ ψ v x = r then G p r * F v x else 0 := by
        apply Finset.sum_congr rfl; intro v _; exact Finset.sum_comm
    _ = ∑ p ∈ Ico a1 b1, ∑ v ∈ s, ∑ x ∈ t, ∑ r ∈ Ico a2 b2,
          if φ v x = p ∧ ψ v x = r then G p r * F v x else 0 := Finset.sum_comm
    _ = ∑ p ∈ Ico a1 b1, ∑ v ∈ s, ∑ r ∈ Ico a2 b2, ∑ x ∈ t,
          if φ v x = p ∧ ψ v x = r then G p r * F v x else 0 := by
        apply Finset.sum_congr rfl; intro p _
        apply Finset.sum_congr rfl; intro v _
        exact Finset.sum_comm
    _ = ∑ p ∈ Ico a1 b1, ∑ r ∈ Ico a2 b2, ∑ v ∈ s, ∑ x ∈ t,
          if φ v x = p ∧ ψ v x = r then G p r * F v x else 0 := by
        apply Finset.sum_congr rfl; intro p _; exact Finset.sum_comm
    _ = _ := by
        apply Finset.sum_congr rfl; intro p _
        apply Finset.sum_congr rfl; intro r _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
        split_ifs <;> simp

end Helpers

section ZeroVanish

variable {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 6 → ℕ)

private theorem hitL_pos_of_covAll {n : ℕ} (ℓ : Fin 32) (c : C) (p : Fin n → LR C)
    (hcov : covAll dig (ℓ, c) p) : 1 ≤ hitL p ℓ := by
  obtain ⟨a, ha⟩ := hcov ⟨5, by omega⟩
  have h5 : (p a).1 = ℓ := by
    have hr := ha
    unfold req reqV at hr
    simp only [Fin.val_mk, Nat.lt_irrefl, ↓reduceDIte] at hr
    exact hr.1
  have hpos : (if (p a).1 = ℓ then 1 else 0) ≤ hitL p ℓ := by
    unfold hitL
    exact Finset.single_le_sum (f := fun x : Fin n => if (p x).1 = ℓ then 1 else 0)
      (fun x _ => Nat.zero_le _) (Finset.mem_univ a)
  rw [if_pos h5] at hpos
  exact hpos

theorem locf_zero (n : ℕ) (ℓ : Fin 32) : locf dig n ℓ 0 = 0 := by
  unfold locf
  apply Finset.sum_eq_zero; intro y _
  rw [if_neg]
  rintro ⟨h0, hcov⟩
  have := hitL_pos_of_covAll dig ℓ y.1 y.2 hcov
  omega

theorem locJ_zero_left (n : ℕ) (ℓ1 ℓ2 : Fin 32) (x : ℕ) : locJ dig n ℓ1 ℓ2 0 x = 0 := by
  unfold locJ
  apply Finset.sum_eq_zero; intro y _
  rw [if_neg]
  rintro ⟨h0, _, hcov, _⟩
  have := hitL_pos_of_covAll dig ℓ1 y.1 y.2.2 hcov
  omega

theorem locJ_zero_right (n : ℕ) (ℓ1 ℓ2 : Fin 32) (v : ℕ) : locJ dig n ℓ1 ℓ2 v 0 = 0 := by
  unfold locJ
  apply Finset.sum_eq_zero; intro y _
  rw [if_neg]
  rintro ⟨_, h0, _, hcov⟩
  have := hitL_pos_of_covAll dig ℓ2 y.2.1 y.2.2 hcov
  omega

theorem locf2_zero (n : ℕ) (ℓ : Fin 32) : locf2 dig n ℓ 0 = 0 := locJ_zero_left dig n ℓ ℓ 0

theorem locF_zero_left (n : ℕ) (ℓ ℓ' : Fin 32) (x : ℕ) : locF dig n ℓ ℓ' 0 x = 0 := by
  unfold locF
  apply Finset.sum_eq_zero; intro y _
  rw [if_neg]
  rintro ⟨h0, _, hcov⟩
  have := hitL_pos_of_covAll dig ℓ y.1 y.2 hcov
  omega

theorem locf_gt_zero {n v : ℕ} (h : n < v) (ℓ : Fin 32) : locf dig n ℓ v = 0 := by
  unfold locf
  apply Finset.sum_eq_zero; intro y _
  rw [if_neg]
  rintro ⟨hv, _⟩
  have hle : hitL y.2 ℓ ≤ n := by simpa using hitL_le y.2 ℓ
  omega

theorem locf2_gt_zero {n v : ℕ} (h : n < v) (ℓ : Fin 32) : locf2 dig n ℓ v = 0 := by
  unfold locf2 locJ
  apply Finset.sum_eq_zero; intro y _
  rw [if_neg]
  rintro ⟨hv, _, _, _⟩
  have hle : hitL y.2.2 ℓ ≤ n := by simpa using hitL_le y.2.2 ℓ
  omega

theorem locF_sum_gt_zero {n v x : ℕ} (h : n < v + x) {ℓ ℓ' : Fin 32} (hne : ℓ ≠ ℓ') :
    locF dig n ℓ ℓ' v x = 0 := by
  unfold locF
  apply Finset.sum_eq_zero; intro y _
  rw [if_neg]
  rintro ⟨hv, hx, _⟩
  have hle := hitL_two_le y.2 ℓ ℓ' hne
  omega

theorem locJ_diag (n : ℕ) (ℓ : Fin 32) (v x : ℕ) :
    locJ dig n ℓ ℓ v x = if v = x then locf2 dig n ℓ v else 0 := by
  unfold locf2
  split_ifs with h
  · subst h; rfl
  · unfold locJ
    apply Finset.sum_eq_zero; intro y _
    rw [if_neg]; rintro ⟨h1, h2, _⟩; exact h (h1.symm.trans h2)

theorem locF_diag (n : ℕ) (ℓ : Fin 32) (v x : ℕ) :
    locF dig n ℓ ℓ v x = if v = x then locf dig n ℓ v else 0 := by
  split_ifs with h
  · subst h
    unfold locF locf
    apply Finset.sum_congr rfl; intro y _
    by_cases h1 : hitL y.2 ℓ = v <;> by_cases h3 : covAll dig (ℓ, y.1) y.2 <;> simp [h1, h3]
  · unfold locF
    apply Finset.sum_eq_zero; intro y _
    rw [if_neg]; rintro ⟨h1, h2, _⟩; exact h (h1.symm.trans h2)

theorem offJ_ts_zero_left (n x : ℕ) : offJ_ts dig n 0 x = 0 := by
  unfold offJ_ts
  apply Finset.sum_eq_zero; intro ℓ1 _
  apply Finset.sum_eq_zero; intro ℓ2 _
  split_ifs <;> simp [locJ_zero_left]

theorem offJ_ts_zero_right (n v : ℕ) : offJ_ts dig n v 0 = 0 := by
  unfold offJ_ts
  apply Finset.sum_eq_zero; intro ℓ1 _
  apply Finset.sum_eq_zero; intro ℓ2 _
  split_ifs <;> simp [locJ_zero_right]

theorem offJ_td_zero_left (n x : ℕ) : offJ_td dig n 0 x = 0 := by
  unfold offJ_td
  apply Finset.sum_eq_zero; intro ℓ1 _
  apply Finset.sum_eq_zero; intro ℓ2 _
  split_ifs <;> simp [locJ_zero_left]

theorem offJ_td_zero_right (n v : ℕ) : offJ_td dig n v 0 = 0 := by
  unfold offJ_td
  apply Finset.sum_eq_zero; intro ℓ1 _
  apply Finset.sum_eq_zero; intro ℓ2 _
  split_ifs <;> simp [locJ_zero_right]

theorem offF2_ts_zero_left (n1 n2 x1 v2 x2 : ℕ) :
    offF2_ts dig n1 n2 0 x1 v2 x2 = 0 := by
  unfold offF2_ts
  apply Finset.sum_eq_zero; intro ℓ1 _
  apply Finset.sum_eq_zero; intro ℓ2 _
  split_ifs <;> simp [locF_zero_left]

theorem offF2_ts_zero_right (n1 n2 v1 x1 x2 : ℕ) :
    offF2_ts dig n1 n2 v1 x1 0 x2 = 0 := by
  unfold offF2_ts
  apply Finset.sum_eq_zero; intro ℓ1 _
  apply Finset.sum_eq_zero; intro ℓ2 _
  split_ifs <;> simp [locF_zero_left]

theorem offF2_td_zero_left (n1 n2 x1 v2 x2 : ℕ) :
    offF2_td dig n1 n2 0 x1 v2 x2 = 0 := by
  unfold offF2_td
  apply Finset.sum_eq_zero; intro ℓ1 _
  apply Finset.sum_eq_zero; intro ℓ2 _
  split_ifs <;> simp [locF_zero_left]

theorem offF2_td_zero_right (n1 n2 v1 x1 x2 : ℕ) :
    offF2_td dig n1 n2 v1 x1 0 x2 = 0 := by
  unfold offF2_td
  apply Finset.sum_eq_zero; intro ℓ1 _
  apply Finset.sum_eq_zero; intro ℓ2 _
  split_ifs <;> simp [locF_zero_left]

theorem offF1_ts_zero_left (n x : ℕ) : offF1_ts dig n 0 x = 0 := by
  unfold offF1_ts
  apply Finset.sum_eq_zero; intro ℓ1 _
  apply Finset.sum_eq_zero; intro ℓ2 _
  split_ifs <;> simp [locF_zero_left]

theorem offF1_td_zero_left (n x : ℕ) : offF1_td dig n 0 x = 0 := by
  unfold offF1_td
  apply Finset.sum_eq_zero; intro ℓ1 _
  apply Finset.sum_eq_zero; intro ℓ2 _
  split_ifs <;> simp [locF_zero_left]

end ZeroVanish

end ShrincsGolfCandidate.RhoB2
