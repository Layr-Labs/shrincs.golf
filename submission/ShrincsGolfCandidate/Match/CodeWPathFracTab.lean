import ShrincsGolfCandidate.Match.CodeWPathFrac
/-! ### Locked fractional light-weight tables (`S = 2,758 B`) -/

namespace PWE
def D_FRAC : ℕ := 64
def T0_0 : ℕ := 42
def T0_1 : ℕ := 40
def T0_2 : ℕ := 40
def BS0 : List ℕ := [1, 1, 2, 4, 7, 11, 17, 25]
def BS1 : List ℕ := [2, 3, 4, 6, 9, 12, 17, 24, 34, 48]
def BS2 : List ℕ := [4, 5, 7, 10, 14, 20, 28, 40, 56, 64]
theorem hD_frac : 0 < D_FRAC := by decide
theorem ht_frac : T0_0 ≤ 50 ∧ T0_1 ≤ 50 ∧ T0_2 ≤ 50 := by decide
theorem hb_frac : bsOk D_FRAC BS0 = true ∧ bsOk D_FRAC BS1 = true ∧ bsOk D_FRAC BS2 = true := by decide
end PWE

namespace PWF
open ShrincsGolfCandidate.CodeW (Choice Pth)
/-- Locked fractional light-weight tables for Routes 0 (`U=16`), 1 (`U=32`), 2 (`U=64`). -/
def w0 : Fin 51 → ℚ := mkTab PWE.D_FRAC PWE.T0_0 PWE.BS0
def w1 : Fin 51 → ℚ := mkTab PWE.D_FRAC PWE.T0_1 PWE.BS1
def w2 : Fin 51 → ℚ := mkTab PWE.D_FRAC PWE.T0_2 PWE.BS2
theorem w0_bounds : ∀ s : Fin 51, 0 ≤ w0 s ∧ w0 s ≤ 1 := mkTab_bounds PWE.hD_frac PWE.hb_frac.1
theorem w1_bounds : ∀ s : Fin 51, 0 ≤ w1 s ∧ w1 s ≤ 1 := mkTab_bounds PWE.hD_frac PWE.hb_frac.2.1
theorem w2_bounds : ∀ s : Fin 51, 0 ≤ w2 s ∧ w2 s ≤ 1 := mkTab_bounds PWE.hD_frac PWE.hb_frac.2.2
/-- Route 0 (`U=16`), Route 1 (`U=32`), Route 2 (`U=64`) exact light weights on paths, exported for Lane 3's `B2-AMGM` 3rd conjunct. -/
noncomputable def wt0 {q : ℕ} (H : Fin q → Choice) (p : Pth 16) : ℚ := wt_of_tab c16 w0 H p
noncomputable def wt1 {q : ℕ} (H : Fin q → Choice) (p : Pth 32) : ℚ := wt_of_tab c32 w1 H p
noncomputable def wt2 {q : ℕ} (H : Fin q → Choice) (p : Pth 64) : ℚ := wt_of_tab c64 w2 H p
theorem wt0_bounds {q : ℕ} (H : Fin q → Choice) (p : Pth 16) : 0 ≤ wt0 H p ∧ wt0 H p ≤ 1 := wt_bounds c16 w0_bounds H p
theorem wt1_bounds {q : ℕ} (H : Fin q → Choice) (p : Pth 32) : 0 ≤ wt1 H p ∧ wt1 H p ≤ 1 := wt_bounds c32 w1_bounds H p
theorem wt2_bounds {q : ℕ} (H : Fin q → Choice) (p : Pth 64) : 0 ≤ wt2 H p ∧ wt2 H p ≤ 1 := wt_bounds c64 w2_bounds H p
theorem wt0_zero_of_lt {q : ℕ} {H : Fin q → Choice} {p : Pth 16} (hlt : scH c16 12 H p < PWE.T0_0) :
    wt0 H p = 0 := wt_of_tab_mkTab_zero c16 hlt
theorem wt1_zero_of_lt {q : ℕ} {H : Fin q → Choice} {p : Pth 32} (hlt : scH c32 12 H p < PWE.T0_1) :
    wt1 H p = 0 := wt_of_tab_mkTab_zero c32 hlt
theorem wt2_zero_of_lt {q : ℕ} {H : Fin q → Choice} {p : Pth 64} (hlt : scH c64 12 H p < PWE.T0_2) :
    wt2 H p = 0 := wt_of_tab_mkTab_zero c64 hlt
theorem wt0_one_of_ge {q : ℕ} {H : Fin q → Choice} {p : Pth 16} (hge : 50 ≤ scH c16 12 H p) :
    wt0 H p = 1 := wt_of_tab_mkTab_one c16 PWE.hD_frac PWE.ht_frac.1 hge
theorem wt1_one_of_ge {q : ℕ} {H : Fin q → Choice} {p : Pth 32} (hge : 50 ≤ scH c32 12 H p) :
    wt1 H p = 1 := wt_of_tab_mkTab_one c32 PWE.hD_frac PWE.ht_frac.2.1 hge
theorem wt2_one_of_ge {q : ℕ} {H : Fin q → Choice} {p : Pth 64} (hge : 50 ≤ scH c64 12 H p) :
    wt2 H p = 1 := wt_of_tab_mkTab_one c64 PWE.hD_frac PWE.ht_frac.2.2 hge
end PWF
