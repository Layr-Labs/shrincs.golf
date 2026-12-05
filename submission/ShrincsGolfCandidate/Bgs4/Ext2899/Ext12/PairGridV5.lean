import ShrincsGolfCandidate.Bgs4.Ext2899.Ext12.CappedLoad

/-! Fixed-point table and load average for the V5 pair recurrence. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.Ext12.V5PairGrid

open ShrincsGolfCandidate.Ext2899.RhoB3
open ShrincsGolfCandidate.Fable.T1.NegAssoc (avg)
open ShrincsGolfCandidate.Fable.T1.PairDP.V5 (scale)

def grid : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 34, 36, 40, 44, 46, 50, 54, 60, 66, 76, 97, 104]

theorem grid_asc : ascB 0 grid = true := by decide
theorem grid_end : endOf 0 grid = 104 := by decide

private def numeratorTable : List (ℕ × ℕ) := [
  (1, 1),
  (2, 12873910415889),
  (3, 222109634158309),
  (4, 1952632353219662),
  (5, 11894033628287719),
  (6, 56887254531126569),
  (7, 228420330946170804),
  (8, 802218942330917557),
  (9, 2532530692408138148),
  (10, 7326547818840605804),
  (11, 19701711887582002709),
  (12, 49782607607064640757),
  (13, 119209571451829470986),
  (14, 272639469556573407979),
  (15, 597968554170679342241),
  (16, 1264375278953765524431),
  (17, 2587811934339100639521),
  (18, 5144901924334134005856),
  (19, 9967285451233857509238),
  (20, 18870674658508084675016),
  (21, 35009781419077758604366),
  (22, 63814375669314679106025),
  (23, 114574488163699121894179),
  (24, 203143638998354889130486),
  (25, 356590477142962391523096),
  (26, 621285273813839489333680),
  (27, 1077107167911878093164882),
  (28, 1862667610629025411949850),
  (30, 5579303346699926873883832),
  (32, 16972992549650114708204254),
  (34, 53176895101777212667188526),
  (36, 174390305908425383798922216),
  (40, 2730532895446830286256072361),
  (44, 286419918152755429806999453222),
  (46, 5316370148136068242378284390983),
  (50, 1734105627006094411028809849579330),
  (54, 400714079428659997434634667296312249),
  (60, 729997449739197073851725305730773856210),
  (66, 669981162426995979826364390491426451358568),
  (76, 16543609944621238770250534385144523638318578613),
  (97, 454609965114472263771324467095532270527584169850044416),
  (104, scale)]

def numerator (g : ℕ) : ℕ := (numeratorTable.lookup g).getD 0

theorem cap_pr_certificate :
    (fixedGridSum (pmfCapUb320 M_PR) numerator 0 grid + tailUbN M_PR N_CAP 105 * scale) * 1000 ≤
      316 * M_PR * 430668371833720 ^ 2 * scale := by
  decide +kernel

theorem cap_pr_avg (P : ℕ → ℝ) (h0 : P 0 = 0) (h1 : ∀ q, P q ≤ 1) (hm : Monotone P)
    (hgrid : ∀ q ∈ grid, P q ≤ (numerator q : ℝ) / scale) {m n : ℕ}
    (hM : M_PR ≤ m) (hN : n ≤ N_CAP) :
    (1 / (m : ℝ)) * avg (1 / (m : ℝ)) n P ≤ (316 / 1000) * ((430668371833720 : ℝ) / 2 ^ 160) ^ 2 := by
  have h := rho_of_fixedGridCert (inst := M_PR) (n₀ := N_CAP) (D := scale)
    (rn := 316) (rd := 1000) (mu := 430668371833720)
    (by decide) (by decide) (by decide) (pmfCapUb320 M_PR) numerator (tailUbN M_PR N_CAP 105)
    grid 104 grid_asc grid_end (pmfCapUb320_le (by decide)) (avg_tail_le_tailUbN (by decide) _ 105)
    cap_pr_certificate P h0 h1 hm hgrid hM hN
  simpa only [Nat.cast_ofNat] using h

theorem e32_pr_certificate :
    (fixedGridSum ((pmfConvUb320 M_PR 32)) numerator 0 grid + tailUbN M_PR N_E32 105 * scale) * 1000 ≤
      313 * M_PR * 436578038338574 ^ 2 * scale := by
  decide +kernel

theorem e32_pr_avg (P : ℕ → ℝ) (h0 : P 0 = 0) (h1 : ∀ q, P q ≤ 1) (hm : Monotone P)
    (hgrid : ∀ q ∈ grid, P q ≤ (numerator q : ℝ) / scale) {m n : ℕ}
    (hM : M_PR ≤ m) (hN : n ≤ N_E32) :
    (1 / (m : ℝ)) * avg (1 / (m : ℝ)) n P ≤ (313 / 1000) * ((436578038338574 : ℝ) / 2 ^ 160) ^ 2 := by
  have h := rho_of_fixedGridCert (inst := M_PR) (n₀ := N_E32) (D := scale)
    (rn := 313) (rd := 1000) (mu := 436578038338574)
    (by decide) (by decide) (by decide) ((pmfConvUb320 M_PR 32)) numerator (tailUbN M_PR N_E32 105)
    grid 104 grid_asc grid_end (pmfE32Ub320_le (by decide)) (avg_tail_le_tailUbN (by decide) _ 105)
    e32_pr_certificate P h0 h1 hm hgrid hM hN
  simpa only [Nat.cast_ofNat] using h

theorem cap_cov_certificate :
    (fixedGridSum (pmfCapUb320 INST_COV) numerator 0 grid + tailUbN INST_COV N_CAP 105 * scale) * 1000 ≤
      334 * INST_COV * 387673629918241 ^ 2 * scale := by
  decide +kernel

theorem cap_cov_avg (P : ℕ → ℝ) (h0 : P 0 = 0) (h1 : ∀ q, P q ≤ 1) (hm : Monotone P)
    (hgrid : ∀ q ∈ grid, P q ≤ (numerator q : ℝ) / scale) {m n : ℕ}
    (hM : INST_COV ≤ m) (hN : n ≤ N_CAP) :
    (1 / (m : ℝ)) * avg (1 / (m : ℝ)) n P ≤ (334 / 1000) * ((387673629918241 : ℝ) / 2 ^ 160) ^ 2 := by
  have h := rho_of_fixedGridCert (inst := INST_COV) (n₀ := N_CAP) (D := scale)
    (rn := 334) (rd := 1000) (mu := 387673629918241)
    (by decide) (by decide) (by decide) (pmfCapUb320 INST_COV) numerator (tailUbN INST_COV N_CAP 105)
    grid 104 grid_asc grid_end (pmfCapUb320_le (by decide)) (avg_tail_le_tailUbN (by decide) _ 105)
    cap_cov_certificate P h0 h1 hm hgrid hM hN
  simpa only [Nat.cast_ofNat] using h

end ShrincsGolfCandidate.Bgs4.Ext2899.Ext12.V5PairGrid
