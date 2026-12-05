import ShrincsGolfCandidate.Bgs4.Ext2899.Ext12.PairTraceBridgeV5
import ShrincsGolfCandidate.Bgs4.Ext2899.Ext12.PairSingleV5
import ShrincsGolfCandidate.Bgs4.Ext2899.Ext12.PairGridHeadV5
import ShrincsGolfCandidate.Bgs4.Ext2899.Ext12.PairGridTailV5
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairCertifiedRowsV5
import ShrincsGolfCandidate.Fable.T1.BgsRhoTables
import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad14
import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad15
import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad16
import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad17
import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad18
import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad19
import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad20
import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad21
import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad22
import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad23
import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad24
import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad25
import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad26
import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad27
import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad28
import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad30
import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad32
import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad34
import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad36
import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad40
import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad44
import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad46
import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad50
import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad54
import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad60
import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad66
import ShrincsGolfCandidate.Fable.T1.PairCertV5.ListLoad76

/-! Reduction of the V5 second moment to pair recurrence and grid bounds. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.FinalAssembly

open ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ2899 (bodyDigits)
open ShrincsGolfCandidate.Fable.T1.PairDP.V5 (pairNum scale)
open ShrincsGolfCandidate.Fable.T1.BgsRhoTables (v5LocalTables)
open ShrincsGolfCandidate.RhoB2.DeBruijn (initialRun)

theorem hB2_of_pairDP
    (hRun : ∀ q ∈ Ext12.V5PairGrid.grid, 2 ≤ q → initialRun q 2 bodyDigits ≤ (pairNum v5LocalTables q : ℚ) / scale)
    (hGrid : ∀ q ∈ Ext12.V5PairGrid.grid, 12 < q → pairNum v5LocalTables q ≤ Ext12.V5PairGrid.numerator q) :
    Ext12.HB2Hyp := by
  intro q hq
  by_cases hq1 : q = 1
  · subst q
    exact Ext12.pairCoverR_one_grid
  have hq0 : 0 < q := by
    exact Nat.pos_of_ne_zero (fun h => (by decide : 0 ∉ Ext12.V5PairGrid.grid) (h ▸ hq))
  have hG : pairNum v5LocalTables q ≤ Ext12.V5PairGrid.numerator q := by
    by_cases h : q ≤ 12
    · exact Ext12.V5PairGrid.pairNum_le_numerator_of_le_twelve q hq0 h
    · exact hGrid q hq (by omega)
  rw [Ext12.pairCoverR_eq_initialRun]
  have h₁ : (initialRun q 2 bodyDigits : ℝ) ≤ (pairNum v5LocalTables q : ℝ) / scale := by
    simpa only [Rat.cast_div, Rat.cast_natCast] using
      (Rat.cast_le (K := ℝ)).mpr (hRun q hq (by omega))
  exact h₁.trans (div_le_div_of_nonneg_right (by exact_mod_cast hG) (by positivity))

private theorem hB2_of_grid_upper
    (hMiddle : ∀ q ∈ Ext12.V5PairGrid.grid, 2 ≤ q → q ≤ 76 →
      initialRun q 2 bodyDigits ≤ (Ext12.V5PairGrid.numerator q : ℚ) / scale) :
    Ext12.HB2Hyp := by
  intro q hq
  have hCases : ∀ q ∈ Ext12.V5PairGrid.grid, (1 ≤ q ∧ q ≤ 76) ∨ q = 97 ∨ q = 104 := by
    have h : Ext12.V5PairGrid.grid.all (fun q => decide ((1 ≤ q ∧ q ≤ 76) ∨ q = 97 ∨ q = 104)) = true := by decide
    exact fun q hq => of_decide_eq_true (List.all_eq_true.mp h q hq)
  rcases hCases q hq with ⟨hq0, hqMax⟩ | rfl | rfl
  · by_cases hq1 : q = 1
    · subst q
      exact Ext12.pairCoverR_one_grid
    rw [Ext12.pairCoverR_eq_initialRun]
    simpa only [Rat.cast_div, Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr (hMiddle q hq (by omega) hqMax)
  · exact Ext12.pairCoverR_tail97
  · exact Ext12.pairCoverR_tail104

private theorem initialRun_le_grid_head (q : ℕ) (hq0 : 2 ≤ q) (hqMax : q ≤ 13) :
    initialRun q 2 bodyDigits ≤ (Ext12.V5PairGrid.numerator q : ℚ) / scale :=
  (D180.initialRun_le_pairNum_v5 (Ext12.V5PairGrid.suffixMonotone_of_le_thirteen q hq0 hqMax)).trans
    (div_le_div_of_nonneg_right
      (by exact_mod_cast Ext12.V5PairGrid.pairNum_le_numerator_of_le_thirteen q (by omega) hqMax) (by positivity))

theorem hB2_of_grid_checks
    (hMono : ∀ q ∈ Ext12.V5PairGrid.grid, 13 < q → q ≤ 76 → ∀ r ≤ 9, D180.SuffixMonotone q r)
    (hGrid : ∀ q ∈ Ext12.V5PairGrid.grid, 13 < q → q ≤ 76 → pairNum v5LocalTables q ≤ Ext12.V5PairGrid.numerator q) :
    Ext12.HB2Hyp := by
  apply hB2_of_grid_upper
  intro q hq hq0 hqMax
  by_cases h : q ≤ 13
  · exact initialRun_le_grid_head q hq0 h
  · exact (D180.initialRun_le_pairNum_v5 (hMono q hq (by omega) hqMax)).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hGrid q hq (by omega) hqMax) (by positivity))

theorem hB2_of_certified_grid
    (hGrid : ∀ q ∈ Ext12.V5PairGrid.grid, 13 < q → q ≤ 76 →
      ∃ (rows : ℕ → Fable.T1.PairDP.V5.RowTable), D180.PairRowsCertified q rows ∧
        Fable.T1.PairDP.V5.fromInitialOwners q (D180.certifiedValues rows 9) ≤ Ext12.V5PairGrid.numerator q) :
    Ext12.HB2Hyp := by
  apply hB2_of_grid_upper
  intro q hq hq0 hqMax
  by_cases h : q ≤ 13
  · exact initialRun_le_grid_head q hq0 h
  · obtain ⟨rows, hRows, hUpper⟩ := hGrid q hq (by omega) hqMax
    exact (D180.initialRun_le_certifiedRows hRows).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hUpper) (by positivity))

theorem hB2_2899 : Ext12.HB2Hyp := by
  apply hB2_of_certified_grid
  intro q hq hlo hhi
  have hFilter : Ext12.V5PairGrid.grid.filter (fun n => decide (13 < n ∧ n ≤ 76)) =
      [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 34, 36, 40, 44, 46, 50, 54, 60, 66, 76] := by decide
  have hMid : q ∈ Ext12.V5PairGrid.grid.filter (fun n => decide (13 < n ∧ n ≤ 76)) :=
    List.mem_filter.mpr ⟨hq, by simp [hlo, hhi]⟩
  rw [hFilter] at hMid
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMid
  rcases hMid with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show Ext12.V5PairGrid.numerator 14 = 272639469556573407979 by decide]
    exact Fable.T1.PairCertV5.ListLoad14.certified
  · rw [show Ext12.V5PairGrid.numerator 15 = 597968554170679342241 by decide]
    exact Fable.T1.PairCertV5.ListLoad15.certified
  · rw [show Ext12.V5PairGrid.numerator 16 = 1264375278953765524431 by decide]
    exact Fable.T1.PairCertV5.ListLoad16.certified
  · rw [show Ext12.V5PairGrid.numerator 17 = 2587811934339100639521 by decide]
    exact Fable.T1.PairCertV5.ListLoad17.certified
  · rw [show Ext12.V5PairGrid.numerator 18 = 5144901924334134005856 by decide]
    exact Fable.T1.PairCertV5.ListLoad18.certified
  · rw [show Ext12.V5PairGrid.numerator 19 = 9967285451233857509238 by decide]
    exact Fable.T1.PairCertV5.ListLoad19.certified
  · rw [show Ext12.V5PairGrid.numerator 20 = 18870674658508084675016 by decide]
    exact Fable.T1.PairCertV5.ListLoad20.certified
  · rw [show Ext12.V5PairGrid.numerator 21 = 35009781419077758604366 by decide]
    exact Fable.T1.PairCertV5.ListLoad21.certified
  · rw [show Ext12.V5PairGrid.numerator 22 = 63814375669314679106025 by decide]
    exact Fable.T1.PairCertV5.ListLoad22.certified
  · rw [show Ext12.V5PairGrid.numerator 23 = 114574488163699121894179 by decide]
    exact Fable.T1.PairCertV5.ListLoad23.certified
  · rw [show Ext12.V5PairGrid.numerator 24 = 203143638998354889130486 by decide]
    exact Fable.T1.PairCertV5.ListLoad24.certified
  · rw [show Ext12.V5PairGrid.numerator 25 = 356590477142962391523096 by decide]
    exact Fable.T1.PairCertV5.ListLoad25.certified
  · rw [show Ext12.V5PairGrid.numerator 26 = 621285273813839489333680 by decide]
    exact Fable.T1.PairCertV5.ListLoad26.certified
  · rw [show Ext12.V5PairGrid.numerator 27 = 1077107167911878093164882 by decide]
    exact Fable.T1.PairCertV5.ListLoad27.certified
  · rw [show Ext12.V5PairGrid.numerator 28 = 1862667610629025411949850 by decide]
    exact Fable.T1.PairCertV5.ListLoad28.certified
  · rw [show Ext12.V5PairGrid.numerator 30 = 5579303346699926873883832 by decide]
    exact Fable.T1.PairCertV5.ListLoad30.certified
  · rw [show Ext12.V5PairGrid.numerator 32 = 16972992549650114708204254 by decide]
    exact Fable.T1.PairCertV5.ListLoad32.certified
  · rw [show Ext12.V5PairGrid.numerator 34 = 53176895101777212667188526 by decide]
    exact Fable.T1.PairCertV5.ListLoad34.certified
  · rw [show Ext12.V5PairGrid.numerator 36 = 174390305908425383798922216 by decide]
    exact Fable.T1.PairCertV5.ListLoad36.certified
  · rw [show Ext12.V5PairGrid.numerator 40 = 2730532895446830286256072361 by decide]
    exact Fable.T1.PairCertV5.ListLoad40.certified
  · rw [show Ext12.V5PairGrid.numerator 44 = 286419918152755429806999453222 by decide]
    exact Fable.T1.PairCertV5.ListLoad44.certified
  · rw [show Ext12.V5PairGrid.numerator 46 = 5316370148136068242378284390983 by decide]
    exact Fable.T1.PairCertV5.ListLoad46.certified
  · rw [show Ext12.V5PairGrid.numerator 50 = 1734105627006094411028809849579330 by decide]
    exact Fable.T1.PairCertV5.ListLoad50.certified
  · rw [show Ext12.V5PairGrid.numerator 54 = 400714079428659997434634667296312249 by decide]
    exact Fable.T1.PairCertV5.ListLoad54.certified
  · rw [show Ext12.V5PairGrid.numerator 60 = 729997449739197073851725305730773856210 by decide]
    exact Fable.T1.PairCertV5.ListLoad60.certified
  · rw [show Ext12.V5PairGrid.numerator 66 = 669981162426995979826364390491426451358568 by decide]
    exact Fable.T1.PairCertV5.ListLoad66.certified
  · rw [show Ext12.V5PairGrid.numerator 76 = 16543609944621238770250534385144523638318578613 by decide]
    exact Fable.T1.PairCertV5.ListLoad76.certified

end ShrincsGolfCandidate.Bgs4.Ext2899.FinalAssembly
