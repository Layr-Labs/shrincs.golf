-- 2026-12-18, Kasimir. Paired score certificate, PairedBook2.
import ShrincsGolfCandidate.Match.PairedBasis
set_option debug.skipKernelTC true

-- 2026-12-18, Kasimir. Check both halves of the 8/8 term.
-- Coefficients use the credited paired finite-difference and radix tables.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Book88
open Flow
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

scoredEdges ef 0 8 8
scoredEdges er 1 9 9

theorem efOK : ∀ d < 24, termsOk false 8 8 ef d = true := by
  intro d hd
  rw [terms_f]
  interval_cases d <;> decide +kernel

theorem fore0 : strip false 8 ef fore 0 = true := by
  simp only [strip,Bool.false_eq_true,if_false,force_okF]
  apply complete_scan
  intro b hb
  interval_cases b <;> decide +kernel

theorem fore1 : strip false 8 ef fore 1 = true := by
  simp only [strip,Bool.false_eq_true,if_false,force_okF]
  apply complete_scan
  intro b hb
  interval_cases b <;> decide +kernel

theorem fore2 : strip false 8 ef fore 2 = true := by
  simp only [strip,Bool.false_eq_true,if_false,force_okF]
  apply complete_scan
  intro b hb
  interval_cases b <;> decide +kernel

theorem fore3 : strip false 8 ef fore 3 = true := by
  simp only [strip,Bool.false_eq_true,if_false,force_okF]
  apply complete_scan
  intro b hb
  interval_cases b <;> decide +kernel

theorem fore4 : strip false 8 ef fore 4 = true := by
  simp only [strip,Bool.false_eq_true,if_false,force_okF]
  apply complete_scan
  intro b hb
  interval_cases b <;> decide +kernel

theorem fore5 : strip false 8 ef fore 5 = true := by
  simp only [strip,Bool.false_eq_true,if_false,force_okF]
  apply complete_scan
  intro b hb
  interval_cases b <;> decide +kernel

theorem fore6 : strip false 8 ef fore 6 = true := by
  simp only [strip,Bool.false_eq_true,if_false,force_okF]
  apply complete_scan
  intro b hb
  interval_cases b <;> decide +kernel

theorem fore_ok : Covered false 8 8 ef fore := by
  refine ⟨efOK,?_⟩
  intro n hn
  interval_cases n
  · exact fore0
  · exact fore1
  · exact fore2
  · exact fore3
  · exact fore4
  · exact fore5
  · exact fore6

theorem erOK : ∀ d < 24, termsOk true 9 9 er d = true := by
  intro d hd
  rw [terms_f]
  interval_cases d <;> decide +kernel

theorem aft0 : strip true 9 er aft 0 = true := by
  simp only [strip,if_true,force_okF]
  apply complete_scan
  intro b hb
  apply complete_scan
  intro x hx
  interval_cases b <;> interval_cases x <;> decide +kernel

theorem aft1 : strip true 9 er aft 1 = true := by
  simp only [strip,if_true,force_okF]
  apply complete_scan
  intro b hb
  apply complete_scan
  intro x hx
  interval_cases b <;> interval_cases x <;> decide +kernel

theorem aft2 : strip true 9 er aft 2 = true := by
  simp only [strip,if_true,force_okF]
  apply complete_scan
  intro b hb
  apply complete_scan
  intro x hx
  interval_cases b <;> interval_cases x <;> decide +kernel

theorem aft3 : strip true 9 er aft 3 = true := by
  simp only [strip,if_true,force_okF]
  apply complete_scan
  intro b hb
  apply complete_scan
  intro x hx
  interval_cases b <;> interval_cases x <;> decide +kernel

theorem aft4 : strip true 9 er aft 4 = true := by
  simp only [strip,if_true,force_okF]
  apply complete_scan
  intro b hb
  apply complete_scan
  intro x hx
  interval_cases b <;> interval_cases x <;> decide +kernel

theorem aft5 : strip true 9 er aft 5 = true := by
  simp only [strip,if_true,force_okF]
  apply complete_scan
  intro b hb
  apply complete_scan
  intro x hx
  interval_cases b <;> interval_cases x <;> decide +kernel

theorem aft6 : strip true 9 er aft 6 = true := by
  simp only [strip,if_true,force_okF]
  apply complete_scan
  intro b hb
  apply complete_scan
  intro x hx
  interval_cases b <;> interval_cases x <;> decide +kernel

theorem aft_ok : Covered true 9 9 er aft := by
  refine ⟨erOK,?_⟩
  intro n hn
  interval_cases n
  · exact aft0
  · exact aft1
  · exact aft2
  · exact aft3
  · exact aft4
  · exact aft5
  · exact aft6

theorem law : Piece 8 8 (bookRow fore aft) :=
  covered_rule fore_ok aft_ok

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Book88

-- 2026-12-18, Kasimir. Check both halves of the 8/9 term.
-- Coefficients use the credited paired finite-difference and radix tables.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Book89
open Flow
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

scoredEdges ef 0 8 9
scoredEdges er 1 9 8

theorem efOK : ∀ d < 24, termsOk false 8 9 ef d = true := by
  intro d hd
  rw [terms_f]
  interval_cases d <;> decide +kernel

theorem fore0 : strip false 9 ef fore 0 = true := by
  simp only [strip,Bool.false_eq_true,if_false,force_okF]
  apply complete_scan
  intro b hb
  interval_cases b <;> decide +kernel

theorem fore1 : strip false 9 ef fore 1 = true := by
  simp only [strip,Bool.false_eq_true,if_false,force_okF]
  apply complete_scan
  intro b hb
  interval_cases b <;> decide +kernel

theorem fore2 : strip false 9 ef fore 2 = true := by
  simp only [strip,Bool.false_eq_true,if_false,force_okF]
  apply complete_scan
  intro b hb
  interval_cases b <;> decide +kernel

theorem fore3 : strip false 9 ef fore 3 = true := by
  simp only [strip,Bool.false_eq_true,if_false,force_okF]
  apply complete_scan
  intro b hb
  interval_cases b <;> decide +kernel

theorem fore4 : strip false 9 ef fore 4 = true := by
  simp only [strip,Bool.false_eq_true,if_false,force_okF]
  apply complete_scan
  intro b hb
  interval_cases b <;> decide +kernel

theorem fore5 : strip false 9 ef fore 5 = true := by
  simp only [strip,Bool.false_eq_true,if_false,force_okF]
  apply complete_scan
  intro b hb
  interval_cases b <;> decide +kernel

theorem fore6 : strip false 9 ef fore 6 = true := by
  simp only [strip,Bool.false_eq_true,if_false,force_okF]
  apply complete_scan
  intro b hb
  interval_cases b <;> decide +kernel

theorem fore_ok : Covered false 8 9 ef fore := by
  refine ⟨efOK,?_⟩
  intro n hn
  interval_cases n
  · exact fore0
  · exact fore1
  · exact fore2
  · exact fore3
  · exact fore4
  · exact fore5
  · exact fore6

theorem erOK : ∀ d < 24, termsOk true 9 8 er d = true := by
  intro d hd
  rw [terms_f]
  interval_cases d <;> decide +kernel

theorem aft0 : strip true 8 er aft 0 = true := by
  simp only [strip,if_true,force_okF]
  apply complete_scan
  intro b hb
  apply complete_scan
  intro x hx
  interval_cases b <;> interval_cases x <;> decide +kernel

theorem aft1 : strip true 8 er aft 1 = true := by
  simp only [strip,if_true,force_okF]
  apply complete_scan
  intro b hb
  apply complete_scan
  intro x hx
  interval_cases b <;> interval_cases x <;> decide +kernel

theorem aft2 : strip true 8 er aft 2 = true := by
  simp only [strip,if_true,force_okF]
  apply complete_scan
  intro b hb
  apply complete_scan
  intro x hx
  interval_cases b <;> interval_cases x <;> decide +kernel

theorem aft3 : strip true 8 er aft 3 = true := by
  simp only [strip,if_true,force_okF]
  apply complete_scan
  intro b hb
  apply complete_scan
  intro x hx
  interval_cases b <;> interval_cases x <;> decide +kernel

theorem aft4 : strip true 8 er aft 4 = true := by
  simp only [strip,if_true,force_okF]
  apply complete_scan
  intro b hb
  apply complete_scan
  intro x hx
  interval_cases b <;> interval_cases x <;> decide +kernel

theorem aft5 : strip true 8 er aft 5 = true := by
  simp only [strip,if_true,force_okF]
  apply complete_scan
  intro b hb
  apply complete_scan
  intro x hx
  interval_cases b <;> interval_cases x <;> decide +kernel

theorem aft6 : strip true 8 er aft 6 = true := by
  simp only [strip,if_true,force_okF]
  apply complete_scan
  intro b hb
  apply complete_scan
  intro x hx
  interval_cases b <;> interval_cases x <;> decide +kernel

theorem aft_ok : Covered true 9 8 er aft := by
  refine ⟨erOK,?_⟩
  intro n hn
  interval_cases n
  · exact aft0
  · exact aft1
  · exact aft2
  · exact aft3
  · exact aft4
  · exact aft5
  · exact aft6

theorem law : Piece 8 9 (bookRow fore aft) :=
  covered_rule fore_ok aft_ok

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Book89

-- 2026-12-18, Kasimir. Check both halves of the 9/9 term.
-- Coefficients use the credited paired finite-difference and radix tables.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Book99
open Flow
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

scoredEdges ef 0 9 9
scoredEdges er 1 8 8

theorem efOK : ∀ d < 24, termsOk false 9 9 ef d = true := by
  intro d hd
  rw [terms_f]
  interval_cases d <;> decide +kernel

theorem fore0 : strip false 9 ef fore 0 = true := by
  simp only [strip,Bool.false_eq_true,if_false,force_okF]
  apply complete_scan
  intro b hb
  interval_cases b <;> decide +kernel

theorem fore1 : strip false 9 ef fore 1 = true := by
  simp only [strip,Bool.false_eq_true,if_false,force_okF]
  apply complete_scan
  intro b hb
  interval_cases b <;> decide +kernel

theorem fore2 : strip false 9 ef fore 2 = true := by
  simp only [strip,Bool.false_eq_true,if_false,force_okF]
  apply complete_scan
  intro b hb
  interval_cases b <;> decide +kernel

theorem fore3 : strip false 9 ef fore 3 = true := by
  simp only [strip,Bool.false_eq_true,if_false,force_okF]
  apply complete_scan
  intro b hb
  interval_cases b <;> decide +kernel

theorem fore4 : strip false 9 ef fore 4 = true := by
  simp only [strip,Bool.false_eq_true,if_false,force_okF]
  apply complete_scan
  intro b hb
  interval_cases b <;> decide +kernel

theorem fore5 : strip false 9 ef fore 5 = true := by
  simp only [strip,Bool.false_eq_true,if_false,force_okF]
  apply complete_scan
  intro b hb
  interval_cases b <;> decide +kernel

theorem fore6 : strip false 9 ef fore 6 = true := by
  simp only [strip,Bool.false_eq_true,if_false,force_okF]
  apply complete_scan
  intro b hb
  interval_cases b <;> decide +kernel

theorem fore_ok : Covered false 9 9 ef fore := by
  refine ⟨efOK,?_⟩
  intro n hn
  interval_cases n
  · exact fore0
  · exact fore1
  · exact fore2
  · exact fore3
  · exact fore4
  · exact fore5
  · exact fore6

theorem erOK : ∀ d < 24, termsOk true 8 8 er d = true := by
  intro d hd
  rw [terms_f]
  interval_cases d <;> decide +kernel

theorem aft0 : strip true 8 er aft 0 = true := by
  simp only [strip,if_true,force_okF]
  apply complete_scan
  intro b hb
  apply complete_scan
  intro x hx
  interval_cases b <;> interval_cases x <;> decide +kernel

theorem aft1 : strip true 8 er aft 1 = true := by
  simp only [strip,if_true,force_okF]
  apply complete_scan
  intro b hb
  apply complete_scan
  intro x hx
  interval_cases b <;> interval_cases x <;> decide +kernel

theorem aft2 : strip true 8 er aft 2 = true := by
  simp only [strip,if_true,force_okF]
  apply complete_scan
  intro b hb
  apply complete_scan
  intro x hx
  interval_cases b <;> interval_cases x <;> decide +kernel

theorem aft3 : strip true 8 er aft 3 = true := by
  simp only [strip,if_true,force_okF]
  apply complete_scan
  intro b hb
  apply complete_scan
  intro x hx
  interval_cases b <;> interval_cases x <;> decide +kernel

theorem aft4 : strip true 8 er aft 4 = true := by
  simp only [strip,if_true,force_okF]
  apply complete_scan
  intro b hb
  apply complete_scan
  intro x hx
  interval_cases b <;> interval_cases x <;> decide +kernel

theorem aft5 : strip true 8 er aft 5 = true := by
  simp only [strip,if_true,force_okF]
  apply complete_scan
  intro b hb
  apply complete_scan
  intro x hx
  interval_cases b <;> interval_cases x <;> decide +kernel

theorem aft6 : strip true 8 er aft 6 = true := by
  simp only [strip,if_true,force_okF]
  apply complete_scan
  intro b hb
  apply complete_scan
  intro x hx
  interval_cases b <;> interval_cases x <;> decide +kernel

theorem aft_ok : Covered true 8 8 er aft := by
  refine ⟨erOK,?_⟩
  intro n hn
  interval_cases n
  · exact aft0
  · exact aft1
  · exact aft2
  · exact aft3
  · exact aft4
  · exact aft5
  · exact aft6

theorem law : Piece 9 9 (bookRow fore aft) :=
  covered_rule fore_ok aft_ok

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Book99
