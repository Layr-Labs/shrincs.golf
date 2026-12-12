import ShrincsGolfCandidate.Match.CodeWSheetSplit
import ShrincsGolfCandidate.Match.CodeWPairAll
import ShrincsGolfCandidate.Match.CodeWSplitThy
/-! # Combined `B-FRAC` + (`S_mod` + `CS_sE_beta0` + `O13_min3`) split certificate (`table_split_all`). -/
set_option maxRecDepth 1000000
namespace PWK
open ShrincsGolfCandidate.CodeW

private theorem pu0_eq : ∀ q ≤ 12, Sheet.at2 SheetSplit.Pu 0 q = Sheet.at2 Sheet.Pu 0 q := by decide
private theorem pu1_eq : ∀ q ≤ 12, Sheet.at2 SheetSplit.Pu 1 q = Sheet.at2 Sheet.Pu 1 q := by decide
private theorem pu2_eq : ∀ q ≤ 28, Sheet.at2 SheetSplit.Pu 2 q = Sheet.at2 Sheet.Pu 2 q := by decide

private theorem sum_ok_0 : ∀ q ≤ 28, 13 ≤ q →
    PWSM.smodB 0 q + PWO13.o13B 0 q + PWCS.cs1B 0 q ≤ Sheet.at2 SheetSplit.Pu 0 q := by decide
private theorem sum_ok_1 : ∀ q ≤ 28, 13 ≤ q →
    PWSM.smodB 1 q + PWO13.o13B 1 q + PWCS.cs1B 1 q ≤ Sheet.at2 SheetSplit.Pu 1 q := by decide

theorem table_split_all :
    (∀ q ≤ 28, SplitLe 16 q (Sheet.at2 SheetSplit.Hc 0 q / 2 ^ 140) (Sheet.at2 SheetSplit.Lc 0 q / 2 ^ 165) (Sheet.at2 SheetSplit.Pu 0 q / 2 ^ 320)) ∧
    (∀ q ≤ 28, SplitLe 32 q (Sheet.at2 SheetSplit.Hc 1 q / 2 ^ 140) (Sheet.at2 SheetSplit.Lc 1 q / 2 ^ 165) (Sheet.at2 SheetSplit.Pu 1 q / 2 ^ 320)) ∧
    (∀ q ≤ 28, SplitLe 64 q (Sheet.at2 SheetSplit.Hc 2 q / 2 ^ 140) (Sheet.at2 SheetSplit.Lc 2 q / 2 ^ 165) (Sheet.at2 SheetSplit.Pu 2 q / 2 ^ 320)) := by
  have hPair := table_pair_all
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · rcases Nat.lt_or_ge q 13 with h13 | h13
    · rw [pu0_eq q (by omega)]
      rcases Nat.lt_or_ge q 2 with h2 | h2
      · exact SplitLe.of_path_pair (PWF.all01 q (by omega)).1 (hPair.1 q hq)
      · exact (PWF.all28_frac q h2 hq).1.to_split_of_pair (hPair.1 q hq)
    · refine PWP.splitLe_of_cs_o13_smod (k := 0) (by decide) h13 hq PWF.c16
        (PWF.all28_frac q (by omega) hq).1 ?_
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact_mod_cast sum_ok_0 q hq h13
  · rcases Nat.lt_or_ge q 13 with h13 | h13
    · rw [pu1_eq q (by omega)]
      rcases Nat.lt_or_ge q 2 with h2 | h2
      · exact SplitLe.of_path_pair (PWF.all01 q (by omega)).2.1 (hPair.2.1 q hq)
      · exact (PWF.all28_frac q h2 hq).2.1.to_split_of_pair (hPair.2.1 q hq)
    · refine PWP.splitLe_of_cs_o13_smod (k := 1) (by decide) h13 hq PWF.c32
        (PWF.all28_frac q (by omega) hq).2.1 ?_
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact_mod_cast sum_ok_1 q hq h13
  · rw [pu2_eq q hq]
    rcases Nat.lt_or_ge q 2 with h | h
    · exact SplitLe.of_path_pair (PWF.all01 q (by omega)).2.2 (hPair.2.2 q hq)
    · exact (PWF.all28_frac q h hq).2.2.to_split_of_pair (hPair.2.2 q hq)

end PWK
