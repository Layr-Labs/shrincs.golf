import ShrincsGolfCandidate.Match.CodeWMeanTables
import ShrincsGolfCandidate.Match.CodeWSplitAll
/-! # The coverage tables for the weighted middle code (`CodeWTables.lean`)

`tableFacts` is the weighted version of `S2795.tableFacts`. It holds for every choice of gate numbers (`CodeWGate.lean`), which no table imports.
Paths and pairs are bounded jointly by the fractional split (`SplitLe`) at the tables of `CodeWSheetSplit.lean` (`PWK.table_split_all`). -/
namespace ShrincsGolfCandidate.CodeW
/-- Bounds of `CodeWSheet.lean` for means, and of `CodeWSheetSplit.lean` for the joint path/pair split. -/
structure TableFacts : Prop where
  mean : ∀ k < 3, ∀ q ≤ 64, MeanLe (Sheet.own k) q (Sheet.at2 Sheet.Mt k q / 2 ^ 200)
  far : ∀ k < 3, ∀ i < 3, MeanLe (Sheet.own k) ([80, 96, 128].getD i 0) (Sheet.at2 Sheet.Mf k i / 2 ^ 200)
  split16 : ∀ q ≤ 28, SplitLe 16 q (Sheet.at2 SheetSplit.Hc 0 q / 2 ^ 140) (Sheet.at2 SheetSplit.Lc 0 q / 2 ^ 165) (Sheet.at2 SheetSplit.Pu 0 q / 2 ^ 320)
  split32 : ∀ q ≤ 28, SplitLe 32 q (Sheet.at2 SheetSplit.Hc 1 q / 2 ^ 140) (Sheet.at2 SheetSplit.Lc 1 q / 2 ^ 165) (Sheet.at2 SheetSplit.Pu 1 q / 2 ^ 320)
  split64 : ∀ q ≤ 28, SplitLe 64 q (Sheet.at2 SheetSplit.Hc 2 q / 2 ^ 140) (Sheet.at2 SheetSplit.Lc 2 q / 2 ^ 165) (Sheet.at2 SheetSplit.Pu 2 q / 2 ^ 320)
/-- **All coverage tables.** -/
theorem tableFacts : TableFacts :=
  ⟨Mean.table_mean_proof, Mean.table_far_proof, PWK.table_split_all.1, PWK.table_split_all.2.1, PWK.table_split_all.2.2⟩
end ShrincsGolfCandidate.CodeW
