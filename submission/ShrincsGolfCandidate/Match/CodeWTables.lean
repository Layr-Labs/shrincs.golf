import ShrincsGolfCandidate.Match.CodeWMeanTables
import ShrincsGolfCandidate.Match.CodeWPathAll
import ShrincsGolfCandidate.Match.CodeWPairAll
/-! # The coverage tables for the weighted middle code (`CodeWTables.lean`)

`tableFacts` is the weighted version of `S2795.tableFacts`. It holds for every choice of gate numbers (`CodeWGate.lean`), which no table imports. -/
namespace ShrincsGolfCandidate.CodeW
/-- Bounds of `CodeWSheet.lean` for means, pairs and paths. -/
structure TableFacts : Prop where
  mean : ∀ k < 3, ∀ q ≤ 64, MeanLe (Sheet.own k) q (Sheet.at2 Sheet.Mt k q / 2 ^ 200)
  far : ∀ k < 3, ∀ i < 3, MeanLe (Sheet.own k) ([80, 96, 128].getD i 0) (Sheet.at2 Sheet.Mf k i / 2 ^ 200)
  pair16 : ∀ q ≤ 28, PairLe 16 q (Sheet.at2 Sheet.Pu 0 q / 2 ^ 320)
  pair32 : ∀ q ≤ 28, PairLe 32 q (Sheet.at2 Sheet.Pu 1 q / 2 ^ 320)
  pair64 : ∀ q ≤ 28, PairLe 64 q (Sheet.at2 Sheet.Pu 2 q / 2 ^ 320)
  path16 : ∀ q ≤ 28, PathLe 16 q (Sheet.at2 Sheet.Hc 0 q / 2 ^ 140) (Sheet.at2 Sheet.Lc 0 q / 2 ^ 165)
  path32 : ∀ q ≤ 28, PathLe 32 q (Sheet.at2 Sheet.Hc 1 q / 2 ^ 140) (Sheet.at2 Sheet.Lc 1 q / 2 ^ 165)
  path64 : ∀ q ≤ 28, PathLe 64 q (Sheet.at2 Sheet.Hc 2 q / 2 ^ 140) (Sheet.at2 Sheet.Lc 2 q / 2 ^ 165)
/-- **All coverage tables.** -/
theorem tableFacts : TableFacts :=
  ⟨Mean.table_mean_proof, Mean.table_far_proof, PWK.table_pair_all.1, PWK.table_pair_all.2.1, PWK.table_pair_all.2.2, PWF.table_path_proof.1, PWF.table_path_proof.2.1, PWF.table_path_proof.2.2⟩
end ShrincsGolfCandidate.CodeW
