import ShrincsGolfCandidate.Match.BudCount
import ShrincsGolfCandidate.Match.SignerRand

/-!
# Hard cap of the matched search (`BudHard.lean`)

`cost_search`: both phases together make at most `Tr.hard` calls, for every oracle. This is the `C` of `SearchAll.total_moment`.
-/

namespace ShrincsGolfCandidate.S2769.Bud

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM compBlocks compBlocks_pure compBlocks_hQuery compBlocks_bind compBlocks_seqM eval_seqM)
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Budgets (OnlyQueries onlyQueries_pure onlyQueries_hQuery onlyQueries_bind onlyQueries_mono)
open scoped BigOperators ENNReal

/-! ### Hard cap of the search -/

/-- Every call of the context is one block. -/
def One (c : Ctx) : Prop := ∀ k i n a b, (c.ask k i n a b).blocks = 1

/-- **Hard cap**: both phases together, for every oracle. -/
theorem cost_search (h : Hash) {c : Ctx} (hc : One c) (t : Tr) (k : Nat) : compBlocks h (searchM c t k) ≤ t.hard := Signer.blocks_search2_le c hc h t k

theorem one_ht (l tree : Nat) (nds : List Node) : One (htCtx l tree nds) := fun _ _ _ _ _ => blocks_HN _ _ _ _ _ _ _
theorem one_fts (pos : Nat) (tops : List (Node × Node)) : One (ftsCtx pos tops) := fun k i n a b => by
  unfold ftsCtx; dsimp only; split_ifs
  · exact blocks_rootN _ _ _ _ _
  · exact blocks_wireBgsMerkle _ _ _ _ _

/-- Hard caps of 2,759: a tree of layer 0, any few-time top (`Next60.HB 0`, `Next60.HB 3`). -/
theorem hard_caps : (htShape 0).hard ≤ 123384 ∧ ∀ s < 3, (ftsShape (4 + s)).hard ≤ 74680 := by decide +kernel
/-- The hard caps that `NumParam.HC` assumes are too small: the second phase doubles them. -/
theorem hard_vals : (htShape 0).hard = 123384 ∧ (htShape 1).hard = 152420 ∧ (htShape 2).hard = 123636 ∧ (htShape 3).hard = 101364 ∧ (ftsShape 6).hard = 74680 := by
  decide +kernel

end ShrincsGolfCandidate.S2769.Bud
