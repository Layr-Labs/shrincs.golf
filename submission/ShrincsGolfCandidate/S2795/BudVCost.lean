-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.Counts
import ShrincsGolfCandidate.S2795.BudVNum

/-! # Signing moment: compressions of the parts of a signature (`BudVCost.lean`) -/

namespace ShrincsGolfCandidate.S2795.Budgets.SignV

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Scheme.Counts
open ShrincsGolfCandidate.S2795.Budgets
open scoped BigOperators

/-! ### Hypertree -/

/-- One leaf. -/
def leafC (l : Nat) : Nat := htL l * (htW l - 1) + 6

theorem cost_leaf (h : Hash) (l tree lf : Nat) (co ds : List Nat) (hd : ∀ c, ds.getD c 0 ≤ htW l - 1) :
    compBlocks h (htLeafM l tree lf co ds) = leafC l := by
  rw [htLeafM, compBlocks_bind, compBlocks_bind, compBlocks_pure, compBlocks_hQuery, blocks_wireWotsLeaf, compBlocks_seqM,
    Finset.sum_congr rfl (g := fun _ => htW l - 1), Finset.sum_const, Finset.card_range, smul_eq_mul, leafC]
  intro c _
  simp only [compBlocks_bind, cost_htChain, compBlocks_pure]
  have := hd (0 + c); omega

theorem grp_sum {l lf g C : Nat} (hlf : lf < htN l) :
    (∑ j ∈ Finset.range (grpLeaves l g), if lf = 4 * g + j then 0 else C) + (if lf / 4 = g then C else 0) = grpLeaves l g * C := by
  have e : (if lf / 4 = g then C else 0) = ∑ j ∈ Finset.range (grpLeaves l g), if lf = 4 * g + j then C else 0 := by
    by_cases hg : lf / 4 = g
    · rw [if_pos hg, Finset.sum_eq_single (lf % 4), if_pos (by omega)]
      · intro b _ hb; rw [if_neg (by omega)]
      · intro h; rw [Finset.mem_range, grpLeaves] at h; omega
    · rw [if_neg hg, Finset.sum_eq_zero]
      intro j hj; rw [Finset.mem_range, grpLeaves] at hj; rw [if_neg (by omega)]
  rw [e, ← Finset.sum_add_distrib, Finset.sum_congr rfl (g := fun _ => C) fun j _ => by split_ifs <;> omega, Finset.sum_const, Finset.card_range,
    smul_eq_mul]

theorem cost_leaves (h : Hash) (seed : BitVec 128) (l tree : Nat) (p : Pre) (ds : List Nat) (hp : p.lf < htN l)
    (hd : ∀ c, ds.getD c 0 ≤ htW l - 1) :
    compBlocks h (htLeavesM seed l tree (some p) ds) + (grpCalls l (p.lf / 4) + leafC l) =
      ∑ g ∈ Finset.range (nGrps l), (grpCalls l g + grpLeaves l g * leafC l) := by
  have e : grpCalls l (p.lf / 4) + leafC l = ∑ g ∈ Finset.range (nGrps l), if p.lf / 4 = g then grpCalls l g + leafC l else 0 := by
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (by unfold nGrps; omega))]
  rw [htLeavesM, compBlocks_bind, compBlocks_pure, compBlocks_seqM, Nat.add_zero, e, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Nat.zero_add, ← grp_sum (g := g) (C := leafC l) hp]
  have e2 : ∀ co, compBlocks h (seqM (fun j => if p.lf = 4 * g + j then pure (p.nd, []) else htLeafM l tree (4 * g + j) co ds) (grpLeaves l g) 0) =
      ∑ j ∈ Finset.range (grpLeaves l g), if p.lf = 4 * g + j then 0 else leafC l := by
    intro co
    rw [compBlocks_seqM]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.zero_add]
    split_ifs
    · rfl
    · exact cost_leaf h l tree _ co ds hd
  dsimp only
  by_cases hg : p.lf / 4 = g
  · rw [if_pos hg, if_pos hg, if_pos hg, compBlocks_bind, compBlocks_pure, e2]; omega
  · rw [if_neg hg, if_neg hg, if_neg hg, compBlocks_bind, cost_coefs, e2]; omega

/-! ### Few-time layer -/

theorem sh_lt (p : HTPos) : p.sh < 3 := by unfold HTPos.sh shallow; split_ifs <;> omega

/-! ### Tags -/

/-- Only circuit and key-derivation calls. -/
abbrev Low (q : Query) : Prop := queryTag q < 2

end ShrincsGolfCandidate.S2795.Budgets.SignV
