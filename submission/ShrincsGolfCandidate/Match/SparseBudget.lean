-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.UnsentProgCost
import ShrincsGolfCandidate.Match.BudGen
import ShrincsGolfCandidate.Match.UnsentBudCost
import ShrincsGolfCandidate.Match.UnsentBud60Sheet

/-! # The cache adds no search calls or cost to the initial tree. -/

namespace ShrincsGolfCandidate.S2769.BudU60

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
open ShrincsGolfCandidate.S2795.Budgets (OnlyQueries onlyQueries_pure onlyQueries_bind V V_map RCache)
open ShrincsGolfCandidate.S2769.BudU (Plain opC)

theorem only_fst {P : Query → Prop} {α β : Type} (oa : OracleComp HashSpec (α × β))
    (h : OnlyQueries P (Prod.fst <$> oa)) : OnlyQueries P oa := by
  rw [map_eq_bind_pure_comp] at h
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q k ih =>
    rw [bind_assoc] at h
    exact ⟨h.1, fun u => ih u (h.2 u)⟩

theorem V_sparse (S : SearchFn) (seed : BitVec 128) (z : ENNReal) (c : RCache) :
    V z (Sparse.treeM S seed) c = V z (htTreeS S seed 3 0) c := by
  rw [← erase_sparse, V_map]

open ShrincsGolfCandidate.S2795.Scheme (compBlocks_bind compBlocks_pure compBlocks_hQuery)
open ShrincsGolfCandidate.S2795.Budgets (V_of_compBlocks_le zSign one_le_zSign)
open ShrincsGolfCandidate.S2795.Budgets.SignV (qE)
open ShrincsGolfCandidate.S2769

/-- A cache hit reuses the selected parent and cannot introduce another search. -/
theorem hit_cost (U : WordFn) (h : Hash) (seed : BitVec 128) (p : HTPos) (l : Nat) (hl : l < 3)
    (up : Node) (c : PrefixCache) (win : Selected)
    (hit : c.wins.lookup (l, htTree l p.nat) = some win) :
    compBlocks h (signTreeS U seed p l up c) ≤ Next60.sibC l := by
  simp only [signTreeS, hit, compBlocks_bind, compBlocks_pure, Nat.add_zero]
  have e : Next60.sibC l = BudU.sibC l := by
    unfold Next60.sibC BudU.sibC BudU.leafC
    rw [leafBlocks_eq l (by omega)]
    interval_cases l <;> rfl
  rw [e]
  exact BudU.cost_sib _ _ _ _ _ _

theorem hit_moment (U : WordFn) (seed : BitVec 128) (p : HTPos) (l : Nat) (hl : l < 3)
    (up : Node) (c : PrefixCache) (win : Selected)
    (hit : c.wins.lookup (l, htTree l p.nat) = some win) (ch : RCache) :
    V zSign (signTreeS U seed p l up c) ch ≤ qE (Next60.zT l) :=
  (V_of_compBlocks_le _ one_le_zSign _ _ (fun h => hit_cost U h seed p l hl up c win hit) ch).trans
    (Next60.Bud.sib_le l hl)

theorem hit_plain (U : WordFn) (seed : BitVec 128) (p : HTPos) (l : Nat)
    (up : Node) (c : PrefixCache) (win : Selected)
    (hit : c.wins.lookup (l, htTree l p.nat) = some win) :
    OnlyQueries Plain (signTreeS U seed p l up c) := by
  simp only [signTreeS, hit]
  exact onlyQueries_bind (BudU.pl_coefs _ _ _) fun _ =>
    onlyQueries_bind (BudU.pl_leaf _ _ _ _ _) fun _ => onlyQueries_pure _ _

/-- Includes a second read of the accepted offer, in both implementations. -/
def WordCap (U : WordFn) : Prop :=
  ∀ (h : Hash) (c : Ctx) (A : Judge) (t : Tr) (k : Nat) (w : Nat → Nat),
    Bud.One c → Weigh h c w → 0 < t.cap →
    compBlocks h (U c A t k) ≤ t.cap + t.lazyHard w k + 1

theorem again_cap {U : WordFn} (hu : BudU.ProgU U) : WordCap (againU U) := by
  intro h c A t k w hc hw ht
  have bound := hu.cap h c A t k w hc hw ht
  rw [againU, compBlocks_bind]
  cases evalWithAnswerFn h (U c A t k) <;>
    simp only [compBlocks_bind, compBlocks_hQuery, hc _ _ _ _ _, compBlocks_pure] <;> omega

theorem ht_caps : ∀ l < 3, 0 < (htShape l).cap ∧ (htShape l).cap = Next60.mT l := by decide +kernel
theorem fts_caps : ∀ s < 3, 0 < (ftsShape (4+s)).cap ∧ (ftsShape (4+s)).cap = Next60.mF := by decide +kernel

end ShrincsGolfCandidate.S2769.BudU60
