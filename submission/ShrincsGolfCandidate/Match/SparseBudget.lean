import ShrincsGolfCandidate.Match.UnsentProgCost
import ShrincsGolfCandidate.Match.BudGen
import ShrincsGolfCandidate.Match.UnsentBudCost
import ShrincsGolfCandidate.Match.UnsentBud60Sheet
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.BudU60
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
open ShrincsGolfCandidate.S2795.Budgets (OnlyQueries onlyQueries_pure onlyQueries_bind V V_map RCache)
open ShrincsGolfCandidate.S2769.BudU (Plain opC)
def Dig (l : Nat) (ds : List Nat) : Prop := ∀ c, ds.getD c 0 ≤ htW l - 1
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
