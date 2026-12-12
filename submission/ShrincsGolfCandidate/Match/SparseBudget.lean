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

/-- Digits of a word, or of no word. -/
def Dig (l : Nat) (ds : List Nat) : Prop := ∀ c, ds.getD c 0 ≤ htW l - 1

theorem pl_top (seed : BitVec 128) (t3 : Top) (p : HTPos) (ds : List Nat) : OnlyQueries Plain (signTopM seed t3 p ds) := by
  unfold signTopM Sparse.openM
  refine onlyQueries_bind (BudU.pl_seq (fun c => ?_) _ _) fun _ => onlyQueries_pure _ _
  unfold Sparse.resumeM
  split
  · exact BudU.pl_htChain _ _ _ _ _ _ _
  · exact BudU.pl_foldChain _ _ _ _ _ _ _ _

theorem cost_top (h : Hash) (seed : BitVec 128) (t3 : Top) (p : HTPos) {ds : List Nat} (_hd : Dig 3 ds) :
    compBlocks h (signTopM seed t3 p ds) ≤ opC := Sparse.cost_signTopM h seed t3 p ds

theorem cost_row7 (h : Hash) (seed : BitVec 128) (t3 : Top) (p : HTPos) (ds : List Nat) :
    compBlocks h (signTopM seed t3 p ds) ≤ (Next60.ws.getD 7 (0, 0, 0, 0)).1 ∧
    (Next60.ws.getD 7 (0, 0, 0, 0)).1 = 154 := by
  rw [Next60.Bud.n_op]
  exact ⟨Sparse.cost_signTopM h seed t3 p ds, rfl⟩

theorem only_fst {P : Query → Prop} {α β : Type} (oa : OracleComp HashSpec (α × β))
    (h : OnlyQueries P (Prod.fst <$> oa)) : OnlyQueries P oa := by
  rw [map_eq_bind_pure_comp] at h
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q k ih =>
    rw [bind_assoc] at h
    exact ⟨h.1, fun u => ih u (h.2 u)⟩

theorem V_sparse (S : SearchFn) (seed : BitVec 128) (z : ENNReal) (c : RCache) :
    V z (Sparse.treeM S seed) c = V z (htTreeS S seed 3 0 none []) c := by
  rw [← erase_sparse, V_map]

end ShrincsGolfCandidate.S2769.BudU60
