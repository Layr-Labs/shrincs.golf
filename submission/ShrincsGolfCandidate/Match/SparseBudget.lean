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
    V z (Sparse.treeM S seed) c = V z (htTreeS S seed 3 0) c := by
  rw [← erase_sparse, V_map]

open ShrincsGolfCandidate.S2795.Scheme (compBlocks_bind compBlocks_pure compBlocks_hQuery)
open ShrincsGolfCandidate.S2795.Budgets (V_of_compBlocks_le zSign one_le_zSign)
open ShrincsGolfCandidate.S2795.Budgets.SignV (qE)
open ShrincsGolfCandidate.S2769

/-- A cache hit reuses the selected parent and cannot introduce another search. -/
theorem hit_cost (U : WordFn) (h : Hash) (seed : BitVec 128) (p : HTPos) (l : Nat)
    (up : Node) (c : PrefixCache) (win : Selected)
    (hit : c.wins.lookup (l, htTree l p.nat) = some win) :
    compBlocks h (signTreeS U seed p l up c) ≤ Next60.sibC l := by
  simp only [signTreeS, hit, compBlocks_bind, compBlocks_pure, Nat.add_zero]
  have e : Next60.sibC l = BudU.sibC l := by
    unfold Next60.sibC BudU.sibC BudU.leafC
    cases l with
    | zero => rfl
    | succ l => cases l with
      | zero => rfl
      | succ l => cases l <;> rfl
  rw [e]
  exact BudU.cost_sib _ _ _ _ _ _

theorem hit_moment (U : WordFn) (seed : BitVec 128) (p : HTPos) (l : Nat) (hl : l < 3)
    (up : Node) (c : PrefixCache) (win : Selected)
    (hit : c.wins.lookup (l, htTree l p.nat) = some win) (ch : RCache) :
    V zSign (signTreeS U seed p l up c) ch ≤ qE (Next60.zT l) :=
  (V_of_compBlocks_le _ one_le_zSign _ _ (fun h => hit_cost U h seed p l up c win hit) ch).trans
    (Next60.Bud.sib_le l hl)

theorem hit_plain (U : WordFn) (seed : BitVec 128) (p : HTPos) (l : Nat)
    (up : Node) (c : PrefixCache) (win : Selected)
    (hit : c.wins.lookup (l, htTree l p.nat) = some win) :
    OnlyQueries Plain (signTreeS U seed p l up c) := by
  simp only [signTreeS, hit]
  exact onlyQueries_bind (BudU.pl_coefs _ _ _ _) fun _ =>
    onlyQueries_bind (BudU.pl_leaf _ _ _ _ _) fun _ => onlyQueries_pure _ _

/-- Includes a second read of the accepted offer, in both implementations. -/
def WordCap (U : WordFn) : Prop :=
  ∀ (h : Hash) (c : Ctx) (A : Judge) (t : Tr) (k : Nat) (w : Nat → Nat),
    Bud.One c → Weigh h c w → 0 < t.cap →
    compBlocks h (U c A t k) ≤ t.cap + t.lazyHard w k + 1

theorem ask_cap : WordCap (askU fullU) := by
  intro h c A t k w hc hw _
  have bound := full_bound h c w hc hw A k t
  rw [askU, compBlocks_bind]
  cases evalWithAnswerFn h (fullU c A t k) <;>
    simp only [compBlocks_bind, compBlocks_hQuery, hc _ _ _ _ _, compBlocks_pure] <;> omega

theorem again_cap {U : WordFn} (hu : BudU.ProgU U) : WordCap (againU U) := by
  intro h c A t k w hc hw ht
  have bound := hu.cap h c A t k w hc hw ht
  rw [againU, compBlocks_bind]
  cases evalWithAnswerFn h (U c A t k) <;>
    simp only [compBlocks_bind, compBlocks_hQuery, hc _ _ _ _ _, compBlocks_pure] <;> omega

theorem ht_caps : ∀ l < 3, 0 < (htShape l).cap ∧ (htShape l).cap = Next60.mT l := by decide +kernel
theorem fts_caps : ∀ s < 3, 0 < (ftsShape (4+s)).cap ∧ (ftsShape (4+s)).cap = Next60.mF := by decide +kernel

theorem ht_row {U : WordFn} (hu : WordCap U) (h : Hash) (seed : BitVec 128)
    {l : Nat} (hl : l < 3) (tree lf tr parent cr : Nat) :
    compBlocks h (htTreeU U seed l tree lf tr parent cr) ≤
      Next60.tree l + Next60.HB l + Next60.mT l + 1 := by
  rw [htTreeU, compBlocks_bind, BudU.cost_leaves h seed (by omega), compBlocks_bind, compBlocks_pure]
  refine (Nat.add_le_add_left (Nat.add_le_add_right
    (hu h _ _ _ _ (fun _ => 1) (Bud.one_up (one_ht _ _ _) _ _ _ _)
      (weigh_ht h l tree (evalWithAnswerFn h (htLeavesM seed l tree (some lf))).1) (ht_caps l hl).1) 0) _).trans ?_
  rw [(ht_caps l hl).2, Next60.hard_values.1 l hl]
  omega

theorem fts_row {U : WordFn} (hu : WordCap U) (h : Hash) (seed : BitVec 128)
    (gd : GoodDigest) (sib : Node) :
    compBlocks h (ftsOfferU U seed gd sib) ≤
      Next60.FS (2 ^ gd.pos.uLog) + 1 + Next60.FB gd.pos.sh + Next60.mF + 1 := by
  have hs := BudU.sh_lt gd.pos
  rw [ftsOfferU, compBlocks_bind, BudU.cost_allRounds, BudU.fts_nums _ hs, compBlocks_bind, compBlocks_pure]
  refine (Nat.add_le_add_left (Nat.add_le_add_right
    (hu h _ _ _ _ ftsWeight (Bud.one_up (one_fts _ _ _) _ _ _ _)
      (weigh_fts h gd.pos.nat (evalWithAnswerFn h (ftsRoundsM seed gd ROUNDS [])).1 (gd.ch.digits 0) (BudU.dig_le gd.ch (by decide : 0 < 15))) (fts_caps _ hs).1) 0) _).trans ?_
  simp only [HTPos.uLog, (fts_caps _ hs).2]
  have e : 4 + gd.pos.sh + 2 = 6 + gd.pos.sh := by omega
  rw [e, Next60.hard_values.2.2 _ hs]
  omega

end ShrincsGolfCandidate.S2769.BudU60
