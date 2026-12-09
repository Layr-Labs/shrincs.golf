import ShrincsGolfCandidate.Match.SkelScheme
import ShrincsGolfCandidate.S2795.Counts
import ShrincsGolfCandidate.S2795.Infra
import ShrincsGolfCandidate.Match.NumSheet

/-!
# Compressions of verify (`BudCount.lean`)

From `S2795/Counts.lean`. `compBlocks_verifyIdeal_le`: at most 2,271 for every oracle and every input.
-/

namespace ShrincsGolfCandidate.S2769.Bud

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM compBlocks compBlocks_pure compBlocks_hQuery compBlocks_bind compBlocks_seqM eval_seqM)
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Budgets (OnlyQueries onlyQueries_pure onlyQueries_hQuery onlyQueries_bind onlyQueries_mono)
open scoped BigOperators ENNReal

export ShrincsGolfCandidate.S2795.Scheme.Counts (cntRow cntRow_eq totRow totRow_eq unrankHalf_spec splitFind_spec sum_getD)
open ShrincsGolfCandidate.S2795 (cntW splitFind unrankHalf words words_spec words_length)

/-! ### Parts -/

theorem totRow_all : ∀ l < 4, N_HTX l = totRow (htW l) (htV l) (htLeft l) (htRight l) := by decide +kernel

/-- Length and digit sum of word number `r`. -/
theorem unrankWots_sum {l r : Nat} (hl : l < 4) (hr : r < N_HTX l) : (unrankWots l r).length = htL l ∧ (unrankWots l r).sum = htV l := by
  have hh : htLeft l + htRight l = htL l := by unfold htLeft htRight; omega
  rw [totRow_all l hl, totRow_eq (by interval_cases l <;> decide)] at hr
  have h1 := splitFind_spec (htW l) (htLeft l) (htRight l) (htV l) (htV l) 0 r (by omega) (by simpa only [Nat.zero_add] using hr)
  simp only [unrankWots]
  generalize splitFind (htW l) (htLeft l) (htRight l) (htV l) (htV l) 0 r = x at h1 ⊢
  have hR : 0 < cntW (htW l) (htRight l) (htV l - x.1) := Nat.pos_of_ne_zero fun h0 => by rw [h0] at h1; simp at h1
  have a := unrankHalf_spec (htW l) (htLeft l) x.1 _ ((Nat.div_lt_iff_lt_mul hR).2 h1.2)
  have b := unrankHalf_spec (htW l) (htRight l) (htV l - x.1) _ (Nat.mod_lt x.2 hR)
  rw [List.length_append, List.sum_append, a.1, a.2, b.1, b.2]
  omega

theorem cost_htChain (h : Hash) (l tree lf ch : Nat) : ∀ n st nd, compBlocks h (htChainM l tree lf ch st n nd) = n
  | 0, _, _ => rfl
  | n + 1, st, nd => by
    rw [htChainM, compBlocks_bind, compBlocks_hQuery, blocks_wireF, cost_htChain h l tree lf ch n]; omega

theorem foldA_add (l : Nat) : Fold.foldA l + 3 = htL l := by unfold Fold.foldA Fold.foldK htL; split <;> omega

theorem blocks_wireFold (l tree lf c st : Nat) (x : Node) (t : Node × Node) : (Scheme.Fold.wireFold l tree lf c st x t).blocks = 1 := mkQuery_blocks 1 (by decide) _
theorem blocks_wireFoldLeaf (l tree lf : Nat) (es : List Node) : (Scheme.Fold.wireFoldLeaf l tree lf es).blocks = 1 := mkQuery_blocks 1 (by decide) _

theorem cost_foldChain (h : Hash) (l tree lf ch : Nat) (es : List Node) : ∀ n st nd, compBlocks h (Scheme.Fold.foldChainM l tree lf ch es st n nd) = n
  | 0, _, _ => rfl
  | n + 1, st, nd => by
    rw [Scheme.Fold.foldChainM, compBlocks_bind, compBlocks_hQuery, blocks_wireFold, cost_foldChain h l tree lf ch es n]; omega

theorem cost_ftsChain (h : Hash) (pos r ow d idx : Nat) : ∀ n st nd, compBlocks h (ftsChainM pos r ow d idx st n nd) = n
  | 0, _, _ => rfl
  | n + 1, st, nd => by
    rw [ftsChainM, compBlocks_bind, compBlocks_hQuery, blocks_wireBgsGuard, cost_ftsChain h pos r ow d idx n]; omega

theorem cost_coefs (h : Hash) (seed : BitVec 128) (l tree g : Nat) : compBlocks h (coefsM seed l tree g) = grpCalls l g := by
  rw [coefsM, compBlocks_bind, compBlocks_pure, compBlocks_seqM, Finset.sum_congr rfl fun j _ => by
    rw [compBlocks_hQuery, blocks_wirePrfHt], Finset.sum_const, Finset.card_range, smul_eq_mul]
  omega

/-- A leaf, for digits of the right size. -/
theorem cost_htLeafD (h : Hash) (l tree lf : Nat) (coefs ds : List Nat) (hd : ∀ c, ds.getD c 0 ≤ htW l - 1) :
    compBlocks h (htLeafM l tree lf coefs ds) = htL l * (htW l - 1) + 1 := by
  have e : ∀ c, htW l - 1 - ds.getD c 0 + ds.getD c 0 = htW l - 1 := fun c => Nat.sub_add_cancel (hd c)
  simp only [htLeafM, compBlocks_bind, compBlocks_pure, compBlocks_hQuery, blocks_wireFoldLeaf, compBlocks_seqM, cost_htChain, cost_foldChain, Nat.add_zero, e, Finset.sum_const,
    Finset.card_range, smul_eq_mul]
  rw [← foldA_add l, Nat.add_mul]; omega

theorem cost_htLeaf (h : Hash) (l tree lf : Nat) (coefs : List Nat) :
    compBlocks h (htLeafM l tree lf coefs []) = htL l * (htW l - 1) + 1 := cost_htLeafD h l tree lf coefs [] (by simp)

theorem cost_htLeaves (h : Hash) (seed : BitVec 128) (l tree : Nat) : compBlocks h (htLeavesM seed l tree none []) =
    ∑ g ∈ Finset.range (nGrps l), (grpCalls l g + grpLeaves l g * (htL l * (htW l - 1) + 1)) := by
  rw [htLeavesM, compBlocks_bind, compBlocks_pure, compBlocks_seqM, Nat.add_zero]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Nat.zero_add, compBlocks_bind, cost_coefs, compBlocks_seqM, Finset.sum_congr rfl fun j _ => cost_htLeaf h l tree _ _,
    Finset.sum_const, Finset.card_range, smul_eq_mul]

theorem keygen_leaves : ∑ g ∈ Finset.range (nGrps 3), (grpCalls 3 g + grpLeaves 3 g * (htL 3 * (htW 3 - 1) + 1)) = KEYGEN_LEAVES := by
  decide +kernel

theorem cost_ftsNode (h : Hash) (pos r ow d idx : Nat) (a b : Node) : compBlocks h (ftsNodeM pos r ow d idx a b) = 1 := by
  rw [ftsNodeM, compBlocks_bind, compBlocks_pure, compBlocks_hQuery, blocks_wireBgsNode]

theorem cost_ftsClimb (h : Hash) (pos r ow : Nat) (ds : List Nat) (eds : Nat → Node) : ∀ n idx cur,
    compBlocks h (ftsVerifyClimbM pos r ow ds eds n idx cur) =
      (∑ d ∈ Finset.range n, (cap r d + ds.getD d 0)) + (n - 1)
  | 0, _, _ => by rw [ftsVerifyClimbM, compBlocks_pure, Finset.sum_range_zero]
  | d + 1, idx, cur => by
    rw [ftsVerifyClimbM, Finset.sum_range_succ]
    simp only [compBlocks_bind, cost_ftsChain]
    by_cases c : d = 0
    · subst c
      rw [if_pos rfl, compBlocks_pure, Finset.sum_range_zero]; omega
    · rw [if_neg c, compBlocks_bind, cost_ftsNode, cost_ftsClimb h pos r ow ds eds d]
      omega

theorem digits_mem (c : Choice) {r : Nat} (hr : r < 15) : c.digits r ∈ words r := by
  rw [Choice.digits, dif_pos hr, digitsOf]
  have : (c.wd ⟨r, hr⟩).val < (words r).length := (c.wd ⟨r, hr⟩).isLt.trans_eq (words_length r hr).symm
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this, Option.getD_some]
  exact List.getElem_mem this

/-- Cost of round `r`. -/
def rdCost (r : Nat) : Nat :=
  (∑ d ∈ Finset.range (roundL r), cap r d) + roundE r + (roundL r - 1) + if r = 14 then 0 else 1

theorem caps_length : ∀ r < 15, (caps r).length = roundL r + if r = 14 then 1 else 0 := by decide

theorem cost_ftsRounds (h : Hash) (gd : GoodDigest) (p : ParsedSig) : ∀ n t, n ≤ 15 →
    compBlocks h (ftsVerifyRoundsM gd p n t) = ∑ r ∈ Finset.range n, rdCost r
  | 0, _, _ => rfl
  | r + 1, t, hn => by
    have hw := words_spec r (by omega) _ (digits_mem gd.ch (r := r) (by omega))
    have hs := sum_getD _ _ (hw.1.trans (caps_length r (by omega)))
    rw [hw.2.1] at hs
    rw [ftsVerifyRoundsM, Finset.sum_range_succ]
    rw [rdCost]
    by_cases c : r = 14
    · subst c
      rw [if_pos rfl, Finset.sum_range_succ] at hs
      simp only [if_true, compBlocks_bind, cost_ftsChain, cost_ftsClimb]
      rw [cost_ftsRounds h gd p 14 _ (by omega), Finset.sum_add_distrib]
      change _ + (gd.ch.digits 14).getD 2 0 = _ at hs
      omega
    · rw [if_neg c, Nat.add_zero] at hs
      simp only [if_neg c, compBlocks_bind, compBlocks_pure, compBlocks_hQuery, blocks_wireBgsMerge, cost_ftsClimb]
      rw [cost_ftsRounds h gd p r _ (by omega), Finset.sum_add_distrib, hs]
      omega

theorem rounds_total : ∑ r ∈ Finset.range 15, rdCost r = 528 := by decide +kernel

theorem decodeHWots_sum {l : Nat} (hl : l < 4) {a : BitVec 256} {ds : List Nat} {c : Nat} (e : decodeHWots l a = some (ds, c)) :
    ds.length = htL l ∧ ds.sum = htV l := by
  simp only [decodeHWots] at e
  split_ifs at e
  have e1 : unrankWots l (hWotsX a % N_HTX l) = ds := congrArg Prod.fst (Option.some.inj e)
  rw [← e1]
  exact unrankWots_sum hl (Nat.mod_lt _ (by interval_cases l <;> decide))

theorem climb_cost (h : Hash) {ask : Nat → Nat → Node → Node → Query} (ha : ∀ k i a b, (ask k i a b).blocks = 1) (sib : Nat → Node → Node) :
    ∀ n k idx cur, compBlocks h (climbM ask sib n k idx cur) = n
  | 0, _, _, _ => rfl
  | n + 1, k, idx, cur => by
    rw [climbM]
    simp only [compBlocks_bind, compBlocks_hQuery, ha, climb_cost h ha sib n]
    omega

theorem blocks_HN (l tree i k n : Nat) (a b : Node) : (wireHN l tree i k n a b).blocks = 1 := mkQuery_blocks 1 (by decide) _
theorem blocks_rootN (pos ow n : Nat) (a b : Node) : (wireRootN pos ow n a b).blocks = 1 := mkQuery_blocks 1 (by decide) _

theorem cost_ftsVerify (h : Hash) (gd : GoodDigest) (p : ParsedSig) : compBlocks h (ftsVerifyM gd p) = 532 + gd.pos.sh := by
  rw [ftsVerifyM]
  simp only [compBlocks_bind, compBlocks_pure, compBlocks_hQuery, blocks_rootN, climb_cost h (fun k i a b => blocks_wireBgsMerkle _ k i a b)]
  rw [cost_ftsRounds h gd p 15 _ le_rfl, rounds_total, HTPos.uLog]
  omega

/-- Cost of layer `l`, plus 1 for a shallow leaf. -/
def lyCost (l : Nat) : Nat := htV l + htHeight l + 1

theorem cost_layer (h : Hash) (p : HTPos) (sg : ParsedSig) {l : Nat} (hl : l < 4) (msg : Node × Node) :
    compBlocks h (verifyLayerM p sg l msg) + shallow l (p.leafAt l) ≤ lyCost l := by
  have hs : shallow l (p.leafAt l) < 2 := by unfold shallow; split_ifs <;> omega
  have hH : 9 ≤ htHeight l := by interval_cases l <;> decide
  rw [verifyLayerM]
  simp only [compBlocks_bind, compBlocks_hQuery, blocks_wireHWots]
  generalize evalWithAnswerFn h (hQuery _) = a
  rcases e : decodeHWots l a with _ | ⟨ds, carry⟩
  · simp only [compBlocks_pure, lyCost]; omega
  have hd := decodeHWots_sum hl e
  have hd' := sum_getD _ _ hd.1
  rw [hd.2, ← foldA_add l, Finset.sum_range_add] at hd'
  dsimp only
  by_cases ok : Fold.FoldOK l ds
  swap
  · rw [if_pos ok]; simp only [compBlocks_pure, lyCost]; omega
  rw [if_neg (not_not.2 ok)]
  rcases auth0Join l (sg.carried l) carry with _ | auth0
  · simp only [compBlocks_pure, lyCost]; omega
  simp only [Scheme.Fold.foldLeafM, Scheme.Fold.lowM, Scheme.Fold.highM, compBlocks_bind, compBlocks_seqM, cost_htChain, cost_foldChain, Nat.zero_add, compBlocks_hQuery, blocks_wireFoldLeaf,
    compBlocks_pure, lyCost, blocks_HN, climb_cost h (fun k i a b => blocks_HN l _ i k 0 a b), pathLen]
  by_cases c : l = 3
  · simp only [if_pos c, compBlocks_pure]
    omega
  · simp only [if_neg c, compBlocks_pure]
    omega

theorem cost_tryTop (h : Hash) (pk : PublicKey) (idx : Nat) (nd : Node) (rem carry : Nat) :
    ∀ bs, compBlocks h (tryTopM pk idx nd rem carry bs) ≤ bs.length
  | [] => by rw [tryTopM, compBlocks_pure]; exact Nat.zero_le _
  | b :: bs => by
    rw [tryTopM]
    cases authTopJoin rem carry b with
    | none => rw [compBlocks_pure]; exact Nat.zero_le _
    | some v =>
      simp only [compBlocks_bind, compBlocks_hQuery, blocks_HN, List.length_cons]
      split_ifs
      · rw [compBlocks_pure]; omega
      · have ih := cost_tryTop h pk idx nd rem carry bs
        omega

theorem cost_verifyTop (h : Hash) (pk : PublicKey) (lf3 : Nat) (nd : Node) (rem carry : Nat) :
    compBlocks h (verifyTopM pk lf3 nd rem carry) ≤ K_TOP :=
  cost_tryTop h pk _ nd rem carry [0, 1, 2]

/-- Exact upper bound in terms of layer costs and `K_TOP` (equals `VERIFY_COMPS` once `midout_1blk` and `C1` params are merged). -/
theorem compBlocks_verifyIdeal_le_sum (h : Hash) (pk : PublicKey) (msg : Message) (sig : Sig) :
    compBlocks h (verifyIdeal pk msg sig) ≤ 1 + 532 + (lyCost 0 + lyCost 1 + lyCost 2 + lyCost 3) + K_TOP := by
  unfold verifyIdeal
  generalize decodeSig sig = o
  clear sig
  rcases o with _ | sg
  · simp only [compBlocks_pure]; omega
  simp only [compBlocks_bind, compBlocks_hQuery, blocks_wireHMsg]
  generalize evalWithAnswerFn h (hQuery _) = a
  rcases decodeHMsg a with _ | ⟨gd, carry⟩
  · simp only [compBlocks_pure]; omega
  dsimp only
  rcases authTopJoin sg.authTopRem carry 0 with _ | authTop0
  · simp only [compBlocks_pure]; omega
  dsimp only
  by_cases hpad : (!padOK gd.pos sg) = true
  · rw [if_pos hpad]; simp only [compBlocks_pure]; omega
  rw [if_neg hpad]
  simp only [compBlocks_bind, cost_ftsVerify]
  have c0 := fun m => cost_layer h gd.pos sg (l := 0) (by decide) m
  have c1 := fun m => cost_layer h gd.pos sg (l := 1) (by decide) m
  have c2 := fun m => cost_layer h gd.pos sg (l := 2) (by decide) m
  have c3 := fun m => cost_layer h gd.pos sg (l := 3) (by decide) m
  have d1 := c1 0
  have d3 := c3 0
  have hsh : gd.pos.sh = shallow 1 (gd.pos.leafAt 1) + shallow 3 (gd.pos.leafAt 3) := rfl
  generalize evalWithAnswerFn h (ftsVerifyM gd sg) = m0
  replace c0 := c0 m0
  rcases evalWithAnswerFn h (verifyLayerM gd.pos sg 0 m0) with _ | m1
  · simp only [compBlocks_pure]; omega
  simp only [compBlocks_bind]
  replace c1 := c1 m1
  rcases evalWithAnswerFn h (verifyLayerM gd.pos sg 1 m1) with _ | m2
  · simp only [compBlocks_pure]; omega
  simp only [compBlocks_bind]
  replace c2 := c2 m2
  rcases evalWithAnswerFn h (verifyLayerM gd.pos sg 2 m2) with _ | m3
  · simp only [compBlocks_pure]; omega
  simp only [compBlocks_bind]
  replace c3 := c3 m3
  rcases evalWithAnswerFn h (verifyLayerM gd.pos sg 3 m3) with _ | ⟨nd3, _⟩
  · simp only [compBlocks_pure]; omega
  have ct := cost_verifyTop h pk gd.pos.lf3.val nd3 sg.authTopRem carry
  dsimp only
  omega

/-- On every route; a rejected signature may cost less. -/
theorem compBlocks_verifyIdeal_le (h : Hash) (pk : PublicKey) (msg : Message) (sig : Sig) :
    compBlocks h (verifyIdeal pk msg sig) ≤ VERIFY_COMPS :=
  (compBlocks_verifyIdeal_le_sum h pk msg sig).trans (by decide)

end ShrincsGolfCandidate.S2769.Bud
