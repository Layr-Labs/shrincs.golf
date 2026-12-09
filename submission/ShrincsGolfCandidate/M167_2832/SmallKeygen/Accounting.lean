import ShrincsGolfCandidate.M167_2832.SmallKeygen.Model
import ShrincsGolfCandidate.M167_2832.Machine.RepSpecs
import ShrincsGolfCandidate.M167_2832.SchemeCounts
import ShrincsGolfCandidate.M167_2832.SchemeCorrect

/-! 580-byte depth-first key generation: entry #622 with the node radices `141`, `134` and `67`, 422 leaves and doubled nodes. -/

namespace ShrincsGolfCandidate.M167_2832.SmallKeygen

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832 ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Scheme (hQuery)

open Scheme
open scoped BigOperators

private theorem chain_eq (l tr lf ch start steps : Nat) (nd : Node) :
    chainM l tr lf ch start steps nd = htChainM l tr lf ch start steps nd := by
  induction steps generalizing start nd with
  | zero => rfl
  | succ steps ih =>
    simp only [chainM, htChainM]
    congr 1
    funext ans
    exact ih (start+1) _

private theorem chains_eq (lf : Nat) (a0 a1 a2 a3 : BitVec 128) :
    ∀ rem c ends saved,
      leafChainsM 3 0 lf a0 a1 a2 a3 42 none c rem ends saved =
      htLeafChainsM 3 0 lf a0 a1 a2 a3 none rem c ends saved := by
  intro rem
  induction rem with
  | zero => intro _ _ _; rfl
  | succ rem ih =>
    intro c ends saved
    simp only [leafChainsM, htLeafChainsM, chainWithSave, htLeafOneChainM,
      show htW 3 - 1 = 42 from rfl, chain_eq, bind_assoc, pure_bind]
    congr 1
    funext e
    exact ih (c + 1) _ _

private theorem leaf_eq (seed : BitVec 128) (lf : Nat) :
    leafM seed 3 0 lf none = htLeafM seed 3 0 lf none := by
  unfold leafM htLeafM htLeafPairsM
  simp only [bind_assoc, show htL 3 = 22 from rfl, show htW 3 - 1 = 42 from rfl]
  refine congrArg _ (funext fun prf0 => congrArg _ (funext fun prf1 => ?_))
  rw [chains_eq]
  simp only [Machine.RepSpecs.htLeafHashM_L3]

private theorem calls_chain (h : Hash) (ly tr lf ch : Nat) :
    ∀ steps start nd, hashCalls h (htChainM ly tr lf ch start steps nd) = steps := by
  intro steps
  induction steps with
  | zero => intro _ _; rfl
  | succ steps ih =>
    intro s nd
    rw [htChainM, hashCalls_bind, hashCalls_hQuery, ih]
    omega

private theorem calls_htLeafOneChainM_none (h : Hash) (layer tree lf ch : Nat) (sd : Node) :
    hashCalls h (htLeafOneChainM layer tree lf ch none sd) = htW layer - 1 := by
  unfold htLeafOneChainM
  rw [hashCalls_bind, calls_chain, hashCalls_pure, Nat.add_zero]

private theorem calls_htLeafChainsM_none (h : Hash) (layer tree lf : Nat) (a0 a1 a2 a3 : BitVec 128) :
    ∀ rem c endsAcc midsAcc,
      hashCalls h (htLeafChainsM layer tree lf a0 a1 a2 a3 none rem c endsAcc midsAcc) =
        rem * (htW layer - 1) := by
  intro rem
  induction rem with
  | zero => intro _ _ _; simp [htLeafChainsM]
  | succ rem ih =>
    intro c endsAcc midsAcc
    rw [htLeafChainsM, hashCalls_bind, calls_htLeafOneChainM_none]
    rcases evalWithAnswerFn h (htLeafOneChainM layer tree lf c none (seedNode (pisStart a0 a1 a2 a3 c)))
      with ⟨e, m⟩
    dsimp only
    rw [ih, Nat.succ_mul, Nat.add_comm]

private theorem calls_htLeafPairsM_none (h : Hash) (skSeed : BitVec 128) (layer tree lf : Nat) :
    hashCalls h (htLeafPairsM skSeed layer tree lf none) = 2 + htL layer * (htW layer - 1) := by
  unfold htLeafPairsM
  rw [hashCalls_bind, hashCalls_hQuery, hashCalls_bind, hashCalls_hQuery, calls_htLeafChainsM_none]
  omega

private theorem calls_htLeafM_none_3 (h : Hash) (skSeed : BitVec 128) (tree lf : Nat) :
    hashCalls h (htLeafM skSeed 3 tree lf none) = 927 := by
  unfold htLeafM
  rw [hashCalls_bind, calls_htLeafPairsM_none]
  rcases evalWithAnswerFn h (htLeafPairsM skSeed 3 tree lf none) with ⟨ends, mids⟩
  dsimp only
  rw [hashCalls_bind, Machine.RepSpecs.htLeafHashM_L3, hashCalls_hQuery, hashCalls_pure, Nat.add_zero]
  decide



private theorem calls_repSteps (h : Hash) (rep : Nat → BitVec 256 → Query) :
    ∀ n j x, hashCalls h (repStepsM rep n j x) = n := by
  intro n
  induction n with
  | zero => intro j x; rfl
  | succ n ih => intro j x; rw [repStepsM, hashCalls_bind, hashCalls_hQuery, ih]; omega

private theorem calls_node (h : Hash) (b k : Nat) (l r : Node) :
    hashCalls h (htNodeHashM 3 0 b k l r) = 1 + htNodeExtra 3 k := by
  rw [htNodeHashM, repHashM, hashCalls_bind, hashCalls_hQuery, calls_repSteps]

private def costTree (full pad : Nat) : Nat → Nat → Nat
  | 0, b => if b < 422 then full else pad
  | k+1, b => costTree full pad k (2*b) + costTree full pad k (2*b+1) + (1 + htNodeExtra 3 k)

private def rawRoot (h : Hash) (seed : BitVec 128) : Nat → Nat → BitVec 256
  | 0, b => if b < htN 3 then htLeafRaw h seed 3 0 b else htPadLeafRaw h seed 3 0 b
  | k+1, b => htNodeVal h 3 0 b k (htTreeNode h seed 3 0 k (2*b)) (htTreeNode h seed 3 0 k (2*b+1))

private theorem raw_node (h : Hash) (s : BitVec 128) (k b : Nat) :
    merkleNodeOf (nodeE k) (rawRoot h s k b) = htTreeNode h s 3 0 k b := by
  cases k with
  | zero => simp only [rawRoot, htTreeNode]; split <;> rfl
  | succ => rfl

private theorem tree_profile (h : Hash) (seed : BitVec 128) :
    ∀ k b,
      let m := treehashM seed 3 0 none none k b
      evalWithAnswerFn h m = (rawRoot h seed k b, [], []) ∧
      compBlocks h m = costTree 932 7 k b ∧ hashCalls h m = costTree 927 2 k b := by
  intro k
  induction k with
  | zero =>
    intro b
    by_cases hb : b < htN 3
    · have hb' : b < 422 := hb
      simp only [treehashM, hb, ↓reduceIte, leaf_eq, rawRoot, costTree, hb', evalWithAnswerFn_bind,
        eval_htLeafM_spec h seed 3 0 b none (fun _ e => by cases e), evalWithAnswerFn_pure,
        compBlocks_bind, compBlocks_htLeafM_none_3, compBlocks_pure, calls_htLeafM_none_3,
        hashCalls_bind, hashCalls_pure, Nat.add_zero, and_self]
    · have hb' : ¬ b < 422 := hb
      simp only [treehashM, hb, ↓reduceIte, rawRoot, costTree, hb', padLeafM, htPadLeafRaw,
        evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, compBlocks_bind,
        compBlocks_hQuery, blocks_wirePrfHt, blocks_wireWotsLeaf, compBlocks_pure,
        hashCalls_bind, hashCalls_hQuery, hashCalls_pure]
      exact ⟨rfl, by decide, trivial⟩
  | succ k ih =>
    intro b
    obtain ⟨a, ac, ah⟩ := ih (2*b)
    obtain ⟨d, dc, dh⟩ := ih (2*b+1)
    simp only [treehashM, rawRoot.eq_2, costTree, compBlocks_bind, hashCalls_bind,
      evalWithAnswerFn_bind, a,d,ac,ah,dc,dh,raw_node,evalWithAnswerFn_htNodeHashM,
      compBlocks_htNodeHashM, calls_node, evalWithAnswerFn_pure,
      compBlocks_pure, hashCalls_pure, Nat.add_zero, Nat.add_assoc, and_self]

theorem depthFirst_profile (h : Hash) (sk : SecretKey) :
    evalWithAnswerFn h (SmallKeygen.keygenIdeal sk) = some (evalWithAnswerFn h (Scheme.keygenIdeal sk)) ∧
    compBlocks h (SmallKeygen.keygenIdeal sk) = 394955 ∧ hashCalls h (SmallKeygen.keygenIdeal sk) = 392395 := by
  obtain ⟨he, hb, hc⟩ := tree_profile h (skSeedOf sk) 9 0
  unfold SmallKeygen.keygenIdeal
  simp only [show htHeight 3 = 9 from rfl, evalWithAnswerFn_bind, compBlocks_bind, hashCalls_bind,
    he,hb,hc, evalWithAnswerFn_pure, compBlocks_pure, hashCalls_pure, Nat.add_zero, eval_keygenIdeal]
  exact ⟨rfl, by decide +kernel, by decide +kernel⟩

/-! Hash calls of the scheme's own key generation. -/

private def leafCalls : Nat → Nat
  | 0 => 0
  | rem + 1 => (if 512 - (rem + 1) < 422 then 927 else 2) + leafCalls rem

private theorem calls_leaves (h : Hash) (seed : BitVec 128) :
    ∀ rem acc, hashCalls h (buildL3LeavesM seed rem acc) = leafCalls rem ∧
      (evalWithAnswerFn h (buildL3LeavesM seed rem acc)).length = acc.length + rem := by
  intro rem
  induction rem with
  | zero => intro acc; simp [buildL3LeavesM, leafCalls]
  | succ rem ih =>
    intro acc
    rw [buildL3LeavesM, leafCalls]; dsimp only
    by_cases hi : 512 - (rem + 1) < 422
    · rw [if_pos (show 512 - (rem + 1) < htN 3 from hi), if_pos hi]
      refine ⟨by rw [hashCalls_bind, hashCalls_bind, calls_htLeafM_none_3, hashCalls_pure, Nat.zero_add, (ih _).1], ?_⟩
      rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure, (ih _).2, List.length_cons]; omega
    · rw [if_neg (show ¬ 512 - (rem + 1) < htN 3 from hi), if_neg hi]
      refine ⟨by rw [hashCalls_bind, htPadLeafM, hashCalls_bind, hashCalls_hQuery,
        Machine.RepSpecs.htLeafHashM_L3, hashCalls_hQuery, (ih _).1], ?_⟩
      rw [evalWithAnswerFn_bind, (ih _).2, List.length_cons]; omega

private theorem calls_pairs (h : Hash) (ht : Nat) :
    ∀ (cur : List Node) (idx : Nat) (acc : List Node),
      hashCalls h (htMerklePairL3M ht idx cur acc) = (cur.length / 2) * (1 + htNodeExtra 3 ht) ∧
      (evalWithAnswerFn h (htMerklePairL3M ht idx cur acc)).length = acc.length + cur.length / 2 := by
  intro cur
  induction cur using List.twoStepInduction with
  | nil => intro idx acc; simp [htMerklePairL3M]
  | singleton x => intro idx acc; simp [htMerklePairL3M]
  | cons_cons l r rest ih =>
    intro idx acc
    rw [htMerklePairL3M]
    constructor
    · rw [hashCalls_bind, calls_node, (ih _ _).1, List.length_cons, List.length_cons,
        show (rest.length + 1 + 1) / 2 = rest.length / 2 + 1 by omega, Nat.add_mul]; omega
    · rw [evalWithAnswerFn_bind, (ih _ _).2, List.length_cons, List.length_cons, List.length_cons]; omega

private theorem calls_levels (h : Hash) :
    ∀ rem ht cur acc, cur.length = 2 ^ (rem + 1) →
      hashCalls h (buildL3LevelsM rem ht cur acc) = levelBlocks (htNodeExtra 3) rem ht := by
  intro rem
  induction rem with
  | zero => intro ht cur acc _; simp [buildL3LevelsM, levelBlocks]
  | succ rem ih =>
    intro ht cur acc hlen
    have hp := calls_pairs h ht cur 0 []
    have hhalf : cur.length / 2 = 2 ^ (rem + 1) := by rw [hlen, pow_succ]; omega
    rw [buildL3LevelsM, hashCalls_bind, hp.1, hhalf,
      ih (ht + 1) _ _ (by rw [hp.2, List.length_nil, Nat.zero_add, hhalf]), levelBlocks]

private theorem leafCalls_512 : leafCalls 512 = 391374 := by decide +kernel
private theorem levelCalls : levelBlocks (htNodeExtra 3) 8 0 = 1020 := by decide +kernel

theorem calls_keygenIdeal (h : Hash) (sk : SecretKey) : hashCalls h (Scheme.keygenIdeal sk) = 392395 := by
  obtain ⟨hl, hn⟩ := calls_leaves h (skSeedOf sk) 512 []
  rw [leafCalls_512] at hl
  generalize hm : buildL3LeavesM (skSeedOf sk) 512 [] = m at hl hn
  unfold Scheme.keygenIdeal buildL3HeapM
  rw [hm]
  have hlev : ∀ acc, hashCalls h (buildL3LevelsM 8 0 (evalWithAnswerFn h m) acc) = 1020 := fun acc =>
    (calls_levels h 8 0 _ acc (by rw [hn, List.length_nil]; decide)).trans levelCalls
  have hroot : ∀ l r, hashCalls h (htNodeHashM 3 0 0 8 l r) = 1 := fun l r => calls_node h 0 8 l r
  simp only [↓reduceIte, hashCalls_bind, hl, hlev, hroot, hashCalls_pure]

end ShrincsGolfCandidate.M167_2832.SmallKeygen
