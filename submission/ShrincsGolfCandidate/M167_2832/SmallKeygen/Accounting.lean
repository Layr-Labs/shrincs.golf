import ShrincsGolfCandidate.M167_2832.SmallKeygen.Model
import ShrincsGolfCandidate.M167_2832.Machine.RepSpecs
import ShrincsGolfCandidate.M167_2832.SchemeCounts
import ShrincsGolfCandidate.M167_2832.SchemeCorrect

/-! The depth-first model computes the scheme's public key with the same compressions (`394,593`), and both make
    `392,483` hash calls. -/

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
    leafM seed lf = (do let p ← htLeafM seed 3 0 lf none; pure p.1) := by
  unfold leafM htLeafM htLeafPairsM
  simp only [bind_assoc, show htL 3 = 22 from rfl, pure_bind]
  refine congrArg _ (funext fun prf0 => congrArg _ (funext fun prf1 => ?_))
  rw [chains_eq]
  try (congr 1; funext p; rcases p with ⟨ends, mids⟩; simp)
  simp

private theorem calls_repSteps (h : Hash) (rep : Nat → BitVec 256 → Query) :
    ∀ n j x, hashCalls h (repStepsM rep n j x) = n := by
  intro n
  induction n with
  | zero => intro j x; rfl
  | succ n ih => intro j x; rw [repStepsM, hashCalls_bind, hashCalls_hQuery, ih]; omega

private theorem calls_node (h : Hash) (b k : Nat) (l r : Node) :
    hashCalls h (htNodeHashM 3 0 b k l r) = 1 + htNodeExtra 3 k := by
  rw [htNodeHashM, repHashM, hashCalls_bind, hashCalls_hQuery, calls_repSteps]

private theorem calls_pad (h : Hash) (s : BitVec 128) (k b : Nat) :
    hashCalls h (htPadSubtreeM s 3 0 k b) = 2 + htNodeExtra 3 k := by
  unfold htPadSubtreeM
  rw [hashCalls_bind, hashCalls_hQuery, calls_node]; omega

private theorem calls_chain (h : Hash) (ly tr lf ch : Nat) :
    ∀ steps start nd, hashCalls h (htChainM ly tr lf ch start steps nd) = steps := by
  intro steps
  induction steps with
  | zero => intro _ _; rfl
  | succ steps ih =>
    intro s nd
    rw [htChainM, hashCalls_bind, hashCalls_hQuery, ih]
    omega

private theorem calls_htLeafChainsM_none (h : Hash) (layer tree lf : Nat) (a0 a1 a2 a3 : BitVec 128) :
    ∀ rem c endsAcc midsAcc,
      hashCalls h (htLeafChainsM layer tree lf a0 a1 a2 a3 none rem c endsAcc midsAcc) =
        rem * (htW layer - 1) := by
  intro rem
  induction rem with
  | zero => intro _ _ _; simp [htLeafChainsM]
  | succ rem ih =>
    intro c endsAcc midsAcc
    rw [htLeafChainsM, hashCalls_bind]
    have hc : hashCalls h (htLeafOneChainM layer tree lf c none (seedNode (pisStart a0 a1 a2 a3 c))) =
        htW layer - 1 := by
      unfold htLeafOneChainM
      rw [hashCalls_bind, calls_chain, hashCalls_pure, Nat.add_zero]
    rw [hc]
    rcases evalWithAnswerFn h (htLeafOneChainM layer tree lf c none (seedNode (pisStart a0 a1 a2 a3 c)))
      with ⟨e, m⟩
    dsimp only
    rw [ih, Nat.succ_mul, Nat.add_comm]

private theorem calls_htLeafM_none_3 (h : Hash) (skSeed : BitVec 128) (tree lf : Nat) :
    hashCalls h (htLeafM skSeed 3 tree lf none) = 928 := by
  unfold htLeafM htLeafPairsM
  rw [hashCalls_bind, hashCalls_bind, hashCalls_hQuery, hashCalls_bind, hashCalls_hQuery,
    calls_htLeafChainsM_none]
  generalize evalWithAnswerFn h _ = p
  rcases p with ⟨ends, mids⟩
  dsimp only
  rw [hashCalls_bind, htLeafHashM, repHashM, hashCalls_bind, hashCalls_hQuery, calls_repSteps, hashCalls_pure]
  decide

/-! ### The depth-first tree -/

private theorem eval_leaf (h : Hash) (s : BitVec 128) (lf : Nat) :
    evalWithAnswerFn h (leafM s lf) = htLeafRaw h s 3 0 lf := by
  rw [leaf_eq, evalWithAnswerFn_bind, eval_htLeafM_spec h s 3 0 lf none (fun _ e => by cases e),
    evalWithAnswerFn_pure]

private theorem eval_pad (h : Hash) (s : BitVec 128) (k b : Nat) :
    evalWithAnswerFn h (htPadSubtreeM s 3 0 k b) = htPadSubtreeRaw h s 3 0 k b := by
  simp [htPadSubtreeM, htPadSubtreeRaw]

private theorem tree_eval (h : Hash) (s : BitVec 128) :
    ∀ k b, (b / 2) * 2 ^ (k + 1) < 422 →
      merkleNodeOf (nodeE k) (evalWithAnswerFn h (treehashM s k b)) = htTreeNode h s 3 0 k b := by
  intro k
  induction k with
  | zero => intro b _; rw [treehashM, eval_leaf]; rfl
  | succ k ih =>
    intro b hb
    by_cases hp : b * 2 ^ (k + 1) < 422
    · have l := ih (2 * b) (by rw [show 2 * b / 2 = b by omega]; exact hp)
      have r := ih (2 * b + 1) (by rw [show (2 * b + 1) / 2 = b by omega]; exact hp)
      have hn : ¬ (htN 3 ≤ b * 2 ^ (k + 1) ∧ (b / 2) * 2 ^ (k + 2) < htN 3) := fun hc =>
        absurd hc.1 (by change ¬ 422 ≤ _; omega)
      rw [treehashM, if_pos hp, htTreeNode, if_neg hn]
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_htNodeHashM, l, r]
      rfl
    · have hy : htN 3 ≤ b * 2 ^ (k + 1) ∧ (b / 2) * 2 ^ (k + 2) < htN 3 :=
        ⟨by change 422 ≤ _; omega, by change _ < 422; exact hb⟩
      rw [treehashM, if_neg hp, htTreeNode, if_pos hy, eval_pad]
      rfl

private theorem eval_root (h : Hash) (s : BitVec 128) :
    evalWithAnswerFn h (treehashM s 9 0) = htRoot3Raw h s := by
  rw [treehashM, if_pos (by decide)]
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_htNodeHashM]
  rw [show (0 : Nat) * 2 = 0 from rfl, tree_eval h s 8 0 (by decide),
    show 2 * 0 + 1 = 1 from rfl, tree_eval h s 8 1 (by decide)]
  rfl

private def costTree (leaf : Nat) : Nat → Nat → Nat
  | 0, _ => leaf
  | k + 1, b =>
      if b * 2 ^ (k + 1) < 422 then costTree leaf k (2 * b) + costTree leaf k (2 * b + 1) + (1 + htNodeExtra 3 k)
      else 2 + htNodeExtra 3 k

private theorem tree_cost (h : Hash) (s : BitVec 128) :
    ∀ k b, compBlocks h (treehashM s k b) = costTree 933 k b ∧ hashCalls h (treehashM s k b) = costTree 928 k b := by
  intro k
  induction k with
  | zero =>
    intro b
    rw [treehashM, costTree, costTree, leaf_eq, compBlocks_bind, compBlocks_htLeafM_none_3, compBlocks_pure,
      hashCalls_bind, calls_htLeafM_none_3, hashCalls_pure]
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro b
    by_cases hp : b * 2 ^ (k + 1) < 422
    · rw [treehashM, if_pos hp, costTree, if_pos hp, costTree, if_pos hp]
      simp only [compBlocks_bind, hashCalls_bind, compBlocks_htNodeHashM, calls_node, (ih (2 * b)).1,
        (ih (2 * b)).2, (ih (2 * b + 1)).1, (ih (2 * b + 1)).2]
      exact ⟨by omega, by omega⟩
    · rw [treehashM, if_neg hp, costTree, if_neg hp, costTree, if_neg hp, compBlocks_htPadSubtreeM, calls_pad]
      exact ⟨rfl, rfl⟩

private theorem cost933 : costTree 933 9 0 = 394593 := by decide +kernel
private theorem cost928 : costTree 928 9 0 = 392483 := by decide +kernel

theorem depthFirst_profile (h : Hash) (sk : SecretKey) :
    evalWithAnswerFn h (SmallKeygen.keygenIdeal sk) = some (evalWithAnswerFn h (Scheme.keygenIdeal sk)) ∧
    compBlocks h (SmallKeygen.keygenIdeal sk) = 394593 ∧ hashCalls h (SmallKeygen.keygenIdeal sk) = 392483 := by
  obtain ⟨hb, hc⟩ := tree_cost h (skSeedOf sk) 9 0
  unfold SmallKeygen.keygenIdeal
  rw [evalWithAnswerFn_bind, compBlocks_bind, hashCalls_bind, eval_root, hb, hc, cost933, cost928,
    evalWithAnswerFn_pure, compBlocks_pure, hashCalls_pure, eval_keygenIdeal]
  exact ⟨rfl, rfl, rfl⟩

/-! ### Hash calls of the scheme's own key generation -/

private theorem calls_leaves (h : Hash) (seed : BitVec 128) :
    ∀ rem acc, hashCalls h (buildL3LeavesM seed rem acc) = rem * 928 ∧
      (evalWithAnswerFn h (buildL3LeavesM seed rem acc)).length = acc.length + rem := by
  intro rem
  induction rem with
  | zero => intro acc; simp [buildL3LeavesM]
  | succ rem ih =>
    intro acc
    constructor
    · rw [buildL3LeavesM]; dsimp only
      rw [hashCalls_bind, calls_htLeafM_none_3]
      rcases evalWithAnswerFn h (htLeafM seed 3 0 (htN 3 - (rem + 1)) none) with ⟨raw, _⟩
      dsimp only
      rw [(ih _).1, Nat.succ_mul, Nat.add_comm]
    · rw [buildL3LeavesM]; dsimp only
      rw [evalWithAnswerFn_bind]
      rcases evalWithAnswerFn h (htLeafM seed 3 0 (htN 3 - (rem + 1)) none) with ⟨raw, _⟩
      dsimp only
      rw [(ih _).2, List.length_cons]; omega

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
    have hrec := ih (idx + 1) (merkleNodeOf (htNodeExtra 3 ht) (htNodeVal h 3 0 idx ht l r) :: acc)
    constructor
    · rw [htMerklePairL3M, hashCalls_bind, calls_node,
        evalWithAnswerFn_htNodeHashM, hrec.1, List.length_cons, List.length_cons,
        show (rest.length + 1 + 1) / 2 = rest.length / 2 + 1 by omega, Nat.add_mul]; omega
    · rw [htMerklePairL3M, evalWithAnswerFn_bind, evalWithAnswerFn_htNodeHashM,
        hrec.2, List.length_cons, List.length_cons, List.length_cons]; omega

private theorem calls_levels (h : Hash) (skSeed : BitVec 128) :
    ∀ rem ht cur acc,
      hashCalls h (buildL3LevelsM skSeed rem ht cur acc) = l3LevelBlocks rem ht cur.length := by
  intro rem
  induction rem with
  | zero => intro ht cur acc; simp [buildL3LevelsM, l3LevelBlocks]
  | succ rem ih =>
    intro ht cur acc
    rw [buildL3LevelsM, hashCalls_bind]
    have hp := calls_pairs h ht cur 0 []
    set nxt := evalWithAnswerFn h (htMerklePairL3M ht 0 cur [])
    have hlenNxt : nxt.length = cur.length / 2 := by rw [hp.2, List.length_nil, Nat.zero_add]
    rw [hp.1]; dsimp only
    by_cases hodd : nxt.length % 2 = 1
    · have hodd' : cur.length / 2 % 2 = 1 := by rwa [← hlenNxt]
      rw [if_pos hodd]
      simp only [bind_assoc, pure_bind, hashCalls_bind, calls_pad, ih, List.length_append,
        List.length_singleton, hlenNxt]
      rw [l3LevelBlocks]; rw [if_pos hodd', if_pos hodd']; omega
    · have hodd' : ¬ (cur.length / 2 % 2 = 1) := by rwa [← hlenNxt]
      rw [if_neg hodd]
      simp only [pure_bind, ih, hlenNxt]
      rw [l3LevelBlocks]; rw [if_neg hodd', if_neg hodd']; omega

private theorem calls_heap (h : Hash) (s : BitVec 128) : hashCalls h (buildL3HeapM s true) = 392483 := by
  unfold buildL3HeapM
  have hl := calls_leaves h s (htN 3) []
  have hlen0 : (evalWithAnswerFn h (buildL3LeavesM s (htN 3) [])).length = htN 3 := by
    rw [hl.2, List.length_nil, Nat.zero_add]
  rw [hashCalls_bind, hl.1, hashCalls_bind, calls_levels h s 8 0 _ _, hlen0]
  simp only [↓reduceIte, hashCalls_bind, calls_node, hashCalls_pure, Nat.add_zero]
  decide +kernel

theorem calls_keygenIdeal (h : Hash) (sk : SecretKey) : hashCalls h (Scheme.keygenIdeal sk) = 392483 := by
  unfold Scheme.keygenIdeal
  rw [hashCalls_bind, calls_heap]
  rcases evalWithAnswerFn h (buildL3HeapM (skSeedOf sk) true) with ⟨_, pkOpt⟩
  dsimp only; rw [hashCalls_pure]

end ShrincsGolfCandidate.M167_2832.SmallKeygen
