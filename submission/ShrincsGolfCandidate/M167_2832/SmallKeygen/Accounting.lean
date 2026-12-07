import ShrincsGolfCandidate.M167_2832.SmallKeygen.Model
import ShrincsGolfCandidate.M167_2832.SchemeCounts
import ShrincsGolfCandidate.M167_2832.SchemeCorrect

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

private theorem pairs_eq (seed : BitVec 128) (lf : Nat) :
    ∀ rem, rem ≤ 11 → ∀ ends saved,
      leafM.goPairs seed 3 0 lf none 22 42 (11 - rem) rem ends saved =
      htLeafPairsM seed 3 0 lf 11 none rem ends saved := by
  intro rem
  induction rem with
  | zero => intro _ _ _; rfl
  | succ rem ih =>
    intro hr ends saved
    have h0 : 2 * (11 - (rem+1)) < htL 3 := by change _ < 22; omega
    have h1 : 2 * (11 - (rem+1)) + 1 < htL 3 := by change _ < 22; omega
    have h1' : 2 * (11 - (rem+1)) + 1 < 22 := h1
    have hx : 11 - (rem+1) + 1 = 11 - rem := by omega
    simp only [leafM.goPairs, htLeafPairsM, if_pos h0, if_pos h1, if_pos h1',
      chainWithSave, htLeafOneChainM, chain_eq, bind_assoc, pure_bind, hx]
    congr 1
    funext ans
    congr 1
    funext e
    congr 1
    funext e1
    exact ih (by omega) _ _

private theorem leaf_eq (seed : BitVec 128) (lf : Nat) :
    leafM seed 3 0 lf none = htLeafM seed 3 0 lf none := by
  unfold leafM htLeafM
  change (leafM.goPairs seed 3 0 lf none 22 42 0 11 [] [] >>= _) =
    (htLeafPairsM seed 3 0 lf 11 none 11 [] [] >>= _)
  rw [show (0 : Nat) = 11-11 from rfl, pairs_eq seed lf 11 (by decide)]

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

private theorem calls_htLeafPairsM_none (h : Hash) (skSeed : BitVec 128) (layer tree lf nPairs : Nat) :
    ∀ rem endsAcc midsAcc,
      hashCalls h (htLeafPairsM skSeed layer tree lf nPairs none rem endsAcc midsAcc) =
        ∑ j ∈ Finset.range rem,
          let pair := nPairs - (rem - j)
          1 + (if 2 * pair < htL layer then htW layer - 1 else 0) +
              (if 2 * pair + 1 < htL layer then htW layer - 1 else 0) := by
  intro rem
  induction rem with
  | zero => intro _ _; simp [htLeafPairsM]
  | succ rem ih =>
    intro endsAcc midsAcc
    rw [htLeafPairsM, hashCalls_bind, hashCalls_hQuery]
    dsimp only
    by_cases hc0 : 2 * (nPairs - (rem + 1)) < htL layer <;>
    by_cases hc1 : 2 * (nPairs - (rem + 1)) + 1 < htL layer
    · simp only [hc0, hc1, ↓reduceIte, hashCalls_bind, calls_htLeafOneChainM_none, ih,
        Finset.sum_range_succ', Nat.sub_zero, Nat.succ_sub_succ_eq_sub]; omega
    · simp only [hc0, hc1, ↓reduceIte, hashCalls_bind, calls_htLeafOneChainM_none,
        hashCalls_pure, ih, Finset.sum_range_succ', Nat.sub_zero, Nat.succ_sub_succ_eq_sub]; omega
    · simp only [hc0, hc1, ↓reduceIte, hashCalls_bind, calls_htLeafOneChainM_none,
        hashCalls_pure, ih, Finset.sum_range_succ', Nat.sub_zero, Nat.succ_sub_succ_eq_sub]; omega
    · simp only [hc0, hc1, ↓reduceIte, hashCalls_bind, hashCalls_pure, ih,
        Finset.sum_range_succ', Nat.sub_zero, Nat.succ_sub_succ_eq_sub]; omega

private theorem calls_htLeafM_none_3 (h : Hash) (skSeed : BitVec 128) (tree lf : Nat) :
    hashCalls h (htLeafM skSeed 3 tree lf none) = 936 := by
  unfold htLeafM
  rw [hashCalls_bind, calls_htLeafPairsM_none]
  rcases evalWithAnswerFn h (htLeafPairsM skSeed 3 tree lf ((htL 3 + 1) / 2) none ((htL 3 + 1) / 2) [] []) with ⟨ends, mids⟩
  dsimp only
  rw [hashCalls_bind, hashCalls_hQuery, hashCalls_pure, Nat.add_zero]
  have hsum : (∑ j ∈ Finset.range ((htL 3 + 1) / 2),
      (1 + (if 2 * ((htL 3 + 1) / 2 - ((htL 3 + 1) / 2 - j)) < htL 3 then htW 3 - 1 else 0) +
           (if 2 * ((htL 3 + 1) / 2 - ((htL 3 + 1) / 2 - j)) + 1 < htL 3 then htW 3 - 1 else 0))) = 935 := by
    decide
  rw [hsum]



private def costTree (full pad : Nat) : Nat → Nat → Nat
  | 0, b => if b < 416 then full else pad
  | k+1, b => costTree full pad k (2*b) + costTree full pad k (2*b+1) + 1

private def rawRoot (h : Hash) (seed : BitVec 128) : Nat → Nat → BitVec 256
  | 0, b => if b < htN 3 then htLeafRaw h seed 3 0 b else htPadLeafRaw h seed 3 0 b
  | k+1, b => h (wireH 3 0 b k (htTreeNode h seed 3 0 k (2*b))
      (htTreeNode h seed 3 0 k (2*b+1)))

private theorem raw_node (h : Hash) (s : BitVec 128) (k b : Nat) :
    merkleNodeOf (rawRoot h s k b) = htTreeNode h s 3 0 k b := by
  cases k with
  | zero => simp only [rawRoot, htTreeNode]; split <;> rfl
  | succ => rfl

private theorem tree_profile (h : Hash) (seed : BitVec 128) :
    ∀ k b,
      let m := treehashM seed 3 0 none none k b
      evalWithAnswerFn h m = (rawRoot h seed k b, [], []) ∧
      compBlocks h m = costTree 941 7 k b ∧ hashCalls h m = costTree 936 2 k b := by
  intro k
  induction k with
  | zero =>
    intro b
    by_cases hb : b < htN 3
    · have hb' : b < 416 := hb
      simp only [treehashM, hb, ↓reduceIte, leaf_eq, rawRoot, costTree, hb', evalWithAnswerFn_bind,
        eval_htLeafM_spec h seed 3 0 b none (fun _ e => by cases e), evalWithAnswerFn_pure,
        compBlocks_bind, compBlocks_htLeafM_none_3, compBlocks_pure, calls_htLeafM_none_3,
        hashCalls_bind, hashCalls_pure, Nat.add_zero, and_self]
    · have hb' : ¬ b < 416 := hb
      simp only [treehashM, hb, ↓reduceIte, rawRoot, costTree, hb', padLeafM, htPadLeafRaw,
        evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, compBlocks_bind,
        compBlocks_hQuery, blocks_wirePrfHt, blocks_wireWotsLeaf, compBlocks_pure,
        hashCalls_bind, hashCalls_hQuery, hashCalls_pure]
      decide
  | succ k ih =>
    intro b
    obtain ⟨a, ac, ah⟩ := ih (2*b)
    obtain ⟨d, dc, dh⟩ := ih (2*b+1)
    simp only [treehashM, rawRoot.eq_2, costTree, compBlocks_bind, hashCalls_bind,
      evalWithAnswerFn_bind, a,d,ac,ah,dc,dh,raw_node,evalWithAnswerFn_hQuery,
      compBlocks_hQuery, blocks_wireH, hashCalls_hQuery, evalWithAnswerFn_pure,
      compBlocks_pure, hashCalls_pure, Nat.add_zero, Nat.add_assoc, and_self]

theorem depthFirst_profile (h : Hash) (sk : SecretKey) :
    evalWithAnswerFn h (SmallKeygen.keygenIdeal sk) = some (evalWithAnswerFn h (Scheme.keygenIdeal sk)) ∧
    compBlocks h (SmallKeygen.keygenIdeal sk) = 392639 ∧ hashCalls h (SmallKeygen.keygenIdeal sk) = 390079 := by
  obtain ⟨he, hb, hc⟩ := tree_profile h (skSeedOf sk) 9 0
  unfold SmallKeygen.keygenIdeal
  simp only [show htHeight 3 = 9 from rfl, evalWithAnswerFn_bind, compBlocks_bind, hashCalls_bind,
    he,hb,hc, evalWithAnswerFn_pure, compBlocks_pure, hashCalls_pure, Nat.add_zero, eval_keygenIdeal]
  exact ⟨rfl, by decide +kernel, by decide +kernel⟩

end ShrincsGolfCandidate.M167_2832.SmallKeygen
