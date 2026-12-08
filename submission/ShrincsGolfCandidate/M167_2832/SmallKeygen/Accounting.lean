import ShrincsGolfCandidate.M167_2832.SmallKeygen.Model
import ShrincsGolfCandidate.M167_2832.SchemeCounts
import ShrincsGolfCandidate.M167_2832.SchemeCorrect

/-!
# Depth-First PIS-2 Keygen Accounting (`SmallKeygen/Accounting.lean`)

Proves `depthFirst_profile`: `SmallKeygen.keygenIdeal` produces the exact same public key,
the exact same compression count (`394,445 = KEYGEN_COMPS`), and the exact same hash-call count
(`391,885 = KEYGEN_CALLS`) as `Scheme.keygenIdeal` under every oracle `h`.
-/

namespace ShrincsGolfCandidate.M167_2832.SmallKeygen

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832 ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Scheme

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
  | zero => intro _ _ _; simp [htLeafChainsM, hashCalls_pure]
  | succ rem ih =>
    intro c endsAcc midsAcc
    rw [htLeafChainsM, hashCalls_bind, calls_htLeafOneChainM_none]
    rcases evalWithAnswerFn h (htLeafOneChainM layer tree lf c none (seedNode (pisStart a0 a1 a2 a3 c))) with ⟨e, m⟩
    dsimp only
    rw [ih]
    ring

private theorem calls_htLeafM_none_3 (h : Hash) (skSeed : BitVec 128) (tree lf : Nat) :
    hashCalls h (htLeafM skSeed 3 tree lf none) = 927 := by
  unfold htLeafM htLeafPairsM
  rw [hashCalls_bind, hashCalls_bind, hashCalls_hQuery, hashCalls_bind, hashCalls_hQuery,
      calls_htLeafChainsM_none]
  set p0 := evalWithAnswerFn h (hQuery (wirePrfHt 3 tree lf 0 skSeed))
  set p1 := evalWithAnswerFn h (hQuery (wirePrfHt 3 tree lf 1 skSeed))
  rcases evalWithAnswerFn h (htLeafChainsM 3 tree lf
    (p0.extractLsb' 0 128) (p0.extractLsb' 128 128)
    (p1.extractLsb' 0 128) (p1.extractLsb' 128 128) none (htL 3) 0 [] []) with ⟨ends, mids⟩
  dsimp only
  rw [hashCalls_bind, hashCalls_hQuery, hashCalls_pure]
  change 1 + (1 + 22 * (43 - 1)) + (1 + 0) = 927
  omega

private def costTree (full pad : Nat) : Nat → Nat → Nat
  | 0, b => if b < 422 then full else pad
  | k + 1, b => costTree full pad k (2 * b) + costTree full pad k (2 * b + 1) + 1

private def rawRoot (h : Hash) (seed : BitVec 128) : Nat → Nat → BitVec 256
  | 0, b => if b < htN 3 then htLeafRaw h seed 3 0 b else htPadLeafRaw h seed 3 0 b
  | k + 1, b => h (wireH 3 0 b k (htTreeNode h seed 3 0 k (2 * b))
      (htTreeNode h seed 3 0 k (2 * b + 1)))

private theorem raw_node (h : Hash) (s : BitVec 128) (k b : Nat) :
    merkleNodeOf (rawRoot h s k b) = htTreeNode h s 3 0 k b := by
  cases k with
  | zero => simp only [rawRoot, htTreeNode]; split <;> rfl
  | succ => rfl

private theorem tree_profile (h : Hash) (seed : BitVec 128) :
    ∀ k b,
      let m := treehashM seed k b
      evalWithAnswerFn h m = rawRoot h seed k b ∧
      compBlocks h m = costTree 932 7 k b ∧
      hashCalls h m = costTree 927 2 k b := by
  intro k
  induction k with
  | zero =>
    intro b
    by_cases hb : b < htN 3
    · have hb' : b < 422 := hb
      simp only [treehashM, hb, ↓reduceIte, rawRoot, costTree, hb', evalWithAnswerFn_bind,
        eval_htLeafM_spec h seed 3 0 b none (fun _ e => by cases e), evalWithAnswerFn_pure,
        compBlocks_bind, compBlocks_htLeafM_none_3, compBlocks_pure, calls_htLeafM_none_3,
        hashCalls_bind, hashCalls_pure, Nat.add_zero, and_self]
    · have hb' : ¬ b < 422 := hb
      simp only [treehashM, hb, ↓reduceIte, rawRoot, costTree, hb', htPadLeafM, htPadLeafRaw,
        evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, compBlocks_bind,
        compBlocks_hQuery, blocks_wirePrfHt, blocks_wireWotsLeaf,
        hashCalls_bind, hashCalls_hQuery]
      decide
  | succ k ih =>
    intro b
    obtain ⟨a, ac, ah⟩ := ih (2 * b)
    obtain ⟨d, dc, dh⟩ := ih (2 * b + 1)
    simp only [treehashM, rawRoot.eq_2, costTree, compBlocks_bind, hashCalls_bind,
      evalWithAnswerFn_bind, a, d, ac, ah, dc, dh, raw_node, evalWithAnswerFn_hQuery,
      compBlocks_hQuery, blocks_wireH, hashCalls_hQuery, Nat.add_assoc, and_self]

theorem depthFirst_profile (h : Hash) (sk : SecretKey) :
    evalWithAnswerFn h (SmallKeygen.keygenIdeal sk) = some (evalWithAnswerFn h (Scheme.keygenIdeal sk)) ∧
    compBlocks h (SmallKeygen.keygenIdeal sk) = KEYGEN_COMPS ∧
    hashCalls h (SmallKeygen.keygenIdeal sk) = 391885 := by
  obtain ⟨he, hb, hc⟩ := tree_profile h (skSeedOf sk) 9 0
  unfold SmallKeygen.keygenIdeal
  simp only [show htHeight 3 = 9 from rfl, evalWithAnswerFn_bind, compBlocks_bind, hashCalls_bind,
    he, hb, hc, evalWithAnswerFn_pure, compBlocks_pure, hashCalls_pure, Nat.add_zero, eval_keygenIdeal]
  exact ⟨rfl, by decide +kernel, by decide +kernel⟩

end ShrincsGolfCandidate.M167_2832.SmallKeygen
