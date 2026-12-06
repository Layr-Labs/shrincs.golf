import ShrincsGolfCandidate.F139_2846.Machine.Base

namespace ShrincsGolfCandidate.F139_2846.Machine.KeygenIdeal

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Base

set_option maxRecDepth 8000

private abbrev layer : Fin 4 := 3

private theorem evalWithAnswerFn_qQuery (h : Hash) (q : Query) :
    evalWithAnswerFn h (qQuery q) = h q := rfl

def seedPairs (seed : Node) (lf : Nat) :
    (n : Nat) → Nat → OracleComp HashSpec (Fin n → BitVec 256)
  | 0, _ => pure Fin.elim0
  | n + 1, pair => do
    let a ← qQuery (reqPrfWotsPair 3 lf pair 0 seed)
    let rest ← seedPairs seed lf n (pair + 1)
    pure (Fin.cons a rest)

theorem eval_seedPairs (h : Hash) (seed : Node) (lf n pair : Nat) (i : Fin n) :
    evalWithAnswerFn h (seedPairs seed lf n pair) i =
      h (reqPrfWotsPair 3 lf (pair + i.val) 0 seed) := by
  induction n generalizing pair with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [seedPairs, evalWithAnswerFn_bind, evalWithAnswerFn_qQuery]
    · simp only [seedPairs, evalWithAnswerFn_bind, evalWithAnswerFn_qQuery,
        evalWithAnswerFn_pure, Fin.cons_succ, ih, Fin.val_succ]
      rw [show pair + 1 + j.val = pair + (j.val + 1) by omega]

def chain (lf ch : Nat) : Nat → NodeC → Nat → OracleComp HashSpec NodeC
  | _, node, 0 => pure node
  | start, node, n + 1 => do
    let a ← qQuery (reqWotsStep 3 lf ch start 0 node)
    chain lf ch (start + 1) (loNodeC a) n

theorem eval_chain (h : Hash) (lf ch start : Nat) (node : NodeC) (n : Nat) :
    evalWithAnswerFn h (chain lf ch start node n) = wotsChainF h layer lf ch 0 start node n := by
  induction n generalizing node start with
  | zero => simp [chain, wotsChainF, evalWithAnswerFn_pure]
  | succ n ih =>
    simp [chain, wotsChainF, evalWithAnswerFn_bind, evalWithAnswerFn_qQuery, ih]

def endpoints (lf : Nat) (pair : Fin 10 → BitVec 256) (ext : BitVec 256) :
    (n : Nat) → Nat → OracleComp HashSpec (Fin n → NodeC)
  | 0, _ => pure Fin.elim0
  | n + 1, ch => do
    let a ← chain lf ch 0 (seedNodeCFromPairExt (pair ⟨ch / 2 % 10, by omega⟩) ext ch) 69
    let rest ← endpoints lf pair ext n (ch + 1)
    pure (Fin.cons a rest)

theorem eval_endpoints (h : Hash) (lf n ch : Nat) (pair : Fin 10 → BitVec 256)
    (ext : BitVec 256) (i : Fin n) :
    evalWithAnswerFn h (endpoints lf pair ext n ch) i =
      wotsChainF h layer lf (ch + i.val) 0 0
        (seedNodeCFromPairExt (pair ⟨(ch + i.val) / 2 % 10, by omega⟩) ext (ch + i.val)) 69 := by
  induction n generalizing ch with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [endpoints, evalWithAnswerFn_bind, eval_chain]
    · simp only [endpoints, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Fin.cons_succ, ih, Fin.val_succ]
      have he : ch + 1 + j.val = ch + (j.val + 1) := by omega
      simp only [he]

def leaf (seed : Node) (lf : Nat) : OracleComp HashSpec NodeM := do
  let pair ← seedPairs seed lf 10 0
  let ext ← qQuery (reqPrfWotsExt 3 lf 0 seed)
  let ends ← endpoints lf pair ext 20 0
  let a ← qQuery (reqWotsCompress 20 (by decide) 3 lf 0 ends)
  pure (loNodeM a)

set_option maxHeartbeats 800000 in
theorem eval_leaf (h : Hash) (seed : Node) (lf : Nat) :
    evalWithAnswerFn h (leaf seed lf) = wotsLeafF h seed layer 0 lf := by
  have hends : evalWithAnswerFn h (endpoints lf (evalWithAnswerFn h (seedPairs seed lf 10 0))
      (h (reqPrfWotsExt 3 lf 0 seed)) 20 0) =
      fun i : Fin 20 => wotsChainF h layer lf i.val 0 0 (wotsSeedF h seed layer 0 lf i.val) 69 := by
    funext i
    rw [eval_endpoints]
    simp only [Nat.zero_add, eval_seedPairs, wotsSeedF]
    rw [Nat.mod_eq_of_lt (by have := i.isLt; omega : i.val / 2 < 10)]
    exact congrArg (fun r : Nat => wotsChainF h layer lf i.val 0 0
      (seedNodeCFromPairExt (h (reqPrfWotsPair 3 lf r 0 seed)) (h (reqPrfWotsExt 3 lf 0 seed)) i.val)
      69) (Nat.zero_add (i.val / 2))
  rw [wotsLeafF_eq]
  simp only [leaf, evalWithAnswerFn_bind, evalWithAnswerFn_qQuery, evalWithAnswerFn_pure, hends]
  rfl

def subtree (seed : Node) : Nat → Nat → OracleComp HashSpec NodeM
  | 0, p => leaf seed p
  | k + 1, p => do
    let left ← subtree seed k (2 * p)
    let right ← subtree seed k (2 * p + 1)
    let a ← qQuery (reqXmssNode 3 (k + 1) p 0 left right)
    pure (loNodeM a)

theorem eval_subtree (h : Hash) (seed : Node) (k p : Nat) :
    evalWithAnswerFn h (subtree seed k p) = xmssNodeMF h seed layer 0 k p := by
  induction k generalizing p with
  | zero => exact eval_leaf h seed p
  | succ k ih =>
    simp only [subtree, xmssNodeMF, evalWithAnswerFn_bind, evalWithAnswerFn_qQuery,
      evalWithAnswerFn_pure, ih]
    rfl

def keygen (sk : SecretKey) : OracleComp HashSpec PublicKey := do
  let left ← subtree (skSeedOf sk) 7 0
  let right ← subtree (skSeedOf sk) 7 1
  let a ← qQuery (reqXmssNode 3 8 0 0 left right)
  pure (packNode16 (loNode a))

theorem eval_keygen (h : Hash) (sk : SecretKey) :
    evalWithAnswerFn h (keygen sk) = keygenF h sk := by
  simp only [keygen, keygenF, xmssRoot256F, evalWithAnswerFn_bind, evalWithAnswerFn_qQuery,
    evalWithAnswerFn_pure, eval_subtree]
  rfl

private theorem seedPairs_cost (h : Hash) (seed : Node) (lf n p : Nat) :
    qBlocks h (seedPairs seed lf n p) = n ∧ Spec.hashCalls h (seedPairs seed lf n p) = n := by
  induction n generalizing p with
  | zero => simp [seedPairs]
  | succ n ih =>
    simp [seedPairs, qBlocks_bind, Base.hashCalls_bind, evalWithAnswerFn_qQuery,
      ih, reqPrfWotsPair, qBlock1, Query.blocks, Nat.add_comm]

private theorem chain_cost (h : Hash) (lf ch start : Nat) (s : NodeC) (n : Nat) :
    qBlocks h (chain lf ch start s n) = n ∧ Spec.hashCalls h (chain lf ch start s n) = n := by
  induction n generalizing start s with
  | zero => simp [chain]
  | succ n ih =>
    simp [chain, qBlocks_bind, Base.hashCalls_bind, evalWithAnswerFn_qQuery, ih,
      reqWotsStep, qBlock1, Query.blocks, Nat.add_comm]

private theorem endpoints_cost (h : Hash) (lf n ch : Nat) (pair : Fin 10 → BitVec 256)
    (ext : BitVec 256) :
    qBlocks h (endpoints lf pair ext n ch) = n * 69 ∧
      Spec.hashCalls h (endpoints lf pair ext n ch) = n * 69 := by
  induction n generalizing ch with
  | zero => simp [endpoints]
  | succ n ih =>
    simp [endpoints, qBlocks_bind, Base.hashCalls_bind, ih, chain_cost, Nat.succ_mul, Nat.add_comm]

private theorem leaf_cost (h : Hash) (seed : Node) (lf : Nat) :
    qBlocks h (leaf seed lf) = 1397 ∧ Spec.hashCalls h (leaf seed lf) = 1392 := by
  simp [leaf, qBlocks_bind, Base.hashCalls_bind, seedPairs_cost, endpoints_cost,
    reqPrfWotsExt, reqWotsCompress, qBlock1, qBlock6, Query.blocks]

private theorem subtree_cost (h : Hash) (seed : Node) (k p : Nat) :
    qBlocks h (subtree seed k p) = 1398 * 2 ^ k - 1 ∧
      Spec.hashCalls h (subtree seed k p) = 1393 * 2 ^ k - 1 := by
  induction k generalizing p with
  | zero => simpa [subtree] using leaf_cost h seed p
  | succ k ih =>
    simp [subtree, qBlocks_bind, Base.hashCalls_bind, ih, reqXmssNode, qBlock1, Query.blocks, pow_succ]
    have hp : 0 < (2 : Nat) ^ k := by positivity
    omega

theorem keygen_cost (h : Hash) (sk : SecretKey) :
    qBlocks h (keygen sk) = KEYGEN_COMPS ∧ Spec.hashCalls h (keygen sk) = KEYGEN_CALLS := by
  simp [keygen, qBlocks_bind, Base.hashCalls_bind, subtree_cost, reqXmssNode, qBlock1, Query.blocks]

private theorem query_bounded (q : Query) (hq : q.1 < 6) : AllQueriesBounded (qQuery q) :=
  ⟨hq, fun _ => trivial⟩

private theorem seedPairs_bounded (seed : Node) (lf n p : Nat) :
    AllQueriesBounded (seedPairs seed lf n p) := by
  induction n generalizing p with
  | zero => trivial
  | succ n ih =>
    exact allQueriesBounded_bind (query_bounded _ (by change 0 < 6; decide)) fun _ =>
      allQueriesBounded_bind (ih _) fun _ => trivial

private theorem chain_bounded (lf ch start : Nat) (node : NodeC) (n : Nat) :
    AllQueriesBounded (chain lf ch start node n) := by
  induction n generalizing node start with
  | zero => trivial
  | succ n ih =>
    exact allQueriesBounded_bind (query_bounded _ (by change 0 < 6; decide)) fun _ => ih _ _

private theorem endpoints_bounded (lf n ch : Nat) (pair : Fin 10 → BitVec 256)
    (ext : BitVec 256) :
    AllQueriesBounded (endpoints lf pair ext n ch) := by
  induction n generalizing ch with
  | zero => trivial
  | succ n ih =>
    exact allQueriesBounded_bind (chain_bounded _ _ _ _ _) fun _ =>
      allQueriesBounded_bind (ih _) fun _ => trivial

private theorem subtree_bounded (seed : Node) (k p : Nat) : AllQueriesBounded (subtree seed k p) := by
  induction k generalizing p with
  | zero =>
    exact allQueriesBounded_bind (seedPairs_bounded _ _ _ _) fun _ =>
      allQueriesBounded_bind (query_bounded _ (by change 0 < 6; decide)) fun _ =>
        allQueriesBounded_bind (endpoints_bounded _ _ _ _ _) fun _ =>
          allQueriesBounded_bind (query_bounded _ (by change 5 < 6; decide)) fun _ => trivial
  | succ k ih =>
    exact allQueriesBounded_bind (ih _) fun _ =>
      allQueriesBounded_bind (ih _) fun _ =>
        allQueriesBounded_bind (query_bounded _ (by change 0 < 6; decide)) fun _ => trivial

theorem keygen_bounded (sk : SecretKey) : AllQueriesBounded (keygen sk) :=
  allQueriesBounded_bind (subtree_bounded _ _ _) fun _ =>
    allQueriesBounded_bind (subtree_bounded _ _ _) fun _ =>
      allQueriesBounded_bind (query_bounded _ (by change 0 < 6; decide)) fun _ => trivial

end ShrincsGolfCandidate.F139_2846.Machine.KeygenIdeal
