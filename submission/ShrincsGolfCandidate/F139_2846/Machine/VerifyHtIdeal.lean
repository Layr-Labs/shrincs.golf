import ShrincsGolfCandidate.F139_2846.Machine.VerifyTopIdeal

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyHtIdeal

open ShrincsGolf OracleComp BigOperators
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.DigitsCarry
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Base

private theorem eval_query (h : Hash) (q : Query) : evalWithAnswerFn h (qQuery q) = h q := rfl

def chain (l : Fin 4) (lf ch : Nat) (ta : BitVec 64) :
    Nat → NodeC → Nat → OracleComp HashSpec NodeC
  | _, node, 0 => pure node
  | st, node, n + 1 => do
    let a ← qQuery (reqWotsStep l.val lf ch st ta node)
    chain l lf ch ta (st + 1) (loNodeC a) n

theorem eval_chain (h : Hash) (l : Fin 4) (lf ch : Nat) (ta : BitVec 64) (st : Nat) (node : NodeC)
    (n : Nat) : evalWithAnswerFn h (chain l lf ch ta st node n) = wotsChainF h l lf ch ta st node n := by
  induction n generalizing st node with
  | zero => rfl
  | succ n ih => simp only [chain, wotsChainF, evalWithAnswerFn_bind, eval_query, ih]

theorem chain_cost (h : Hash) (l : Fin 4) (lf ch : Nat) (ta : BitVec 64) (st : Nat) (node : NodeC)
    (n : Nat) : qBlocks h (chain l lf ch ta st node n) = n ∧
      Spec.hashCalls h (chain l lf ch ta st node n) = n := by
  induction n generalizing st node with
  | zero => simp [chain]
  | succ n ih =>
    simp [chain, qBlocks_bind, Base.hashCalls_bind, ih, reqWotsStep, qBlock1, Query.blocks, Nat.add_comm]

private def endpointsFrom (l : Fin 4) (lf : Nat) (ta : BitVec 64) (full : Nat) :
    (n start : Nat) → start + n ≤ full → (Fin full → Nat) → (Fin full → NodeC) →
      OracleComp HashSpec (Fin n → NodeC)
  | 0, _, _, _, _ => pure Fin.elim0
  | n + 1, start, h, digs, nodes => do
    let i : Fin full := ⟨start, by omega⟩
    let node ← chain l lf start ta (htW l - 1 - digs i) (nodes i) (digs i)
    let rest ← endpointsFrom l lf ta full n (start + 1) (by omega) digs nodes
    return Fin.cons node rest

def endpoints (l : Fin 4) (lf : Nat) (ta : BitVec 64)
    (n : Nat) (digs : Fin n → Nat) (nodes : Fin n → NodeC) :
    OracleComp HashSpec (Fin n → NodeC) :=
  endpointsFrom l lf ta n n 0 (by simp) digs nodes

private theorem eval_endpointsFrom (h : Hash) (l : Fin 4) (lf : Nat) (ta : BitVec 64)
    (full n st : Nat) (hs : st + n ≤ full) (digs : Fin full → Nat) (nodes : Fin full → NodeC)
    (i : Fin n) :
    let j : Fin full := ⟨st + i.val, by have := i.isLt; omega⟩
    evalWithAnswerFn h (endpointsFrom l lf ta full n st hs digs nodes) i =
      wotsChainF h l lf j.val ta (htW l - 1 - digs j) (nodes j) (digs j) := by
  induction n generalizing st with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [endpointsFrom, evalWithAnswerFn_bind, eval_chain]
    · simp only [endpointsFrom, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
        Fin.cons_succ, ih, Fin.val_succ]
      simp only [Nat.add_assoc, Nat.add_comm 1]

theorem eval_endpoints (h : Hash) (l : Fin 4) (lf : Nat) (ta : BitVec 64)
    (n : Nat) (digs : Fin n → Nat) (nodes : Fin n → NodeC) (i : Fin n) :
    evalWithAnswerFn h (endpoints l lf ta n digs nodes) i =
      wotsChainF h l lf i.val ta (htW l - 1 - digs i) (nodes i) (digs i) := by
  simpa only [endpoints, Nat.zero_add] using
    eval_endpointsFrom h l lf ta n n 0 (by simp) digs nodes i

private theorem endpointsFrom_cost (h : Hash) (l : Fin 4) (lf : Nat) (ta : BitVec 64)
    (full n st : Nat) (hs : st + n ≤ full) (digs : Fin full → Nat) (nodes : Fin full → NodeC) :
    let count := ∑ i : Fin n, digs ⟨st + i.val, by have := i.isLt; omega⟩
    qBlocks h (endpointsFrom l lf ta full n st hs digs nodes) = count ∧
      Spec.hashCalls h (endpointsFrom l lf ta full n st hs digs nodes) = count := by
  induction n generalizing st with
  | zero => simp [endpointsFrom]
  | succ n ih =>
    simp only [endpointsFrom, qBlocks_bind, Base.hashCalls_bind, chain_cost, ih, qBlocks_pure,
      Base.hashCalls_pure, Nat.add_zero, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ]
    simp [Nat.add_comm 1, Nat.add_assoc]

theorem endpoints_cost (h : Hash) (l : Fin 4) (lf : Nat) (ta : BitVec 64)
    (n : Nat) (digs : Fin n → Nat) (nodes : Fin n → NodeC) :
    qBlocks h (endpoints l lf ta n digs nodes) = (∑ i, digs i) ∧
      Spec.hashCalls h (endpoints l lf ta n digs nodes) = (∑ i, digs i) := by
  simpa only [endpoints, Nat.zero_add, Fin.eta] using
    endpointsFrom_cost h l lf ta n n 0 (by simp) digs nodes

private theorem chain_bounded (l : Fin 4) (lf ch : Nat) (ta : BitVec 64) (st : Nat) (node : NodeC) (n : Nat) :
    AllQueriesBounded (chain l lf ch ta st node n) := by
  induction n generalizing st node with
  | zero => trivial
  | succ n ih =>
    exact allQueriesBounded_bind ⟨show (0 : Nat) < 6 from by decide, fun _ => trivial⟩
      fun _ => ih _ _

private theorem endpointsFrom_bounded (l : Fin 4) (lf : Nat) (ta : BitVec 64)
    (full n st : Nat) (hs : st + n ≤ full) (digs : Fin full → Nat) (nodes : Fin full → NodeC) :
    AllQueriesBounded (endpointsFrom l lf ta full n st hs digs nodes) := by
  induction n generalizing st with
  | zero => trivial
  | succ n ih =>
    exact allQueriesBounded_bind (chain_bounded l lf st ta _ _ _) fun _ =>
      allQueriesBounded_bind (ih _ _) fun _ => trivial

theorem endpoints_bounded (l : Fin 4) (lf : Nat) (ta : BitVec 64)
    (n : Nat) (digs : Fin n → Nat) (nodes : Fin n → NodeC) :
    AllQueriesBounded (endpoints l lf ta n digs nodes) :=
  endpointsFrom_bounded l lf ta n n 0 (by simp) digs nodes

def climb (l : Fin 4) (lf : Nat) (ta : BitVec 64) (auth : Fin (htH l) → NodeM) (leaf : NodeM) :
    (k : Nat) → k ≤ htH l → OracleComp HashSpec NodeM
  | 0, _ => pure leaf
  | k + 1, hk => do
    let cur ← climb l lf ta auth leaf k (by omega)
    let i := lf / 2 ^ k
    let p := ordered i cur (auth ⟨k, by omega⟩)
    let a ← qQuery (reqXmssNode l.val (k + 1) (i / 2) ta p.1 p.2)
    return loNodeM a

theorem eval_climb (h : Hash) (l : Fin 4) (lf : Nat) (ta : BitVec 64)
    (auth : Fin (htH l) → NodeM) (leaf : NodeM) (k : Nat) (hk : k ≤ htH l) :
    evalWithAnswerFn h (climb l lf ta auth leaf k hk) = xmssClimbMF h l lf ta auth leaf k hk := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [climb, xmssClimbMF, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
      eval_query, ih, ordered]

/-- Recover the omitted first authentication node and climb to the highest
    node determined entirely by this layer's signature fields. -/
def verifyAfterDigest (pos : Nat) (l : Fin 4) (ls : HtLayerSig l) (a : BitVec 256) :
    OracleComp HashSpec (Option NodeM) := do
  let lf := htLeafIdx pos l
  let ta := htTreeAddr pos l
  if !wotsValidAns l a then return none
  let some auth0 := carrySplice l ls.authQuot (wotsPayload l a) | return none
  let digs := unrankWots l (wotsRank l a)
  let ends ← endpoints l lf ta (htL l) digs ls.wots
  let leaf ← qQuery (reqWotsCompress (htL l) (htL_le_23 l) l.val lf ta ends)
  let root ← climb l lf ta (authFromFirst l ls auth0) (loNodeM leaf) (htH l - 1) (Nat.sub_le ..)
  return some root

def verifyPrefix (pos : Nat) (l : Fin 4) (child : BitVec 256) (ls : HtLayerSig l) :
    OracleComp HashSpec (Option NodeM) := do
  let a ← qQuery (reqWotsDigest l.val (htLeafIdx pos l) ls.ctr (htTreeAddr pos l) child)
  verifyAfterDigest pos l ls a

theorem eval_prefix (h : Hash) (pos : Nat) (l : Fin 4) (child : BitVec 256) (ls : HtLayerSig l) :
    evalWithAnswerFn h (verifyPrefix pos l child ls) = verifyHtPrefixF h pos l child ls := by
  let a : BitVec 256 := h (reqWotsDigest l.val (htLeafIdx pos l) ls.ctr (htTreeAddr pos l) child)
  simp only [verifyPrefix, verifyAfterDigest, verifyHtPrefixF, evalWithAnswerFn_bind]
  change evalWithAnswerFn h (if !wotsValidAns l a then pure none else _) =
    (if !wotsValidAns l a then none else _)
  by_cases hv : (!wotsValidAns l a) = true
  · simp only [if_pos hv, evalWithAnswerFn_pure]
  · simp only [if_neg hv]
    have hq : evalWithAnswerFn h (qQuery (reqWotsDigest l.val (htLeafIdx pos l)
        ls.ctr (htTreeAddr pos l) child)) = a := rfl
    rw [hq]
    try rw [show h (reqWotsDigest l.val (htLeafIdx pos l) ls.ctr (htTreeAddr pos l) child) = a from rfl]
    cases hc : carrySplice l ls.authQuot (wotsPayload l a) with
    | none => simp [hc, evalWithAnswerFn_pure]
    | some auth0 =>
      simp only [hc, Option.bind_some, evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_query, eval_climb]
      have hEnds : evalWithAnswerFn h (endpoints l (htLeafIdx pos l) (htTreeAddr pos l) (htL l)
          (unrankWots l (wotsRank l a)) ls.wots) = fun c : Fin (htL l) =>
        wotsChainF h l (htLeafIdx pos l) c.val (htTreeAddr pos l)
          (htW l - 1 - unrankWots l (wotsRank l a) c) (ls.wots c)
          (unrankWots l (wotsRank l a) c) := by
        funext i
        exact eval_endpoints h l _ _ _ _ _ i
      rw [hEnds]
      rfl

def layer (pos : Nat) (l : Fin 4) (child : BitVec 256) (ls : HtLayerSig l) (hl : l ≠ 3) :
    OracleComp HashSpec (Option (BitVec 256)) := do
  let some cur ← verifyPrefix pos l child ls | return none
  let i := htLeafIdx pos l / 2 ^ (htH l - 1)
  let sib := ls.auth ⟨htH l - 2, by unfold authCount; split <;>
    first | contradiction | have := htH_pos l; fin_cases l <;> decide⟩
  let p := ordered i cur sib
  let a ← qQuery (reqXmssNode l.val (htH l) 0 (htTreeAddr pos l) p.1 p.2)
  return some a

theorem eval_layer (h : Hash) (pos : Nat) (l : Fin 4) (child : BitVec 256)
    (ls : HtLayerSig l) (hl : l ≠ 3) :
    evalWithAnswerFn h (layer pos l child ls hl) = verifyHtLayer256F h pos l child ls hl := by
  simp only [layer, verifyHtLayer256F, evalWithAnswerFn_bind, eval_prefix]
  cases verifyHtPrefixF h pos l child ls <;> rfl

def verify (pk : PublicKey) (pos payload : Nat) (child : BitVec 256) (sig : Sig) :
    OracleComp HashSpec Bool := do
  let some r0 ← layer pos 0 child (sig.ht 0) (by decide) | return false
  let some r1 ← layer pos 1 r0 (sig.ht 1) (by decide) | return false
  let some r2 ← layer pos 2 r1 (sig.ht 2) (by decide) | return false
  let some cur ← verifyPrefix pos 3 r2 (sig.ht 3) | return false
  VerifyTopIdeal.verify pk pos payload sig.topQuot cur

theorem eval_verify (h : Hash) (pk : PublicKey) (pos payload : Nat) (child : BitVec 256) (sig : Sig) :
    evalWithAnswerFn h (verify pk pos payload child sig) = (do
      let some r0 := verifyHtLayer256F h pos 0 child (sig.ht 0) (by decide) | return false
      let some r1 := verifyHtLayer256F h pos 1 r0 (sig.ht 1) (by decide) | return false
      let some r2 := verifyHtLayer256F h pos 2 r1 (sig.ht 2) (by decide) | return false
      let some cur := verifyHtPrefixF h pos 3 r2 (sig.ht 3) | return false
      return verifyTopF h pk pos payload sig.topQuot cur : Id Bool) := by
  simp only [verify, evalWithAnswerFn_bind, eval_layer]
  cases h0 : verifyHtLayer256F h pos 0 child (sig.ht 0) (by decide) with
  | none => exact evalWithAnswerFn_pure _ _
  | some r0 =>
    simp only [evalWithAnswerFn_bind, eval_layer]
    cases h1 : verifyHtLayer256F h pos 1 r0 (sig.ht 1) (by decide) with
    | none => exact evalWithAnswerFn_pure _ _
    | some r1 =>
      simp only [evalWithAnswerFn_bind, eval_layer]
      cases h2 : verifyHtLayer256F h pos 2 r1 (sig.ht 2) (by decide) with
      | none => exact evalWithAnswerFn_pure _ _
      | some r2 =>
        simp only [evalWithAnswerFn_bind, eval_prefix]
        cases h3 : verifyHtPrefixF h pos 3 r2 (sig.ht 3) with
        | none => exact evalWithAnswerFn_pure _ _
        | some cur => exact VerifyTopIdeal.eval_verify h pk pos payload sig.topQuot cur

end ShrincsGolfCandidate.F139_2846.Machine.VerifyHtIdeal
