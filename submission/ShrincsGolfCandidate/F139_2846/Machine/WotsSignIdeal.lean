import ShrincsGolfCandidate.F139_2846.Machine.WotsSeedIdeal
import ShrincsGolfCandidate.F139_2846.Machine.VerifyHtIdeal

namespace ShrincsGolfCandidate.F139_2846.Machine.WotsSignIdeal

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Base

private theorem eval_query (h : Hash) (q : Query) : evalWithAnswerFn h (qQuery q) = h q := rfl

/-- Build a complete leaf from the paired answers and its single extension answer. -/
def leaf (seed : Node) (l : Fin 4) (lf : Nat) (tree : BitVec 64) : OracleComp HashSpec NodeM := do
  let seeds ← WotsSeedIdeal.seeds seed l lf tree
  let ends ← VerifyHtIdeal.endpoints l lf tree (htL l) (fun _ => htW l - 1) seeds
  let a ← qQuery (reqWotsCompress (htL l) (htL_le_23 l) l.val lf tree ends)
  return loNodeM a

theorem eval_leaf (h : Hash) (seed : Node) (l : Fin 4) (lf : Nat) (tree : BitVec 64) :
    evalWithAnswerFn h (leaf seed l lf tree) = wotsLeafF h seed l tree lf := by
  have hEnds : evalWithAnswerFn h (VerifyHtIdeal.endpoints l lf tree (htL l) (fun _ => htW l - 1)
      (evalWithAnswerFn h (WotsSeedIdeal.seeds seed l lf tree))) =
      fun i : Fin (htL l) => wotsChainF h l lf i.val tree 0 (wotsSeedF h seed l tree lf i.val) (htW l - 1) := by
    funext i
    rw [VerifyHtIdeal.eval_endpoints, Nat.sub_self, WotsSeedIdeal.eval_seeds]
  rw [wotsLeafF_eq]
  simp only [leaf, evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_query, hEnds]

theorem leaf_cost (h : Hash) (seed : Node) (l : Fin 4) (lf : Nat) (tree : BitVec 64) :
    let calls := (htL l + 1) / 2 + 1 + htL l * (htW l - 1)
    qBlocks h (leaf seed l lf tree) = calls + 6 ∧
      Spec.hashCalls h (leaf seed l lf tree) = calls + 1 := by
  simp [leaf, qBlocks_bind, Base.hashCalls_bind, WotsSeedIdeal.seeds_cost,
    VerifyHtIdeal.endpoints_cost, reqWotsCompress, qBlock6, Query.blocks, Nat.add_assoc]

def subtree (seed : Node) (l : Fin 4) (tree : BitVec 64) : Nat → Nat → OracleComp HashSpec NodeM
  | 0, lf => leaf seed l lf tree
  | k + 1, p => do
    let a ← subtree seed l tree k (2 * p)
    let b ← subtree seed l tree k (2 * p + 1)
    let r ← qQuery (reqXmssNode l.val (k + 1) p tree a b)
    return loNodeM r

theorem eval_subtree (h : Hash) (seed : Node) (l : Fin 4) (tree : BitVec 64) (k p : Nat) :
    evalWithAnswerFn h (subtree seed l tree k p) = xmssNodeMF h seed l tree k p := by
  induction k generalizing p with
  | zero => exact eval_leaf h seed l p tree
  | succ k ih =>
    simp only [subtree, xmssNodeMF, evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_query, ih]

/-- The up-front signing tree keeps both halves for the folded message search. -/
def topHalves (seed : Node) : OracleComp HashSpec (NodeM × NodeM) := do
  let left ← subtree seed 3 0#64 7 0
  let right ← subtree seed 3 0#64 7 1
  let _ ← qQuery (reqXmssNode 3 8 0 0#64 left right)
  return (left, right)

theorem eval_topHalves (h : Hash) (seed : Node) :
    evalWithAnswerFn h (topHalves seed) = (topHalfF h seed 0, topHalfF h seed 1) := by
  simp only [topHalves, topHalfF, evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_subtree]

/-- Try folded salts in order and retain the answer that selects the message position. -/
def search (salt : Salt) (msg : Message) (t₀ t₁ : Fin BGS_T_MSG) :
    Nat → Nat → OracleComp HashSpec (Option (Nat × BitVec 256))
  | 0, _ => pure none
  | n + 1, i => do
    let a ← qQuery (reqHMsgFolded (foldSalt salt i) msg)
    if hmsgAcceptFor t₀ t₁ a then return some (i, a)
    search salt msg t₀ t₁ n (i + 1)

theorem eval_search (h : Hash) (salt : Salt) (msg : Message) (t₀ t₁ : Fin BGS_T_MSG)
    (n i : Nat) :
    let a := fun k => h (reqHMsgFolded (foldSalt salt k) msg)
    evalWithAnswerFn h (search salt msg t₀ t₁ n i) =
      (findCtrAux (fun k => hmsgAcceptFor t₀ t₁ (a k)) n i).map (fun k => (k, a k)) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [search, findCtrAux, evalWithAnswerFn_bind, eval_query]
    by_cases h : hmsgAcceptFor t₀ t₁ (h (reqHMsgFolded (foldSalt salt i) msg)) = true
    · simp [h, evalWithAnswerFn_pure]
    · simp [h, ih]

theorem search_cost (h : Hash) (salt : Salt) (msg : Message) (t₀ t₁ : Fin BGS_T_MSG)
    (n i : Nat) :
    let spent := findCtrSteps (fun k => hmsgAcceptFor t₀ t₁ (h (reqHMsgFolded (foldSalt salt k) msg))) n i
    qBlocks h (search salt msg t₀ t₁ n i) = spent ∧
      Spec.hashCalls h (search salt msg t₀ t₁ n i) = spent := by
  induction n generalizing i with
  | zero => simp [search, findCtrSteps]
  | succ n ih =>
    simp only [search, findCtrSteps, qBlocks_bind, Base.hashCalls_bind, eval_query, qBlocks_qQuery,
      Base.hashCalls_qQuery, show (reqHMsgFolded (foldSalt salt i) msg).blocks = 1 from rfl]
    by_cases h : hmsgAcceptFor t₀ t₁ (h (reqHMsgFolded (foldSalt salt i) msg)) = true <;>
      simp [h, ih]

theorem search_bounded (salt : Salt) (msg : Message) (t₀ t₁ : Fin BGS_T_MSG) (n i : Nat) :
    AllQueriesBounded (search salt msg t₀ t₁ n i) := by
  induction n generalizing i with
  | zero => trivial
  | succ n ih =>
    refine allQueriesBounded_bind ⟨show (0 : Nat) < 6 from by decide, fun _ => trivial⟩ fun a => ?_
    split
    · trivial
    · exact ih _


end ShrincsGolfCandidate.F139_2846.Machine.WotsSignIdeal
