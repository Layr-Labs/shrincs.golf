import ShrincsGolfCandidate.F139_2846.Machine.SignWotsPrefixes
import ShrincsGolfCandidate.F139_2846.Machine.SignHtRows

namespace ShrincsGolfCandidate.F139_2846.Machine.SignHtLeaves

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsSchedule
open ShrincsGolfCandidate.F139_2846.Machine.SignTreeIdeal

structure Leaf (l : Fin 4) where
  node : NodeM
  prefixes : Option (Fin (htL l) → NodeC)

/-- A signed leaf publishes each prefix while completing the same chains as
    an unsigned leaf. Its compression uses the completed endpoints. -/
def signedLeaf (seed : Node) (l : Fin 4) (selected : Nat) (tree : BitVec 64)
    (rank : Fin (layerCount l)) : OracleComp HashSpec (Leaf l) := do
  let ns ← SignWotsPrefixes.chains seed l selected tree rank true
  let a ← qQuery (reqWotsCompress (htL l) (htL_le_23 l) l.val selected tree (fun c => (ns c).2))
  return ⟨loNodeM a, some fun c => (ns c).1⟩

theorem eval_signedLeaf (h : Hash) (seed : Node) (l : Fin 4) (selected : Nat) (tree : BitVec 64)
    (rank : Fin (layerCount l)) :
    evalWithAnswerFn h (signedLeaf seed l selected tree rank) =
      ⟨wotsLeafF h seed l tree selected, some fun c =>
        wotsChainF h l selected c.val tree 0 (wotsSeedF h seed l tree selected c.val)
          (htW l - 1 - unrankWots l rank c)⟩ := by
  have he (c : Fin (htL l)) := SignWotsPrefixes.eval_chains h seed l selected tree rank true c
  rw [wotsLeafF_eq]
  simp only [signedLeaf, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
    show ∀ q : Query, evalWithAnswerFn h (qQuery q) = h q from fun _ => rfl, he, if_true]

theorem signedLeaf_blocks (h : Hash) (seed : Node) (l : Fin 4) (selected : Nat) (tree : BitVec 64)
    (rank : Fin (layerCount l)) :
    qBlocks h (signedLeaf seed l selected tree rank) = leafBlocks l := by
  simp only [signedLeaf, qBlocks_bind, SignWotsPrefixes.chains_cost, if_true, qBlocks_qQuery,
    show ∀ f, (reqWotsCompress (htL l) (htL_le_23 l) l.val selected tree f).blocks = 6 from fun _ => rfl,
    qBlocks_pure, Nat.add_zero]

theorem signedLeaf_bounded (seed : Node) (l : Fin 4) (selected : Nat) (tree : BitVec 64)
    (rank : Fin (layerCount l)) : AllQueriesBounded (signedLeaf seed l selected tree rank) :=
  allQueriesBounded_bind (SignWotsPrefixes.chains_bounded seed l selected tree rank true) fun _ =>
    allQueriesBounded_bind ⟨show (5 : Nat) < 6 from by decide, fun _ => trivial⟩ fun _ => trivial

/-- The signer has already queried the first authentication sibling to get
    the digest target, so the leaf sweep uses the cached node at that address. -/
def leafAt (seed : Node) (l : Fin 4) (tree : BitVec 64) (selected : Nat) (auth₀ : NodeM)
    (rank : Fin (layerCount l)) (j : Nat) : OracleComp HashSpec (Leaf l) :=
  if j = selected ^^^ 1 then pure ⟨auth₀, none⟩
  else if j = selected then signedLeaf seed l selected tree rank
  else do
    let node ← WotsSignIdeal.leaf seed l j tree
    return ⟨node, none⟩

def leaves (seed : Node) (l : Fin 4) (tree : BitVec 64) (selected : Nat) (auth₀ : NodeM)
    (rank : Fin (layerCount l)) : OracleComp HashSpec (Fin (2 ^ htH l) → Leaf l) :=
  row (leafAt seed l tree selected auth₀ rank) (2 ^ htH l) 0

theorem eval_leaf_node (h : Hash) (seed : Node) (l : Fin 4) (tree : BitVec 64)
    (selected : Nat) (auth₀ : NodeM) (rank : Fin (layerCount l))
    (ha : auth₀ = wotsLeafF h seed l tree (selected ^^^ 1)) (j : Fin (2 ^ htH l)) :
    (evalWithAnswerFn h (leaves seed l tree selected auth₀ rank) j).node =
      wotsLeafF h seed l tree j.val := by
  rw [leaves, eval_row, Nat.zero_add]
  unfold leafAt
  split
  · rename_i he
    rw [he, ← ha]
    rfl
  · split
    · rename_i he
      rw [eval_signedLeaf, he]
    · simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, WotsSignIdeal.eval_leaf]

private theorem xor_one_ne (n : Nat) : n ^^^ 1 ≠ n := by
  intro hn
  have hb := congrArg (fun x => x.testBit 0) hn
  simp at hb
  omega

theorem eval_leaf_prefixes (h : Hash) (seed : Node) (l : Fin 4) (tree : BitVec 64)
    (selected : Fin (2 ^ htH l)) (auth₀ : NodeM) (rank : Fin (layerCount l)) :
    (evalWithAnswerFn h (leaves seed l tree selected.val auth₀ rank) selected).prefixes =
      some fun c : Fin (htL l) =>
        wotsChainF h l selected.val c.val tree 0 (wotsSeedF h seed l tree selected.val c.val)
          (htW l - 1 - unrankWots l rank c) := by
  rw [leaves, eval_row, Nat.zero_add]
  unfold leafAt
  rw [if_neg (Ne.symm (xor_one_ne selected.val)), if_pos rfl, eval_signedLeaf]

private theorem row_one_skip (h : Hash) {α : Type} (f : Nat → OracleComp HashSpec α) (skip cost : Nat)
    (hf : ∀ j, qBlocks h (f j) = if j = skip then 0 else cost) (n i : Nat) :
    qBlocks h (row f n i) = (n - if i ≤ skip ∧ skip < i + n then 1 else 0) * cost := by
  induction n generalizing i with
  | zero => simp [row]
  | succ n ih =>
    simp only [row, qBlocks_bind, qBlocks_pure, Nat.add_zero, hf, ih]
    by_cases he : i = skip
    · subst skip
      simp [show ¬i + 1 ≤ i by omega]
    · by_cases hin : i + 1 ≤ skip ∧ skip < i + 1 + n
      · have ht : i ≤ skip ∧ skip < i + (n + 1) := by omega
        have hn : 1 ≤ n := by omega
        simp only [if_neg he, if_pos hin, if_pos ht, Nat.add_sub_cancel]
        calc
          cost + (n - 1) * cost = (1 + (n - 1)) * cost := by rw [Nat.add_mul, Nat.one_mul]
          _ = n * cost := by rw [show 1 + (n - 1) = n by omega]
      · have ht : ¬(i ≤ skip ∧ skip < i + (n + 1)) := by omega
        simp only [if_neg he, if_neg hin, if_neg ht, Nat.sub_zero, Nat.succ_mul, Nat.add_comm cost]

theorem leaves_blocks (h : Hash) (seed : Node) (l : Fin 4) (tree : BitVec 64)
    (selected : Fin (2 ^ htH l)) (auth₀ : NodeM) (rank : Fin (layerCount l)) :
    qBlocks h (leaves seed l tree selected.val auth₀ rank) =
      (2 ^ htH l - 1) * leafBlocks l := by
  unfold leaves
  have hskip : selected.val ^^^ 1 < 2 ^ htH l :=
    Nat.xor_lt_two_pow selected.isLt (Nat.one_lt_two_pow (htH_pos l).ne')
  rw [row_one_skip h _ (selected.val ^^^ 1) (leafBlocks l) ?_]
  · simp [hskip]
  · intro j
    by_cases hj : j = selected.val ^^^ 1
    · simp [leafAt, hj]
    · by_cases hs : j = selected.val
      · rw [leafAt, if_neg hj, if_pos hs, if_neg hj, signedLeaf_blocks]
      · simp only [leafAt, if_neg hj, if_neg hs, qBlocks_bind, qBlocks_pure, Nat.add_zero,
          (WotsSignIdeal.leaf_cost h seed l j tree).1]

theorem leaves_bounded (seed : Node) (l : Fin 4) (tree : BitVec 64)
    (selected : Nat) (auth₀ : NodeM) (rank : Fin (layerCount l)) :
    AllQueriesBounded (leaves seed l tree selected auth₀ rank) := by
  refine row_bounded _ _ _ fun j _ _ => ?_
  unfold leafAt
  split
  · trivial
  · split
    · exact signedLeaf_bounded seed l selected tree rank
    · exact allQueriesBounded_bind (leaf_bounded seed l j tree) fun _ => trivial

end ShrincsGolfCandidate.F139_2846.Machine.SignHtLeaves
