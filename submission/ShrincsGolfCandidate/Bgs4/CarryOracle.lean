import ShrincsGolfCandidate.Bgs4.BudgetsQueries
import ShrincsGolfCandidate.Bgs4.HMsgCarry

namespace ShrincsGolfCandidate.Bgs4.CarryOracle

open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.Bgs4
open Scheme Wire Codebook Budgets

/-- A deterministic per-key change of coordinates on H_MSG answers only. -/
def twistHash (nodes : HMsgCarry.TopPair) (h : Hash) : Hash := fun q =>
  if queryTag q = TAG_H_MSG then HMsgCarry.twist nodes (h q) else h q

@[simp] theorem twistHash_hmsg (nodes : HMsgCarry.TopPair) (h : Hash) (r : RVal) (msg : Message) :
    twistHash nodes h (wireHMsg r msg) = HMsgCarry.twist nodes (h (wireHMsg r msg)) := by
  simp only [twistHash, queryTag_wireHMsg, if_true]

theorem twistHash_other (nodes : HMsgCarry.TopPair) (h : Hash) (q : Query)
    (hq : queryTag q ≠ TAG_H_MSG) : twistHash nodes h q = h q := by
  simp only [twistHash, hq, if_false]

theorem eval_other {α : Type} (nodes : HMsgCarry.TopPair) (h : Hash) (p : OracleComp HashSpec α)
    (hp : OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG) p) :
    evalWithAnswerFn (twistHash nodes h) p = evalWithAnswerFn h p :=
  evalWithAnswerFn_congr_of_onlyQueries hp (twistHash_other nodes h)

theorem eval_t01 {α : Type} (nodes : HMsgCarry.TopPair) (h : Hash) (p : OracleComp HashSpec α)
    (hp : OnlyQueries (fun q => queryTag q < 2) p) :
    evalWithAnswerFn (twistHash nodes h) p = evalWithAnswerFn h p :=
  eval_other nodes h p (onlyQueries_mono (fun q hq => by unfold TAG_H_MSG; omega) hp)

theorem eval_bgsSignFtsM (nodes : HMsgCarry.TopPair) (h : Hash) (seed : BitVec 128) (gd : GoodDigest) :
    evalWithAnswerFn (twistHash nodes h) (bgsSignFtsM seed gd) = evalWithAnswerFn h (bgsSignFtsM seed gd) :=
  eval_t01 nodes h _ (onlyQueries_bgsSignFtsM seed gd)

theorem only_search (l tree leaf : Nat) (cur : Node × Node) (target fuel ctr : Nat) :
    OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG)
      (resSearch (fun c => wireHWots l tree leaf c cur.1 cur.2) (decodeHWotsCarry l) target (htWireRadix l) HT_CANDS fuel ctr 0) := by
  suffices h : ∀ fuel r j, OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG)
      (resSearch (fun c => wireHWots l tree leaf c cur.1 cur.2)
        (decodeHWotsCarry l) target (htWireRadix l) HT_CANDS fuel r j) from h fuel ctr 0
  intro fuel
  induction fuel with
  | zero => intros; exact onlyQueries_pure _ _
  | succ fuel ih =>
    intro r j
    unfold resSearch
    by_cases hr : r < htWireRadix l
    · rw [if_pos hr]
      apply onlyQueries_bind
      · rw [onlyQueries_hQuery, queryTag_wireHWots]; decide
      · intro ans
        cases decodeHWotsCarry l ans with
        | none =>
          dsimp only
          split_ifs <;> exact ih _ _
        | some vc =>
          rcases vc with ⟨v,c⟩
          dsimp only
          split_ifs
          · exact onlyQueries_pure _ _
          · exact ih _ _
    · rw [if_neg hr]
      exact onlyQueries_pure _ _

theorem eval_search (nodes : HMsgCarry.TopPair) (h : Hash) (l tree leaf : Nat)
    (cur : Node × Node) (target fuel ctr : Nat) :
    evalWithAnswerFn (twistHash nodes h)
        (resSearch (fun c => wireHWots l tree leaf c cur.1 cur.2) (decodeHWotsCarry l) target (htWireRadix l) HT_CANDS fuel ctr 0) =
      evalWithAnswerFn h
        (resSearch (fun c => wireHWots l tree leaf c cur.1 cur.2) (decodeHWotsCarry l) target (htWireRadix l) HT_CANDS fuel ctr 0) :=
  eval_other nodes h _ (only_search l tree leaf cur target fuel ctr)

theorem only_signHtLoop (seed : BitVec 128) : ∀ rem pos cur s1s oths auths ctrs,
    OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG) (signHtLoop seed rem pos cur s1s oths auths ctrs) := by
  intro rem
  induction rem with
  | zero => intros; exact onlyQueries_pure _ _
  | succ rem ih =>
    intro pos cur s1s oths auths ctrs
    unfold signHtLoop
    apply onlyQueries_bind (onlyQueries_mono (fun q hq => by unfold TAG_H_MSG; omega)
      (onlyQueries_sibLeafM _ _ _ _))
    intro sibAns
    apply onlyQueries_bind (only_search _ _ _ _ _ _ _)
    intro found
    cases found with
    | none => exact onlyQueries_pure _ _
    | some hit =>
      apply onlyQueries_bind (onlyQueries_mono (fun q hq => by unfold TAG_H_MSG; omega)
        (onlyQueries_htLayerSignM _ _ _ _ _))
      intro res
      exact ih _ _ _ _ _ _

theorem only_signHtLoopE (seed : BitVec 128) : ∀ rem pos cur s1s oths auths ctrs,
    OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG) (signHtLoopE seed rem pos cur s1s oths auths ctrs) := by
  intro rem
  induction rem with
  | zero => intros; exact onlyQueries_pure _ _
  | succ rem ih =>
    intro pos cur s1s oths auths ctrs
    unfold signHtLoopE
    apply onlyQueries_bind (onlyQueries_mono (fun q hq => by unfold TAG_H_MSG; omega)
      (onlyQueries_sibLeafM _ _ _ _))
    intro sibAns
    apply onlyQueries_bind (only_search _ _ _ _ _ _ _)
    intro found
    cases found with
    | none => exact onlyQueries_pure _ _
    | some hit =>
      apply onlyQueries_bind (onlyQueries_mono (fun q hq => by unfold TAG_H_MSG; omega)
        (onlyQueries_htLayerSignM _ _ _ _ _))
      intro res
      exact ih _ _ _ _ _ _

end ShrincsGolfCandidate.Bgs4.CarryOracle
