import ShrincsGolfCandidate.F139_2846.Machine.VerifyHtIdeal

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyHtCost

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.DigitsCarry
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.VerifyHtIdeal

private theorem eval_query (h : Hash) (q : Query) : evalWithAnswerFn h (qQuery q) = h q := rfl

theorem climb_cost (h : Hash) (l : Fin 4) (lf : Nat) (ta : BitVec 64)
    (auth : Fin (htH l) → NodeM) (leaf : NodeM) (k : Nat) (hk : k ≤ htH l) :
    qBlocks h (climb l lf ta auth leaf k hk) = k ∧ Spec.hashCalls h (climb l lf ta auth leaf k hk) = k := by
  induction k with
  | zero => simp [climb]
  | succ k ih =>
    simp [climb, qBlocks_bind, Base.hashCalls_bind, ih, reqXmssNode, qBlock1, Query.blocks]

def passed (l : Fin 4) (ls : HtLayerSig l) (a : BitVec 256) : Bool :=
  wotsValidAns l a && (carrySplice l ls.authQuot (wotsPayload l a)).isSome

def guess (pos : Nat) (l : Fin 4) (child : BitVec 256) (ls : HtLayerSig l) : Query :=
  reqWotsDigest l.val (htLeafIdx pos l) ls.ctr (htTreeAddr pos l) child

private theorem afterDigest_cost (h : Hash) (pos : Nat) (l : Fin 4) (ls : HtLayerSig l) (a : BitVec 256) :
    qBlocks h (verifyAfterDigest pos l ls a) =
      (if passed l ls a then htVerifyChains l + 6 + (htH l - 1) else 0) ∧
    Spec.hashCalls h (verifyAfterDigest pos l ls a) =
      (if passed l ls a then htVerifyChains l + 1 + (htH l - 1) else 0) := by
  cases hv : wotsValidAns l a with
  | false => simp [verifyAfterDigest, passed, hv]
  | true =>
    cases hs : carrySplice l ls.authQuot (wotsPayload l a) with
    | none => simp [verifyAfterDigest, passed, hv, hs]
    | some auth0 =>
      simp only [verifyAfterDigest, passed, hv, hs, Bool.not_true, Bool.false_eq_true, if_false,
        Bool.true_and, Option.isSome_some, if_true, qBlocks_bind, Base.hashCalls_bind,
        endpoints_cost, unrankWots_sum, qBlocks_qQuery, hashCalls_qQuery, climb_cost,
        qBlocks_pure, Base.hashCalls_pure, qBlocks_map, hashCalls_map, Nat.add_zero]
      simp only [htVerifyChains, reqWotsCompress, qBlock6, Query.blocks] <;> omega

theorem prefix_cost (h : Hash) (pos : Nat) (l : Fin 4) (child : BitVec 256) (ls : HtLayerSig l) :
    let ok := passed l ls (h (guess pos l child ls))
    qBlocks h (verifyPrefix pos l child ls) = 1 + (if ok then htVerifyChains l + 6 + (htH l - 1) else 0) ∧
      Spec.hashCalls h (verifyPrefix pos l child ls) =
        1 + (if ok then htVerifyChains l + 1 + (htH l - 1) else 0) := by
  simp only [verifyPrefix, guess, qBlocks_bind, Base.hashCalls_bind, qBlocks_qQuery, hashCalls_qQuery,
    eval_query, afterDigest_cost]
  constructor <;> rfl

theorem prefix_isSome (h : Hash) (pos : Nat) (l : Fin 4) (child : BitVec 256) (ls : HtLayerSig l) :
    (evalWithAnswerFn h (verifyPrefix pos l child ls)).isSome = passed l ls (h (guess pos l child ls)) := by
  rw [eval_prefix]
  simp only [verifyHtPrefixF, guess, passed]
  generalize h (reqWotsDigest l.val (htLeafIdx pos l) ls.ctr (htTreeAddr pos l) child) = a
  cases hv : wotsValidAns l a <;> cases hs : carrySplice l ls.authQuot (wotsPayload l a) <;>
    simp [hv, hs]

theorem layer_cost (h : Hash) (pos : Nat) (l : Fin 4) (child : BitVec 256) (ls : HtLayerSig l) (hl : l ≠ 3) :
    let ok := passed l ls (h (guess pos l child ls))
    qBlocks h (layer pos l child ls hl) = 1 + (if ok then htVerifyChains l + 6 + htH l else 0) ∧
      Spec.hashCalls h (layer pos l child ls hl) = verifyHtCallsF h pos l child ls := by
  obtain ⟨hb, hc⟩ := prefix_cost h pos l child ls
  have hp := prefix_isSome h pos l child ls
  have hh := htH_pos l
  simp only [layer, qBlocks_bind, Base.hashCalls_bind, hb, hc, verifyHtCallsF, guess, passed, if_neg hl] at *
  cases hm : evalWithAnswerFn h (verifyPrefix pos l child ls) with
  | none => simp [hm, ← hp]
  | some root =>
    simp [hm, ← hp, reqXmssNode, qBlock1, Query.blocks]
    omega

theorem prefix_blocks_le (h : Hash) (pos : Nat) (l : Fin 4) (child : BitVec 256) (ls : HtLayerSig l) :
    qBlocks h (verifyPrefix pos l child ls) ≤ 1 + htVerifyChains l + 6 + (htH l - 1) := by
  rw [(prefix_cost h pos l child ls).1]
  split <;> omega

theorem layer_blocks_le (h : Hash) (pos : Nat) (l : Fin 4) (child : BitVec 256) (ls : HtLayerSig l)
    (hl : l ≠ 3) : qBlocks h (layer pos l child ls hl) ≤ 1 + htVerifyChains l + 6 + htH l := by
  rw [(layer_cost h pos l child ls hl).1]
  split <;> omega

theorem verify_blocks_le (h : Hash) (pk : PublicKey) (pos payload : Nat) (child : BitVec 256) (sig : Sig) :
    qBlocks h (verify pk pos payload child sig) ≤ 1793 := by
  have b0 := layer_blocks_le h pos 0 child (sig.ht 0) (by decide)
  simp only [verify, qBlocks_bind]
  cases h0 : evalWithAnswerFn h (layer pos 0 child (sig.ht 0) (by decide)) with
  | none => simp only [qBlocks_pure, Nat.add_zero]; exact le_trans b0 (by decide)
  | some r0 =>
    have b1 := layer_blocks_le h pos 1 r0 (sig.ht 1) (by decide)
    simp only [qBlocks_bind]
    cases h1 : evalWithAnswerFn h (layer pos 1 r0 (sig.ht 1) (by decide)) with
    | none =>
      simp only [qBlocks_pure, Nat.add_zero]
      exact le_trans (Nat.add_le_add b0 b1) (by decide)
    | some r1 =>
      have b2 := layer_blocks_le h pos 2 r1 (sig.ht 2) (by decide)
      simp only [qBlocks_bind]
      cases h2 : evalWithAnswerFn h (layer pos 2 r1 (sig.ht 2) (by decide)) with
      | none =>
        simp only [qBlocks_pure, Nat.add_zero]
        exact le_trans (Nat.add_le_add b0 (Nat.add_le_add b1 b2)) (by decide)
      | some r2 =>
        have b3 := prefix_blocks_le h pos 3 r2 (sig.ht 3)
        simp only [qBlocks_bind]
        cases h3 : evalWithAnswerFn h (verifyPrefix pos 3 r2 (sig.ht 3)) with
        | none =>
          simp only [qBlocks_pure, Nat.add_zero]
          exact le_trans (Nat.add_le_add b0 (Nat.add_le_add b1 (Nat.add_le_add b2 b3))) (by decide)
        | some cur =>
          simp only [VerifyTopIdeal.verify_cost]
          exact le_trans (Nat.add_le_add b0 (Nat.add_le_add b1
            (Nat.add_le_add b2 (Nat.add_le_add_right b3 K_bf)))) (by decide)

def calls (h : Hash) (pos : Nat) (child : BitVec 256) (sig : Sig) : Nat :=
  verifyHtCallsF h pos 0 child (sig.ht 0) +
    match verifyHtLayer256F h pos 0 child (sig.ht 0) (by decide) with
    | none => 0
    | some r0 =>
      verifyHtCallsF h pos 1 r0 (sig.ht 1) +
        match verifyHtLayer256F h pos 1 r0 (sig.ht 1) (by decide) with
        | none => 0
        | some r1 =>
          verifyHtCallsF h pos 2 r1 (sig.ht 2) +
            match verifyHtLayer256F h pos 2 r1 (sig.ht 2) (by decide) with
            | none => 0
            | some r2 =>
              verifyHtCallsF h pos 3 r2 (sig.ht 3) +
                if (verifyHtPrefixF h pos 3 r2 (sig.ht 3)).isSome then K_bf else 0

theorem verify_calls (h : Hash) (pk : PublicKey) (pos payload : Nat) (child : BitVec 256) (sig : Sig) :
    Spec.hashCalls h (verify pk pos payload child sig) = calls h pos child sig := by
  simp only [verify, calls, Base.hashCalls_bind, layer_cost, eval_layer]
  cases h0 : verifyHtLayer256F h pos 0 child (sig.ht 0) (by decide) with
  | none => rfl
  | some r0 =>
    simp only [Base.hashCalls_bind, layer_cost, eval_layer]
    cases h1 : verifyHtLayer256F h pos 1 r0 (sig.ht 1) (by decide) with
    | none => rfl
    | some r1 =>
      simp only [Base.hashCalls_bind, layer_cost, eval_layer]
      cases h2 : verifyHtLayer256F h pos 2 r1 (sig.ht 2) (by decide) with
      | none => rfl
      | some r2 =>
        simp only [Base.hashCalls_bind, prefix_cost, eval_prefix, verifyHtCallsF, passed, guess,
          if_pos (show (3 : Fin 4) = 3 from rfl), Nat.add_zero]
        cases h3 : verifyHtPrefixF h pos 3 r2 (sig.ht 3) with
        | none => rfl
        | some cur => rw [(VerifyTopIdeal.verify_cost h pk pos payload sig.topQuot cur).2]; rfl

theorem climb_bounded (l : Fin 4) (lf : Nat) (ta : BitVec 64) (auth : Fin (htH l) → NodeM)
    (leaf : NodeM) (k : Nat) (hk : k ≤ htH l) :
    AllQueriesBounded (climb l lf ta auth leaf k hk) := by
  induction k with
  | zero => trivial
  | succ k ih => exact allQueriesBounded_bind (ih _) fun _ =>
      ⟨show (0 : Nat) < 6 from by decide, fun _ => trivial⟩

private theorem afterDigest_bounded (pos : Nat) (l : Fin 4) (ls : HtLayerSig l) (a : BitVec 256) :
    AllQueriesBounded (verifyAfterDigest pos l ls a) := by
  unfold verifyAfterDigest
  split
  · trivial
  · cases h : carrySplice l ls.authQuot (wotsPayload l a) with
    | none => simp only [h]; trivial
    | some auth0 =>
      simp only [h]
      exact allQueriesBounded_bind (endpoints_bounded ..) fun _ =>
        allQueriesBounded_bind ⟨show (5 : Nat) < 6 from by decide, fun _ => trivial⟩ fun _ =>
          allQueriesBounded_bind (climb_bounded ..) fun _ => trivial

theorem prefix_bounded (pos : Nat) (l : Fin 4) (child : BitVec 256) (ls : HtLayerSig l) :
    AllQueriesBounded (verifyPrefix pos l child ls) :=
  allQueriesBounded_bind ⟨show (0 : Nat) < 6 from by decide, fun _ => trivial⟩
    (afterDigest_bounded pos l ls)

theorem layer_bounded (pos : Nat) (l : Fin 4) (child : BitVec 256) (ls : HtLayerSig l) (hl : l ≠ 3) :
    AllQueriesBounded (layer pos l child ls hl) := by
  unfold layer
  refine allQueriesBounded_bind (prefix_bounded pos l child ls) fun x => ?_
  cases x
  · trivial
  · exact ⟨show (0 : Nat) < 6 from by decide, fun _ => trivial⟩

theorem verify_bounded (pk : PublicKey) (pos payload : Nat) (child : BitVec 256) (sig : Sig) :
    AllQueriesBounded (verify pk pos payload child sig) := by
  unfold verify
  refine allQueriesBounded_bind (layer_bounded pos 0 child (sig.ht 0) (by decide)) fun x => ?_
  cases x with
  | none => trivial
  | some r0 =>
    refine allQueriesBounded_bind (layer_bounded pos 1 r0 (sig.ht 1) (by decide)) fun x => ?_
    cases x with
    | none => trivial
    | some r1 =>
      refine allQueriesBounded_bind (layer_bounded pos 2 r1 (sig.ht 2) (by decide)) fun x => ?_
      cases x with
      | none => trivial
      | some r2 =>
        refine allQueriesBounded_bind (prefix_bounded pos 3 r2 (sig.ht 3)) fun x => ?_
        cases x with
        | none => trivial
        | some cur => exact VerifyTopIdeal.verify_bounded pk pos payload sig.topQuot cur

end ShrincsGolfCandidate.F139_2846.Machine.VerifyHtCost
