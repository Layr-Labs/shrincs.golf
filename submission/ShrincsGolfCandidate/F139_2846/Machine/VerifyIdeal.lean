import ShrincsGolfCandidate.F139_2846.Machine.VerifyBgsIdeal
import ShrincsGolfCandidate.F139_2846.Machine.VerifyHtCost

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyIdeal

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Wire
open ShrincsGolfCandidate.F139_2846.Machine.Base

private theorem eval_query (h : Hash) (q : Query) : evalWithAnswerFn h (qQuery q) = h q := rfl

def afterMessage (pk : PublicKey) (sig : Sig) (a : BitVec 256) : OracleComp HashSpec Bool := do
  if !hmsgValid a then return false
  let d := decodeHMsg a
  let r ← VerifyBgsIdeal.verify d sig.toBgsSig
  VerifyHtIdeal.verify pk d.pos.val (hmsgPayload a) r sig

def verify (msg : Message) (pk : PublicKey) (sig : Sig) : OracleComp HashSpec Bool :=
  if !sig.validTail then pure false else qQuery (reqHMsgFolded sig.salt msg) >>= afterMessage pk sig

def verifyWire (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) : OracleComp HashSpec Bool :=
  verify msg pk (WireCodec.decodeSig raw)

theorem eval_verify (h : Hash) (msg : Message) (pk : PublicKey) (sig : Sig) :
    evalWithAnswerFn h (verify msg pk sig) = verifyStructF h pk msg sig := by
  let a := h (reqHMsgFolded sig.salt msg)
  cases hv : sig.validTail with
  | false => simp [verify, verifyStructF, hv]
  | true =>
    simp only [verify, verifyStructF, afterMessage, hv, Bool.not_true, Bool.false_eq_true, if_false,
      evalWithAnswerFn_bind, eval_query]
    change evalWithAnswerFn h (if !hmsgValid a then pure false else _) = _
    cases hh : hmsgValid a with
    | false => simp only [hh, Bool.not_false, if_true, evalWithAnswerFn_pure]; rfl
    | true =>
      simp only [hh, Bool.not_true, Bool.false_eq_true, if_false, evalWithAnswerFn_bind,
        VerifyBgsIdeal.eval_verify, VerifyHtIdeal.eval_verify]
      rfl

theorem eval_verifyWire (h : Hash) (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) :
    evalWithAnswerFn h (verifyWire msg pk raw) = verifyWireF h pk msg raw :=
  eval_verify h msg pk (WireCodec.decodeSig raw)

private theorem blocks_afterMessage (h : Hash) (pk : PublicKey) (sig : Sig) (a : BitVec 256) :
    qBlocks h (afterMessage pk sig a) ≤ 2333 := by
  unfold afterMessage
  split
  · exact Nat.zero_le _
  · simp only [qBlocks_bind, VerifyBgsIdeal.verify_cost, VerifyBgsIdeal.eval_verify]
    exact Nat.add_le_add_left (VerifyHtCost.verify_blocks_le h pk (decodeHMsg a).pos.val
      (hmsgPayload a) (bgsVerifySigF h (decodeHMsg a) sig.toBgsSig) sig) 540

theorem blocks_verify (h : Hash) (msg : Message) (pk : PublicKey) (sig : Sig) :
    qBlocks h (verify msg pk sig) ≤ VERIFY_COMPS := by
  unfold verify
  split
  · exact Nat.zero_le _
  · simp only [qBlocks_bind, qBlocks_qQuery, eval_query]
    exact Nat.add_le_add_left (blocks_afterMessage h pk sig (h (reqHMsgFolded sig.salt msg))) 1

theorem blocks_verifyWire (h : Hash) (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) :
    qBlocks h (verifyWire msg pk raw) ≤ VERIFY_COMPS :=
  blocks_verify h msg pk (WireCodec.decodeSig raw)

private theorem callsHt_eq (h : Hash) (pos : Nat) (child : BitVec 256) (sig : Sig) :
    1 + 540 + VerifyHtCost.calls h pos child sig = (Id.run do
      let bill := 1 + 540 + verifyHtCallsF h pos 0 child (sig.ht 0)
      let some r0 := verifyHtLayer256F h pos 0 child (sig.ht 0) (by decide) | return bill
      let bill := bill + verifyHtCallsF h pos 1 r0 (sig.ht 1)
      let some r1 := verifyHtLayer256F h pos 1 r0 (sig.ht 1) (by decide) | return bill
      let bill := bill + verifyHtCallsF h pos 2 r1 (sig.ht 2)
      let some r2 := verifyHtLayer256F h pos 2 r1 (sig.ht 2) (by decide) | return bill
      let bill := bill + verifyHtCallsF h pos 3 r2 (sig.ht 3)
      let some _ := verifyHtPrefixF h pos 3 r2 (sig.ht 3) | return bill
      return bill + DigitsCarry.K_bf) := by
  unfold VerifyHtCost.calls
  cases h0 : verifyHtLayer256F h pos 0 child (sig.ht 0) (by decide) with
  | none => simp
  | some r0 =>
    cases h1 : verifyHtLayer256F h pos 1 r0 (sig.ht 1) (by decide) with
    | none => simp [h0, h1, Nat.add_assoc]
    | some r1 =>
      cases h2 : verifyHtLayer256F h pos 2 r1 (sig.ht 2) (by decide) with
      | none => simp [h0, h1, h2, Nat.add_assoc]
      | some r2 =>
        cases h3 : verifyHtPrefixF h pos 3 r2 (sig.ht 3) <;> simp [h0, h1, h2, h3, Nat.add_assoc]

theorem calls_verify (h : Hash) (msg : Message) (pk : PublicKey) (sig : Sig) :
    Spec.hashCalls h (verify msg pk sig) = verifyCallsF h msg sig := by
  cases ht : sig.validTail with
  | false => simp [verify, verifyCallsF, ht]
  | true =>
    simp only [verify, verifyCallsF, ht, Bool.not_true, Bool.false_eq_true, if_false,
      Base.hashCalls_bind, hashCalls_qQuery, eval_query, afterMessage]
    by_cases ha : hmsgValid (h (reqHMsgFolded sig.salt msg)) = true
    · simp only [ha, Bool.not_true, Bool.false_eq_true, if_false, Base.hashCalls_bind,
        VerifyBgsIdeal.verify_cost, VerifyBgsIdeal.eval_verify, VerifyHtCost.verify_calls]
      rw [← Nat.add_assoc]
      exact callsHt_eq h _ _ sig
    · have hFalse : hmsgValid (h (reqHMsgFolded sig.salt msg)) = false :=
        Bool.eq_false_iff.mpr ha
      simp only [hFalse, Bool.not_false, if_true, Base.hashCalls_pure, Nat.add_zero]
      rfl

theorem calls_verifyWire (h : Hash) (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) :
    Spec.hashCalls h (verifyWire msg pk raw) = verifyWireCallsF h msg raw :=
  calls_verify h msg pk (WireCodec.decodeSig raw)

attribute [local irreducible] AllQueriesBounded VerifyBgsIdeal.verify VerifyHtIdeal.verify in
private theorem afterMessage_bounded (pk : PublicKey) (sig : Sig) (a : BitVec 256) :
    AllQueriesBounded (afterMessage pk sig a) := by
  unfold afterMessage
  split
  · exact allQueriesBounded_pure false
  · exact allQueriesBounded_bind (VerifyBgsIdeal.verify_bounded (decodeHMsg a) sig.toBgsSig) fun r =>
      VerifyHtCost.verify_bounded pk (decodeHMsg a).pos.val (hmsgPayload a) r sig

theorem verify_bounded (msg : Message) (pk : PublicKey) (sig : Sig) :
    AllQueriesBounded (verify msg pk sig) := by
  unfold verify
  split
  · trivial
  · exact allQueriesBounded_bind ⟨show (0 : Nat) < 6 from by decide, fun _ => trivial⟩
      (afterMessage_bounded pk sig)

theorem wire_bounded (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) :
    AllQueriesBounded (verifyWire msg pk raw) :=
  verify_bounded msg pk (WireCodec.decodeSig raw)

end ShrincsGolfCandidate.F139_2846.Machine.VerifyIdeal
