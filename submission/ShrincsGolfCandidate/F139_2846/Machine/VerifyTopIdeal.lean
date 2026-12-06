import ShrincsGolfCandidate.F139_2846.Machine.Base

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyTopIdeal

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.DigitsCarry
open ShrincsGolfCandidate.F139_2846.Machine.Base

def request (pos payload : Nat) (q : Fin qTopCap) (cur : NodeM) (b : Fin K_bf) : Query :=
  let full := topCandidateNat q b payload
  let sibling := nodeMOfNat (if full < M_A then full else 0)
  let pair := ordered (pos / 2 ^ 36) cur sibling
  reqXmssNode 3 8 0 0#64 pair.1 pair.2

def loop (pk : PublicKey) (pos payload : Nat) (q : Fin qTopCap) (cur : NodeM) :
    List (Fin K_bf) → OracleComp HashSpec Bool
  | [] => pure false
  | b :: rest => do
    let a ← qQuery (request pos payload q cur b)
    let accepted ← loop pk pos payload q cur rest
    pure (accepted || (decide (topCandidateNat q b payload < M_A) &&
      decide (packNode16 (loNode a) = pk)))

/-- Always query every top merge, including candidates outside the node range. -/
def verify (pk : PublicKey) (pos payload : Nat) (q : Fin qTopCap) (cur : NodeM) :
    OracleComp HashSpec Bool :=
  loop pk pos payload q cur (List.finRange K_bf)

private theorem eval_loop (h : Hash) (pk : PublicKey) (pos payload : Nat)
    (q : Fin qTopCap) (cur : NodeM) (bs : List (Fin K_bf)) :
    evalWithAnswerFn h (loop pk pos payload q cur bs) =
      (bs.map (verifyTopCandidateF h pk pos payload q cur)).any id := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    have hQuery : evalWithAnswerFn h (qQuery (request pos payload q cur b)) =
        h (request pos payload q cur b) := rfl
    simp only [loop, evalWithAnswerFn_bind, evalWithAnswerFn_pure, hQuery, ih, List.map_cons,
      List.any_cons, id_eq]
    rw [Bool.or_comm]
    rfl

theorem eval_verify (h : Hash) (pk : PublicKey) (pos payload : Nat)
    (q : Fin qTopCap) (cur : NodeM) :
    evalWithAnswerFn h (verify pk pos payload q cur) = verifyTopF h pk pos payload q cur :=
  eval_loop h pk pos payload q cur (List.finRange K_bf)

private theorem loop_cost (h : Hash) (pk : PublicKey) (pos payload : Nat)
    (q : Fin qTopCap) (cur : NodeM) (bs : List (Fin K_bf)) :
    qBlocks h (loop pk pos payload q cur bs) = bs.length ∧
      Spec.hashCalls h (loop pk pos payload q cur bs) = bs.length := by
  induction bs with
  | nil => simp [loop]
  | cons b rest ih =>
    simp [loop, qBlocks_bind, Base.hashCalls_bind, ih, request, reqXmssNode, qBlock1, Query.blocks,
      Nat.add_comm]

theorem verify_cost (h : Hash) (pk : PublicKey) (pos payload : Nat)
    (q : Fin qTopCap) (cur : NodeM) :
    qBlocks h (verify pk pos payload q cur) = K_bf ∧
      Spec.hashCalls h (verify pk pos payload q cur) = K_bf := by
  simpa only [verify, show (List.finRange K_bf).length = K_bf from by decide] using
    loop_cost h pk pos payload q cur (List.finRange K_bf)

private theorem loop_bounded (pk : PublicKey) (pos payload : Nat)
    (q : Fin qTopCap) (cur : NodeM) (bs : List (Fin K_bf)) :
    AllQueriesBounded (loop pk pos payload q cur bs) := by
  induction bs with
  | nil => trivial
  | cons b rest ih =>
    exact allQueriesBounded_bind ⟨show (0 : Nat) < 6 from by decide, fun _ => trivial⟩ fun _ =>
      allQueriesBounded_bind ih fun _ => trivial

theorem verify_bounded (pk : PublicKey) (pos payload : Nat) (q : Fin qTopCap) (cur : NodeM) :
    AllQueriesBounded (verify pk pos payload q cur) :=
  loop_bounded pk pos payload q cur _

end ShrincsGolfCandidate.F139_2846.Machine.VerifyTopIdeal
