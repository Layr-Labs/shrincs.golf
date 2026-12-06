import ShrincsGolfCandidate.F139_2846.Machine.VerifyBgsRound

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyBgsIdeal

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.VerifyBgsRound

private theorem eval_query (h : Hash) (q : Query) : evalWithAnswerFn h (qQuery q) = h q := rfl

private def topRequest (ta : BitVec 64) (u k : Nat) (cur sib : NodeM) : Query :=
  let idx := u / 2 ^ (k + 1)
  let p := ordered idx cur sib
  reqBgsTopMerge (3 - k) (idx / 2) ta p.1 p.2

def top (ta : BitVec 64) (u : Fin 32) (sibling0 : NodeC) (siblings : Fin 4 → NodeM)
    (leaf : NodeC) : OracleComp HashSpec (BitVec 256) := do
  let p := ordered u.val leaf sibling0
  let a ← qQuery (reqBgsTopMerge4 (u.val / 2) ta p.1 p.2)
  let a ← qQuery (topRequest ta u.val 0 (loNodeM a) (siblings 0))
  let a ← qQuery (topRequest ta u.val 1 (loNodeM a) (siblings 1))
  let a ← qQuery (topRequest ta u.val 2 (loNodeM a) (siblings 2))
  qQuery (topRequest ta u.val 3 (loNodeM a) (siblings 3))

theorem eval_top (h : Hash) (ta : BitVec 64) (u : Fin 32) (sibling0 : NodeC)
    (siblings : Fin 4 → NodeM) (leaf : NodeC) :
    evalWithAnswerFn h (top ta u sibling0 siblings leaf) =
      bgsVerifyTopClimbF h ta u.val sibling0 siblings leaf := by
  have hp : u.val / 16 / 2 = 0 := by have := u.isLt; omega
  simp only [top, topRequest, bgsVerifyTopClimbF, evalWithAnswerFn_bind, eval_query,
    ordered, show 2 ^ (3 + 1) = 16 from rfl, hp]
  rfl

theorem top_cost (h : Hash) (ta : BitVec 64) (u : Fin 32) (sibling0 : NodeC)
    (siblings : Fin 4 → NodeM) (leaf : NodeC) :
    qBlocks h (top ta u sibling0 siblings leaf) = 5 ∧
      Spec.hashCalls h (top ta u sibling0 siblings leaf) = 5 :=
  ⟨rfl, rfl⟩

theorem top_bounded (ta : BitVec 64) (u : Fin 32) (sibling0 : NodeC)
    (siblings : Fin 4 → NodeM) (leaf : NodeC) : AllQueriesBounded (top ta u sibling0 siblings leaf) :=
  ⟨show (0 : Nat) < 6 from by decide, fun _ => ⟨show (0 : Nat) < 6 from by decide, fun _ => ⟨show (0 : Nat) < 6 from by decide, fun _ =>
    ⟨show (0 : Nat) < 6 from by decide, fun _ => ⟨show (0 : Nat) < 6 from by decide, fun _ => trivial⟩⟩⟩⟩⟩

private def follow : List (NodeC → OracleComp HashSpec NodeC) → NodeC → OracleComp HashSpec NodeC
  | [], c => pure c
  | step :: steps, c => step c >>= follow steps

private def remainingRounds (d : HMsgDecoded) (s : BgsSig) :
    List (NodeC → OracleComp HashSpec NodeC) :=
  let ta := BitVec.ofNat 64 d.pos.val
  let ow (i : Fin 12) := (bgsOwner d i).addr
  let lf (i : Fin 11) := (d.edges11 i).val
  [
    climbGL4 ta 10 (ow 10) (lf 10) (rglDigit (d.rkGL 8)) (s.bgsLo 4),
    climbGL4 ta 9 (ow 9) (lf 9) (rglDigit (d.rkGL 7)) (s.bgsLo 3),
    climbGL4 ta 8 (ow 8) (lf 8) (rglDigit (d.rkGL 6)) (s.bgsLo 2),
    climbGL4 ta 7 (ow 7) (lf 7) (rglDigit (d.rkGL 5)) (s.bgsLo 1),
    climbGL4 ta 6 (ow 6) (lf 6) (rglDigit (d.rkGL 4)) (s.bgsLo 0),
    climbG4 ta (ow 5) (lf 5) (rgDigit d.rkG5) s.bgs5,
    climbGL4 ta 4 (ow 4) (lf 4) (rglDigit (d.rkGL 3)) (s.bgsHi 3),
    climbGL4 ta 3 (ow 3) (lf 3) (rglDigit (d.rkGL 2)) (s.bgsHi 2),
    climbGL4 ta 2 (ow 2) (lf 2) (rglDigit (d.rkGL 1)) (s.bgsHi 1),
    climbGL4 ta 1 (ow 1) (lf 1) (rglDigit (d.rkGL 0)) (s.bgsHi 0),
    climbGL4 ta 0 d.uInit.val (lf 0) (r0Digit d.rk0) s.bgs0
  ]

/-- Verify rounds in descending address order using the decoded digits and signed edge nodes. -/
def verify (d : HMsgDecoded) (s : BgsSig) : OracleComp HashSpec (BitVec 256) := do
  let ta := BitVec.ofNat 64 d.pos.val
  let c ← climbG3 ta (bgsOwner d 11).addr d.edge11.val (rlDigit d.rkL) s.bgsL
  let c ← follow (remainingRounds d s) c
  top ta d.uInit s.uPath0 s.uPath c

theorem eval_verify (h : Hash) (d : HMsgDecoded) (s : BgsSig) :
    evalWithAnswerFn h (verify d s) = bgsVerifySigF h d s := by
  simp only [verify, remainingRounds, follow, evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_climbGL4, eval_climbG4, eval_climbG3, eval_top]
  rfl

theorem verify_cost (h : Hash) (d : HMsgDecoded) (s : BgsSig) :
    qBlocks h (verify d s) = 540 ∧ Spec.hashCalls h (verify d s) = 540 := by
  simp only [verify, remainingRounds, follow, qBlocks_bind, qBlocks_pure, Base.hashCalls_pure, Nat.add_zero, Base.hashCalls_bind, climbGL4_cost, climbG4_cost, climbG3_cost,
    top_cost, r0Digit_sum, rglDigit_sum, rgDigit_sum, rlDigit_sum]
  constructor <;> decide

private theorem follow_bounded (steps : List (NodeC → OracleComp HashSpec NodeC))
    (hsteps : ∀ step ∈ steps, ∀ c, AllQueriesBounded (step c)) (c : NodeC) :
    AllQueriesBounded (follow steps c) := by
  induction steps generalizing c with
  | nil => exact allQueriesBounded_pure c
  | cons step steps ih =>
    exact allQueriesBounded_bind (hsteps step (by simp) c) fun next =>
      ih (fun f hf => hsteps f (List.mem_cons_of_mem _ hf)) next

attribute [local irreducible] AllQueriesBounded climbGL4 climbG4 climbG3 top

set_option maxHeartbeats 800000 in
private theorem remainingRounds_bounded (d : HMsgDecoded) (s : BgsSig) (c : NodeC) :
    AllQueriesBounded (follow (remainingRounds d s) c) := by
  refine follow_bounded (remainingRounds d s) ?_ c
  intro step hStep next
  simp only [remainingRounds, List.mem_cons, List.not_mem_nil, or_false] at hStep
  rcases hStep with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact climbGL4_bounded .. | exact climbG4_bounded ..

set_option maxHeartbeats 800000 in
theorem verify_bounded (d : HMsgDecoded) (s : BgsSig) : AllQueriesBounded (verify d s) :=
  let ta := BitVec.ofNat 64 d.pos.val
  let first := climbG3 ta (bgsOwner d 11).addr d.edge11.val (rlDigit d.rkL) s.bgsL
  let last := top ta d.uInit s.uPath0 s.uPath
  @allQueriesBounded_bind NodeC (BitVec 256) first (fun c => follow (remainingRounds d s) c >>= last)
    (climbG3_bounded ta (bgsOwner d 11).addr d.edge11.val (rlDigit d.rkL) s.bgsL) fun c =>
      @allQueriesBounded_bind NodeC (BitVec 256) (follow (remainingRounds d s) c) last
        (remainingRounds_bounded d s c) (top_bounded ta d.uInit s.uPath0 s.uPath)

end ShrincsGolfCandidate.F139_2846.Machine.VerifyBgsIdeal
