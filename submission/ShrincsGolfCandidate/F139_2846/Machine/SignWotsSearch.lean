import ShrincsGolfCandidate.F139_2846.Machine.Base

namespace ShrincsGolfCandidate.F139_2846.Machine.SignWotsSearch

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Base

private theorem eval_query (h : Hash) (q : Query) : evalWithAnswerFn h (qQuery q) = h q := rfl

/-- Return the first accepted counter and its raw digest answer. -/
def search (l : Fin 4) (lf : Nat) (tree : BitVec 64) (child : BitVec 256) (target : Nat) :
    Nat → Nat → OracleComp HashSpec (Option (Nat × BitVec 256))
  | 0, _ => pure none
  | n + 1, i => do
    let a ← qQuery (reqWotsDigest l.val lf i tree child)
    if wotsAcceptAns l a target then return some (i, a)
    search l lf tree child target n (i + 1)

theorem eval_search (h : Hash) (l : Fin 4) (lf : Nat) (tree : BitVec 64)
    (child : BitVec 256) (target n i : Nat) :
    let a := fun k => h (reqWotsDigest l.val lf k tree child)
    evalWithAnswerFn h (search l lf tree child target n i) =
      (findCtrAux (fun k => wotsAcceptAns l (a k) target) n i).map (fun k => (k, a k)) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [search, findCtrAux, evalWithAnswerFn_bind, eval_query]
    by_cases ha : wotsAcceptAns l (h (reqWotsDigest l.val lf i tree child)) target = true
    · simp [ha, evalWithAnswerFn_pure]
    · simp [ha, ih]

theorem search_cost (h : Hash) (l : Fin 4) (lf : Nat) (tree : BitVec 64)
    (child : BitVec 256) (target n i : Nat) :
    let spent := findCtrSteps (fun k => wotsAcceptAns l (h (reqWotsDigest l.val lf k tree child)) target) n i
    qBlocks h (search l lf tree child target n i) = spent ∧
      Spec.hashCalls h (search l lf tree child target n i) = spent := by
  induction n generalizing i with
  | zero => simp [search, findCtrSteps]
  | succ n ih =>
    simp only [search, findCtrSteps, qBlocks_bind, Base.hashCalls_bind, eval_query, qBlocks_qQuery,
      Base.hashCalls_qQuery, show (reqWotsDigest l.val lf i tree child).blocks = 1 from rfl]
    by_cases ha : wotsAcceptAns l (h (reqWotsDigest l.val lf i tree child)) target = true <;>
      simp [ha, ih]

theorem search_bounded (l : Fin 4) (lf : Nat) (tree : BitVec 64) (child : BitVec 256)
    (target n i : Nat) :
    AllQueriesBounded (search l lf tree child target n i) := by
  induction n generalizing i with
  | zero => trivial
  | succ n ih =>
    refine allQueriesBounded_bind ⟨show (0 : Nat) < 6 from by decide, fun _ => trivial⟩ fun a => ?_
    split
    · trivial
    · exact ih _

/-- At counter zero the bill is exactly the specification's first-hit charge. -/
theorem first_cost (h : Hash) (l : Fin 4) (lf : Nat) (tree : BitVec 64)
    (child : BitVec 256) (target n : Nat) :
    let spent := searchCalls n (findWotsCtrF h l lf tree child target n)
    qBlocks h (search l lf tree child target n 0) = spent ∧
      Spec.hashCalls h (search l lf tree child target n 0) = spent := by
  simpa only [findWotsCtrF, findCtrSteps_zero] using search_cost h l lf tree child target n 0

end ShrincsGolfCandidate.F139_2846.Machine.SignWotsSearch
