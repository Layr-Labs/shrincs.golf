import ShrincsGolfCandidate.F139_2846.Machine.SignBgsSchedule
import ShrincsGolfCandidate.F139_2846.Machine.SignTreeIdeal

namespace ShrincsGolfCandidate.F139_2846.Machine.SignHtRows

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsSchedule

/-- Each row retains the raw answers so the last merge supplies all 256 bits
    of the digest input of the next hypertree layer. -/
abbrev Rows := Nat → Nat → BitVec 256

private theorem left_lt (n : Nat) (i : Fin (2 ^ n)) : 2 * i.val < 2 ^ (n + 1) := by
  rw [pow_succ]; have := i.isLt; omega

private theorem right_lt (n : Nat) (i : Fin (2 ^ n)) : 2 * i.val + 1 < 2 ^ (n + 1) := by
  rw [pow_succ]; have := i.isLt; omega

private def parent (l : Fin 4) (tree : BitVec 64) (k n : Nat)
    (xs : Fin (2 ^ (n + 1)) → NodeM) (i : Fin (2 ^ n)) : OracleComp HashSpec (BitVec 256) :=
  qQuery (reqXmssNode l.val k i.val tree
    (xs ⟨2 * i.val, left_lt n i⟩) (xs ⟨2 * i.val + 1, right_lt n i⟩))

private def parents (l : Fin 4) (tree : BitVec 64) (k n : Nat)
    (xs : Fin (2 ^ (n + 1)) → NodeM) : OracleComp HashSpec (Fin (2 ^ n) → BitVec 256) :=
  row (fun p => parent l tree k n xs ⟨p % 2 ^ n, Nat.mod_lt _ (by positivity)⟩) (2 ^ n) 0

/-- Merge complete rows in increasing height and increasing parent address. -/
def merge (l : Fin 4) (tree : BitVec 64) :
    (n : Nat) → Nat → (Fin (2 ^ n) → NodeM) → OracleComp HashSpec Rows
  | 0, _, _ => pure fun _ _ => 0
  | n + 1, k, xs => do
    let ys ← parents l tree (k + 1) n xs
    let rest ← merge l tree n (k + 1) (fun j => loNodeM (ys j))
    return fun i p => match i with
      | 0 => ys ⟨p % 2 ^ n, Nat.mod_lt _ (by positivity)⟩
      | i + 1 => rest i p

private theorem eval_parents (h : Hash) (l : Fin 4) (tree : BitVec 64)
    (k n : Nat) (xs : Fin (2 ^ (n + 1)) → NodeM) (j : Fin (2 ^ n)) :
    evalWithAnswerFn h (parents l tree k n xs) j =
      h (reqXmssNode l.val k j.val tree
        (xs ⟨2 * j.val, left_lt n j⟩) (xs ⟨2 * j.val + 1, right_lt n j⟩)) := by
  rw [parents, eval_row, Nat.zero_add]
  rw [show (⟨j.val % 2 ^ n, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ n)) = j from
    Fin.ext (Nat.mod_eq_of_lt j.isLt)]
  rfl

section
attribute [local irreducible] reqXmssNode xmssNodeMF

private theorem eval_first (h : Hash) (l : Fin 4) (tree : BitVec 64) (n k p : Nat)
    (xs : Fin (2 ^ (n + 1)) → NodeM) (hp : p < 2 ^ n) :
    evalWithAnswerFn h (merge l tree (n + 1) k xs) 0 p =
      h (reqXmssNode l.val (k + 1) p tree
        (xs ⟨2 * p, left_lt n ⟨p, hp⟩⟩) (xs ⟨2 * p + 1, right_lt n ⟨p, hp⟩⟩)) := by
  let j : Fin (2 ^ n) := ⟨p, hp⟩
  have he : (⟨p % 2 ^ n, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ n)) = j :=
    Fin.ext (Nat.mod_eq_of_lt hp)
  simp only [merge, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  change evalWithAnswerFn h (parents l tree (k + 1) n xs) _ = _
  rw [he]
  exact eval_parents h l tree (k + 1) n xs j

private theorem eval_later (h : Hash) (l : Fin 4) (tree : BitVec 64) (n k i p : Nat)
    (xs : Fin (2 ^ (n + 1)) → NodeM) :
    evalWithAnswerFn h (merge l tree (n + 1) k xs) (i + 1) p =
      evalWithAnswerFn h (merge l tree n (k + 1)
        (fun j => loNodeM (evalWithAnswerFn h (parents l tree (k + 1) n xs) j))) i p := by
  simp only [merge, evalWithAnswerFn_bind, evalWithAnswerFn_pure]

theorem eval_merge (h : Hash) (seed : Node) (l : Fin 4) (tree : BitVec 64)
    (n k : Nat) (xs : Fin (2 ^ n) → NodeM)
    (hx : ∀ p, xs p = xmssNodeMF h seed l tree k p.val)
    (i p : Nat) (hi : i < n) (hp : p < 2 ^ (n - 1 - i)) :
    evalWithAnswerFn h (merge l tree n k xs) i p =
      h (reqXmssNode l.val (k + i + 1) p tree
        (xmssNodeMF h seed l tree (k + i) (2 * p))
        (xmssNodeMF h seed l tree (k + i) (2 * p + 1))) := by
  induction n generalizing k i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      have hp' : p < 2 ^ n := by simpa only [Nat.add_sub_cancel, Nat.sub_zero] using hp
      simp only [Nat.add_zero]
      rw [eval_first h l tree n k p xs hp']
      exact congrArg₂ (fun a b => h (reqXmssNode l.val (k + 1) p tree a b))
        (hx ⟨2 * p, left_lt n ⟨p, hp'⟩⟩) (hx ⟨2 * p + 1, right_lt n ⟨p, hp'⟩⟩)
    | succ i =>
      have hrow (q : Fin (2 ^ n)) :
          loNodeM (evalWithAnswerFn h (parents l tree (k + 1) n xs) q) =
            xmssNodeMF h seed l tree (k + 1) q.val := by
        rw [eval_parents, xmssNodeMF, hx, hx]
      have hp' : p < 2 ^ (n - 1 - i) := by
        rwa [show n + 1 - 1 - (i + 1) = n - 1 - i by omega] at hp
      rw [eval_later, ih (k + 1) _ hrow i (by omega) hp']
      rw [show k + 1 + (i : Nat) = k + (i + 1) by omega]

end

private theorem parents_cost (h : Hash) (l : Fin 4) (tree : BitVec 64) (k n : Nat)
    (xs : Fin (2 ^ (n + 1)) → NodeM) :
    qBlocks h (parents l tree k n xs) = 2 ^ n ∧
      Spec.hashCalls h (parents l tree k n xs) = 2 ^ n := by
  unfold parents
  simpa only [Nat.mul_one] using row_cost h
    (fun p => parent l tree k n xs ⟨p % 2 ^ n, Nat.mod_lt _ (by positivity)⟩)
    (2 ^ n) 0 1 (fun _ _ _ => ⟨rfl, rfl⟩)

theorem merge_cost (h : Hash) (l : Fin 4) (tree : BitVec 64) (n k : Nat)
    (xs : Fin (2 ^ n) → NodeM) :
    qBlocks h (merge l tree n k xs) + 1 = 2 ^ n ∧
      Spec.hashCalls h (merge l tree n k xs) + 1 = 2 ^ n := by
  induction n generalizing k with
  | zero => simp [merge]
  | succ n ih =>
    simp only [merge, qBlocks_bind, Base.hashCalls_bind, qBlocks_pure, Base.hashCalls_pure,
      parents_cost, Nat.add_zero, pow_succ]
    have he := ih (k + 1) (fun j => loNodeM (evalWithAnswerFn h (parents l tree (k + 1) n xs) j))
    omega

theorem merge_bounded (l : Fin 4) (tree : BitVec 64) (n k : Nat) (xs : Fin (2 ^ n) → NodeM) :
    AllQueriesBounded (merge l tree n k xs) := by
  induction n generalizing k with
  | zero => trivial
  | succ n ih =>
    refine allQueriesBounded_bind (row_bounded _ _ _ fun _ _ _ => ?_) fun ys => ?_
    · exact ⟨show (0 : Nat) < 6 from by decide, fun _ => trivial⟩
    · exact allQueriesBounded_bind (ih _ _) fun _ => trivial

end ShrincsGolfCandidate.F139_2846.Machine.SignHtRows
