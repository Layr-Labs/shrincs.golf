import ShrincsGolfCandidate.F139_2846.Machine.SignBgsLeaf
import ShrincsGolfCandidate.F139_2846.Machine.SignBgsLevel

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsOwner

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsLeaf
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsLevel

def levels (ta : BitVec 64) (ri ow selected : Nat) (digit : Nat → Nat) (tracked : Bool) :
    (d : Nat) → (Fin (2 ^ d) → NodeC) → OracleComp HashSpec (NodeC × (Fin d → NodeC))
  | 0, xs => pure (xs ⟨0, by decide⟩, Fin.elim0)
  | d + 1, xs => do
    let (parent, sigNode) ← level ta ri ow d selected (digit d) tracked xs
    let (root, saved) ← levels ta ri ow selected digit tracked d parent
    return (root, Fin.snoc saved sigNode)

private theorem next_height {ri d k : Nat} (hk : k + (d + 1) = rowDepth ri) :
    (k + 1) + d = rowDepth ri := by omega

theorem eval_root (h : Hash) (seed : Node) (ta : BitVec 64) (ri ow selected : Nat)
    (digit : Nat → Nat) (tracked : Bool) (next : Nat → NodeC) (d k : Nat)
    (xs : Fin (2 ^ d) → NodeC) (hk : k + d = rowDepth ri)
    (hx : ∀ j, xs j = bgsSubtreeF h seed ta ri ow next k j.val) :
    (evalWithAnswerFn h (levels ta ri ow selected digit tracked d xs)).1 =
      bgsSubtreeF h seed ta ri ow next (rowDepth ri) 0 := by
  induction d generalizing k with
  | zero =>
    simp only [levels, evalWithAnswerFn_pure]
    rw [hx, ← hk, Nat.add_zero]
  | succ d ih =>
    let init := evalWithAnswerFn h (level ta ri ow d selected (digit d) tracked xs)
    have hnext (j : Fin (2 ^ d)) :=
      eval_parents h seed ta ri ow d k selected (digit d) tracked next xs (next_height hk) hx j
    have hre := ih (k + 1) init.1 (next_height hk) hnext
    simp only [levels, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    exact hre

private theorem sibling_lt (ri d lf : Nat) (hd : d < rowDepth ri)
    (hl : lf < 2 ^ rowDepth ri) : sibling ri d lf < 2 ^ (d + 1) := by
  have he : d + 1 + (rowDepth ri - 1 - d) = rowDepth ri := by omega
  have hc : lf / 2 ^ (rowDepth ri - 1 - d) < 2 ^ (d + 1) := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    rwa [← pow_add, he]
  exact Nat.xor_lt_two_pow hc (Nat.one_lt_two_pow (by omega))

theorem eval_prefixes (h : Hash) (seed : Node) (ta : BitVec 64) (ri ow selected : Nat)
    (digit : Nat → Nat) (next : Nat → NodeC) (d k : Nat)
    (xs : Fin (2 ^ d) → NodeC) (hk : k + d = rowDepth ri) (hl : selected < 2 ^ rowDepth ri)
    (hx : ∀ j, xs j = bgsSubtreeF h seed ta ri ow next k j.val) (j : Fin d) :
    (evalWithAnswerFn h (levels ta ri ow selected digit true d xs)).2 j =
      let address := sibling ri j.val selected
      bgsEdgeChainF h ri ow j.val address ta 0 (bgsSubtreeF h seed ta ri ow next
        (rowDepth ri - 1 - j.val) address) (rowCap ri j.val - digit j.val) := by
  induction d generalizing k with
  | zero => exact Fin.elim0 j
  | succ d ih =>
    let init := evalWithAnswerFn h (level ta ri ow d selected (digit d) true xs)
    have hnext (i : Fin (2 ^ d)) :=
      eval_parents h seed ta ri ow d k selected (digit d) true next xs (next_height hk) hx i
    have hp := eval_saved h seed ta ri ow d k selected (digit d) next xs
      (sibling_lt ri d selected (by omega) hl) hx
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [levels, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Fin.snoc_last, Fin.val_last]
      rw [show rowDepth ri - 1 - d = k by omega]
      exact hp
    · simp only [levels, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Fin.snoc_castSucc, Fin.val_castSucc]
      exact ih (k + 1) init.1 (next_height hk) hnext i

def levelsCost (ri : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => levelCost ri d + levelsCost ri d

theorem levels_cost (h : Hash) (ta : BitVec 64) (ri ow selected : Nat)
    (digit : Nat → Nat) (tracked : Bool) (d : Nat) (xs : Fin (2 ^ d) → NodeC) :
    qBlocks h (levels ta ri ow selected digit tracked d xs) = levelsCost ri d ∧
      Spec.hashCalls h (levels ta ri ow selected digit tracked d xs) = levelsCost ri d := by
  induction d with
  | zero => simp [levels, levelsCost]
  | succ d ih =>
    simp only [levels, levelsCost, qBlocks_bind, Base.hashCalls_bind, level_cost, ih,
      qBlocks_pure, Base.hashCalls_pure, Nat.add_zero, and_self]

theorem levels_bounded (ta : BitVec 64) (ri ow selected : Nat) (digit : Nat → Nat)
    (tracked : Bool) (d : Nat) (xs : Fin (2 ^ d) → NodeC) :
    AllQueriesBounded (levels ta ri ow selected digit tracked d xs) := by
  induction d with
  | zero => trivial
  | succ d ih =>
    refine allQueriesBounded_bind (level_bounded ta ri ow d selected (digit d) tracked xs) ?_
    rintro ⟨parent, saved⟩
    exact allQueriesBounded_bind (ih parent) fun _ => trivial

structure OwnerResult (ri : Nat) where
  root : NodeC
  guardNode : NodeC
  edgeNodes : Fin (rowDepth ri) → NodeC

def owner (seed : Node) (ta : BitVec 64) (ri ow selected : Nat) (digit : Nat → Nat)
    (tracked : Bool) (next : Nat → NodeC) :
    OracleComp HashSpec (OwnerResult ri) := do
  let leaves ← leafRow seed ta ri ow selected (digit (rowDepth ri)) tracked next
  let (root, edges) ← levels ta ri ow selected digit tracked (rowDepth ri) (fun i => (leaves i).1)
  return ⟨root, (cell leaves selected).2, edges⟩

theorem eval_owner_root (h : Hash) (seed : Node) (ta : BitVec 64) (ri ow selected : Nat)
    (digit : Nat → Nat) (tracked : Bool) (next : Nat → NodeC) :
    (evalWithAnswerFn h (owner seed ta ri ow selected digit tracked next)).root =
      bgsSubtreeF h seed ta ri ow next (rowDepth ri) 0 := by
  simp only [owner, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  exact eval_root h seed ta ri ow selected digit tracked next (rowDepth ri) 0 _ (by omega)
    (fun j => congrArg Prod.fst (eval_leafRow h seed ta ri ow selected _ tracked next j))

theorem eval_owner_guard (h : Hash) (seed : Node) (ta : BitVec 64) (ri ow selected : Nat)
    (digit : Nat → Nat) (next : Nat → NodeC) (hl : selected < 2 ^ rowDepth ri) :
    (evalWithAnswerFn h (owner seed ta ri ow selected digit true next)).guardNode =
      if rowHasGuard ri then bgsGuardChainF h ri ow selected ta 0
        (loNodeC (h (reqPrfBgs ri ow selected ta seed))) (rowCap ri (rowDepth ri) - digit (rowDepth ri))
      else zeroNodeC := by
  simp only [owner, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Nat.mod_eq_of_lt hl, eval_leafRow,
    Bool.true_and, beq_self_eq_true, if_true]
  rw [Nat.mod_eq_of_lt hl]

theorem eval_owner_edge (h : Hash) (seed : Node) (ta : BitVec 64) (ri ow selected : Nat)
    (digit : Nat → Nat) (next : Nat → NodeC) (hl : selected < 2 ^ rowDepth ri) (j : Fin (rowDepth ri)) :
    (evalWithAnswerFn h (owner seed ta ri ow selected digit true next)).edgeNodes j =
      let a := sibling ri j.val selected
      bgsEdgeChainF h ri ow j.val a ta 0 (bgsSubtreeF h seed ta ri ow next
        (rowDepth ri - 1 - j.val) a) (rowCap ri j.val - digit j.val) := by
  simp only [owner, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  exact eval_prefixes h seed ta ri ow selected digit next (rowDepth ri) 0 _ (by omega) hl
    (fun j => congrArg Prod.fst (eval_leafRow h seed ta ri ow selected _ true next j)) j

abbrev ownerCost (ri : Nat) : Nat := 2 ^ rowDepth ri * leafCost ri + levelsCost ri (rowDepth ri)

theorem owner_cost (h : Hash) (seed : Node) (ta : BitVec 64) (ri ow selected : Nat)
    (digit : Nat → Nat) (tracked : Bool) (next : Nat → NodeC) :
    qBlocks h (owner seed ta ri ow selected digit tracked next) = ownerCost ri ∧
      Spec.hashCalls h (owner seed ta ri ow selected digit tracked next) = ownerCost ri := by
  simp only [owner, qBlocks_bind, Base.hashCalls_bind, leafRow_cost, levels_cost,
    qBlocks_pure, Base.hashCalls_pure, Nat.add_zero, ownerCost, and_self]

theorem owner_bounded (seed : Node) (ta : BitVec 64) (ri ow selected : Nat)
    (digit : Nat → Nat) (tracked : Bool) (next : Nat → NodeC) :
    AllQueriesBounded (owner seed ta ri ow selected digit tracked next) :=
  allQueriesBounded_bind (leafRow_bounded seed ta ri ow selected _ tracked next) fun leaves =>
    allQueriesBounded_bind (levels_bounded ta ri ow selected digit tracked _ (fun i => (leaves i).1)) fun _ =>
      trivial

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsOwner
