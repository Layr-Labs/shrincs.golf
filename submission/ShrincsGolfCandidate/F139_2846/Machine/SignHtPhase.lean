import ShrincsGolfCandidate.F139_2846.Machine.SignHtLower

namespace ShrincsGolfCandidate.F139_2846.Machine.SignHtPhase

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.DigitsCarry
open ShrincsGolfCandidate.F139_2846.Simplex
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.SignTreeIdeal

set_option maxRecDepth 8000

private abbrev limit (l : Fin 4) (used : Nat) := (Kq + 1 - used) * step l

private def sibling (seed : Node) (pos : Nat) (l : Fin 4) : OracleComp HashSpec NodeM :=
  WotsSignIdeal.leaf seed l (htLeafIdx pos l ^^^ 1) (htTreeAddr pos l)

private def digest (pos : Nat) (l : Fin 4) (child : BitVec 256) (used : Nat) (auth₀ : NodeM) :=
  SignWotsSearch.search l (htLeafIdx pos l) (htTreeAddr pos l) child (carryTarget l auth₀) (limit l used) 0

/-- Layers 0–2 find the digest target from the sibling first. Exhaustion
    skips the leaf sweep and stops the signing schedule. -/
def layer (seed : Node) (pos : Nat) (l : Fin 4) (child : BitVec 256) (used : Nat) :
    OracleComp HashSpec (Option (HtLayerSig l × BitVec 256)) := do
  let auth₀ ← sibling seed pos l
  let found ← digest pos l child used auth₀
  match found with
  | none => pure none
  | some (c, a) =>
    let signed ← SignHtLower.complete seed pos l auth₀ c a
    return some signed

def counter (h : Hash) (seed : Node) (pos : Nat) (l : Fin 4) (child : BitVec 256) (used : Nat) :=
  findWotsCtrF h l (htLeafIdx pos l) (htTreeAddr pos l) child
    (htTargetF h seed pos l) (limit l used)

def trials (h : Hash) (seed : Node) (pos : Nat) (l : Fin 4) (child : BitVec 256) (used : Nat) :=
  searchCalls (limit l used) (counter h seed pos l child used)

section
attribute [local irreducible] reqWotsDigest WotsSignIdeal.leaf SignWotsSearch.search SignHtLower.complete

private theorem eval_sibling (h : Hash) (seed : Node) (pos : Nat) (l : Fin 4) :
    evalWithAnswerFn h (sibling seed pos l) = wotsLeafF h seed l (htTreeAddr pos l) (htLeafIdx pos l ^^^ 1) :=
  WotsSignIdeal.eval_leaf h seed l _ _

private theorem eval_digest (h : Hash) (seed : Node) (pos : Nat) (l : Fin 4) (child : BitVec 256)
    (used : Nat) :
    evalWithAnswerFn h (digest pos l child used (evalWithAnswerFn h (sibling seed pos l))) =
      (counter h seed pos l child used).map
        (fun c => (c, h (reqWotsDigest l.val (htLeafIdx pos l) c (htTreeAddr pos l) child))) := by
  rw [eval_sibling]
  unfold digest counter findWotsCtrF
  have ht : htTargetF h seed pos l =
      carryTarget l (wotsLeafF h seed l (htTreeAddr pos l) (htLeafIdx pos l ^^^ 1)) := by
    simp only [htTargetF, xmssAuthF, authZero, pow_zero, Nat.div_one, xmssNodeMF]
  rw [ht]
  exact SignWotsSearch.eval_search h l _ _ child _ _ 0

theorem eval_layer (h : Hash) (seed : Node) (pos : Nat) (l : Fin 4) (child : BitVec 256)
    (used : Nat) :
    evalWithAnswerFn h (layer seed pos l child used) = signHtLayerF h seed pos l child used := by
  simp only [layer, evalWithAnswerFn_bind, eval_digest]
  change _ = (counter h seed pos l child used).map
    (fun c => (signHtAtF h seed pos l child c, xmssRoot256F h seed l (htTreeAddr pos l)))
  cases he : counter h seed pos l child used with
  | none => simp only [Option.map_none, evalWithAnswerFn_pure]
  | some c =>
    simp only [Option.map_some, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
      SignHtLower.eval_complete h seed pos l _ c child (eval_sibling h seed pos l)]

theorem layer_cost (h : Hash) (seed : Node) (pos : Nat) (l : Fin 4) (child : BitVec 256)
    (used : Nat) :
    qBlocks h (layer seed pos l child used) ≤ SignCosts.layerBlocks l + trials h seed pos l child used ∧
      trials h seed pos l child used ≤ Spec.hashCalls h (layer seed pos l child used) := by
  let auth₀ := evalWithAnswerFn h (sibling seed pos l)
  have he : auth₀ = wotsLeafF h seed l (htTreeAddr pos l) (htLeafIdx pos l ^^^ 1) :=
    eval_sibling h seed pos l
  have hc : qBlocks h (digest pos l child used auth₀) = trials h seed pos l child used ∧
      Spec.hashCalls h (digest pos l child used auth₀) = trials h seed pos l child used := by
    unfold digest trials counter
    have ht : htTargetF h seed pos l = carryTarget l auth₀ := by
      rw [he]
      simp only [htTargetF, xmssAuthF, authZero, pow_zero, Nat.div_one, xmssNodeMF]
    rw [ht]
    exact SignWotsSearch.first_cost h l _ _ child _ _
  have hs : qBlocks h (sibling seed pos l) = leafBlocks l := (WotsSignIdeal.leaf_cost h seed l _ _).1
  simp only [layer, qBlocks_bind, Base.hashCalls_bind, eval_digest, hs]
  change leafBlocks l + (qBlocks h (digest pos l child used auth₀) + _) ≤ _ ∧
    trials h seed pos l child used ≤
      Spec.hashCalls h (sibling seed pos l) + (Spec.hashCalls h (digest pos l child used auth₀) + _)
  rw [hc.1, hc.2]
  constructor
  · cases hfind : counter h seed pos l child used with
    | none =>
      simp only [Option.map_none, qBlocks_pure, Nat.add_zero]
      apply Nat.add_le_add_right
      show leafBlocks l ≤ SignCosts.layerBlocks l
      fin_cases l <;> decide
    | some c =>
      simp only [Option.map_some, qBlocks_bind, qBlocks_pure, Nat.add_zero]
      have hp := SignHtLower.complete_blocks h seed pos l (evalWithAnswerFn h (sibling seed pos l)) c
        (h (reqWotsDigest l.val (htLeafIdx pos l) c (htTreeAddr pos l) child))
      omega
  · omega

end

theorem layer_bounded (seed : Node) (pos : Nat) (l : Fin 4) (child : BitVec 256) (used : Nat) :
    AllQueriesBounded (layer seed pos l child used) := by
  refine allQueriesBounded_bind (leaf_bounded seed l _ _) fun auth₀ => ?_
  refine allQueriesBounded_bind (SignWotsSearch.search_bounded l _ _ child _ _ _) ?_
  intro found
  cases found with
  | none => trivial
  | some hit =>
    exact allQueriesBounded_bind (SignHtLower.complete_bounded seed pos l auth₀ hit.1 hit.2)
      fun _ => trivial

end ShrincsGolfCandidate.F139_2846.Machine.SignHtPhase
