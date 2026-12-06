import ShrincsGolfCandidate.F139_2846.Machine.SignHtPhase

namespace ShrincsGolfCandidate.F139_2846.Machine.SignHtTop

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.DigitsCarry
open ShrincsGolfCandidate.F139_2846.Simplex
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Base

set_option maxRecDepth 8000

abbrev Auth := Fin (htH 3) → NodeM

private theorem auth_height (j : Fin (authCount 3)) : j.val + 1 < htH 3 := by
  have hj := j.isLt
  change j.val < 6 at hj
  change _ < 8
  omega

/-- Layer 3 uses its cached authentication path. On digest success only the
    selected chain prefixes require further oracle calls. -/
def complete (seed : Node) (pos : Nat) (auth : Auth) (c : Nat) (a : BitVec 256) :
    OracleComp HashSpec (HtLayerSig 3) := do
  let ns ← SignWotsPrefixes.chains seed 3 (htLeafIdx pos 3) (htTreeAddr pos 3) (wotsRank 3 a) false
  return ⟨fun j => (ns j).1, fun j => auth ⟨j.val + 1, auth_height j⟩,
    carryQuot 3 (auth (authZero 3)), c⟩

private def digest (pos : Nat) (child : BitVec 256) (used : Nat) (auth : Auth) :=
  SignWotsSearch.search 3 (htLeafIdx pos 3) (htTreeAddr pos 3) child (carryTarget 3 (auth (authZero 3)))
    ((Kq + 1 - used) * step 3) 0

def layer (seed : Node) (pos : Nat) (child : BitVec 256) (used : Nat) (auth : Auth) :
    OracleComp HashSpec (Option (HtLayerSig 3)) := do
  let found ← digest pos child used auth
  match found with
  | none => pure none
  | some (c, a) =>
    let signed ← complete seed pos auth c a
    return some signed

section
attribute [local irreducible] reqWotsDigest SignWotsPrefixes.chains SignWotsSearch.search

theorem eval_complete (h : Hash) (seed : Node) (pos : Nat) (auth : Auth)
    (c : Nat) (child : BitVec 256)
    (ha : auth = xmssAuthF h seed 3 (htTreeAddr pos 3) (htLeafIdx pos 3)) :
    evalWithAnswerFn h (complete seed pos auth c
      (h (reqWotsDigest 3 (htLeafIdx pos 3) c (htTreeAddr pos 3) child))) =
      signHtAtF h seed pos 3 child c := by
  simp only [complete, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  have hw (j : Fin (htL 3)) := SignWotsPrefixes.eval_chains h seed 3 (htLeafIdx pos 3) (htTreeAddr pos 3)
    (wotsRank 3 (h (reqWotsDigest 3 (htLeafIdx pos 3) c (htTreeAddr pos 3) child))) false j
  simp only [hw, ha, signHtAtF, wotsSeedAt_pairs]
  rfl

theorem eval_layer (h : Hash) (seed : Node) (pos : Nat) (child : BitVec 256) (used : Nat) (auth : Auth)
    (ha : auth = xmssAuthF h seed 3 (htTreeAddr pos 3) (htLeafIdx pos 3)) :
    evalWithAnswerFn h (layer seed pos child used auth) =
      (signHtLayerF h seed pos 3 child used).map Prod.fst := by
  have hd : evalWithAnswerFn h (digest pos child used auth) =
      (SignHtPhase.counter h seed pos 3 child used).map
        (fun c => (c, h (reqWotsDigest 3 (htLeafIdx pos 3) c (htTreeAddr pos 3) child))) := by
    unfold digest SignHtPhase.counter findWotsCtrF
    rw [ha]
    exact SignWotsSearch.eval_search h 3 _ _ child _ _ 0
  simp only [layer, evalWithAnswerFn_bind, hd]
  change _ = ((SignHtPhase.counter h seed pos 3 child used).map
    (fun c => (signHtAtF h seed pos 3 child c, xmssRoot256F h seed 3 (htTreeAddr pos 3)))).map Prod.fst
  cases hfind : SignHtPhase.counter h seed pos 3 child used with
  | none => simp only [Option.map_none, evalWithAnswerFn_pure]
  | some c =>
    simp only [Option.map_some, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
      eval_complete h seed pos auth c child ha]

end

private theorem complete_cost (h : Hash) (seed : Node) (pos : Nat) (auth : Auth) (c : Nat)
    (a : BitVec 256) :
    qBlocks h (complete seed pos auth c a) = SignCosts.topPrefixBlocks := by
  simp only [complete, qBlocks_bind, SignWotsPrefixes.chains_cost, Bool.false_eq_true, if_false,
    qBlocks_pure, Nat.add_zero, SignCosts.topPrefixBlocks]

theorem layer_cost (h : Hash) (seed : Node) (pos : Nat) (child : BitVec 256) (used : Nat) (auth : Auth)
    (ha : auth = xmssAuthF h seed 3 (htTreeAddr pos 3) (htLeafIdx pos 3)) :
    qBlocks h (layer seed pos child used auth) ≤ SignCosts.topPrefixBlocks +
      SignHtPhase.trials h seed pos 3 child used ∧
      SignHtPhase.trials h seed pos 3 child used ≤ Spec.hashCalls h (layer seed pos child used auth) := by
  have hc : qBlocks h (digest pos child used auth) = SignHtPhase.trials h seed pos 3 child used ∧
      Spec.hashCalls h (digest pos child used auth) = SignHtPhase.trials h seed pos 3 child used := by
    unfold digest SignHtPhase.trials SignHtPhase.counter
    rw [ha]
    exact SignWotsSearch.first_cost h 3 _ _ child _ _
  simp only [layer, qBlocks_bind, Base.hashCalls_bind, hc]
  constructor
  · cases evalWithAnswerFn h (digest pos child used auth) with
    | none => simp only [qBlocks_pure, Nat.add_zero]; omega
    | some res => simp only [qBlocks_bind, complete_cost, qBlocks_pure, Nat.add_zero]; omega
  · omega

theorem layer_bounded (seed : Node) (pos : Nat) (child : BitVec 256) (used : Nat) (auth : Auth) :
    AllQueriesBounded (layer seed pos child used auth) := by
  refine allQueriesBounded_bind (SignWotsSearch.search_bounded 3 _ _ child _ _ _) ?_
  intro found
  cases found with
  | none => trivial
  | some hit =>
    have hb : AllQueriesBounded (complete seed pos auth hit.1 hit.2) :=
      allQueriesBounded_bind (SignWotsPrefixes.chains_bounded seed 3 _ _ _ false) fun _ => trivial
    exact allQueriesBounded_bind hb fun _ => trivial

end ShrincsGolfCandidate.F139_2846.Machine.SignHtTop
