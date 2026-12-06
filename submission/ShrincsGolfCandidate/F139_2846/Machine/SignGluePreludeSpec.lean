import ShrincsGolfCandidate.F139_2846.Machine.SignGlueCache

namespace ShrincsGolfCandidate.F139_2846.Machine.SignGlue

open ShrincsGolf OracleComp
open BgsCode Digits DigitsCarry Requests Spec Base

set_option maxRecDepth 1800
set_option maxHeartbeats 150000

attribute [local irreducible] findFtsCtrF findCtrAux findCtrSteps
  evalWithAnswerFn xmssNodeMF signSearchCostsF

def CacheRefines (h : Hash) (seed : Node) (cache : SignTreeCache.Tree) : Prop :=
  ∀ j ≤ 8, ∀ i < 2 ^ (8 - j), cache.node j i = xmssNodeMF h seed 3 0#64 j i

def baseSalt (h : Hash) (sk : SecretKey) (msg : Message) : Salt :=
  saltOf (h (reqPrfMsg (skPrfOf sk) msg))

def messageCounter (h : Hash) (sk : SecretKey) (msg : Message) : Option Nat :=
  findFtsCtrF h (baseSalt h sk msg) msg (topTarget (topHalfF h (skSeedOf sk) 1))
    (topTarget (topHalfF h (skSeedOf sk) 0))

def AcceptedRefines (h : Hash) (sk : SecretKey) (msg : Message) :
    Option Nat → Option Accepted → Prop
  | none, none => True
  | some i, some a =>
    a.salt = foldSalt (baseSalt h sk msg) i ∧ a.answer = h (reqHMsgFolded a.salt msg) ∧
      CacheRefines h (skSeedOf sk) a.cache
  | _, _ => False

structure PreludeComputation where
  run : SecretKey → Message → OracleComp HashSpec (Option Accepted)
  output : ∀ h sk msg,
    AcceptedRefines h sk msg (messageCounter h sk msg) (evalWithAnswerFn h (run sk msg))
  cost : ∀ h sk msg, qBlocks h (run sk msg) = 1 + KEYGEN_COMPS + (signSearchCostsF h sk msg).1 ∧
    Spec.hashCalls h (run sk msg) = 1 + KEYGEN_CALLS + (signSearchCostsF h sk msg).1
  bounded : ∀ sk msg, AllQueriesBounded (run sk msg)

theorem sibling_eq {h : Hash} {seed : Node} {cache : SignTreeCache.Tree}
    (hc : CacheRefines h seed cache) (pos : Nat) :
    sibling cache pos = if pos / 2 ^ 36 % 2 = 0 then topHalfF h seed 1 else topHalfF h seed 0 :=
  congrArg₂ (fun r l => if pos / 2 ^ 36 % 2 = 0 then r else l)
    (hc 7 (by decide) 1 (by decide)) (hc 7 (by decide) 0 (by decide))

theorem auth_eq {h : Hash} {seed : Node} {cache : SignTreeCache.Tree}
    (hc : CacheRefines h seed cache) (pos : Nat) (hp : pos < BGS_POS) :
    auth cache pos = xmssAuthF h seed 3 (htTreeAddr pos 3) (htLeafIdx pos 3) := by
  rw [htTreeAddr_top_zero pos hp]
  funext j
  have hj : j.val < 8 := j.isLt
  exact hc j.val (by omega) _ (authIndex_lt _ (topLeaf_lt pos) j)

end ShrincsGolfCandidate.F139_2846.Machine.SignGlue
