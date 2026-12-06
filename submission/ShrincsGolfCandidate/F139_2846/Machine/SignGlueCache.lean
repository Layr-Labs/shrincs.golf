import ShrincsGolfCandidate.F139_2846.Machine.SignTreeCache

namespace ShrincsGolfCandidate.F139_2846.Machine.SignGlue

open ShrincsGolf OracleComp
open BgsCode Digits DigitsCarry Requests Spec Base

set_option maxRecDepth 1800
set_option maxHeartbeats 250000

attribute [local irreducible] SignTreeCache.build WotsSignIdeal.search findCtrAux findCtrSteps
  evalWithAnswerFn findFtsCtrF topHalfF

structure Accepted where
  salt : Salt
  answer : BitVec 256
  cache : SignTreeCache.Tree

def auth (cache : SignTreeCache.Tree) (pos : Nat) : Fin (htH 3) → NodeM :=
  fun j => cache.node j.val ((htLeafIdx pos 3 / 2 ^ j.val) ^^^ 1)

def sibling (cache : SignTreeCache.Tree) (pos : Nat) : NodeM :=
  if pos / 2 ^ 36 % 2 = 0 then cache.node 7 1 else cache.node 7 0

theorem topLeaf_lt (pos : Nat) : htLeafIdx pos 3 < 256 :=
  Nat.mod_lt _ (by decide)

theorem authIndex_lt (lf : Nat) (hl : lf < 256) (j : Fin 8) :
    (lf / 2 ^ j.val) ^^^ 1 < 2 ^ (8 - j.val) := by
  have hj := j.isLt
  have hpow : 8 - j.val + j.val = 8 := by omega
  have hb : lf / 2 ^ j.val < 2 ^ (8 - j.val) := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    rwa [← pow_add, hpow]
  exact Nat.xor_lt_two_pow hb (Nat.one_lt_two_pow (by omega))

end ShrincsGolfCandidate.F139_2846.Machine.SignGlue
