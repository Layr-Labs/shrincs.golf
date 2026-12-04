/-
SPEC-B: the few-time forest of an instance (`big/SPEC.md` 4.2, 8 step 3, 10 step 2).

Tree `t` of instance `idx` has the children `gc = t n + c`, `c < n`; its nodes are FNODE calls with the
global node index of their height. The few-time public key is the FROOT compression of the `kt` roots.
-/
import ShrincsGolfCandidate.BigRung.Spec.Child

namespace ShrincsGolfCandidate.BigRung.Spec

open ShrincsGolf OracleComp OracleSpec

/-- First word of the forest node at height `e` with global node index `y`. -/
def fnodeWord (idx e y : ℕ) : ℕ := wordAF 11 y e idx

/-- Tree `t` of the forest of instance `idx`; child `sel` records the child signature of `word`. -/
def forestTree (G : Gen) (sk : SecretKey) (idx t sel : ℕ) (word : Option (List GroupW)) :
    Prog (BitVec 128 × List (BitVec 129) × List (BitVec 128)) :=
  tree (fun c => childKey G.child sk idx (t * G.n + c) (if c = sel then word else none)) G.a
    (fun e y => fnodeWord idx e (t * G.n / 2 ^ e + y)) sel

/-- The forest of instance `idx`: the few-time public key `P(idx)` and, per tree, the recorded child
signature and the path. With `words = none` nothing is recorded (the honest `P(idx)`). -/
def forest (G : Gen) (sk : SecretKey) (idx : ℕ) (sels : List ℕ) (words : Option (List (List GroupW))) :
    Prog (BitVec 128 × List (List (BitVec 129) × List (BitVec 128))) := do
  let ts ← (List.range G.kt).mapM fun t =>
    forestTree G sk idx t (sels.getD t 0) (words.map fun ws => ws.getD t [])
  let a ← ask (rootsQuery (wordAF 12 0 0 idx) (ts.map Prod.fst))
  pure (T128 a, ts.map Prod.snd)

/-- Verifier: root of tree `t` from the digest's child index `c`, the codeword and the tree's part of the
signature. -/
def verifyTree (G : Gen) (idx t c : ℕ) (word : List GroupW)
    (part : List (BitVec 129) × List (BitVec 128)) : Prog (BitVec 128) := do
  let gc := t * G.n + c
  let pk ← childFromSig G.child idx gc word part.1
  climb (fnodeWord idx) gc part.2 0 pk G.a

end ShrincsGolfCandidate.BigRung.Spec
