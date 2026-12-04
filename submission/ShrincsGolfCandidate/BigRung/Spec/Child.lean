/-
SPEC-B: HG-WOTS children (`big/SPEC.md` 4.2, 9.1, 10 step 2).

Signer side (`group`, `childKey`, as the reference's `_child`): for each group in order, its `s` chains
(seed and steps), the group compression FGRP, the group chain; then the child public key FPK. With a
codeword, a revealed group records `C_{g,c}[w - 1 - a_{g,c}]` for each chain, a hidden group records
`G_g[w2 - 1 - b_g]`.

Verifier side (`groupsFromSig`, as `_child_from_sig`): a revealed group walks `a_{g,c}` steps on each
chain from the transmitted value, compresses, walks the whole group chain; a hidden group walks `b_g`
group-chain steps from the transmitted value.
-/
import ShrincsGolfCandidate.BigRung.Spec.Trees

namespace ShrincsGolfCandidate.BigRung.Spec

open ShrincsGolf OracleComp OracleSpec

/-- The chain distances of a group if the codeword reveals it. -/
def GroupW.revealedDist : Option GroupW → Option (List ℕ)
  | some (.revealed a) => some a
  | _ => none

/-- The group-chain distance of a group if the codeword hides it. -/
def GroupW.hiddenDist : Option GroupW → Option ℕ
  | some (.hidden b) => some b
  | _ => none

/-- Group `g` of child `gc` of instance `idx`: its group-chain end and the values it records. -/
def group (ch : Cover.Params) (sk : SecretKey) (idx gc g : ℕ) (gw : Option GroupW) :
    Prog (BitVec 129 × List (BitVec 129)) := do
  let cs ← (List.range ch.s).mapM fun c =>
    chain (wordAF 6 gc g idx) (wordAF 7 gc g idx) c sk ch.w
      ((GroupW.revealedDist gw).map fun a => a.getD c 0)
  let a ← ask (packQuery (wordAF 8 gc g idx) (cs.map Prod.fst))
  let r ← groupChain (wordAF 9 gc g idx) (T129 a) ch.w2 (GroupW.hiddenDist gw)
  pure (r.1, cs.filterMap Prod.snd ++ r.2.toList)

/-- Child `gc` of instance `idx`: `fpk(idx, gc)` and, with a codeword, the child signature. -/
def childKey (ch : Cover.Params) (sk : SecretKey) (idx gc : ℕ) (word : Option (List GroupW)) :
    Prog (BitVec 128 × List (BitVec 129)) := do
  let gs ← (List.range ch.k).mapM fun g => group ch sk idx gc g (word.map fun ws => ws.getD g default)
  let a ← ask (packQuery (wordAF 10 gc 0 idx) (gs.map Prod.fst))
  pure (T128 a, (gs.map Prod.snd).flatten)

/-- Verifier: the group-chain ends of the groups `g, g+1, ...` of child `gc` from the codeword's entries and
the transmitted values (consumed in order: `s` per revealed group, one per hidden group). -/
def groupsFromSig (ch : Cover.Params) (idx gc : ℕ) :
    (g : ℕ) → List GroupW → List (BitVec 129) → Prog (List (BitVec 129))
  | _, [], _ => pure []
  | g, .revealed a :: rest, vals => do
      let ends ← (List.range ch.s).mapM fun c =>
        walk (wordAF 7 gc g idx) c (ch.w - 1 - a.getD c 0) (vals.getD c 0) (a.getD c 0)
      let x ← ask (packQuery (wordAF 8 gc g idx) ends)
      let e ← walk (wordAF 9 gc g idx) 0 0 (T129 x) (ch.w2 - 1)
      let es ← groupsFromSig ch idx gc (g + 1) rest (vals.drop ch.s)
      pure (e :: es)
  | g, .hidden b :: rest, vals => do
      let e ← walk (wordAF 9 gc g idx) 0 (ch.w2 - 1 - b) (vals.headD 0) b
      let es ← groupsFromSig ch idx gc (g + 1) rest vals.tail
      pure (e :: es)

/-- Verifier: the child public key from a codeword and the child signature. -/
def childFromSig (ch : Cover.Params) (idx gc : ℕ) (word : List GroupW) (vals : List (BitVec 129)) :
    Prog (BitVec 128) := do
  let ends ← groupsFromSig ch idx gc 0 word vals
  let a ← ask (packQuery (wordAF 10 gc 0 idx) ends)
  pure (T128 a)

end ShrincsGolfCandidate.BigRung.Spec
