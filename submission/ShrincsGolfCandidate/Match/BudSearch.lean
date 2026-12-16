-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.SkelScheme

set_option maxRecDepth 100000

namespace ShrincsGolfCandidate.S2769.Bud

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2795.Wire

abbrev SearchFn : Type := Ctx → Tr → Nat → OracleComp HashSpec (Option (VT × VT))
/-- A search of a tree joint with the message hash of the leaf above: the accepted pair and the answer that accepted it. -/
abbrev WordFn : Type := Ctx → Judge → Tr → Nat → OracleComp HashSpec (Option ((VT × VT) × BitVec 256))

/-- A joint search that returns the pair alone, followed by the message call of that pair. -/
def askU (U : Ctx → Judge → Tr → Nat → OracleComp HashSpec (Option (VT × VT))) : WordFn := fun c A t k => do
  match ← U c A t k with
  | none => pure none
  | some q => do
    let a ← hQuery (c.ask k 0 0 q.1.val q.2.val)
    pure (some (q, a))

/-- A search that asks the accepted message call again. The second answer is not used. -/
def againU (U : WordFn) : WordFn := fun c A t k => do
  match ← U c A t k with
  | none => pure none
  | some (q, a) => do
    let _ ← hQuery (c.ask k 0 0 q.1.val q.2.val)
    pure (some (q, a))

def htTreeS (S : SearchFn) (seed : BitVec 128) (l tree : Nat) : OracleComp HashSpec TreeOut := do
  let lv ← htLeavesM seed l tree none
  let t ← S (htCtx l tree lv.1) (htShape l) (htHeight l)
  pure ⟨t⟩

def keygenIdealS (S : SearchFn) (sk : SecretKey) : OracleComp HashSpec PublicKey := do
  let t ← htTreeS S (skSeedOf sk) 3 0
  let p := (t.top.map nodesOf).getD (0, 0)
  pkChainM p

/-- Fresh HT search, keeping the active chains and the accepted answer. -/
structure TreeU where
  active : Active
  top : Option ((VT × VT) × BitVec 256)

def htTreeU (U : WordFn) (seed : BitVec 128) (l tree lf tr parent cr : Nat) :
    OracleComp HashSpec TreeU := do
  let lv ← htLeavesM seed l tree (some lf)
  let ctx := upCtx (htCtx l tree lv.1) (htHeight l) (l + 1) tr parent
  let t ← U ctx (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l)
  pure ⟨lv.2, t⟩

def signTreeS (U : WordFn) (seed : BitVec 128) (p : HTPos) (l : Nat) (up : Node) (c : PrefixCache) :
    OracleComp HashSpec (Option (Selected × Active × PrefixCache)) := do
  let tree := htTree l p.nat
  let lf := p.leafAt l
  match c.wins.lookup (l, tree) with
  | some win =>
    let co ← coefsM seed l tree
    let lv ← htLeafM l tree lf co true
    pure (some (win, lv.2, c))
  | none =>
    let cr := (auth0Strip (l + 1) up).2
    let t ← htTreeU U seed l tree lf (htTree (l + 1) p.nat) (p.leafAt (l + 1)) cr
    match t.top with
    | none => pure none
    | some (q, a) =>
      let win : Selected := ⟨q, (decodeHWotsTarget (l + 1) cr a).getD []⟩
      pure (some (win, t.active, { c with wins := ((l,tree), win) :: c.wins }))

def ftsOfferU (U : WordFn) (seed : BitVec 128) (gd : GoodDigest) (sib : Node) : OracleComp HashSpec (Option (FtsOut × List Nat)) := do
  let (tops, g, eds) ← ftsRoundsM seed gd ROUNDS []
  let cr := (auth0Strip 0 sib).2
  let k := gd.pos.uLog + 3
  let ctx := ftsCtx gd.pos.nat tops (gd.ch.digits 0)
  let t ← U (upCtx ctx k 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0))
    (accU (skipOK 0) 0 cr) (ftsShape gd.pos.uLog) k
  pure (t.map fun x => (openFts gd x.1 g eds, (decodeHWotsTarget 0 cr x.2).getD []))

end ShrincsGolfCandidate.S2769.Bud
