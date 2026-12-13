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

def ftsSignS (S : SearchFn) (seed : BitVec 128) (gd : GoodDigest) : OracleComp HashSpec (Option FtsOut) := do
  let (tops, g, eds) ← ftsRoundsM seed gd ROUNDS []
  let t ← S (ftsCtx gd.pos.nat tops) (ftsShape gd.pos.uLog) gd.pos.uLog
  pure (t.map fun p => let o := openPair p (route gd.pos.uLog (gd.owner 0)); ⟨nodesOf p, g, eds, o.1, o.2⟩)

def htTreeS (S : SearchFn) (seed : BitVec 128) (l tree : Nat) (pre : Option Pre) (ds : List Nat) : OracleComp HashSpec TreeOut := do
  let lv ← htLeavesM seed l tree pre ds
  let t ← S (htCtx l tree (lv.map Prod.fst)) (htShape l) (htHeight l)
  pure ⟨lv.map Prod.fst, lv.map Prod.snd, t⟩

def keygenIdealS (S : SearchFn) (sk : SecretKey) : OracleComp HashSpec PublicKey := do
  let t ← htTreeS S (skSeedOf sk) 3 0 none []
  let p := (t.top.map nodesOf).getD (0, 0)
  pkChainM p

/-- What `ht_tree` returns for trees 0 to 2: leaves, opened chain values, and the accepted pair with its answer. -/
structure TreeU where
  nds : List Node
  mids : List (List Node)
  top : Option ((VT × VT) × BitVec 256)

/-- Tree `l` (0 to 2) with the joint search; `tr`, `lf`, `cr`: tree, leaf and carry of layer `l + 1`. -/
def htTreeU (U : WordFn) (seed : BitVec 128) (l tree : Nat) (pre : Option Pre) (ds : List Nat) (tr lf cr : Nat) : OracleComp HashSpec TreeU := do
  let lv ← htLeavesM seed l tree pre ds
  let t ← U (upCtx (htCtx l tree (lv.map Prod.fst)) (htHeight l) (l + 1) tr lf) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l)
  pure ⟨lv.map Prod.fst, lv.map Prod.snd, t⟩

def signTreeS (U : WordFn) (seed : BitVec 128) (p : HTPos) (l ctr : Nat) (pre up : Pre) (ds : List Nat) : OracleComp HashSpec (Nat ⊕ (LayerOut × List Nat)) := do
  let cr := (auth0Strip (l + 1) up.nd).2
  let t ← htTreeU U seed l (htTree l p.nat) (some pre) ds (htTree (l + 1) p.nat) (p.leafAt (l + 1)) cr
  match t.top with
  | none => pure (.inl (l + 1))
  | some (q, a) =>
      let path := authPath l (p.leafAt l) t.nds q
      pure (.inr (⟨ctr, path.2, t.mids.getD (p.leafAt l) [], path.1, nodesOf q⟩, (decodeHWotsTarget (l + 1) cr a).getD []))

/-- Trees `l, ..., l + n - 1`, then layer 3: what each layer adds, or the code of the failure. `pre`: sibling leaf of layer `l`; `ds`: its word. -/
def signRestS (U : WordFn) (seed : BitVec 128) (t3 : Top) (p : HTPos) : Nat → Nat → Nat → Pre → List Nat → OracleComp HashSpec (Nat ⊕ List LayerOut)
  | 0, _, _, _, ds => do
    let o ← signTopM seed t3 p ds
    pure (.inr [o])
  | n + 1, l, ctr, pre, ds => do
    let up ← sibM seed t3 p (l + 1)
    match ← signTreeS U seed p l ctr pre up ds with
    | .inl c => pure (.inl c)
    | .inr (o, d) => do
      match ← signRestS U seed t3 p n (l + 1) 0 up d with
      | .inl c => pure (.inl c)
      | .inr os => pure (.inr (o :: os))

/-- The four layers above the few-time top `msg`, with the counter search of 2,762 in layer 0. **The signer does not use it.** Codes: 0 counter search, `l + 1`
search in tree `l`. -/
def signLayersS (U : WordFn) (seed : BitVec 128) (t3 : Top) (p : HTPos) (msg : Node × Node) : OracleComp HashSpec (Nat ⊕ List LayerOut) := do
  let s0 ← sibM seed t3 p 0
  match ← ctrM p s0.nd msg with
  | none => pure (.inl 0)
  | some (ctr, d0) => signRestS U seed t3 p 3 0 ctr s0 d0

/-- **The few-time top with the joint search `U`**: `ftsOfferM`, whose search offers its top pairs to the message hash of leaf `lf0` of layer 0; `sib` is the
sibling leaf of layer 0. The word is read from the answer that `U` returns. `none`: the search failed, a failure of leaf `lf0`. -/
def ftsOfferU (U : WordFn) (seed : BitVec 128) (gd : GoodDigest) (sib : Node) : OracleComp HashSpec (Option (FtsOut × List Nat)) := do
  let (tops, g, eds) ← ftsRoundsM seed gd ROUNDS []
  let cr := (auth0Strip 0 sib).2
  let t ← U (upCtx (ftsCtx gd.pos.nat tops) gd.pos.uLog 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0)) (accU (skipOK 0) 0 cr) (ftsShape gd.pos.uLog) gd.pos.uLog
  pure (t.map fun x => let o := openPair x.1 (route gd.pos.uLog (gd.owner 0)); (⟨nodesOf x.1, g, eds, o.1, o.2⟩, (decodeHWotsTarget 0 cr x.2).getD []))

end ShrincsGolfCandidate.S2769.Bud
