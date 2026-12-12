import ShrincsGolfCandidate.Match.SkelScheme

/-!
# Keygen and signing with any tree search (`BudGen.lean`)

Copies of `keygenIdeal` and `signIdeal` (`SkelScheme.lean`) with two searches as arguments: `S` for the top tree, `U` for the searches that offer their top pairs to
the message hash of the leaf above: trees 2 down to 0 and the few-time top (`ftsOfferU`), in top-down order (`T2 -> T1 -> T0 -> FTS -> signTopM`).
With `searchM` and `askU fullU` they are the originals (`signIdealS_self`).
-/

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

def htTreeS (S : SearchFn) (seed : BitVec 128) (l tree : Nat) : OracleComp HashSpec TreeOut := do
  let (tips, _) ← htLeavesM seed l tree none
  let t ← S (htCtx l tree tips) (htShape l) (htHeight l)
  pure ⟨tips, t⟩

def keygenIdealS (S : SearchFn) (sk : SecretKey) : OracleComp HashSpec PublicKey := do
  let t ← htTreeS S (skSeedOf sk) 3 0
  let p := (t.top.map nodesOf).getD (0, 0)
  let ans ← hQuery (wireHN 3 0 0 8 0 p.1 p.2)
  pure (pkRootOf ans)

/-- What `ht_tree` returns for trees 0 to 2: leaf tips, saved active-leaf chain values, and the accepted pair with its answer. -/
structure TreeU where
  tips : List (List Node)
  saved : List (List Node)
  top : Option ((VT × VT) × BitVec 256)

/-- Tree `l` (0 to 2) with the joint search; `tr`, `lf`, `cr`: tree, leaf and carry of layer `l + 1`. -/
def htTreeU (U : WordFn) (seed : BitVec 128) (l tree : Nat) (saveLf : Nat) (tr lf cr : Nat) : OracleComp HashSpec TreeU := do
  let (tips, saved) ← htLeavesM seed l tree (some saveLf)
  let t ← U (upCtx (htCtx l tree tips) (htHeight l) (l + 1) tr lf) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l)
  pure ⟨tips, saved, t⟩

def signTreeS (U : WordFn) (seed : BitVec 128) (p : HTPos) (l : Nat) (auth0Up : Node) : OracleComp HashSpec (Nat ⊕ TreeSignOut) := do
  let cr := (auth0Strip (l + 1) auth0Up).2
  let t ← htTreeU U seed l (htTree l p.nat) (p.leafAt l) (htTree (l + 1) p.nat) (p.leafAt (l + 1)) cr
  match t.top with
  | none => pure (.inl (l + 1))
  | some (q, a) =>
      pure (.inr ⟨q, some t.saved, (decodeHWotsTarget (l + 1) cr a).getD []⟩)

/-- **The few-time top with the joint search `U`**: offers its top pairs to leaf `lf0` of layer 0 using carry from `sib`. -/
def ftsOfferU (U : WordFn) (seed : BitVec 128) (gd : GoodDigest) (sib : Node) : OracleComp HashSpec (Option (FtsOut × List Nat)) := do
  let (tops, g, eds) ← ftsRoundsM seed gd ROUNDS []
  let cr := (auth0Strip 0 sib).2
  let t ← U (upCtx (ftsCtx gd.pos.nat tops) gd.pos.uLog 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0)) (accU (skipOK 0) 0 cr) (ftsShape gd.pos.uLog) gd.pos.uLog
  pure (t.map fun x => let o := openPair x.1 (route gd.pos.uLog (gd.owner 0)); (⟨nodesOf x.1, g, eds, o.1, o.2⟩, (decodeHWotsTarget 0 cr x.2).getD []))

/-- Reuse a cached tree result if present, otherwise run `signTreeS`. -/
def getTreeS (U : WordFn) (seed : BitVec 128) (p : HTPos) (l : Nat) (auth0Up : Node) (cache : Option TreeCache) : OracleComp HashSpec (Nat ⊕ TreeSignOut) :=
  match cache with
  | some tc => pure (.inr ⟨tc.pair, none, tc.dsUp⟩)
  | none => signTreeS U seed p l auth0Up

/-- **One attempt (top-down: `T2 -> T1 -> T0 -> FTS -> openLayerM/signTopM`)**, reusing cached `c2`/`c1` trees. -/
def signAttemptS (_S : SearchFn) (U : WordFn) (seed : BitVec 128) (t3 : Top) (c2 c1 : Option TreeCache) (r : RVal) (gd : GoodDigest) :
    OracleComp HashSpec ((Nat × Option TreeCache × Option TreeCache) ⊕ Sig) := do
  let a3 := (authPath 3 (gd.pos.leafAt 3) t3.pair).1.getD 0 0
  match ← getTreeS U seed gd.pos 2 a3 c2 with
  | .inl c => pure (.inl (c, none, none))
  | .inr t2 => do
    let tc2 : TreeCache := ⟨t2.pair, t2.dsUp⟩
    let a2 := (authPath 2 (gd.pos.leafAt 2) t2.pair).1.getD 0 0
    match ← getTreeS U seed gd.pos 1 a2 c1 with
    | .inl c => pure (.inl (c, some tc2, none))
    | .inr t1 => do
      let tc1 : TreeCache := ⟨t1.pair, t1.dsUp⟩
      let a1 := (authPath 1 (gd.pos.leafAt 1) t1.pair).1.getD 0 0
      match ← signTreeS U seed gd.pos 0 a1 with
      | .inl c => pure (.inl (c, some tc2, some tc1))
      | .inr t0 => do
        let a0 := (authPath 0 (gd.pos.leafAt 0) t0.pair).1.getD 0 0
        match ← ftsOfferU U seed gd a0 with
        | none => pure (.inl (0, some tc2, some tc1))
        | some (f, d0) => do
          let o3 ← signTopM seed t3 gd.pos t2.dsUp
          let o2 ← openLayerM seed gd.pos 2 t2 t1.dsUp
          let o1 ← openLayerM seed gd.pos 1 t1 t0.dsUp
          let o0 ← openLayerM seed gd.pos 0 t0 d0
          pure (.inr (encodeSig (mkSig r gd.pos f fun l => [o0, o1, o2, o3].getD l o3)))

def signLoopS (S : SearchFn) (U : WordFn) (seed : BitVec 128) (msg : Message) (t3 : Top) (r0 : RVal) :
    Nat → Nat → Nat → List Nat → List (Nat × Nat) → List (Nat × TreeCache) → List ((Nat × Nat) × TreeCache) → OracleComp HashSpec (Option Sig)
  | 0, _, _, _, _, _, _ => pure none
  | fuel + 1, trial, rej, bad3, bad2, c2, c1 => do
      let ans ← hQuery (wireHMsg96 (rAt r0 trial) msg)
      match decodeHMsgTarget (fun lf3 => (authTopStrip (topSib t3 lf3)).2) ans with
      | none => signLoopS S U seed msg t3 r0 fuel (trial + 1) rej bad3 bad2 c2 c1
      | some gd =>
          let lf3 := gd.pos.lf3.val
          let lf2 := gd.pos.lf2.val
          if bad3.contains lf3 || bad2.contains (lf3, lf2) then signLoopS S U seed msg t3 r0 fuel (trial + 1) rej bad3 bad2 c2 c1
          else match ← signAttemptS S U seed t3 (c2.lookup lf3) (c1.lookup (lf3, lf2)) (rAt r0 trial) gd with
            | .inr sig => pure (some sig)
            | .inl (l, tc2?, tc1?) =>
                let b3 := if l = 3 then lf3 :: bad3 else bad3
                let b2 := if l = 2 then (lf3, lf2) :: bad2 else bad2
                let c2' := match tc2? with | some tc => (lf3, tc) :: c2 | none => c2
                let c1' := match tc1? with | some tc => ((lf3, lf2), tc) :: c1 | none => c1
                if 3 < l then pure none
                else if rej + 1 > REJ_CAP then pure none
                else signLoopS S U seed msg t3 r0 fuel (trial + 1) (rej + 1) b3 b2 c2' c1'

def signWithFuelS (S : SearchFn) (U : WordFn) (fuel : Nat) (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option Sig) := do
  let t ← htTreeS S (skSeedOf sk) 3 0
  match t.top with
  | none => pure none
  | some p => do
      let a ← hQuery (wirePrfMsg (skPrfOf sk) msg)
      signLoopS S U (skSeedOf sk) msg ⟨p⟩ (rOfAns a) fuel 0 0 [] [] [] []

def signIdealS (S : SearchFn) (U : WordFn) (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option Sig) := signWithFuelS S U M_FTS sk msg

theorem keygenIdealS_searchM (sk : SecretKey) : keygenIdealS searchM sk = keygenIdeal sk := by
  unfold keygenIdealS keygenIdeal htTreeS htTreeM; rfl

theorem signTreeS_self (seed : BitVec 128) (p : HTPos) (l : Nat) (auth0Up : Node) :
    signTreeS (askU fullU) seed p l auth0Up = signTreeM seed p l auth0Up := by
  simp only [signTreeS, htTreeU, signTreeM, askU, bind_assoc, pure_bind]
  refine bind_congr fun lv => bind_congr fun t => ?_
  rcases t with _ | q
  · simp only [pure_bind]
  · simp only [bind_assoc, pure_bind, upCtx, if_true]

theorem ftsOfferU_self (seed : BitVec 128) (gd : GoodDigest) (sib : Node) : ftsOfferU (askU fullU) seed gd sib = ftsOfferM seed gd sib := by
  simp only [ftsOfferU, ftsOfferM, askU, bind_assoc]
  refine bind_congr fun x => ?_
  obtain ⟨tops, g, eds⟩ := x
  dsimp only
  refine bind_congr fun t => ?_
  rcases t with _ | q
  · simp only [pure_bind, Option.map_none]
  · simp only [bind_assoc, pure_bind, Option.map_some, upCtx, if_true]

theorem getTreeS_self (seed : BitVec 128) (p : HTPos) (l : Nat) (auth0Up : Node) (cache : Option TreeCache) :
    getTreeS (askU fullU) seed p l auth0Up cache = getTreeM seed p l auth0Up cache := by
  cases cache with
  | some _ => rfl
  | none => exact signTreeS_self ..

theorem signAttemptS_self (seed : BitVec 128) (t3 : Top) (c2 c1 : Option TreeCache) (r : RVal) (gd : GoodDigest) :
    signAttemptS searchM (askU fullU) seed t3 c2 c1 r gd = signAttemptM seed t3 c2 c1 r gd := by
  unfold signAttemptS signAttemptM
  dsimp only
  rw [getTreeS_self]
  refine bind_congr fun x2 => ?_; cases x2 with
  | inl c => rfl
  | inr t2 =>
    dsimp only; rw [getTreeS_self]
    refine bind_congr fun x1 => ?_; cases x1 with
    | inl c => rfl
    | inr t1 =>
      dsimp only; rw [signTreeS_self]
      refine bind_congr fun x0 => ?_; cases x0 with
      | inl c => rfl
      | inr t0 =>
        dsimp only; rw [ftsOfferU_self]; rfl

theorem signLoopS_self (seed : BitVec 128) (msg : Message) (t3 : Top) (r0 : RVal) : ∀ fuel trial rej b3 b2 c2 c1,
    signLoopS searchM (askU fullU) seed msg t3 r0 fuel trial rej b3 b2 c2 c1 = signLoopM seed msg t3 r0 fuel trial rej b3 b2 c2 c1
  | 0, _, _, _, _, _, _ => rfl
  | fuel + 1, trial, rej, b3, b2, c2, c1 => by
    rw [signLoopS, signLoopM]
    refine bind_congr fun ans => ?_
    cases decodeHMsgTarget (fun lf3 => (authTopStrip (topSib t3 lf3)).2) ans with
    | none => exact signLoopS_self seed msg t3 r0 fuel _ _ _ _ _ _
    | some gd =>
      dsimp only
      by_cases hb : (b3.contains gd.pos.lf3.val || b2.contains (gd.pos.lf3.val, gd.pos.lf2.val)) = true
      · rw [if_pos hb, if_pos hb]; exact signLoopS_self seed msg t3 r0 fuel _ _ _ _ _ _
      · rw [if_neg hb, if_neg hb, signAttemptS_self]
        refine bind_congr fun res => ?_
        cases res with
        | inr sig => rfl
        | inl x =>
          obtain ⟨l, tc2?, tc1?⟩ := x
          dsimp only
          by_cases h1 : 3 < l
          · rw [if_pos h1, if_pos h1]
          · rw [if_neg h1, if_neg h1]
            by_cases h2 : rej + 1 > REJ_CAP
            · rw [if_pos h2, if_pos h2]
            · rw [if_neg h2, if_neg h2]; exact signLoopS_self seed msg t3 r0 fuel _ _ _ _ _ _

theorem signWithFuelS_self (fuel : Nat) (sk : SecretKey) (msg : Message) :
    signWithFuelS searchM (askU fullU) fuel sk msg = signWithFuel fuel sk msg := by
  unfold signWithFuelS signWithFuel htTreeS htTreeM
  refine bind_congr fun t => ?_
  cases t.top with
  | none => rfl
  | some p => exact bind_congr fun a => signLoopS_self ..

theorem signIdealS_self (sk : SecretKey) (msg : Message) : signIdealS searchM (askU fullU) sk msg = signIdeal sk msg :=
  signWithFuelS_self M_FTS sk msg

end ShrincsGolfCandidate.S2769.Bud
