import ShrincsGolfCandidate.Match.SkelScheme
import ShrincsGolfCandidate.S2795.Infra

/-!
# Keygen and signing with any tree search (`BudGen.lean`)

Copies of `keygenIdeal` and `signIdeal` (`SkelScheme.lean`) with three searches as arguments: `S` for the top tree, `U` for trees 0 to 2, `UF` for the few-time tops. `U` and `UF` return the
accepted pair with the answer of its message call, so a program need not ask that call again. With `searchM`, `askU fullU` and `fullUA` they are the originals (`signIdealS_self`).
`fullUA` makes the calls of `fullU` (`compBlocks_fullUA`, `onlyQueries_fullUA`) and answers as `askU fullU` (`eval_fullUA`).

Budgets: `UnsentBudGen.lean` and the files above it.
-/

namespace ShrincsGolfCandidate.S2769.Bud

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery compBlocks evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Budgets (OnlyQueries compBlocks_map)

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

/-! ### `fullUA` -/

/-- The pair with the answer of its message call. -/
def ansU (h : Hash) (c : Ctx) (k : Nat) : Option (VT × VT) → Option ((VT × VT) × BitVec 256) :=
  Option.map fun q => (q, h (c.ask k 0 0 q.1.val q.2.val))

theorem eval_askU (h : Hash) (U : Ctx → Judge → Tr → Nat → OracleComp HashSpec (Option (VT × VT))) (c : Ctx) (A : Judge) (t : Tr) (k : Nat) :
    evalWithAnswerFn h (askU U c A t k) = ansU h c k (evalWithAnswerFn h (U c A t k)) := by
  simp only [askU, evalWithAnswerFn_bind]
  generalize evalWithAnswerFn h (U c A t k) = o
  cases o <;> simp [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, ansU]

theorem eval_lastMA (h : Hash) (c : Ctx) (A : Judge) (k : Nat) :
    ∀ j ps, evalWithAnswerFn h (lastMA c A k j ps) = ansU h c k (evalWithAnswerFn h (lastM c A k j ps))
  | _, [] => by simp [lastMA, lastM, evalWithAnswerFn_pure, ansU]
  | j, p :: ps => by
    simp only [lastMA, lastM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    by_cases hA : A.ok (h (c.ask k 0 0 p.1.val p.2.val)) = true
    · simp [hA, ansU]
    by_cases hS : A.stop j (h (c.ask k 0 0 p.1.val p.2.val)) = true
    · simp [hA, hS, ansU]
    simp only [hA, hS, ↓reduceIte]
    exact eval_lastMA h c A k _ ps

theorem eval_tryMA (h : Hash) (c : Ctx) (A : Judge) (restA : Nat → Half → OracleComp HashSpec (Option ((VT × VT) × BitVec 256)))
    (rest : Nat → Half → OracleComp HashSpec (Option (VT × VT))) (b : Nat) (tl tr : Tr) (k : Nat)
    (hr : ∀ j H, evalWithAnswerFn h (restA j H) = ansU h c k (evalWithAnswerFn h (rest j H))) :
    ∀ n j H, evalWithAnswerFn h (tryMA c A restA b tl tr k n j H) = ansU h c k (evalWithAnswerFn h (tryM c A rest b tl tr k n j H))
  | 0, _, _ => by simp [tryMA, tryM, evalWithAnswerFn_pure, ansU]
  | n + 1, j, H => by
    simp only [tryMA, tryM, evalWithAnswerFn_bind]
    generalize evalWithAnswerFn h (fillM b (nextM c tl (k - 1) (2 * 0)) (nextM c tr (k - 1) (2 * 0 + 1)) (tl.cap + tr.cap) H) = x
    rcases x with ⟨ok, xl, xr, xs, ys, qs⟩
    cases qs with
    | nil => exact hr _ _
    | cons p q =>
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
      by_cases hA : A.ok (h (c.ask k 0 0 p.1.val p.2.val)) = true
      · simp [hA, ansU]
      by_cases hS : A.stop j (h (c.ask k 0 0 p.1.val p.2.val)) = true
      · simp [hA, hS, ansU]
      simp only [hA, hS, ↓reduceIte]
      exact eval_tryMA h c A restA rest b tl tr k hr n _ _

theorem eval_fullUA_ans (h : Hash) (c : Ctx) (A : Judge) : ∀ t k, evalWithAnswerFn h (fullUA c A t k) = ansU h c k (evalWithAnswerFn h (fullU c A t k))
  | .tip _, _ => by simp [fullUA, fullU, evalWithAnswerFn_pure, ansU]
  | .join b n tl tr, k => by
    simp only [fullUA, fullU, searchU]
    refine eval_tryMA h c A _ _ b tl tr k (fun j H => ?_) n SKIP_K _
    simp only [restUA, restU]
    split_ifs
    · simp only [evalWithAnswerFn_bind]
      exact eval_lastMA h c A k j _
    · simp [evalWithAnswerFn_pure, ansU]

/-- `fullUA` answers as `askU fullU`. -/
theorem eval_fullUA (h : Hash) (c : Ctx) (A : Judge) (t : Tr) (k : Nat) :
    evalWithAnswerFn h (fullUA c A t k) = evalWithAnswerFn h (askU fullU c A t k) := by
  rw [eval_fullUA_ans, eval_askU]

/-- `fullUA` spends the blocks of `fullU`. -/
theorem compBlocks_fullUA (h : Hash) (c : Ctx) (A : Judge) (t : Tr) (k : Nat) : compBlocks h (fullUA c A t k) = compBlocks h (fullU c A t k) := by
  rw [← fullUA_fst, compBlocks_map]

theorem onlyQueries_map_iff {P : Query → Prop} {α β : Type} (f : α → β) (oa : OracleComp HashSpec α) :
    OnlyQueries P (f <$> oa) ↔ OnlyQueries P oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp only [map_pure]; exact ⟨fun _ => trivial, fun _ => trivial⟩
  | query_bind q k ih =>
    rw [map_bind]
    exact ⟨fun hq => ⟨hq.1, fun u => (ih u).1 (hq.2 u)⟩, fun hq => ⟨hq.1, fun u => (ih u).2 (hq.2 u)⟩⟩

/-- `fullUA` makes the calls of `fullU`. -/
theorem onlyQueries_fullUA {P : Query → Prop} (c : Ctx) (A : Judge) (t : Tr) (k : Nat) : OnlyQueries P (fullUA c A t k) ↔ OnlyQueries P (fullU c A t k) := by
  rw [← fullUA_fst, onlyQueries_map_iff]

/-- Few-time rounds, then the joint search of the top with the message calls of leaf 0; `up` is the sibling leaf of layer 0. Returns the few-time part and the word of leaf 0. -/
def ftsSignS (U : WordFn) (seed : BitVec 128) (gd : GoodDigest) (up : Pre) : OracleComp HashSpec (Option (FtsOut × List Nat)) := do
  let (tops, g, eds) ← ftsRoundsM seed gd ROUNDS []
  let cr := (auth0Strip 0 up.nd).2
  let t ← U (upCtx (ftsCtx gd.pos.nat tops) gd.pos.uLog 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0)) (accU (skipOK 0) 0 cr) (ftsShape gd.pos.uLog) gd.pos.uLog
  match t with
  | none => pure none
  | some (q, a) =>
      let o := openPair q (route gd.pos.uLog (gd.owner 0))
      pure (some (⟨nodesOf q, g, eds, o.1, o.2⟩, (decodeHWotsTarget 0 cr a).getD []))

def htTreeS (S : SearchFn) (seed : BitVec 128) (l tree : Nat) (pre : Option Pre) (ds : List Nat) : OracleComp HashSpec TreeOut := do
  let lv ← htLeavesM seed l tree pre ds
  let t ← S (htCtx l tree (lv.map Prod.fst)) (htShape l) (htHeight l)
  pure ⟨lv.map Prod.fst, lv.map Prod.snd, t⟩

def keygenIdealS (S : SearchFn) (sk : SecretKey) : OracleComp HashSpec PublicKey := do
  let t ← htTreeS S (skSeedOf sk) 3 0 none []
  let p := (t.top.map nodesOf).getD (0, 0)
  let ans ← hQuery (wireHN 3 0 0 8 0 p.1 p.2)
  pure (pkRootOf ans)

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

/-- One attempt: the sibling leaf of layer 0, the few-time part, then trees 0 to 2 and layer 3. Codes: `l` search below leaf `l`. -/
def signAttemptS (S : SearchFn) (U UF : WordFn) (seed : BitVec 128) (t3 : Top) (r : RVal) (gd : GoodDigest) : OracleComp HashSpec (Nat ⊕ Sig) := do
  let s0 ← sibM seed t3 gd.pos 0
  match ← ftsSignS UF seed gd s0 with
  | none => pure (.inl 0)
  | some (f, d0) => do
    match ← signRestS U seed t3 gd.pos 3 0 0 s0 d0 with
    | .inl c => pure (.inl c)
    | .inr os => pure (.inr (encodeSig (mkSig r gd.pos f fun l => os.getD l (os.getD 3 ⟨0, 0, [], [], (0, 0)⟩))))

def signLoopS (S : SearchFn) (U UF : WordFn) (seed : BitVec 128) (msg : Message) (t3 : Top) (r0 : RVal) :
    Nat → Nat → Nat → List Nat → List (Nat × Nat) → OracleComp HashSpec (Option Sig)
  | 0, _, _, _, _ => pure none
  | fuel + 1, trial, rej, bad3, bad2 => do
      let ans ← hQuery (wireHMsg (rAt r0 trial) msg)
      match decodeHMsgTarget (fun lf3 => (authTopStrip (topSib t3 lf3)).2) ans with
      | none => signLoopS S U UF seed msg t3 r0 fuel (trial + 1) rej bad3 bad2
      | some gd =>
          let lf3 := gd.pos.lf3.val
          let lf2 := gd.pos.lf2.val
          if bad3.contains lf3 || bad2.contains (lf3, lf2) then signLoopS S U UF seed msg t3 r0 fuel (trial + 1) rej bad3 bad2
          else match ← signAttemptS S U UF seed t3 (rAt r0 trial) gd with
            | .inr sig => pure (some sig)
            | .inl l =>
                let b3 := if l = 3 then lf3 :: bad3 else bad3
                let b2 := if l = 2 then (lf3, lf2) :: bad2 else bad2
                if 3 < l then pure none
                else if rej + 1 > REJ_CAP then pure none
                else signLoopS S U UF seed msg t3 r0 fuel (trial + 1) (rej + 1) b3 b2

def signWithFuelS (S : SearchFn) (U UF : WordFn) (fuel : Nat) (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option Sig) := do
  let t ← htTreeS S (skSeedOf sk) 3 0 none []
  match t.top with
  | none => pure none
  | some p => do
      let a ← hQuery (wirePrfMsg (skPrfOf sk) msg)
      signLoopS S U UF (skSeedOf sk) msg ⟨t.nds, p⟩ (rOfAns a) fuel 0 0 [] []

def signIdealS (S : SearchFn) (U UF : WordFn) (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option Sig) := signWithFuelS S U UF M_FTS sk msg

theorem keygenIdealS_searchM (sk : SecretKey) : keygenIdealS searchM sk = keygenIdeal sk := rfl

theorem signTreeS_self (seed : BitVec 128) (p : HTPos) (l ctr : Nat) (pre up : Pre) (ds : List Nat) :
    signTreeS (askU fullU) seed p l ctr pre up ds = signTreeM seed p l ctr pre up ds := by
  simp only [signTreeS, htTreeU, signTreeM, askU, bind_assoc, pure_bind]
  refine bind_congr fun lv => bind_congr fun t => ?_
  rcases t with _ | q
  · simp only [pure_bind]
  · simp only [bind_assoc, pure_bind, upCtx, if_true]

theorem ftsSignS_self (seed : BitVec 128) (gd : GoodDigest) (up : Pre) : ftsSignS fullUA seed gd up = ftsSignM seed gd up := rfl

/-- `Bud.signAttemptS`, written out. -/
theorem signAttemptS_flat (S : SearchFn) (U UF : WordFn) (seed : BitVec 128) (t3 : Top) (r : RVal) (gd : GoodDigest) : signAttemptS S U UF seed t3 r gd = (do
    let s0 ← sibM seed t3 gd.pos 0
    match ← ftsSignS UF seed gd s0 with
    | none => pure (.inl 0)
    | some (f, d0) => do
      let s1 ← sibM seed t3 gd.pos 1
      match ← signTreeS U seed gd.pos 0 0 s0 s1 d0 with
      | .inl c => pure (.inl c)
      | .inr (o0, d1) => do
        let s2 ← sibM seed t3 gd.pos 2
        match ← signTreeS U seed gd.pos 1 0 s1 s2 d1 with
        | .inl c => pure (.inl c)
        | .inr (o1, d2) => do
          let s3 ← sibM seed t3 gd.pos 3
          match ← signTreeS U seed gd.pos 2 0 s2 s3 d2 with
          | .inl c => pure (.inl c)
          | .inr (o2, d3) => do
            let o3 ← signTopM seed t3 gd.pos d3
            pure (.inr (encodeSig (mkSig r gd.pos f fun l => [o0, o1, o2, o3].getD l o3)))) := by
  simp only [signAttemptS, signRestS, bind_assoc, pure_bind]
  refine bind_congr fun s0 => bind_congr fun f => ?_
  rcases f with _ | ⟨f, d0⟩
  · rfl
  simp only [bind_assoc]
  refine bind_congr fun s1 => bind_congr fun x => ?_
  rcases x with c | ⟨o0, d1⟩
  · simp only [pure_bind]
  simp only [bind_assoc]
  refine bind_congr fun s2 => bind_congr fun x => ?_
  rcases x with c | ⟨o1, d2⟩
  · simp only [pure_bind]
  simp only [bind_assoc]
  refine bind_congr fun s3 => bind_congr fun x => ?_
  rcases x with c | ⟨o2, d3⟩
  · simp only [pure_bind]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun o3 => ?_
  congr 5

/-! ### Answers -/


theorem signAttemptS_self (seed : BitVec 128) (t3 : Top) (r : RVal) (gd : GoodDigest) :
    signAttemptS searchM (askU fullU) fullUA seed t3 r gd = signAttemptM seed t3 r gd := by
  simp only [signAttemptS, signAttemptM, signRestS, signTreeS_self, ftsSignS_self, bind_assoc, pure_bind]
  refine bind_congr fun s0 => bind_congr fun f => ?_
  rcases f with _ | ⟨f, d0⟩
  · rfl
  simp only [bind_assoc]
  refine bind_congr fun s1 => bind_congr fun x => ?_
  rcases x with c | ⟨o0, d1⟩
  · simp only [pure_bind]
  simp only [bind_assoc]
  refine bind_congr fun s2 => bind_congr fun x => ?_
  rcases x with c | ⟨o1, d2⟩
  · simp only [pure_bind]
  simp only [bind_assoc]
  refine bind_congr fun s3 => bind_congr fun x => ?_
  rcases x with c | ⟨o2, d3⟩
  · simp only [pure_bind]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun o3 => ?_
  congr 5

theorem signLoopS_self (seed : BitVec 128) (msg : Message) (t3 : Top) (r0 : RVal) : ∀ fuel trial rej b3 b2,
    signLoopS searchM (askU fullU) fullUA seed msg t3 r0 fuel trial rej b3 b2 = signLoopM seed msg t3 r0 fuel trial rej b3 b2
  | 0, _, _, _, _ => rfl
  | fuel + 1, trial, rej, b3, b2 => by
    rw [signLoopS, signLoopM]
    simp only [signLoopS_self seed msg t3 r0 fuel, signAttemptS_self]
    rfl
theorem signIdealS_self (sk : SecretKey) (msg : Message) : signIdealS searchM (askU fullU) fullUA sk msg = signIdeal sk msg := by
  rw [signIdealS, signIdeal, signWithFuelS, signWithFuel]
  simp only [signLoopS_self]
  rfl

end ShrincsGolfCandidate.S2769.Bud
