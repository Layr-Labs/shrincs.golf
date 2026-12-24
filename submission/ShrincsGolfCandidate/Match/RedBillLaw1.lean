-- Modified 2026-12-18 by Kasimir to use paired digest selections and owner-dependent digits.
-- Modified 2026-12-18 by Kasimir for the paired first-layer row and cover test.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.RedPlantSite2
import ShrincsGolfCandidate.Match.RedPlantOver1
import ShrincsGolfCandidate.Match.Bind2Ht
import ShrincsGolfCandidate.S2795.RedBillGen
set_option debug.skipKernelTC true

/-! # `BillLaw.lean`, part 1 (`RedBillLaw1.lean`) -/

namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist

open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme

open ShrincsGolfCandidate.S2769.Bind2 (signedAt)

open ShrincsGolfCandidate.S2795.Red (EdgeSent prfMsgFrame)

open scoped ENNReal

def hist (sd : List PairedVerify.Item) (pos : Nat) : Set CodeW.Paired.Selection := {c | ∃ p : HTPos, p.nat = pos ∧ ⟨p, c⟩ ∈ sd}

/-- The word that each signed hypertree leaf opened. -/
abbrev Words : Type := WotsLeaf → Option (List Nat)

/-- Values that the signatures send, outside the searches. -/
inductive Sent (sd : List PairedVerify.Item) (sw : Words) : Label → Prop
  | edge (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val) (d : Fin (roundL r.val)) (i : Fin (2 ^ (d.val + 1))) (st : Nat)
      (hst : st ≤ CodeW.capAt (posU pos.val) ow.val r.val d.val) (h : CodeW.View.EdgeSent (posU pos.val) (hist sd pos.val) r.val ow.val d.val i.val st) :
      Sent sd sw (edgeLabel pos r ow d i st hst)
  | guard (pos : PosN) (ow : Fin 512) (x : Fin 4) (st : Nat) (hst : st ≤ 17)
      (h : ∃ c ∈ hist sd pos.val, CodeW.View.owner (posU pos.val) c 14 = ow.val ∧ c.leaf 14 = x.val ∧ 17 - c.digit 14 2 = st) :
      Sent sd sw (guardLabel pos ow x st hst)
  | chain (w : WotsLeaf) (ci : Fin (htL w.l.val)) (st : Nat) (hst : st ≤ PairedVerify.NewRow.width w.l.val ci.val - 1)
      (h : ∃ ds, sw w = some ds ∧ PairedVerify.NewRow.width w.l.val ci.val - 1 - ds.getD ci.val 0 = st) : Sent sd sw (chainLabel w.l w.tree w.leaf ci st hst)
  /-- Allow all nonce outputs of a signed sibling. The three inputs stay protected. -/
  | sib (w : WotsLeaf) (n : Fin (mNonce w.l.val)) (h : (sw w).isSome) : Sent sd sw (.inr (auth0Site w n))

inductive Disclosed (sd : List PairedVerify.Item) (sw : Words) : Label → Prop
  | sent {u : Label} (h : Sent sd sw u) : Disclosed sd sw u
  | step (s : Site) (h : ∀ u ∈ parents s, Disclosed sd sw u) : Disclosed sd sw (.inr s)

/-- **Published searches**: the top tree from the start, the tree of every signed leaf, the few-time top of every signed position. -/
def Pub (sd : List PairedVerify.Item) (sw : Words) : STree → Prop
  | .ht l tree => l = 3 ∨ ∃ lf, (sw ⟨l, tree, lf⟩).isSome
  | .fts pos => (hist sd pos.val).Nonempty

/-- All inputs of `s` are disclosed. -/
def InOpen (sd : List PairedVerify.Item) (sw : Words) (s : Site) : Prop := ∀ u ∈ parents s, Disclosed sd sw u

/-- The values below node `(k, i)` are disclosed; true at nodes that are not nonce nodes. -/
def LowOpen (sd : List PairedVerify.Item) (sw : Words) (t : STree) (k i : Nat) : Prop := ∀ u, t.inputs k i = some u → Disclosed sd sw u.1 ∧ Disclosed sd sw u.2

open Classical in
/-- Each position contributes once, irrespective of how often the leaf was signed. -/
noncomputable def signedStarts (sw : Words) (g : Grp) :
    Finset (Fin (htN g.1.val) × Fin (htL g.1.val)) :=
  Finset.univ.filter fun p => ∃ ds, sw ⟨g.1,g.2,p.1⟩ = some ds ∧
    PairedVerify.NewRow.width g.1 p.2 - 1 - ds.getD p.2 0 = 0

/-- The good event is a dimension bound per polynomial. A single word
may have more than two maximal digits. -/
def SkipOk (sw : Words) : Prop :=
  (∀ w ds, sw w = some ds → PairedVerify.WotsOK w.l.val ds) ∧
  ∀ g, (signedStarts sw g).card < PairedVerify.NewRow.count g.1

structure SignedConsistent (sd : List PairedVerify.Item) (sw : Words) : Prop where
  ofDigest : ∀ g ∈ sd, ∀ l : Fin 4, (sw (wotsLeafAt l g.pos)).isSome
  toDigest : ∀ w, (sw w).isSome → ∃ g ∈ sd, w = wotsLeafAt w.l g.pos
  valid : ∀ w ds, sw w = some ds → PairedVerify.WotsOK w.l.val ds

def RawVisible (sd : List PairedVerify.Item) (sw : Words) (s : Site) : Prop :=
  Disclosed sd sw (.inr s) ∧ s.virtual = false ∧ (s.shared = false ∨ InOpen sd sw s)

/-- All answers used for a successful guard are indexed by first physical read. -/
noncomputable def Plant.searchHash (w : Plant) (t : STree) : Hash :=
  Memo.oracle (fixedLeaf w.vals) (stream (w.sr t)) (callsOf w.vals (w.sr t) t)

noncomputable def Plant.selected (w : Plant) (t : STree) (k i : Nat) :=
  chosenA w.vals (w.sr t) t k i

noncomputable def Plant.input (w : Plant) (t : STree) (k i : Nat) :=
  (w.selected t k i).bind (madeOf w.vals t k i)

/-- The selected predecessor of an eighth, quarter or half guard. No winner
means there is no protected value at that coordinate. -/
noncomputable def Plant.start (w : Plant) (t : STree) (k i : Nat) : Option Node :=
  (w.input t k i).map fun (n,a,b) => chainNodeOf (w.searchHash t (t.ask k i n a b))

noncomputable def Plant.guardAt (w : Plant) (p : PosN) (o d i st : Nat) : Option Node :=
  let t := STree.fts p
  (w.start t (2-d) (2^(d+1)*o+i)).map fun start =>
    evalWithAnswerFn (w.searchHash t) (ftsChainM p.val 0 o d i 0 st start)

/-- A published few-time tree reveals upper nodes and selected nonces.
Only the guard values reachable from the signed history are public. -/
def FView (sd : List PairedVerify.Item) (p : PosN) (w0 w : Plant) : Prop :=
  (∀ k i, 3 ≤ k → (w.selected (.fts p) k i).map VT.val =
    (w0.selected (.fts p) k i).map VT.val) ∧
  (∀ i, (w.input (.fts p) 0 i).map Prod.fst = (w0.input (.fts p) 0 i).map Prod.fst) ∧
  (∀ o d i st, o < posU p.val → d < 3 → i < 2^(d+1) → st ≤ cap 0 d → CodeW.View.EdgeK (posU p.val) (hist sd p.val) 0 o d i st →
    w.guardAt p o d i st = w0.guardAt p o d i st)

/-- The call `xs` at `s` guesses the hidden inputs. -/
def HiddenMatch (v : CircuitVals) (sd : List PairedVerify.Item) (sw : Words) (s : Site) (xs : List Node) : Prop :=
  (∃ u ∈ parents s, ¬ Disclosed sd sw u) ∧ ∀ (i : Nat) u, (parents s)[i]? = some u → ¬ Disclosed sd sw u → xs[i]? = some (labelNode v u)

/-- For an evaluated pair, only the rows and columns incident to a
still-hidden selected endpoint need masking. -/
def Incident (sd : List PairedVerify.Item) (p : PosN) (o d i : Nat) (a b x y : Node) : Prop :=
  (¬ CodeW.View.EdgeK (posU p.val) (hist sd p.val) 0 o d i (cap 0 d) ∧ a = x) ∨
  (¬ CodeW.View.EdgeK (posU p.val) (hist sd p.val) 0 o d (i+1) (cap 0 d) ∧ b = y)

def EarlyNode (sd : List PairedVerify.Item) (sw : Words) (c : NodeCall) (w : Plant) : Prop :=
  c.q ∈ callsOf w.vals (w.sr c.t) c.t ∧
    match c.t, c.k with
    | .fts p, 1 => ∃ n x y, w.input c.t 1 c.i = some (n,x,y) ∧
        Incident sd p (c.i / 4) 2 (2 * (c.i % 4)) c.a c.b x y
    | .fts p, 2 => ∃ n x y, w.input c.t 2 c.i = some (n,x,y) ∧
        Incident sd p (c.i / 2) 1 (2 * (c.i % 2)) c.a c.b x y
    | .fts p, 3 => ∃ n x y, w.input c.t 3 c.i = some (n,x,y) ∧
        Incident sd p c.i 0 0 c.a c.b x y
    | _, _ => ¬ (Pub sd sw c.t ∧ LowOpen sd sw c.t c.k c.i)

/-- Output binding is independent of the input mask, including at the root. -/
def HitNode (c : NodeCall) (y : BitVec 256) (w : Plant) : Prop :=
  match c.t with
  | .fts _ => if c.k < 3 then w.start c.t c.k c.i = some (chainNodeOf y)
    else ∃ x, w.selected c.t c.k c.i = some x ∧ merkleNodeOf y = x.val
  | .ht .. => ∃ x, w.selected c.t c.k c.i = some x ∧ merkleNodeOf y = x.val

/-- Private guard addresses are separate from the static planted sites. -/
structure GuardRead where
  pos : PosN
  owner : OwnerN pos.val 0
  d : Fin 3
  i : Fin (2 ^ (d.val + 1))
  st : Fin (cap 0 d.val)
  x : Node

def GuardRead.q (a : GuardRead) : Query :=
  S2795.Wire.wireBgsGuard a.pos.val 0 a.owner.val a.d.val a.i.val a.st.val a.x

/-- Physical addresses contain the complete predecessor. A repeated
read after a merge has one key even if two candidates reach it. -/
def GuardRead.site (a : GuardRead) : Site :=
  .bgsEdge a.pos 0 a.owner ⟨a.d.val, a.d.isLt.trans (by decide)⟩ a.i a.st

theorem GuardRead.search (a : GuardRead) : a.site.inSearch = true := by
  simp [GuardRead.site, Site.inSearch, a.d.isLt]

theorem GuardRead.physical (a : GuardRead) : a.q = siteQuery a.site [a.x] := rfl

theorem GuardRead.frame_none (a : GuardRead) : frame a.q = none := by
  rw [a.physical, frame_site a.site _ rfl, a.search]
  simp

theorem GuardRead.q_inj {a b : GuardRead} (h : a.q = b.q) : a = b := by
  rw [a.physical,b.physical] at h
  obtain ⟨he,hx⟩ := siteQuery_inj (s := a.site) (t := b.site) rfl rfl h
  obtain ⟨p,o,⟨d,hd⟩,i,s,x⟩ := a
  obtain ⟨p',o',⟨d',hd'⟩,i',s',x'⟩ := b
  simp only [GuardRead.site] at he
  cases he
  cases hx
  rfl

theorem GuardRead.not_static (a : GuardRead) (sk : SecretKey) (t : HTab) (s : Site) :
    keyLoc sk t (.site s) ≠ some a.q := by
  intro e
  simp only [keyLoc] at e
  split at e
  · cases e
  · rename_i hn
    have h : frame a.q = some (s,(parents s).map (labelNode t.vals)) := by
      rw [← Option.some.inj e]
      exact (frame_site _ _ (List.length_map _)).trans (if_neg hn)
    rw [a.frame_none] at h
    cases h

/-- Only the selected, still hidden predecessor is masked. Other reads
of the same guard, including losing variants, use their memo answers. -/
def GuardRead.hidden (a : GuardRead) (sd : List PairedVerify.Item) (w : Plant) : Prop :=
  ¬ CodeW.View.EdgeK (posU a.pos.val) (hist sd a.pos.val) 0 a.owner.val a.d.val a.i.val a.st.val ∧
    w.guardAt a.pos a.owner.val a.d.val a.i.val a.st.val = some a.x

/-- Physical lookup is by first occurrence, independent of how often
a key was read or which branch reached it first. -/
noncomputable def Plant.readAt (w : Plant) (t : STree) (q : Query) : Option (BitVec 256) :=
  let keys := callsOf w.vals (w.sr t) t
  if q ∈ keys then some (stream (w.sr t) (keys.idxOf q)) else none

open Classical in
/-- Entries visible at a given signing history. A hidden predecessor
or incident pair has no entry. No private F stream or index is exposed. -/
noncomputable def publicReads (sd : List PairedVerify.Item) (sw : Words) (w : Plant) :
    (NodeCall ⊕ GuardRead) → Option (BitVec 256)
  | .inl c => if c.Ok ∧ ¬ EarlyNode sd sw c w then w.readAt c.t c.q else none
  | .inr a => if a.hidden sd w then none else w.readAt (.fts a.pos) a.q

/-- Agreement on observations. Only hypertrees expose whole streams.
Retain the public records available before each disclosure, too. -/
structure Seen (sd : List PairedVerify.Item) (sw : Words) (w0 w : Plant) : Prop where
  gs : ∀ g, Disclosed sd sw (.inl (.inl g)) → w.gs g = w0.gs g
  fe : ∀ c, Disclosed sd sw (.inl (.inr c)) → w.vals.st c = w0.vals.st c
  av : ∀ s, RawVisible sd sw s → w.av s = w0.av s
  merge : ∀ s, s.shared = true → Disclosed sd sw (.inr s) →
    labelNode w.vals (.inr s) = labelNode w0.vals (.inr s)
  sr : ∀ l tree, Pub sd sw (.ht l tree) → w.sr (.ht l tree) = w0.sr (.ht l tree)
  leaves : ∀ l tree, Pub sd sw (.ht l tree) → ∀ lf n,
    w.av (.htLeaf l tree lf n) = w0.av (.htLeaf l tree lf n)
  fts : ∀ p, Pub sd sw (.fts p) → FView sd p w0 w
  rt : w.rt = w0.rt
  top : rootPair w.vals w.sr = rootPair w0.vals w0.sr
  al : ∀ f : WotsLeaf, (pairA w.vals (w.sr f.sub) f.sub).isSome =
    (pairA w0.vals (w0.sr f.sub) f.sub).isSome

  htPair : ∀ l tree, Pub sd sw (.ht l tree) →
    pairA w.vals (w.sr (.ht l tree)) (.ht l tree) =
      pairA w0.vals (w0.sr (.ht l tree)) (.ht l tree)
  offers : ∀ f : WotsLeaf, (sw f).isSome → ∀ x y,
    w.readAt f.sub (msgQ f x y) = w0.readAt f.sub (msgQ f x y)
  records : ∀ (ds : List PairedVerify.Item) (ws : Words), (∀ g ∈ ds, g ∈ sd) → (∀ f z, ws f = some z → sw f = some z) →
    publicReads ds ws w = publicReads ds ws w0

theorem Seen.refl {sd : List PairedVerify.Item} {sw : Words} (w : Plant) : Seen sd sw w w :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
   fun _ _ _ _ _ => rfl, fun _ _ => ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩,
   rfl, rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem Seen.rootPair_eq {sd : List PairedVerify.Item} {sw : Words} {w0 w : Plant} (hs : Seen sd sw w0 w) :
    rootPair w.vals w.sr = rootPair w0.vals w0.sr := hs.top

theorem Seen.pk_eq {sd : List PairedVerify.Item} {sw : Words} {w0 w : Plant} (hs : Seen sd sw w0 w) :
    w.pk = w0.pk := by
  rw [Plant.pk, Plant.pk, hs.rootPair_eq, hs.rt]

def GuardRead.bad (a : GuardRead) (sd : List PairedVerify.Item) (y : BitVec 256) (w : Plant) : Prop :=
  let atStep := w.guardAt a.pos a.owner.val a.d.val a.i.val
  (¬ CodeW.View.EdgeK (posU a.pos.val) (hist sd a.pos.val) 0 a.owner.val a.d.val a.i.val a.st.val ∧
    atStep a.st.val = some a.x) ∨
  (atStep a.st.val ≠ some a.x ∧ atStep (a.st.val+1) = some (chainNodeOf y))

/-- The selected leaf is the single output target across all nonce queries. -/
def Site.output (s : Site) (y : BitVec 256) (w : Plant) : Prop :=
  match s with
  | .htLeaf l t lf _ =>
    ∃ node, w.selected (.ht l t) (shallow l.val lf.val) (leafIdx l.val lf.val) = some node ∧
      merkleNodeOf y = node.val
  | _ => siteRed s y = labelNode w.vals (.inr s)

/-- A message call that the signatures have not opened: any pair that the search below `f` has offered. -/
def EarlyMsg (sw : Words) (f : WotsLeaf) (q : Query) (_p : Node × Node) (w : Plant) : Prop :=
  sw f = none ∧ q ∈ callsOf w.vals (w.sr f.sub) f.sub

/-- **Call `q` with the answer `y` strikes, or guesses a secret.** `tgt` holds the words that the signer uses. -/
noncomputable def queryBad (tgt : Words) (sd : List PairedVerify.Item) (sw : Words) (q : Query) (y : BitVec 256) (w : Plant) : Prop :=
  match frame q with
  | some (s, xs) => HiddenMatch w.vals sd sw s xs ∨ s.output y w
  | none => match nodeFrame q with
    | some c => EarlyNode sd sw c w ∨ HitNode c y w
    | none => match rootFrame q with
      | some _ => False -- The root is charged on completed chains.
      | none => match prfAny q with
        | some (k, _) => skSeedOf w.key = k
        | none => match prfMsgFrame q with
          | some (k, _) => skPrfOf w.key = k
          | none => match wotsFrame q with
            | some (f, _, lt, rt) => EarlyMsg sw f q (lt, rt) w ∨
                ∃ ds, tgt f = some ds ∧ decodeU f.l.val (parentCarry w.vals w.sr f) y = some ds
            | none => ∃ a : GuardRead, a.q = q ∧ a.bad sd y w

/-- The same events as the coverage game, defined here without importing
the price tables into the physical disclosure proofs. -/
abbrev halfEvent (sd : List PairedVerify.Item) := ∃ p : HTPos, CodeW.View.someHalf p.U (signedAt sd p)
abbrev rootEvent (sd : List PairedVerify.Item) := ∃ p : HTPos, CodeW.View.someRoot p.U (signedAt sd p)

open Classical in
noncomputable def surcharge (sd : List PairedVerify.Item) : ℝ≥0∞ := (if halfEvent sd then 1 / 2 else 0) + if rootEvent sd then 1 else 0

/-- Answers with a given Merkle node, over `2^256`; chance to guess two values of a hidden search. -/
noncomputable def mM : ℝ≥0∞ := ((2 ^ 72 * (2 ^ 64 / HI_A + 1) : Nat) : ℝ≥0∞) / 2 ^ 256

noncomputable def mG : ℝ≥0∞ := (TIMES * mM) * (TIMES * mM)

noncomputable def mW : ℝ≥0∞ := ((K_HIT_144 * 2 ^ 112 : Nat) : ℝ≥0∞) / 2 ^ 256

/-- A closed call with the signed digests and words at that time, and the answer. -/
abbrev Check : Type := List PairedVerify.Item × Words × Query × BitVec 256

def Check.bad (tgt : Words) (ch : Check) (w : Plant) : Prop := queryBad tgt ch.1 ch.2.1 ch.2.2.1 ch.2.2.2 w

def SynHit (w : Plant) (checks : List Check) : Prop :=
  ∃ (s a b : Site) (tp : Node × Node), s.sources = some (a, b) ∧
    ∃ ca ∈ checks, ∃ cb ∈ checks,
      ca.2.2.1 = siteQuery a [tp.1, tp.2] ∧ cb.2.2.1 = siteQuery b [tp.1, tp.2] ∧
      smSyn (smA s.lane) ca.2.2.2 cb.2.2.2 = labelNode w.vals (.inr s)

theorem keyLoc_site (sk : SecretKey) (t : HTab) (s : Site) :
    keyLoc sk t (.site s) = if s.virtual || s.inSearch then none else some (t.siteQ s) := by
  rfl

theorem canonicalQuery_dep {t t' : HTab} (s : Site)
    (h : ∀ k, keyRk k < 2 * labelDepth (.inr s) + 1 → t k = t' k) :
    canonicalQuery t.vals s = canonicalQuery t'.vals s := by
  have hp : (fun c => t (.prf c)) = fun c => t' (.prf c) :=
    funext fun _ => h _ (by change 0 < _; omega)
  refine congrArg (siteQuery s) (List.map_congr_left ?_)
  intro u hu
  have du := labelDepth_parent_lt s hu
  rcases u with (g | c) | a
  · change seedNode ((prfPlant fun c => t (.prf c)).1 g) =
      seedNode ((prfPlant fun c => t' (.prf c)).1 g)
    rw [hp]
  · change startNode (prfPlant fun c => t (.prf c)).2 c =
      startNode (prfPlant fun c => t' (.prf c)).2 c
    rw [hp]
  · refine siteValue_congr (f := t.vals.av) (f' := t'.vals.av) a fun b hb => h (.site b) ?_
    have := (readSites_depth hb).2
    change 2 * labelDepth (.inr b) + 2 < _
    omega

namespace Memo

theorem vals_dep {t t' : HTab} (h : ∀ j, keyRk j < 5000 → t j = t' j) : t.vals = t'.vals := by
  have hp : (fun c => t (.prf c)) = fun c => t' (.prf c) :=
    funext fun _ => h _ (by change (0 : Nat) < 5000; decide)
  have hs : (fun s => t (.site s)) = fun s => t' (.site s) := funext fun s => h _ (by
    have := labelDepth_le s
    change 2 * labelDepth (.inr s) + 2 < 5000
    omega)
  unfold HTab.vals
  rw [hp, hs]

theorem search_before (x : STree) (i : TimeN) : keyRk (.srch x i) < keyRk .root := by
  have hi := i.isLt
  have hx : x.stage ≤ 4 := by cases x <;> simp only [STree.stage] <;> omega
  change 5000 + x.stage * TIMES + i.val < 5000 + 5 * TIMES
  unfold TIMES at *
  omega

/-- The location of every physical read depends only on earlier answers,
including when a folded leaf or guard is served by the cache. -/
theorem keyLoc_dep {t t' : HTab} {k : HKey}
    (h : ∀ j, keyRk j < keyRk k → t j = t' j) (sk : SecretKey) :
    keyLoc sk t k = keyLoc sk t' k := by
  cases k with
  | prf | msg | wots => rfl
  | site s =>
    have e := canonicalQuery_dep (t := t) (t' := t') s (fun j hj => h j (by
      change _ < 2 * labelDepth (.inr s) + 2
      omega))
    simp only [keyLoc_site, HTab.siteQ, e]
  | srch x i =>
    have e := vals_dep (t := t) (t' := t') fun j hj => h j (by
      change _ < 5000 + x.stage * TIMES + i.val
      omega)
    simp only [keyLoc, e]
    refine callsOf_dep fun j hj => ?_
    have hj' : j < TIMES := hj.trans i.isLt
    exact h (.srch x ⟨j % TIMES, Nat.mod_lt _ (by decide)⟩) (by
      change 5000 + x.stage * TIMES + j % TIMES < 5000 + x.stage * TIMES + i.val
      rw [Nat.mod_eq_of_lt hj']
      omega)
  | root =>
    have e := vals_dep (t := t) (t' := t') fun j hj => h j (hj.trans_le (by decide))
    have es : t.sr = t'.sr := funext fun x => funext fun i => h _ (search_before x i)
    simp only [keyLoc, e, es]
  | rootRep j =>
    fin_cases j
    · exact congrArg (fun x => some (rootRepQuery 0 x)) (h .root (by decide))
    · exact congrArg (fun x => some (rootRepQuery 1 x)) (h (.rootRep 0) (by decide))

theorem keyLoc_search_inj {sk : SecretKey} {t : HTab} {x : STree} {i j : TimeN} {q : Query}
    (hi : keyLoc sk t (.srch x i) = some q) (hj : keyLoc sk t (.srch x j) = some q) :
    i = j := by
  simp only [keyLoc] at hi hj
  obtain ⟨hi', e⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hj', e'⟩ := List.getElem?_eq_some_iff.mp hj
  have eq := congrArg (fun q => (callsOf t.vals (t.sr x) x).idxOf q) (e.trans e'.symm)
  simp only [(callsOf_once _ _ _).idxOf_getElem] at eq
  exact Fin.ext eq

/-- The preplanted HT answers never consume search indices, including
the two children of an unpublished height-one pair. -/
theorem keyLoc_search_ne_leaf (sk : SecretKey) (t : HTab) (x : STree) (i : TimeN)
    (l : Fin 4) (tree : TreeN l.val) (lf : Fin (htN l.val)) (n : Fin (mNonce l.val)) :
    keyLoc sk t (.srch x i) ≠ some (canonicalQuery t.vals (.htLeaf l tree lf n)) := by
  intro e
  have he := callsOf_fresh (v := t.vals) (f := t.sr x) (t := x)
    (List.mem_of_getElem? (i := i.val) e)
  unfold fixedLeaf canonicalQuery at he
  rw [frame_site _ _ (List.length_map _)] at he
  simp [Site.virtual,Site.shared,Site.inSearch] at he

end Memo

/-! ### Monotone disclosure, common guesses and two-answer hits -/

theorem disclosed_mono {sd sd' : List PairedVerify.Item} {sw sw' : Words}
    (hd : ∀ g ∈ sd, g ∈ sd') (hw : ∀ w ds, sw w = some ds → sw' w = some ds)
    {u : Label} (h : Disclosed sd sw u) : Disclosed sd' sw' u := by
  have hh : ∀ p, ∀ c ∈ hist sd p, c ∈ hist sd' p :=
    fun _ _ ⟨q, e, hq⟩ => ⟨q, e, hd _ hq⟩
  induction h with
  | step s _ ih => exact .step s ih
  | sent hs =>
    apply Disclosed.sent
    cases hs with
    | edge pos r ow d i st hst he =>
      obtain ⟨c, hc, e⟩ := he
      exact .edge pos r ow d i st hst ⟨c, hh _ c hc, e⟩
    | guard pos ow x st hst hg =>
      obtain ⟨c, hc, e⟩ := hg
      exact .guard pos ow x st hst ⟨c, hh _ c hc, e⟩
    | chain w ci st hst hc =>
      obtain ⟨ds, e, hdigit⟩ := hc
      exact .chain w ci st hst ⟨ds, hw w ds e, hdigit⟩
    | sib w n hs =>
      obtain ⟨ds, e⟩ := Option.isSome_iff_exists.mp hs
      exact .sib w n (Option.isSome_iff_exists.mpr ⟨ds, hw w ds e⟩)

theorem rawVisible_mono {sd sd' : List PairedVerify.Item} {sw sw' : Words}
    (hd : ∀ g ∈ sd, g ∈ sd') (hw : ∀ w ds, sw w = some ds → sw' w = some ds)
    {s : Site} (h : RawVisible sd sw s) : RawVisible sd' sw' s := by
  exact ⟨disclosed_mono hd hw h.1, h.2.1,
    h.2.2.imp_right fun ho u hu => disclosed_mono hd hw (ho u hu)⟩

theorem MergeGroup.hiddenMatch_eq (g : MergeGroup) (i j : Fin 8)
    (v : CircuitVals) (sd : List PairedVerify.Item) (sw : Words) (xs : List Node) :
    HiddenMatch v sd sw (g.site i) xs ↔ HiddenMatch v sd sw (g.site j) xs := by
  unfold HiddenMatch
  rw [g.parents_eq i j]

theorem SynHit.mono {w : Plant} {l l' : List Check}
    (hc : ∀ ch ∈ l, ch ∈ l') (h : SynHit w l) : SynHit w l' := by
  obtain ⟨s, a, b, tp, hs, ca, ha, cb, hb, hit⟩ := h
  exact ⟨s, a, b, tp, hs, ca, hc ca ha, cb, hc cb hb, hit⟩

end ShrincsGolfCandidate.S2769.Red
