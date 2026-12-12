import ShrincsGolfCandidate.Match.RedPlantOver1
import ShrincsGolfCandidate.Match.CovClose
import ShrincsGolfCandidate.S2795.RedBillGen

/-! # `BillLaw.lean`, part 1 (`RedBillLaw1.lean`) -/

namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist

open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme

open ShrincsGolfCandidate.S2769.Security (cE HalfBad RootBad)

open ShrincsGolfCandidate.S2795 (Choice.digit)

open ShrincsGolfCandidate.S2795.Red (EdgeSent prfMsgFrame)

open scoped ENNReal

def hist (sd : List GoodDigest) (pos : Nat) : Set Choice := {c | ∃ p : HTPos, p.nat = pos ∧ ⟨p, c⟩ ∈ sd}

/-- The word that each signed hypertree leaf opened. -/
abbrev Words : Type := WotsLeaf → Option (List Nat)

/-- Values that the signatures send, outside the searches. -/
inductive Sent (sd : List GoodDigest) (sw : Words) : Label → Prop
  | edge (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val) (d : Fin (roundL r.val)) (i : Fin (2 ^ (d.val + 1))) (st : Nat)
      (hst : st ≤ cap r.val d.val) (h : EdgeSent (posU pos.val) (hist sd pos.val) r.val ow.val d.val i.val st) :
      Sent sd sw (edgeLabel pos r ow d i st hst)
  | guard (pos : PosN) (ow : Fin 512) (x : Fin 4) (st : Nat) (hst : st ≤ 19)
      (h : ∃ c ∈ hist sd pos.val, owner (posU pos.val) c 14 = ow.val ∧ c.leaf 14 = x.val ∧ 19 - c.digit 14 2 = st) :
      Sent sd sw (guardLabel pos ow x st hst)
  | chain (w : WotsLeaf) (ci : Fin (htL w.l.val)) (st : Nat) (hst : st ≤ htW w.l.val - 1)
      (h : ∃ ds, sw w = some ds ∧ htW w.l.val - 1 - ds.getD ci.val 0 = st) : Sent sd sw (chainLabel w.l w.tree w.leaf ci st hst)
  /-- Sibling leaf of a signed leaf. -/
  | sib (w : WotsLeaf) (h : (sw w).isSome) : Sent sd sw (.inr (auth0Site w))

inductive Disclosed (sd : List GoodDigest) (sw : Words) : Label → Prop
  | sent {u : Label} (h : Sent sd sw u) : Disclosed sd sw u
  | step (s : Site) (h : ∀ u ∈ parents s, Disclosed sd sw u) : Disclosed sd sw (.inr s)

/-- **Published searches**: the top tree from the start, the tree of every signed leaf, the few-time top of every signed position. -/
def Pub (sd : List GoodDigest) (sw : Words) : STree → Prop
  | .ht l tree => l = 3 ∨ ∃ lf, (sw ⟨l, tree, lf⟩).isSome
  | .fts pos => (hist sd pos.val).Nonempty

/-- All inputs of `s` are disclosed. -/
def InOpen (sd : List GoodDigest) (sw : Words) (s : Site) : Prop := ∀ u ∈ parents s, Disclosed sd sw u

/-- The values below node `(k, i)` are disclosed; true at nodes that are not nonce nodes. -/
def LowOpen (sd : List GoodDigest) (sw : Words) (t : STree) (k i : Nat) : Prop := ∀ u, t.inputs k i = some u → Disclosed sd sw u.1 ∧ Disclosed sd sw u.2

/-- Signed words are words and obey the skip rule; they are the words on the routes of the signed digests. -/
def SkipOk (sw : Words) : Prop := ∀ w ds, sw w = some ds → WotsOK w.l.val ds ∧ startsOf w.l.val ds ≤ START_MAX

structure SignedConsistent (sd : List GoodDigest) (sw : Words) : Prop where
  ofDigest : ∀ g ∈ sd, ∀ l : Fin 4, (sw (wotsLeafAt l g.pos)).isSome
  toDigest : ∀ w, (sw w).isSome → ∃ g ∈ sd, w = wotsLeafAt w.l g.pos
  valid : ∀ w ds, sw w = some ds → WotsOK w.l.val ds

def RawVisible (sd : List GoodDigest) (sw : Words) (s : Site) : Prop :=
  Disclosed sd sw (.inr s) ∧ s.virtual = false ∧ (s.shared = false ∨ InOpen sd sw s)

/-- `w` agrees with `w0` on everything shown. -/
structure Seen (sd : List GoodDigest) (sw : Words) (w0 w : Plant) : Prop where
  gs : ∀ g, Disclosed sd sw (.inl (.inl g)) → w.gs g = w0.gs g
  fe : ∀ c, Disclosed sd sw (.inl (.inr c)) → w.vals.st c = w0.vals.st c
  av : ∀ s, RawVisible sd sw s → w.av s = w0.av s
  merge : ∀ s, s.shared = true → Disclosed sd sw (.inr s) →
    labelNode w.vals (.inr s) = labelNode w0.vals (.inr s)
  sr : ∀ t, Pub sd sw t → w.sr t = w0.sr t
  rt : w.rt = w0.rt
  /-- The forger may know which leaves of layers 0 to 3 fail: a skipped digest shows it. -/
  al : ∀ f : WotsLeaf, (pairA (w.sr f.sub) f.sub).isSome = (pairA (w0.sr f.sub) f.sub).isSome
  /-- The fold answer of a doubled leaf whose inputs are all shown. -/
  mid : ∀ m : MidN, InOpen sd sw m.site → w.mid m = w0.mid m

theorem Seen.refl {sd : List GoodDigest} {sw : Words} (w : Plant) : Seen sd sw w w :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- The search stream of the top tree fixes both children before any signatures. -/
theorem Seen.rootPair_eq {sd : List GoodDigest} {sw : Words} {w0 w : Plant} (hs : Seen sd sw w0 w) :
    rootPair w.sr = rootPair w0.sr := by
  unfold rootPair
  rw [hs.sr topTree (.inl rfl)]

theorem Seen.pk_eq {sd : List GoodDigest} {sw : Words} {w0 w : Plant} (hs : Seen sd sw w0 w) :
    w.pk = w0.pk := by
  rw [Plant.pk, Plant.pk, hs.rootPair_eq, hs.rt]

open ShrincsGolfCandidate.S2795.Red (decodeBy) in
/-- The second call of a doubled leaf, and its input. -/
noncomputable def leafFrame : Query → Option (MidN × BitVec 256) :=
  decodeBy (fun _ => True) fun a => Scheme.Fold.wireLeaf2 a.1.1.1.val a.1.2.1.val a.1.2.2.val a.2

/-- Answer of the first call at `s`: the fold answer on a doubled leaf, else the site answer. -/
def Plant.firstAns (w : Plant) (s : Site) : BitVec 256 :=
  match MidN.ofSite s with
  | some m => w.mid m
  | none => w.av s

variable {sd : List GoodDigest} {sw : Words} {w0 : Plant}

/-- The call `xs` at `s` guesses the hidden inputs. -/
def HiddenMatch (v : CircuitVals) (sd : List GoodDigest) (sw : Words) (s : Site) (xs : List Node) : Prop :=
  (∃ u ∈ parents s, ¬ Disclosed sd sw u) ∧ ∀ (i : Nat) u, (parents s)[i]? = some u → ¬ Disclosed sd sw u → xs[i]? = some (labelNode v u)

/-- A call of the search in `c.t` that the signatures have not opened. -/
def EarlyNode (sd : List GoodDigest) (sw : Words) (c : NodeCall) (w : Plant) : Prop :=
  ¬ (Pub sd sw c.t ∧ LowOpen sd sw c.t c.k c.i) ∧ c.q ∈ callsOf w.vals (w.sr c.t) c.t

/-- The answer `y` has the value of the chosen node. -/
def HitNode (c : NodeCall) (y : BitVec 256) (w : Plant) : Prop := ∃ x, chosenA (w.sr c.t) c.t c.k c.i = some x ∧ merkleNodeOf y = x.val

/-- A message call that the signatures have not opened: any pair that the search below `f` has offered. -/
def EarlyMsg (sw : Words) (f : WotsLeaf) (q : Query) (_p : Node × Node) (w : Plant) : Prop :=
  sw f = none ∧ q ∈ callsOf w.vals (w.sr f.sub) f.sub

/-- **Call `q` with the answer `y` strikes, or guesses a secret.** `tgt` holds the words that the signer uses. -/
noncomputable def queryBad (tgt : Words) (sd : List GoodDigest) (sw : Words) (q : Query) (y : BitVec 256) (w : Plant) : Prop :=
  match frame q with
  | some (s, xs) => HiddenMatch w.vals sd sw s xs ∨ s.dbl = false ∧ siteRed s y = labelNode w.vals (.inr s)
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
                ∃ ds, tgt f = some ds ∧ decodeHWotsTarget f.l.val (auth0CarryOf w.vals f) y = some ds
            | none => match leafFrame q with
              | some (m, x) => ¬ InOpen sd sw m.site ∧ x = w.mid m
              | none => False

open Classical in
noncomputable def surcharge (sd : List GoodDigest) : ℝ≥0∞ := (if HalfBad sd then 1 / 2 else 0) + if RootBad sd then 1 else 0

/-- Answers with a given Merkle node, over `2^256`; chance to guess two values of a hidden search. -/
noncomputable def mM : ℝ≥0∞ := ((2 ^ 72 * (2 ^ 64 / HI_A + 1) : Nat) : ℝ≥0∞) / 2 ^ 256

noncomputable def mG : ℝ≥0∞ := (TIMES * mM) * (TIMES * mM)

noncomputable def mW : ℝ≥0∞ := ((K_HIT_144 * 2 ^ 112 : Nat) : ℝ≥0∞) / 2 ^ 256

/-- A closed call with the signed digests and words at that time, and the answer. -/
abbrev Check : Type := List GoodDigest × Words × Query × BitVec 256

def Check.bad (tgt : Words) (ch : Check) (w : Plant) : Prop := queryBad tgt ch.1 ch.2.1 ch.2.2.1 ch.2.2.2 w

def SynHit (w : Plant) (checks : List Check) : Prop :=
  ∃ (s a b : Site) (tp : Node × Node), s.sources = some (a, b) ∧
    ∃ ca ∈ checks, ∃ cb ∈ checks,
      ca.2.2.1 = siteQuery a [tp.1, tp.2] ∧ cb.2.2.1 = siteQuery b [tp.1, tp.2] ∧
      smSyn (smA s.lane) ca.2.2.2 cb.2.2.2 = labelNode w.vals (.inr s)

end ShrincsGolfCandidate.S2769.Red
