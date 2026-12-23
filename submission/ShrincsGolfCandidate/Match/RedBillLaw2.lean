-- Modified 2026-12-18 by Kasimir to use paired digest selections and owner-dependent digits.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.RedBillLaw1
import ShrincsGolfCandidate.Match.RedPlantOver2
import ShrincsGolfCandidate.Match.RedPkEDisc
import ShrincsGolfCandidate.S2795.RedBillGen
set_option debug.skipKernelTC true

/-! Mask the evaluated physical quarter, half and root pairs. Unlike a logical
index, the physical key is shared by all visits to the same pair. -/

namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Wire (wireBgsNode)

inductive Reader where
  | keygen | signer | adversary | finalVerifier

def Reader.tests (r : Reader) : Prop := r = .adversary ∨ r = .finalVerifier

/-- Depth zero is the owner root. There are two halves and four quarters. -/
structure PairSite where
  pos : PosN
  owner : OwnerN pos.val 0
  depth : Fin 3
  idx : Fin (2 ^ depth.val)

namespace PairSite

variable (s : PairSite)

def k : Nat := 3 - s.depth.val
def i : Nat := 2 ^ s.depth.val * s.owner.val + s.idx.val
def node (a : Node × Node) : NodeCall := ⟨.fts s.pos,s.k,s.i,0,a.1,a.2⟩
def wire (a : Node × Node) : Query :=
  wireBgsNode s.pos.val 0 s.owner.val s.depth.val s.idx.val a.1 a.2

def known (sd : List PairedVerify.Item) (j : Nat) : Prop :=
  CodeW.View.EdgeK (posU s.pos.val) (hist sd s.pos.val) 0 s.owner.val s.depth.val
    (2*s.idx.val+j) (cap 0 s.depth.val)

def hidden (sd : List PairedVerify.Item) : Prop := ¬ s.known sd 0 ∧ ¬ s.known sd 1

def evaluated (w : Plant) (a : Node × Node) : Prop :=
  s.wire a ∈ callsOf w.vals (w.sr (.fts s.pos)) (.fts s.pos)

def incident (sd : List PairedVerify.Item) (w : Plant) (a : Node × Node) : Prop :=
  ∃ n x y, w.input (.fts s.pos) s.k s.i = some (n,x,y) ∧
    Incident sd s.pos s.owner.val s.depth.val (2*s.idx.val) a.1 a.2 x y

def masked (r : Reader) (sd : List PairedVerify.Item) (w : Plant) (a : Node × Node) : Prop :=
  r.tests ∧ s.evaluated w a ∧ s.incident sd w a

open Classical in
/-- A mask uses a private table indexed by the wire query, even at
the shared intersection of a selected row and column. -/
noncomputable def reply (r : Reader) (sd : List PairedVerify.Item) (w : Plant)
    (honest spare : Hash) (a : Node × Node) : BitVec 256 :=
  if s.masked r sd w a then spare (s.wire a) else honest (s.wire a)

def twoHidden (r : Reader) (sd : List PairedVerify.Item) (w : Plant) (a : Node × Node) : Prop :=
  s.hidden sd ∧ s.masked r sd w a

/-- A different pair with the selected output is a binding strike
even after either side is revealed. -/
def output (w : Plant) (a : Node × Node) (y : BitVec 256) : Prop :=
  (∃ n x z, w.input (.fts s.pos) s.k s.i = some (n,x,z) ∧ a ≠ (x,z)) ∧
    HitNode (s.node a) y w

end PairSite
end ShrincsGolfCandidate.S2769.Red

/-! # `BillLaw.lean`, part 2 (`RedBillLaw2.lean`) -/

namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist

open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme


open ShrincsGolfCandidate.S2795 (Choice.digit)

open ShrincsGolfCandidate.S2795.Red (EdgeSent prfMsgFrame)

open scoped ENNReal

/-- **Secrets given the shown values.** -/
noncomputable def rem (sd : List PairedVerify.Item) (sw : Words) (w0 : Plant) : ProbComp Plant := S2795.Red.Gen.unif (Seen sd sw w0) ⟨w0, Seen.refl w0⟩

variable {sd : List PairedVerify.Item} {sw : Words} {w0 : Plant}

/-- D1. The tree below a leaf is published exactly when the leaf has signed. -/
theorem pub_sub (hc : SignedConsistent sd sw) (w : WotsLeaf) : Pub sd sw w.sub ↔ (sw w).isSome :=
  @ShrincsGolfCandidate.S2769.Red.PkE.pub_sub sd sw hc w

/-- D2. In an unpublished tree every value below a nonce node is hidden. -/
theorem low_hidden (_hc : SignedConsistent sd sw) {t : STree} (ht : ¬ Pub sd sw t) {k i : Nat} {u : Label × Label} (hu : t.inputs k i = some u) :
    ¬ Disclosed sd sw u.1 ∧ ¬ Disclosed sd sw u.2 :=
  @ShrincsGolfCandidate.S2769.Red.PkE.low_hidden sd sw t ht k i u hu

theorem low_half (p : PosN) (o : OwnerN p.val 0)
    (h : ¬ (CodeW.View.EdgeK (posU p.val) (hist sd p.val) 0 o.val 0 0 (cap 0 0) ↔
      CodeW.View.EdgeK (posU p.val) (hist sd p.val) 0 o.val 0 1 (cap 0 0))) : halfEvent sd :=
  PkE.low_half p o h

/-- What a call costs, in the state `sd`, `sw`. -/
noncomputable def price (raw : CtrTab) (sd : List PairedVerify.Item) (sw : Words) (w0 : Plant) (q : Query) : ℝ≥0∞ :=
  Pr[fun x : BitVec 256 × Plant => queryBad (wordsOf x.2.vals x.2.sr raw).words sd sw q x.1 x.2 | S2795.Red.Gen.call (BitVec 256) (rem sd sw w0)]

/-- The expected number of bad checks. Every HT leaf has a single hash per nonce. -/
noncomputable def pot (raw : CtrTab) (sd : List PairedVerify.Item) (sw : Words) (w0 : Plant) (checks : List Check) : ℝ≥0∞ :=
  (checks.map fun ch => Pr[fun w => ch.bad (wordsOf w.vals w.sr raw).words w | rem sd sw w0]).sum

end ShrincsGolfCandidate.S2769.Red
