import ShrincsGolfCandidate.Match.RedBillLaw1

/-! Mask the evaluated physical half and root pairs. Unlike a logical
index, the physical key is shared by all visits to the same pair. -/

namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Wire (wireBgsNode)

inductive Reader where
  | keygen | signer | adversary | finalVerifier

def Reader.tests (r : Reader) : Prop := r = .adversary ∨ r = .finalVerifier

/-- Depth zero is the owner root. At depth one there are two producers. -/
structure PairSite where
  pos : PosN
  owner : OwnerN pos.val 0
  depth : Fin 2
  idx : Fin (2 ^ depth.val)

namespace PairSite

variable (s : PairSite)

def k : Nat := 2 - s.depth.val
def i : Nat := 2 ^ s.depth.val * s.owner.val + s.idx.val
def node (a : Node × Node) : NodeCall := ⟨.fts s.pos,s.k,s.i,0,a.1,a.2⟩
def wire (a : Node × Node) : Query :=
  wireBgsNode s.pos.val 0 s.owner.val s.depth.val s.idx.val a.1 a.2

def known (sd : List GoodDigest) (j : Nat) : Prop :=
  EdgeK (posU s.pos.val) (hist sd s.pos.val) 0 s.owner.val s.depth.val
    (2*s.idx.val+j) (cap 0 s.depth.val)

def hidden (sd : List GoodDigest) : Prop := ¬ s.known sd 0 ∧ ¬ s.known sd 1

def evaluated (w : Plant) (a : Node × Node) : Prop :=
  s.wire a ∈ callsOf w.vals (w.sr (.fts s.pos)) (.fts s.pos)

def incident (sd : List GoodDigest) (w : Plant) (a : Node × Node) : Prop :=
  ∃ n x y, w.input (.fts s.pos) s.k s.i = some (n,x,y) ∧
    Incident sd s.pos s.owner.val s.depth.val (2*s.idx.val) a.1 a.2 x y

def masked (r : Reader) (sd : List GoodDigest) (w : Plant) (a : Node × Node) : Prop :=
  r.tests ∧ s.evaluated w a ∧ s.incident sd w a

open Classical in
/-- A mask uses a private table indexed by the wire query, even at
the shared intersection of a selected row and column. -/
noncomputable def reply (r : Reader) (sd : List GoodDigest) (w : Plant)
    (honest spare : Hash) (a : Node × Node) : BitVec 256 :=
  if s.masked r sd w a then spare (s.wire a) else honest (s.wire a)

def twoHidden (r : Reader) (sd : List GoodDigest) (w : Plant) (a : Node × Node) : Prop :=
  s.hidden sd ∧ s.masked r sd w a

/-- A different pair with the selected output is a binding strike
even after either side is revealed. -/
def output (w : Plant) (a : Node × Node) (y : BitVec 256) : Prop :=
  (∃ n x z, w.input (.fts s.pos) s.k s.i = some (n,x,z) ∧ a ≠ (x,z)) ∧
    HitNode (s.node a) y w

end PairSite
end ShrincsGolfCandidate.S2769.Red
