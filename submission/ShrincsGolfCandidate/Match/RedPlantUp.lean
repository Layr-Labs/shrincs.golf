import ShrincsGolfCandidate.Match.RedPlantTree1

/-!
# Trees whose top pair depends on the message hash above (`RedPlantUp.lean`)

Definitions. `t.up` is the leaf above a tree of layers 0 to 2 or a few-time top; no counter is sent. `callsOf`, `pairA`, `chosenA`, `topA` are the calls and the result of the signer's
search in any tree: `callsU`, `pairU` of the leaf above if there is one, else `srchCalls`, `pairOf`. All of them, and the word `wordU` of that leaf, depend on
the tree's own stream only (`Unsent4.lean`).
-/

namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme

/-- The tree that leaf `w` signs. -/
def WotsLeaf.sub (w : WotsLeaf) : STree :=
  if h0 : w.l.val = 0 then .fts ⟨w.below, lt_of_lt_of_eq w.below_lt (by rw [h0]; rfl)⟩
  else .ht ⟨w.l.val - 1, by omega⟩ ⟨w.below, lt_of_lt_of_eq w.below_lt (by
    have := w.l.isLt
    rw [htTreeBits_succ (w.l.val - 1) (by omega), Nat.sub_add_cancel (by omega), Nat.add_comm])⟩

/-- The leaf of layer 0 above the few-time top `pos`. -/
def ftsLeaf (pos : PosN) : WotsLeaf :=
  ⟨0, ⟨pos.val / 512, by have := pos.isLt; show pos.val / 512 < 2 ^ 28; omega⟩, ⟨pos.val % 512, (Nat.mod_lt _ (by decide)).trans_eq (by decide)⟩⟩

theorem ftsLeaf_sub (pos : PosN) : (ftsLeaf pos).sub = .fts pos :=
  (dif_pos rfl).trans (congrArg STree.fts (Fin.ext (show pos.val / 512 * 2 ^ 9 + pos.val % 512 = pos.val by omega)))

def msgQ (w : WotsLeaf) (a b : Node) : Query := wotsQuery w 0 a b

/-- The context `c` of the tree below `w`, with the message hash as its root call. -/
def ctxU (w : WotsLeaf) (c : Ctx) : Ctx := ⟨fun k i n a b => if k = w.sub.height then msgQ w a b else c.ask k i n a b, c.lv⟩

/-- The search below `w` for carry 0, on a stream: its calls and its result. -/
noncomputable def callsU (ok : List Nat → Bool) (v : CircuitVals) (f : Nat → BitVec 256) (w : WotsLeaf) : List Query :=
  (runS f (fullU (ctxU w (ctxOf v w.sub)) (accU ok w.l.val 0) w.sub.shape w.sub.height) 0).2
noncomputable def pairU (ok : List Nat → Bool) (f : Nat → BitVec 256) (w : WotsLeaf) : Option (VT × VT) :=
  (runS f (fullU ⟨w.sub.ask, fun _ _ => 0⟩ (accU ok w.l.val 0) w.sub.shape w.sub.height) 0).1
noncomputable def chosenU (ok : List Nat → Bool) (f : Nat → BitVec 256) (w : WotsLeaf) (k i : Nat) : Option VT := (pairU ok f w).bind fun p => subAt w.sub.height p k i

/-- The word of `w`: the last call of a successful search is the accepted message call. -/
noncomputable def wordU (ok : List Nat → Bool) (f : Nat → BitVec 256) (w : WotsLeaf) : Option (List Nat) := (pairU ok f w).bind fun _ =>
  decodeHWotsTarget w.l.val 0 (f ((runS f (fullU ⟨w.sub.ask, fun _ _ => 0⟩ (accU ok w.l.val 0) w.sub.shape w.sub.height) 0).2.length - 1))

open Classical in
/-- The leaf above `t`; only the top tree has none. -/
noncomputable def STree.up (t : STree) : Option WotsLeaf := if h : ∃ w : WotsLeaf, w.sub = t then some h.choose else none

/-- Calls of the signer's search in `t`, in order, for carry 0. -/
noncomputable def callsOf (v : CircuitVals) (f : TimeN → BitVec 256) (t : STree) : List Query :=
  match t.up with
  | some w => callsU (skipOK w.l.val) v (stream f) w
  | none => srchCalls v f t
/-- Its result. -/
noncomputable def pairA (f : TimeN → BitVec 256) (t : STree) : Option (VT × VT) :=
  match t.up with
  | some w => pairU (skipOK w.l.val) (stream f) w
  | none => pairOf f t
noncomputable def chosenA (f : TimeN → BitVec 256) (t : STree) (k i : Nat) : Option VT := (pairA f t).bind fun p => subAt t.height p k i
noncomputable def topA (f : TimeN → BitVec 256) (t : STree) : Option (Node × Node) := (pairA f t).map nodesOf

/-- Sibling leaf node `auth0` of `w` in its own tree (depends only on `sr (.ht w.l w.tree)`). -/
noncomputable def auth0Node (sr : SrchTab) (w : WotsLeaf) : Node :=
  (authPath w.l.val w.leaf.val ((pairA (sr (.ht w.l w.tree)) (.ht w.l w.tree)).getD default)).1.getD 0 0

/-- Carry extracted from `auth0` of `w`. -/
noncomputable def auth0CarryOf (sr : SrchTab) (w : WotsLeaf) : Nat :=
  (auth0Strip w.l.val (auth0Node sr w)).2

/-- The signer's search below `w`: an answer must have the carry of `w`. -/
noncomputable def realU (ok : List Nat → Bool) (v : CircuitVals) (sr : SrchTab) (w : WotsLeaf) : OracleComp HashSpec (Option (VT × VT)) :=
  fullU (ctxU w (ctxOf v w.sub)) (accU ok w.l.val (auth0CarryOf sr w)) w.sub.shape w.sub.height

end ShrincsGolfCandidate.S2769.Red
