-- Modified 2026-12-18 by Kasimir. Paired HT0 and two-book signer completeness.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.RedPlantTree1
set_option debug.skipKernelTC true

/-! First-read keys, full charged tapes and selected trees. Root offers
use carry zero in the simulation. The overlay moves them to the carry
selected by the parent tree. -/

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

def ctxU (w : WotsLeaf) (c : Ctx) : Ctx :=
  upCtx c w.sub.height w.l.val w.tree.val w.leaf.val

def judgeU (ok : List Nat → Bool) (l cr : Nat) : Judge :=
  if l = 0 then PairedVerify.choose0 cr else accU ok l cr

def decodeU (l cr : Nat) (a : BitVec 256) : Option (List Nat) :=
  if l = 0 then (HT0.offer cr a).map Prod.fst else decodeHWotsTarget l cr a

def realU (ok : List Nat → Bool) (v : CircuitVals) (w : WotsLeaf) (carry : Nat) :
    OracleComp HashSpec (Option (VT × VT)) :=
  fullU (ctxU w (ctxOf v w.sub)) (judgeU ok w.l.val carry) w.sub.shape w.sub.height

noncomputable def runU (ok : List Nat → Bool) (v : CircuitVals) (f : Nat → BitVec 256)
    (w : WotsLeaf) := Memo.run (fixedLeaf v) f (realU ok v w 0) []

noncomputable def callsU (ok : List Nat → Bool) (v : CircuitVals) (f : Nat → BitVec 256)
    (w : WotsLeaf) := (runU ok v f w).keys

noncomputable def pairU (ok : List Nat → Bool) (v : CircuitVals) (f : Nat → BitVec 256)
    (w : WotsLeaf) := (runU ok v f w).out

noncomputable def chosenU (ok : List Nat → Bool) (v : CircuitVals) (f : Nat → BitVec 256)
    (w : WotsLeaf) (k i : Nat) : Option VT :=
  (pairU ok v f w).bind fun p => subAt w.sub.height p k i

/-- Look up the accepted pair at its original physical key. A repeat
still pays for the read but cannot consume a new random answer. -/
noncomputable def wordU (ok : List Nat → Bool) (v : CircuitVals) (f : Nat → BitVec 256)
    (w : WotsLeaf) : Option (List Nat) :=
  (pairU ok v f w).bind fun p =>
    decodeU w.l.val 0 (Memo.answer (fixedLeaf v) f (callsU ok v f w) (msgQ w p.1.val p.2.val))

open Classical in
/-- The leaf above `t`; only the top tree has none. -/
noncomputable def STree.up (t : STree) : Option WotsLeaf := if h : ∃ w : WotsLeaf, w.sub = t then some h.choose else none


noncomputable def treeProg (v : CircuitVals) (t : STree) : OracleComp HashSpec (Option (VT × VT)) :=
  match t.up with
  | some w => realU (skipOK w.l.val) v w 0
  | none => srchM (ctxOf v t) t

noncomputable def treeRun (v : CircuitVals) (f : TimeN → BitVec 256) (t : STree) :=
  Memo.run (fixedLeaf v) (stream f) (treeProg v t) []

noncomputable def callsOf (v : CircuitVals) (f : TimeN → BitVec 256) (t : STree) : List Query :=
  (treeRun v f t).keys

noncomputable def pairA (v : CircuitVals) (f : TimeN → BitVec 256) (t : STree) :=
  (treeRun v f t).out

noncomputable def chosenA (v : CircuitVals) (f : TimeN → BitVec 256) (t : STree) (k i : Nat) :=
  (pairA v f t).bind fun p => subAt t.height p k i

noncomputable def topA (v : CircuitVals) (f : TimeN → BitVec 256) (t : STree) :=
  (pairA v f t).map nodesOf

/-- The selected sibling supplies the carry. The active leaf's own
nonce need not equal its sibling's. -/
noncomputable def parentCarry (v : CircuitVals) (sr : SrchTab) (w : WotsLeaf) : Nat :=
  let t := STree.ht w.l w.tree
  let pair := (pairA v (sr t) t).getD default
  (auth0Strip w.l.val ((authPath w.l.val w.leaf.val pair).1.getD 0 0)).2

namespace Memo

variable {v : CircuitVals} {f f' : TimeN → BitVec 256} {t : STree}

theorem callsOf_once (v : CircuitVals) (f : TimeN → BitVec 256) (t : STree) :
    (callsOf v f t).Nodup := distinct _ _ _ [] (by simp)

theorem callsOf_dep {n : Nat} (h : ∀ i < n, stream f i = stream f' i) :
    (callsOf v f t)[n]? = (callsOf v f' t)[n]? := dep _ _ _ [] h

theorem callsOf_fresh {q : Query} (hq : q ∈ callsOf v f t) :
    fixedLeaf v q = none := fresh (fixedLeaf v) (stream f) (treeProg v t) [] (by simp) _ hq

theorem callsOf_replay (h : Hash)
    (hf : ∀ q ∈ (treeRun v f t).tape, ∀ a, fixedLeaf v q = some a → h q = a)
    (hk : ∀ i q, (callsOf v f t)[i]? = some q → h q = stream f i) :
    evalWithAnswerFn h (treeProg v t) = pairA v f t ∧
      S2795.Red.asked h (treeProg v t) = (treeRun v f t).tape :=
  replay _ _ _ [] h hf hk

def weight : STree → Nat → Nat
  | .ht .. => fun _ => 1
  | .fts .. => ftsWeight

theorem one (v : CircuitVals) (t : STree) : Bud.One (ctxOf v t) := by
  cases t with
  | ht => exact Bud.one_ht _ _ _
  | fts => exact Bud.one_fts _ _ _

theorem weigh (h : Hash) (v : CircuitVals) (t : STree) :
    Bud.Weigh h (ctxOf v t) (weight t) := by
  cases t with
  | ht => exact Bud.weigh_ht _ _ _ _
  | fts => exact Bud.weigh_fts _ _ _ [] (fun _ => Nat.zero_le _)

theorem room (t : STree) : t.shape.cap + t.shape.lazyHard (weight t) t.height ≤ TIMES := by
  cases t with
  | ht l tree =>
    have e : ∀ l : Fin 4, (htShape l.val).cap +
        (htShape l.val).lazyHard (fun _ => 1) (htHeight l.val) ≤ TIMES := by decide +kernel
    exact e l
  | fts p =>
    have lo : 4 ≤ posULog p.val := Nat.le_add_right _ _
    have hi := posULog_le p.val
    change (ftsShape (posULog p.val)).cap +
      (ftsShape (posULog p.val)).lazyHard ftsWeight (posULog p.val + 3) ≤ TIMES
    generalize posULog p.val = k at lo hi ⊢
    interval_cases k <;> decide +kernel

/-- Charge the full tape, including all memo hits on a failed search. -/
theorem tape_len (v : CircuitVals) (f : TimeN → BitVec 256) (t : STree) :
    (treeRun v f t).tape.length ≤ TIMES := by
  unfold treeRun treeProg
  cases hu : t.up with
  | some w =>
    have hc : Bud.One (ctxU w (ctxOf v w.sub)) := Bud.one_up (one v w.sub) _ _ _ _
    have hw : ∀ h, Bud.Weigh h (ctxU w (ctxOf v w.sub)) (weight w.sub) :=
      fun h => weigh h v w.sub
    exact (fullU_len (fixedLeaf v) (stream f) _ (judgeU (skipOK w.l.val) w.l.val 0)
      _ hc hw w.sub.shape w.sub.height).2.trans (room w.sub)
  | none =>
    cases t with
    | fts p =>
      have ex : ∃ w : WotsLeaf, w.sub = .fts p := ⟨_, ftsLeaf_sub p⟩
      rw [STree.up, dif_pos ex] at hu
      cases hu
    | ht l tree =>
      let c := htCtx l.val tree.val (leafVals v l tree)
      let P := searchM c (htShape l.val) (htHeight l.val)
      let H := oracle (fixedLeaf v) (stream f) (run (fixedLeaf v) (stream f) P []).keys
      have hh := (Signer.asked_le_blocks H P).trans
        (Bud.cost_search H (Bud.plain_ht _ _ _) (Bud.one_ht _ _ _) _ _)
      have cap : ∀ l : Fin 4, (htShape l.val).hard ≤ TIMES := by decide +kernel
      rw [show S2795.Red.asked H P = _ from (realizes (fixedLeaf v) (stream f) P).2] at hh
      exact hh.trans (cap l)

theorem callsOf_len (v : CircuitVals) (f : TimeN → BitVec 256) (t : STree) :
    (callsOf v f t).length ≤ TIMES := by
  have h := length (fixedLeaf v) (stream f) (treeProg v t) []
  rw [List.length_nil, zero_add] at h
  exact h.trans (tape_len v f t)

end Memo
end ShrincsGolfCandidate.S2769.Red
