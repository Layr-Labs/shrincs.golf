-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.UnsentPlantUp

/-! A folded leaf belongs to a single tree. The top tree keeps its
original leaf table and stream. Every other tree uses the bank indexed
by the unique leaf that signs it. -/

namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Wire (queryTag)
open ShrincsGolfCandidate.S2769.Red.Unsent4 (Inside Belongs tag msg_tag program)
open ShrincsGolfCandidate.S2769.BudU (adr_circ)

namespace Leak
open S2795.Red (decodeBy_spec)

abbrev LeafDraw := Site → BitVec 256

def refresh (v : CircuitVals) (g : LeafDraw) : CircuitVals :=
  {v with av := fun s => match s with
    | .htLeaf .. => g s
    | _ => v.av s}

theorem refresh_chain (v : CircuitVals) (g : LeafDraw) (l tree lf ci) :
    ∀ st hs, labelNode (refresh v g) (chainLabel l tree lf ci st hs) =
      labelNode v (chainLabel l tree lf ci st hs)
  | 0, _ => rfl
  | _+1, _ => rfl

theorem refresh_parents (v : CircuitVals) (g : LeafDraw) (l tree lf n) :
    (parents (.htLeaf l tree lf n)).map (labelNode (refresh v g)) =
      (parents (.htLeaf l tree lf n)).map (labelNode v) := by
  refine List.map_congr_left ?_
  intro u hu
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu
  exact refresh_chain _ _ _ _ _ _ _ _

theorem refresh_ctx (v : CircuitVals) (g : LeafDraw) (t : STree) :
    ctxOf (refresh v g) t = ctxOf v t := by
  cases t with
  | ht l tree => simp only [ctxOf, leafVals, refresh_parents]
  | fts p => rfl

noncomputable def slot (v : CircuitVals) (q : Query) : Option Site :=
  match frame q with
  | some (s@(.htLeaf ..), xs) =>
    if xs = (parents s).map (labelNode v) then some s else none
  | _ => none

theorem slot_key {v : CircuitVals} {q : Query} {s : Site} (h : slot v q = some s) :
    canonicalQuery v s = q := by
  unfold slot at h
  split at h
  · rename_i l tree lf n xs he
    split at h
    · rename_i e
      cases h
      rw [canonicalQuery, ← e]
      exact (decodeBy_spec he).2
    · cases h
  · cases h

theorem slot_eq (v : CircuitVals) (g : LeafDraw) (q : Query) :
    fixedLeaf (refresh v g) q = (slot v q).map g := by
  unfold fixedLeaf slot
  cases frame q with
  | none => rfl
  | some z =>
    obtain ⟨s,xs⟩ := z
    cases s <;> try rfl
    simp only [refresh_parents]
    split <;> rfl

end Leak

theorem inside_leaf (l : Fin 4) (tr : TreeN l.val) (lf : Fin (htN l.val))
    (n : Fin (mNonce l.val)) (xs : List Node) :
    Inside (.ht l tr) (siteQuery (.htLeaf l tr lf n) xs) := by
  obtain ⟨h,_,ht⟩ := adr_circ 1 (by decide) 1 l.val tr.val lf.val 0 n.val xs
  refine ⟨.inr (h.trans ?_), ht.trans (Nat.mod_eq_of_lt (PkACD.tree_lt _ _))⟩
  rw [Nat.mod_eq_of_lt (l.isLt.trans (by decide) : l.val < 16)]
  rfl

theorem slot_leaf {v : CircuitVals} {q : Query} {s : Site} (e : Leak.slot v q = some s) :
    ∃ l tr lf n, s = .htLeaf l tr lf n := by
  unfold Leak.slot at e
  split at e
  · split at e
    · cases e; exact ⟨_,_,_,_,rfl⟩
    · cases e
  · cases e

theorem slot_tree {v : CircuitVals} {q : Query} {t : STree} {l tr lf n}
    (ht : Belongs t q) (e : Leak.slot v q = some (.htLeaf l tr lf n)) :
    t = .ht l tr := by
  have he := Leak.slot_key e
  subst q
  exact belongs_inj ht (.inl (inside_leaf _ _ _ _ _))

theorem fixed_tag {v : CircuitVals} {q : Query} {a : BitVec 256}
    (e : fixedLeaf v q = some a) : queryTag q = 0 := by
  unfold fixedLeaf at e
  split at e
  · rename_i l tr lf n xs hf
    have eq := (S2795.Red.decodeBy_spec hf).2
    rw [← eq]
    exact tag (inside_leaf l tr lf n xs)
  · cases e

theorem refresh_self (v : CircuitVals) : Leak.refresh v v.av = v := by
  have he : (Leak.refresh v v.av).av = v.av := by funext s; cases s <;> rfl
  change CircuitVals.mk v.gs v.st (Leak.refresh v v.av).av = v
  rw [he]

theorem refresh_prog (v : CircuitVals) (g : Leak.LeafDraw) (t : STree) :
    treeProg (Leak.refresh v g) t = treeProg v t := by
  unfold treeProg
  cases t.up <;> simp only [realU, Leak.refresh_ctx]

theorem refresh_run (v : CircuitVals) (g g' : Leak.LeafDraw) (f : TimeN → BitVec 256) (t : STree)
    (e : ∀ l tr lf n, t = .ht l tr → g (.htLeaf l tr lf n) = g' (.htLeaf l tr lf n)) :
    treeRun (Leak.refresh v g) f t = treeRun (Leak.refresh v g') f t := by
  rw [treeRun, treeRun, refresh_prog, refresh_prog]
  refine Memo.on_domain (program v t) ?_ []
  intro q hq
  rw [Leak.slot_eq, Leak.slot_eq]
  cases hs : Leak.slot v q with
  | none => rfl
  | some s =>
    obtain ⟨l,tr,lf,n,rfl⟩ := slot_leaf hs
    exact congrArg some (e l tr lf n (slot_tree hq hs))

namespace Bank

abbrev Cell := WotsLeaf × (Site ⊕ TimeN)
abbrev Draw := (Cell ⊕ (Message × Fin (2 ^ 26))) → BitVec 256

noncomputable def route : HKey → Option Cell
  | .site (s@(.htLeaf l tr ..)) => (STree.ht l tr).up.map fun w => (w,.inl s)
  | .srch t i => t.up.map fun w => (w,.inr i)
  | _ => none

def back : Cell → HKey
  | (_, .inl s) => .site s
  | (w, .inr i) => .srch w.sub i

theorem back_route {k : HKey} {z : Cell} (he : route k = some z) : back z = k := by
  cases k with
  | site s =>
    cases s <;> simp only [route, Option.map_eq_some_iff, reduceCtorEq] at he
    obtain ⟨_,_,rfl⟩ := he
    rfl
  | srch t i =>
    obtain ⟨w,hu,rfl⟩ := Option.map_eq_some_iff.1 he
    exact congrArg (fun t => HKey.srch t i) (up_some hu)
  | _ => cases he

noncomputable def fill (t : HTab) (b : Draw) : HTab := fun k =>
  match route k with
  | none => t k
  | some z => b (.inl z)

theorem vals (t : HTab) (b : Draw) :
    (fill t b).vals = Leak.refresh t.vals (fun s => fill t b (.site s)) := by
  have he : (fill t b).vals.av = (Leak.refresh t.vals (fun s => fill t b (.site s))).av := by
    funext s; cases s <;> rfl
  change CircuitVals.mk t.vals.gs t.vals.st (fill t b).vals.av = _
  rw [he]
  rfl

theorem leaf (t : HTab) (b : Draw) (w : WotsLeaf) :
    pairA (fill t b).vals ((fill t b).sr w.sub) w.sub =
      pairU (skipOK w.l.val) (Leak.refresh t.vals (fun s => b (.inl (w,.inl s))))
        (stream fun i => b (.inl (w,.inr i))) w := by
  have es : (fill t b).sr w.sub = fun i => b (.inl (w,.inr i)) := by
    funext i; simp only [HTab.sr, fill, route, sub_up, Option.map]
  rw [vals, es]
  unfold pairA
  rw [refresh_run _ _ (fun s => b (.inl (w,.inl s))) _ _ ?_]
  · exact pairA_some (sub_up w)
  · intro l tr lf n e
    simp only [fill, route, ← e, sub_up, Option.map]

theorem top (t : HTab) (b : Draw) :
    pairA (fill t b).vals ((fill t b).sr topTree) topTree = pairA t.vals (t.sr topTree) topTree := by
  have es : (fill t b).sr topTree = t.sr topTree := by
    funext i; simp only [HTab.sr, fill, route, up_top, Option.map]
  rw [vals, es]
  unfold pairA
  rw [refresh_run _ _ t.vals.av _ _ ?_, refresh_self]
  intro l tr lf n e
  simp only [fill, route, ← e, up_top, Option.map]
  rfl

end Bank
end ShrincsGolfCandidate.S2769.Red
