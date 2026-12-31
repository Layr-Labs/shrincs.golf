import ShrincsGolfCandidate.S2795.RedCircuitSign
import ShrincsGolfCandidate.S2795.RedDiscFts
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Red
open ShrincsGolf ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
def hist (sd : List GoodDigest) (pos : Nat) : Set Choice := {c | ∃ p : HTPos, p.nat = pos ∧ ⟨p, c⟩ ∈ sd}
abbrev Words : Type := WotsLeaf → Option (List Nat)
inductive Sent (sd : List GoodDigest) (sw : Words) : Label → Prop
  | top (b : Fin 2) : Sent sd sw (.inr (topChild b))
  | edge (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val) (d : Fin (roundL r.val)) (i : Fin (2 ^ (d.val + 1))) (st : Nat)
      (hst : st ≤ cap r.val d.val) (h : EdgeSent (posU pos.val) (hist sd pos.val) r.val ow.val d.val i.val st) :
      Sent sd sw (edgeLabel pos r ow d i st hst)
  | guard (pos : PosN) (ow : Fin 512) (x : Fin 4) (st : Nat) (hst : st ≤ 19)
      (h : ∃ c ∈ hist sd pos.val, owner (posU pos.val) c 14 = ow.val ∧ c.leaf 14 = x.val ∧ 19 - c.digit 14 2 = st) :
      Sent sd sw (guardLabel pos ow x st hst)
  | tree (pos : PosN) (k i : Nat) (hk : k ≤ posULog pos.val - 1) (hi : i < 2 ^ (posULog pos.val - k))
      (h : ∃ c ∈ hist sd pos.val, owner (posU pos.val) c 0 / 2 ^ k ^^^ 1 = i) : Sent sd sw (.inr (ownerNode pos k i hk hi))
  | chain (l : Fin 4) (tree : TreeN l.val) (lf : Fin (htN l.val)) (ci : Fin (htL l.val)) (st : Nat) (hst : st ≤ htW l.val - 1)
      (h : ∃ ds, sw ⟨l, tree, lf⟩ = some ds ∧ htW l.val - 1 - ds.getD ci.val 0 = st) : Sent sd sw (chainLabel l tree lf ci st hst)
  | path (l : Fin 4) (tree : TreeN l.val) (k i : Nat) (hk : k < htHeight l.val) (hi : i < htWidth l.val k)
      (h : ∃ lf : Fin (htN l.val), (sw ⟨l, tree, lf⟩).isSome ∧ shallow l.val lf.val ≤ k ∧
        leafIdx l.val lf.val / 2 ^ (k - shallow l.val lf.val) ^^^ 1 = i) : Sent sd sw (.inr (htNode l tree k i hk.le hi))
inductive Disclosed (sd : List GoodDigest) (sw : Words) : Label → Prop
  | sent {u : Label} (h : Sent sd sw u) : Disclosed sd sw u
  | step (s : Site) (h : ∀ u ∈ parents s, Disclosed sd sw u) : Disclosed sd sw (.inr s)
def ChainK (sw : Words) (w : WotsLeaf) (ci st : Nat) : Prop := ∃ ds, sw w = some ds ∧ htW w.l.val - 1 - ds.getD ci 0 ≤ st
def NodeK (sw : Words) (l : Fin 4) (tree : TreeN l.val) (k i : Nat) : Prop :=
  (l.val = 3 ∧ 8 ≤ k) ∨ ∃ lf : Fin (htN l.val), (sw ⟨l, tree, lf⟩).isSome ∧ shallow l.val lf.val ≤ k ∧
    (leafIdx l.val lf.val / 2 ^ (k - shallow l.val lf.val) = i ∨
      k < htHeight l.val ∧ leafIdx l.val lf.val / 2 ^ (k - shallow l.val lf.val) ^^^ 1 = i)
def DiscK (sd : List GoodDigest) (sw : Words) : Label → Prop
  | .inl (.inl g) => GuardK (posU g.pos.val) (hist sd g.pos.val) g.owner.val g.leaf.val 0
  | .inl (.inr c) => ChainK sw ⟨c.l, c.tree, c.leaf⟩ c.ci.val 0
  | .inr (.bgsGuard pos ow x st) => GuardK (posU pos.val) (hist sd pos.val) ow.val x.val (st.val + 1)
  | .inr (.bgsMerge pos r ow x) => EdgeK (posU pos.val) (hist sd pos.val) r.val ow.val (roundL r.val - 1) x.val 0
  | .inr (.bgsEdge pos r ow d i st) => EdgeK (posU pos.val) (hist sd pos.val) r.val ow.val d.val i.val (st.val + 1)
  | .inr (.bgsNode pos r ow d i _) =>
    if d.val = 0 then TreeK (posU pos.val) (hist sd pos.val) 0 ow.val
    else EdgeK (posU pos.val) (hist sd pos.val) r.val ow.val (d.val - 1) i.val 0
  | .inr (.bgsMerkle pos h i) => TreeK (posU pos.val) (hist sd pos.val) (h.val + 1) i.val
  | .inr (.htF l tree lf ci st) => ChainK sw ⟨l, tree, lf⟩ ci.val (st.val + 1)
  | .inr (.htLeaf l tree lf) => NodeK sw l tree (shallow l.val lf.val) (leafIdx l.val lf.val)
  | .inr (.htH l tree h i) => NodeK sw l tree (h.val + 1) i.val
variable {sd : List GoodDigest} {sw : Words}
theorem htCalls_zero {l k i : Nat} (hk : k = 0) (hi : i < htCalls l k) : i < htDeep l / 2 := by subst hk; exact hi
theorem htCalls_le_width {l k i : Nat} (hi : i < htCalls l k) : i < htWidth l (k + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · have := htCalls_zero rfl hi; rw [htWidth_one]; omega
  · rw [htWidth_succ (by omega)]; exact hi
end ShrincsGolfCandidate.S2795.Red
