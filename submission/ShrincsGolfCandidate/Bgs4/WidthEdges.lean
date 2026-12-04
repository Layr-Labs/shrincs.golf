import ShrincsGolfCandidate.Bgs4.Security.Circuit

/-! Width assignment on the published #167 address graph. The public root has
    a separate 128-bit equality test and is handled by `top_parents`. -/
namespace ShrincsGolfCandidate.Bgs4.WidthEdges
open ShrincsGolfCandidate.Bgs4.Security.Circuit

def edgeBase (d : Nat) : Nat := if d = 1 ∨ d = 3 then 1 else 0

def narrow : Site → Prop
  | .bgsLeafChain _ _ _ _ step => (step.val+1) % 2 = 0
  | .bgsLeaf .. => False
  | .bgsEdgeChain _ _ _ d _ step => (edgeBase d.val + (step.val+1)) % 2 = 1
  | .bgsNode _ _ _ d _ => d.val % 2 = 0
  | .bgsMerkle _ h _ => (h.val+1) % 2 = 0 ∧ h.val+1 < BGS_U
  | .htF l _ _ _ step => (step.val+1) % 2 = 0 ∧ step.val+1 < htW l.val - 1
  | .htLeaf .. => True
  | .htH l _ h _ => (h.val+1) % 2 = 0 ∧ h.val+1 < htHeight l.val

def short : Label → Prop
  | .inl _ => True
  | .inr s => narrow s

theorem seeds_not_adjacent (s : Site) (u : Label) (hu : u ∈ parents s) (hn : narrow s) : ¬ short u := by
  cases s with
  | bgsLeafChain pos layer owner leaf step =>
    simp only [parents, List.mem_singleton] at hu
    subst u
    obtain ⟨k,hk⟩ := step
    cases k <;> simp_all [narrow, short, bgsLeafLabel] <;> omega
  | bgsLeaf => exact False.elim hn
  | bgsEdgeChain pos layer owner depth node step =>
    simp only [parents, List.mem_singleton] at hu
    subst u
    obtain ⟨d,hd⟩ := depth
    obtain ⟨k,hk⟩ := step
    unfold BGS_L at hd
    cases k with
    | zero =>
      interval_cases d <;> simp_all [narrow,short,edgeBase,bgsEdgeLabel]
    | succ k =>
      simp only [narrow,short,bgsEdgeLabel] at *
      omega
  | bgsNode pos layer owner depth idx =>
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;>
      obtain ⟨d,hd⟩ := depth <;> unfold BGS_L at hd <;>
      interval_cases d <;> simp_all [narrow,short,bgsCap,edgeBase]
  | bgsMerkle pos h idx =>
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> obtain ⟨k,hk⟩ := h <;>
      cases k <;> simp_all [short,narrow,bgsMerkleSite,bgsOwnerRootSite] <;> omega
  | htF l tree leaf chain step =>
    simp only [parents, List.mem_singleton] at hu
    subst u
    obtain ⟨k,hk⟩ := step
    cases k <;> simp_all [short,narrow,htChainLabel] <;> omega
  | htLeaf l tree leaf =>
    simp only [parents, List.mem_map] at hu
    rcases hu with ⟨c,_,rfl⟩
    obtain ⟨j,hj⟩ := l
    unfold D_LAYERS at hj
    interval_cases j <;> exact fun h => (Nat.lt_irrefl _) h.2
  | htH l tree h idx =>
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> obtain ⟨k,hk⟩ := h <;>
      cases k <;> simp_all [short,narrow,htTreeLabel] <;> omega

theorem top_parents (u : Label) (hu : u ∈ parents topRootSite) : ¬ short u := by
  simp [parents,topRootSite,List.mem_cons] at hu
  rcases hu with rfl | rfl <;> change ¬ (7 % 2 = 0 ∧ 7 < 8) <;> decide

theorem honest_message (w : WotsLeaf) : ¬ narrow (honestMsgSite w) := by
  unfold honestMsgSite
  split
  · simp [narrow,forestRootSite,BGS_U]
  · dsimp only [narrow]
    have := htHeight_pos (w.l.val-1)
    omega

end ShrincsGolfCandidate.Bgs4.WidthEdges
#print axioms ShrincsGolfCandidate.Bgs4.WidthEdges.seeds_not_adjacent
#print axioms ShrincsGolfCandidate.Bgs4.WidthEdges.top_parents
#print axioms ShrincsGolfCandidate.Bgs4.WidthEdges.honest_message
