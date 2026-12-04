import ShrincsGolfCandidate.Sparse2928.Proof.SparseOwner
import ShrincsGolfCandidate.Sparse2928.Proof.SparseRankedWords

/-! Addressed guarded-chain disclosures for a variable-depth binary row.
The terminal branch has three routing bits and four real requirements. -/
namespace ShrincsGolfCandidate.Sparse2928
abbrev Position := Fin (2^36)
abbrev Rounds := Fin 11

structure GuardShape where
  depth : Nat
  caps : Fin (depth+1) → Nat
  weight : Nat

def middleShape : GuardShape := ⟨4, RankedWords.middleCaps, 12⟩
def terminalShape : GuardShape := ⟨3, RankedWords.terminalCaps, 16⟩

abbrev Coordinate (shape : GuardShape) := Fin (shape.depth+1)
abbrev Edge (shape : GuardShape) := Fin (2^shape.depth)
abbrev Exponents (shape : GuardShape) := RankedWords.Word shape.caps shape.weight

structure OpenRow (shape : GuardShape) where
  pos : Position
  owner : Owner
  edge : Edge shape
  word : Exponents shape

structure GuardAddress where
  pos : Position
  row : Rounds
  ownerAddress : Nat
  coord : Nat
  nodeIndex : Nat
  deriving DecidableEq

variable {shape : GuardShape} (s : Rounds)

def pathChild (j : Coordinate shape) (l : Edge shape) : Nat := l.val / 2^(shape.depth-1-j.val)

def guardAddr (o : OpenRow shape) (j : Coordinate shape) (index : Nat) : GuardAddress :=
  ⟨o.pos,s,o.owner.addr,j.val,index⟩

@[simp] theorem guardAddr_eq (o t : OpenRow shape) (j k : Coordinate shape) (x y : Nat) :
    guardAddr s o j x = guardAddr s t k y ↔ o.pos=t.pos ∧ o.owner=t.owner ∧ j=k ∧ x=y := by
  simp only [guardAddr,GuardAddress.mk.injEq,true_and,Owner.addr_injective.eq_iff,Fin.val_inj]
def requestedAddr (t : OpenRow shape) (j : Coordinate shape) : GuardAddress :=
  guardAddr s t j (if j.val=shape.depth then t.edge.val else (pathChild j t.edge) ^^^ 1)

def registered (o : OpenRow shape) (addr : GuardAddress) (step : Nat) : Prop :=
  ∃ k : Coordinate shape, (addr = requestedAddr s o k ∧ shape.caps k-o.word.val k ≤ step) ∨
    (k.val≠shape.depth ∧ addr = guardAddr s o k (pathChild k o.edge))

/-- The registered starting point for a sibling can come from the prior's selected
child (whole chain from step 0), or from its transmitted sibling guard. The
secret leaf guard is available only at an exactly matching leaf. -/
def priorMeets (t o : OpenRow shape) (j : Coordinate shape) : Prop :=
  if j.val=shape.depth then o.edge=t.edge ∧ t.word.val j≤o.word.val j else
    pathChild j o.edge = (pathChild j t.edge ^^^ 1) ∨
      (pathChild j o.edge=pathChild j t.edge ∧ t.word.val j≤o.word.val j)

private theorem xor_one_inj (a b : Nat) : a ^^^ 1=b ^^^ 1 ↔ a=b := by
  constructor
  · intro h
    have h' := congrArg (fun x : Nat => x ^^^ 1) h
    simpa [Nat.xor_assoc] using h'
  · rintro rfl; rfl

/-- Address equality forces the same position and full two-symbol owner. -/
theorem registered_iff (t o : OpenRow shape) (j : Coordinate shape) :
    registered s o (requestedAddr s t j) (shape.caps j-t.word.val j) ↔
      o.pos=t.pos ∧ o.owner=t.owner ∧ priorMeets t o j := by
  have ht := t.word.property.1 j; have ho := o.word.property.1 j
  constructor
  · rintro ⟨k,h|h⟩
    · have heq := h.1
      unfold requestedAddr at heq
      obtain ⟨hp,hown,rfl,hidx⟩ := (guardAddr_eq s _ _ _ _ _ _).1 heq
      refine ⟨hp.symm,hown.symm,?_⟩
      have hd : t.word.val j≤o.word.val j := by omega
      by_cases hj : j.val=shape.depth
      · simp [priorMeets,hj] at hidx ⊢; exact ⟨Fin.ext hidx.symm,hd⟩
      · simp only [hj,if_false] at hidx
        simp only [priorMeets,hj,if_false]
        exact Or.inr ⟨((xor_one_inj _ _).1 hidx).symm,hd⟩
    · have heq := h.2
      unfold requestedAddr at heq
      obtain ⟨hp,hown,rfl,hidx⟩ := (guardAddr_eq s _ _ _ _ _ _).1 heq
      refine ⟨hp.symm,hown.symm,?_⟩
      simp only [priorMeets,h.1,if_false] at hidx ⊢
      exact Or.inl hidx.symm
  · rintro ⟨hp,hown,h⟩
    refine ⟨j,?_⟩
    by_cases hj : j.val=shape.depth
    · simp only [priorMeets,hj,if_true] at h
      left; constructor
      · simp [requestedAddr,hj,hp,hown,h.1]
      · omega
    · simp only [priorMeets,hj,if_false] at h
      rcases h with h|⟨hh,hd⟩
      · right; refine ⟨hj,?_⟩; simp [requestedAddr,hj,hp,hown,h]
      · left; constructor
        · simp [requestedAddr,hj,hp,hown,hh]
        · omega

/-- Registry coverage of every required signature node is precisely the local guard
requirements restricted to earlier histories at the same address. -/
theorem all_registered_iff {ι : Type*} (p : ι → OpenRow shape) (t : OpenRow shape) :
    (∀ j,∃ i,registered s (p i) (requestedAddr s t j) (shape.caps j-t.word.val j)) ↔
    (∀ j,∃ i,(p i).pos=t.pos ∧ (p i).owner=t.owner ∧ priorMeets t (p i) j) := by
  simp only [registered_iff]


end ShrincsGolfCandidate.Sparse2928
#print axioms ShrincsGolfCandidate.Sparse2928.all_registered_iff
