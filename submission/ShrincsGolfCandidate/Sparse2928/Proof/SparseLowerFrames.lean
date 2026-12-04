import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperGates
namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity
open ShrincsGolf V3.Requests UpperSecurity

/-- The child node's high bit is inside the 24 high header bits. These lemmas
hold for the literal one-block encodings at every fixed lower-tree address. -/
private theorem top_single (l : BitVec 40) (a b : BitVec 1)
    (h : Frames.header l (topBit64 a)=Frames.header l (topBit64 b)) : a=b := by
  have hh:=congrArg (fun w:Word=>w.extractLsb' 40 24) h
  simp only [Frames.header,BitVec.extractLsb'_append_eq_left] at hh
  have finite : ∀x y:BitVec 1,(topBit64 x).extractLsb' 0 24=(topBit64 y).extractLsb' 0 24 → x=y := by decide +kernel
  exact finite a b hh

private theorem top_pair (l : BitVec 40) (a b c d : BitVec 1)
    (h : Frames.header l (topBit64 a ||| (topBit64 b <<< 1))=Frames.header l (topBit64 c ||| (topBit64 d <<< 1))) : a=c ∧ b=d := by
  have hh:=congrArg (fun w:Word=>w.extractLsb' 40 24) h
  simp only [Frames.header,BitVec.extractLsb'_append_eq_left] at hh
  have finite : ∀w x y z:BitVec 1,(topBit64 w ||| (topBit64 x <<< 1)).extractLsb' 0 24=
      (topBit64 y ||| (topBit64 z <<< 1)).extractLsb' 0 24 → w=y ∧ x=z := by decide +kernel
  exact finite a b c d hh

theorem unary_injective (kind layer ix digit step : Nat) (addr : Word) :
    Function.Injective (Frames.stepRequest kind layer ix digit step addr) := by
  intro x y e
  have get (n : Fin 8) := congrArg (fun q=>readWord q n.val) e
  have a:=get 2;have b:=get 3
  simp only [Frames.stepRequest,block_read] at a b
  have c:=congrArg word0Of e
  simp only [Frames.stepRequest,word0Of_qBlock1] at c
  exact Prod.ext a (Prod.ext b (top_single _ _ _ c))

theorem binary_injective (kind layer ix lev : Nat) (addr : Word) (x y z w : Node129)
    (e : Frames.pairRequest kind layer ix lev addr x y=Frames.pairRequest kind layer ix lev addr z w) : x=z ∧ y=w := by
  have get (n : Fin 8) := congrArg (fun q=>readWord q n.val) e
  have a:=get 2;have b:=get 3;have c:=get 4;have d:=get 5
  simp only [Frames.pairRequest,block_read] at a b c d
  have hi:=congrArg word0Of e
  simp only [Frames.pairRequest,word0Of_qBlock1] at hi
  obtain ⟨hh,hd⟩:=top_pair _ _ _ _ _ hi
  exact ⟨Prod.ext a (Prod.ext b hh),Prod.ext c (Prod.ext d hd)⟩
end ShrincsGolfCandidate.Sparse2928.LowerSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.binary_injective
