import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerHonestWire

namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity.Honest
open ShrincsGolf V3.Requests PublicSign
open UpperSecurity (fullLabel siblingLabel)

def CompleteLeaf (w : Words) (base : Hash) (sk : SecretKey) (t : SampleTape.Fields) (p : Wire.Decoded)
    (k : Slot) : Prop :=
  p.nodes k=(run (plantRef (Frames.seed sk) w base) (forestSign sk t)).2.getD k.val zero

theorem terminal_complete (w : Words) (base : Hash) (sk : SecretKey) (t : SampleTape.Fields) (p : Wire.Decoded)
    (j : Coordinate terminalShape)
    (hit : (fullLabel (p.nodes (endSlot j))).Matches (low w (startPoint .terminal (SampleTape.terminalRow t) j))) :
    CompleteLeaf w base sk t p (endSlot j) :=
  (known_eq hit).trans (terminal_slot w base sk t j).symm

theorem middle_complete (w : Words) (base : Hash) (sk : SecretKey) (t : SampleTape.Fields) (p : Wire.Decoded)
    (s : Fin 10) (j : Coordinate middleShape)
    (hit : (fullLabel (p.nodes (midSlot s j))).Matches (low w (startPoint (.middle s) (SampleTape.middleRow t s) j))) :
    CompleteLeaf w base sk t p (midSlot s j) :=
  (known_eq hit).trans (middle_slot w base sk t s j).symm

theorem outer_complete (w : Words) (base : Hash) (sk : SecretKey) (t : SampleTape.Fields) (p : Wire.Decoded)
    (j : Fin 6)
    (hit : (siblingLabel (p.nodes (sideSlot j))).Matches
      (low w (outerAt t.1 (outerMate (outerIndex (initialSlot t) j.val)) j))) :
    CompleteLeaf w base sk t p (sideSlot j) := by
  let x:=p.nodes (sideSlot j)
  let s:=outerAt t.1 (outerMate (outerIndex (initialSlot t) j.val)) j
  have none : ∀i : Fin 6,Wire.lane (sideSlot i)=Option.none := by decide +kernel
  have narrow : Narrow x := p.canonical _ (none j)
  have xx:=UpperSecurity.narrow_matched (node129To128 x) (low w s) hit
  have yy:=UpperSecurity.narrow_matched (loNode (w s)) (low w s) (UpperSecurity.low_answer (w s))
  exact (narrow_reset x narrow).symm.trans ((congrArg Frames.asWide (xx.trans yy.symm)).trans (outer_slot_at w base sk t j).symm)

end ShrincsGolfCandidate.Sparse2928.LowerSecurity.Honest
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.Honest.terminal_complete
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.Honest.middle_complete
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.Honest.outer_complete
