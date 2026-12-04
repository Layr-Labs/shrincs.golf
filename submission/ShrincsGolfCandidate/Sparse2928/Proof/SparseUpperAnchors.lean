import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperPlantedTree

namespace ShrincsGolfCandidate.Sparse2928.UpperSecurity
open ShrincsGolf OracleComp OracleSpec V3.Requests V3.SparseBlindGame V3.SecCodec PublicVerify PublicSign
open _root_.Sparse2928.Digits
set_option maxHeartbeats 800000
set_option maxRecDepth 8100

abbrev rowIx (p : Position) (l : Fin 4) := (_root_.Sparse2928.layerIndex l p).val
def rowTree (p : Position) (l : Fin 4) := BitVec.ofNat 64 (rowIx p l/2^htH l)
def rowLeaf (p : Position) (l : Fin 4) := rowIx p l%2^htH l

theorem root_match (w : V3.SecPlanting.Words Site) (l : Fin 4) (t : Word) :
    MatchesLow (lowTable w) (nodePos l t 0 (htH l)) (atNode w l t 0 (htH l)) :=
  low_answer _

theorem root_match_pk (w : V3.SecPlanting.Words Site) (base : Hash) (sk : SecretKey) (result : Node129)
    (accept : V3.Spec.packNode16 (node129To128 result)=run (plantRef (Frames.seed sk) w base) (PublicKeygen.keygen sk)) :
    MatchesLow (lowTable w) (nodePos 3 0 0 (htH 3)) result := by
  let h:=plantRef (Frames.seed sk) w base
  let d:=fun (_ : Fin (htL 3))=>0
  have anchor:=ht_final_pk h sk 0 (by decide) d
  have root:=tree_planted w base sk 3 0 0 d (by decide)
  change (run h (htTree sk 3 0 0 d)).1=_ at root
  rw [root] at anchor
  have cmp:=accept.trans anchor.symm
  have actual:=root_match w 3 0
  change (lowTable w (nodePos 3 0 0 (htH 3))).extractLsb' 0 128=V3.Spec.packNode16 (node129To128 result)
  exact actual.trans cmp.symm

theorem row_top (p : Position) : rowTree p 3=0 := by
  have bound:rowIx p 3<256:=(_root_.Sparse2928.layerIndex 3 p).isLt
  change BitVec.ofNat 64 (rowIx p 3/256)=0
  rw [Nat.div_eq_of_lt bound];rfl

theorem root_word_injective : Function.Injective flatten := by
  intro a b eq
  apply encodeNode129_injective
  exact (flatten_encode _).symm.trans (eq.trans (flatten_encode _))

theorem preceding_root (w : V3.SecPlanting.Words Site) (base : Hash) (sk : SecretKey)
    (pos : Position) (l : Fin 4) (hn : l.val+1<4) :
    let next : Fin 4:=⟨l.val+1,hn⟩
    let h:=plantRef (Frames.seed sk) w base
    signedRoot h sk next (rowTree pos next) (rowLeaf pos next)=flatten (atNode w l (rowTree pos l) 0 (htH l)) := by
  let h:=plantRef (Frames.seed sk) w base
  let next : Fin 4:=⟨l.val+1,hn⟩
  have ix:=actual_index next pos
  change rowIndex next (rowTree pos next) (rowLeaf pos next)=_ at ix
  change roots (_root_.Sparse2928.residual h) sk next (rowIndex next (rowTree pos next) (rowLeaf pos next))=_
  rw [ix]
  have swap : rowTree pos l=BitVec.ofNat 64 (rowIx pos next):=congrArg (BitVec.ofNat 64) (next_index l pos hn)
  change flatten (run (liftHash (_root_.Sparse2928.residual h))
      (htTree sk l 0 (BitVec.ofNat 64 (rowIx pos next)) (fun _=>0))).1=_
  rw [←swap]
  apply congrArg flatten
  let zeroD:=fun (_ : Fin (htL l))=>0
  have equal:=stable_ht h _ (same_residual h) sk l (rowTree pos l) 0 0 zeroD zeroD (by positivity) (by positivity)
  exact equal.symm.trans (tree_planted w base sk l (rowTree pos l) 0 zeroD (by positivity))

theorem bottom_root (h : Hash) (sk : SecretKey) (t : SampleTape.Fields) :
    signedRoot h sk 0 (rowTree t.1 0) (rowLeaf t.1 0) = flatten (run h (forestSign sk t)).1 := by
  unfold signedRoot
  have eq:=actual_index (0 : Fin 4) t.1
  rw [show rowIndex 0 (rowTree t.1 0) (rowLeaf t.1 0)=_ from eq]
  exact (forest_root h sk t).symm

end ShrincsGolfCandidate.Sparse2928.UpperSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.preceding_root
