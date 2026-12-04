import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointDomains
import ShrincsGolfCandidate.Sparse2928.Proof.SparseBlindHistory
namespace ShrincsGolfCandidate.Sparse2928.JointSecurity
open ShrincsGolf OracleComp OracleSpec V3.Requests V3.SparseBlindGame PublicSign PublicVerify
open _root_.Sparse2928.Digits
set_option maxHeartbeats 320000
set_option maxRecDepth 6500

noncomputable def openLayers (pos : Position) (b : UpperSecurity.Book) :
    OracleComp (V3.BlindCore.Blind Site) UpperSecurity.Book :=
  simulateQ rightQueries ((List.finRange 4).foldlM (UpperSecurity.openNext pos) b)

theorem openLayers_fixed (l : LowerWords) (u : UpperWords) (base : Hash) (sk : SecretKey)
    (pos : Position) (left : V3.BlindCore.Record LowerSecurity.Site)
    (b : Option Acc × List UpperSecurity.Issued) (bad : Bool) :
    let k:=Frames.seed sk
    let g:=UpperSecurity.lowTable u
    let h:=hybrid k l u base
    let residual:=seedResidual k l u base
    let final:=(List.finRange 4).foldl (UpperSecurity.historyStep h sk pos) b
    let newRecord:=UpperSecurity.snapshot g final.2
    (simulateQ (V3.BlindCore.fixedMonitor (jointLow l u) residual)
      (openLayers pos (UpperSecurity.withSnapshot g b))).run (Sum.elim left (UpperSecurity.snapshot g b.2),bad)=
      pure (UpperSecurity.withSnapshot g final,Sum.elim left newRecord,bad) := by
  intro k g h residual final newRecord
  let lower:=LowerSecurity.plantRef k l base
  have agree4 (q : Query) (tag : _root_.Sparse2928.tag q=4) :
      @Eq (BitVec 256) (lower q) (residual q) :=
    (lower_off k l base q (by omega) (by omega)).trans (seed_ordinary k l u base q (by omega) (by omega)).symm
  have fixed:=UpperSecurity.layers_residual u lower residual agree4 sk pos (List.finRange 4) b bad
  have retract:=right_fixed (LowerSecurity.low l) g residual left (UpperSecurity.snapshot g b.2) bad
    ((List.finRange 4).foldlM (UpperSecurity.openNext pos) (UpperSecurity.withSnapshot g b))
  change _=pure (UpperSecurity.withSnapshot g final,newRecord,bad) at fixed
  rw [fixed,map_pure] at retract
  exact retract

theorem physical_pk (l : LowerWords) (u : UpperWords) (base : Hash) (sk : SecretKey) :
    run (hybrid (Frames.seed sk) l u base) (PublicKeygen.keygen sk)=
      ((UpperSecurity.lowTable u) (UpperSecurity.nodePos 3 0 0 (htH 3))).extractLsb' 0 128 := by
  let h:=hybrid (Frames.seed sk) l u base
  let d:=fun (_ : Fin (htL 3))=>0
  have anchor:=ht_final_pk h sk 0 (by decide) d
  have root:=UpperSecurity.tree_planted u (LowerSecurity.plantRef (Frames.seed sk) l base) sk 3 0 0 d (by decide)
  change (run h (htTree sk 3 0 0 d)).1=_ at root
  rw [root] at anchor
  exact anchor.symm.trans (UpperSecurity.root_match u 3 0).symm

end ShrincsGolfCandidate.Sparse2928.JointSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.openLayers_fixed
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.physical_pk
