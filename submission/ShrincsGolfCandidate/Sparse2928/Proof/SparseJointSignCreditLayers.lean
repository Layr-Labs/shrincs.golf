import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointSignCreditWord
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointEagerReply
namespace ShrincsGolfCandidate.Sparse2928.SignCredit
open ShrincsGolf OracleComp OracleSpec V3 V3.Requests V3.SparseBlindGame V3.BlindCore JointSecurity PublicSign PublicVerify
open _root_.Sparse2928.Digits
set_option maxHeartbeats 700000
set_option maxRecDepth 12000

noncomputable def layerCalls (h:Hash)(sk:SecretKey)(p:Position):List (Fin 4)→Option Acc→List Query
  | [],_=>[]
  | _::_,none=>[]
  | l::ls,some a=>rowCalls h p l a++layerCalls h sk p ls (run h (upperSign sk p l a))

theorem layer_size (h:Hash)(sk:SecretKey)(p:Position)(ls:List (Fin 4))(a:Option Acc):
  (layerCalls h sk p ls a).length≤Spec.hashCalls h (ls.foldlM (step sk p) a):=by
  induction ls generalizing a with
  | nil=>rfl
  | cons l ls ih=>
    cases a with
    | none=>exact Nat.zero_le _
    | some a=>
      rw [layerCalls,List.length_append,List.foldlM_cons,Spec.hashCalls_bind]
      apply Nat.add_le_add _ (ih _)
      unfold rowCalls;rw [word_size]
      change _≤Spec.hashCalls h (upperSign sk p l a)
      unfold upperSign;rw [Spec.hashCalls_bind];exact Nat.le_add_right _ _

theorem row (w:UpperWords)(base residual:Hash)
    (agree:∀q,_root_.Sparse2928.tag q=4→ @Eq (BitVec 256) (base q) (residual q))
    (sk:SecretKey)(p:Position)(l:Fin 4)(a:Acc)(hist:List UpperSecurity.Issued):
    let g:=UpperSecurity.lowTable w
    let h:=UpperSecurity.plantRef (Frames.seed sk) w base
    Reads g residual (UpperSecurity.openRow hist p l a (UpperSecurity.snapshot g hist))
      (UpperSecurity.withSnapshot g (UpperSecurity.historyStep h sk p (some a,hist) l)) (rowCalls h p l a):=by
  intro g h
  have eq (i:Nat): @Eq (BitVec 256) (residual (UpperSecurity.signQuery p l a i)) (h (UpperSecurity.signQuery p l a i)):=by
    have tag:=(_root_.Sparse2928.word_domain l (UpperSecurity.rowLeaf p l) i (UpperSecurity.rowTree p l) (flatten a.current)).1
    exact ((UpperSecurity.plant_off (Frames.seed sk) w base (UpperSecurity.signQuery p l a i)
      (by change _root_.Sparse2928.tag (_root_.Sparse2928.wordQ ..) ≠ 0;omega)
      (by change _root_.Sparse2928.tag (_root_.Sparse2928.wordQ ..) ≠ 1;omega)).trans (agree _ tag)).symm
  obtain ⟨v,read⟩:=row_exists g residual h p l a hist (UpperSecurity.snapshot g hist) eq
  have ref:=UpperSecurity.openRow_residual w base residual agree sk hist p l a false
  have actual:=fixed_value read ref
  rw [actual] at read;exact read

theorem layers (w:UpperWords)(base residual:Hash)
    (agree:∀q,_root_.Sparse2928.tag q=4→ @Eq (BitVec 256) (base q) (residual q))
    (sk:SecretKey)(p:Position)(ls:List (Fin 4))(b:Option Acc×List UpperSecurity.Issued):
    let g:=UpperSecurity.lowTable w
    let h:=UpperSecurity.plantRef (Frames.seed sk) w base
    Reads g residual (ls.foldlM (UpperSecurity.openNext p) (UpperSecurity.withSnapshot g b))
      (UpperSecurity.withSnapshot g (ls.foldl (UpperSecurity.historyStep h sk p) b)) (layerCalls h sk p ls b.1):=by
  intro g h
  induction ls generalizing b with
  | nil=>exact .done _
  | cons l ls ih=>
    obtain ⟨a,history⟩:=b
    cases a with
    | none=>
      have empty (ls:List (Fin 4)):layerCalls h sk p ls none=[]:=by cases ls <;>rfl
      rw [List.foldlM_cons,List.foldl_cons]
      change Reads _ _ (pure (none,history,UpperSecurity.snapshot g history) >>= _) _ _
      rw [pure_bind]
      have prior:=ih (none,history)
      change Reads _ _ _ _ (layerCalls h sk p ls none) at prior
      rw [empty] at prior;exact prior
    | some a=>
      rw [List.foldlM_cons,List.foldl_cons,layerCalls]
      exact (row w base residual agree sk p l a history).bind _ (ih _)

end ShrincsGolfCandidate.Sparse2928.SignCredit
#print axioms ShrincsGolfCandidate.Sparse2928.SignCredit.layers
