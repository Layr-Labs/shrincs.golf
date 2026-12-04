import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestMeaning
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestPhysical
namespace ShrincsGolfCandidate.Sparse2928.VerifyForestGeometry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyForestRows VerifyForestMeaning
set_option maxRecDepth 15000
set_option maxHeartbeats 700000

def termGiven (p:Wire.Decoded) (j:Fin (terminalShape.depth+1)) : Node129 :=
  p.nodes ⟨j.val,by have := j.isLt;change j.val<4 at this;omega⟩
def middleGiven (p:Wire.Decoded) (l:Fin 10) (j:Fin (middleShape.depth+1)) : Node129 :=
  p.nodes ⟨4+5*(9-l.val)+j.val,by have := j.isLt;change j.val<5 at this;omega⟩

theorem terminal (co:DigestGate.Coordinates) (p:Wire.Decoded) :
    Link co p (Fin.last 10) terminalShape (SampleTape.terminalRow (SampleTape.expand co)) (termGiven p) := by
  refine ⟨rfl,rfl,rfl,?_,?_,?_⟩
  · intro k j eq;change (if k.val=3 then 11 else 7)=(if j.val=3 then 11 else 7);rw [eq]
  · intro k j eq
    change (RankedWords.terminal co.2.2.2.2.2).val k=(RankedWords.terminal co.2.2.2.2.2).val ⟨min j.val 3,by omega⟩
    apply congrArg (RankedWords.terminal co.2.2.2.2.2).val
    apply Fin.ext;change k.val=min j.val 3;have :=k.isLt;change k.val<4 at this;omega
  · intro k j eq;apply congrArg p.nodes;apply Fin.ext;change k.val=0+j.val;omega

theorem middle (co:DigestGate.Coordinates) (p:Wire.Decoded) (l:Fin 10) :
    Link co p l.castSucc middleShape (SampleTape.middleRow (SampleTape.expand co) l) (middleGiven p l) := by
  have low:l.castSucc.val<10:=l.isLt
  have neq:l.val≠10:=by omega
  refine ⟨by simp [depth,neq,middleShape],?_,rfl,?_,?_,?_⟩
  · change (co.2.2.1 l).val=VerifyDecodeRouteLow.edge co l.castSucc
    simp only [VerifyDecodeRouteLow.edge,dif_pos low];rfl
  · intro k j eq;change 6=count l.castSucc j.val;simp [count]
  · intro k j eq
    unfold rawDigit
    rw [dif_pos low]
    change (RankedWords.middle (co.2.2.2.2.1 l)).val k=(RankedWords.middle (co.2.2.2.2.1 l)).val j
    exact congrArg (RankedWords.middle _).val (Fin.ext eq)
  · intro k j eq;apply congrArg p.nodes;apply Fin.ext
    change 4+5*(9-l.val)+k.val=baseSlot l.castSucc.val+j.val
    simp only [baseSlot,neq,if_false,Fin.val_castSucc,eq]

noncomputable def midProgram (co:DigestGate.Coordinates) (p:Wire.Decoded) (cur:Node129) (l:Fin 10) :=
  PublicVerify.row l.castSucc (SampleTape.middleRow (SampleTape.expand co) l) (middleGiven p l) (some cur)

theorem middleRows (h:Hash) (co:DigestGate.Coordinates) (p:Wire.Decoded) (j:Nat) (small:j<10) (n:Nat) (cur:Node129) :
    evalWithAnswerFn h ((down (j+1) small).foldlM (midProgram co p) cur) =
      VerifyForestItinerary.rowsOn (fun _=>h) co p j (by omega) n (some cur) := by
  induction j generalizing n cur with
  | zero =>
    let z:Fin 10:=0
    change evalWithAnswerFn h ([z].foldlM (midProgram co p) cur)=_
    simp only [List.foldlM_cons,List.foldlM_nil,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
    exact row h n co p z.castSucc _ _ (middle co p z) (some cur)
  | succ j ih =>
    let z:Fin 10:=⟨j+1,small⟩
    change evalWithAnswerFn h ((z::down (j+1) _).foldlM (midProgram co p) cur)=_
    simp only [List.foldlM_cons,evalWithAnswerFn_bind]
    have mid:=row h n co p z.castSucc _ _ (middle co p z) (some cur)
    change evalWithAnswerFn h (midProgram co p cur z)=_ at mid
    rw [mid]
    exact ih (by omega) (n+41) _

theorem root_eq (h:Hash) (n:Nat) (co:DigestGate.Coordinates) (p:Wire.Decoded) :
    evalWithAnswerFn h (PublicVerify.forest (SampleTape.expand co) p)=VerifyForestPhysical.nativeRoot (fun _=>h) n co p := by
  let t:=SampleTape.expand co
  let term:=PublicVerify.row (Fin.last 10) (SampleTape.terminalRow t) (termGiven p) none
  let c:=VerifyForestPhysical.initial co
  let a:=BitVec.ofNat 64 co.1.val
  let sib:=VerifyForestPhysical.siblings p
  change evalWithAnswerFn h (term >>= fun root =>
    (List.finRange 10).reverse.foldlM (midProgram co p) root >>= fun cur =>
    VerifyForestOuter.parents c a sib cur (List.finRange 6))=_
  simp only [evalWithAnswerFn_bind]
  have tl:evalWithAnswerFn h term=VerifyForestRowRun.rowOn (fun _=>h) n co p 10 none :=row h n co p (Fin.last 10) _ _ (terminal co p) none
  rw [tl,show (List.finRange 10).reverse=down 10 (Nat.le_refl 10) by decide +kernel]
  rw [middleRows h co p 9 (by decide) (n+41)]
  rw [show List.finRange 6=VerifyForestOuter.lanes 6 0 by decide +kernel,VerifyForestOuter.eval_lanes h c a sib 6 0 (n+451)]
  rfl

end ShrincsGolfCandidate.Sparse2928.VerifyForestGeometry
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyForestGeometry.root_eq
