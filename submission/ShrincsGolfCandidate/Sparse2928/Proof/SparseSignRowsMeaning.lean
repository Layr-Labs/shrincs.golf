import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignOwnersContract
import ShrincsGolfCandidate.Sparse2928.Proof.SparseForestNarrow
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignMasterForestCost
namespace ShrincsGolfCandidate.Sparse2928.SignRowsMeaning
open ShrincsGolf OracleComp V3 V3.Requests PublicSign PublicVerify VerifyForestRows
set_option maxHeartbeats 850000
set_option maxRecDepth 14000
def who(co:DigestGate.Coordinates):Fin 64:=⟨co.2.1.1.val*16+co.2.1.2.val,by have:=co.2.1.1.isLt;have:=co.2.1.2.isLt;omega⟩
def atRow(n:Nat):Fin 11:=⟨min n 10,by omega⟩
def calls:Nat→Nat
  | 0=>SignOwnersRow.cost 0+63
  | n+1=>SignOwnersRow.cost (atRow (n+1))+calls n
theorem total:calls 10=818431:=by decide +kernel
noncomputable def packed(h:Hash)(co:DigestGate.Coordinates)(st:Table×List Label):Acc:=
  let v:=SignCrownFrame.model h (BitVec.ofNat 64 co.1.val) st.1 (who co)
  ⟨v.1,st.2++v.2,fun _=>0⟩
noncomputable def finish(h:Hash)(sk:SecretKey)(co:DigestGate.Coordinates)(r:Fin 11)(src:Table)(previous:List Label):Acc:=
  let v:=SignOwnersRow.value h sk co r src
  packed h co (PublicSign.run h ((stages r.val (by have:=r.isLt;omega: r.val≤10)).foldlM
    (forestMiddle sk (SampleTape.expand co)) (v.1,previous++v.2)))

theorem zeroCase(h:Hash)(sk:SecretKey)(co:DigestGate.Coordinates)(src:Table)(p:List Label):
    finish h sk co 0 src p=packed h co ((SignOwnersRow.value h sk co 0 src).1,p++(SignOwnersRow.value h sk co 0 src).2):=rfl

private theorem middle(h:Hash)(sk:SecretKey)(co:DigestGate.Coordinates)(l:Fin 10)(vals:Table×List Label):
    PublicSign.run h (forestMiddle sk (SampleTape.expand co) vals l)=
      ((SignOwnersRow.value h sk co l.castSucc vals.1).1,vals.2++(SignOwnersRow.value h sk co l.castSucc vals.1).2):=by
  simp only [SignOwnersRow.value,dif_pos (show l.castSucc.val < 10 from l.isLt),PublicSign.run,forestMiddle,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
  rfl

theorem succCase(h:Hash)(sk:SecretKey)(co:DigestGate.Coordinates)(r:Fin 11)(high:r.val≠0)(src:Table)(p:List Label):
    finish h sk co r src p=finish h sk co (SignRowAdvance.pred r) (SignOwnersRow.value h sk co r src).1
      (p++(SignOwnersRow.value h sk co r src).2):=by
  obtain ⟨n,n0⟩:=Nat.exists_eq_succ_of_ne_zero high
  let l:Fin 10:=⟨n,by have:=r.isLt;omega⟩
  have pv:(SignRowAdvance.pred r).val=n:=by unfold SignRowAdvance.pred;dsimp only;omega
  have fr:l.castSucc=SignRowAdvance.pred r:=by apply Fin.ext;exact pv.symm
  let val:=SignOwnersRow.value h sk co r src
  unfold finish
  apply congrArg (packed h co)
  change PublicSign.run h ((stages r.val _).foldlM _ (val.1,p++val.2))=_
  rw [show (stages r.val (by have:=r.isLt;omega: r.val≤10):List (Fin 10))=l::stages (SignRowAdvance.pred r).val (by have:=(SignRowAdvance.pred r).isLt;omega) by
    simp only [n0,pv];exact stages_succ _]
  simp only [List.foldlM_cons,PublicSign.run,evalWithAnswerFn_bind]
  apply congrArg (fun a:Table×List Label=>evalWithAnswerFn h ((stages (d:=10) (SignRowAdvance.pred r).val _).foldlM (forestMiddle sk (SampleTape.expand co)) a))
  have e:=middle h sk co l (val.1,p++val.2)
  rw [fr] at e;exact e

theorem initial(h:Hash)(sk:SecretKey)(co:DigestGate.Coordinates):
    finish h sk co 10 (fun _=>zero) []=SignMaster.first h sk (SampleTape.expand co):=by
  unfold SignMaster.first forestSign finish
  simp only [PublicSign.run,evalWithAnswerFn_bind,evalWithAnswerFn_pure,List.nil_append]
  rw [show (stages (d:=10) (10:Fin 11).val _)=_ from stages_all 10]
  rfl

theorem bottomNarrow(h:Hash)(sk:SecretKey)(co:DigestGate.Coordinates)(src:Table)(j:Nat):Narrow ((SignOwnersRow.value h sk co 0 src).1 j):=by
  have z:=middle h sk co 0 (src,[])
  have narrow:=middle_zero_narrow h sk (SampleTape.expand co) (src,[]) j
  rw [z] at narrow;exact narrow

theorem sizes(r:Fin 11):baseSlot r.val+depth r.val+1≤54:=by revert r;decide +kernel
theorem nextSize(r:Fin 11)(high:r.val≠0):baseSlot r.val+depth r.val+1=baseSlot (SignRowAdvance.pred r).val:=by revert r;decide +kernel
end ShrincsGolfCandidate.Sparse2928.SignRowsMeaning
#print axioms ShrincsGolfCandidate.Sparse2928.SignRowsMeaning.initial
