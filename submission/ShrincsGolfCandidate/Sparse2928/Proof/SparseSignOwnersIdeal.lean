import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignOwnerMeaning
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignOwnersContract
namespace ShrincsGolfCandidate.Sparse2928.SignOwnersRow
open ShrincsGolf OracleComp ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests PublicVerify PublicSign VerifyForestRows
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
def chosen (co:DigestGate.Coordinates) (r:Fin 11):Fin 256 :=
  ⟨(SampleTape.owner co.2.1 co.2.2.1 r).addr,Owner.addr_lt _⟩
theorem chosen_lt (co:DigestGate.Coordinates) (r:Fin 11):(chosen co r).val < (SignOwnerConfig.count r).val:=by
  by_cases eq:r.val=0
  · have e:r=0:=Fin.ext eq
    subst r
    change co.2.1.1.val*16+co.2.1.2.val<64
    have:=co.2.1.1.isLt;have:=co.2.1.2.isLt;omega
  · simpa [SignOwnerConfig.count,eq] using (chosen co r).isLt
noncomputable def single (h:Hash) (sk:SecretKey) (co:DigestGate.Coordinates) (r:Fin 11) (src:Table) (who:Fin 256):Label×List Label:=
  if a:r.val<10 then evalWithAnswerFn h (guardedRow sk r (SampleTape.middleRow (SampleTape.expand co) ⟨r.val,a⟩) who.val (some src))
  else evalWithAnswerFn h (guardedRow sk r (SampleTape.terminalRow (SampleTape.expand co)) who.val none)
theorem single_model (h:Hash) (off:Nat) (sk:SecretKey) (co:DigestGate.Coordinates) (r:Fin 11) (src:Table) (w:Fin 256):
    let a:=SignOwnerMeaning.model h off sk co r w src
    let z:=single h sk co r src w
    a.plane 0=z.1 ∧ z.2.length=depth r.val+1 ∧ ∀ i,a.values i=SignGuardIdeal.slice r (w.val=(chosen co r).val) z.2 i:=by
  by_cases mid:r.val<10
  · let j:Fin 10:=⟨r.val,mid⟩
    have e:r=j.castSucc:=Fin.ext rfl
    have t:=SignOwnerMeaning.owner h off sk co j.castSucc w src _ _ _ (SignGuardGeometry.middle co j w)
      (fun i hi=>SignLeafGeometry.middle h off sk co j w src i hi)
    simp only [single,dif_pos mid]
    exact ⟨t.1,t.2.1.trans (congrArg (fun n:Nat=>n+1) (SignGuardGeometry.middle co j w).depth),t.2.2⟩
  · have e:r=Fin.last 10:=Fin.ext (by change r.val=10;have:=r.isLt;omega)
    subst r
    have t:=SignOwnerMeaning.owner h off sk co (Fin.last 10) w src _ _ _ (SignGuardGeometry.terminal co w)
      (fun i _=>SignLeafGeometry.terminal h off sk co w src i)
    simp only [single,dif_neg mid]
    exact t
theorem value_single (h:Hash) (sk:SecretKey) (co:DigestGate.Coordinates) (r:Fin 11) (src:Table):
    let z:=value h sk co r src
    (∀ i:Fin 256,i.val < (SignOwnerConfig.count r).val→ z.1 i.val=(single h sk co r src i).1) ∧
    z.2=(single h sk co r src (chosen co r)).2:=by
  intro z
  have sel:=chosen_lt co r
  by_cases mid:r.val<10
  · let row:=SampleTape.middleRow (SampleTape.expand co) ⟨r.val,mid⟩
    have bound:row.owner.addr < (SignOwnerConfig.count r).val:=sel
    simp only [z,value,single,dif_pos mid,owners,evalWithAnswerFn_bind,PublicKeygen.eval_gather,evalWithAnswerFn_pure]
    exact ⟨fun i hi=>by simp [extend,hi],by simp [extend,show (SampleTape.middleRow (SampleTape.expand co) ⟨r.val,mid⟩).owner.addr < (SignOwnerConfig.count r).val from bound];rfl⟩
  · have eq:r=Fin.last 10:=Fin.ext (by change r.val=10;have:=r.isLt;omega)
    subst r
    have bound:(SampleTape.terminalRow (SampleTape.expand co)).owner.addr < (SignOwnerConfig.count (Fin.last 10)).val:=sel
    simp only [z,value,single,dif_neg mid,owners,evalWithAnswerFn_bind,PublicKeygen.eval_gather,evalWithAnswerFn_pure]
    exact ⟨fun i hi=>by simp only [extend,dif_pos hi],by simp only [extend,dif_pos bound];rfl⟩
end ShrincsGolfCandidate.Sparse2928.SignOwnersRow
#print axioms ShrincsGolfCandidate.Sparse2928.SignOwnersRow.single_model
#print axioms ShrincsGolfCandidate.Sparse2928.SignOwnersRow.value_single
