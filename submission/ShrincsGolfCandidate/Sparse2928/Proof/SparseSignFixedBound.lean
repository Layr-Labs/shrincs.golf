import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignRole
import ShrincsGolfCandidate.Sparse2928.Proof.SparseCacheBounds
namespace ShrincsGolfCandidate.Sparse2928.SignMaster
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon
open _root_.Sparse2928.CacheBounds
set_option maxHeartbeats 650000
set_option maxRecDepth 14000
private theorem bounded_exec {im:Image}{s t:MachineState}{h:Hash}{i k c b q fuel:Nat}
    (path:Trace im (fun _=>h) i s k c b q t)(safe:k+1<fuel)(hf:fetch im t=some (.base .ECALL))(service:t.getReg .x5=1):
    RvCommon.boundedOn (execute im fuel s) (fun _=>h) i=true:=by
  let rest:=fuel-k-1
  have eq:rest+1+k=fuel:=by unfold rest;omega
  rw [←eq]
  apply path.boundedOn
  rw [execute_halt _ hf service];rfl

theorem bounded_of (forest:Bottom)(sk:SecretKey)(m:Message):Fixed (Images.publicSubmission.run .sign (sk,m)):=by
  unfold Submission.run
  apply fixed_bind _ (fun _=>fixed_pure _)
  intro h i
  obtain ⟨t,k,c,path,hk,hc,out⟩:=physical front forest h i sk m
  have exit:fetch Images.signImage t=some (.base .ECALL) ∧ t.getReg .x5=1:=by
    cases e:PublicSign.run h (PublicSign.sign sk m) <;> rw [e] at out <;> exact ⟨out.1,out.2.1⟩
  exact bounded_exec path hk exit.1 exit.2
end ShrincsGolfCandidate.Sparse2928.SignMaster
#print axioms ShrincsGolfCandidate.Sparse2928.SignMaster.bounded_of
