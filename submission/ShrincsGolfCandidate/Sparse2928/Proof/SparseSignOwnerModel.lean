import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignOwnerConfig
namespace ShrincsGolfCandidate.Sparse2928.SignOwnerMeaning
open ShrincsGolf OracleComp ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests PublicVerify PublicSign VerifyForestRows
set_option maxRecDepth 16000
set_option maxHeartbeats 850000
def count (r:Fin 11):Nat:=((capLast r).val+2)*2^(depth r.val)
def price (r:Fin 11):Nat:=count r+SignGuardInner.cost r
noncomputable def model (h:Hash) (off:Nat) (sk:SecretKey) (co:DigestGate.Coordinates) (r:Fin 11) (who:Fin 256) (src:Table):SignGuardReduce.RowResult:=
  let f:=SignLeafGeometry.fields h off sk co r who src
  let int:=SignGuardInner.result (fun _=>h) (off+count r) r (VerifyForestRowRun.index co r) (SignGuardGeometry.digit co r)
    (SignGuardGeometry.address co who) (BitVec.ofNat 64 who.val) (SignGuardGeometry.chosen co r) (fun i=>(f i).1)
  let fresh:=SignGuardNodes.opening (fun i=>(f i).2) (2^depth r.val)
  ⟨int.plane,fun i=>(int.values i).orElse (fun _=>SignGuardReduce.saved (SignOwnerConfig.slot r) fresh i)⟩

end ShrincsGolfCandidate.Sparse2928.SignOwnerMeaning
