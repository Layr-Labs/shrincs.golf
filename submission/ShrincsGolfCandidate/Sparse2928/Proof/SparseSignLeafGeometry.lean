import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignLeafMeaning
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignOwnerSweep
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardGeometry
namespace ShrincsGolfCandidate.Sparse2928.SignLeafGeometry
open ShrincsGolf OracleComp ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests PublicVerify PublicSign VerifyForestRows
set_option maxHeartbeats 800000
set_option maxRecDepth 18000
def previous (src:Table) (who:Fin 256) (i:Nat):=src (SignLeafData.idx who.val i)
def childIndex (who i:Nat) (hi:i<16):SignLeafData.idx who i=(who%16)*16+i:=by unfold SignLeafData.idx;omega
noncomputable def fields (h:Hash) (off:Nat) (sk:SecretKey) (co:DigestGate.Coordinates) (r:Fin 11)
    (who:Fin 256) (src:Table) (i:Nat):Label×Option Label:=
  SignOwnerLeaf.model (fun _=>h) (off+((capLast r).val+2)*i) sk r.val i (VerifyForestRowRun.index co r).val (depth r.val)
    (capLast r).val (terminalDigit co r).val (r.val<10) (SignGuardGeometry.address co who)
    (BitVec.ofNat 64 who.val) (SignGuardGeometry.chosen co r) (previous src who i)
theorem middle (h:Hash) (off:Nat) (sk:SecretKey) (co:DigestGate.Coordinates) (r:Fin 10) (who:Fin 256) (src:Table) (i:Nat) (hi:i<16):
    let row:=SampleTape.middleRow (SampleTape.expand co) r
    let o:=evalWithAnswerFn h (guardedLeaf sk r.castSucc row who.val i (some src))
    fields h off sk co r.castSucc who src i=(o.1,if who.val=row.owner.addr ∧ i=row.edge.val then some o.2 else none):=by
  intro row o
  have A:=SignGuardGeometry.middle co r who
  have isOld:r.castSucc.val<10:=r.isLt
  have cap:(capLast r.castSucc).val=middleShape.caps (Fin.last middleShape.depth):=by simp [capLast,count,isOld,middleShape,RankedWords.middleCaps]
  have digit:(terminalDigit co r.castSucc).val=row.word.val (Fin.last middleShape.depth):=by
    change rawDigit co r.castSucc (last r.castSucc)=_
    rw [rawDigit,dif_pos isOld];apply congrArg (RankedWords.middle _).val;apply Fin.ext
    change depth r.val=4;simp [depth,Nat.ne_of_lt r.isLt]
  have choice:=SignLeafMeaning.leaf h (off+((capLast r.castSucc).val+2)*i) sk r.castSucc middleShape row who.val i
    (some src) (previous src who i) (BitVec.ofNat 64 who.val) (SignGuardGeometry.chosen co r.castSucc) A.equality
    (fun _=>congrArg src (childIndex _ _ hi))
  unfold fields
  rw [A.edge,←A.depth,cap,digit,A.address,decide_eq_true isOld]
  exact choice
theorem terminal (h:Hash) (off:Nat) (sk:SecretKey) (co:DigestGate.Coordinates) (who:Fin 256) (src:Table) (i:Nat):
    let row:=SampleTape.terminalRow (SampleTape.expand co)
    let o:=evalWithAnswerFn h (guardedLeaf sk (Fin.last 10) row who.val i none)
    fields h off sk co (Fin.last 10) who src i=(o.1,if who.val=row.owner.addr ∧ i=row.edge.val then some o.2 else none):=by
  intro row o
  have A:=SignGuardGeometry.terminal co who
  exact SignLeafMeaning.leaf h (off+13*i) sk (Fin.last 10) terminalShape row who.val i none (previous src who i)
    (BitVec.ofNat 64 who.val) (SignGuardGeometry.chosen co (Fin.last 10)) A.equality (fun impossible=>by cases impossible)
end ShrincsGolfCandidate.Sparse2928.SignLeafGeometry
#print axioms ShrincsGolfCandidate.Sparse2928.SignLeafGeometry.middle
#print axioms ShrincsGolfCandidate.Sparse2928.SignLeafGeometry.terminal
