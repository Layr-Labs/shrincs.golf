import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyTail
namespace ShrincsGolfCandidate.Sparse2928.VerifyKeyBytes
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

def byteWord (x:Word) (j:Fin 8):Word:=LoadKind.bu.fromWord x j.val
def taken (x:Word):Fin 8→Word:= ![x&&&255,(x<<<(48:Nat))>>>(56:Nat),(x<<<(40:Nat))>>>(56:Nat),
  ((x.truncate 32)>>>(24:Nat)).signExtend 64,(x<<<(24:Nat))>>>(56:Nat),(x<<<(16:Nat))>>>(56:Nat),
  (x<<<(8:Nat))>>>(56:Nat),x>>>(56:Nat)]

theorem bits (x:Word) (j:Fin 8):taken x j=byteWord x j:=by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  fin_cases j <;> simp (disch:=omega) [taken,byteWord,LoadKind.fromWord,extractByte,BitVec.getLsbD_and,
    BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.zeroExtend,BitVec.truncate,
    BitVec.getLsbD_setWidth,BitVec.getLsbD_signExtend,BitVec.msb,BitVec.getLsbD_of_ge]
  all_goals interval_cases i <;> simp [BitVec.getElem_signExtend,BitVec.msb,BitVec.getLsbD_of_ge,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_setWidth]

theorem all_eq (x y:Word):(∀ j:Fin 8,byteWord x j=byteWord y j) ↔ x=y := by
  constructor
  · intro b
    apply BitVec.eq_of_getLsbD_eq;intro k hk
    let j:Fin 8:=⟨k/8,by omega⟩
    have at':=congrArg (fun v:Word=>v.getLsbD (k%8)) (b j)
    simp [byteWord,LoadKind.fromWord,extractByte,BitVec.zeroExtend,BitVec.truncate,BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight,j,show k%8<8 by omega, show k%8<64 by omega,show (k/8)*8+k%8=k by omega,
      show k%8+(k/8)*8=k by omega] at at'
    exact at'
  · rintro rfl;exact fun _=>rfl
end ShrincsGolfCandidate.Sparse2928.VerifyKeyBytes
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyKeyBytes.all_eq
