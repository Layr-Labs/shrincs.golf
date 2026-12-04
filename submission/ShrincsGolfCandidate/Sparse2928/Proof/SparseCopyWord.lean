import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyHmsg
namespace ShrincsGolfCandidate.Sparse2928.CopyWord
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

def put (source old : Word) : Nat → Word
  | 0 => old
  | i+1 => StoreKind.b.merge (put source old i) i (LoadKind.bu.fromWord source i)

theorem put_all (x old : Word) : put x old 8=x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp [put,StoreKind.merge,LoadKind.fromWord,replaceByte,extractByte,BitVec.truncate,BitVec.zeroExtend]

def ctrPacket (z w : Word) : Word :=
  let c:=LoadKind.w.fromWord w 0
  let header:=replaceWord32 z 0 3
  replaceByte (replaceByte (replaceByte (replaceByte header 4 (c.truncate 8))
    5 ((c >>> 8).truncate 8)) 6 ((c >>> 16).truncate 8)) 7 ((c >>> 24).truncate 8)

theorem ctr_correct (z w : Word) :
    ctrPacket z w = (w.extractLsb' 0 32) ++ (3#32) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_append]
  interval_cases i <;> simp [ctrPacket,LoadKind.fromWord,extractWord32,replaceWord32,replaceByte,
    BitVec.truncate,BitVec.zeroExtend,BitVec.getElem_signExtend]

end ShrincsGolfCandidate.Sparse2928.CopyWord
