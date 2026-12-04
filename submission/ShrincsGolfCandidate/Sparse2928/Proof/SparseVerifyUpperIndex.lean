import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperLoopState
namespace ShrincsGolfCandidate.Sparse2928.VerifyUpperLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
open _root_.Sparse2928.Digits VerifyWotsDigitStep
set_option maxRecDepth 15000
set_option maxHeartbeats 900000

private theorem idxBound (pos:Fin (2^36)) (l:Fin 4):index pos l < 2^64:=by
  have h:index pos l≤pos.val:=Nat.div_le_self _ _
  have :=pos.isLt;omega

theorem rootIndex (pos:Fin (2^36)) (l:Fin 4):(W (index pos l) >>> htH l)=tree pos l:=by
  apply BitVec.eq_of_toNat_eq;unfold tree W
  have a:=idxBound pos l
  have b:=Nat.div_le_self (index pos l) (2^htH l)
  simp only [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt a,
    Nat.mod_eq_of_lt (show index pos l/2^htH l<2^64 by omega)]

theorem childIndex (pos:Fin (2^36)) (l:Fin 4):rv64_remu (W (index pos l)) (W (2^htH l))=W (leaf pos l).val:=by
  have b0:(W (2^htH l)==0#64)=false:=(by decide +kernel :∀ l:Fin 4,(W (2^htH l)==0#64)=false) l
  have b1:2^htH l<2^64:=(by decide +kernel :∀ l:Fin 4,2^htH l<2^64) l
  have b2:=idxBound pos l
  rw [rv64_remu,b0];simp only [Bool.false_eq_true,ite_false]
  apply BitVec.eq_of_toNat_eq;unfold leaf W
  simp only [BitVec.toNat_umod,BitVec.toNat_ofNat,Nat.mod_eq_of_lt b1,Nat.mod_eq_of_lt b2,
    Nat.mod_eq_of_lt (show index pos l % 2^htH l<2^64 from lt_trans (Nat.mod_lt _ (by positivity)) b1)]

theorem childExt (n:Fin 1024): ((W n.val).truncate 32).signExtend 64=W n.val:=by revert n;decide +kernel

theorem counterBound (p:Wire.Decoded) (l:Fin 4):PublicVerify.counter p l<2^24:=by
  fin_cases l <;> first | exact p.ht0.isLt | exact p.ht1.isLt | exact p.ht2.isLt | exact p.ht3.isLt | (unfold PublicVerify.counter;simp;omega)

theorem counterRead (p:Wire.Decoded) (l:Fin 4):
    (VerifyWireCounters.counter p l.succ).signExtend 64=(ctr p l).setWidth 64 := by
  have eq:VerifyWireCounters.counter p l.succ=BitVec.ofNat 32 (PublicVerify.counter p l):=by
    fin_cases l <;> apply BitVec.eq_of_toNat_eq <;> simp [VerifyWireCounters.counter,PublicVerify.counter,BitVec.toNat_setWidth]
  rw [eq]
  have bound:=counterBound p l
  have ms:(BitVec.ofNat 32 (PublicVerify.counter p l)).msb=false:=by
    rw [BitVec.msb_eq_false_iff_two_mul_lt];rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false ms];unfold ctr
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound,
    Nat.mod_eq_of_lt (show PublicVerify.counter p l<2^32 by omega)]

theorem nextIndex (pos:Fin (2^36)) (i:Fin 3) : tree pos i.castSucc=W (index pos i.succ):=by
  unfold tree index
  rw [Nat.div_div_eq_div_mul,←pow_add]
  congr 2;revert i;decide +kernel

end ShrincsGolfCandidate.Sparse2928.VerifyUpperLoop
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyUpperLoop.counterRead
