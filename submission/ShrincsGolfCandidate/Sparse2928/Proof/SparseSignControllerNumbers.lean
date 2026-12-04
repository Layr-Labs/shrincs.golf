import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignControllerState
namespace ShrincsGolfCandidate.Sparse2928.SignController
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests PublicSign
open _root_.Sparse2928.Digits
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

theorem position_lt (pos:Position)(l:Fin 4):layerPosition pos l<2^36:=lt_of_le_of_lt (Nat.div_le_self _ _) pos.isLt
theorem shift (pos:Position)(l:Fin 4):
    (W (layerPosition pos l)) >>> (htH l)=address pos l:=by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight,W,address,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]
  have lt:=position_lt pos l
  have upper:=Nat.div_le_self (layerPosition pos l) (2^htH l)
  rw [Nat.mod_eq_of_lt (show layerPosition pos l<2^64 by omega),Nat.mod_eq_of_lt (show layerPosition pos l/2^htH l<2^64 by omega)]

theorem residue (pos:Position)(l:Fin 4):
    rv64_remu (W (layerPosition pos l)) (W (2^htH l))=W (inner pos l):=by
  have ne: ((W (2^htH l))==0#64)=false:=by clear * - l;revert l;decide +kernel
  unfold rv64_remu;rw [ne];simp only [Bool.false_eq_true,if_false]
  apply BitVec.eq_of_toNat_eq;simp only [BitVec.toNat_umod,BitVec.toNat_ofNat,inner]
  have p:2^htH l<2^64:=by clear * - l;revert l;decide +kernel
  have h:=position_lt pos l;have m:=Nat.mod_lt (layerPosition pos l) (show 0<2^htH l by positivity)
  rw [Nat.mod_eq_of_lt (show layerPosition pos l<2^64 by omega),Nat.mod_eq_of_lt p,Nat.mod_eq_of_lt (show layerPosition pos l%2^htH l<2^64 by omega)]

theorem norm (x:Nat)(small:x<1024):BinOp.eval (.w .add) (W x) 0=(BitVec.ofNat 12 x).setWidth 64:=by
  let a:Fin 1024:=⟨x,small⟩
  have hi(j:Fin 1024):BinOp.eval (.w .add) (W j.val) 0=(BitVec.ofNat 12 j.val).setWidth 64:=by revert j;decide +kernel
  exact hi a

theorem nextPosition (pos:Position)(l r:Fin 4)(next:r.val=l.val+1):address pos l=W (layerPosition pos r):=by
  have sh : _root_.Sparse2928.layerShift r=_root_.Sparse2928.layerShift l+htH l:=by clear * - l r next;revert l r;decide +kernel
  unfold address layerPosition;rw [Nat.div_div_eq_div_mul,sh,pow_add]
def blockPrice(l:Fin 4):Nat:=630*SignWotsCall.cap l+267005235+400
theorem price : (List.ofFn blockPrice).sum=19564903180:=by decide +kernel
end ShrincsGolfCandidate.Sparse2928.SignController
#print axioms ShrincsGolfCandidate.Sparse2928.SignController.residue
