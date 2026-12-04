import ShrincsGolfCandidate.Sparse2928.Proof.SparseCopyWord
import ShrincsGolfCandidate.Sparse2928.Proof.SparsePublicVerify
namespace ShrincsGolfCandidate.Sparse2928.VerifyWotsHeader
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon Requests
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

def byte (x : Word) (i : Nat) : BitVec 8 := (x >>> (8*i)).truncate 8

def physical (old l lf c hi : Word) : Word :=
  let a := (lf <<< 12)+(l <<< 8)
  let b := ((c <<< 32) >>> 8)+a
  let d := (hi <<< 48)+b
  let out := replaceByte (replaceByte (replaceByte old 0 4) 1 (byte a 1)) 2 (byte a 2)
  let out := replaceByte (replaceByte (replaceByte out 3 (byte b 3)) 4 (byte b 4)) 5 (byte b 5)
  replaceByte (replaceByte out 6 (byte d 6)) 7 (byte d 7)

def packed (l : BitVec 4) (lf : BitVec 12) (ctr : BitVec 24) (hi : BitVec 1) : Word :=
  (0#15) ++ hi ++ ctr ++ lf ++ l ++ (4#8)

private theorem cat {a b : Nat} (x : BitVec a) (y : BitVec b) :
    (x ++ y).toNat = x.toNat * 2^b + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

private theorem fieldA (l : BitVec 4) (lf : BitVec 12) :
    ((lf.setWidth 64 <<< 12)+(l.setWidth 64 <<< 8)) = (0#40) ++ lf ++ l ++ (0#8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_setWidth,
    cat,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
  have := l.isLt; have := lf.isLt
  omega

private theorem fieldB (l : BitVec 4) (lf : BitVec 12) (c : BitVec 24) :
    (((c.setWidth 64 : Word) <<< 32) >>> 8) + ((0#40) ++ lf ++ l ++ (0#8)) =
      (0#16) ++ c ++ lf ++ l ++ (0#8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,BitVec.toNat_setWidth,
    cat,BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  have := l.isLt; have := lf.isLt; have := c.isLt
  omega

private theorem fieldC (l : BitVec 4) (lf : BitVec 12) (c : BitVec 24) (hi : BitVec 1) :
    (hi.setWidth 64 <<< 48) + ((0#16) ++ c ++ lf ++ l ++ (0#8)) =
      (0#15) ++ hi ++ c ++ lf ++ l ++ (0#8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_setWidth,
    cat,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
  have := l.isLt; have := lf.isLt; have := c.isLt; have := hi.isLt
  omega

private theorem bits15 {x : BitVec 15} {y : BitVec 1} {i : Nat} :
    ((x++y : BitVec 16).getLsbD i) = if i<1 then y.getLsbD i else x.getLsbD (i-1) := BitVec.getLsbD_append

private theorem bits16 {x : BitVec 16} {y : BitVec 24} {i : Nat} :
    ((x++y : BitVec 40).getLsbD i) = if i<24 then y.getLsbD i else x.getLsbD (i-24) := BitVec.getLsbD_append

private theorem bits40 {x : BitVec 40} {y : BitVec 12} {i : Nat} :
    ((x++y : BitVec 52).getLsbD i) = if i<12 then y.getLsbD i else x.getLsbD (i-12) := BitVec.getLsbD_append

private theorem bits52 {x : BitVec 52} {y : BitVec 4} {i : Nat} :
    ((x++y : BitVec 56).getLsbD i) = if i<4 then y.getLsbD i else x.getLsbD (i-4) := BitVec.getLsbD_append

private theorem bits56 {x : BitVec 56} {y : BitVec 8} {i : Nat} :
    ((x++y : BitVec 64).getLsbD i) = if i<8 then y.getLsbD i else x.getLsbD (i-8) := BitVec.getLsbD_append

theorem packet (z : Word) (l : BitVec 4) (lf : BitVec 12) (c : BitVec 24) (hi : BitVec 1) :
    physical z (l.setWidth 64) (lf.setWidth 64) (c.setWidth 64) (hi.setWidth 64)=packed l lf c hi := by
  simp only [physical,fieldA,fieldB,fieldC]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  interval_cases j <;> simp [packed,replaceByte,byte,BitVec.truncate,BitVec.zeroExtend]
  all_goals simp [← BitVec.getLsbD_eq_getElem,bits56,bits52,bits40,bits16,bits15]

theorem arithmetic (l : BitVec 4) (lf : BitVec 12) (ctr : BitVec 24) (hi : BitVec 1) :
    packed l lf ctr hi = _root_.Sparse2928.wHeader l.toNat lf.toNat ctr.toNat hi := by
  apply BitVec.eq_of_toNat_eq
  simp only [packed,cat,BitVec.toNat_ofNat,_root_.Sparse2928.wHeader]
  have := l.isLt; have := lf.isLt; have := ctr.isLt; have := hi.isLt
  omega

end ShrincsGolfCandidate.Sparse2928.VerifyWotsHeader
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyWotsHeader.packet
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyWotsHeader.arithmetic
