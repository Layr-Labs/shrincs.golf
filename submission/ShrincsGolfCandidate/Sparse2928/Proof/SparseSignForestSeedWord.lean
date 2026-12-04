import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenSeedWord
namespace ShrincsGolfCandidate.Sparse2928.SignForestSeedWord
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
abbrev W:=BitVec.ofNat 64
def sp:Word:=0xffa9c0
def src:Nat:=0xffdcb8
def dst:Nat:=0xffaae8
def base (row i:Nat):Word:=W (257+4096*row+65536*i)
def head (row i:Nat):Word:=Frames.header (Frames.base 1 1 row i 0 0) 0
def octet (x:Word) (j:Nat):BitVec 8:=(x >>> (8*j)).truncate 8
theorem tagged (row i:Nat) (hr:row<11) (hi:i<16):base row i=head row i:=by
  apply BitVec.eq_of_toNat_eq
  simp only [base,W,head,Frames.header,Frames.base,BitVec.toNat_append,BitVec.extractLsb'_toNat,
    BitVec.toNat_ofNat,Nat.zero_shiftRight,Nat.zero_mod,Nat.zero_shiftLeft,Nat.zero_or,
    zero_mul,Nat.mul_zero,Nat.add_zero,Nat.shiftRight_zero]
  change (257+4096*row+65536*i)%2^64=0 ||| ((257+4096*row+65536*i)%2^40)
  rw [Nat.zero_or];omega
theorem plus (row i:Nat) (hr:row<11) (hi:i<16):
    (W i <<< (16:Nat))+W (257+4096*row)=base row i:=by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,wordShl]
  simp only [base,W,BitVec.toNat_ofNat];omega
theorem byte0 (row i:Nat) (hr:row<11) (hi:i<16):extractByte (base row i) 0=1:=by
  apply BitVec.eq_of_toNat_eq
  simp [base,W,extractByte,BitVec.truncate,BitVec.toNat_setWidth,BitVec.toNat_ofNat];omega
theorem byte1 (row i:Nat) (hr:row<11) (hi:i<16):
    extractByte (base row i) 1=(W (1+16*row)).truncate 8:=by
  apply BitVec.eq_of_toNat_eq
  simp only [base,W,extractByte,BitVec.truncate,BitVec.toNat_setWidth,BitVec.toNat_ofNat,
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow];omega
theorem last0 (row i n:Nat) (hr:row<11) (hi:i<16) (hn:6≤n) : extractByte (base row i) n=0:=by
  apply BitVec.eq_of_toNat_eq
  simp only [base,W,extractByte,BitVec.truncate,BitVec.toNat_setWidth,BitVec.toNat_ofNat,
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  have hz:(257+4096*row+65536*i)%2^64<2^(n*8):=by
    have h:2^(6*8)≤2^(n*8):=Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [Nat.div_eq_of_lt hz];rfl
end ShrincsGolfCandidate.Sparse2928.SignForestSeedWord
#print axioms ShrincsGolfCandidate.Sparse2928.SignForestSeedWord.tagged
