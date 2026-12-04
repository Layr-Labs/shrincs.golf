import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenSeedWord
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtWalkHash
namespace ShrincsGolfCandidate.Sparse2928.SignHtSeedWord
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
set_option maxHeartbeats 750000
set_option maxRecDepth 14000
def addr (layer l d : Nat) := VerifyUpperChain.base layer l d 0
def header (layer l d : Nat) := Frames.header (Frames.base 1 0 layer l d 0) 0
def expectedByte (layer l d n : Nat) : BitVec 8 :=
  match n with
  | 0 => 1
  | 1 => BitVec.ofNat 8 (16*layer)
  | 2 => BitVec.ofNat 8 l
  | n => ((addr layer l d) >>> (n*8)).truncate 8

theorem numeric (layer l d : Nat) (hs : layer<4) (hl : l<1024) (hd : d<22) :
    (header layer l d).toNat=(1+4096*layer)+65536*l+268435456*d := by
  simp only [header,Frames.header,Frames.base,BitVec.toNat_append,BitVec.extractLsb'_toNat,
    BitVec.toNat_ofNat,Nat.zero_shiftRight,Nat.zero_mod,Nat.zero_shiftLeft,Nat.zero_or,zero_mul,
    Nat.mul_zero,Nat.add_zero,Nat.shiftRight_zero]
  change 0 ||| ((1+4096*layer+65536*l+2^28*d)%2^40)=_
  rw [Nat.zero_or];omega

theorem numeric_addr (layer l d : Nat) (hs : layer<4) (hl : l<1024) (hd : d<22) : (addr layer l d).toNat=(4096*layer)+65536*l+268435456*d := by
  simp only [addr,VerifyUpperChain.base,BitVec.toNat_ofNat,Nat.mul_zero,Nat.add_zero];omega

theorem encoded (layer l d n : Nat) (hs : layer<4) (hl : l<1024) (hd : d<22) (hn : n<8) :
    expectedByte layer l d n=extractByte (header layer l d) n := by
  have head:=numeric layer l d hs hl hd
  have raw:=numeric_addr layer l d hs hl hd
  interval_cases n <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [expectedByte,extractByte,BitVec.truncate,BitVec.toNat_setWidth,
      BitVec.toNat_ofNat,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,head,raw,show (1 : BitVec 8).toNat=1 from rfl,Nat.mod_eq_of_lt (show 16*layer<2^8 by omega)] <;> omega

theorem index (layer l d : Nat) (hs : layer<4) (hl : l<1024) (hd : d<22) :
    ((BitVec.ofNat 64 d <<< 28)+BitVec.ofNat 64 ((4096*layer)+65536*l))=addr layer l d := by
  apply BitVec.eq_of_toNat_eq
  rw [wordShl,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,numeric_addr layer l d hs hl hd];omega

end ShrincsGolfCandidate.Sparse2928.SignHtSeedWord
#print axioms ShrincsGolfCandidate.Sparse2928.SignHtSeedWord.encoded
