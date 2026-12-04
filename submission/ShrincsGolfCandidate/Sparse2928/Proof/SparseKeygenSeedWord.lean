import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenSeed
import ShrincsGolfCandidate.Sparse2928.Proof.SparseCopyWord
namespace ShrincsGolfCandidate.Sparse2928.KeygenSeedWord
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon Requests
set_option maxHeartbeats 500000
set_option maxRecDepth 14000

def assemble (old : Word) (x : Nat→BitVec 8) : Nat→Word
  | 0 => old
  | n+1 => replaceByte (assemble old x n) n (x n)

theorem equal_word (old target : Word) (data : Nat→BitVec 8) (bytes : ∀ j, j<8→data j=extractByte target j) :
    assemble old data 8=target := by
  apply Eq.trans _ (CopyWord.put_all target old)
  have each (n : Nat) (hn : n≤8) : assemble old data n=CopyWord.put target old n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change replaceByte _ n (data n)=replaceByte _ n ((LoadKind.bu.fromWord target n).truncate 8)
      rw [ih (by omega),bytes n (by omega)]
      apply congrArg (replaceByte _ n)
      apply BitVec.eq_of_getLsbD_eq;intro j hj
      simp [LoadKind.fromWord,BitVec.truncate,BitVec.zeroExtend,BitVec.getLsbD_setWidth,hj,show j<64 by omega]
  exact each 8 (by decide)

def addr (l d : Nat) := KeygenLoop.base l d 0
def header (l d : Nat) := Frames.header (Frames.base 1 0 3 l d 0) 0
def expectedByte (l d n : Nat) : BitVec 8 :=
  match n with
  | 0 => 1
  | 1 => 48
  | 2 => BitVec.ofNat 8 l
  | n => ((addr l d) >>> (n*8)).truncate 8

theorem numeric (l d : Nat) (hl : l<256) (hd : d<20) :
    (header l d).toNat=12289+65536*l+268435456*d := by
  simp only [header,Frames.header,Frames.base,BitVec.toNat_append,BitVec.extractLsb'_toNat,
    BitVec.toNat_ofNat,Nat.zero_shiftRight,Nat.zero_mod,Nat.zero_shiftLeft,Nat.zero_or,zero_mul,
    Nat.mul_zero,Nat.add_zero,Nat.shiftRight_zero]
  change 0 ||| ((1+4096*3+65536*l+2^28*d)%2^40)=_
  rw [Nat.zero_or];omega

theorem numeric_addr (l d : Nat) (hl : l<256) (hd : d<20) : (addr l d).toNat=12288+65536*l+268435456*d := by
  simp only [addr,KeygenLoop.base,BitVec.toNat_ofNat,Nat.mul_zero,Nat.add_zero];omega

theorem encoded (l d n : Nat) (hl : l<256) (hd : d<20) (hn : n<8) :
    expectedByte l d n=extractByte (header l d) n := by
  have head:=numeric l d hl hd
  have raw:=numeric_addr l d hl hd
  interval_cases n <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [expectedByte,extractByte,BitVec.truncate,BitVec.toNat_setWidth,
      BitVec.toNat_ofNat,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,head,raw,show (1 : BitVec 8).toNat=1 from rfl,show (48 : BitVec 8).toNat=48 from rfl] <;> omega

theorem index (l d : Nat) (hl : l<256) (hd : d<20) :
    ((BitVec.ofNat 64 d <<< 28)+BitVec.ofNat 64 (12288+65536*l))=addr l d := by
  apply BitVec.eq_of_toNat_eq
  rw [wordShl,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,numeric_addr l d hl hd];omega

end ShrincsGolfCandidate.Sparse2928.KeygenSeedWord
#print axioms ShrincsGolfCandidate.Sparse2928.KeygenSeedWord.encoded
