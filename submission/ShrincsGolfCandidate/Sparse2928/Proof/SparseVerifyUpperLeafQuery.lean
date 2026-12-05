import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperGather
namespace ShrincsGolfCandidate.Sparse2928.VerifyUpperLeafQuery
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
open VerifyUpperBlocks
set_option maxHeartbeats 650000
set_option maxRecDepth 14000

def header (l leaf:Nat) (m:Word) (hl:l<4) (hi:leaf<1024) :
    ((m <<< (40:Nat))+(BitVec.ofNat 64 (65536*leaf)+BitVec.ofNat 64 (4096*l)))+256 =
      Frames.header (Frames.base 0 1 l leaf 0 0) m := by
  apply BitVec.eq_of_toNat_eq
  rw [Frames.header,BitVec.toNat_append,←Nat.shiftLeft_add_eq_or_of_lt (Frames.base 0 1 l leaf 0 0).isLt]
  simp only [Frames.base,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_shiftLeft,
    BitVec.extractLsb'_toNat,Nat.shiftRight_zero,Nat.shiftLeft_eq]
  change ((m.toNat*2^40%2^64+(65536*leaf%2^64+4096*l%2^64)%2^64)%2^64+256)%2^64 =
      (m.toNat%2^24)*2^40+(256+4096*l+65536*leaf)%2^40
  omega

theorem hash_eq {n:Nat} (s:MachineState) (l leaf:Nat) (tree:Word) (ends:Fin n→Node129)
    (a:s.getReg .x10=0xffe858) (len:s.getReg .x11=384)
    (words:∀ i:Fin 48,s.getMem (BitVec.ofNat 64 (0xffe858+8*i.val))=Frames.leafWords l leaf tree ends i) :
    hashInput s=Frames.leafRequest l leaf tree ends := by
  rw [hashInput_words s 0xffe858 5 a len (by decide) (by decide)]
  unfold Frames.leafRequest packWords
  refine congrArg (fun sum=>(⟨5,BitVec.ofNat 3072 sum⟩:Query)) ?_
  exact Finset.sum_congr rfl fun i _ => congrArg (fun w:Word=>w.toNat*2^(64*i.val)) (words i)

def keep (r:Reg) : Bool := r∉[Reg.x5,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17]
structure Ready (s:MachineState) (l leaf n : Nat) (tree:Word) (f:Fin n→Node129) : Prop where
  pc:s.pc=0x1e04
  stack:s.getReg .x2=sp
  len:s.getReg .x23=BitVec.ofNat 64 n
  tree:s.getReg .x9=tree
  layer:s.getReg .x21=BitVec.ofNat 64 (4096*l)
  leaf:s.getReg .x13=BitVec.ofNat 64 (65536*leaf)
  values:∀ j:Fin n,VerifyUpperRound.endpoint s j.val (f j)

structure Done (s t:MachineState) (a:BitVec 256) : Prop where
  pc:t.pc=0x1ec0
  lo:t.getMem 0xffe838=a.extractLsb' 0 64
  hi:t.getMem 0xffe840=a.extractLsb' 64 64
  regs: ∀ r,keep r=true → t.getReg r=s.getReg r
  frame: ∀ ad:Word, ad.toNat<0xffe838 ∨ 0xffe9d8≤ad.toNat → t.getMem ad=s.getMem ad

end ShrincsGolfCandidate.Sparse2928.VerifyUpperLeafQuery
