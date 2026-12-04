import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtLeaf20Hash
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtLeaf21Hash
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtLeaf22Hash
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtEndsState
namespace ShrincsGolfCandidate.Sparse2928.SignHtLeafGather
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignHtWalk
open _root_.Sparse2928.Digits
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
def lane (j k:Nat):Word:=W (0xff7a58+24*j+8*k)
def pad (l:Fin 4):Word:=W (0xffdca8+16*htL l)
structure Input (s:MachineState) (l:Fin 4) (idx:Nat) (addr:Word) (ends:Fin (htL l)→Node129):Prop where
  pc:s.pc=0x2540
  stack:s.getReg .x2=sp
  buf:s.getReg .x24=W src
  tree:s.getReg .x19=addr
  counter:s.getReg .x27=W (htL l)
  count:s.getMem 0xff79a8=W (htL l)
  leaf:s.getMem 0xff79f0=W idx
  shift:s.getMem 0xff79e8=W (65536*idx)
  tag:s.getMem 0xff79c8=W (256+4096*l.val)
  len:s.getMem 0xff79c0=384
  stop:s.getMem 0xff7998=0xffde18
  padAddr:s.getMem 0xff79b8=pad l
  words:s.getMem 0xff79e0=W (2+2*htL l)
  padded:s.getMem 0xff79d8=48
  lo (j:Fin (htL l)):s.getMem (lane j.val 0)=(ends j).1
  hi (j:Fin (htL l)):s.getMem (lane j.val 1)=(ends j).2.1
  bit (j:Fin (htL l)):s.getMem (lane j.val 2)=topBit64 (ends j).2.2

abbrev keeps:=SignHtLeaf20Control.keep
structure Output (s t:MachineState) (l:Fin 4) (idx:Nat) (y:BitVec 256):Prop where
  pc:t.pc=0x2300
  lo:t.getMem 0xffde58=y.extractLsb' 0 64
  hi:t.getMem 0xffde60=y.extractLsb' 64 64
  count:t.getReg .x9=W (htL l)
  leaf:t.getReg .x18=W idx
  regs (r:Reg):keeps r→t.getReg r=s.getReg r
  mem (a:Word):(a.toNat<0xffdc98 ∨ 0xffde18≤a.toNat)→(a.toNat<0xffde58 ∨ 0xffde78≤a.toNat)→t.getMem a=s.getMem a

theorem run (ans:Tape) (i:Nat) (s:MachineState) (l:Fin 4) (idx:Nat) (addr:Word) (ends:Fin (htL l)→Node129)
    (bound:idx<1024) (h:Input s l idx addr ends):
    ∃ t k c,Trace Images.signImage ans i s k c 6 1 t ∧ k≤300 ∧ c≤1080 ∧ Output s t l idx (ans i (Frames.leafRequest l.val idx addr ends)) :=by
  fin_cases l
  · have h': SignHtLeaf21Hash.Input s 0 idx addr ends:= ⟨h.pc,h.stack,h.buf,h.tree,h.counter,h.count,h.leaf,h.shift,h.tag,h.len,h.stop,h.padAddr,h.words,h.padded,h.lo,h.hi,h.bit⟩
    obtain ⟨k,c,t,tr,kb,cb,res⟩:=SignHtLeaf21Hash.run ans i 0 idx addr ends s (by decide) bound h'
    exact ⟨t,k,c,tr,kb,cb,res.pc,res.low,res.high,res.count,res.leaf,res.regs,res.mem⟩
  · have h': SignHtLeaf21Hash.Input s 1 idx addr ends:= ⟨h.pc,h.stack,h.buf,h.tree,h.counter,h.count,h.leaf,h.shift,h.tag,h.len,h.stop,h.padAddr,h.words,h.padded,h.lo,h.hi,h.bit⟩
    obtain ⟨k,c,t,tr,kb,cb,res⟩:=SignHtLeaf21Hash.run ans i 1 idx addr ends s (by decide) bound h'
    exact ⟨t,k,c,tr,kb,cb,res.pc,res.low,res.high,res.count,res.leaf,res.regs,res.mem⟩
  · have h': SignHtLeaf22Hash.Input s 2 idx addr ends:= ⟨h.pc,h.stack,h.buf,h.tree,h.counter,h.count,h.leaf,h.shift,h.tag,h.len,h.stop,h.padAddr,h.words,h.padded,h.lo,h.hi,h.bit⟩
    obtain ⟨k,c,t,tr,kb,cb,res⟩:=SignHtLeaf22Hash.run ans i 2 idx addr ends s (by decide) bound h'
    exact ⟨t,k,c,tr,kb,cb,res.pc,res.low,res.high,res.count,res.leaf,res.regs,res.mem⟩
  · have h': SignHtLeaf20Hash.Input s 3 idx addr ends:= ⟨h.pc,h.stack,h.buf,h.tree,h.counter,h.count,h.leaf,h.shift,h.tag,h.len,h.stop,h.padAddr,h.words,h.padded,h.lo,h.hi,h.bit⟩
    obtain ⟨k,c,t,tr,kb,cb,res⟩:=SignHtLeaf20Hash.run ans i 3 idx addr ends s (by decide) bound h'
    exact ⟨t,k,c,tr,kb,cb,res.pc,res.low,res.high,res.count,res.leaf,res.regs,res.mem⟩
end ShrincsGolfCandidate.Sparse2928.SignHtLeafGather
#print axioms ShrincsGolfCandidate.Sparse2928.SignHtLeafGather.run
