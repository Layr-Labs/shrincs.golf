import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHmsg
import ShrincsGolfCandidate.Sparse2928.Proof.SparseCopyWord
namespace ShrincsGolfCandidate.Sparse2928.SignDigestCommon
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon Requests SignHmsg
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
abbrev sigBase : Word := 0xffe168
abbrev ctrAddr : Word := 0xfff258
abbrev keep (r : Reg) := r∈[Reg.x2,.x3,.x4,.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27]
def base := pin (pin (pin (pin (pin (pin SymState.init .x2 sp) .x8 3) .x9 sigBase) .x19 48) .x20 0xffdf20) .x21 0xffdf30
structure Registers (s : MachineState) : Prop where
  stack : s.getReg .x2=sp
  tag : s.getReg .x8=3
  sig : s.getReg .x9=sigBase
  msg : s.getReg .x19=48
  dest1 : s.getReg .x20=0xffdf20
  dest2 : s.getReg .x21=0xffdf30
  counter : s.getReg .x23=ctrAddr

structure Sources (s : MachineState) (m : Message) (r : BitVec 128) : Prop where
  salt0 : s.getMem sigBase=r.extractLsb' 0 64
  salt1 : s.getMem (sigBase+8)=r.extractLsb' 64 64
  msg : ∀ i : Fin 4,s.getMem (BitVec.ofNat 64 (48+8*i.val))=_root_.Sparse2928.mword m i.val

structure Frame (s t : MachineState) : Prop where
  regs : ∀ r,keep r → t.getReg r=s.getReg r
  mem : ∀ a : Word, a.toNat<0xffdf18 ∨ 0xffdf58≤a.toNat → t.getMem a=s.getMem a

end ShrincsGolfCandidate.Sparse2928.SignDigestCommon
