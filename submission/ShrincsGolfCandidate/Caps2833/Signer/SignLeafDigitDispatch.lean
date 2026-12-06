import ShrincsGolfCandidate.Caps2833.Signer.DivideMiddle
import ShrincsGolfCandidate.Caps2833.Signer.CopyTriple
import ShrincsGolfCandidate.Caps2833.Signer.SignLeafChain

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Chain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block ShrincsGolfCandidate.Caps2833.Verify
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure DispatchArgs (s : MachineState) (w tree : Word) (node : ChainModel.Node) (d cap : Nat) extends Frame s tree where
  header : s.getMem source=w
  nodeAt : (s.getReg .x10,s.getReg .x12,s.getReg .x11)=node
  digit : s.getReg .x5=BitVec.ofNat 64 d
  capAt : s.getReg .x25=BitVec.ofNat 64 cap

def enter (s : MachineState) := b24a0 (b249c s)

theorem dispatch (s : MachineState) (pc:s.pc=0x249c#64) {w tree : Word} {node : ChainModel.Node} {d cap : Nat}
    (a : DispatchArgs s w tree node d cap) (range:d≤cap) (small:cap<2^64) :
    if cap=d then Steps signImage s 1 1 (b249c s) ∧ (b249c s).pc=0x23c0#64
    else Steps signImage s 6 9 (enter s) ∧ Invariant (enter s) w tree node (cap-d) := by
  have branch : (b249c s).pc=(if !(BitVec.ult (s.getReg .x5) (s.getReg .x25)) then 0x23c0#64 else 0x24a0#64):=rfl
  have tst : BitVec.ult (s.getReg .x5) (s.getReg .x25)=decide (d<cap):=by
    rw [a.digit,a.capAt]
    change decide ((_ : Word).toNat < (_ : Word).toNat)=_
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt (by omega : d<2^64)]
  rw [tst] at branch
  have first:=b249c_steps s pc (by trivial)
  by_cases eq:cap=d
  · rw [if_pos eq];exact ⟨first,by simpa [eq] using branch⟩
  · have lt : d<cap:=by omega
    rw [if_neg eq]
    have whereAt:(b249c s).pc=0x24a0#64:=by simpa [lt] using branch
    have steps:=first.trans (b24a0_steps _ whereAt (by trivial))
    refine ⟨steps,⟨⟨a.stack,a.divisor,a.res,a.stride,a.nocapture,a.treeAt,a.zero4,a.zero5,a.zero7⟩,
      ?_,?_,a.header,a.nodeAt⟩⟩
    · rw [if_neg (by omega : ¬cap-d=0)];rfl
    · change s.getReg .x25-s.getReg .x5=_
      rw [a.capAt,a.digit,bv_ofNat_sub range small]

#print axioms dispatch
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Chain
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Chain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.Caps2833.Verify
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem capture_dispatch (s : MachineState) (pc:s.pc=0x249c#64) (w tree : Word) (node : ChainModel.Node)
    (ch cap : Nat) (fr:SavingFrame s tree) (ne:0<cap) (limit:cap<70)
    (start:s.getReg .x5=0#64) (size:s.getReg .x25=BitVec.ofNat 64 cap)
    (tapAt:s.getReg .x24=tap ch 0) (stride:s.getReg .x20=24#64)
    (header:s.getMem source=w) (inNode:(s.getReg .x10,s.getReg .x12,s.getReg .x11)=node) :
    Steps signImage s 6 9 (enter s) ∧ Saving (enter s) w tree node ch 1 cap ∧
    (∀ x,(enter s).getMem x=s.getMem x) := by
  have tst:BitVec.ult (s.getReg .x5) (s.getReg .x25)=true:=by
    rw [start,size];change decide ((0#64).toNat < (BitVec.ofNat 64 cap).toNat)=true
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : cap<2^64)];exact decide_eq_true ne
  have cp:(b249c s).pc=0x24a0#64:=by
    change (if !(BitVec.ult (s.getReg .x5) (s.getReg .x25)) then _ else _)=_;rw [tst];rfl
  have steps:=(b249c_steps s pc (by trivial)).trans (b24a0_steps _ cp (by trivial))
  refine ⟨steps,⟨⟨fr.stack,fr.divisor,fr.res,fr.stride,fr.enabled,fr.treeAt,fr.zero4,fr.zero5,fr.zero7⟩,
     ?_,?_,header,inNode,?_⟩,fun _=>rfl⟩
  · rw [if_neg (by omega : cap≠0)];rfl
  · change s.getReg .x25-s.getReg .x5=_
    rw [start,size,BitVec.sub_zero]
  · change (s.getReg .x24+s.getReg .x5*s.getReg .x20)+40#64=_
    rw [tapAt,start,stride,BitVec.zero_mul,BitVec.add_zero]
    simp only [tap,show 40#64=BitVec.ofNat 64 40 from rfl,show 16#64=BitVec.ofNat 64 16 from rfl,←BitVec.ofNat_add]
    apply congrArg (BitVec.ofNat 64);omega

#print axioms capture_dispatch
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Chain
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Chain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block ShrincsGolfCandidate.Caps2833.Verify
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
abbrev setup (s : MachineState) := b248c (b2464 (b2454 s))
def queryHeader (s : MachineState) := s.getReg .x8+(s.getReg .x30 <<< 24)+(s.getReg .x5 <<< 32)

theorem setup_exec (s : MachineState) (p:s.pc=0x2454#64) (ss:s.getReg .x2=sp)
    (last:s.getReg .x31=sp+480#64) (noCapture:s.getReg .x19=0#64) :
    Steps signImage s 15 18 (setup s) ∧ (setup s).pc=0x249c#64 := by
  let a:=b2454 s
  let b:=b2464 a
  have as':a.getReg .x2=sp:=ss
  have al:a.getReg .x31=sp+480#64:=last
  have first:=b2454_steps s p (by trivial)
  have store:=b2464_steps a rfl (by simp [Result.obligs,b2464Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,as',al,sp] <;> decide)
  refine ⟨(first.trans store).trans (b248c_steps b rfl (by trivial)),?_⟩
  have nc:(b2454 s).getReg .x24=0#64:=by
    simp [b2454,b2454Sym.res,Result.toState_getReg,E.eval,BinOp.eval,RegFile.get,noCapture]
  change (if (b2454 s).getReg .x24==0#64 then _ else _)=_
  rw [nc];rfl

theorem setup_mem (s : MachineState) (ss:s.getReg .x2=sp) (last:s.getReg .x31=sp+480#64) :
   (setup s).getMem source=queryHeader s ∧ (setup s).getMem (source+8)=s.getReg .x14 ∧
   (setup s).getMem (source+32)=0#64 ∧ (setup s).getMem (source+40)=0#64 ∧
   (setup s).getMem (source+56)=0#64 := by
  simp [setup,b248c,b2464,b2454,b248cSym.res,b2464Sym.res,b2454Sym.res,
    Result.toState_getMem,Result.toState_getReg,memEval,Addr.eval,E.eval,BinOp.eval,
    RegFile.get,ss,last,source,sp,queryHeader] <;>rfl

theorem setup_args (s : MachineState) (ss:s.getReg .x2=sp) (last:s.getReg .x31=sp+480#64)
    (noCapture:s.getReg .x19=0#64) (div:s.getReg .x21=36079#64) (res:s.getReg .x7=22193#64)
    (stride:s.getReg .x22=0x100000000#64) (d cap : Nat) (dig:s.getReg .x5=.ofNat 64 d)
    (limit:s.getReg .x25=.ofNat 64 cap) :
    DispatchArgs (setup s) (queryHeader s) (s.getReg .x14) (s.getReg .x10,s.getReg .x12,s.getReg .x11) d cap := by
  obtain ⟨header,tree,z4,z5,z7⟩:=setup_mem s ss last
  have nc:(b2454 s).getReg .x24=0#64:=by
    simp [b2454,b2454Sym.res,Result.toState_getReg,E.eval,BinOp.eval,RegFile.get,noCapture]
  exact ⟨⟨ss,div,res,stride,nc,tree,z4,z5,z7⟩,header,rfl,dig,limit⟩

#print axioms setup_exec
#print axioms setup_args
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Chain
end
