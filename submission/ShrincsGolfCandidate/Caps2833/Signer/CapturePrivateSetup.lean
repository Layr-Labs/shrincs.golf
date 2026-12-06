import ShrincsGolfCandidate.Caps2833.Signer.CaptureHeader
import ShrincsGolfCandidate.Caps2833.Signer.CaptureBound
import ShrincsGolfCandidate.Caps2833.Signer.SignLeafPrivate

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Private
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.Caps2833.Verify ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Chain ChainModel
open private later_misses from ShrincsGolfCandidate.Caps2833.Signer.CapturePath
open private first_header from ShrincsGolfCandidate.Caps2833.Signer.SignLeafPrivate
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

structure CaptureWork (s : MachineState) (l lf tree ch : Nat) : Prop where
  stack : s.getReg .x2=Chain.sp
  last : s.getReg .x31=Chain.sp+480#64
  selected : s.getReg .x19=0xffffffffffffffff#64
  pathWidth : s.getReg .x15=1680#64
  nodeWidth : s.getReg .x20=24#64
  radix : s.getReg .x21=36079#64
  factor : s.getReg .x7=22193#64
  stride : s.getReg .x22=0x100000000#64
  head : s.getReg .x8=.ofNat 64 (24+256*l+4096*lf)
  treeWord : s.getReg .x14=.ofNat 64 tree
  index : s.getReg .x30=.ofNat 64 ch

abbrev startCapture (s : MachineState) := enter (withSeed (SeedLoad.finish s))

private theorem first_stored (s t : MachineState) (ch : Fin 23) (n v : Nat) (hv:n<70)
    (node:atNode s ch 0=nodeOf v) (fr:∀x,Outside x→¬region ch 1 n x→t.getMem x=s.getMem x) :
    atNode t ch 0=nodeOf v := by
  have keep (k:Fin 3) : t.getMem (location ch 0 k)=s.getMem (location ch 0 k) := by
    have low:=(tap_span ch 0 ch.isLt (by decide) k).2
    have below:Outside (location ch 0 k):=Or.inl (lt_of_lt_of_le low (by decide))
    exact fr _ below (later_misses ch 0 n ch.isLt (by omega) k)
  have f0:t.getMem (tap ch 0)=s.getMem (tap ch 0):=by simpa [location] using keep 0
  have f1:t.getMem (tap ch 0+8)=s.getMem (tap ch 0+8):=keep 1
  have f2:t.getMem (tap ch 0+16)=s.getMem (tap ch 0+16):=keep 2
  unfold atNode;rw [f0,f1,f2];exact node

structure Loaded (u:MachineState) (l lf tree:Nat) (ch:Fin 23) (n v:Nat) : Prop where
  pc : u.pc=0x249c#64
  frame : SavingFrame u (.ofNat 64 tree)
  zero : u.getReg .x5=0#64
  cap : u.getReg .x25=BitVec.ofNat 64 n
  ptr : u.getReg .x24=tap ch 0
  stride : u.getReg .x20=24#64
  tag : u.getMem source=ChainModel.header l lf ch 0
  value : (u.getReg .x10,u.getReg .x12,u.getReg .x11)=nodeOf v
  seed : atNode u ch 0=nodeOf v

theorem dispatch_only (u:MachineState) (l lf tree : Nat) (ch:Fin 23) (n v:Nat)
    (a:Loaded u l lf tree ch n v) (positive:0<n) (small:n<70) :
    Steps signImage u 6 9 (enter u) ∧ Saving (enter u) (ChainModel.header l lf ch 0) (.ofNat 64 tree) (nodeOf v) ch 1 n ∧
    atNode (enter u) ch 0=nodeOf v := by
  obtain ⟨step,inv,mem⟩:=capture_dispatch u a.pc _ _ _ ch n a.frame positive small a.zero a.cap a.ptr a.stride a.tag a.value
  have rest:atNode (enter u) ch 0=atNode u ch 0:=by unfold atNode;rw [mem,mem,mem]
  exact ⟨step,inv,rest.trans a.seed⟩

theorem setup_loaded (u:MachineState) (atSetup:u.pc=0x2454#64) (l lf tree:Nat) (ch:Fin 23) (n v:Nat)
    (w:CaptureWork u l lf tree ch) (d0:u.getReg .x5=0#64)
    (cap:u.getReg .x25=BitVec.ofNat 64 n) (positive:0<n) (small:n<70)
    (vAt:(u.getReg .x10,u.getReg .x12,u.getReg .x11)=nodeOf v) :
    Steps signImage u 18 21 (withSeed u) ∧ Loaded (withSeed u) l lf tree ch n v :=by
  obtain ⟨init,atBranch,fr,hd,ptr,seed⟩:=Chain.header u atSetup w.stack w.last ch w.index w.pathWidth w.selected
    w.radix w.factor w.stride
  have headAt:queryHeader u=header l lf ch 0:=by
    change u.getReg .x8+(u.getReg .x30 <<<24)+(u.getReg .x5 <<<32)=_
    rw [show u.getReg .x8=_ from w.head,show u.getReg .x30=_ from w.index,d0,first_header]
  have tr:u.getReg .x14=.ofNat 64 tree:=w.treeWord
  refine ⟨init,atBranch,?_,d0,cap,ptr,w.nodeWidth,hd.trans headAt,vAt,seed.trans vAt⟩
  rw [←tr];exact fr

#check setup_loaded
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Private
