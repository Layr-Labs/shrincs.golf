import ShrincsGolfCandidate.Caps2833.WireTransferStart
import ShrincsGolfCandidate.Caps2833.WireHighTraverse
import ShrincsGolfCandidate.Caps2833.WireLowTight15

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.WireQuota
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WireLow WireHigh WireBank
open F5Caps2833.Wire F5Caps2833.Wire.RV F5Caps2833.Wire.Radix WireDecodeReads
set_option autoImplicit false
set_option maxHeartbeats 130000
set_option maxRecDepth 8192
abbrev tail (raw : Raw) := WireHighCtx.tailValue raw (4 : Fin 5)
abbrev width (raw : Raw) := WireHighCtx.widthAfter raw (4 : Fin 5)
def writes (p : Nat) : List (Nat×Nat) := [(p+40,p+152),(0x1c1020,0x1c1098)]
def valid (r : Bool) (raw : Raw) : Prop := readPlane raw 9<volume (tailRad r) 38 ∧
  ∀ i : Fin 4,(assemble r (readPlane raw)).quotients i<qCap r i
instance (r : Bool) (raw : Raw) : Decidable (valid r raw) := by unfold valid;infer_instance
structure Input (p : Nat) (r : Bool) (raw : Raw) (s : MachineState) : Prop where
  lower : 0xb00000≤p
  upper : p≤0xe00000
  align : p%8=0
  pc : s.pc=0x2388#64
  sp : s.getReg .x2=BitVec.ofNat 64 p
  out : s.getReg .x11=0x1c1068
  before : s.getReg .x12=BitVec.ofNat 64 (p+36)
  mask : s.getReg .x13=0xffffffff
  src : s.getReg .x14=0xb60
  size : s.getReg .x16=BitVec.ofNat 64 (width raw)
  wide : s.getReg .x17=0xffffffffffff
  lengthC : s.getReg .x18=136
  stride : s.getReg .x19=24
  area : s.getReg .x20=0x1c0000
  bankAddr : s.getReg .x23=BitVec.ofNat 64 (p+40)
  header : s.getWord32 (WireBank.slot (p+40) 19)=BitVec.ofNat 32 (width raw)
  bank : BankAt s (p+40) 19 (tail raw)
  route : s.getMem (.ofNat 64 (p+8))=.ofNat 64 (routeN r)
  offset : s.getMem (.ofNat 64 (p+32))=19264
  table : constantsAt verifyImage s
  bytes : wireAt s raw
  nodes : ∀ i : Fin 172,fieldAt s i ((assemble r (readPlane raw)).nodes i)

def Run (budget : Nat) := ∀ (p : Nat) (r : Bool) (raw : Raw) (s : MachineState), Input p r raw s →
  ∃ (t : MachineState) (n c : Nat), Steps verifyImage s n c t ∧ c≤budget ∧
     (∀ j∈[Reg.x2,.x3,.x4],t.getReg j=s.getReg j) ∧ MemEqOutside (writes p) s t ∧
     (if valid r raw then WireDecodeTail.prepared t r (assemble r (readPlane raw)) else t.pc=0x228c#64)

theorem tail_raw (raw : Raw) : tail raw=readPlane raw 9/radix^29 := by
  change WireDecodeReads.groupNat raw (4 : Fin 5).val/radix^29=_
  rw [WireHigh.group_plane raw (4 : Fin 5)];rfl
theorem width_raw (raw : Raw) : width raw=F5Caps2833.Wire.Cost.limbs (tail raw) := rfl
#print axioms tail_raw
end ShrincsGolfCandidate.Caps2833.WireQuota
