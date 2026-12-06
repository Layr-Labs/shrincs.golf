import ShrincsGolfCandidate.Caps2833.KG.Code
import ShrincsGolfCandidate.F5_2871.Machine.RvTactic
import ShrincsGolfCandidate.F5_2871.Machine.Base
import ShrincsGolfCandidate.Caps2833.Signer.Code
import ShrincsGolfCandidate.Caps2833.KeygenRodata
import ShrincsGolfCandidate.Caps2833.WireEntryArithmetic
import ShrincsGolfCandidate.Caps2833.PacketModel

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.PacketSetupKeygen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 260000
def b1a24Words : List (BitVec 32) := [0x00a80833#32, 0x00380813#32, 0x00279293#32, 0x01010893#32, 0x005882b3#32]
theorem b1a24At : CodeAt keygenImage 0x1a24#64 b1a24Words := KG.Code.codeAt 649 b1a24Words (by decide) (by decide +kernel)
shrincs_block b1a24Sym := symRun {noAlias:=true} b1a24Words 0x1a24#64 6
abbrev b1a24 (s : MachineState) := b1a24Sym.res.toState s
theorem b1a24_steps (s : MachineState) (p : s.pc=0x1a24#64) (valid : b1a24Sym.res.obligs s) : Steps keygenImage s 5 5 (b1a24 s) :=
  symRun_sound b1a24Sym b1a24At s p valid
def b1a70Words : List (BitVec 32) := [0x20058863#32]
theorem b1a70At : CodeAt keygenImage 0x1a70#64 b1a70Words := KG.Code.codeAt 668 b1a70Words (by decide) (by decide +kernel)
shrincs_block b1a70Sym := symRun {noAlias:=true} b1a70Words 0x1a70#64 2
abbrev b1a70 (s : MachineState) := b1a70Sym.res.toState s
theorem b1a70_steps (s : MachineState) (p : s.pc=0x1a70#64) (valid : b1a70Sym.res.obligs s) : Steps keygenImage s 1 1 (b1a70 s) :=
  symRun_sound b1a70Sym b1a70At s p valid
def b1a74Words : List (BitVec 32) := [0x00000893#32, 0x00850293#32, 0x02059813#32, 0x02085313#32, 0x00c10393#32, 0x07100e13#32, 0x04800e93#32, 0x00ffef17#32, 0x4d0f3f03#32, 0x01800f93#32, 0xffff7437#32, 0x3114041b#32, 0x0840006f#32]
theorem b1a74At : CodeAt keygenImage 0x1a74#64 b1a74Words := KG.Code.codeAt 669 b1a74Words (by decide) (by decide +kernel)
shrincs_block b1a74Sym := symRun {noAlias:=true} b1a74Words 0x1a74#64 14
abbrev b1a74 (s : MachineState) := b1a74Sym.res.toState s
theorem b1a74_steps (s : MachineState) (p : s.pc=0x1a74#64) (valid : b1a74Sym.res.obligs s) : Steps keygenImage s 13 13 (b1a74 s) :=
  symRun_sound b1a74Sym b1a74At s p valid
end ShrincsGolfCandidate.Caps2833.PacketSetupKeygen
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketSetupSign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 260000
def b1a24Words : List (BitVec 32) := [0x00a80833#32, 0x00380813#32, 0x00279293#32, 0x01010893#32, 0x005882b3#32]
theorem b1a24At : CodeAt signImage 0x3de4#64 b1a24Words := Signer.Code.codeAt 2937 b1a24Words (by decide) (by decide +kernel)
shrincs_block b1a24Sym := symRun {noAlias:=true} b1a24Words 0x3de4#64 6
abbrev b1a24 (s : MachineState) := b1a24Sym.res.toState s
theorem b1a24_steps (s : MachineState) (p : s.pc=0x3de4#64) (valid : b1a24Sym.res.obligs s) : Steps signImage s 5 5 (b1a24 s) :=
  symRun_sound b1a24Sym b1a24At s p valid
def b1a70Words : List (BitVec 32) := [0x20058863#32]
theorem b1a70At : CodeAt signImage 0x3e30#64 b1a70Words := Signer.Code.codeAt 2956 b1a70Words (by decide) (by decide +kernel)
shrincs_block b1a70Sym := symRun {noAlias:=true} b1a70Words 0x3e30#64 2
abbrev b1a70 (s : MachineState) := b1a70Sym.res.toState s
theorem b1a70_steps (s : MachineState) (p : s.pc=0x3e30#64) (valid : b1a70Sym.res.obligs s) : Steps signImage s 1 1 (b1a70 s) :=
  symRun_sound b1a70Sym b1a70At s p valid
def b1a74Words : List (BitVec 32) := [0x00000893#32, 0x00850293#32, 0x02059813#32, 0x02085313#32, 0x00c10393#32, 0x07100e13#32, 0x04800e93#32, 0x00ff9f17#32, 0x818f3f03#32, 0x01800f93#32, 0xffff7437#32, 0x3114041b#32, 0x0840006f#32]
theorem b1a74At : CodeAt signImage 0x3e34#64 b1a74Words := Signer.Code.codeAt 2957 b1a74Words (by decide) (by decide +kernel)
shrincs_block b1a74Sym := symRun {noAlias:=true} b1a74Words 0x3e34#64 14
abbrev b1a74 (s : MachineState) := b1a74Sym.res.toState s
theorem b1a74_steps (s : MachineState) (p : s.pc=0x3e34#64) (valid : b1a74Sym.res.obligs s) : Steps signImage s 13 13 (b1a74 s) :=
  symRun_sound b1a74Sym b1a74At s p valid
end ShrincsGolfCandidate.Caps2833.PacketSetupSign
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketSites
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open PacketLimb
set_option maxHeartbeats 1500000

theorem keygen_limb : CodeAt keygenImage 0x1b3c#64 limbCode :=
  KG.Code.codeAt 719 limbCode (by decide) (by decide +kernel)
theorem keygen_branch : CodeAt keygenImage 0x1b64#64 [0xfc099ce3#32] :=
  KG.Code.codeAt 729 _ (by decide) (by decide +kernel)
theorem sign_limb : CodeAt signImage 0x3efc#64 limbCode :=
  Signer.Code.codeAt 3007 limbCode (by decide) (by decide +kernel)
theorem sign_branch : CodeAt signImage 0x3f24#64 [0xfc099ce3#32] :=
  Signer.Code.codeAt 3017 _ (by decide) (by decide +kernel)

#print axioms keygen_limb
#print axioms sign_limb
end ShrincsGolfCandidate.Caps2833.PacketSites
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketContract
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketModel
set_option autoImplicit false
set_option maxHeartbeats 260000

abbrev callerSaved : List Reg := [.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x28,.x29,.x30,.x31]
abbrev inputPtr : Word := 0x160000#64

def physicalCount (g : Nat) := lowWords g+highWords g
def slot (p : Word) (j k : Nat) := p+BitVec.ofNat 64 (24*j+8*k)
def field (node k : Nat) : Word :=
  BitVec.ofNat 64 (if k=0 then node%2^64 else if k=1 then node/2^64%2^49 else node/2^113)

/-- The order here is the physical `ld`/`sd` order of four words for every 256-bit hash answer. -/
def TapeAt (s : MachineState) (p : Word) (g : Nat) (ans : Nat→BitVec 256) : Prop :=
  ∀ i<physicalCount g,∀ k : Fin 4,s.getMem (p+BitVec.ofNat 64 (32*i+8*k.val))=(ans i).extractLsb' (64*k.val) 64

def NodesAt (s : MachineState) (p : Word) (g : Nat) (ans : Nat→BitVec 256) : Prop :=
  ∀ j<g,∀ k : Fin 3,s.getMem (slot p j k.val)=field (node g ans j) k.val

def ThresholdAt (s : MachineState) (p : Word) (g : Nat) : Prop :=
  ∀ j<PacketAlgorithm.boundWidth g,(s.getWord32 (p+BitVec.ofNat 64 (4*j))).toNat=limit g/limbBase^j%limbBase

structure Region (lo n : Nat) : Prop where
  ok : lo+n≤MEMORY_BYTES

def away (a : Word) (p n : Nat) := a.toNat<p ∨ p+n≤a.toNat

structure Arguments (s : MachineState) (g : Nat) (input output frame table magicPtr : Word) (ans : Nat→BitVec 256) : Prop where
  raw : s.getReg .x10=input
  group : s.getReg .x11=BitVec.ofNat 64 g
  out : s.getReg .x12=output
  stack : s.getReg .x2=frame+1120#64
  supported : g=512 ∨ g=44 ∨ g=296
  sourceAlign : input.toNat%8=0
  stackAlign : frame.toNat%8=0
  outputAlign : output.toNat%8=0
  tableAlign : table.toNat%4=0
  sourceArea : Region input.toNat (32*physicalCount g)
  outputArea : Region output.toNat (24*g)
  stackArea : Region frame.toNat 1120
  tableArea : Region table.toNat (4*PacketAlgorithm.boundWidth g)
  sourceBelowStack : input.toNat+32*physicalCount g+8≤frame.toNat
  outputBelowStack : output.toNat+24*g+8≤frame.toNat
  sourceBeforeOutput : input.toNat+32*physicalCount g+8≤output.toNat
  staticAboveStack : frame.toNat+1120≤table.toNat ∧ frame.toNat+1120≤magicPtr.toNat
  tape : TapeAt s input g ans
  tableData : ThresholdAt s table g
  magicData : s.getMem magicPtr=BitVec.ofNat 64 magic

/-- Status one is the complete-array zeroing fallback, including equality with the exceptional high quotient. -/
def flag (g : Nat) (ans : Nat→BitVec 256) : Word :=
  if plane ans (lowWords g) (highWords g)/radix^g=limit g then 1 else 0

structure Result (s t : MachineState) (g : Nat) (output frame : Word) (ans : Nat→BitVec 256) : Prop where
  pc : t.pc=(s.getReg .x1 &&& 0xfffffffffffffffe#64)
  status : t.getReg .x10=flag g ans
  regs : RegsPreserved callerSaved s t
  nodes : NodesAt t output g ans
  unchanged : ∀ a,away a output.toNat (24*g)→away a frame.toNat 1120→t.getMem a=s.getMem a

def Call (image : Image) (ip magicPtr : Word) (tableFor : Nat→Word) : Prop :=
  ∀ (s : MachineState) (g : Nat) (input output frame : Word) (ans : Nat→BitVec 256),
    s.pc=ip→Arguments s g input output frame (tableFor g) magicPtr ans→
    ∃ k c t,Steps image s k c t ∧ k≤3500000 ∧ c≤5000000 ∧ Result s t g output frame ans

def keygenTables (g : Nat) : Word := if g=512 then 0xffff68#64 else if g=44 then 0xffffa0#64 else 0xffffd0#64
def signTables (g : Nat) : Word := if g=512 then 0xffd6a4#64 else if g=44 then 0xffd6dc#64 else 0xffd70c#64
abbrev KeygenCall := Call keygenImage 0x1990#64 0xffff60#64 keygenTables
abbrev SignCall := Call signImage 0x3d50#64 0xffc668#64 signTables

/-- Both logical consumers reconstruct these exact three physical fields. -/
theorem join_fields (x : Nat) (small : x<lowRadix*radix) :
  (field x 0).toNat+2^64*(field x 1).toNat+2^113*(field x 2).toNat=x :=by
  change x%2^64%2^64+2^64*(x/2^64%2^49%2^64)+2^113*(x/2^113%2^64)=x
  change x<2^113*36079 at small
  omega

#print axioms join_fields
end ShrincsGolfCandidate.Caps2833.PacketContract
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketDispatch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketModel
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192

def known (g : Nat) : SymState := {SymState.init with regs:=SymState.init.regs.set .x11 (.c (.ofNat 64 g))}

theorem init (s : MachineState) (g : Nat) (p : Word) (pc : s.pc=p) (haveG : s.getReg .x11=.ofNat 64 g) :
    (known g).toState s p=s :=by
  rw [←pc]
  change ({SymState.init with regs:=SymState.init.regs.set .x11 (.c (.ofNat 64 g))}).toState s s.pc=s
  rw [←SymState.toState_setReg,SymState.init_toState]
  change s.setReg .x11 (.ofNat 64 g)=s
  rw [←haveG]
  apply MachineState.ext' <;> try rfl
  funext r;cases r <;> rfl

structure Ready (s t : MachineState) (g : Nat) (ptr endPC : Word) : Prop where
  pc : t.pc=endPC
  table : t.getReg .x13=ptr
  refCount : t.getReg .x14=.ofNat 64 (if g=512 then 14 else 12)
  highCount : t.getReg .x15=.ofNat 64 (8*highWords g)
  bytes : t.getReg .x16=.ofNat 64 (32*lowWords g)
  frame : RegsPreserved [.x13,.x14,.x15,.x16] s t
  mem : ∀ a,t.getMem a=s.getMem a

def result (g : Nat) (image : Image) (ip ptr endPC : Word) : Prop := ∀ s : MachineState,s.pc=ip→s.getReg .x11=.ofNat 64 g→
    ∃ k t,Steps image s k k t ∧ k≤13 ∧ Ready s t g ptr endPC

end ShrincsGolfCandidate.Caps2833.PacketDispatch
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketDispatch.Keygen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
def img : Image := ⟨sectionWords 32 814 keygenCodeChunks,keygenData⟩
theorem literal : img=keygenImage :=by rw [img,←keygenCode_literal];rfl

shrincs_block path512 := pathRun {} img 0x19f8#64 9 0x1990#64 (known 512)

theorem dispatch512 : result 512 keygenImage 0x1990#64 0xffff68#64 0x19f8#64 :=by
  intro s pc group
  have act := (pathRun_sound {} img 0x19f8#64 s 9 0x1990#64 (known 512) path512.res path512 (by simp [path512.res])).1
  rw [init s 512 _ pc group,literal] at act
  refine ⟨8,_,act,by decide,rfl,rfl,rfl,rfl,rfl,?_,fun _=>rfl⟩
  intro r hr
  cases r <;> first | exact False.elim (hr (by decide)) | (symm;exact group) | rfl
#print axioms dispatch512

shrincs_block path44 := pathRun {} img 0x19f8#64 14 0x1990#64 (known 44)

theorem dispatch44 : result 44 keygenImage 0x1990#64 0xffffa0#64 0x19f8#64 :=by
  intro s pc group
  have act := (pathRun_sound {} img 0x19f8#64 s 14 0x1990#64 (known 44) path44.res path44 (by simp [path44.res])).1
  rw [init s 44 _ pc group,literal] at act
  refine ⟨13,_,act,by decide,rfl,rfl,rfl,rfl,rfl,?_,fun _=>rfl⟩
  intro r hr
  cases r <;> first | exact False.elim (hr (by decide)) | (symm;exact group) | rfl
#print axioms dispatch44

shrincs_block path296 := pathRun {} img 0x19f8#64 12 0x1990#64 (known 296)

theorem dispatch296 : result 296 keygenImage 0x1990#64 0xffffd0#64 0x19f8#64 :=by
  intro s pc group
  have act := (pathRun_sound {} img 0x19f8#64 s 12 0x1990#64 (known 296) path296.res path296 (by simp [path296.res])).1
  rw [init s 296 _ pc group,literal] at act
  refine ⟨11,_,act,by decide,rfl,rfl,rfl,rfl,rfl,?_,fun _=>rfl⟩
  intro r hr
  cases r <;> first | exact False.elim (hr (by decide)) | (symm;exact group) | rfl
#print axioms dispatch296
end ShrincsGolfCandidate.Caps2833.PacketDispatch.Keygen
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketDispatch.Sign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
def img : Image := ⟨sectionWords 32 3329 signCodeChunks,signData⟩
theorem literal : img=signImage :=by rw [img,←signCode_literal];rfl

shrincs_block path512 := pathRun {} img 0x3db8#64 9 0x3d50#64 (known 512)

theorem dispatch512 : result 512 signImage 0x3d50#64 0xffd6a4#64 0x3db8#64 :=by
  intro s pc group
  have act := (pathRun_sound {} img 0x3db8#64 s 9 0x3d50#64 (known 512) path512.res path512 (by simp [path512.res])).1
  rw [init s 512 _ pc group,literal] at act
  refine ⟨8,_,act,by decide,rfl,rfl,rfl,rfl,rfl,?_,fun _=>rfl⟩
  intro r hr
  cases r <;> first | exact False.elim (hr (by decide)) | (symm;exact group) | rfl
#print axioms dispatch512

shrincs_block path44 := pathRun {} img 0x3db8#64 14 0x3d50#64 (known 44)

theorem dispatch44 : result 44 signImage 0x3d50#64 0xffd6dc#64 0x3db8#64 :=by
  intro s pc group
  have act := (pathRun_sound {} img 0x3db8#64 s 14 0x3d50#64 (known 44) path44.res path44 (by simp [path44.res])).1
  rw [init s 44 _ pc group,literal] at act
  refine ⟨13,_,act,by decide,rfl,rfl,rfl,rfl,rfl,?_,fun _=>rfl⟩
  intro r hr
  cases r <;> first | exact False.elim (hr (by decide)) | (symm;exact group) | rfl
#print axioms dispatch44

shrincs_block path296 := pathRun {} img 0x3db8#64 12 0x3d50#64 (known 296)

theorem dispatch296 : result 296 signImage 0x3d50#64 0xffd70c#64 0x3db8#64 :=by
  intro s pc group
  have act := (pathRun_sound {} img 0x3db8#64 s 12 0x3d50#64 (known 296) path296.res path296 (by simp [path296.res])).1
  rw [init s 296 _ pc group,literal] at act
  refine ⟨11,_,act,by decide,rfl,rfl,rfl,rfl,rfl,?_,fun _=>rfl⟩
  intro r hr
  cases r <;> first | exact False.elim (hr (by decide)) | (symm;exact group) | rfl
#print axioms dispatch296
end ShrincsGolfCandidate.Caps2833.PacketDispatch.Sign
end
