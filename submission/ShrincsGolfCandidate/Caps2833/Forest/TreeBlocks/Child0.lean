import ShrincsGolfCandidate.Caps2833.Signer.Code
import ShrincsGolfCandidate.F5_2871.Machine.RvTactic

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.TreeBlocks.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b38dcWords : List (BitVec 32) := [0x04813503#32]
theorem b38dcAt : CodeAt signImage 0x38dc#64 b38dcWords :=
  Code.codeAt 2615 b38dcWords (by decide) (by decide +kernel)
shrincs_block b38dcSym := symRun {noAlias:=true} b38dcWords 0x38dc#64 2
abbrev b38dc (s : MachineState) := b38dcSym.res.toState s
theorem b38dc_steps (s : MachineState) (p : s.pc=0x38dc#64) (valid : b38dcSym.res.obligs s) :
    Steps signImage s 1 1 (b38dc s) :=
  symRun_sound b38dcSym b38dcAt s p valid

def b38e0Words : List (BitVec 32) := [0x00054883#32]
theorem b38e0At : CodeAt signImage 0x38e0#64 b38e0Words :=
  Code.codeAt 2616 b38e0Words (by decide) (by decide +kernel)
def b38e0 (s : MachineState) := (s.setReg .x17 (LoadKind.read s (s.getReg .x10+signExtend12 0#12) .bu)).setPC (s.pc+4)
theorem b38e0_steps (s : MachineState) (p : s.pc=0x38e0#64) (valid : accessValid (s.getReg .x10+signExtend12 0#12) 1=true) :
    Steps signImage s 1 1 (b38e0 s) := by
  have hf : fetch signImage s=some (.base (.LBU .x17 .x10 0#12)) := (CodeAt.fetch b38e0At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LBU .x17 .x10 0#12))=some (.load .bu .x17 .x10 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b38e4Words : List (BitVec 32) := [0x04013503#32]
theorem b38e4At : CodeAt signImage 0x38e4#64 b38e4Words :=
  Code.codeAt 2617 b38e4Words (by decide) (by decide +kernel)
shrincs_block b38e4Sym := symRun {noAlias:=true} b38e4Words 0x38e4#64 2
abbrev b38e4 (s : MachineState) := b38e4Sym.res.toState s
theorem b38e4_steps (s : MachineState) (p : s.pc=0x38e4#64) (valid : b38e4Sym.res.obligs s) :
    Steps signImage s 1 1 (b38e4 s) :=
  symRun_sound b38e4Sym b38e4At s p valid

def b38e8Words : List (BitVec 32) := [0x00054683#32]
theorem b38e8At : CodeAt signImage 0x38e8#64 b38e8Words :=
  Code.codeAt 2618 b38e8Words (by decide) (by decide +kernel)
def b38e8 (s : MachineState) := (s.setReg .x13 (LoadKind.read s (s.getReg .x10+signExtend12 0#12) .bu)).setPC (s.pc+4)
theorem b38e8_steps (s : MachineState) (p : s.pc=0x38e8#64) (valid : accessValid (s.getReg .x10+signExtend12 0#12) 1=true) :
    Steps signImage s 1 1 (b38e8 s) := by
  have hf : fetch signImage s=some (.base (.LBU .x13 .x10 0#12)) := (CodeAt.fetch b38e8At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LBU .x13 .x10 0#12))=some (.load .bu .x13 .x10 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b38ecWords : List (BitVec 32) := [0x03813503#32,0x00954533#32,0x0005051b#32,0xfff50513#32,0x00153713#32]
theorem b38ecAt : CodeAt signImage 0x38ec#64 b38ecWords :=
  Code.codeAt 2619 b38ecWords (by decide) (by decide +kernel)
shrincs_block b38ecSym := symRun {noAlias:=true} b38ecWords 0x38ec#64 6
abbrev b38ec (s : MachineState) := b38ecSym.res.toState s
theorem b38ec_steps (s : MachineState) (p : s.pc=0x38ec#64) (valid : b38ecSym.res.obligs s) :
    Steps signImage s 5 5 (b38ec s) :=
  symRun_sound b38ecSym b38ecAt s p valid

def b3900Words : List (BitVec 32) := [0x08013583#32,0x08813603#32,0x09013503#32,0x00e97733#32,0x40e00733#32,0x01b77733#32,0x0a088e63#32]
theorem b3900At : CodeAt signImage 0x3900#64 b3900Words :=
  Code.codeAt 2624 b3900Words (by decide) (by decide +kernel)
shrincs_block b3900Sym := symRun {noAlias:=true} b3900Words 0x3900#64 8
abbrev b3900 (s : MachineState) := b3900Sym.res.toState s
theorem b3900_steps (s : MachineState) (p : s.pc=0x3900#64) (valid : b3900Sym.res.obligs s) :
    Steps signImage s 7 7 (b3900 s) :=
  symRun_sound b3900Sym b3900At s p valid

def b391cWords : List (BitVec 32) := [0x01749813#32,0x40d887b3#32,0x03013283#32,0x0057f7b3#32,0x02813283#32,0x01028833#32,0x411788b3#32,0x000a0f93#32,0x0800006f#32]
theorem b391cAt : CodeAt signImage 0x391c#64 b391cWords :=
  Code.codeAt 2631 b391cWords (by decide) (by decide +kernel)
shrincs_block b391cSym := symRun {noAlias:=true} b391cWords 0x391c#64 10
abbrev b391c (s : MachineState) := b391cSym.res.toState s
theorem b391c_steps (s : MachineState) (p : s.pc=0x391c#64) (valid : b391cSym.res.obligs s) :
    Steps signImage s 9 9 (b391c s) :=
  symRun_sound b391cSym b391cAt s p valid
#print axioms b38dc_steps
end ShrincsGolfCandidate.Caps2833.Forest.TreeBlocks.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.TreeBlocks.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b3708Words : List (BitVec 32) := [0xe5010113#32,0x1a113423#32,0x1a813023#32,0x18913c23#32,0x19213823#32,0x19313423#32,0x19413023#32,0x17513c23#32,0x17613823#32]
theorem b3708At : CodeAt signImage 0x3708#64 b3708Words :=
  Code.codeAt 2498 b3708Words (by decide) (by decide +kernel)
shrincs_block b3708Sym := symRun {noAlias:=true} b3708Words 0x3708#64 10
abbrev b3708 (s : MachineState) := b3708Sym.res.toState s
theorem b3708_steps (s : MachineState) (p : s.pc=0x3708#64) (valid : b3708Sym.res.obligs s) :
    Steps signImage s 9 9 (b3708 s) :=
  symRun_sound b3708Sym b3708At s p valid

def b372cWords : List (BitVec 32) := [0x17713423#32,0x17813023#32,0x15913c23#32,0x15a13823#32,0x15b13423#32]
theorem b372cAt : CodeAt signImage 0x372c#64 b372cWords :=
  Code.codeAt 2507 b372cWords (by decide) (by decide +kernel)
shrincs_block b372cSym := symRun {noAlias:=true} b372cWords 0x372c#64 6
abbrev b372c (s : MachineState) := b372cSym.res.toState s
theorem b372c_steps (s : MachineState) (p : s.pc=0x372c#64) (valid : b372cSym.res.obligs s) :
    Steps signImage s 5 5 (b372c s) :=
  symRun_sound b372cSym b372cAt s p valid
#print axioms b3708_steps
end ShrincsGolfCandidate.Caps2833.Forest.TreeBlocks.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.TreeBlocks.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b3940Words : List (BitVec 32) := [0x11013423#32,0x000b3283#32,0x10513823#32,0x10b13c23#32,0x12c13023#32,0x12013423#32,0x12013823#32,0x12a13c23#32,0x14013023#32]
theorem b3940At : CodeAt signImage 0x3940#64 b3940Words :=
  Code.codeAt 2640 b3940Words (by decide) (by decide +kernel)
shrincs_block b3940Sym := symRun {noAlias:=true} b3940Words 0x3940#64 10
abbrev b3940 (s : MachineState) := b3940Sym.res.toState s
theorem b3940_steps (s : MachineState) (p : s.pc=0x3940#64) (valid : b3940Sym.res.obligs s) :
    Steps signImage s 9 9 (b3940 s) :=
  symRun_sound b3940Sym b3940At s p valid

def b3964Words : List (BitVec 32) := [0x10810513#32,0x04000593#32,0x0e810613#32,0x00000293#32]
theorem b3964At : CodeAt signImage 0x3964#64 b3964Words :=
  Code.codeAt 2649 b3964Words (by decide) (by decide +kernel)
shrincs_block b3964Sym := symRun {noAlias:=true} b3964Words 0x3964#64 5
abbrev b3964 (s : MachineState) := b3964Sym.res.toState s
theorem b3964_steps (s : MachineState) (p : s.pc=0x3964#64) (valid : b3964Sym.res.obligs s) :
    Steps signImage s 4 4 (b3964 s) :=
  symRun_sound b3964Sym b3964At s p valid

def b3974Words : List (BitVec 32) := [0x00000073#32]
theorem b3974At : CodeAt signImage 0x3974#64 b3974Words :=
  Code.codeAt 2653 b3974Words (by decide) (by decide +kernel)
theorem b3974_fetch (s : MachineState) (p : s.pc=0x3974#64) :
    fetch signImage s=some (.base .ECALL) := (CodeAt.fetch b3974At s p).trans rfl

def b3978Words : List (BitVec 32) := [0x0f813503#32,0x10013583#32,0x03a57533#32,0x03a5f5b3#32,0x037585b3#32,0x0f013603#32,0x00a58533#32,0x03a57533#32,0x0e813583#32]
theorem b3978At : CodeAt signImage 0x3978#64 b3978Words :=
  Code.codeAt 2654 b3978Words (by decide) (by decide +kernel)
shrincs_block b3978Sym := symRun {noAlias:=true} b3978Words 0x3978#64 10
abbrev b3978 (s : MachineState) := b3978Sym.res.toState s
theorem b3978_steps (s : MachineState) (p : s.pc=0x3978#64) (valid : b3978Sym.res.obligs s) :
    Steps signImage s 9 21 (b3978 s) :=
  symRun_sound b3978Sym b3978At s p valid

def b399cWords : List (BitVec 32) := [0x01567633#32,0x03351293#32,0x0022d293#32,0x00566633#32]
theorem b399cAt : CodeAt signImage 0x399c#64 b399cWords :=
  Code.codeAt 2663 b399cWords (by decide) (by decide +kernel)
shrincs_block b399cSym := symRun {noAlias:=true} b399cWords 0x399c#64 5
abbrev b399c (s : MachineState) := b399cSym.res.toState s
theorem b399c_steps (s : MachineState) (p : s.pc=0x399c#64) (valid : b399cSym.res.obligs s) :
    Steps signImage s 4 4 (b399c s) :=
  symRun_sound b399cSym b399cAt s p valid

def b39acWords : List (BitVec 32) := [0x00d55513#32,0xfff78793#32,0x01380833#32,0x03178063#32]
theorem b39acAt : CodeAt signImage 0x39ac#64 b39acWords :=
  Code.codeAt 2667 b39acWords (by decide) (by decide +kernel)
shrincs_block b39acSym := symRun {noAlias:=true} b39acWords 0x39ac#64 5
abbrev b39ac (s : MachineState) := b39acSym.res.toState s
theorem b39ac_steps (s : MachineState) (p : s.pc=0x39ac#64) (valid : b39acSym.res.obligs s) :
    Steps signImage s 4 4 (b39ac s) :=
  symRun_sound b39acSym b39acAt s p valid

def b39bcWords : List (BitVec 32) := [0xf80702e3#32]
theorem b39bcAt : CodeAt signImage 0x39bc#64 b39bcWords :=
  Code.codeAt 2671 b39bcWords (by decide) (by decide +kernel)
shrincs_block b39bcSym := symRun {noAlias:=true} b39bcWords 0x39bc#64 2
abbrev b39bc (s : MachineState) := b39bcSym.res.toState s
theorem b39bc_steps (s : MachineState) (p : s.pc=0x39bc#64) (valid : b39bcSym.res.obligs s) :
    Steps signImage s 1 1 (b39bc s) :=
  symRun_sound b39bcSym b39bcAt s p valid

def b39c0Words : List (BitVec 32) := [0xf80790e3#32]
theorem b39c0At : CodeAt signImage 0x39c0#64 b39c0Words :=
  Code.codeAt 2672 b39c0Words (by decide) (by decide +kernel)
shrincs_block b39c0Sym := symRun {noAlias:=true} b39c0Words 0x39c0#64 2
abbrev b39c0 (s : MachineState) := b39c0Sym.res.toState s
theorem b39c0_steps (s : MachineState) (p : s.pc=0x39c0#64) (valid : b39c0Sym.res.obligs s) :
    Steps signImage s 1 1 (b39c0 s) :=
  symRun_sound b39c0Sym b39c0At s p valid

def b39c4Words : List (BitVec 32) := [0x00b73023#32,0x00c73423#32,0x00a73823#32,0xf71ff06f#32]
theorem b39c4At : CodeAt signImage 0x39c4#64 b39c4Words :=
  Code.codeAt 2673 b39c4Words (by decide) (by decide +kernel)
shrincs_block b39c4Sym := symRun {noAlias:=true} b39c4Words 0x39c4#64 5
abbrev b39c4 (s : MachineState) := b39c4Sym.res.toState s
theorem b39c4_steps (s : MachineState) (p : s.pc=0x39c4#64) (valid : b39c4Sym.res.obligs s) :
    Steps signImage s 4 4 (b39c4 s) :=
  symRun_sound b39c4Sym b39c4At s p valid

def b39d4Words : List (BitVec 32) := [0x000a0f93#32]
theorem b39d4At : CodeAt signImage 0x39d4#64 b39d4Words :=
  Code.codeAt 2677 b39d4Words (by decide) (by decide +kernel)
shrincs_block b39d4Sym := symRun {noAlias:=true} b39d4Words 0x39d4#64 2
abbrev b39d4 (s : MachineState) := b39d4Sym.res.toState s
theorem b39d4_steps (s : MachineState) (p : s.pc=0x39d4#64) (valid : b39d4Sym.res.obligs s) :
    Steps signImage s 1 1 (b39d4 s) :=
  symRun_sound b39d4Sym b39d4At s p valid
#print axioms b3940_steps
end ShrincsGolfCandidate.Caps2833.Forest.TreeBlocks.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.TreeBlocks.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b39d8Words : List (BitVec 32) := [0xec0690e3#32]
theorem b39d8At : CodeAt signImage 0x39d8#64 b39d8Words :=
  Code.codeAt 2678 b39d8Words (by decide) (by decide +kernel)
shrincs_block b39d8Sym := symRun {noAlias:=true} b39d8Words 0x39d8#64 2
abbrev b39d8 (s : MachineState) := b39d8Sym.res.toState s
theorem b39d8_steps (s : MachineState) (p : s.pc=0x39d8#64) (valid : b39d8Sym.res.obligs s) :
    Steps signImage s 1 1 (b39d8 s) :=
  symRun_sound b39d8Sym b39d8At s p valid

def b39dcWords : List (BitVec 32) := [0xea070ee3#32]
theorem b39dcAt : CodeAt signImage 0x39dc#64 b39dcWords :=
  Code.codeAt 2679 b39dcWords (by decide) (by decide +kernel)
shrincs_block b39dcSym := symRun {noAlias:=true} b39dcWords 0x39dc#64 2
abbrev b39dc (s : MachineState) := b39dcSym.res.toState s
theorem b39dc_steps (s : MachineState) (p : s.pc=0x39dc#64) (valid : b39dcSym.res.obligs s) :
    Steps signImage s 1 1 (b39dc s) :=
  symRun_sound b39dcSym b39dcAt s p valid

def b39e0Words : List (BitVec 32) := [0x00b73023#32,0x00c73423#32,0x00a73823#32,0xeadff06f#32]
theorem b39e0At : CodeAt signImage 0x39e0#64 b39e0Words :=
  Code.codeAt 2680 b39e0Words (by decide) (by decide +kernel)
shrincs_block b39e0Sym := symRun {noAlias:=true} b39e0Words 0x39e0#64 5
abbrev b39e0 (s : MachineState) := b39e0Sym.res.toState s
theorem b39e0_steps (s : MachineState) (p : s.pc=0x39e0#64) (valid : b39e0Sym.res.obligs s) :
    Steps signImage s 4 4 (b39e0 s) :=
  symRun_sound b39e0Sym b39e0At s p valid
#print axioms b39d8_steps
end ShrincsGolfCandidate.Caps2833.Forest.TreeBlocks.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.TreeBlocks.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b3bc8Words : List (BitVec 32) := [0x11f13423#32,0x000b3503#32,0x10a13823#32,0x11c13c23#32,0x13d13023#32,0x12013423#32,0x12013823#32,0x12713c23#32,0x14013023#32]
theorem b3bc8At : CodeAt signImage 0x3bc8#64 b3bc8Words :=
  Code.codeAt 2802 b3bc8Words (by decide) (by decide +kernel)
shrincs_block b3bc8Sym := symRun {noAlias:=true} b3bc8Words 0x3bc8#64 10
abbrev b3bc8 (s : MachineState) := b3bc8Sym.res.toState s
theorem b3bc8_steps (s : MachineState) (p : s.pc=0x3bc8#64) (valid : b3bc8Sym.res.obligs s) :
    Steps signImage s 9 9 (b3bc8 s) :=
  symRun_sound b3bc8Sym b3bc8At s p valid

def b3becWords : List (BitVec 32) := [0x10810513#32,0x04000593#32,0x09810613#32,0x00000293#32]
theorem b3becAt : CodeAt signImage 0x3bec#64 b3becWords :=
  Code.codeAt 2811 b3becWords (by decide) (by decide +kernel)
shrincs_block b3becSym := symRun {noAlias:=true} b3becWords 0x3bec#64 5
abbrev b3bec (s : MachineState) := b3becSym.res.toState s
theorem b3bec_steps (s : MachineState) (p : s.pc=0x3bec#64) (valid : b3becSym.res.obligs s) :
    Steps signImage s 4 4 (b3bec s) :=
  symRun_sound b3becSym b3becAt s p valid

def b3bfcWords : List (BitVec 32) := [0x00000073#32]
theorem b3bfcAt : CodeAt signImage 0x3bfc#64 b3bfcWords :=
  Code.codeAt 2815 b3bfcWords (by decide) (by decide +kernel)
theorem b3bfc_fetch (s : MachineState) (p : s.pc=0x3bfc#64) :
    fetch signImage s=some (.base .ECALL) := (CodeAt.fetch b3bfcAt s p).trans rfl

def b3c00Words : List (BitVec 32) := [0x0a813503#32,0x0b013583#32,0x02957533#32,0x0295f5b3#32,0x037585b3#32,0x0a013603#32,0x00a58533#32,0x02957533#32,0x09813e03#32]
theorem b3c00At : CodeAt signImage 0x3c00#64 b3c00Words :=
  Code.codeAt 2816 b3c00Words (by decide) (by decide +kernel)
shrincs_block b3c00Sym := symRun {noAlias:=true} b3c00Words 0x3c00#64 10
abbrev b3c00 (s : MachineState) := b3c00Sym.res.toState s
theorem b3c00_steps (s : MachineState) (p : s.pc=0x3c00#64) (valid : b3c00Sym.res.obligs s) :
    Steps signImage s 9 21 (b3c00 s) :=
  symRun_sound b3c00Sym b3c00At s p valid

def b3c24Words : List (BitVec 32) := [0x015675b3#32,0x03351613#32,0x00265613#32,0x00c5eeb3#32,0x00d55393#32]
theorem b3c24At : CodeAt signImage 0x3c24#64 b3c24Words :=
  Code.codeAt 2825 b3c24Words (by decide) (by decide +kernel)
shrincs_block b3c24Sym := symRun {noAlias:=true} b3c24Words 0x3c24#64 6
abbrev b3c24 (s : MachineState) := b3c24Sym.res.toState s
theorem b3c24_steps (s : MachineState) (p : s.pc=0x3c24#64) (valid : b3c24Sym.res.obligs s) :
    Steps signImage s 5 5 (b3c24 s) :=
  symRun_sound b3c24Sym b3c24At s p valid

def b3c38Words : List (BitVec 32) := [0xffff0f13#32,0x012f8fb3#32,0x008f0e63#32]
theorem b3c38At : CodeAt signImage 0x3c38#64 b3c38Words :=
  Code.codeAt 2830 b3c38Words (by decide) (by decide +kernel)
shrincs_block b3c38Sym := symRun {noAlias:=true} b3c38Words 0x3c38#64 4
abbrev b3c38 (s : MachineState) := b3c38Sym.res.toState s
theorem b3c38_steps (s : MachineState) (p : s.pc=0x3c38#64) (valid : b3c38Sym.res.obligs s) :
    Steps signImage s 3 3 (b3c38 s) :=
  symRun_sound b3c38Sym b3c38At s p valid

def b3c44Words : List (BitVec 32) := [0xf80882e3#32]
theorem b3c44At : CodeAt signImage 0x3c44#64 b3c44Words :=
  Code.codeAt 2833 b3c44Words (by decide) (by decide +kernel)
shrincs_block b3c44Sym := symRun {noAlias:=true} b3c44Words 0x3c44#64 2
abbrev b3c44 (s : MachineState) := b3c44Sym.res.toState s
theorem b3c44_steps (s : MachineState) (p : s.pc=0x3c44#64) (valid : b3c44Sym.res.obligs s) :
    Steps signImage s 1 1 (b3c44 s) :=
  symRun_sound b3c44Sym b3c44At s p valid

def b3c48Words : List (BitVec 32) := [0xf80f10e3#32]
theorem b3c48At : CodeAt signImage 0x3c48#64 b3c48Words :=
  Code.codeAt 2834 b3c48Words (by decide) (by decide +kernel)
shrincs_block b3c48Sym := symRun {noAlias:=true} b3c48Words 0x3c48#64 2
abbrev b3c48 (s : MachineState) := b3c48Sym.res.toState s
theorem b3c48_steps (s : MachineState) (p : s.pc=0x3c48#64) (valid : b3c48Sym.res.obligs s) :
    Steps signImage s 1 1 (b3c48 s) :=
  symRun_sound b3c48Sym b3c48At s p valid

def b3c4cWords : List (BitVec 32) := [0x01c8b023#32,0x01d8b423#32,0x0078b823#32,0xf71ff06f#32]
theorem b3c4cAt : CodeAt signImage 0x3c4c#64 b3c4cWords :=
  Code.codeAt 2835 b3c4cWords (by decide) (by decide +kernel)
shrincs_block b3c4cSym := symRun {noAlias:=true} b3c4cWords 0x3c4c#64 5
abbrev b3c4c (s : MachineState) := b3c4cSym.res.toState s
theorem b3c4c_steps (s : MachineState) (p : s.pc=0x3c4c#64) (valid : b3c4cSym.res.obligs s) :
    Steps signImage s 4 4 (b3c4c s) :=
  symRun_sound b3c4cSym b3c4cAt s p valid

def b3c5cWords : List (BitVec 32) := [0x02088663#32]
theorem b3c5cAt : CodeAt signImage 0x3c5c#64 b3c5cWords :=
  Code.codeAt 2839 b3c5cWords (by decide) (by decide +kernel)
shrincs_block b3c5cSym := symRun {noAlias:=true} b3c5cWords 0x3c5c#64 2
abbrev b3c5c (s : MachineState) := b3c5cSym.res.toState s
theorem b3c5c_steps (s : MachineState) (p : s.pc=0x3c5c#64) (valid : b3c5cSym.res.obligs s) :
    Steps signImage s 1 1 (b3c5c s) :=
  symRun_sound b3c5cSym b3c5cAt s p valid
#print axioms b3bc8_steps
end ShrincsGolfCandidate.Caps2833.Forest.TreeBlocks.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.TreeBlocks.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b3c60Words : List (BitVec 32) := [0x02031463#32]
theorem b3c60At : CodeAt signImage 0x3c60#64 b3c60Words :=
  Code.codeAt 2840 b3c60Words (by decide) (by decide +kernel)
shrincs_block b3c60Sym := symRun {noAlias:=true} b3c60Words 0x3c60#64 2
abbrev b3c60 (s : MachineState) := b3c60Sym.res.toState s
theorem b3c60_steps (s : MachineState) (p : s.pc=0x3c60#64) (valid : b3c60Sym.res.obligs s) :
    Steps signImage s 1 1 (b3c60 s) :=
  symRun_sound b3c60Sym b3c60At s p valid

def b3c64Words : List (BitVec 32) := [0x01c8b023#32,0x01d8b423#32,0x0078b823#32,0x0180006f#32]
theorem b3c64At : CodeAt signImage 0x3c64#64 b3c64Words :=
  Code.codeAt 2841 b3c64Words (by decide) (by decide +kernel)
shrincs_block b3c64Sym := symRun {noAlias:=true} b3c64Words 0x3c64#64 5
abbrev b3c64 (s : MachineState) := b3c64Sym.res.toState s
theorem b3c64_steps (s : MachineState) (p : s.pc=0x3c64#64) (valid : b3c64Sym.res.obligs s) :
    Steps signImage s 4 4 (b3c64 s) :=
  symRun_sound b3c64Sym b3c64At s p valid

def b3c74Words : List (BitVec 32) := [0x00000393#32,0x00000e93#32,0x00000e13#32,0x02071513#32,0x00c55813#32]
theorem b3c74At : CodeAt signImage 0x3c74#64 b3c74Words :=
  Code.codeAt 2845 b3c74Words (by decide) (by decide +kernel)
shrincs_block b3c74Sym := symRun {noAlias:=true} b3c74Words 0x3c74#64 6
abbrev b3c74 (s : MachineState) := b3c74Sym.res.toState s
theorem b3c74_steps (s : MachineState) (p : s.pc=0x3c74#64) (valid : b3c74Sym.res.obligs s) :
    Steps signImage s 5 5 (b3c74 s) :=
  symRun_sound b3c74Sym b3c74At s p valid
#print axioms b3c60_steps
end ShrincsGolfCandidate.Caps2833.Forest.TreeBlocks.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.TreeBlocks.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b3ab4Words : List (BitVec 32) := [0x00b00693#32,0x00df9a63#32]
theorem b3ab4At : CodeAt signImage 0x3ab4#64 b3ab4Words :=
  Code.codeAt 2733 b3ab4Words (by decide) (by decide +kernel)
shrincs_block b3ab4Sym := symRun {noAlias:=true} b3ab4Words 0x3ab4#64 3
abbrev b3ab4 (s : MachineState) := b3ab4Sym.res.toState s
theorem b3ab4_steps (s : MachineState) (p : s.pc=0x3ab4#64) (valid : b3ab4Sym.res.obligs s) :
    Steps signImage s 2 2 (b3ab4 s) :=
  symRun_sound b3ab4Sym b3ab4At s p valid

def b3abcWords : List (BitVec 32) := [0x00000693#32,0x00000c13#32,0x00000793#32,0x0580006f#32]
theorem b3abcAt : CodeAt signImage 0x3abc#64 b3abcWords :=
  Code.codeAt 2735 b3abcWords (by decide) (by decide +kernel)
shrincs_block b3abcSym := symRun {noAlias:=true} b3abcWords 0x3abc#64 5
abbrev b3abc (s : MachineState) := b3abcSym.res.toState s
theorem b3abc_steps (s : MachineState) (p : s.pc=0x3abc#64) (valid : b3abcSym.res.obligs s) :
    Steps signImage s 4 4 (b3abc s) :=
  symRun_sound b3abcSym b3abcAt s p valid

def b3accWords : List (BitVec 32) := [0xffffc693#32,0x0016f693#32,0x05813783#32,0x03c79793#32,0x0387d793#32,0x00e78e33#32,0x00b69793#32,0x00c69693#32,0x00f6e6b3#32]
theorem b3accAt : CodeAt signImage 0x3acc#64 b3accWords :=
  Code.codeAt 2739 b3accWords (by decide) (by decide +kernel)
shrincs_block b3accSym := symRun {noAlias:=true} b3accWords 0x3acc#64 10
abbrev b3acc (s : MachineState) := b3accSym.res.toState s
theorem b3acc_steps (s : MachineState) (p : s.pc=0x3acc#64) (valid : b3accSym.res.obligs s) :
    Steps signImage s 9 9 (b3acc s) :=
  symRun_sound b3accSym b3accAt s p valid

def b3af0Words : List (BitVec 32) := [0x020e1e13#32,0x00300793#32,0x02379793#32,0x02fe3e33#32,0x006807b7#32,0x00f686b3#32,0x01c686b3#32]
theorem b3af0At : CodeAt signImage 0x3af0#64 b3af0Words :=
  Code.codeAt 2748 b3af0Words (by decide) (by decide +kernel)
shrincs_block b3af0Sym := symRun {noAlias:=true} b3af0Words 0x3af0#64 8
abbrev b3af0 (s : MachineState) := b3af0Sym.res.toState s
theorem b3af0_steps (s : MachineState) (p : s.pc=0x3af0#64) (valid : b3af0Sym.res.obligs s) :
    Steps signImage s 7 10 (b3af0 s) :=
  symRun_sound b3af0Sym b3af0At s p valid

def b3b0cWords : List (BitVec 32) := [0x0006b783#32,0x0086bc03#32,0x0106b683#32,0x00500e13#32,0x15cf9c63#32]
theorem b3b0cAt : CodeAt signImage 0x3b0c#64 b3b0cWords :=
  Code.codeAt 2755 b3b0cWords (by decide) (by decide +kernel)
shrincs_block b3b0cSym := symRun {noAlias:=true} b3b0cWords 0x3b0c#64 6
abbrev b3b0c (s : MachineState) := b3b0cSym.res.toState s
theorem b3b0c_steps (s : MachineState) (p : s.pc=0x3b0c#64) (valid : b3b0cSym.res.obligs s) :
    Steps signImage s 5 5 (b3b0c s) :=
  symRun_sound b3b0cSym b3b0cAt s p valid

def b3b20Words : List (BitVec 32) := [0x41038f33#32,0x02071813#32,0x05813383#32,0x01e393bb#32,0x00e383b3#32,0x02039393#32,0x00300e13#32,0x023e1e13#32,0x03c3b3b3#32,0x00610e37#32,0x01c383b3#32]
theorem b3b20At : CodeAt signImage 0x3b20#64 b3b20Words :=
  Code.codeAt 2760 b3b20Words (by decide) (by decide +kernel)
shrincs_block b3b20Sym := symRun {noAlias:=true} b3b20Words 0x3b20#64 12
abbrev b3b20 (s : MachineState) := b3b20Sym.res.toState s
theorem b3b20_steps (s : MachineState) (p : s.pc=0x3b20#64) (valid : b3b20Sym.res.obligs s) :
    Steps signImage s 11 14 (b3b20 s) :=
  symRun_sound b3b20Sym b3b20At s p valid

def b3b4cWords : List (BitVec 32) := [0x0103bf83#32,0x00c85813#32,0x0083be83#32,0x0003be03#32,0x033f9393#32,0x0023d393#32,0x01d3eeb3#32,0x00dfd393#32,0x01e30333#32]
theorem b3b4cAt : CodeAt signImage 0x3b4c#64 b3b4cWords :=
  Code.codeAt 2771 b3b4cWords (by decide) (by decide +kernel)
shrincs_block b3b4cSym := symRun {noAlias:=true} b3b4cWords 0x3b4c#64 10
abbrev b3b4c (s : MachineState) := b3b4cSym.res.toState s
theorem b3b4c_steps (s : MachineState) (p : s.pc=0x3b4c#64) (valid : b3b4cSym.res.obligs s) :
    Steps signImage s 9 9 (b3b4c s) :=
  symRun_sound b3b4cSym b3b4cAt s p valid

def b3b70Words : List (BitVec 32) := [0x00034403#32]
theorem b3b70At : CodeAt signImage 0x3b70#64 b3b70Words :=
  Code.codeAt 2780 b3b70Words (by decide) (by decide +kernel)
def b3b70 (s : MachineState) := (s.setReg .x8 (LoadKind.read s (s.getReg .x6+signExtend12 0#12) .bu)).setPC (s.pc+4)
theorem b3b70_steps (s : MachineState) (p : s.pc=0x3b70#64) (valid : accessValid (s.getReg .x6+signExtend12 0#12) 1=true) :
    Steps signImage s 1 1 (b3b70 s) := by
  have hf : fetch signImage s=some (.base (.LBU .x8 .x6 0#12)) := (CodeAt.fetch b3b70At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LBU .x8 .x6 0#12))=some (.load .bu .x8 .x6 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b3b74Words : List (BitVec 32) := [0x01e282b3#32]
theorem b3b74At : CodeAt signImage 0x3b74#64 b3b74Words :=
  Code.codeAt 2781 b3b74Words (by decide) (by decide +kernel)
shrincs_block b3b74Sym := symRun {noAlias:=true} b3b74Words 0x3b74#64 2
abbrev b3b74 (s : MachineState) := b3b74Sym.res.toState s
theorem b3b74_steps (s : MachineState) (p : s.pc=0x3b74#64) (valid : b3b74Sym.res.obligs s) :
    Steps signImage s 1 1 (b3b74 s) :=
  symRun_sound b3b74Sym b3b74At s p valid

def b3b78Words : List (BitVec 32) := [0x0002c303#32]
theorem b3b78At : CodeAt signImage 0x3b78#64 b3b78Words :=
  Code.codeAt 2782 b3b78Words (by decide) (by decide +kernel)
def b3b78 (s : MachineState) := (s.setReg .x6 (LoadKind.read s (s.getReg .x5+signExtend12 0#12) .bu)).setPC (s.pc+4)
theorem b3b78_steps (s : MachineState) (p : s.pc=0x3b78#64) (valid : accessValid (s.getReg .x5+signExtend12 0#12) 1=true) :
    Steps signImage s 1 1 (b3b78 s) := by
  have hf : fetch signImage s=some (.base (.LBU .x6 .x5 0#12)) := (CodeAt.fetch b3b78At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LBU .x6 .x5 0#12))=some (.load .bu .x6 .x5 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl
#print axioms b3ab4_steps
end ShrincsGolfCandidate.Caps2833.Forest.TreeBlocks.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.TreeBlocks.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b3b7cWords : List (BitVec 32) := [0x00163293#32,0x00e8c8b3#32,0x011038b3#32,0xfff88893#32,0x00c8f633#32,0xfff28293#32,0x00c2f8b3#32]
theorem b3b7cAt : CodeAt signImage 0x3b7c#64 b3b7cWords :=
  Code.codeAt 2783 b3b7cWords (by decide) (by decide +kernel)
shrincs_block b3b7cSym := symRun {noAlias:=true} b3b7cWords 0x3b7c#64 8
abbrev b3b7c (s : MachineState) := b3b7cSym.res.toState s
theorem b3b7c_steps (s : MachineState) (p : s.pc=0x3b7c#64) (valid : b3b7cSym.res.obligs s) :
    Steps signImage s 7 7 (b3b7c s) :=
  symRun_sound b3b7cSym b3b7cAt s p valid

def b3b98Words : List (BitVec 32) := [0x0c040263#32]
theorem b3b98At : CodeAt signImage 0x3b98#64 b3b98Words :=
  Code.codeAt 2790 b3b98Words (by decide) (by decide +kernel)
shrincs_block b3b98Sym := symRun {noAlias:=true} b3b98Words 0x3b98#64 2
abbrev b3b98 (s : MachineState) := b3b98Sym.res.toState s
theorem b3b98_steps (s : MachineState) (p : s.pc=0x3b98#64) (valid : b3b98Sym.res.obligs s) :
    Steps signImage s 1 1 (b3b98 s) :=
  symRun_sound b3b98Sym b3b98At s p valid

def b3b9cWords : List (BitVec 32) := [0x4064063b#32,0x02061613#32,0x02065f13#32,0x00b805b3#32,0x00a58533#32,0x00450f93#32,0x408f0433#32,0x00009537#32,0xcef5049b#32,0x01000937#32,0x0800006f#32]
theorem b3b9cAt : CodeAt signImage 0x3b9c#64 b3b9cWords :=
  Code.codeAt 2791 b3b9cWords (by decide) (by decide +kernel)
shrincs_block b3b9cSym := symRun {noAlias:=true} b3b9cWords 0x3b9c#64 12
abbrev b3b9c (s : MachineState) := b3b9cSym.res.toState s
theorem b3b9c_steps (s : MachineState) (p : s.pc=0x3b9c#64) (valid : b3b9cSym.res.obligs s) :
    Steps signImage s 11 11 (b3b9c s) :=
  symRun_sound b3b9cSym b3b9cAt s p valid
#print axioms b3b7c_steps
end ShrincsGolfCandidate.Caps2833.Forest.TreeBlocks.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.TreeBlocks.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b3d14Words : List (BitVec 32) := [0x1a813083#32,0x1a013403#32,0x19813483#32,0x19013903#32,0x18813983#32,0x18013a03#32,0x17813a83#32,0x17013b03#32,0x16813b83#32]
theorem b3d14At : CodeAt signImage 0x3d14#64 b3d14Words :=
  Code.codeAt 2885 b3d14Words (by decide) (by decide +kernel)
shrincs_block b3d14Sym := symRun {noAlias:=true} b3d14Words 0x3d14#64 10
abbrev b3d14 (s : MachineState) := b3d14Sym.res.toState s
theorem b3d14_steps (s : MachineState) (p : s.pc=0x3d14#64) (valid : b3d14Sym.res.obligs s) :
    Steps signImage s 9 9 (b3d14 s) :=
  symRun_sound b3d14Sym b3d14At s p valid

def b3d38Words : List (BitVec 32) := [0x16013c03#32,0x15813c83#32,0x15013d03#32,0x14813d83#32,0x1b010113#32,0x00008067#32]
theorem b3d38At : CodeAt signImage 0x3d38#64 b3d38Words :=
  Code.codeAt 2894 b3d38Words (by decide) (by decide +kernel)
shrincs_block b3d38Sym := symRun {noAlias:=true} b3d38Words 0x3d38#64 7
abbrev b3d38 (s : MachineState) := b3d38Sym.res.toState s
theorem b3d38_steps (s : MachineState) (p : s.pc=0x3d38#64) (valid : b3d38Sym.res.obligs s) :
    Steps signImage s 6 6 (b3d38 s) :=
  symRun_sound b3d38Sym b3d38At s p valid
#print axioms b3d14_steps
end ShrincsGolfCandidate.Caps2833.Forest.TreeBlocks.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.TreeBlocks.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b39f0Words : List (BitVec 32) := [0x01813503#32,0x00813583#32,0x00a58533#32,0x01013583#32,0x02059593#32,0x0095d593#32,0x00b50533#32,0x01050513#32]
theorem b39f0At : CodeAt signImage 0x39f0#64 b39f0Words :=
  Code.codeAt 2684 b39f0Words (by decide) (by decide +kernel)
shrincs_block b39f0Sym := symRun {noAlias:=true} b39f0Words 0x39f0#64 9
abbrev b39f0 (s : MachineState) := b39f0Sym.res.toState s
theorem b39f0_steps (s : MachineState) (p : s.pc=0x39f0#64) (valid : b39f0Sym.res.obligs s) :
    Steps signImage s 8 8 (b39f0 s) :=
  symRun_sound b39f0Sym b39f0At s p valid

def b3a10Words : List (BitVec 32) := [0x09813583#32,0x0a013603#32,0x0a813683#32,0x10a13423#32,0x000b3503#32,0x0b013703#32,0x0b813783#32,0x0c013803#32]
theorem b3a10At : CodeAt signImage 0x3a10#64 b3a10Words :=
  Code.codeAt 2692 b3a10Words (by decide) (by decide +kernel)
shrincs_block b3a10Sym := symRun {noAlias:=true} b3a10Words 0x3a10#64 9
abbrev b3a10 (s : MachineState) := b3a10Sym.res.toState s
theorem b3a10_steps (s : MachineState) (p : s.pc=0x3a10#64) (valid : b3a10Sym.res.obligs s) :
    Steps signImage s 8 8 (b3a10 s) :=
  symRun_sound b3a10Sym b3a10At s p valid

def b3a30Words : List (BitVec 32) := [0x10a13823#32,0x10b13c23#32,0x12c13023#32,0x12e13423#32,0x12f13823#32,0x12d13c23#32,0x15013023#32,0x10810513#32,0x04000593#32,0x06010613#32,0x00000293#32]
theorem b3a30At : CodeAt signImage 0x3a30#64 b3a30Words :=
  Code.codeAt 2700 b3a30Words (by decide) (by decide +kernel)
shrincs_block b3a30Sym := symRun {noAlias:=true} b3a30Words 0x3a30#64 12
abbrev b3a30 (s : MachineState) := b3a30Sym.res.toState s
theorem b3a30_steps (s : MachineState) (p : s.pc=0x3a30#64) (valid : b3a30Sym.res.obligs s) :
    Steps signImage s 11 11 (b3a30 s) :=
  symRun_sound b3a30Sym b3a30At s p valid

def b3a5cWords : List (BitVec 32) := [0x00000073#32]
theorem b3a5cAt : CodeAt signImage 0x3a5c#64 b3a5cWords :=
  Code.codeAt 2711 b3a5cWords (by decide) (by decide +kernel)
theorem b3a5c_fetch (s : MachineState) (p : s.pc=0x3a5c#64) :
    fetch signImage s=some (.base .ECALL) := (CodeAt.fetch b3a5cAt s p).trans rfl

def b3a60Words : List (BitVec 32) := [0x07013503#32,0x07813583#32,0x00009637#32,0xcef6061b#32,0x02c57533#32,0x02c5f5b3#32,0x037585b3#32,0x06013683#32,0x06813703#32,0x00a58533#32,0x02c57533#32]
theorem b3a60At : CodeAt signImage 0x3a60#64 b3a60Words :=
  Code.codeAt 2712 b3a60Words (by decide) (by decide +kernel)
shrincs_block b3a60Sym := symRun {noAlias:=true} b3a60Words 0x3a60#64 12
abbrev b3a60 (s : MachineState) := b3a60Sym.res.toState s
theorem b3a60_steps (s : MachineState) (p : s.pc=0x3a60#64) (valid : b3a60Sym.res.obligs s) :
    Steps signImage s 11 23 (b3a60 s) :=
  symRun_sound b3a60Sym b3a60At s p valid

def b3a8cWords : List (BitVec 32) := [0x02013783#32,0x00d7b023#32,0x015775b3#32,0x03351613#32,0x00265613#32,0x00c5e5b3#32,0x00b7b423#32,0x00d55513#32,0x00a7b823#32,0x2640006f#32]
theorem b3a8cAt : CodeAt signImage 0x3a8c#64 b3a8cWords :=
  Code.codeAt 2723 b3a8cWords (by decide) (by decide +kernel)
shrincs_block b3a8cSym := symRun {noAlias:=true} b3a8cWords 0x3a8c#64 11
abbrev b3a8c (s : MachineState) := b3a8cSym.res.toState s
theorem b3a8c_steps (s : MachineState) (p : s.pc=0x3a8c#64) (valid : b3a8cSym.res.obligs s) :
    Steps signImage s 10 10 (b3a8c s) :=
  symRun_sound b3a8cSym b3a8cAt s p valid
#print axioms b39f0_steps
end ShrincsGolfCandidate.Caps2833.Forest.TreeBlocks.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.TreeBlocks.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b37f4Words : List (BitVec 32) := [0x01413c23#32,0x03313023#32,0x00000793#32,0xffbf8e13#32,0x001e3e13#32,0x00d80eb3#32,0x010e6833#32,0x41d383bb#32,0x020f5e13#32,0x03c13823#32]
theorem b37f4At : CodeAt signImage 0x37f4#64 b37f4Words :=
  Code.codeAt 2557 b37f4Words (by decide) (by decide +kernel)
shrincs_block b37f4Sym := symRun {noAlias:=true} b37f4Words 0x37f4#64 11
abbrev b37f4 (s : MachineState) := b37f4Sym.res.toState s
theorem b37f4_steps (s : MachineState) (p : s.pc=0x37f4#64) (valid : b37f4Sym.res.obligs s) :
    Steps signImage s 10 10 (b37f4 s) :=
  symRun_sound b37f4Sym b37f4At s p valid

def b381cWords : List (BitVec 32) := [0xfff68e1b#32,0x02039393#32,0x0203d693#32,0x00c3d393#32,0x00d30333#32,0x04613423#32,0x00d282b3#32,0x04513023#32]
theorem b381cAt : CodeAt signImage 0x381c#64 b381cWords :=
  Code.codeAt 2567 b381cWords (by decide) (by decide +kernel)
shrincs_block b381cSym := symRun {noAlias:=true} b381cWords 0x381c#64 9
abbrev b381c (s : MachineState) := b381cSym.res.toState s
theorem b381c_steps (s : MachineState) (p : s.pc=0x381c#64) (valid : b381cSym.res.obligs s) :
    Steps signImage s 8 8 (b381c s) :=
  symRun_sound b381cSym b381cAt s p valid

def b383cWords : List (BitVec 32) := [0x05c13823#32,0x01c8d8bb#32,0x03113c23#32,0x01800893#32,0x03180833#32,0x031686b3#32,0x00d806b3#32,0x00d60db3#32]
theorem b383cAt : CodeAt signImage 0x383c#64 b383cWords :=
  Code.codeAt 2575 b383cWords (by decide) (by decide +kernel)
shrincs_block b383cSym := symRun {noAlias:=true} b383cWords 0x383c#64 9
abbrev b383c (s : MachineState) := b383cSym.res.toState s
theorem b383c_steps (s : MachineState) (p : s.pc=0x383c#64) (valid : b383cSym.res.obligs s) :
    Steps signImage s 8 14 (b383c s) :=
  symRun_sound b383cSym b383cAt s p valid

def b385cWords : List (BitVec 32) := [0x00e13823#32,0x02171693#32,0x0206dc93#32,0x00a58533#32,0x00713423#32,0x00a38533#32,0x00c50513#32,0x02a13423#32]
theorem b385cAt : CodeAt signImage 0x385c#64 b385cWords :=
  Code.codeAt 2583 b385cWords (by decide) (by decide +kernel)
shrincs_block b385cSym := symRun {noAlias:=true} b385cWords 0x385c#64 9
abbrev b385c (s : MachineState) := b385cSym.res.toState s
theorem b385c_steps (s : MachineState) (p : s.pc=0x385c#64) (valid : b385cSym.res.obligs s) :
    Steps signImage s 8 8 (b385c s) :=
  symRun_sound b385cSym b385cAt s p valid

def b387cWords : List (BitVec 32) := [0x09810413#32,0x00100c13#32,0x00c03933#32,0x00009537#32,0xcef50d1b#32,0x100009b7#32,0x0240006f#32]
theorem b387cAt : CodeAt signImage 0x387c#64 b387cWords :=
  Code.codeAt 2591 b387cWords (by decide) (by decide +kernel)
shrincs_block b387cSym := symRun {noAlias:=true} b387cWords 0x387c#64 8
abbrev b387c (s : MachineState) := b387cSym.res.toState s
theorem b387c_steps (s : MachineState) (p : s.pc=0x387c#64) (valid : b387cSym.res.obligs s) :
    Steps signImage s 7 7 (b387c s) :=
  symRun_sound b387cSym b387cAt s p valid

def b3898Words : List (BitVec 32) := [0x00b43023#32,0x00c43423#32,0x00a43823#32,0x001c7513#32,0x00100793#32,0x0b010413#32,0x00000c13#32,0x12050e63#32]
theorem b3898At : CodeAt signImage 0x3898#64 b3898Words :=
  Code.codeAt 2598 b3898Words (by decide) (by decide +kernel)
shrincs_block b3898Sym := symRun {noAlias:=true} b3898Words 0x3898#64 9
abbrev b3898 (s : MachineState) := b3898Sym.res.toState s
theorem b3898_steps (s : MachineState) (p : s.pc=0x3898#64) (valid : b3898Sym.res.obligs s) :
    Steps signImage s 8 8 (b3898 s) :=
  symRun_sound b3898Sym b3898At s p valid

def b38b8Words : List (BitVec 32) := [0x0197e4b3#32,0x0004871b#32,0x08010513#32,0x000f8a13#32,0x000f8593#32,0x05813603#32,0x05013683#32,0x00000097#32,0xe34080e7#32]
theorem b38b8At : CodeAt signImage 0x38b8#64 b38b8Words :=
  Code.codeAt 2606 b38b8Words (by decide) (by decide +kernel)
shrincs_block b38b8Sym := symRun {noAlias:=true} b38b8Words 0x38b8#64 10
abbrev b38b8 (s : MachineState) := b38b8Sym.res.toState s
theorem b38b8_steps (s : MachineState) (p : s.pc=0x38b8#64) (valid : b38b8Sym.res.obligs s) :
    Steps signImage s 9 9 (b38b8 s) :=
  symRun_sound b38b8Sym b38b8At s p valid
#print axioms b37f4_steps
end ShrincsGolfCandidate.Caps2833.Forest.TreeBlocks.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.TreeBlocks.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b3740Words : List (BitVec 32) := [0x00058f93#32,0x00050993#32,0x001b0eb7#32,0x0d8e8b1b#32,0xff558393#32]
theorem b3740At : CodeAt signImage 0x3740#64 b3740Words :=
  Code.codeAt 2512 b3740Words (by decide) (by decide +kernel)
shrincs_block b3740Sym := symRun {noAlias:=true} b3740Words 0x3740#64 6
abbrev b3740 (s : MachineState) := b3740Sym.res.toState s
theorem b3740_steps (s : MachineState) (p : s.pc=0x3740#64) (valid : b3740Sym.res.obligs s) :
    Steps signImage s 5 5 (b3740 s) :=
  symRun_sound b3740Sym b3740At s p valid

def b3754Words : List (BitVec 32) := [0xf30b6503#32]
theorem b3754At : CodeAt signImage 0x3754#64 b3754Words :=
  Code.codeAt 2517 b3754Words (by decide) (by decide +kernel)
def b3754 (s : MachineState) := (s.setReg .x10 (LoadKind.read s (s.getReg .x22+signExtend12 3888#12) .wu)).setPC (s.pc+4)
theorem b3754_steps (s : MachineState) (p : s.pc=0x3754#64) (valid : accessValid (s.getReg .x22+signExtend12 3888#12) 4=true) :
    Steps signImage s 1 1 (b3754 s) := by
  have hf : fetch signImage s=some (.base (.LWU .x10 .x22 3888#12)) := (CodeAt.fetch b3754At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x10 .x22 3888#12))=some (.load .wu .x10 .x22 (signExtend12 3888#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b3758Words : List (BitVec 32) := [0x00259e13#32,0x01de07b3#32,0x00c00593#32,0x02b50533#32,0x00ffa597#32,0xf1e58593#32,0x01f585b3#32,0x00a58533#32]
theorem b3758At : CodeAt signImage 0x3758#64 b3758Words :=
  Code.codeAt 2518 b3758Words (by decide) (by decide +kernel)
shrincs_block b3758Sym := symRun {noAlias:=true} b3758Words 0x3758#64 9
abbrev b3758 (s : MachineState) := b3758Sym.res.toState s
theorem b3758_steps (s : MachineState) (p : s.pc=0x3758#64) (valid : b3758Sym.res.obligs s) :
    Steps signImage s 8 11 (b3758 s) :=
  symRun_sound b3758Sym b3758At s p valid

def b3778Words : List (BitVec 32) := [0x00054303#32]
theorem b3778At : CodeAt signImage 0x3778#64 b3778Words :=
  Code.codeAt 2526 b3778Words (by decide) (by decide +kernel)
def b3778 (s : MachineState) := (s.setReg .x6 (LoadKind.read s (s.getReg .x10+signExtend12 0#12) .bu)).setPC (s.pc+4)
theorem b3778_steps (s : MachineState) (p : s.pc=0x3778#64) (valid : accessValid (s.getReg .x10+signExtend12 0#12) 1=true) :
    Steps signImage s 1 1 (b3778 s) := by
  have hf : fetch signImage s=some (.base (.LBU .x6 .x10 0#12)) := (CodeAt.fetch b3778At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LBU .x6 .x10 0#12))=some (.load .bu .x6 .x10 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b377cWords : List (BitVec 32) := [0x008f9513#32,0x02061593#32,0x0145d593#32,0x00231813#32,0x00680333#32]
theorem b377cAt : CodeAt signImage 0x377c#64 b377cWords :=
  Code.codeAt 2527 b377cWords (by decide) (by decide +kernel)
shrincs_block b377cSym := symRun {noAlias:=true} b377cWords 0x377c#64 6
abbrev b377c (s : MachineState) := b377cSym.res.toState s
theorem b377c_steps (s : MachineState) (p : s.pc=0x377c#64) (valid : b377cSym.res.obligs s) :
    Steps signImage s 5 5 (b377c s) :=
  symRun_sound b377cSym b377cAt s p valid

def b3790Words : List (BitVec 32) := [0x00c7a803#32]
theorem b3790At : CodeAt signImage 0x3790#64 b3790Words :=
  Code.codeAt 2532 b3790Words (by decide) (by decide +kernel)
def b3790 (s : MachineState) := (s.setReg .x16 (LoadKind.read s (s.getReg .x15+signExtend12 12#12) .w)).setPC (s.pc+4)
theorem b3790_steps (s : MachineState) (p : s.pc=0x3790#64) (valid : accessValid (s.getReg .x15+signExtend12 12#12) 4=true) :
    Steps signImage s 1 1 (b3790 s) := by
  have hf : fetch signImage s=some (.base (.LW .x16 .x15 12#12)) := (CodeAt.fetch b3790At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LW .x16 .x15 12#12))=some (.load .w .x16 .x15 (signExtend12 12#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b3794Words : List (BitVec 32) := [0x00ffa897#32,0xed488293#32,0x01fe0e33#32,0x09ce8e9b#32,0x04c13c23#32,0x00c81e63#32]
theorem b3794At : CodeAt signImage 0x3794#64 b3794Words :=
  Code.codeAt 2533 b3794Words (by decide) (by decide +kernel)
shrincs_block b3794Sym := symRun {noAlias:=true} b3794Words 0x3794#64 7
abbrev b3794 (s : MachineState) := b3794Sym.res.toState s
theorem b3794_steps (s : MachineState) (p : s.pc=0x3794#64) (valid : b3794Sym.res.obligs s) :
    Steps signImage s 6 6 (b3794 s) :=
  symRun_sound b3794Sym b3794At s p valid

def b37acWords : List (BitVec 32) := [0x06c7e603#32]
theorem b37acAt : CodeAt signImage 0x37ac#64 b37acWords :=
  Code.codeAt 2539 b37acWords (by decide) (by decide +kernel)
def b37ac (s : MachineState) := (s.setReg .x12 (LoadKind.read s (s.getReg .x15+signExtend12 108#12) .wu)).setPC (s.pc+4)
theorem b37ac_steps (s : MachineState) (p : s.pc=0x37ac#64) (valid : accessValid (s.getReg .x15+signExtend12 108#12) 4=true) :
    Steps signImage s 1 1 (b37ac s) := by
  have hf : fetch signImage s=some (.base (.LWU .x12 .x15 108#12)) := (CodeAt.fetch b37acAt s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x12 .x15 108#12))=some (.load .wu .x12 .x15 (signExtend12 108#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b37b0Words : List (BitVec 32) := [0x01800813#32,0x03060633#32,0x00190837#32,0x01060633#32,0x0080006f#32]
theorem b37b0At : CodeAt signImage 0x37b0#64 b37b0Words :=
  Code.codeAt 2540 b37b0Words (by decide) (by decide +kernel)
shrincs_block b37b0Sym := symRun {noAlias:=true} b37b0Words 0x37b0#64 6
abbrev b37b0 (s : MachineState) := b37b0Sym.res.toState s
theorem b37b0_steps (s : MachineState) (p : s.pc=0x37b0#64) (valid : b37b0Sym.res.obligs s) :
    Steps signImage s 5 8 (b37b0 s) :=
  symRun_sound b37b0Sym b37b0At s p valid

def b37c4Words : List (BitVec 32) := [0x00000613#32]
theorem b37c4At : CodeAt signImage 0x37c4#64 b37c4Words :=
  Code.codeAt 2545 b37c4Words (by decide) (by decide +kernel)
shrincs_block b37c4Sym := symRun {noAlias:=true} b37c4Words 0x37c4#64 2
abbrev b37c4 (s : MachineState) := b37c4Sym.res.toState s
theorem b37c4_steps (s : MachineState) (p : s.pc=0x37c4#64) (valid : b37c4Sym.res.obligs s) :
    Steps signImage s 1 1 (b37c4 s) :=
  symRun_sound b37c4Sym b37c4At s p valid
#print axioms b3740_steps
end ShrincsGolfCandidate.Caps2833.Forest.TreeBlocks.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.TreeBlocks.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b37c8Words : List (BitVec 32) := [0x0013b813#32,0x00400393#32]
theorem b37c8At : CodeAt signImage 0x37c8#64 b37c8Words :=
  Code.codeAt 2546 b37c8Words (by decide) (by decide +kernel)
shrincs_block b37c8Sym := symRun {noAlias:=true} b37c8Words 0x37c8#64 3
abbrev b37c8 (s : MachineState) := b37c8Sym.res.toState s
theorem b37c8_steps (s : MachineState) (p : s.pc=0x37c8#64) (valid : b37c8Sym.res.obligs s) :
    Steps signImage s 2 2 (b37c8 s) :=
  symRun_sound b37c8Sym b37c8At s p valid

def b37d0Words : List (BitVec 32) := [0x03c7a883#32]
theorem b37d0At : CodeAt signImage 0x37d0#64 b37d0Words :=
  Code.codeAt 2548 b37d0Words (by decide) (by decide +kernel)
def b37d0 (s : MachineState) := (s.setReg .x17 (LoadKind.read s (s.getReg .x15+signExtend12 60#12) .w)).setPC (s.pc+4)
theorem b37d0_steps (s : MachineState) (p : s.pc=0x37d0#64) (valid : accessValid (s.getReg .x15+signExtend12 60#12) 4=true) :
    Steps signImage s 1 1 (b37d0 s) := by
  have hf : fetch signImage s=some (.base (.LW .x17 .x15 60#12)) := (CodeAt.fetch b37d0At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LW .x17 .x15 60#12))=some (.load .w .x17 .x15 (signExtend12 60#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b37d4Words : List (BitVec 32) := [0x00a58a33#32,0x00628333#32,0x01de02b3#32,0xfff00f13#32,0x00ff5a93#32,0x000057b7#32,0x6b178b9b#32,0x2c068263#32]
theorem b37d4At : CodeAt signImage 0x37d4#64 b37d4Words :=
  Code.codeAt 2549 b37d4Words (by decide) (by decide +kernel)
shrincs_block b37d4Sym := symRun {noAlias:=true} b37d4Words 0x37d4#64 9
abbrev b37d4 (s : MachineState) := b37d4Sym.res.toState s
theorem b37d4_steps (s : MachineState) (p : s.pc=0x37d4#64) (valid : b37d4Sym.res.obligs s) :
    Steps signImage s 8 8 (b37d4 s) :=
  symRun_sound b37d4Sym b37d4At s p valid
#print axioms b37c8_steps
end ShrincsGolfCandidate.Caps2833.Forest.TreeBlocks.Block
end
