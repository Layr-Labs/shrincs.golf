import ShrincsGolfCandidate.Caps2833.Signer.Code
import ShrincsGolfCandidate.F5_2871.Machine.RvTactic
import ShrincsGolfCandidate.Caps2833.Signer.LimbDivision

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Block
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b18d4Words : List (BitVec 32) := [0xe7010113#32,0x18113423#32,0x18813023#32,0x16913c23#32,0x17213823#32,0x17313423#32,0x17413023#32,0x15513c23#32,0x15613823#32,0x15713423#32,0x15813023#32,0x13913c23#32]
theorem b18d4At : CodeAt signImage 0x18d4#64 b18d4Words :=
  Code.codeAt 565 b18d4Words (by decide) (by decide +kernel)
shrincs_block b18d4Sym := symRun {noAlias:=true} b18d4Words 0x18d4#64 13
abbrev b18d4 (s : MachineState) := b18d4Sym.res.toState s
theorem b18d4_steps (s : MachineState) (p : s.pc=0x18d4#64) (valid : b18d4Sym.res.obligs s) :
    Steps signImage s 12 12 (b18d4 s) :=
  symRun_sound b18d4Sym b18d4At s p valid

def b1904Words : List (BitVec 32) := [0x13a13823#32,0x13b13423#32,0x00001537#32,0x08053583#32,0x0cb13023#32,0x0805051b#32,0x00853583#32,0x0ab13c23#32,0x01053583#32,0x0ab13823#32,0x01853583#32,0x0ab13423#32]
theorem b1904At : CodeAt signImage 0x1904#64 b1904Words :=
  Code.codeAt 577 b1904Words (by decide) (by decide +kernel)
shrincs_block b1904Sym := symRun {noAlias:=true} b1904Words 0x1904#64 13
abbrev b1904 (s : MachineState) := b1904Sym.res.toState s
theorem b1904_steps (s : MachineState) (p : s.pc=0x1904#64) (valid : b1904Sym.res.obligs s) :
    Steps signImage s 12 12 (b1904 s) :=
  symRun_sound b1904Sym b1904At s p valid

def b1934Words : List (BitVec 32) := [0x08053503#32,0x00000993#32,0x00000a13#32,0x00000793#32,0xfff00593#32,0x0205de93#32,0x01f55593#32,0x01f5b593#32,0x0015c713#32,0x02558813#32,0xfff58613#32,0xfe100693#32]
theorem b1934At : CodeAt signImage 0x1934#64 b1934Words :=
  Code.codeAt 589 b1934Words (by decide) (by decide +kernel)
shrincs_block b1934Sym := symRun {noAlias:=true} b1934Words 0x1934#64 13
abbrev b1934 (s : MachineState) := b1934Sym.res.toState s
theorem b1934_steps (s : MachineState) (p : s.pc=0x1934#64) (valid : b1934Sym.res.obligs s) :
    Steps signImage s 12 12 (b1934 s) :=
  symRun_sound b1934Sym b1934At s p valid

def b1964Words : List (BitVec 32) := [0x01e69693#32,0x00d67633#32,0x00c506b3#32,0x00271513#32,0x00a13c23#32,0x02400913#32,0xfff5c513#32,0x04a13423#32,0x04e13823#32,0x00471713#32,0x00ffb517#32,0xc0850513#32]
theorem b1964At : CodeAt signImage 0x1964#64 b1964Words :=
  Code.codeAt 601 b1964Words (by decide) (by decide +kernel)
shrincs_block b1964Sym := symRun {noAlias:=true} b1964Words 0x1964#64 13
abbrev b1964 (s : MachineState) := b1964Sym.res.toState s
theorem b1964_steps (s : MachineState) (p : s.pc=0x1964#64) (valid : b1964Sym.res.obligs s) :
    Steps signImage s 12 12 (b1964 s) :=
  symRun_sound b1964Sym b1964At s p valid

def b1994Words : List (BitVec 32) := [0x00e50533#32,0x04a13023#32,0x00ffb517#32,0xb7850513#32,0x00e50533#32,0x02a13c23#32,0x01800d13#32,0x00012b37#32,0x810b041b#32,0x00ffb517#32,0xbfc50513#32,0x00e50533#32]
theorem b1994At : CodeAt signImage 0x1994#64 b1994Words :=
  Code.codeAt 613 b1994Words (by decide) (by decide +kernel)
shrincs_block b1994Sym := symRun {noAlias:=true} b1994Words 0x1994#64 13
abbrev b1994 (s : MachineState) := b1994Sym.res.toState s
theorem b1994_steps (s : MachineState) (p : s.pc=0x1994#64) (valid : b1994Sym.res.obligs s) :
    Steps signImage s 12 12 (b1994 s) :=
  symRun_sound b1994Sym b1994At s p valid

def b19c4Words : List (BitVec 32) := [0x02a13823#32,0xba0b051b#32,0x02a13423#32,0x00ffb517#32,0xc0850513#32,0x00a13823#32,0x00ffb517#32,0xb9850513#32,0x00e13023#32,0x00e50533#32,0x02a13023#32,0x00009537#32]
theorem b19c4At : CodeAt signImage 0x19c4#64 b19c4Words :=
  Code.codeAt 625 b19c4Words (by decide) (by decide +kernel)
shrincs_block b19c4Sym := symRun {noAlias:=true} b19c4Words 0x19c4#64 13
abbrev b19c4 (s : MachineState) := b19c4Sym.res.toState s
theorem b19c4_steps (s : MachineState) (p : s.pc=0x19c4#64) (valid : b19c4Sym.res.obligs s) :
    Steps signImage s 12 12 (b19c4 s) :=
  symRun_sound b19c4Sym b19c4At s p valid

def b19f4Words : List (BitVec 32) := [0xcef50c1b#32,0x00005537#32,0x6b150c9b#32,0x05d13c23#32,0x0540006f#32]
theorem b19f4At : CodeAt signImage 0x19f4#64 b19f4Words :=
  Code.codeAt 637 b19f4Words (by decide) (by decide +kernel)
shrincs_block b19f4Sym := symRun {noAlias:=true} b19f4Words 0x19f4#64 6
abbrev b19f4 (s : MachineState) := b19f4Sym.res.toState s
theorem b19f4_steps (s : MachineState) (p : s.pc=0x19f4#64) (valid : b19f4Sym.res.obligs s) :
    Steps signImage s 5 5 (b19f4 s) :=
  symRun_sound b19f4Sym b19f4At s p valid

def b1a08Words : List (BitVec 32) := [0x020d9d93#32,0x020dd513#32,0x003a1593#32,0x016585b3#32,0xbea5b023#32,0x08813503#32,0x09013583#32,0x09813603#32,0x0a013683#32,0x0ca13023#32,0x0ab13c23#32,0x0ac13823#32]
theorem b1a08At : CodeAt signImage 0x1a08#64 b1a08Words :=
  Code.codeAt 642 b1a08Words (by decide) (by decide +kernel)
shrincs_block b1a08Sym := symRun {noAlias:=true} b1a08Words 0x1a08#64 13
abbrev b1a08 (s : MachineState) := b1a08Sym.res.toState s
theorem b1a08_steps (s : MachineState) (p : s.pc=0x1a08#64) (valid : b1a08Sym.res.obligs s) :
    Steps signImage s 12 12 (b1a08 s) :=
  symRun_sound b1a08Sym b1a08At s p valid

def b1a38Words : List (BitVec 32) := [0x0ad13423#32,0x001a0a13#32,0x10090913#32,0xfff98993#32,0x06813803#32,0x06013683#32,0x00400513#32,0x3aaa0e63#32]
theorem b1a38At : CodeAt signImage 0x1a38#64 b1a38Words :=
  Code.codeAt 654 b1a38Words (by decide) (by decide +kernel)
shrincs_block b1a38Sym := symRun {noAlias:=true} b1a38Words 0x1a38#64 9
abbrev b1a38 (s : MachineState) := b1a38Sym.res.toState s
theorem b1a38_steps (s : MachineState) (p : s.pc=0x1a38#64) (valid : b1a38Sym.res.obligs s) :
    Steps signImage s 8 8 (b1a38 s) :=
  symRun_sound b1a38Sym b1a38At s p valid

def b1a58Words : List (BitVec 32) := [0x07213c23#32,0x08f13023#32,0x002a1a93#32,0x04013503#32,0x01550533#32]
theorem b1a58At : CodeAt signImage 0x1a58#64 b1a58Words :=
  Code.codeAt 662 b1a58Words (by decide) (by decide +kernel)
shrincs_block b1a58Sym := symRun {noAlias:=true} b1a58Words 0x1a58#64 6
abbrev b1a58 (s : MachineState) := b1a58Sym.res.toState s
theorem b1a58_steps (s : MachineState) (p : s.pc=0x1a58#64) (valid : b1a58Sym.res.obligs s) :
    Steps signImage s 5 5 (b1a58 s) :=
  symRun_sound b1a58Sym b1a58At s p valid
#print axioms b18d4_steps
end ShrincsGolfCandidate.Caps2833.Signer.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Block
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b1a6cWords : List (BitVec 32) := [0x00056583#32]
theorem b1a6cAt : CodeAt signImage 0x1a6c#64 b1a6cWords :=
  Code.codeAt 667 b1a6cWords (by decide) (by decide +kernel)
def b1a6c (s : MachineState) := (s.setReg .x11 (LoadKind.read s (s.getReg .x10+signExtend12 0#12) .wu)).setPC (s.pc+4)
theorem b1a6c_steps (s : MachineState) (p : s.pc=0x1a6c#64) (valid : accessValid (s.getReg .x10+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b1a6c s) := by
  have hf : fetch signImage s=some (.base (.LWU .x11 .x10 0#12)) := (CodeAt.fetch b1a6cAt s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x11 .x10 0#12))=some (.load .wu .x11 .x10 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b1a70Words : List (BitVec 32) := [0xfff00513#32,0x00b5153b#32,0xfff54513#32,0x00d57533#32,0x00b6d6b3#32,0x06b13823#32,0x40b8083b#32,0x00183593#32,0x07013423#32,0x00100613#32,0x01061633#32,0x06d13023#32]
theorem b1a70At : CodeAt signImage 0x1a70#64 b1a70Words :=
  Code.codeAt 668 b1a70Words (by decide) (by decide +kernel)
shrincs_block b1a70Sym := symRun {noAlias:=true} b1a70Words 0x1a70#64 13
abbrev b1a70 (s : MachineState) := b1a70Sym.res.toState s
theorem b1a70_steps (s : MachineState) (p : s.pc=0x1a70#64) (valid : b1a70Sym.res.obligs s) :
    Steps signImage s 12 12 (b1a70 s) :=
  symRun_sound b1a70Sym b1a70At s p valid

def b1aa0Words : List (BitVec 32) := [0x00d60633#32,0xfff58593#32,0x00c5f4b3#32,0xffda0593#32,0x0015b593#32,0x04813603#32,0x00b675b3#32,0x40b005bb#32,0x03e5f593#32,0x00b5093b#32,0x000a061b#32,0x08810513#32]
theorem b1aa0At : CodeAt signImage 0x1aa0#64 b1aa0Words :=
  Code.codeAt 680 b1aa0Words (by decide) (by decide +kernel)
shrincs_block b1aa0Sym := symRun {noAlias:=true} b1aa0Words 0x1aa0#64 13
abbrev b1aa0 (s : MachineState) := b1aa0Sym.res.toState s
theorem b1aa0_steps (s : MachineState) (p : s.pc=0x1aa0#64) (valid : b1aa0Sym.res.obligs s) :
    Steps signImage s 12 12 (b1aa0 s) :=
  symRun_sound b1aa0Sym b1aa0At s p valid

def b1ad0Words : List (BitVec 32) := [0x05013583#32,0x00048693#32,0x00090713#32,0xfffff097#32,0x6b8080e7#32]
theorem b1ad0At : CodeAt signImage 0x1ad0#64 b1ad0Words :=
  Code.codeAt 692 b1ad0Words (by decide) (by decide +kernel)
shrincs_block b1ad0Sym := symRun {noAlias:=true} b1ad0Words 0x1ad0#64 6
abbrev b1ad0 (s : MachineState) := b1ad0Sym.res.toState s
theorem b1ad0_steps (s : MachineState) (p : s.pc=0x1ad0#64) (valid : b1ad0Sym.res.obligs s) :
    Steps signImage s 5 5 (b1ad0 s) :=
  symRun_sound b1ad0Sym b1ad0At s p valid

def b1ae4Words : List (BitVec 32) := [0x05813e83#32,0x03813503#32,0x01550533#32]
theorem b1ae4At : CodeAt signImage 0x1ae4#64 b1ae4Words :=
  Code.codeAt 697 b1ae4Words (by decide) (by decide +kernel)
shrincs_block b1ae4Sym := symRun {noAlias:=true} b1ae4Words 0x1ae4#64 4
abbrev b1ae4 (s : MachineState) := b1ae4Sym.res.toState s
theorem b1ae4_steps (s : MachineState) (p : s.pc=0x1ae4#64) (valid : b1ae4Sym.res.obligs s) :
    Steps signImage s 3 3 (b1ae4 s) :=
  symRun_sound b1ae4Sym b1ae4At s p valid

def b1af0Words : List (BitVec 32) := [0x00056b83#32]
theorem b1af0At : CodeAt signImage 0x1af0#64 b1af0Words :=
  Code.codeAt 700 b1af0Words (by decide) (by decide +kernel)
def b1af0 (s : MachineState) := (s.setReg .x23 (LoadKind.read s (s.getReg .x10+signExtend12 0#12) .wu)).setPC (s.pc+4)
theorem b1af0_steps (s : MachineState) (p : s.pc=0x1af0#64) (valid : accessValid (s.getReg .x10+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b1af0 s) := by
  have hf : fetch signImage s=some (.base (.LWU .x23 .x10 0#12)) := (CodeAt.fetch b1af0At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x23 .x10 0#12))=some (.load .wu .x23 .x10 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b1af4Words : List (BitVec 32) := [0x03ab8533#32,0x008505b3#32,0x0005b503#32,0x0105b603#32,0x0085b683#32,0x03013583#32,0x015585b3#32]
theorem b1af4At : CodeAt signImage 0x1af4#64 b1af4Words :=
  Code.codeAt 701 b1af4Words (by decide) (by decide +kernel)
shrincs_block b1af4Sym := symRun {noAlias:=true} b1af4Words 0x1af4#64 8
abbrev b1af4 (s : MachineState) := b1af4Sym.res.toState s
theorem b1af4_steps (s : MachineState) (p : s.pc=0x1af4#64) (valid : b1af4Sym.res.obligs s) :
    Steps signImage s 7 10 (b1af4 s) :=
  symRun_sound b1af4Sym b1af4At s p valid

def b1b10Words : List (BitVec 32) := [0x0005e583#32]
theorem b1b10At : CodeAt signImage 0x1b10#64 b1b10Words :=
  Code.codeAt 708 b1b10Words (by decide) (by decide +kernel)
def b1b10 (s : MachineState) := (s.setReg .x11 (LoadKind.read s (s.getReg .x11+signExtend12 0#12) .wu)).setPC (s.pc+4)
theorem b1b10_steps (s : MachineState) (p : s.pc=0x1b10#64) (valid : accessValid (s.getReg .x11+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b1b10 s) := by
  have hf : fetch signImage s=some (.base (.LWU .x11 .x11 0#12)) := (CodeAt.fetch b1b10At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x11 .x11 0#12))=some (.load .wu .x11 .x11 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b1b14Words : List (BitVec 32) := [0x03061613#32,0x00d66633#32,0x02065613#32,0x02b6573b#32,0x02b707b3#32,0x40f6063b#32,0x02061613#32,0x01d6f7b3#32,0x00f66633#32,0x02b65633#32,0x02b607b3#32,0x40f686bb#32]
theorem b1b14At : CodeAt signImage 0x1b14#64 b1b14Words :=
  Code.codeAt 709 b1b14Words (by decide) (by decide +kernel)
shrincs_block b1b14Sym := symRun {noAlias:=true} b1b14Words 0x1b14#64 13
abbrev b1b14 (s : MachineState) := b1b14Sym.res.toState s
theorem b1b14_steps (s : MachineState) (p : s.pc=0x1b14#64) (valid : b1b14Sym.res.obligs s) :
    Steps signImage s 12 24 (b1b14 s) :=
  symRun_sound b1b14Sym b1b14At s p valid

def b1b44Words : List (BitVec 32) := [0x02071713#32,0x01d67633#32,0x00c76733#32,0x02069693#32,0x02055613#32,0x00c6e6b3#32,0x02b6d6b3#32,0x02b687b3#32,0x40f6063b#32,0x02061613#32,0x01d577b3#32,0x00f66633#32]
theorem b1b44At : CodeAt signImage 0x1b44#64 b1b44Words :=
  Code.codeAt 721 b1b44Words (by decide) (by decide +kernel)
shrincs_block b1b44Sym := symRun {noAlias:=true} b1b44Words 0x1b44#64 13
abbrev b1b44 (s : MachineState) := b1b44Sym.res.toState s
theorem b1b44_steps (s : MachineState) (p : s.pc=0x1b44#64) (valid : b1b44Sym.res.obligs s) :
    Steps signImage s 12 18 (b1b44 s) :=
  symRun_sound b1b44Sym b1b44At s p valid
#print axioms b1a6c_steps
end ShrincsGolfCandidate.Caps2833.Signer.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Block
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b1b74Words : List (BitVec 32) := [0x02b65633#32,0x02069693#32,0x01d677b3#32,0x00f6e6b3#32,0x004a1793#32,0x02813803#32,0x010787b3#32,0x00e7b423#32,0x00d7b023#32,0x02013683#32,0x015686b3#32]
theorem b1b74At : CodeAt signImage 0x1b74#64 b1b74Words :=
  Code.codeAt 733 b1b74Words (by decide) (by decide +kernel)
shrincs_block b1b74Sym := symRun {noAlias:=true} b1b74Words 0x1b74#64 12
abbrev b1b74 (s : MachineState) := b1b74Sym.res.toState s
theorem b1b74_steps (s : MachineState) (p : s.pc=0x1b74#64) (valid : b1b74Sym.res.obligs s) :
    Steps signImage s 11 14 (b1b74 s) :=
  symRun_sound b1b74Sym b1b74At s p valid

def b1ba0Words : List (BitVec 32) := [0x0006af83#32]
theorem b1ba0At : CodeAt signImage 0x1ba0#64 b1ba0Words :=
  Code.codeAt 744 b1ba0Words (by decide) (by decide +kernel)
def b1ba0 (s : MachineState) := (s.setReg .x31 (LoadKind.read s (s.getReg .x13+signExtend12 0#12) .w)).setPC (s.pc+4)
theorem b1ba0_steps (s : MachineState) (p : s.pc=0x1ba0#64) (valid : accessValid (s.getReg .x13+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b1ba0 s) := by
  have hf : fetch signImage s=some (.base (.LW .x31 .x13 0#12)) := (CodeAt.fetch b1ba0At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LW .x31 .x13 0#12))=some (.load .w .x31 .x13 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b1ba4Words : List (BitVec 32) := [0x0b700693#32,0x02df80bb#32,0x00000d93#32,0x120f8263#32]
theorem b1ba4At : CodeAt signImage 0x1ba4#64 b1ba4Words :=
  Code.codeAt 745 b1ba4Words (by decide) (by decide +kernel)
shrincs_block b1ba4Sym := symRun {noAlias:=true} b1ba4Words 0x1ba4#64 5
abbrev b1ba4 (s : MachineState) := b1ba4Sym.res.toState s
theorem b1ba4_steps (s : MachineState) (p : s.pc=0x1ba4#64) (valid : b1ba4Sym.res.obligs s) :
    Steps signImage s 4 7 (b1ba4 s) :=
  symRun_sound b1ba4Sym b1ba4At s p valid

def b1bb4Words : List (BitVec 32) := [0x02b605b3#32,0x01813603#32,0x00ca66b3#32,0x00469613#32,0x01013703#32,0x00c70633#32,0x00863703#32,0x00063783#32,0x40b50533#32,0x01d57533#32,0x02a705b3#32,0x02a7b633#32]
theorem b1bb4At : CodeAt signImage 0x1bb4#64 b1bb4Words :=
  Code.codeAt 749 b1bb4Words (by decide) (by decide +kernel)
shrincs_block b1bb4Sym := symRun {noAlias:=true} b1bb4Words 0x1bb4#64 13
abbrev b1bb4 (s : MachineState) := b1bb4Sym.res.toState s
theorem b1bb4_steps (s : MachineState) (p : s.pc=0x1bb4#64) (valid : b1bb4Sym.res.obligs s) :
    Steps signImage s 12 21 (b1bb4 s) :=
  symRun_sound b1bb4Sym b1bb4At s p valid

def b1be4Words : List (BitVec 32) := [0x00b605b3#32,0x02a78533#32,0xfff5c813#32,0xfff54893#32,0x02091913#32,0x01495e13#32,0x0010b513#32,0x00a0833b#32,0x02031513#32,0x02055393#32,0x07813903#32,0x01c90e33#32]
theorem b1be4At : CodeAt signImage 0x1be4#64 b1be4Words :=
  Code.codeAt 761 b1be4Words (by decide) (by decide +kernel)
shrincs_block b1be4Sym := symRun {noAlias:=true} b1be4Words 0x1be4#64 13
abbrev b1be4 (s : MachineState) := b1be4Sym.res.toState s
theorem b1be4_steps (s : MachineState) (p : s.pc=0x1be4#64) (valid : b1be4Sym.res.obligs s) :
    Steps signImage s 12 15 (b1be4 s) :=
  symRun_sound b1be4Sym b1be4At s p valid

def b1c14Words : List (BitVec 32) := [0x01000f37#32]
theorem b1c14At : CodeAt signImage 0x1c14#64 b1c14Words :=
  Code.codeAt 773 b1c14Words (by decide) (by decide +kernel)
shrincs_block b1c14Sym := symRun {noAlias:=true} b1c14Words 0x1c14#64 2
abbrev b1c14 (s : MachineState) := b1c14Sym.res.toState s
theorem b1c14_steps (s : MachineState) (p : s.pc=0x1c14#64) (valid : b1c14Sym.res.obligs s) :
    Steps signImage s 1 1 (b1c14 s) :=
  symRun_sound b1c14Sym b1c14At s p valid

def b1c18Words : List (BitVec 32) := [0x0c013503#32,0x0b813583#32,0x0b013603#32,0x0a813283#32,0x0fc13423#32,0x0e913823#32,0x0ea13c23#32,0x10b13023#32,0x10c13423#32,0x10513823#32,0x10013c23#32,0x12013023#32]
theorem b1c18At : CodeAt signImage 0x1c18#64 b1c18Words :=
  Code.codeAt 774 b1c18Words (by decide) (by decide +kernel)
shrincs_block b1c18Sym := symRun {noAlias:=true} b1c18Words 0x1c18#64 13
abbrev b1c18 (s : MachineState) := b1c18Sym.res.toState s
theorem b1c18_steps (s : MachineState) (p : s.pc=0x1c18#64) (valid : b1c18Sym.res.obligs s) :
    Steps signImage s 12 12 (b1c18 s) :=
  symRun_sound b1c18Sym b1c18At s p valid

def b1c48Words : List (BitVec 32) := [0x0e810513#32,0x04000593#32,0x0c810613#32,0x00000293#32]
theorem b1c48At : CodeAt signImage 0x1c48#64 b1c48Words :=
  Code.codeAt 786 b1c48Words (by decide) (by decide +kernel)
shrincs_block b1c48Sym := symRun {noAlias:=true} b1c48Words 0x1c48#64 5
abbrev b1c48 (s : MachineState) := b1c48Sym.res.toState s
theorem b1c48_steps (s : MachineState) (p : s.pc=0x1c48#64) (valid : b1c48Sym.res.obligs s) :
    Steps signImage s 4 4 (b1c48 s) :=
  symRun_sound b1c48Sym b1c48At s p valid

def b1c58Words : List (BitVec 32) := [0x00000073#32]
theorem b1c58At : CodeAt signImage 0x1c58#64 b1c58Words :=
  Code.codeAt 790 b1c58Words (by decide) (by decide +kernel)
theorem b1c58_fetch (s : MachineState) (p : s.pc=0x1c58#64) :
    fetch signImage s=some (.base .ECALL) := (CodeAt.fetch b1c58At s p).trans rfl

def b1c5cWords : List (BitVec 32) := [0x0d013503#32,0x0c813603#32,0x0d813583#32,0x0e013283#32,0x01051513#32,0x01055513#32,0x0385f5b3#32,0x0382f2b3#32,0x039282b3#32,0x00b285b3#32,0x0385f5b3#32,0x03059593#32]
theorem b1c5cAt : CodeAt signImage 0x1c5c#64 b1c5cWords :=
  Code.codeAt 791 b1c5cWords (by decide) (by decide +kernel)
shrincs_block b1c5cSym := symRun {noAlias:=true} b1c5cWords 0x1c5c#64 13
abbrev b1c5c (s : MachineState) := b1c5cSym.res.toState s
theorem b1c5c_steps (s : MachineState) (p : s.pc=0x1c5c#64) (valid : b1c5cSym.res.obligs s) :
    Steps signImage s 12 24 (b1c5c s) :=
  symRun_sound b1c5cSym b1c5cAt s p valid
#print axioms b1b74_steps
end ShrincsGolfCandidate.Caps2833.Signer.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Block
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b1c8cWords : List (BitVec 32) := [0x00a5e533#32,0x011605b3#32,0x00c5b633#32,0x00c80633#32,0x00a60633#32]
theorem b1c8cAt : CodeAt signImage 0x1c8c#64 b1c8cWords :=
  Code.codeAt 803 b1c8cWords (by decide) (by decide +kernel)
shrincs_block b1c8cSym := symRun {noAlias:=true} b1c8cWords 0x1c8c#64 6
abbrev b1c8c (s : MachineState) := b1c8cSym.res.toState s
theorem b1c8c_steps (s : MachineState) (p : s.pc=0x1c8c#64) (valid : b1c8cSym.res.obligs s) :
    Steps signImage s 5 5 (b1c8c s) :=
  symRun_sound b1c8cSym b1c8cAt s p valid

def b1ca0Words : List (BitVec 32) := [0x00e60863#32]
theorem b1ca0At : CodeAt signImage 0x1ca0#64 b1ca0Words :=
  Code.codeAt 808 b1ca0Words (by decide) (by decide +kernel)
shrincs_block b1ca0Sym := symRun {noAlias:=true} b1ca0Words 0x1ca0#64 2
abbrev b1ca0 (s : MachineState) := b1ca0Sym.res.toState s
theorem b1ca0_steps (s : MachineState) (p : s.pc=0x1ca0#64) (valid : b1ca0Sym.res.obligs s) :
    Steps signImage s 1 1 (b1ca0 s) :=
  symRun_sound b1ca0Sym b1ca0At s p valid

def b1ca4Words : List (BitVec 32) := [0x00e63533#32,0x00050863#32]
theorem b1ca4At : CodeAt signImage 0x1ca4#64 b1ca4Words :=
  Code.codeAt 809 b1ca4Words (by decide) (by decide +kernel)
shrincs_block b1ca4Sym := symRun {noAlias:=true} b1ca4Words 0x1ca4#64 3
abbrev b1ca4 (s : MachineState) := b1ca4Sym.res.toState s
theorem b1ca4_steps (s : MachineState) (p : s.pc=0x1ca4#64) (valid : b1ca4Sym.res.obligs s) :
    Steps signImage s 2 2 (b1ca4 s) :=
  symRun_sound b1ca4Sym b1ca4At s p valid

def b1cacWords : List (BitVec 32) := [0x03c0006f#32]
theorem b1cacAt : CodeAt signImage 0x1cac#64 b1cacWords :=
  Code.codeAt 811 b1cacWords (by decide) (by decide +kernel)
shrincs_block b1cacSym := symRun {noAlias:=true} b1cacWords 0x1cac#64 2
abbrev b1cac (s : MachineState) := b1cacSym.res.toState s
theorem b1cac_steps (s : MachineState) (p : s.pc=0x1cac#64) (valid : b1cacSym.res.obligs s) :
    Steps signImage s 1 1 (b1cac s) :=
  symRun_sound b1cacSym b1cacAt s p valid

def b1cb0Words : List (BitVec 32) := [0x00f5b533#32,0x02051a63#32]
theorem b1cb0At : CodeAt signImage 0x1cb0#64 b1cb0Words :=
  Code.codeAt 812 b1cb0Words (by decide) (by decide +kernel)
shrincs_block b1cb0Sym := symRun {noAlias:=true} b1cb0Words 0x1cb0#64 3
abbrev b1cb0 (s : MachineState) := b1cb0Sym.res.toState s
theorem b1cb0_steps (s : MachineState) (p : s.pc=0x1cb0#64) (valid : b1cb0Sym.res.obligs s) :
    Steps signImage s 2 2 (b1cb0 s) :=
  symRun_sound b1cb0Sym b1cb0At s p valid

def b1cb8Words : List (BitVec 32) := [0x001d8d9b#32,0xfff38393#32,0x01ee0e33#32,0xf4039ae3#32]
theorem b1cb8At : CodeAt signImage 0x1cb8#64 b1cb8Words :=
  Code.codeAt 814 b1cb8Words (by decide) (by decide +kernel)
shrincs_block b1cb8Sym := symRun {noAlias:=true} b1cb8Words 0x1cb8#64 5
abbrev b1cb8 (s : MachineState) := b1cb8Sym.res.toState s
theorem b1cb8_steps (s : MachineState) (p : s.pc=0x1cb8#64) (valid : b1cb8Sym.res.obligs s) :
    Steps signImage s 4 4 (b1cb8 s) :=
  symRun_sound b1cb8Sym b1cb8At s p valid

def b1cc8Words : List (BitVec 32) := [0x00030d93#32,0x08013783#32,0x00c0006f#32]
theorem b1cc8At : CodeAt signImage 0x1cc8#64 b1cc8Words :=
  Code.codeAt 818 b1cc8Words (by decide) (by decide +kernel)
shrincs_block b1cc8Sym := symRun {noAlias:=true} b1cc8Words 0x1cc8#64 4
abbrev b1cc8 (s : MachineState) := b1cc8Sym.res.toState s
theorem b1cc8_steps (s : MachineState) (p : s.pc=0x1cc8#64) (valid : b1cc8Sym.res.obligs s) :
    Steps signImage s 3 3 (b1cc8 s) :=
  symRun_sound b1cc8Sym b1cc8At s p valid

def b1cd4Words : List (BitVec 32) := [0x08013783#32,0x07813903#32]
theorem b1cd4At : CodeAt signImage 0x1cd4#64 b1cd4Words :=
  Code.codeAt 821 b1cd4Words (by decide) (by decide +kernel)
shrincs_block b1cd4Sym := symRun {noAlias:=true} b1cd4Words 0x1cd4#64 3
abbrev b1cd4 (s : MachineState) := b1cd4Sym.res.toState s
theorem b1cd4_steps (s : MachineState) (p : s.pc=0x1cd4#64) (valid : b1cd4Sym.res.obligs s) :
    Steps signImage s 2 2 (b1cd4 s) :=
  symRun_sound b1cd4Sym b1cd4At s p valid

def b1cdcWords : List (BitVec 32) := [0x07013583#32,0x0a1d9e63#32]
theorem b1cdcAt : CodeAt signImage 0x1cdc#64 b1cdcWords :=
  Code.codeAt 823 b1cdcWords (by decide) (by decide +kernel)
shrincs_block b1cdcSym := symRun {noAlias:=true} b1cdcWords 0x1cdc#64 3
abbrev b1cdc (s : MachineState) := b1cdcSym.res.toState s
theorem b1cdc_steps (s : MachineState) (p : s.pc=0x1cdc#64) (valid : b1cdcSym.res.obligs s) :
    Steps signImage s 2 2 (b1cdc s) :=
  symRun_sound b1cdcSym b1cdcAt s p valid

def b1ce4Words : List (BitVec 32) := [0x1240006f#32]
theorem b1ce4At : CodeAt signImage 0x1ce4#64 b1ce4Words :=
  Code.codeAt 825 b1ce4Words (by decide) (by decide +kernel)
shrincs_block b1ce4Sym := symRun {noAlias:=true} b1ce4Words 0x1ce4#64 2
abbrev b1ce4 (s : MachineState) := b1ce4Sym.res.toState s
theorem b1ce4_steps (s : MachineState) (p : s.pc=0x1ce4#64) (valid : b1ce4Sym.res.obligs s) :
    Steps signImage s 1 1 (b1ce4 s) :=
  symRun_sound b1ce4Sym b1ce4At s p valid
#print axioms b1c8c_steps
end ShrincsGolfCandidate.Caps2833.Signer.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Block
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b1ce8Words : List (BitVec 32) := [0x00113423#32,0x000f8493#32,0x0006851b#32,0x0e810693#32,0x00000097#32,0x15c080e7#32]
theorem b1ce8At : CodeAt signImage 0x1ce8#64 b1ce8Words :=
  Code.codeAt 826 b1ce8Words (by decide) (by decide +kernel)
shrincs_block b1ce8Sym := symRun {noAlias:=true} b1ce8Words 0x1ce8#64 7
abbrev b1ce8 (s : MachineState) := b1ce8Sym.res.toState s
theorem b1ce8_steps (s : MachineState) (p : s.pc=0x1ce8#64) (valid : b1ce8Sym.res.obligs s) :
    Steps signImage s 6 6 (b1ce8 s) :=
  symRun_sound b1ce8Sym b1ce8At s p valid

def b1d00Words : List (BitVec 32) := [0x00ffb517#32,0x83450513#32,0x00013583#32,0x00b50533#32,0x01550533#32]
theorem b1d00At : CodeAt signImage 0x1d00#64 b1d00Words :=
  Code.codeAt 832 b1d00Words (by decide) (by decide +kernel)
shrincs_block b1d00Sym := symRun {noAlias:=true} b1d00Words 0x1d00#64 6
abbrev b1d00 (s : MachineState) := b1d00Sym.res.toState s
theorem b1d00_steps (s : MachineState) (p : s.pc=0x1d00#64) (valid : b1d00Sym.res.obligs s) :
    Steps signImage s 5 5 (b1d00 s) :=
  symRun_sound b1d00Sym b1d00At s p valid

def b1d14Words : List (BitVec 32) := [0x00056603#32]
theorem b1d14At : CodeAt signImage 0x1d14#64 b1d14Words :=
  Code.codeAt 837 b1d14Words (by decide) (by decide +kernel)
def b1d14 (s : MachineState) := (s.setReg .x12 (LoadKind.read s (s.getReg .x10+signExtend12 0#12) .wu)).setPC (s.pc+4)
theorem b1d14_steps (s : MachineState) (p : s.pc=0x1d14#64) (valid : accessValid (s.getReg .x10+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b1d14 s) := by
  have hf : fetch signImage s=some (.base (.LWU .x12 .x10 0#12)) := (CodeAt.fetch b1d14At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x12 .x10 0#12))=some (.load .wu .x12 .x10 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b1d18Words : List (BitVec 32) := [0x000118b7#32,0x06060663#32]
theorem b1d18At : CodeAt signImage 0x1d18#64 b1d18Words :=
  Code.codeAt 838 b1d18Words (by decide) (by decide +kernel)
shrincs_block b1d18Sym := symRun {noAlias:=true} b1d18Words 0x1d18#64 3
abbrev b1d18 (s : MachineState) := b1d18Sym.res.toState s
theorem b1d18_steps (s : MachineState) (p : s.pc=0x1d18#64) (valid : b1d18Sym.res.obligs s) :
    Steps signImage s 2 2 (b1d18 s) :=
  symRun_sound b1d18Sym b1d18At s p valid

def b1d20Words : List (BitVec 32) := [0x00ffa517#32,0x7b450513#32,0x00013583#32,0x00b50533#32,0x01550533#32]
theorem b1d20At : CodeAt signImage 0x1d20#64 b1d20Words :=
  Code.codeAt 840 b1d20Words (by decide) (by decide +kernel)
shrincs_block b1d20Sym := symRun {noAlias:=true} b1d20Words 0x1d20#64 6
abbrev b1d20 (s : MachineState) := b1d20Sym.res.toState s
theorem b1d20_steps (s : MachineState) (p : s.pc=0x1d20#64) (valid : b1d20Sym.res.obligs s) :
    Steps signImage s 5 5 (b1d20 s) :=
  symRun_sound b1d20Sym b1d20At s p valid

def b1d34Words : List (BitVec 32) := [0x00052503#32]
theorem b1d34At : CodeAt signImage 0x1d34#64 b1d34Words :=
  Code.codeAt 845 b1d34Words (by decide) (by decide +kernel)
def b1d34 (s : MachineState) := (s.setReg .x10 (LoadKind.read s (s.getReg .x10+signExtend12 0#12) .w)).setPC (s.pc+4)
theorem b1d34_steps (s : MachineState) (p : s.pc=0x1d34#64) (valid : accessValid (s.getReg .x10+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b1d34 s) := by
  have hf : fetch signImage s=some (.base (.LW .x10 .x10 0#12)) := (CodeAt.fetch b1d34At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LW .x10 .x10 0#12))=some (.load .w .x10 .x10 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b1d38Words : List (BitVec 32) := [0x0e810593#32,0x00c58633#32,0x000306b7#32]
theorem b1d38At : CodeAt signImage 0x1d38#64 b1d38Words :=
  Code.codeAt 846 b1d38Words (by decide) (by decide +kernel)
shrincs_block b1d38Sym := symRun {noAlias:=true} b1d38Words 0x1d38#64 4
abbrev b1d38 (s : MachineState) := b1d38Sym.res.toState s
theorem b1d38_steps (s : MachineState) (p : s.pc=0x1d38#64) (valid : b1d38Sym.res.obligs s) :
    Steps signImage s 3 3 (b1d38 s) :=
  symRun_sound b1d38Sym b1d38At s p valid

def b1d44Words : List (BitVec 32) := [0x0005c703#32]
theorem b1d44At : CodeAt signImage 0x1d44#64 b1d44Words :=
  Code.codeAt 849 b1d44Words (by decide) (by decide +kernel)
def b1d44 (s : MachineState) := (s.setReg .x14 (LoadKind.read s (s.getReg .x11+signExtend12 0#12) .bu)).setPC (s.pc+4)
theorem b1d44_steps (s : MachineState) (p : s.pc=0x1d44#64) (valid : accessValid (s.getReg .x11+signExtend12 0#12) 1=true) :
    Steps signImage s 1 1 (b1d44 s) := by
  have hf : fetch signImage s=some (.base (.LBU .x14 .x11 0#12)) := (CodeAt.fetch b1d44At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LBU .x14 .x11 0#12))=some (.load .bu .x14 .x11 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b1d48Words : List (BitVec 32) := [0x02051793#32,0x03a70733#32,0x00e68733#32,0x01073803#32,0x0207d793#32,0x03a787b3#32,0x011787b3#32,0x0107b823#32,0x00873803#32,0x0107b423#32,0x00073703#32,0x00e7b023#32]
theorem b1d48At : CodeAt signImage 0x1d48#64 b1d48Words :=
  Code.codeAt 850 b1d48Words (by decide) (by decide +kernel)
shrincs_block b1d48Sym := symRun {noAlias:=true} b1d48Words 0x1d48#64 13
abbrev b1d48 (s : MachineState) := b1d48Sym.res.toState s
theorem b1d48_steps (s : MachineState) (p : s.pc=0x1d48#64) (valid : b1d48Sym.res.obligs s) :
    Steps signImage s 12 18 (b1d48 s) :=
  symRun_sound b1d48Sym b1d48At s p valid

def b1d78Words : List (BitVec 32) := [0x00158593#32,0x69068693#32,0x00150513#32,0xfcc590e3#32]
theorem b1d78At : CodeAt signImage 0x1d78#64 b1d78Words :=
  Code.codeAt 862 b1d78Words (by decide) (by decide +kernel)
shrincs_block b1d78Sym := symRun {noAlias:=true} b1d78Words 0x1d78#64 5
abbrev b1d78 (s : MachineState) := b1d78Sym.res.toState s
theorem b1d78_steps (s : MachineState) (p : s.pc=0x1d78#64) (valid : b1d78Sym.res.obligs s) :
    Steps signImage s 4 4 (b1d78 s) :=
  symRun_sound b1d78Sym b1d78At s p valid
#print axioms b1ce8_steps
end ShrincsGolfCandidate.Caps2833.Signer.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Block
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b1d88Words : List (BitVec 32) := [0x08013783#32,0x07013583#32,0x00048f93#32,0x00813083#32,0x061d8863#32]
theorem b1d88At : CodeAt signImage 0x1d88#64 b1d88Words :=
  Code.codeAt 866 b1d88Words (by decide) (by decide +kernel)
shrincs_block b1d88Sym := symRun {noAlias:=true} b1d88Words 0x1d88#64 6
abbrev b1d88 (s : MachineState) := b1d88Sym.res.toState s
theorem b1d88_steps (s : MachineState) (p : s.pc=0x1d88#64) (valid : b1d88Sym.res.obligs s) :
    Steps signImage s 5 5 (b1d88 s) :=
  symRun_sound b1d88Sym b1d88At s p valid

def b1d9cWords : List (BitVec 32) := [0x03fdd53b#32,0x00f507bb#32,0x0b600513#32,0x06f56063#32]
theorem b1d9cAt : CodeAt signImage 0x1d9c#64 b1d9cWords :=
  Code.codeAt 871 b1d9cWords (by decide) (by decide +kernel)
shrincs_block b1d9cSym := symRun {noAlias:=true} b1d9cWords 0x1d9c#64 5
abbrev b1d9c (s : MachineState) := b1d9cSym.res.toState s
theorem b1d9c_steps (s : MachineState) (p : s.pc=0x1d9c#64) (valid : b1d9cSym.res.obligs s) :
    Steps signImage s 4 7 (b1d9c s) :=
  symRun_sound b1d9cSym b1d9cAt s p valid

def b1dacWords : List (BitVec 32) := [0x00200513#32,0xc4a5ece3#32]
theorem b1dacAt : CodeAt signImage 0x1dac#64 b1dacWords :=
  Code.codeAt 875 b1dacWords (by decide) (by decide +kernel)
shrincs_block b1dacSym := symRun {noAlias:=true} b1dacWords 0x1dac#64 3
abbrev b1dac (s : MachineState) := b1dacSym.res.toState s
theorem b1dac_steps (s : MachineState) (p : s.pc=0x1dac#64) (valid : b1dacSym.res.obligs s) :
    Steps signImage s 2 2 (b1dac s) :=
  symRun_sound b1dacSym b1dacAt s p valid

def b1db4Words : List (BitVec 32) := [0xfff58513#32]
theorem b1db4At : CodeAt signImage 0x1db4#64 b1db4Words :=
  Code.codeAt 877 b1db4Words (by decide) (by decide +kernel)
shrincs_block b1db4Sym := symRun {noAlias:=true} b1db4Words 0x1db4#64 2
abbrev b1db4 (s : MachineState) := b1db4Sym.res.toState s
theorem b1db4_steps (s : MachineState) (p : s.pc=0x1db4#64) (valid : b1db4Sym.res.obligs s) :
    Steps signImage s 1 1 (b1db4 s) :=
  symRun_sound b1db4Sym b1db4At s p valid

def b1db8Words : List (BitVec 32) := [0x017985b3#32,0x02059593#32,0x0205d593#32,0x001b8b93#32,0x020b9613#32,0x02065613#32,0x03a60633#32,0x00860633#32,0x01063683#32,0x03a585b3#32,0xc00b071b#32,0x00e585b3#32]
theorem b1db8At : CodeAt signImage 0x1db8#64 b1db8Words :=
  Code.codeAt 878 b1db8Words (by decide) (by decide +kernel)
shrincs_block b1db8Sym := symRun {noAlias:=true} b1db8Words 0x1db8#64 13
abbrev b1db8 (s : MachineState) := b1db8Sym.res.toState s
theorem b1db8_steps (s : MachineState) (p : s.pc=0x1db8#64) (valid : b1db8Sym.res.obligs s) :
    Steps signImage s 12 18 (b1db8 s) :=
  symRun_sound b1db8Sym b1db8At s p valid

def b1de8Words : List (BitVec 32) := [0x00d5b823#32,0x00863683#32,0x00d5b423#32,0x00063603#32,0xfff50513#32,0x00c5b023#32,0xfa051ce3#32]
theorem b1de8At : CodeAt signImage 0x1de8#64 b1de8Words :=
  Code.codeAt 890 b1de8Words (by decide) (by decide +kernel)
shrincs_block b1de8Sym := symRun {noAlias:=true} b1de8Words 0x1de8#64 8
abbrev b1de8 (s : MachineState) := b1de8Sym.res.toState s
theorem b1de8_steps (s : MachineState) (p : s.pc=0x1de8#64) (valid : b1de8Sym.res.obligs s) :
    Steps signImage s 7 7 (b1de8 s) :=
  symRun_sound b1de8Sym b1de8At s p valid

def b1e04Words : List (BitVec 32) := [0xc05ff06f#32]
theorem b1e04At : CodeAt signImage 0x1e04#64 b1e04Words :=
  Code.codeAt 897 b1e04Words (by decide) (by decide +kernel)
shrincs_block b1e04Sym := symRun {noAlias:=true} b1e04Words 0x1e04#64 2
abbrev b1e04 (s : MachineState) := b1e04Sym.res.toState s
theorem b1e04_steps (s : MachineState) (p : s.pc=0x1e04#64) (valid : b1e04Sym.res.obligs s) :
    Steps signImage s 1 1 (b1e04 s) :=
  symRun_sound b1e04Sym b1e04At s p valid

def b1e08Words : List (BitVec 32) := [0x00100513#32,0x00c0006f#32]
theorem b1e08At : CodeAt signImage 0x1e08#64 b1e08Words :=
  Code.codeAt 898 b1e08Words (by decide) (by decide +kernel)
shrincs_block b1e08Sym := symRun {noAlias:=true} b1e08Words 0x1e08#64 3
abbrev b1e08 (s : MachineState) := b1e08Sym.res.toState s
theorem b1e08_steps (s : MachineState) (p : s.pc=0x1e08#64) (valid : b1e08Sym.res.obligs s) :
    Steps signImage s 2 2 (b1e08 s) :=
  symRun_sound b1e08Sym b1e08At s p valid

def b1e10Words : List (BitVec 32) := [0x00000097#32,0x7a8080e7#32]
theorem b1e10At : CodeAt signImage 0x1e10#64 b1e10Words :=
  Code.codeAt 900 b1e10Words (by decide) (by decide +kernel)
shrincs_block b1e10Sym := symRun {noAlias:=true} b1e10Words 0x1e10#64 3
abbrev b1e10 (s : MachineState) := b1e10Sym.res.toState s
theorem b1e10_steps (s : MachineState) (p : s.pc=0x1e10#64) (valid : b1e10Sym.res.obligs s) :
    Steps signImage s 2 2 (b1e10 s) :=
  symRun_sound b1e10Sym b1e10At s p valid

def b1e18Words : List (BitVec 32) := [0x18813083#32,0x18013403#32,0x17813483#32,0x17013903#32,0x16813983#32,0x16013a03#32,0x15813a83#32,0x15013b03#32,0x14813b83#32,0x14013c03#32,0x13813c83#32,0x13013d03#32]
theorem b1e18At : CodeAt signImage 0x1e18#64 b1e18Words :=
  Code.codeAt 902 b1e18Words (by decide) (by decide +kernel)
shrincs_block b1e18Sym := symRun {noAlias:=true} b1e18Words 0x1e18#64 13
abbrev b1e18 (s : MachineState) := b1e18Sym.res.toState s
theorem b1e18_steps (s : MachineState) (p : s.pc=0x1e18#64) (valid : b1e18Sym.res.obligs s) :
    Steps signImage s 12 12 (b1e18 s) :=
  symRun_sound b1e18Sym b1e18At s p valid
#print axioms b1d88_steps
end ShrincsGolfCandidate.Caps2833.Signer.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Block
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b1e48Words : List (BitVec 32) := [0x12813d83#32,0x19010113#32,0x00008067#32]
theorem b1e48At : CodeAt signImage 0x1e48#64 b1e48Words :=
  Code.codeAt 914 b1e48Words (by decide) (by decide +kernel)
shrincs_block b1e48Sym := symRun {noAlias:=true} b1e48Words 0x1e48#64 4
abbrev b1e48 (s : MachineState) := b1e48Sym.res.toState s
theorem b1e48_steps (s : MachineState) (p : s.pc=0x1e48#64) (valid : b1e48Sym.res.obligs s) :
    Steps signImage s 3 3 (b1e48 s) :=
  symRun_sound b1e48Sym b1e48At s p valid
#print axioms b1e48_steps
end ShrincsGolfCandidate.Caps2833.Signer.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.KGLayer.Block
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b1798Words : List (BitVec 32) := [0x001f1293#32,0x00128c13#32,0x020c1c13#32,0x01dc5c13#32,0x018b8c33#32,0x00ac3023#32,0x03159513#32,0x00a66533#32,0x00228293#32,0x02029293#32,0x01d2d613#32,0x00cb8633#32]
theorem b1798At : CodeAt keygenImage 0x1798#64 b1798Words :=
  KGCode.codeAt 486 b1798Words (by decide) (by decide +kernel)
shrincs_block b1798Sym := symRun {noAlias:=true} b1798Words 0x1798#64 13
abbrev b1798 (s : MachineState) := b1798Sym.res.toState s
theorem b1798_steps (s : MachineState) (p : s.pc=0x1798#64) (valid : b1798Sym.res.obligs s) :
    Steps keygenImage s 12 12 (b1798 s) :=
  symRun_sound b1798Sym b1798At s p valid

def b17c8Words : List (BitVec 32) := [0x00a63023#32,0x19813503#32,0x00f5d593#32,0x01e595b3#32,0x00b56533#32,0x001f0f13#32,0x18a13c23#32,0x13cf0063#32]
theorem b17c8At : CodeAt keygenImage 0x17c8#64 b17c8Words :=
  KGCode.codeAt 498 b17c8Words (by decide) (by decide +kernel)
shrincs_block b17c8Sym := symRun {noAlias:=true} b17c8Words 0x17c8#64 9
abbrev b17c8 (s : MachineState) := b17c8Sym.res.toState s
theorem b17c8_steps (s : MachineState) (p : s.pc=0x17c8#64) (valid : b17c8Sym.res.obligs s) :
    Steps keygenImage s 8 8 (b17c8 s) :=
  symRun_sound b17c8Sym b17c8At s p valid

def b17e8Words : List (BitVec 32) := [0x00088c63#32]
theorem b17e8At : CodeAt keygenImage 0x17e8#64 b17e8Words :=
  KGCode.codeAt 506 b17e8Words (by decide) (by decide +kernel)
shrincs_block b17e8Sym := symRun {noAlias:=true} b17e8Words 0x17e8#64 2
abbrev b17e8 (s : MachineState) := b17e8Sym.res.toState s
theorem b17e8_steps (s : MachineState) (p : s.pc=0x17e8#64) (valid : b17e8Sym.res.obligs s) :
    Steps keygenImage s 1 1 (b17e8 s) :=
  symRun_sound b17e8Sym b17e8At s p valid

def b17ecWords : List (BitVec 32) := [0x01e80533#32]
theorem b17ecAt : CodeAt keygenImage 0x17ec#64 b17ecWords :=
  KGCode.codeAt 507 b17ecWords (by decide) (by decide +kernel)
shrincs_block b17ecSym := symRun {noAlias:=true} b17ecWords 0x17ec#64 2
abbrev b17ec (s : MachineState) := b17ecSym.res.toState s
theorem b17ec_steps (s : MachineState) (p : s.pc=0x17ec#64) (valid : b17ecSym.res.obligs s) :
    Steps keygenImage s 1 1 (b17ec s) :=
  symRun_sound b17ecSym b17ecAt s p valid

def b17f0Words : List (BitVec 32) := [0x00054283#32]
theorem b17f0At : CodeAt keygenImage 0x17f0#64 b17f0Words :=
  KGCode.codeAt 508 b17f0Words (by decide) (by decide +kernel)
def b17f0 (s : MachineState) := (s.setReg .x5 (LoadKind.read s (s.getReg .x10+signExtend12 0#12) .bu)).setPC (s.pc+4)
theorem b17f0_steps (s : MachineState) (p : s.pc=0x17f0#64) (valid : accessValid (s.getReg .x10+signExtend12 0#12) 1=true) :
    Steps keygenImage s 1 1 (b17f0 s) := by
  have hf : fetch keygenImage s=some (.base (.LBU .x5 .x10 0#12)) := (CodeAt.fetch b17f0At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LBU .x5 .x10 0#12))=some (.load .bu .x5 .x10 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b17f4Words : List (BitVec 32) := [0x034f05b3#32,0x00b885b3#32,0x0180006f#32]
theorem b17f4At : CodeAt keygenImage 0x17f4#64 b17f4Words :=
  KGCode.codeAt 509 b17f4Words (by decide) (by decide +kernel)
shrincs_block b17f4Sym := symRun {noAlias:=true} b17f4Words 0x17f4#64 4
abbrev b17f4 (s : MachineState) := b17f4Sym.res.toState s
theorem b17f4_steps (s : MachineState) (p : s.pc=0x17f4#64) (valid : b17f4Sym.res.obligs s) :
    Steps keygenImage s 3 6 (b17f4 s) :=
  symRun_sound b17f4Sym b17f4At s p valid

def b1800Words : List (BitVec 32) := [0x00000293#32,0x01ee8533#32,0x02051513#32,0x029535b3#32,0x012585b3#32]
theorem b1800At : CodeAt keygenImage 0x1800#64 b1800Words :=
  KGCode.codeAt 512 b1800Words (by decide) (by decide +kernel)
shrincs_block b1800Sym := symRun {noAlias:=true} b1800Words 0x1800#64 6
abbrev b1800 (s : MachineState) := b1800Sym.res.toState s
theorem b1800_steps (s : MachineState) (p : s.pc=0x1800#64) (valid : b1800Sym.res.obligs s) :
    Steps keygenImage s 5 8 (b1800 s) :=
  symRun_sound b1800Sym b1800At s p valid

def b1814Words : List (BitVec 32) := [0x0005b503#32,0x0085b603#32,0x0105b583#32,0x002f1c13#32,0x01868c33#32]
theorem b1814At : CodeAt keygenImage 0x1814#64 b1814Words :=
  KGCode.codeAt 517 b1814Words (by decide) (by decide +kernel)
shrincs_block b1814Sym := symRun {noAlias:=true} b1814Words 0x1814#64 6
abbrev b1814 (s : MachineState) := b1814Sym.res.toState s
theorem b1814_steps (s : MachineState) (p : s.pc=0x1814#64) (valid : b1814Sym.res.obligs s) :
    Steps keygenImage s 5 5 (b1814 s) :=
  symRun_sound b1814Sym b1814At s p valid

def b1828Words : List (BitVec 32) := [0x000c6c83#32]
theorem b1828At : CodeAt keygenImage 0x1828#64 b1828Words :=
  KGCode.codeAt 522 b1828Words (by decide) (by decide +kernel)
def b1828 (s : MachineState) := (s.setReg .x25 (LoadKind.read s (s.getReg .x24+signExtend12 0#12) .wu)).setPC (s.pc+4)
theorem b1828_steps (s : MachineState) (p : s.pc=0x1828#64) (valid : accessValid (s.getReg .x24+signExtend12 0#12) 4=true) :
    Steps keygenImage s 1 1 (b1828 s) := by
  have hf : fetch keygenImage s=some (.base (.LWU .x25 .x24 0#12)) := (CodeAt.fetch b1828At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x25 .x24 0#12))=some (.load .wu .x25 .x24 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b182cWords : List (BitVec 32) := [0x075f0c13#32,0x02fc0c33#32,0x030c0c13#32,0x0189fc33#32]
theorem b182cAt : CodeAt keygenImage 0x182c#64 b182cWords :=
  KGCode.codeAt 523 b182cWords (by decide) (by decide +kernel)
shrincs_block b182cSym := symRun {noAlias:=true} b182cWords 0x182c#64 5
abbrev b182c (s : MachineState) := b182cSym.res.toState s
theorem b182c_steps (s : MachineState) (p : s.pc=0x182c#64) (valid : b182cSym.res.obligs s) :
    Steps keygenImage s 4 7 (b182c s) :=
  symRun_sound b182cSym b182cAt s p valid

def b183cWords : List (BitVec 32) := [0x000fbc23#32,0x000fb823#32,0x000fb423#32,0x000fb023#32,0x018f1d13#32,0x01a40d33#32,0x02029d93#32,0x01bd0d33#32,0x1da13023#32,0x1ce13423#32]
theorem b183cAt : CodeAt keygenImage 0x183c#64 b183cWords :=
  KGCode.codeAt 527 b183cWords (by decide) (by decide +kernel)
shrincs_block b183cSym := symRun {noAlias:=true} b183cWords 0x183c#64 11
abbrev b183c (s : MachineState) := b183cSym.res.toState s
theorem b183c_steps (s : MachineState) (p : s.pc=0x183c#64) (valid : b183cSym.res.obligs s) :
    Steps keygenImage s 10 10 (b183c s) :=
  symRun_sound b183cSym b183cAt s p valid

def b1864Words : List (BitVec 32) := [0x000c0863#32]
theorem b1864At : CodeAt keygenImage 0x1864#64 b1864Words :=
  KGCode.codeAt 537 b1864Words (by decide) (by decide +kernel)
shrincs_block b1864Sym := symRun {noAlias:=true} b1864Words 0x1864#64 2
abbrev b1864 (s : MachineState) := b1864Sym.res.toState s
theorem b1864_steps (s : MachineState) (p : s.pc=0x1864#64) (valid : b1864Sym.res.obligs s) :
    Steps keygenImage s 1 1 (b1864 s) :=
  symRun_sound b1864Sym b1864At s p valid

def b1868Words : List (BitVec 32) := [0x00ac3023#32,0x00cc3423#32,0x00bc3823#32]
theorem b1868At : CodeAt keygenImage 0x1868#64 b1868Words :=
  KGCode.codeAt 538 b1868Words (by decide) (by decide +kernel)
shrincs_block b1868Sym := symRun {noAlias:=true} b1868Words 0x1868#64 4
abbrev b1868 (s : MachineState) := b1868Sym.res.toState s
theorem b1868_steps (s : MachineState) (p : s.pc=0x1868#64) (valid : b1868Sym.res.obligs s) :
    Steps keygenImage s 3 3 (b1868 s) :=
  symRun_sound b1868Sym b1868At s p valid

def b1874Words : List (BitVec 32) := [0xf392f2e3#32]
theorem b1874At : CodeAt keygenImage 0x1874#64 b1874Words :=
  KGCode.codeAt 541 b1874Words (by decide) (by decide +kernel)
shrincs_block b1874Sym := symRun {noAlias:=true} b1874Words 0x1874#64 2
abbrev b1874 (s : MachineState) := b1874Sym.res.toState s
theorem b1874_steps (s : MachineState) (p : s.pc=0x1874#64) (valid : b1874Sym.res.obligs s) :
    Steps keygenImage s 1 1 (b1874 s) :=
  symRun_sound b1874Sym b1874At s p valid
#print axioms b1798_steps
end ShrincsGolfCandidate.Caps2833.Signer.KGLayer.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.KGLayer.Block
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b1878Words : List (BitVec 32) := [0x405c8cb3#32,0x034282b3#32,0x005c02b3#32,0x02828d13#32,0x0100006f#32]
theorem b1878At : CodeAt keygenImage 0x1878#64 b1878Words :=
  KGCode.codeAt 542 b1878Words (by decide) (by decide +kernel)
shrincs_block b1878Sym := symRun {noAlias:=true} b1878Words 0x1878#64 6
abbrev b1878 (s : MachineState) := b1878Sym.res.toState s
theorem b1878_steps (s : MachineState) (p : s.pc=0x1878#64) (valid : b1878Sym.res.obligs s) :
    Steps keygenImage s 5 8 (b1878 s) :=
  symRun_sound b1878Sym b1878At s p valid

def b188cWords : List (BitVec 32) := [0xfffc8c93#32,0x018d0d13#32,0xf00c82e3#32]
theorem b188cAt : CodeAt keygenImage 0x188c#64 b188cWords :=
  KGCode.codeAt 547 b188cWords (by decide) (by decide +kernel)
shrincs_block b188cSym := symRun {noAlias:=true} b188cWords 0x188c#64 4
abbrev b188c (s : MachineState) := b188cSym.res.toState s
theorem b188c_steps (s : MachineState) (p : s.pc=0x188c#64) (valid : b188cSym.res.obligs s) :
    Steps keygenImage s 3 3 (b188c s) :=
  symRun_sound b188cSym b188cAt s p valid

def b1898Words : List (BitVec 32) := [0x1ca13823#32,0x1cc13c23#32,0x1eb13823#32,0x1c010513#32,0x04000593#32,0x1a010613#32,0x00000293#32]
theorem b1898At : CodeAt keygenImage 0x1898#64 b1898Words :=
  KGCode.codeAt 550 b1898Words (by decide) (by decide +kernel)
shrincs_block b1898Sym := symRun {noAlias:=true} b1898Words 0x1898#64 8
abbrev b1898 (s : MachineState) := b1898Sym.res.toState s
theorem b1898_steps (s : MachineState) (p : s.pc=0x1898#64) (valid : b1898Sym.res.obligs s) :
    Steps keygenImage s 7 7 (b1898 s) :=
  symRun_sound b1898Sym b1898At s p valid

def b18b4Words : List (BitVec 32) := [0x00000073#32]
theorem b18b4At : CodeAt keygenImage 0x18b4#64 b18b4Words :=
  KGCode.codeAt 557 b18b4Words (by decide) (by decide +kernel)
theorem b18b4_fetch (s : MachineState) (p : s.pc=0x18b4#64) :
    fetch keygenImage s=some (.base .ECALL) := (CodeAt.fetch b18b4At s p).trans rfl

def b18b8Words : List (BitVec 32) := [0x1b013583#32,0x1b813603#32,0x1a013503#32,0x1a813283#32,0x0355f5b3#32,0x03567633#32,0x02760633#32,0x00b605b3#32]
theorem b18b8At : CodeAt keygenImage 0x18b8#64 b18b8Words :=
  KGCode.codeAt 558 b18b8Words (by decide) (by decide +kernel)
shrincs_block b18b8Sym := symRun {noAlias:=true} b18b8Words 0x18b8#64 9
abbrev b18b8 (s : MachineState) := b18b8Sym.res.toState s
theorem b18b8_steps (s : MachineState) (p : s.pc=0x18b8#64) (valid : b18b8Sym.res.obligs s) :
    Steps keygenImage s 8 17 (b18b8 s) :=
  symRun_sound b18b8Sym b18b8At s p valid

def b18d8Words : List (BitVec 32) := [0x1c013d83#32,0x00f29613#32,0x00f65613#32,0x0355f5b3#32,0x016d8db3#32,0x1db13023#32,0xf80c0ee3#32]
theorem b18d8At : CodeAt keygenImage 0x18d8#64 b18d8Words :=
  KGCode.codeAt 566 b18d8Words (by decide) (by decide +kernel)
shrincs_block b18d8Sym := symRun {noAlias:=true} b18d8Words 0x18d8#64 8
abbrev b18d8 (s : MachineState) := b18d8Sym.res.toState s
theorem b18d8_steps (s : MachineState) (p : s.pc=0x18d8#64) (valid : b18d8Sym.res.obligs s) :
    Steps keygenImage s 7 10 (b18d8 s) :=
  symRun_sound b18d8Sym b18d8At s p valid

def b18f4Words : List (BitVec 32) := [0xfead3823#32,0xfecd3c23#32,0x00bd3023#32,0xf8dff06f#32]
theorem b18f4At : CodeAt keygenImage 0x18f4#64 b18f4Words :=
  KGCode.codeAt 573 b18f4Words (by decide) (by decide +kernel)
shrincs_block b18f4Sym := symRun {noAlias:=true} b18f4Words 0x18f4#64 5
abbrev b18f4 (s : MachineState) := b18f4Sym.res.toState s
theorem b18f4_steps (s : MachineState) (p : s.pc=0x18f4#64) (valid : b18f4Sym.res.obligs s) :
    Steps keygenImage s 4 4 (b18f4 s) :=
  symRun_sound b18f4Sym b18f4At s p valid
#print axioms b1878_steps
end ShrincsGolfCandidate.Caps2833.Signer.KGLayer.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.KGLayer.Block
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b1670Words : List (BitVec 32) := [0xda010113#32,0x24813c23#32,0x24913823#32,0x25213423#32,0x25313023#32,0x23413c23#32,0x23513823#32,0x23613423#32,0x23713023#32,0x21813c23#32,0x21913823#32,0x21a13423#32]
theorem b1670At : CodeAt keygenImage 0x1670#64 b1670Words :=
  KGCode.codeAt 412 b1670Words (by decide) (by decide +kernel)
shrincs_block b1670Sym := symRun {noAlias:=true} b1670Words 0x1670#64 13
abbrev b1670 (s : MachineState) := b1670Sym.res.toState s
theorem b1670_steps (s : MachineState) (p : s.pc=0x1670#64) (valid : b1670Sym.res.obligs s) :
    Steps keygenImage s 12 12 (b1670 s) :=
  symRun_sound b1670Sym b1670At s p valid

def b16a0Words : List (BitVec 32) := [0x21b13023#32,0x00050313#32,0x00005537#32,0x6b15039b#32,0x16013423#32,0x16013823#32,0x16013c23#32,0x18013023#32,0x18013423#32,0x18013823#32,0x18013c23#32,0x00861413#32]
theorem b16a0At : CodeAt keygenImage 0x16a0#64 b16a0Words :=
  KGCode.codeAt 424 b16a0Words (by decide) (by decide +kernel)
shrincs_block b16a0Sym := symRun {noAlias:=true} b16a0Words 0x16a0#64 13
abbrev b16a0 (s : MachineState) := b16a0Sym.res.toState s
theorem b16a0_steps (s : MachineState) (p : s.pc=0x16a0#64) (valid : b16a0Sym.res.obligs s) :
    Steps keygenImage s 12 12 (b16a0 s) :=
  symRun_sound b16a0Sym b16a0At s p valid

def b16d0Words : List (BitVec 32) := [0x02069513#32,0x01455513#32,0x00850433#32,0x00459513#32,0x00ffe297#32,0x58028293#32,0x00a28533#32,0x00261293#32,0x00550533#32]
theorem b16d0At : CodeAt keygenImage 0x16d0#64 b16d0Words :=
  KGCode.codeAt 436 b16d0Words (by decide) (by decide +kernel)
shrincs_block b16d0Sym := symRun {noAlias:=true} b16d0Words 0x16d0#64 10
abbrev b16d0 (s : MachineState) := b16d0Sym.res.toState s
theorem b16d0_steps (s : MachineState) (p : s.pc=0x16d0#64) (valid : b16d0Sym.res.obligs s) :
    Steps keygenImage s 9 9 (b16d0 s) :=
  symRun_sound b16d0Sym b16d0At s p valid

def b16f4Words : List (BitVec 32) := [0x00056e03#32]
theorem b16f4At : CodeAt keygenImage 0x16f4#64 b16f4Words :=
  KGCode.codeAt 445 b16f4Words (by decide) (by decide +kernel)
def b16f4 (s : MachineState) := (s.setReg .x28 (LoadKind.read s (s.getReg .x10+signExtend12 0#12) .wu)).setPC (s.pc+4)
theorem b16f4_steps (s : MachineState) (p : s.pc=0x16f4#64) (valid : accessValid (s.getReg .x10+signExtend12 0#12) 4=true) :
    Steps keygenImage s 1 1 (b16f4 s) := by
  have hf : fetch keygenImage s=some (.base (.LWU .x28 .x10 0#12)) := (CodeAt.fetch b16f4At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x28 .x10 0#12))=some (.load .wu .x28 .x10 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b16f8Words : List (BitVec 32) := [0x01871513#32,0x00850533#32,0x01c50513#32,0x02a13023#32,0x1e0e0e63#32]
theorem b16f8At : CodeAt keygenImage 0x16f8#64 b16f8Words :=
  KGCode.codeAt 446 b16f8Words (by decide) (by decide +kernel)
shrincs_block b16f8Sym := symRun {noAlias:=true} b16f8Words 0x16f8#64 6
abbrev b16f8 (s : MachineState) := b16f8Sym.res.toState s
theorem b16f8_steps (s : MachineState) (p : s.pc=0x16f8#64) (valid : b16f8Sym.res.obligs s) :
    Steps keygenImage s 5 5 (b16f8 s) :=
  symRun_sound b16f8Sym b16f8At s p valid

def b170cWords : List (BitVec 32) := [0xffd60513#32,0x00153513#32,0x00b032b3#32,0x00a2f533#32,0x00051663#32]
theorem b170cAt : CodeAt keygenImage 0x170c#64 b170cWords :=
  KGCode.codeAt 451 b170cWords (by decide) (by decide +kernel)
shrincs_block b170cSym := symRun {noAlias:=true} b170cWords 0x170c#64 6
abbrev b170c (s : MachineState) := b170cSym.res.toState s
theorem b170c_steps (s : MachineState) (p : s.pc=0x170c#64) (valid : b170cSym.res.obligs s) :
    Steps keygenImage s 5 5 (b170c s) :=
  symRun_sound b170cSym b170cAt s p valid

def b1720Words : List (BitVec 32) := [0x02de0eb3#32,0x0100006f#32]
theorem b1720At : CodeAt keygenImage 0x1720#64 b1720Words :=
  KGCode.codeAt 456 b1720Words (by decide) (by decide +kernel)
shrincs_block b1720Sym := symRun {noAlias:=true} b1720Words 0x1720#64 3
abbrev b1720 (s : MachineState) := b1720Sym.res.toState s
theorem b1720_steps (s : MachineState) (p : s.pc=0x1720#64) (valid : b1720Sym.res.obligs s) :
    Steps keygenImage s 2 5 (b1720 s) :=
  symRun_sound b1720Sym b1720At s p valid

def b1728Words : List (BitVec 32) := [0x01400513#32,0x02a68533#32,0x07c50e93#32]
theorem b1728At : CodeAt keygenImage 0x1728#64 b1728Words :=
  KGCode.codeAt 458 b1728Words (by decide) (by decide +kernel)
shrincs_block b1728Sym := symRun {noAlias:=true} b1728Words 0x1728#64 4
abbrev b1728 (s : MachineState) := b1728Sym.res.toState s
theorem b1728_steps (s : MachineState) (p : s.pc=0x1728#64) (valid : b1728Sym.res.obligs s) :
    Steps keygenImage s 3 6 (b1728 s) :=
  symRun_sound b1728Sym b1728At s p valid

def b1734Words : List (BitVec 32) := [0x00000f13#32,0x1e010f93#32,0x01840413#32,0x00300493#32,0x02349493#32,0x00220937#32,0x00d7c6b3#32,0x00d039b3#32,0x05c00513#32,0x02a606b3#32,0x17000513#32,0x02a58533#32]
theorem b1734At : CodeAt keygenImage 0x1734#64 b1734Words :=
  KGCode.codeAt 461 b1734Words (by decide) (by decide +kernel)
shrincs_block b1734Sym := symRun {noAlias:=true} b1734Words 0x1734#64 13
abbrev b1734 (s : MachineState) := b1734Sym.res.toState s
theorem b1734_steps (s : MachineState) (p : s.pc=0x1734#64) (valid : b1734Sym.res.obligs s) :
    Steps keygenImage s 12 18 (b1734 s) :=
  symRun_sound b1734Sym b1734At s p valid

def b1764Words : List (BitVec 32) := [0x00ffe597#32,0x51c58593#32,0x00a58533#32,0x00d506b3#32,0x69000793#32,0xfff98993#32,0x01800a13#32,0x00009537#32,0xcef50a9b#32,0x00100b13#32,0x020b1b13#32,0x02010b93#32,0x0540006f#32]
theorem b1764At : CodeAt keygenImage 0x1764#64 b1764Words :=
  KGCode.codeAt 473 b1764Words (by decide) (by decide +kernel)
shrincs_block b1764Sym := symRun {noAlias:=true} b1764Words 0x1764#64 14
abbrev b1764 (s : MachineState) := b1764Sym.res.toState s
theorem b1764_steps (s : MachineState) (p : s.pc=0x1764#64) (valid : b1764Sym.res.obligs s) :
    Steps keygenImage s 13 13 (b1764 s) :=
  symRun_sound b1764Sym b1764At s p valid
#print axioms b1670_steps
end ShrincsGolfCandidate.Caps2833.Signer.KGLayer.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.KGLayer.Block
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b1904Words : List (BitVec 32) := [0x02010513#32,0x18000593#32,0x00010613#32,0x00000293#32]
theorem b1904At : CodeAt keygenImage 0x1904#64 b1904Words :=
  KGCode.codeAt 577 b1904Words (by decide) (by decide +kernel)
shrincs_block b1904Sym := symRun {noAlias:=true} b1904Words 0x1904#64 5
abbrev b1904 (s : MachineState) := b1904Sym.res.toState s
theorem b1904_steps (s : MachineState) (p : s.pc=0x1904#64) (valid : b1904Sym.res.obligs s) :
    Steps keygenImage s 4 4 (b1904 s) :=
  symRun_sound b1904Sym b1904At s p valid

def b1914Words : List (BitVec 32) := [0x00000073#32]
theorem b1914At : CodeAt keygenImage 0x1914#64 b1914Words :=
  KGCode.codeAt 581 b1914Words (by decide) (by decide +kernel)
theorem b1914_fetch (s : MachineState) (p : s.pc=0x1914#64) :
    fetch keygenImage s=some (.base .ECALL) := (CodeAt.fetch b1914At s p).trans rfl

def b1918Words : List (BitVec 32) := [0x00013503#32,0x00813583#32,0x00a33023#32,0x01059593#32,0x0105d593#32,0x00b33423#32,0x01013503#32,0x01813583#32,0x00009637#32,0xcef6061b#32,0x02c57533#32,0x02c5f5b3#32]
theorem b1918At : CodeAt keygenImage 0x1918#64 b1918Words :=
  KGCode.codeAt 582 b1918Words (by decide) (by decide +kernel)
shrincs_block b1918Sym := symRun {noAlias:=true} b1918Words 0x1918#64 13
abbrev b1918 (s : MachineState) := b1918Sym.res.toState s
theorem b1918_steps (s : MachineState) (p : s.pc=0x1918#64) (valid : b1918Sym.res.obligs s) :
    Steps keygenImage s 12 18 (b1918 s) :=
  symRun_sound b1918Sym b1918At s p valid

def b1948Words : List (BitVec 32) := [0x027585b3#32,0x00a58533#32,0x02c57533#32,0x00a33823#32]
theorem b1948At : CodeAt keygenImage 0x1948#64 b1948Words :=
  KGCode.codeAt 594 b1948Words (by decide) (by decide +kernel)
shrincs_block b1948Sym := symRun {noAlias:=true} b1948Words 0x1948#64 5
abbrev b1948 (s : MachineState) := b1948Sym.res.toState s
theorem b1948_steps (s : MachineState) (p : s.pc=0x1948#64) (valid : b1948Sym.res.obligs s) :
    Steps keygenImage s 4 10 (b1948 s) :=
  symRun_sound b1948Sym b1948At s p valid

def b1958Words : List (BitVec 32) := [0x25813403#32,0x25013483#32,0x24813903#32,0x24013983#32,0x23813a03#32,0x23013a83#32,0x22813b03#32,0x22013b83#32,0x21813c03#32,0x21013c83#32,0x20813d03#32,0x20013d83#32]
theorem b1958At : CodeAt keygenImage 0x1958#64 b1958Words :=
  KGCode.codeAt 598 b1958Words (by decide) (by decide +kernel)
shrincs_block b1958Sym := symRun {noAlias:=true} b1958Words 0x1958#64 13
abbrev b1958 (s : MachineState) := b1958Sym.res.toState s
theorem b1958_steps (s : MachineState) (p : s.pc=0x1958#64) (valid : b1958Sym.res.obligs s) :
    Steps keygenImage s 12 12 (b1958 s) :=
  symRun_sound b1958Sym b1958At s p valid

def b1988Words : List (BitVec 32) := [0x26010113#32,0x00008067#32]
theorem b1988At : CodeAt keygenImage 0x1988#64 b1988Words :=
  KGCode.codeAt 610 b1988Words (by decide) (by decide +kernel)
shrincs_block b1988Sym := symRun {noAlias:=true} b1988Words 0x1988#64 3
abbrev b1988 (s : MachineState) := b1988Sym.res.toState s
theorem b1988_steps (s : MachineState) (p : s.pc=0x1988#64) (valid : b1988Sym.res.obligs s) :
    Steps keygenImage s 2 2 (b1988 s) :=
  symRun_sound b1988Sym b1988At s p valid
#print axioms b1904_steps
end ShrincsGolfCandidate.Caps2833.Signer.KGLayer.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.LimbDivision
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
abbrev W (n:Nat):Word:=.ofNat 64 n
abbrev Q (d r limb:Nat):=nextWord d r limb
abbrev R (d r limb:Nat):=remainder d r limb

theorem pack (hi lo:Nat)(hh:hi<B)(hl:lo<B): ((W hi <<< 32) ||| W lo)=W (hi*B+lo):=by
  simp only [B] at hh hl ⊢
  apply BitVec.eq_of_toNat_eq
  have sm:hi*B+lo<2^64:=by unfold B at *;omega
  have sm':hi*B<2^64:=lt_of_le_of_lt (Nat.le_add_right _ _) sm
  simp only [B] at sm sm'
  simp only [W,BitVec.toNat_or,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : hi<2^64),Nat.mod_eq_of_lt (by omega : lo<2^64),Nat.mod_eq_of_lt sm,
    Nat.mod_eq_of_lt sm']
  simpa only [Nat.shiftLeft_eq,B] using (Nat.shiftLeft_add_eq_or_of_lt (i:=32) (b:=lo) hl hi).symm

theorem lower (v:Word) : v &&& 0xffffffff#64 = W (v.toNat%B):=by
  apply BitVec.eq_of_toNat_eq
  have eq:=Nat.and_two_pow_sub_one_eq_mod v.toNat 32
  change v.toNat &&& 4294967295=(v.toNat%B)%2^64
  rw [Nat.mod_eq_of_lt (by have a:=Nat.mod_lt v.toNat (by decide : 2^32>0);simp only [B];omega)]
  exact eq

theorem down (n:Nat)(sm:n<2^64): W n >>>32=W (n/B):=by
  apply BitVec.eq_of_toNat_eq
  simp only [B] at *
  simp only [W,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt sm,
    Nat.mod_eq_of_lt (by omega : n/2^32<2^64)]

theorem divide64 (n d:Nat) (nz:d≠0)(sm:n<2^64)(small:d<2^64):
    rv64_divu (W n) (W d)=W (n/d):=by
  have ne:W d≠0#64:=by intro eq;have e:=congrArg BitVec.toNat eq;change d%2^64=0 at e;rw [Nat.mod_eq_of_lt small] at e;exact nz e
  have flag:(W d==0#64)=false:=by simpa using ne
  simp only [rv64_divu,flag,Bool.false_eq_true,if_false]
  apply BitVec.eq_of_toNat_eq
  simp only [W,BitVec.toNat_udiv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt sm,Nat.mod_eq_of_lt small,
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self n d) sm)]

theorem quotient (d r x:Nat)(dp:0<d)(db:d<2^31)(rb:r<d)(xb:x<B):
  rv64_divu (W (r*B+x)) (W d)=W (Q d r x):=
  divide64 _ _ (by omega) (by change r*2^32+x<2^64;change x<2^32 at xb;omega) (by omega)

theorem rest (d r x:Nat)(dp:0<d)(db:d<2^31)(rb:r<d)(xb:x<B):
   let q:=Q d r x
   (wordResult .sub ((W x).truncate 32) ((W q*W d).truncate 32)).signExtend 64 = W (R d r x) :=by
  let v:=r*B+x
  let q:=v/d
  let z:=v%d
  have zlt:z<d:=Nat.mod_lt _ dp
  have prod:d*q+z=v:=Nat.div_add_mod v d
  have vl:v<2^64:=by unfold v B at *;omega
  have sm:q*d<2^64:=by rw [Nat.mul_comm q d];omega
  have qlt:q<B:=(step d 0 r x dp rb xb).2.1
  have smallWord:((W x).truncate 32-(W q*W d).truncate 32)=BitVec.ofNat 32 z:=by
    have cut(n:Nat):(W n).truncate 32=BitVec.ofNat 32 n:=by
      apply BitVec.eq_of_toNat_eq;simp only [W,BitVec.truncate,BitVec.toNat_setWidth,BitVec.toNat_ofNat];omega
    have e:=congrArg (BitVec.ofNat 32) prod
    rw [Nat.mul_comm d q] at e
    have links:BitVec.ofNat 32 (q*d)+BitVec.ofNat 32 z=BitVec.ofNat 32 x:=by
      change BitVec.ofNat 32 (q*d+z)=BitVec.ofNat 32 (r*B+x) at e
      rw [BitVec.ofNat_add,BitVec.ofNat_add,BitVec.ofNat_mul r B] at e
      simpa only [show BitVec.ofNat 32 B=0#32 by decide,BitVec.mul_zero,BitVec.zero_add] using e
    rw [cut,show W q*W d=W (q*d) from (BitVec.ofNat_mul _ _).symm,cut,←links]
    simp
  have ms:(BitVec.ofNat 32 z).msb=false:=by rw [BitVec.msb_eq_decide,BitVec.toNat_ofNat];exact decide_eq_false (by omega)
  change (((W x).truncate 32-(W q*W d).truncate 32).signExtend 64)=W z
  rw [smallWord,BitVec.signExtend_eq_setWidth_of_msb_false ms]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat,W];omega
#check quotient
#print axioms rest
end ShrincsGolfCandidate.Caps2833.Signer.LimbDivision
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.LimbDivision
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
theorem cut (n:Nat):(W n).truncate 32=BitVec.ofNat 32 n:=by
  apply BitVec.eq_of_toNat_eq;simp [W,BitVec.truncate,BitVec.toNat_setWidth,BitVec.toNat_ofNat]

theorem signed32 (n:Nat) (lt:n<2^31): (BitVec.ofNat 32 n).signExtend 64=W n:=by
  have ms:=(BitVec.msb_eq_decide (BitVec.ofNat 32 n))
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n<2^32),decide_eq_false (by omega)] at ms
  rw [BitVec.signExtend_eq_setWidth_of_msb_false ms]
  apply BitVec.eq_of_toNat_eq;simp only [W,BitVec.toNat_setWidth,BitVec.toNat_ofNat];omega

theorem upper_quotient (d x:Nat)(dp:2≤d)(db:d<2^31)(xb:x<B):
    BinOp.eval (.w .divu) (W x) (W d)=W (Q d 0 x):=by
  change (wordResult .divu ((W x).truncate 32) ((W d).truncate 32)).signExtend 64=_
  rw [cut,cut]
  have wide:x<2^32:=xb
  have dsmall:d<2^32:=by omega
  have u:x/d<2^31:=by
    apply (Nat.div_lt_iff_lt_mul (by omega)).2
    have e:=Nat.mul_le_mul_left (2^31) dp
    omega
  have ne:BitVec.ofNat 32 d≠0#32:=by intro eq;have e:=congrArg BitVec.toNat eq;change d%2^32=0 at e;rw [Nat.mod_eq_of_lt dsmall] at e;omega
  have v:BitVec.ofNat 32 x/BitVec.ofNat 32 d=BitVec.ofNat 32 (x/d):=by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_udiv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt wide,Nat.mod_eq_of_lt dsmall,Nat.mod_eq_of_lt (by omega : x/d<2^32)]
  simp only [wordResult,if_neg (show BitVec.ofNat 32 d≠(0:BitVec 32) from ne),v,signed32 _ u,Q,nextWord,Nat.zero_mul,Nat.zero_add]

theorem bottom (v x:Nat)(hx:v<B*B)(eq:v%B=x):W v &&& 0xffffffff#64 = W x:=by
  rw [lower];apply congrArg W;rw [←eq];simp only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show v<2^64 from hx)]

theorem rest_low (d r limb:Nat) (input:Word) (dp:0<d)(db:d<2^31)(rb:r<d)(xb:limb<B)
    (lo:input.truncate 32=(W limb).truncate 32):
    BinOp.eval (.w .sub) input (W (Q d r limb)*W d)=W (R d r limb):=by
  change (wordResult .sub (input.truncate 32) _).signExtend 64=_
  rw [lo];exact rest d r limb dp db rb xb

theorem truncate_low (v x:Nat)(eq:v%B=x): (W v).truncate 32=(W x).truncate 32:=by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate,W,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  change v%2^32=x at eq;omega

theorem two_limbs (v:Nat)(vlt:v<2^64):v/B<B ∧ v%B<B ∧ (v/B)*B+v%B=v:=by
  refine ⟨?_,Nat.mod_lt _ (by decide),?_⟩
  · change v/2^32<2^32;omega
  · rw [Nat.mul_comm,Nat.div_add_mod]

theorem quotient_pair (d r a:Nat)(dp:0<d)(small:r<d)(bound:a<B):
  Q d r a<B ∧ R d r a<d:=(step d 0 r a dp small bound).2

#print axioms upper_quotient
end ShrincsGolfCandidate.Caps2833.Signer.LimbDivision
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.LimbDivision
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
abbrev hiWord(s:MachineState):Word:=(s.getReg .x12 <<< 48)|||s.getReg .x13
abbrev firstLimb(s:MachineState):Word:=hiWord s >>>32
abbrev q3w(s:MachineState):Word:=BinOp.eval (.w .divu) (firstLimb s) (s.getReg .x11)
abbrev r3w(s:MachineState):Word:=BinOp.eval (.w .sub) (firstLimb s) (q3w s*s.getReg .x11)
abbrev arg2(s:MachineState):Word:=(r3w s <<<32)|||(s.getReg .x13 &&& s.getReg .x29)
abbrev q2w(s:MachineState):Word:=rv64_divu (arg2 s) (s.getReg .x11)
abbrev r2w(s:MachineState):Word:=BinOp.eval (.w .sub) (s.getReg .x13) (q2w s*s.getReg .x11)

structure Upper (t:MachineState)(d x3 x2:Nat):Prop where
  q3 : t.getReg .x14=W (Q d 0 x3)
  q2 : t.getReg .x12=W (Q d (R d 0 x3) x2)
  r2 : t.getReg .x13=W (R d (R d 0 x3) x2)

theorem upper (s:MachineState)(pc:s.pc=0x1b14#64)(d x3 x2:Nat)(min:2≤d)(small:d<2^31)(c3:x3<B)(c2:x2<B)
    (hi:hiWord s=W (x3*B+x2))(nx:s.getReg .x13 &&& 0xffffffff#64=W x2)
    (lo:(s.getReg .x13).truncate 32=(W x2).truncate 32)(den:s.getReg .x11=W d)(mask:s.getReg .x29=0xffffffff#64):
    Steps signImage s 12 24 (b1b14 s) ∧ (b1b14 s).pc=0x1b44#64 ∧ Upper (b1b14 s) d x3 x2:=by
  have sm:x3*B+x2<2^64:=by change x3<2^32 at c3; change x2<2^32 at c2;change x3*2^32+x2<2^64;omega
  have head:firstLimb s=W x3:=by rw [firstLimb,hi,down _ sm,Nat.mul_comm x3 B,Nat.mul_add_div (by decide : B>0),Nat.div_eq_of_lt c2,Nat.add_zero]
  have aq:q3w s=W (Q d 0 x3):=by rw [q3w,head,den,upper_quotient d x3 min small c3]
  have ar:r3w s=W (R d 0 x3):=by
    rw [r3w,head,den,aq]
    exact rest_low d 0 x3 _ (by omega) small (by omega) c3 rfl
  have rlt: R d 0 x3<d:=(quotient_pair d 0 x3 (by omega) (by omega) c3).2
  have arg:arg2 s=W (R d 0 x3*B+x2):=by
    rw [arg2,ar,mask,nx,pack _ _ (by change R d 0 x3<2^32;omega) c2]
  have bq:q2w s=W (Q d (R d 0 x3) x2):=by
    rw [q2w,arg,den,quotient d _ x2 (by omega) small rlt c2]
  have br:r2w s=W (R d (R d 0 x3) x2):=by
    rw [r2w,bq,den];exact rest_low _ _ _ _ (by omega) small rlt c2 lo
  exact ⟨b1b14_steps s pc (by trivial),rfl,aq,bq,br⟩
#print axioms upper
end ShrincsGolfCandidate.Caps2833.Signer.LimbDivision
end
