import ShrincsGolfCandidate.Caps2833.Verify.Code
import ShrincsGolfCandidate.F5_2871.Machine.RvTactic

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.InnerBlocks.Block
open ShrincsGolfCandidate.Caps2833.Verify
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b2b84Words : List (BitVec 32) := [0xfff08513#32,0x02013b03#32,0xf00b0b13#32,0xf00e0e13#32,0x001b0937#32,0x42008863#32]
theorem b2b84At : CodeAt verifyImage 0x2b84#64 b2b84Words :=
  Code.codeAt 1761 b2b84Words (by decide) (by decide +kernel)
shrincs_block b2b84Sym := symRun {noAlias:=true} b2b84Words 0x2b84#64 7
abbrev b2b84 (s : MachineState) := b2b84Sym.res.toState s
theorem b2b84_steps (s : MachineState) (p : s.pc=0x2b84#64) (valid : b2b84Sym.res.obligs s) :
    Steps verifyImage s 6 6 (b2b84 s) :=
  symRun_sound b2b84Sym b2b84At s p valid

def b2b9cWords : List (BitVec 32) := [0xf304e583#32]
theorem b2b9cAt : CodeAt verifyImage 0x2b9c#64 b2b9cWords :=
  Code.codeAt 1767 b2b9cWords (by decide) (by decide +kernel)
def b2b9c (s : MachineState) := (s.setReg .x11 (LoadKind.read s (s.getReg .x9+signExtend12 3888#12) .wu)).setPC (s.pc+4)
theorem b2b9c_steps (s : MachineState) (p : s.pc=0x2b9c#64) (valid : accessValid (s.getReg .x9+signExtend12 3888#12) 4=true) :
    Steps verifyImage s 1 1 (b2b9c s) := by
  have hf : fetch verifyImage s=some (.base (.LWU .x11 .x9 3888#12)) := (CodeAt.fetch b2b9cAt s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x11 .x9 3888#12))=some (.load .wu .x11 .x9 (signExtend12 3888#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2ba0Words : List (BitVec 32) := [0x00050093#32,0x00c00513#32,0x02a58533#32,0x01013583#32,0x001585b3#32,0x00a58533#32]
theorem b2ba0At : CodeAt verifyImage 0x2ba0#64 b2ba0Words :=
  Code.codeAt 1768 b2ba0Words (by decide) (by decide +kernel)
shrincs_block b2ba0Sym := symRun {noAlias:=true} b2ba0Words 0x2ba0#64 7
abbrev b2ba0 (s : MachineState) := b2ba0Sym.res.toState s
theorem b2ba0_steps (s : MachineState) (p : s.pc=0x2ba0#64) (valid : b2ba0Sym.res.obligs s) :
    Steps verifyImage s 6 9 (b2ba0 s) :=
  symRun_sound b2ba0Sym b2ba0At s p valid

def b2bb8Words : List (BitVec 32) := [0x00054503#32]
theorem b2bb8At : CodeAt verifyImage 0x2bb8#64 b2bb8Words :=
  Code.codeAt 1774 b2bb8Words (by decide) (by decide +kernel)
def b2bb8 (s : MachineState) := (s.setReg .x10 (LoadKind.read s (s.getReg .x10+signExtend12 0#12) .bu)).setPC (s.pc+4)
theorem b2bb8_steps (s : MachineState) (p : s.pc=0x2bb8#64) (valid : accessValid (s.getReg .x10+signExtend12 0#12) 1=true) :
    Steps verifyImage s 1 1 (b2bb8 s) := by
  have hf : fetch verifyImage s=some (.base (.LBU .x10 .x10 0#12)) := (CodeAt.fetch b2bb8At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LBU .x10 .x10 0#12))=some (.load .bu .x10 .x10 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2bbcWords : List (BitVec 32) := [0x00209593#32,0x00158eb3#32,0x01813603#32,0x00ce8eb3#32,0x00251413#32,0x00813603#32,0x00a60533#32,0x00850433#32]
theorem b2bbcAt : CodeAt verifyImage 0x2bbc#64 b2bbcWords :=
  Code.codeAt 1775 b2bbcWords (by decide) (by decide +kernel)
shrincs_block b2bbcSym := symRun {noAlias:=true} b2bbcWords 0x2bbc#64 9
abbrev b2bbc (s : MachineState) := b2bbcSym.res.toState s
theorem b2bbc_steps (s : MachineState) (p : s.pc=0x2bbc#64) (valid : b2bbcSym.res.obligs s) :
    Steps verifyImage s 8 8 (b2bbc s) :=
  symRun_sound b2bbcSym b2bbcAt s p valid

def b2bdcWords : List (BitVec 32) := [0xff508513#32,0x00153f93#32,0x012585b3#32]
theorem b2bdcAt : CodeAt verifyImage 0x2bdc#64 b2bdcWords :=
  Code.codeAt 1783 b2bdcWords (by decide) (by decide +kernel)
shrincs_block b2bdcSym := symRun {noAlias:=true} b2bdcWords 0x2bdc#64 4
abbrev b2bdc (s : MachineState) := b2bdcSym.res.toState s
theorem b2bdc_steps (s : MachineState) (p : s.pc=0x2bdc#64) (valid : b2bdcSym.res.obligs s) :
    Steps verifyImage s 3 3 (b2bdc s) :=
  symRun_sound b2bdcSym b2bdcAt s p valid

def b2be8Words : List (BitVec 32) := [0x00c5ed03#32]
theorem b2be8At : CodeAt verifyImage 0x2be8#64 b2be8Words :=
  Code.codeAt 1786 b2be8Words (by decide) (by decide +kernel)
def b2be8 (s : MachineState) := (s.setReg .x26 (LoadKind.read s (s.getReg .x11+signExtend12 12#12) .wu)).setPC (s.pc+4)
theorem b2be8_steps (s : MachineState) (p : s.pc=0x2be8#64) (valid : accessValid (s.getReg .x11+signExtend12 12#12) 4=true) :
    Steps verifyImage s 1 1 (b2be8 s) := by
  have hf : fetch verifyImage s=some (.base (.LWU .x26 .x11 12#12)) := (CodeAt.fetch b2be8At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x26 .x11 12#12))=some (.load .wu .x26 .x11 (signExtend12 12#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2becWords : List (BitVec 32) := [0x06c5e503#32]
theorem b2becAt : CodeAt verifyImage 0x2bec#64 b2becWords :=
  Code.codeAt 1787 b2becWords (by decide) (by decide +kernel)
def b2bec (s : MachineState) := (s.setReg .x10 (LoadKind.read s (s.getReg .x11+signExtend12 108#12) .wu)).setPC (s.pc+4)
theorem b2bec_steps (s : MachineState) (p : s.pc=0x2bec#64) (valid : accessValid (s.getReg .x11+signExtend12 108#12) 4=true) :
    Steps verifyImage s 1 1 (b2bec s) := by
  have hf : fetch verifyImage s=some (.base (.LWU .x10 .x11 108#12)) := (CodeAt.fetch b2becAt s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x10 .x11 108#12))=some (.load .wu .x10 .x11 (signExtend12 108#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2bf0Words : List (BitVec 32) := [0x00400613#32,0x41f60f33#32]
theorem b2bf0At : CodeAt verifyImage 0x2bf0#64 b2bf0Words :=
  Code.codeAt 1788 b2bf0Words (by decide) (by decide +kernel)
shrincs_block b2bf0Sym := symRun {noAlias:=true} b2bf0Words 0x2bf0#64 3
abbrev b2bf0 (s : MachineState) := b2bf0Sym.res.toState s
theorem b2bf0_steps (s : MachineState) (p : s.pc=0x2bf0#64) (valid : b2bf0Sym.res.obligs s) :
    Steps verifyImage s 2 2 (b2bf0 s) :=
  symRun_sound b2bf0Sym b2bf0At s p valid

def b2bf8Words : List (BitVec 32) := [0x03c5e303#32]
theorem b2bf8At : CodeAt verifyImage 0x2bf8#64 b2bf8Words :=
  Code.codeAt 1790 b2bf8Words (by decide) (by decide +kernel)
def b2bf8 (s : MachineState) := (s.setReg .x6 (LoadKind.read s (s.getReg .x11+signExtend12 60#12) .wu)).setPC (s.pc+4)
theorem b2bf8_steps (s : MachineState) (p : s.pc=0x2bf8#64) (valid : accessValid (s.getReg .x11+signExtend12 60#12) 4=true) :
    Steps verifyImage s 1 1 (b2bf8 s) := by
  have hf : fetch verifyImage s=some (.base (.LWU .x6 .x11 60#12)) := (CodeAt.fetch b2bf8At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x6 .x11 60#12))=some (.load .wu .x6 .x11 (signExtend12 60#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl
#print axioms b2b84_steps
end ShrincsGolfCandidate.Caps2833.Forest.InnerBlocks.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.InnerBlocks.Block
open ShrincsGolfCandidate.Caps2833.Verify
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b2bfcWords : List (BitVec 32) := [0x00cd1d13#32,0x03550933#32,0x0000851b#32,0x001905b7#32,0x00b90933#32,0x00b00593#32]
theorem b2bfcAt : CodeAt verifyImage 0x2bfc#64 b2bfcWords :=
  Code.codeAt 1791 b2bfcWords (by decide) (by decide +kernel)
shrincs_block b2bfcSym := symRun {noAlias:=true} b2bfcWords 0x2bfc#64 7
abbrev b2bfc (s : MachineState) := b2bfcSym.res.toState s
theorem b2bfc_steps (s : MachineState) (p : s.pc=0x2bfc#64) (valid : b2bfcSym.res.obligs s) :
    Steps verifyImage s 6 9 (b2bfc s) :=
  symRun_sound b2bfcSym b2bfcAt s p valid

def b2c14Words : List (BitVec 32) := [0x03613023#32,0x00b50663#32]
theorem b2c14At : CodeAt verifyImage 0x2c14#64 b2c14Words :=
  Code.codeAt 1797 b2c14Words (by decide) (by decide +kernel)
shrincs_block b2c14Sym := symRun {noAlias:=true} b2c14Words 0x2c14#64 3
abbrev b2c14 (s : MachineState) := b2c14Sym.res.toState s
theorem b2c14_steps (s : MachineState) (p : s.pc=0x2c14#64) (valid : b2c14Sym.res.obligs s) :
    Steps verifyImage s 2 2 (b2c14 s) :=
  symRun_sound b2c14Sym b2c14At s p valid

def b2c1cWords : List (BitVec 32) := [0x00500593#32,0x0cb51263#32]
theorem b2c1cAt : CodeAt verifyImage 0x2c1c#64 b2c1cWords :=
  Code.codeAt 1799 b2c1cWords (by decide) (by decide +kernel)
shrincs_block b2c1cSym := symRun {noAlias:=true} b2c1cWords 0x2c1c#64 3
abbrev b2c1c (s : MachineState) := b2c1cSym.res.toState s
theorem b2c1c_steps (s : MachineState) (p : s.pc=0x2c1c#64) (valid : b2c1cSym.res.obligs s) :
    Steps verifyImage s 2 2 (b2c1c s) :=
  symRun_sound b2c1cSym b2c1cAt s p valid

def b2c24Words : List (BitVec 32) := [0x01e40533#32]
theorem b2c24At : CodeAt verifyImage 0x2c24#64 b2c24Words :=
  Code.codeAt 1801 b2c24Words (by decide) (by decide +kernel)
shrincs_block b2c24Sym := symRun {noAlias:=true} b2c24Words 0x2c24#64 2
abbrev b2c24 (s : MachineState) := b2c24Sym.res.toState s
theorem b2c24_steps (s : MachineState) (p : s.pc=0x2c24#64) (valid : b2c24Sym.res.obligs s) :
    Steps verifyImage s 1 1 (b2c24 s) :=
  symRun_sound b2c24Sym b2c24At s p valid

def b2c28Words : List (BitVec 32) := [0x00054383#32]
theorem b2c28At : CodeAt verifyImage 0x2c28#64 b2c28Words :=
  Code.codeAt 1802 b2c28Words (by decide) (by decide +kernel)
def b2c28 (s : MachineState) := (s.setReg .x7 (LoadKind.read s (s.getReg .x10+signExtend12 0#12) .bu)).setPC (s.pc+4)
theorem b2c28_steps (s : MachineState) (p : s.pc=0x2c28#64) (valid : accessValid (s.getReg .x10+signExtend12 0#12) 1=true) :
    Steps verifyImage s 1 1 (b2c28 s) := by
  have hf : fetch verifyImage s=some (.base (.LBU .x7 .x10 0#12)) := (CodeAt.fetch b2c28At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LBU .x7 .x10 0#12))=some (.load .bu .x7 .x10 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2c2cWords : List (BitVec 32) := [0x01ee8533#32]
theorem b2c2cAt : CodeAt verifyImage 0x2c2c#64 b2c2cWords :=
  Code.codeAt 1803 b2c2cWords (by decide) (by decide +kernel)
shrincs_block b2c2cSym := symRun {noAlias:=true} b2c2cWords 0x2c2c#64 2
abbrev b2c2c (s : MachineState) := b2c2cSym.res.toState s
theorem b2c2c_steps (s : MachineState) (p : s.pc=0x2c2c#64) (valid : b2c2cSym.res.obligs s) :
    Steps verifyImage s 1 1 (b2c2c s) :=
  symRun_sound b2c2cSym b2c2cAt s p valid

def b2c30Words : List (BitVec 32) := [0x00054983#32]
theorem b2c30At : CodeAt verifyImage 0x2c30#64 b2c30Words :=
  Code.codeAt 1804 b2c30Words (by decide) (by decide +kernel)
def b2c30 (s : MachineState) := (s.setReg .x19 (LoadKind.read s (s.getReg .x10+signExtend12 0#12) .bu)).setPC (s.pc+4)
theorem b2c30_steps (s : MachineState) (p : s.pc=0x2c30#64) (valid : accessValid (s.getReg .x10+signExtend12 0#12) 1=true) :
    Steps verifyImage s 1 1 (b2c30 s) := by
  have hf : fetch verifyImage s=some (.base (.LBU .x19 .x10 0#12)) := (CodeAt.fetch b2c30At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LBU .x19 .x10 0#12))=some (.load .bu .x19 .x10 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2c34Words : List (BitVec 32) := [0x00093583#32,0x00893603#32,0x01093503#32,0x413382b3#32,0x0a72f663#32]
theorem b2c34At : CodeAt verifyImage 0x2c34#64 b2c34Words :=
  Code.codeAt 1805 b2c34Words (by decide) (by decide +kernel)
shrincs_block b2c34Sym := symRun {noAlias:=true} b2c34Words 0x2c34#64 6
abbrev b2c34 (s : MachineState) := b2c34Sym.res.toState s
theorem b2c34_steps (s : MachineState) (p : s.pc=0x2c34#64) (valid : b2c34Sym.res.obligs s) :
    Steps verifyImage s 5 5 (b2c34 s) :=
  symRun_sound b2c34Sym b2c34At s p valid

def b2c48Words : List (BitVec 32) := [0x01431393#32,0x02029293#32,0x0082da13#32,0x007b03b3#32,0x01a383b3#32,0x01438a33#32,0x010003b7#32]
theorem b2c48At : CodeAt verifyImage 0x2c48#64 b2c48Words :=
  Code.codeAt 1810 b2c48Words (by decide) (by decide +kernel)
shrincs_block b2c48Sym := symRun {noAlias:=true} b2c48Words 0x2c48#64 8
abbrev b2c48 (s : MachineState) := b2c48Sym.res.toState s
theorem b2c48_steps (s : MachineState) (p : s.pc=0x2c48#64) (valid : b2c48Sym.res.obligs s) :
    Steps verifyImage s 7 7 (b2c48 s) :=
  symRun_sound b2c48Sym b2c48At s p valid

def b2ce0Words : List (BitVec 32) := [0x0100006f#32]
theorem b2ce0At : CodeAt verifyImage 0x2ce0#64 b2ce0Words :=
  Code.codeAt 1848 b2ce0Words (by decide) (by decide +kernel)
shrincs_block b2ce0Sym := symRun {noAlias:=true} b2ce0Words 0x2ce0#64 2
abbrev b2ce0 (s : MachineState) := b2ce0Sym.res.toState s
theorem b2ce0_steps (s : MachineState) (p : s.pc=0x2ce0#64) (valid : b2ce0Sym.res.obligs s) :
    Steps verifyImage s 1 1 (b2ce0 s) :=
  symRun_sound b2ce0Sym b2ce0At s p valid
#print axioms b2bfc_steps
end ShrincsGolfCandidate.Caps2833.Forest.InnerBlocks.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.InnerBlocks.Block
open ShrincsGolfCandidate.Caps2833.Verify
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b2ce4Words : List (BitVec 32) := [0x00000513#32,0x00000613#32,0x00000593#32]
theorem b2ce4At : CodeAt verifyImage 0x2ce4#64 b2ce4Words :=
  Code.codeAt 1849 b2ce4Words (by decide) (by decide +kernel)
shrincs_block b2ce4Sym := symRun {noAlias:=true} b2ce4Words 0x2ce4#64 4
abbrev b2ce4 (s : MachineState) := b2ce4Sym.res.toState s
theorem b2ce4_steps (s : MachineState) (p : s.pc=0x2ce4#64) (valid : b2ce4Sym.res.obligs s) :
    Steps verifyImage s 3 3 (b2ce4 s) :=
  symRun_sound b2ce4Sym b2ce4At s p valid

def b2cf0Words : List (BitVec 32) := [0x00809293#32,0x005d0a33#32,0x01431293#32,0x005a02b3#32,0x00828293#32]
theorem b2cf0At : CodeAt verifyImage 0x2cf0#64 b2cf0Words :=
  Code.codeAt 1852 b2cf0Words (by decide) (by decide +kernel)
shrincs_block b2cf0Sym := symRun {noAlias:=true} b2cf0Words 0x2cf0#64 6
abbrev b2cf0 (s : MachineState) := b2cf0Sym.res.toState s
theorem b2cf0_steps (s : MachineState) (p : s.pc=0x2cf0#64) (valid : b2cf0Sym.res.obligs s) :
    Steps verifyImage s 5 5 (b2cf0 s) :=
  symRun_sound b2cf0Sym b2cf0At s p valid

def b2da8Words : List (BitVec 32) := [0x00080293#32,0x00070993#32,0x00078393#32]
theorem b2da8At : CodeAt verifyImage 0x2da8#64 b2da8Words :=
  Code.codeAt 1898 b2da8Words (by decide) (by decide +kernel)
shrincs_block b2da8Sym := symRun {noAlias:=true} b2da8Words 0x2da8#64 4
abbrev b2da8 (s : MachineState) := b2da8Sym.res.toState s
theorem b2da8_steps (s : MachineState) (p : s.pc=0x2da8#64) (valid : b2da8Sym.res.obligs s) :
    Steps verifyImage s 3 3 (b2da8 s) :=
  symRun_sound b2da8Sym b2da8At s p valid

def b2db4Words : List (BitVec 32) := [0x014b1713#32,0x00ea0733#32,0x001fd79b#32,0x01779793#32,0x00f70733#32]
theorem b2db4At : CodeAt verifyImage 0x2db4#64 b2db4Words :=
  Code.codeAt 1901 b2db4Words (by decide) (by decide +kernel)
shrincs_block b2db4Sym := symRun {noAlias:=true} b2db4Words 0x2db4#64 6
abbrev b2db4 (s : MachineState) := b2db4Sym.res.toState s
theorem b2db4_steps (s : MachineState) (p : s.pc=0x2db4#64) (valid : b2db4Sym.res.obligs s) :
    Steps verifyImage s 5 5 (b2db4 s) :=
  symRun_sound b2db4Sym b2db4At s p valid

def b2e48Words : List (BitVec 32) := [0x01640533#32]
theorem b2e48At : CodeAt verifyImage 0x2e48#64 b2e48Words :=
  Code.codeAt 1938 b2e48Words (by decide) (by decide +kernel)
shrincs_block b2e48Sym := symRun {noAlias:=true} b2e48Words 0x2e48#64 2
abbrev b2e48 (s : MachineState) := b2e48Sym.res.toState s
theorem b2e48_steps (s : MachineState) (p : s.pc=0x2e48#64) (valid : b2e48Sym.res.obligs s) :
    Steps verifyImage s 1 1 (b2e48 s) :=
  symRun_sound b2e48Sym b2e48At s p valid

def b2e4cWords : List (BitVec 32) := [0x00054383#32]
theorem b2e4cAt : CodeAt verifyImage 0x2e4c#64 b2e4cWords :=
  Code.codeAt 1939 b2e4cWords (by decide) (by decide +kernel)
def b2e4c (s : MachineState) := (s.setReg .x7 (LoadKind.read s (s.getReg .x10+signExtend12 0#12) .bu)).setPC (s.pc+4)
theorem b2e4c_steps (s : MachineState) (p : s.pc=0x2e4c#64) (valid : accessValid (s.getReg .x10+signExtend12 0#12) 1=true) :
    Steps verifyImage s 1 1 (b2e4c s) := by
  have hf : fetch verifyImage s=some (.base (.LBU .x7 .x10 0#12)) := (CodeAt.fetch b2e4cAt s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LBU .x7 .x10 0#12))=some (.load .bu .x7 .x10 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2e50Words : List (BitVec 32) := [0x416f053b#32,0x00a35fbb#32,0x08038863#32]
theorem b2e50At : CodeAt verifyImage 0x2e50#64 b2e50Words :=
  Code.codeAt 1940 b2e50Words (by decide) (by decide +kernel)
shrincs_block b2e50Sym := symRun {noAlias:=true} b2e50Words 0x2e50#64 4
abbrev b2e50 (s : MachineState) := b2e50Sym.res.toState s
theorem b2e50_steps (s : MachineState) (p : s.pc=0x2e50#64) (valid : b2e50Sym.res.obligs s) :
    Steps verifyImage s 3 3 (b2e50 s) :=
  symRun_sound b2e50Sym b2e50At s p valid

def b2e5cWords : List (BitVec 32) := [0x020f9513#32,0x00955513#32,0x00ad0c33#32,0x00038993#32]
theorem b2e5cAt : CodeAt verifyImage 0x2e5c#64 b2e5cWords :=
  Code.codeAt 1943 b2e5cWords (by decide) (by decide +kernel)
shrincs_block b2e5cSym := symRun {noAlias:=true} b2e5cWords 0x2e5c#64 5
abbrev b2e5c (s : MachineState) := b2e5cSym.res.toState s
theorem b2e5c_steps (s : MachineState) (p : s.pc=0x2e5c#64) (valid : b2e5cSym.res.obligs s) :
    Steps verifyImage s 4 4 (b2e5c s) :=
  symRun_sound b2e5cSym b2e5cAt s p valid

def b2ee8Words : List (BitVec 32) := [0x035b0533#32,0x00a90533#32,0x016e85b3#32]
theorem b2ee8At : CodeAt verifyImage 0x2ee8#64 b2ee8Words :=
  Code.codeAt 1978 b2ee8Words (by decide) (by decide +kernel)
shrincs_block b2ee8Sym := symRun {noAlias:=true} b2ee8Words 0x2ee8#64 4
abbrev b2ee8 (s : MachineState) := b2ee8Sym.res.toState s
theorem b2ee8_steps (s : MachineState) (p : s.pc=0x2ee8#64) (valid : b2ee8Sym.res.obligs s) :
    Steps verifyImage s 3 6 (b2ee8 s) :=
  symRun_sound b2ee8Sym b2ee8At s p valid

def b2ef4Words : List (BitVec 32) := [0x0005cc03#32]
theorem b2ef4At : CodeAt verifyImage 0x2ef4#64 b2ef4Words :=
  Code.codeAt 1981 b2ef4Words (by decide) (by decide +kernel)
def b2ef4 (s : MachineState) := (s.setReg .x24 (LoadKind.read s (s.getReg .x11+signExtend12 0#12) .bu)).setPC (s.pc+4)
theorem b2ef4_steps (s : MachineState) (p : s.pc=0x2ef4#64) (valid : accessValid (s.getReg .x11+signExtend12 0#12) 1=true) :
    Steps verifyImage s 1 1 (b2ef4 s) := by
  have hf : fetch verifyImage s=some (.base (.LBU .x24 .x11 0#12)) := (CodeAt.fetch b2ef4At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LBU .x24 .x11 0#12))=some (.load .bu .x24 .x11 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl
#print axioms b2ce4_steps
end ShrincsGolfCandidate.Caps2833.Forest.InnerBlocks.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.InnerBlocks.Block
open ShrincsGolfCandidate.Caps2833.Verify
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b2ef8Words : List (BitVec 32) := [0x00053583#32,0x00853603#32,0x01053503#32]
theorem b2ef8At : CodeAt verifyImage 0x2ef8#64 b2ef8Words :=
  Code.codeAt 1982 b2ef8Words (by decide) (by decide +kernel)
shrincs_block b2ef8Sym := symRun {noAlias:=true} b2ef8Words 0x2ef8#64 4
abbrev b2ef8 (s : MachineState) := b2ef8Sym.res.toState s
theorem b2ef8_steps (s : MachineState) (p : s.pc=0x2ef8#64) (valid : b2ef8Sym.res.obligs s) :
    Steps verifyImage s 3 3 (b2ef8 s) :=
  symRun_sound b2ef8Sym b2ef8At s p valid

def b2f04Words : List (BitVec 32) := [0x418382b3#32,0x0872fe63#32]
theorem b2f04At : CodeAt verifyImage 0x2f04#64 b2f04Words :=
  Code.codeAt 1985 b2f04Words (by decide) (by decide +kernel)
shrincs_block b2f04Sym := symRun {noAlias:=true} b2f04Words 0x2f04#64 3
abbrev b2f04 (s : MachineState) := b2f04Sym.res.toState s
theorem b2f04_steps (s : MachineState) (p : s.pc=0x2f04#64) (valid : b2f04Sym.res.obligs s) :
    Steps verifyImage s 2 2 (b2f04 s) :=
  symRun_sound b2f04Sym b2f04At s p valid

def b2f0cWords : List (BitVec 32) := [0x001fc393#32,0x02039393#32,0x0093d393#32,0x02029293#32,0x0042d993#32,0x007d03b3#32,0x013389b3#32]
theorem b2f0cAt : CodeAt verifyImage 0x2f0c#64 b2f0cWords :=
  Code.codeAt 1987 b2f0cWords (by decide) (by decide +kernel)
shrincs_block b2f0cSym := symRun {noAlias:=true} b2f0cWords 0x2f0c#64 8
abbrev b2f0c (s : MachineState) := b2f0cSym.res.toState s
theorem b2f0c_steps (s : MachineState) (p : s.pc=0x2f0c#64) (valid : b2f0cSym.res.obligs s) :
    Steps verifyImage s 7 7 (b2f0c s) :=
  symRun_sound b2f0cSym b2f0cAt s p valid

def b2fa4Words : List (BitVec 32) := [0x001ff293#32,0xe00280e3#32]
theorem b2fa4At : CodeAt verifyImage 0x2fa4#64 b2fa4Words :=
  Code.codeAt 2025 b2fa4Words (by decide) (by decide +kernel)
shrincs_block b2fa4Sym := symRun {noAlias:=true} b2fa4Words 0x2fa4#64 3
abbrev b2fa4 (s : MachineState) := b2fa4Sym.res.toState s
theorem b2fa4_steps (s : MachineState) (p : s.pc=0x2fa4#64) (valid : b2fa4Sym.res.obligs s) :
    Steps verifyImage s 2 2 (b2fa4 s) :=
  symRun_sound b2fa4Sym b2fa4At s p valid

def b2facWords : List (BitVec 32) := [0x00058293#32,0x00060993#32,0x00050393#32,0x00078513#32,0x00070613#32,0x00080593#32,0xdf1ff06f#32]
theorem b2facAt : CodeAt verifyImage 0x2fac#64 b2facWords :=
  Code.codeAt 2027 b2facWords (by decide) (by decide +kernel)
shrincs_block b2facSym := symRun {noAlias:=true} b2facWords 0x2fac#64 8
abbrev b2fac (s : MachineState) := b2facSym.res.toState s
theorem b2fac_steps (s : MachineState) (p : s.pc=0x2fac#64) (valid : b2facSym.res.obligs s) :
    Steps verifyImage s 7 7 (b2fac s) :=
  symRun_sound b2facSym b2facAt s p valid
#print axioms b2ef8_steps
end ShrincsGolfCandidate.Caps2833.Forest.InnerBlocks.Block
end
