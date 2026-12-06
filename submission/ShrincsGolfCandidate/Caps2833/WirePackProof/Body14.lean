import ShrincsGolfCandidate.Caps2833.Signer.Code
import ShrincsGolfCandidate.F5_2871.Machine.RvTactic
import ShrincsGolfCandidate.Caps2833.WirePackProof.Body00

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b2c5cWords : List (BitVec 32) := [0x07016b03#32]
theorem b2c5cAt : CodeAt signImage 0x2c5c#64 b2c5cWords :=
  Code.codeAt 1815 b2c5cWords (by decide) (by decide +kernel)
def b2c5c (s : MachineState) := (s.setReg .x22 (LoadKind.read s (s.getReg .x2+signExtend12 112#12) .wu)).setPC (s.pc+4)
theorem b2c5c_steps (s : MachineState) (p : s.pc=0x2c5c#64) (valid : accessValid (s.getReg .x2+signExtend12 112#12) 4=true) :
    Steps signImage s 1 1 (b2c5c s) := by
  have hf : fetch signImage s=some (.base (.LWU .x22 .x2 112#12)) := (CodeAt.fetch b2c5cAt s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x22 .x2 112#12))=some (.load .wu .x22 .x2 (signExtend12 112#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2c60Words : List (BitVec 32) := [0x020edb93#32,0x001c0c13#32,0x004c8c93#32,0xff6c60e3#32]
theorem b2c60At : CodeAt signImage 0x2c60#64 b2c60Words :=
  Code.codeAt 1816 b2c60Words (by decide) (by decide +kernel)
shrincs_block b2c60Sym := symRun {noAlias:=true} b2c60Words 0x2c60#64 5
abbrev b2c60 (s : MachineState) := b2c60Sym.res.toState s
theorem b2c60_steps (s : MachineState) (p : s.pc=0x2c60#64) (valid : b2c60Sym.res.obligs s) :
    Steps signImage s 4 4 (b2c60 s) :=
  symRun_sound b2c60Sym b2c60At s p valid

def b2c70Words : List (BitVec 32) := [0x000b8e63#32]
theorem b2c70At : CodeAt signImage 0x2c70#64 b2c70Words :=
  Code.codeAt 1820 b2c70Words (by decide) (by decide +kernel)
shrincs_block b2c70Sym := symRun {noAlias:=true} b2c70Words 0x2c70#64 2
abbrev b2c70 (s : MachineState) := b2c70Sym.res.toState s
theorem b2c70_steps (s : MachineState) (p : s.pc=0x2c70#64) (valid : b2c70Sym.res.obligs s) :
    Steps signImage s 1 1 (b2c70 s) :=
  symRun_sound b2c70Sym b2c70At s p valid

def b2c74Words : List (BitVec 32) := [0x001b0e93#32]
theorem b2c74At : CodeAt signImage 0x2c74#64 b2c74Words :=
  Code.codeAt 1821 b2c74Words (by decide) (by decide +kernel)
shrincs_block b2c74Sym := symRun {noAlias:=true} b2c74Words 0x2c74#64 2
abbrev b2c74 (s : MachineState) := b2c74Sym.res.toState s
theorem b2c74_steps (s : MachineState) (p : s.pc=0x2c74#64) (valid : b2c74Sym.res.obligs s) :
    Steps signImage s 1 1 (b2c74 s) :=
  symRun_sound b2c74Sym b2c74At s p valid

def b2c78Words : List (BitVec 32) := [0x07d12823#32]
theorem b2c78At : CodeAt signImage 0x2c78#64 b2c78Words :=
  Code.codeAt 1822 b2c78Words (by decide) (by decide +kernel)
def b2c78 (s : MachineState) := (StoreKind.write s (s.getReg .x2+signExtend12 112#12) (s.getReg .x29) .w).setPC (s.pc+4)
theorem b2c78_steps (s : MachineState) (p : s.pc=0x2c78#64) (valid : accessValid (s.getReg .x2+signExtend12 112#12) 4=true) :
    Steps signImage s 1 1 (b2c78 s) := by
  have hf : fetch signImage s=some (.base (.SW .x2 .x29 112#12)) := (CodeAt.fetch b2c78At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SW .x2 .x29 112#12))=some (.store .w .x2 .x29 (signExtend12 112#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl

def b2c7cWords : List (BitVec 32) := [0x002b1b13#32,0x016e0b33#32]
theorem b2c7cAt : CodeAt signImage 0x2c7c#64 b2c7cWords :=
  Code.codeAt 1823 b2c7cWords (by decide) (by decide +kernel)
shrincs_block b2c7cSym := symRun {noAlias:=true} b2c7cWords 0x2c7c#64 3
abbrev b2c7c (s : MachineState) := b2c7cSym.res.toState s
theorem b2c7c_steps (s : MachineState) (p : s.pc=0x2c7c#64) (valid : b2c7cSym.res.obligs s) :
    Steps signImage s 2 2 (b2c7c s) :=
  symRun_sound b2c7cSym b2c7cAt s p valid

def b2c84Words : List (BitVec 32) := [0x017b2023#32]
theorem b2c84At : CodeAt signImage 0x2c84#64 b2c84Words :=
  Code.codeAt 1825 b2c84Words (by decide) (by decide +kernel)
def b2c84 (s : MachineState) := (StoreKind.write s (s.getReg .x22+signExtend12 0#12) (s.getReg .x23) .w).setPC (s.pc+4)
theorem b2c84_steps (s : MachineState) (p : s.pc=0x2c84#64) (valid : accessValid (s.getReg .x22+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b2c84 s) := by
  have hf : fetch signImage s=some (.base (.SW .x22 .x23 0#12)) := (CodeAt.fetch b2c84At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SW .x22 .x23 0#12))=some (.store .w .x22 .x23 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl

def b2c88Words : List (BitVec 32) := [0x07012b03#32]
theorem b2c88At : CodeAt signImage 0x2c88#64 b2c88Words :=
  Code.codeAt 1826 b2c88Words (by decide) (by decide +kernel)
def b2c88 (s : MachineState) := (s.setReg .x22 (LoadKind.read s (s.getReg .x2+signExtend12 112#12) .w)).setPC (s.pc+4)
theorem b2c88_steps (s : MachineState) (p : s.pc=0x2c88#64) (valid : accessValid (s.getReg .x2+signExtend12 112#12) 4=true) :
    Steps signImage s 1 1 (b2c88 s) := by
  have hf : fetch signImage s=some (.base (.LW .x22 .x2 112#12)) := (CodeAt.fetch b2c88At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LW .x22 .x2 112#12))=some (.load .w .x22 .x2 (signExtend12 112#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2c8cWords : List (BitVec 32) := [0x000b0b1b#32,0x300b0663#32]
theorem b2c8cAt : CodeAt signImage 0x2c8c#64 b2c8cWords :=
  Code.codeAt 1827 b2c8cWords (by decide) (by decide +kernel)
shrincs_block b2c8cSym := symRun {noAlias:=true} b2c8cWords 0x2c8c#64 3
abbrev b2c8c (s : MachineState) := b2c8cSym.res.toState s
theorem b2c8c_steps (s : MachineState) (p : s.pc=0x2c8c#64) (valid : b2c8cSym.res.obligs s) :
    Steps signImage s 2 2 (b2c8c s) :=
  symRun_sound b2c8cSym b2c8cAt s p valid

def b2c94Words : List (BitVec 32) := [0x0005ea83#32]
theorem b2c94At : CodeAt signImage 0x2c94#64 b2c94Words :=
  Code.codeAt 1829 b2c94Words (by decide) (by decide +kernel)
def b2c94 (s : MachineState) := (s.setReg .x21 (LoadKind.read s (s.getReg .x11+signExtend12 0#12) .wu)).setPC (s.pc+4)
theorem b2c94_steps (s : MachineState) (p : s.pc=0x2c94#64) (valid : accessValid (s.getReg .x11+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b2c94 s) := by
  have hf : fetch signImage s=some (.base (.LWU .x21 .x11 0#12)) := (CodeAt.fetch b2c94At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x21 .x11 0#12))=some (.load .wu .x21 .x11 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl
#print axioms b2c5c_steps
end ShrincsGolfCandidate.Caps2833.WirePackProof.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b2c98Words : List (BitVec 32) := [0x00000c13#32,0x02410c93#32,0x00088b93#32]
theorem b2c98At : CodeAt signImage 0x2c98#64 b2c98Words :=
  Code.codeAt 1830 b2c98Words (by decide) (by decide +kernel)
shrincs_block b2c98Sym := symRun {noAlias:=true} b2c98Words 0x2c98#64 4
abbrev b2c98 (s : MachineState) := b2c98Sym.res.toState s
theorem b2c98_steps (s : MachineState) (p : s.pc=0x2c98#64) (valid : b2c98Sym.res.obligs s) :
    Steps signImage s 3 3 (b2c98 s) :=
  symRun_sound b2c98Sym b2c98At s p valid

def b2ca4Words : List (BitVec 32) := [0x000cee83#32]
theorem b2ca4At : CodeAt signImage 0x2ca4#64 b2ca4Words :=
  Code.codeAt 1833 b2ca4Words (by decide) (by decide +kernel)
def b2ca4 (s : MachineState) := (s.setReg .x29 (LoadKind.read s (s.getReg .x25+signExtend12 0#12) .wu)).setPC (s.pc+4)
theorem b2ca4_steps (s : MachineState) (p : s.pc=0x2ca4#64) (valid : accessValid (s.getReg .x25+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b2ca4 s) := by
  have hf : fetch signImage s=some (.base (.LWU .x29 .x25 0#12)) := (CodeAt.fetch b2ca4At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x29 .x25 0#12))=some (.load .wu .x29 .x25 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2ca8Words : List (BitVec 32) := [0x035e8eb3#32,0x017e8eb3#32]
theorem b2ca8At : CodeAt signImage 0x2ca8#64 b2ca8Words :=
  Code.codeAt 1834 b2ca8Words (by decide) (by decide +kernel)
shrincs_block b2ca8Sym := symRun {noAlias:=true} b2ca8Words 0x2ca8#64 3
abbrev b2ca8 (s : MachineState) := b2ca8Sym.res.toState s
theorem b2ca8_steps (s : MachineState) (p : s.pc=0x2ca8#64) (valid : b2ca8Sym.res.obligs s) :
    Steps signImage s 2 5 (b2ca8 s) :=
  symRun_sound b2ca8Sym b2ca8At s p valid

def b2cb0Words : List (BitVec 32) := [0x01dca023#32]
theorem b2cb0At : CodeAt signImage 0x2cb0#64 b2cb0Words :=
  Code.codeAt 1836 b2cb0Words (by decide) (by decide +kernel)
def b2cb0 (s : MachineState) := (StoreKind.write s (s.getReg .x25+signExtend12 0#12) (s.getReg .x29) .w).setPC (s.pc+4)
theorem b2cb0_steps (s : MachineState) (p : s.pc=0x2cb0#64) (valid : accessValid (s.getReg .x25+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b2cb0 s) := by
  have hf : fetch signImage s=some (.base (.SW .x25 .x29 0#12)) := (CodeAt.fetch b2cb0At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SW .x25 .x29 0#12))=some (.store .w .x25 .x29 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl

def b2cb4Words : List (BitVec 32) := [0x07016b03#32]
theorem b2cb4At : CodeAt signImage 0x2cb4#64 b2cb4Words :=
  Code.codeAt 1837 b2cb4Words (by decide) (by decide +kernel)
def b2cb4 (s : MachineState) := (s.setReg .x22 (LoadKind.read s (s.getReg .x2+signExtend12 112#12) .wu)).setPC (s.pc+4)
theorem b2cb4_steps (s : MachineState) (p : s.pc=0x2cb4#64) (valid : accessValid (s.getReg .x2+signExtend12 112#12) 4=true) :
    Steps signImage s 1 1 (b2cb4 s) := by
  have hf : fetch signImage s=some (.base (.LWU .x22 .x2 112#12)) := (CodeAt.fetch b2cb4At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x22 .x2 112#12))=some (.load .wu .x22 .x2 (signExtend12 112#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2cb8Words : List (BitVec 32) := [0x020edb93#32,0x001c0c13#32,0x004c8c93#32,0xff6c60e3#32]
theorem b2cb8At : CodeAt signImage 0x2cb8#64 b2cb8Words :=
  Code.codeAt 1838 b2cb8Words (by decide) (by decide +kernel)
shrincs_block b2cb8Sym := symRun {noAlias:=true} b2cb8Words 0x2cb8#64 5
abbrev b2cb8 (s : MachineState) := b2cb8Sym.res.toState s
theorem b2cb8_steps (s : MachineState) (p : s.pc=0x2cb8#64) (valid : b2cb8Sym.res.obligs s) :
    Steps signImage s 4 4 (b2cb8 s) :=
  symRun_sound b2cb8Sym b2cb8At s p valid

def b2cc8Words : List (BitVec 32) := [0x000b8e63#32]
theorem b2cc8At : CodeAt signImage 0x2cc8#64 b2cc8Words :=
  Code.codeAt 1842 b2cc8Words (by decide) (by decide +kernel)
shrincs_block b2cc8Sym := symRun {noAlias:=true} b2cc8Words 0x2cc8#64 2
abbrev b2cc8 (s : MachineState) := b2cc8Sym.res.toState s
theorem b2cc8_steps (s : MachineState) (p : s.pc=0x2cc8#64) (valid : b2cc8Sym.res.obligs s) :
    Steps signImage s 1 1 (b2cc8 s) :=
  symRun_sound b2cc8Sym b2cc8At s p valid

def b2cccWords : List (BitVec 32) := [0x001b0e93#32]
theorem b2cccAt : CodeAt signImage 0x2ccc#64 b2cccWords :=
  Code.codeAt 1843 b2cccWords (by decide) (by decide +kernel)
shrincs_block b2cccSym := symRun {noAlias:=true} b2cccWords 0x2ccc#64 2
abbrev b2ccc (s : MachineState) := b2cccSym.res.toState s
theorem b2ccc_steps (s : MachineState) (p : s.pc=0x2ccc#64) (valid : b2cccSym.res.obligs s) :
    Steps signImage s 1 1 (b2ccc s) :=
  symRun_sound b2cccSym b2cccAt s p valid

def b2cd0Words : List (BitVec 32) := [0x07d12823#32]
theorem b2cd0At : CodeAt signImage 0x2cd0#64 b2cd0Words :=
  Code.codeAt 1844 b2cd0Words (by decide) (by decide +kernel)
def b2cd0 (s : MachineState) := (StoreKind.write s (s.getReg .x2+signExtend12 112#12) (s.getReg .x29) .w).setPC (s.pc+4)
theorem b2cd0_steps (s : MachineState) (p : s.pc=0x2cd0#64) (valid : accessValid (s.getReg .x2+signExtend12 112#12) 4=true) :
    Steps signImage s 1 1 (b2cd0 s) := by
  have hf : fetch signImage s=some (.base (.SW .x2 .x29 112#12)) := (CodeAt.fetch b2cd0At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SW .x2 .x29 112#12))=some (.store .w .x2 .x29 (signExtend12 112#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl

def b2cd4Words : List (BitVec 32) := [0x002b1b13#32,0x016e0b33#32]
theorem b2cd4At : CodeAt signImage 0x2cd4#64 b2cd4Words :=
  Code.codeAt 1845 b2cd4Words (by decide) (by decide +kernel)
shrincs_block b2cd4Sym := symRun {noAlias:=true} b2cd4Words 0x2cd4#64 3
abbrev b2cd4 (s : MachineState) := b2cd4Sym.res.toState s
theorem b2cd4_steps (s : MachineState) (p : s.pc=0x2cd4#64) (valid : b2cd4Sym.res.obligs s) :
    Steps signImage s 2 2 (b2cd4 s) :=
  symRun_sound b2cd4Sym b2cd4At s p valid
#print axioms b2c98_steps
end ShrincsGolfCandidate.Caps2833.WirePackProof.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b2cdcWords : List (BitVec 32) := [0x017b2023#32]
theorem b2cdcAt : CodeAt signImage 0x2cdc#64 b2cdcWords :=
  Code.codeAt 1847 b2cdcWords (by decide) (by decide +kernel)
def b2cdc (s : MachineState) := (StoreKind.write s (s.getReg .x22+signExtend12 0#12) (s.getReg .x23) .w).setPC (s.pc+4)
theorem b2cdc_steps (s : MachineState) (p : s.pc=0x2cdc#64) (valid : accessValid (s.getReg .x22+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b2cdc s) := by
  have hf : fetch signImage s=some (.base (.SW .x22 .x23 0#12)) := (CodeAt.fetch b2cdcAt s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SW .x22 .x23 0#12))=some (.store .w .x22 .x23 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl

def b2ce0Words : List (BitVec 32) := [0x07012b03#32]
theorem b2ce0At : CodeAt signImage 0x2ce0#64 b2ce0Words :=
  Code.codeAt 1848 b2ce0Words (by decide) (by decide +kernel)
def b2ce0 (s : MachineState) := (s.setReg .x22 (LoadKind.read s (s.getReg .x2+signExtend12 112#12) .w)).setPC (s.pc+4)
theorem b2ce0_steps (s : MachineState) (p : s.pc=0x2ce0#64) (valid : accessValid (s.getReg .x2+signExtend12 112#12) 4=true) :
    Steps signImage s 1 1 (b2ce0 s) := by
  have hf : fetch signImage s=some (.base (.LW .x22 .x2 112#12)) := (CodeAt.fetch b2ce0At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LW .x22 .x2 112#12))=some (.load .w .x22 .x2 (signExtend12 112#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2ce4Words : List (BitVec 32) := [0x00c6ea83#32]
theorem b2ce4At : CodeAt signImage 0x2ce4#64 b2ce4Words :=
  Code.codeAt 1849 b2ce4Words (by decide) (by decide +kernel)
def b2ce4 (s : MachineState) := (s.setReg .x21 (LoadKind.read s (s.getReg .x13+signExtend12 12#12) .wu)).setPC (s.pc+4)
theorem b2ce4_steps (s : MachineState) (p : s.pc=0x2ce4#64) (valid : accessValid (s.getReg .x13+signExtend12 12#12) 4=true) :
    Steps signImage s 1 1 (b2ce4 s) := by
  have hf : fetch signImage s=some (.base (.LWU .x21 .x13 12#12)) := (CodeAt.fetch b2ce4At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x21 .x13 12#12))=some (.load .wu .x21 .x13 (signExtend12 12#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2ce8Words : List (BitVec 32) := [0x000b0b1b#32,0x2a0b0e63#32]
theorem b2ce8At : CodeAt signImage 0x2ce8#64 b2ce8Words :=
  Code.codeAt 1850 b2ce8Words (by decide) (by decide +kernel)
shrincs_block b2ce8Sym := symRun {noAlias:=true} b2ce8Words 0x2ce8#64 3
abbrev b2ce8 (s : MachineState) := b2ce8Sym.res.toState s
theorem b2ce8_steps (s : MachineState) (p : s.pc=0x2ce8#64) (valid : b2ce8Sym.res.obligs s) :
    Steps signImage s 2 2 (b2ce8 s) :=
  symRun_sound b2ce8Sym b2ce8At s p valid

def b2cf0Words : List (BitVec 32) := [0x00c2eb03#32]
theorem b2cf0At : CodeAt signImage 0x2cf0#64 b2cf0Words :=
  Code.codeAt 1852 b2cf0Words (by decide) (by decide +kernel)
def b2cf0 (s : MachineState) := (s.setReg .x22 (LoadKind.read s (s.getReg .x5+signExtend12 12#12) .wu)).setPC (s.pc+4)
theorem b2cf0_steps (s : MachineState) (p : s.pc=0x2cf0#64) (valid : accessValid (s.getReg .x5+signExtend12 12#12) 4=true) :
    Steps signImage s 1 1 (b2cf0 s) := by
  have hf : fetch signImage s=some (.base (.LWU .x22 .x5 12#12)) := (CodeAt.fetch b2cf0At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x22 .x5 12#12))=some (.load .wu .x22 .x5 (signExtend12 12#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2cf4Words : List (BitVec 32) := [0x00000c13#32,0x02410c93#32]
theorem b2cf4At : CodeAt signImage 0x2cf4#64 b2cf4Words :=
  Code.codeAt 1853 b2cf4Words (by decide) (by decide +kernel)
shrincs_block b2cf4Sym := symRun {noAlias:=true} b2cf4Words 0x2cf4#64 3
abbrev b2cf4 (s : MachineState) := b2cf4Sym.res.toState s
theorem b2cf4_steps (s : MachineState) (p : s.pc=0x2cf4#64) (valid : b2cf4Sym.res.obligs s) :
    Steps signImage s 2 2 (b2cf4 s) :=
  symRun_sound b2cf4Sym b2cf4At s p valid

def b2cfcWords : List (BitVec 32) := [0x000cee83#32]
theorem b2cfcAt : CodeAt signImage 0x2cfc#64 b2cfcWords :=
  Code.codeAt 1855 b2cfcWords (by decide) (by decide +kernel)
def b2cfc (s : MachineState) := (s.setReg .x29 (LoadKind.read s (s.getReg .x25+signExtend12 0#12) .wu)).setPC (s.pc+4)
theorem b2cfc_steps (s : MachineState) (p : s.pc=0x2cfc#64) (valid : accessValid (s.getReg .x25+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b2cfc s) := by
  have hf : fetch signImage s=some (.base (.LWU .x29 .x25 0#12)) := (CodeAt.fetch b2cfcAt s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x29 .x25 0#12))=some (.load .wu .x29 .x25 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2d00Words : List (BitVec 32) := [0x036e8eb3#32,0x015e8eb3#32]
theorem b2d00At : CodeAt signImage 0x2d00#64 b2d00Words :=
  Code.codeAt 1856 b2d00Words (by decide) (by decide +kernel)
shrincs_block b2d00Sym := symRun {noAlias:=true} b2d00Words 0x2d00#64 3
abbrev b2d00 (s : MachineState) := b2d00Sym.res.toState s
theorem b2d00_steps (s : MachineState) (p : s.pc=0x2d00#64) (valid : b2d00Sym.res.obligs s) :
    Steps signImage s 2 5 (b2d00 s) :=
  symRun_sound b2d00Sym b2d00At s p valid

def b2d08Words : List (BitVec 32) := [0x01dca023#32]
theorem b2d08At : CodeAt signImage 0x2d08#64 b2d08Words :=
  Code.codeAt 1858 b2d08Words (by decide) (by decide +kernel)
def b2d08 (s : MachineState) := (StoreKind.write s (s.getReg .x25+signExtend12 0#12) (s.getReg .x29) .w).setPC (s.pc+4)
theorem b2d08_steps (s : MachineState) (p : s.pc=0x2d08#64) (valid : accessValid (s.getReg .x25+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b2d08 s) := by
  have hf : fetch signImage s=some (.base (.SW .x25 .x29 0#12)) := (CodeAt.fetch b2d08At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SW .x25 .x29 0#12))=some (.store .w .x25 .x29 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl

def b2d0cWords : List (BitVec 32) := [0x07016b83#32]
theorem b2d0cAt : CodeAt signImage 0x2d0c#64 b2d0cWords :=
  Code.codeAt 1859 b2d0cWords (by decide) (by decide +kernel)
def b2d0c (s : MachineState) := (s.setReg .x23 (LoadKind.read s (s.getReg .x2+signExtend12 112#12) .wu)).setPC (s.pc+4)
theorem b2d0c_steps (s : MachineState) (p : s.pc=0x2d0c#64) (valid : accessValid (s.getReg .x2+signExtend12 112#12) 4=true) :
    Steps signImage s 1 1 (b2d0c s) := by
  have hf : fetch signImage s=some (.base (.LWU .x23 .x2 112#12)) := (CodeAt.fetch b2d0cAt s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x23 .x2 112#12))=some (.load .wu .x23 .x2 (signExtend12 112#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl
#print axioms b2cdc_steps
end ShrincsGolfCandidate.Caps2833.WirePackProof.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b2d10Words : List (BitVec 32) := [0x020eda93#32,0x001c0c13#32,0x004c8c93#32,0xff7c60e3#32]
theorem b2d10At : CodeAt signImage 0x2d10#64 b2d10Words :=
  Code.codeAt 1860 b2d10Words (by decide) (by decide +kernel)
shrincs_block b2d10Sym := symRun {noAlias:=true} b2d10Words 0x2d10#64 5
abbrev b2d10 (s : MachineState) := b2d10Sym.res.toState s
theorem b2d10_steps (s : MachineState) (p : s.pc=0x2d10#64) (valid : b2d10Sym.res.obligs s) :
    Steps signImage s 4 4 (b2d10 s) :=
  symRun_sound b2d10Sym b2d10At s p valid

def b2d20Words : List (BitVec 32) := [0x000a8e63#32]
theorem b2d20At : CodeAt signImage 0x2d20#64 b2d20Words :=
  Code.codeAt 1864 b2d20Words (by decide) (by decide +kernel)
shrincs_block b2d20Sym := symRun {noAlias:=true} b2d20Words 0x2d20#64 2
abbrev b2d20 (s : MachineState) := b2d20Sym.res.toState s
theorem b2d20_steps (s : MachineState) (p : s.pc=0x2d20#64) (valid : b2d20Sym.res.obligs s) :
    Steps signImage s 1 1 (b2d20 s) :=
  symRun_sound b2d20Sym b2d20At s p valid

def b2d24Words : List (BitVec 32) := [0x001b8e93#32]
theorem b2d24At : CodeAt signImage 0x2d24#64 b2d24Words :=
  Code.codeAt 1865 b2d24Words (by decide) (by decide +kernel)
shrincs_block b2d24Sym := symRun {noAlias:=true} b2d24Words 0x2d24#64 2
abbrev b2d24 (s : MachineState) := b2d24Sym.res.toState s
theorem b2d24_steps (s : MachineState) (p : s.pc=0x2d24#64) (valid : b2d24Sym.res.obligs s) :
    Steps signImage s 1 1 (b2d24 s) :=
  symRun_sound b2d24Sym b2d24At s p valid

def b2d28Words : List (BitVec 32) := [0x07d12823#32]
theorem b2d28At : CodeAt signImage 0x2d28#64 b2d28Words :=
  Code.codeAt 1866 b2d28Words (by decide) (by decide +kernel)
def b2d28 (s : MachineState) := (StoreKind.write s (s.getReg .x2+signExtend12 112#12) (s.getReg .x29) .w).setPC (s.pc+4)
theorem b2d28_steps (s : MachineState) (p : s.pc=0x2d28#64) (valid : accessValid (s.getReg .x2+signExtend12 112#12) 4=true) :
    Steps signImage s 1 1 (b2d28 s) := by
  have hf : fetch signImage s=some (.base (.SW .x2 .x29 112#12)) := (CodeAt.fetch b2d28At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SW .x2 .x29 112#12))=some (.store .w .x2 .x29 (signExtend12 112#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl

def b2d2cWords : List (BitVec 32) := [0x002b9b93#32,0x017e0bb3#32]
theorem b2d2cAt : CodeAt signImage 0x2d2c#64 b2d2cWords :=
  Code.codeAt 1867 b2d2cWords (by decide) (by decide +kernel)
shrincs_block b2d2cSym := symRun {noAlias:=true} b2d2cWords 0x2d2c#64 3
abbrev b2d2c (s : MachineState) := b2d2cSym.res.toState s
theorem b2d2c_steps (s : MachineState) (p : s.pc=0x2d2c#64) (valid : b2d2cSym.res.obligs s) :
    Steps signImage s 2 2 (b2d2c s) :=
  symRun_sound b2d2cSym b2d2cAt s p valid

def b2d34Words : List (BitVec 32) := [0x015ba023#32]
theorem b2d34At : CodeAt signImage 0x2d34#64 b2d34Words :=
  Code.codeAt 1869 b2d34Words (by decide) (by decide +kernel)
def b2d34 (s : MachineState) := (StoreKind.write s (s.getReg .x23+signExtend12 0#12) (s.getReg .x21) .w).setPC (s.pc+4)
theorem b2d34_steps (s : MachineState) (p : s.pc=0x2d34#64) (valid : accessValid (s.getReg .x23+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b2d34 s) := by
  have hf : fetch signImage s=some (.base (.SW .x23 .x21 0#12)) := (CodeAt.fetch b2d34At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SW .x23 .x21 0#12))=some (.store .w .x23 .x21 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl

def b2d38Words : List (BitVec 32) := [0x07012b83#32]
theorem b2d38At : CodeAt signImage 0x2d38#64 b2d38Words :=
  Code.codeAt 1870 b2d38Words (by decide) (by decide +kernel)
def b2d38 (s : MachineState) := (s.setReg .x23 (LoadKind.read s (s.getReg .x2+signExtend12 112#12) .w)).setPC (s.pc+4)
theorem b2d38_steps (s : MachineState) (p : s.pc=0x2d38#64) (valid : accessValid (s.getReg .x2+signExtend12 112#12) 4=true) :
    Steps signImage s 1 1 (b2d38 s) := by
  have hf : fetch signImage s=some (.base (.LW .x23 .x2 112#12)) := (CodeAt.fetch b2d38At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LW .x23 .x2 112#12))=some (.load .w .x23 .x2 (signExtend12 112#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2d3cWords : List (BitVec 32) := [0x01c6ea83#32]
theorem b2d3cAt : CodeAt signImage 0x2d3c#64 b2d3cWords :=
  Code.codeAt 1871 b2d3cWords (by decide) (by decide +kernel)
def b2d3c (s : MachineState) := (s.setReg .x21 (LoadKind.read s (s.getReg .x13+signExtend12 28#12) .wu)).setPC (s.pc+4)
theorem b2d3c_steps (s : MachineState) (p : s.pc=0x2d3c#64) (valid : accessValid (s.getReg .x13+signExtend12 28#12) 4=true) :
    Steps signImage s 1 1 (b2d3c s) := by
  have hf : fetch signImage s=some (.base (.LWU .x21 .x13 28#12)) := (CodeAt.fetch b2d3cAt s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x21 .x13 28#12))=some (.load .wu .x21 .x13 (signExtend12 28#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2d40Words : List (BitVec 32) := [0x000b8b9b#32,0x020b8a63#32]
theorem b2d40At : CodeAt signImage 0x2d40#64 b2d40Words :=
  Code.codeAt 1872 b2d40Words (by decide) (by decide +kernel)
shrincs_block b2d40Sym := symRun {noAlias:=true} b2d40Words 0x2d40#64 3
abbrev b2d40 (s : MachineState) := b2d40Sym.res.toState s
theorem b2d40_steps (s : MachineState) (p : s.pc=0x2d40#64) (valid : b2d40Sym.res.obligs s) :
    Steps signImage s 2 2 (b2d40 s) :=
  symRun_sound b2d40Sym b2d40At s p valid

def b2d48Words : List (BitVec 32) := [0x0082eb03#32]
theorem b2d48At : CodeAt signImage 0x2d48#64 b2d48Words :=
  Code.codeAt 1874 b2d48Words (by decide) (by decide +kernel)
def b2d48 (s : MachineState) := (s.setReg .x22 (LoadKind.read s (s.getReg .x5+signExtend12 8#12) .wu)).setPC (s.pc+4)
theorem b2d48_steps (s : MachineState) (p : s.pc=0x2d48#64) (valid : accessValid (s.getReg .x5+signExtend12 8#12) 4=true) :
    Steps signImage s 1 1 (b2d48 s) := by
  have hf : fetch signImage s=some (.base (.LWU .x22 .x5 8#12)) := (CodeAt.fetch b2d48At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x22 .x5 8#12))=some (.load .wu .x22 .x5 (signExtend12 8#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl
#print axioms b2d10_steps
end ShrincsGolfCandidate.Caps2833.WirePackProof.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b2d4cWords : List (BitVec 32) := [0x00000c13#32,0x02410c93#32]
theorem b2d4cAt : CodeAt signImage 0x2d4c#64 b2d4cWords :=
  Code.codeAt 1875 b2d4cWords (by decide) (by decide +kernel)
shrincs_block b2d4cSym := symRun {noAlias:=true} b2d4cWords 0x2d4c#64 3
abbrev b2d4c (s : MachineState) := b2d4cSym.res.toState s
theorem b2d4c_steps (s : MachineState) (p : s.pc=0x2d4c#64) (valid : b2d4cSym.res.obligs s) :
    Steps signImage s 2 2 (b2d4c s) :=
  symRun_sound b2d4cSym b2d4cAt s p valid

def b2d54Words : List (BitVec 32) := [0x000cee83#32]
theorem b2d54At : CodeAt signImage 0x2d54#64 b2d54Words :=
  Code.codeAt 1877 b2d54Words (by decide) (by decide +kernel)
def b2d54 (s : MachineState) := (s.setReg .x29 (LoadKind.read s (s.getReg .x25+signExtend12 0#12) .wu)).setPC (s.pc+4)
theorem b2d54_steps (s : MachineState) (p : s.pc=0x2d54#64) (valid : accessValid (s.getReg .x25+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b2d54 s) := by
  have hf : fetch signImage s=some (.base (.LWU .x29 .x25 0#12)) := (CodeAt.fetch b2d54At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x29 .x25 0#12))=some (.load .wu .x29 .x25 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2d58Words : List (BitVec 32) := [0x036e8eb3#32,0x015e8eb3#32]
theorem b2d58At : CodeAt signImage 0x2d58#64 b2d58Words :=
  Code.codeAt 1878 b2d58Words (by decide) (by decide +kernel)
shrincs_block b2d58Sym := symRun {noAlias:=true} b2d58Words 0x2d58#64 3
abbrev b2d58 (s : MachineState) := b2d58Sym.res.toState s
theorem b2d58_steps (s : MachineState) (p : s.pc=0x2d58#64) (valid : b2d58Sym.res.obligs s) :
    Steps signImage s 2 5 (b2d58 s) :=
  symRun_sound b2d58Sym b2d58At s p valid

def b2d60Words : List (BitVec 32) := [0x01dca023#32]
theorem b2d60At : CodeAt signImage 0x2d60#64 b2d60Words :=
  Code.codeAt 1880 b2d60Words (by decide) (by decide +kernel)
def b2d60 (s : MachineState) := (StoreKind.write s (s.getReg .x25+signExtend12 0#12) (s.getReg .x29) .w).setPC (s.pc+4)
theorem b2d60_steps (s : MachineState) (p : s.pc=0x2d60#64) (valid : accessValid (s.getReg .x25+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b2d60 s) := by
  have hf : fetch signImage s=some (.base (.SW .x25 .x29 0#12)) := (CodeAt.fetch b2d60At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SW .x25 .x29 0#12))=some (.store .w .x25 .x29 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl

def b2d64Words : List (BitVec 32) := [0x07016b83#32]
theorem b2d64At : CodeAt signImage 0x2d64#64 b2d64Words :=
  Code.codeAt 1881 b2d64Words (by decide) (by decide +kernel)
def b2d64 (s : MachineState) := (s.setReg .x23 (LoadKind.read s (s.getReg .x2+signExtend12 112#12) .wu)).setPC (s.pc+4)
theorem b2d64_steps (s : MachineState) (p : s.pc=0x2d64#64) (valid : accessValid (s.getReg .x2+signExtend12 112#12) 4=true) :
    Steps signImage s 1 1 (b2d64 s) := by
  have hf : fetch signImage s=some (.base (.LWU .x23 .x2 112#12)) := (CodeAt.fetch b2d64At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x23 .x2 112#12))=some (.load .wu .x23 .x2 (signExtend12 112#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2d68Words : List (BitVec 32) := [0x020eda93#32,0x001c0c13#32,0x004c8c93#32,0xff7c60e3#32]
theorem b2d68At : CodeAt signImage 0x2d68#64 b2d68Words :=
  Code.codeAt 1882 b2d68Words (by decide) (by decide +kernel)
shrincs_block b2d68Sym := symRun {noAlias:=true} b2d68Words 0x2d68#64 5
abbrev b2d68 (s : MachineState) := b2d68Sym.res.toState s
theorem b2d68_steps (s : MachineState) (p : s.pc=0x2d68#64) (valid : b2d68Sym.res.obligs s) :
    Steps signImage s 4 4 (b2d68 s) :=
  symRun_sound b2d68Sym b2d68At s p valid

def b2d78Words : List (BitVec 32) := [0x000a8e63#32]
theorem b2d78At : CodeAt signImage 0x2d78#64 b2d78Words :=
  Code.codeAt 1886 b2d78Words (by decide) (by decide +kernel)
shrincs_block b2d78Sym := symRun {noAlias:=true} b2d78Words 0x2d78#64 2
abbrev b2d78 (s : MachineState) := b2d78Sym.res.toState s
theorem b2d78_steps (s : MachineState) (p : s.pc=0x2d78#64) (valid : b2d78Sym.res.obligs s) :
    Steps signImage s 1 1 (b2d78 s) :=
  symRun_sound b2d78Sym b2d78At s p valid

def b2d7cWords : List (BitVec 32) := [0x001b8e93#32]
theorem b2d7cAt : CodeAt signImage 0x2d7c#64 b2d7cWords :=
  Code.codeAt 1887 b2d7cWords (by decide) (by decide +kernel)
shrincs_block b2d7cSym := symRun {noAlias:=true} b2d7cWords 0x2d7c#64 2
abbrev b2d7c (s : MachineState) := b2d7cSym.res.toState s
theorem b2d7c_steps (s : MachineState) (p : s.pc=0x2d7c#64) (valid : b2d7cSym.res.obligs s) :
    Steps signImage s 1 1 (b2d7c s) :=
  symRun_sound b2d7cSym b2d7cAt s p valid

def b2d80Words : List (BitVec 32) := [0x07d12823#32]
theorem b2d80At : CodeAt signImage 0x2d80#64 b2d80Words :=
  Code.codeAt 1888 b2d80Words (by decide) (by decide +kernel)
def b2d80 (s : MachineState) := (StoreKind.write s (s.getReg .x2+signExtend12 112#12) (s.getReg .x29) .w).setPC (s.pc+4)
theorem b2d80_steps (s : MachineState) (p : s.pc=0x2d80#64) (valid : accessValid (s.getReg .x2+signExtend12 112#12) 4=true) :
    Steps signImage s 1 1 (b2d80 s) := by
  have hf : fetch signImage s=some (.base (.SW .x2 .x29 112#12)) := (CodeAt.fetch b2d80At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SW .x2 .x29 112#12))=some (.store .w .x2 .x29 (signExtend12 112#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl

def b2d84Words : List (BitVec 32) := [0x002b9b93#32,0x017e0bb3#32]
theorem b2d84At : CodeAt signImage 0x2d84#64 b2d84Words :=
  Code.codeAt 1889 b2d84Words (by decide) (by decide +kernel)
shrincs_block b2d84Sym := symRun {noAlias:=true} b2d84Words 0x2d84#64 3
abbrev b2d84 (s : MachineState) := b2d84Sym.res.toState s
theorem b2d84_steps (s : MachineState) (p : s.pc=0x2d84#64) (valid : b2d84Sym.res.obligs s) :
    Steps signImage s 2 2 (b2d84 s) :=
  symRun_sound b2d84Sym b2d84At s p valid
#print axioms b2d4c_steps
end ShrincsGolfCandidate.Caps2833.WirePackProof.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b2d8cWords : List (BitVec 32) := [0x015ba023#32]
theorem b2d8cAt : CodeAt signImage 0x2d8c#64 b2d8cWords :=
  Code.codeAt 1891 b2d8cWords (by decide) (by decide +kernel)
def b2d8c (s : MachineState) := (StoreKind.write s (s.getReg .x23+signExtend12 0#12) (s.getReg .x21) .w).setPC (s.pc+4)
theorem b2d8c_steps (s : MachineState) (p : s.pc=0x2d8c#64) (valid : accessValid (s.getReg .x23+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b2d8c s) := by
  have hf : fetch signImage s=some (.base (.SW .x23 .x21 0#12)) := (CodeAt.fetch b2d8cAt s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SW .x23 .x21 0#12))=some (.store .w .x23 .x21 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl

def b2d90Words : List (BitVec 32) := [0x07012b83#32]
theorem b2d90At : CodeAt signImage 0x2d90#64 b2d90Words :=
  Code.codeAt 1892 b2d90Words (by decide) (by decide +kernel)
def b2d90 (s : MachineState) := (s.setReg .x23 (LoadKind.read s (s.getReg .x2+signExtend12 112#12) .w)).setPC (s.pc+4)
theorem b2d90_steps (s : MachineState) (p : s.pc=0x2d90#64) (valid : accessValid (s.getReg .x2+signExtend12 112#12) 4=true) :
    Steps signImage s 1 1 (b2d90 s) := by
  have hf : fetch signImage s=some (.base (.LW .x23 .x2 112#12)) := (CodeAt.fetch b2d90At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LW .x23 .x2 112#12))=some (.load .w .x23 .x2 (signExtend12 112#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2d94Words : List (BitVec 32) := [0x02c6ea83#32]
theorem b2d94At : CodeAt signImage 0x2d94#64 b2d94Words :=
  Code.codeAt 1893 b2d94Words (by decide) (by decide +kernel)
def b2d94 (s : MachineState) := (s.setReg .x21 (LoadKind.read s (s.getReg .x13+signExtend12 44#12) .wu)).setPC (s.pc+4)
theorem b2d94_steps (s : MachineState) (p : s.pc=0x2d94#64) (valid : accessValid (s.getReg .x13+signExtend12 44#12) 4=true) :
    Steps signImage s 1 1 (b2d94 s) := by
  have hf : fetch signImage s=some (.base (.LWU .x21 .x13 44#12)) := (CodeAt.fetch b2d94At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x21 .x13 44#12))=some (.load .wu .x21 .x13 (signExtend12 44#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2d98Words : List (BitVec 32) := [0x000b8b9b#32,0x020b8a63#32]
theorem b2d98At : CodeAt signImage 0x2d98#64 b2d98Words :=
  Code.codeAt 1894 b2d98Words (by decide) (by decide +kernel)
shrincs_block b2d98Sym := symRun {noAlias:=true} b2d98Words 0x2d98#64 3
abbrev b2d98 (s : MachineState) := b2d98Sym.res.toState s
theorem b2d98_steps (s : MachineState) (p : s.pc=0x2d98#64) (valid : b2d98Sym.res.obligs s) :
    Steps signImage s 2 2 (b2d98 s) :=
  symRun_sound b2d98Sym b2d98At s p valid

def b2da0Words : List (BitVec 32) := [0x0042eb03#32]
theorem b2da0At : CodeAt signImage 0x2da0#64 b2da0Words :=
  Code.codeAt 1896 b2da0Words (by decide) (by decide +kernel)
def b2da0 (s : MachineState) := (s.setReg .x22 (LoadKind.read s (s.getReg .x5+signExtend12 4#12) .wu)).setPC (s.pc+4)
theorem b2da0_steps (s : MachineState) (p : s.pc=0x2da0#64) (valid : accessValid (s.getReg .x5+signExtend12 4#12) 4=true) :
    Steps signImage s 1 1 (b2da0 s) := by
  have hf : fetch signImage s=some (.base (.LWU .x22 .x5 4#12)) := (CodeAt.fetch b2da0At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x22 .x5 4#12))=some (.load .wu .x22 .x5 (signExtend12 4#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2da4Words : List (BitVec 32) := [0x00000c13#32,0x02410c93#32]
theorem b2da4At : CodeAt signImage 0x2da4#64 b2da4Words :=
  Code.codeAt 1897 b2da4Words (by decide) (by decide +kernel)
shrincs_block b2da4Sym := symRun {noAlias:=true} b2da4Words 0x2da4#64 3
abbrev b2da4 (s : MachineState) := b2da4Sym.res.toState s
theorem b2da4_steps (s : MachineState) (p : s.pc=0x2da4#64) (valid : b2da4Sym.res.obligs s) :
    Steps signImage s 2 2 (b2da4 s) :=
  symRun_sound b2da4Sym b2da4At s p valid

def b2dacWords : List (BitVec 32) := [0x000cee83#32]
theorem b2dacAt : CodeAt signImage 0x2dac#64 b2dacWords :=
  Code.codeAt 1899 b2dacWords (by decide) (by decide +kernel)
def b2dac (s : MachineState) := (s.setReg .x29 (LoadKind.read s (s.getReg .x25+signExtend12 0#12) .wu)).setPC (s.pc+4)
theorem b2dac_steps (s : MachineState) (p : s.pc=0x2dac#64) (valid : accessValid (s.getReg .x25+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b2dac s) := by
  have hf : fetch signImage s=some (.base (.LWU .x29 .x25 0#12)) := (CodeAt.fetch b2dacAt s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x29 .x25 0#12))=some (.load .wu .x29 .x25 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2db0Words : List (BitVec 32) := [0x036e8eb3#32,0x015e8eb3#32]
theorem b2db0At : CodeAt signImage 0x2db0#64 b2db0Words :=
  Code.codeAt 1900 b2db0Words (by decide) (by decide +kernel)
shrincs_block b2db0Sym := symRun {noAlias:=true} b2db0Words 0x2db0#64 3
abbrev b2db0 (s : MachineState) := b2db0Sym.res.toState s
theorem b2db0_steps (s : MachineState) (p : s.pc=0x2db0#64) (valid : b2db0Sym.res.obligs s) :
    Steps signImage s 2 5 (b2db0 s) :=
  symRun_sound b2db0Sym b2db0At s p valid

def b2db8Words : List (BitVec 32) := [0x01dca023#32]
theorem b2db8At : CodeAt signImage 0x2db8#64 b2db8Words :=
  Code.codeAt 1902 b2db8Words (by decide) (by decide +kernel)
def b2db8 (s : MachineState) := (StoreKind.write s (s.getReg .x25+signExtend12 0#12) (s.getReg .x29) .w).setPC (s.pc+4)
theorem b2db8_steps (s : MachineState) (p : s.pc=0x2db8#64) (valid : accessValid (s.getReg .x25+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b2db8 s) := by
  have hf : fetch signImage s=some (.base (.SW .x25 .x29 0#12)) := (CodeAt.fetch b2db8At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SW .x25 .x29 0#12))=some (.store .w .x25 .x29 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl

def b2dbcWords : List (BitVec 32) := [0x07016b83#32]
theorem b2dbcAt : CodeAt signImage 0x2dbc#64 b2dbcWords :=
  Code.codeAt 1903 b2dbcWords (by decide) (by decide +kernel)
def b2dbc (s : MachineState) := (s.setReg .x23 (LoadKind.read s (s.getReg .x2+signExtend12 112#12) .wu)).setPC (s.pc+4)
theorem b2dbc_steps (s : MachineState) (p : s.pc=0x2dbc#64) (valid : accessValid (s.getReg .x2+signExtend12 112#12) 4=true) :
    Steps signImage s 1 1 (b2dbc s) := by
  have hf : fetch signImage s=some (.base (.LWU .x23 .x2 112#12)) := (CodeAt.fetch b2dbcAt s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x23 .x2 112#12))=some (.load .wu .x23 .x2 (signExtend12 112#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl
#print axioms b2d8c_steps
end ShrincsGolfCandidate.Caps2833.WirePackProof.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b2dc0Words : List (BitVec 32) := [0x020eda93#32,0x001c0c13#32,0x004c8c93#32,0xff7c60e3#32]
theorem b2dc0At : CodeAt signImage 0x2dc0#64 b2dc0Words :=
  Code.codeAt 1904 b2dc0Words (by decide) (by decide +kernel)
shrincs_block b2dc0Sym := symRun {noAlias:=true} b2dc0Words 0x2dc0#64 5
abbrev b2dc0 (s : MachineState) := b2dc0Sym.res.toState s
theorem b2dc0_steps (s : MachineState) (p : s.pc=0x2dc0#64) (valid : b2dc0Sym.res.obligs s) :
    Steps signImage s 4 4 (b2dc0 s) :=
  symRun_sound b2dc0Sym b2dc0At s p valid

def b2dd0Words : List (BitVec 32) := [0x000a8e63#32]
theorem b2dd0At : CodeAt signImage 0x2dd0#64 b2dd0Words :=
  Code.codeAt 1908 b2dd0Words (by decide) (by decide +kernel)
shrincs_block b2dd0Sym := symRun {noAlias:=true} b2dd0Words 0x2dd0#64 2
abbrev b2dd0 (s : MachineState) := b2dd0Sym.res.toState s
theorem b2dd0_steps (s : MachineState) (p : s.pc=0x2dd0#64) (valid : b2dd0Sym.res.obligs s) :
    Steps signImage s 1 1 (b2dd0 s) :=
  symRun_sound b2dd0Sym b2dd0At s p valid

def b2dd4Words : List (BitVec 32) := [0x001b8e93#32]
theorem b2dd4At : CodeAt signImage 0x2dd4#64 b2dd4Words :=
  Code.codeAt 1909 b2dd4Words (by decide) (by decide +kernel)
shrincs_block b2dd4Sym := symRun {noAlias:=true} b2dd4Words 0x2dd4#64 2
abbrev b2dd4 (s : MachineState) := b2dd4Sym.res.toState s
theorem b2dd4_steps (s : MachineState) (p : s.pc=0x2dd4#64) (valid : b2dd4Sym.res.obligs s) :
    Steps signImage s 1 1 (b2dd4 s) :=
  symRun_sound b2dd4Sym b2dd4At s p valid

def b2dd8Words : List (BitVec 32) := [0x07d12823#32]
theorem b2dd8At : CodeAt signImage 0x2dd8#64 b2dd8Words :=
  Code.codeAt 1910 b2dd8Words (by decide) (by decide +kernel)
def b2dd8 (s : MachineState) := (StoreKind.write s (s.getReg .x2+signExtend12 112#12) (s.getReg .x29) .w).setPC (s.pc+4)
theorem b2dd8_steps (s : MachineState) (p : s.pc=0x2dd8#64) (valid : accessValid (s.getReg .x2+signExtend12 112#12) 4=true) :
    Steps signImage s 1 1 (b2dd8 s) := by
  have hf : fetch signImage s=some (.base (.SW .x2 .x29 112#12)) := (CodeAt.fetch b2dd8At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SW .x2 .x29 112#12))=some (.store .w .x2 .x29 (signExtend12 112#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl

def b2ddcWords : List (BitVec 32) := [0x002b9b93#32,0x017e0bb3#32]
theorem b2ddcAt : CodeAt signImage 0x2ddc#64 b2ddcWords :=
  Code.codeAt 1911 b2ddcWords (by decide) (by decide +kernel)
shrincs_block b2ddcSym := symRun {noAlias:=true} b2ddcWords 0x2ddc#64 3
abbrev b2ddc (s : MachineState) := b2ddcSym.res.toState s
theorem b2ddc_steps (s : MachineState) (p : s.pc=0x2ddc#64) (valid : b2ddcSym.res.obligs s) :
    Steps signImage s 2 2 (b2ddc s) :=
  symRun_sound b2ddcSym b2ddcAt s p valid

def b2de4Words : List (BitVec 32) := [0x015ba023#32]
theorem b2de4At : CodeAt signImage 0x2de4#64 b2de4Words :=
  Code.codeAt 1913 b2de4Words (by decide) (by decide +kernel)
def b2de4 (s : MachineState) := (StoreKind.write s (s.getReg .x23+signExtend12 0#12) (s.getReg .x21) .w).setPC (s.pc+4)
theorem b2de4_steps (s : MachineState) (p : s.pc=0x2de4#64) (valid : accessValid (s.getReg .x23+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b2de4 s) := by
  have hf : fetch signImage s=some (.base (.SW .x23 .x21 0#12)) := (CodeAt.fetch b2de4At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SW .x23 .x21 0#12))=some (.store .w .x23 .x21 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl

def b2de8Words : List (BitVec 32) := [0x07012b83#32]
theorem b2de8At : CodeAt signImage 0x2de8#64 b2de8Words :=
  Code.codeAt 1914 b2de8Words (by decide) (by decide +kernel)
def b2de8 (s : MachineState) := (s.setReg .x23 (LoadKind.read s (s.getReg .x2+signExtend12 112#12) .w)).setPC (s.pc+4)
theorem b2de8_steps (s : MachineState) (p : s.pc=0x2de8#64) (valid : accessValid (s.getReg .x2+signExtend12 112#12) 4=true) :
    Steps signImage s 1 1 (b2de8 s) := by
  have hf : fetch signImage s=some (.base (.LW .x23 .x2 112#12)) := (CodeAt.fetch b2de8At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LW .x23 .x2 112#12))=some (.load .w .x23 .x2 (signExtend12 112#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2decWords : List (BitVec 32) := [0x03c6eb03#32]
theorem b2decAt : CodeAt signImage 0x2dec#64 b2decWords :=
  Code.codeAt 1915 b2decWords (by decide) (by decide +kernel)
def b2dec (s : MachineState) := (s.setReg .x22 (LoadKind.read s (s.getReg .x13+signExtend12 60#12) .wu)).setPC (s.pc+4)
theorem b2dec_steps (s : MachineState) (p : s.pc=0x2dec#64) (valid : accessValid (s.getReg .x13+signExtend12 60#12) 4=true) :
    Steps signImage s 1 1 (b2dec s) := by
  have hf : fetch signImage s=some (.base (.LWU .x22 .x13 60#12)) := (CodeAt.fetch b2decAt s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x22 .x13 60#12))=some (.load .wu .x22 .x13 (signExtend12 60#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2df0Words : List (BitVec 32) := [0x000b8b9b#32,0x1c0b8063#32]
theorem b2df0At : CodeAt signImage 0x2df0#64 b2df0Words :=
  Code.codeAt 1916 b2df0Words (by decide) (by decide +kernel)
shrincs_block b2df0Sym := symRun {noAlias:=true} b2df0Words 0x2df0#64 3
abbrev b2df0 (s : MachineState) := b2df0Sym.res.toState s
theorem b2df0_steps (s : MachineState) (p : s.pc=0x2df0#64) (valid : b2df0Sym.res.obligs s) :
    Steps signImage s 2 2 (b2df0 s) :=
  symRun_sound b2df0Sym b2df0At s p valid

def b2df8Words : List (BitVec 32) := [0x0002ea83#32]
theorem b2df8At : CodeAt signImage 0x2df8#64 b2df8Words :=
  Code.codeAt 1918 b2df8Words (by decide) (by decide +kernel)
def b2df8 (s : MachineState) := (s.setReg .x21 (LoadKind.read s (s.getReg .x5+signExtend12 0#12) .wu)).setPC (s.pc+4)
theorem b2df8_steps (s : MachineState) (p : s.pc=0x2df8#64) (valid : accessValid (s.getReg .x5+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b2df8 s) := by
  have hf : fetch signImage s=some (.base (.LWU .x21 .x5 0#12)) := (CodeAt.fetch b2df8At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x21 .x5 0#12))=some (.load .wu .x21 .x5 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl
#print axioms b2dc0_steps
end ShrincsGolfCandidate.Caps2833.WirePackProof.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b2dfcWords : List (BitVec 32) := [0x00000b93#32,0x02410c13#32]
theorem b2dfcAt : CodeAt signImage 0x2dfc#64 b2dfcWords :=
  Code.codeAt 1919 b2dfcWords (by decide) (by decide +kernel)
shrincs_block b2dfcSym := symRun {noAlias:=true} b2dfcWords 0x2dfc#64 3
abbrev b2dfc (s : MachineState) := b2dfcSym.res.toState s
theorem b2dfc_steps (s : MachineState) (p : s.pc=0x2dfc#64) (valid : b2dfcSym.res.obligs s) :
    Steps signImage s 2 2 (b2dfc s) :=
  symRun_sound b2dfcSym b2dfcAt s p valid

def b2e04Words : List (BitVec 32) := [0x000c6e83#32]
theorem b2e04At : CodeAt signImage 0x2e04#64 b2e04Words :=
  Code.codeAt 1921 b2e04Words (by decide) (by decide +kernel)
def b2e04 (s : MachineState) := (s.setReg .x29 (LoadKind.read s (s.getReg .x24+signExtend12 0#12) .wu)).setPC (s.pc+4)
theorem b2e04_steps (s : MachineState) (p : s.pc=0x2e04#64) (valid : accessValid (s.getReg .x24+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b2e04 s) := by
  have hf : fetch signImage s=some (.base (.LWU .x29 .x24 0#12)) := (CodeAt.fetch b2e04At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x29 .x24 0#12))=some (.load .wu .x29 .x24 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2e08Words : List (BitVec 32) := [0x035e8eb3#32,0x016e8eb3#32]
theorem b2e08At : CodeAt signImage 0x2e08#64 b2e08Words :=
  Code.codeAt 1922 b2e08Words (by decide) (by decide +kernel)
shrincs_block b2e08Sym := symRun {noAlias:=true} b2e08Words 0x2e08#64 3
abbrev b2e08 (s : MachineState) := b2e08Sym.res.toState s
theorem b2e08_steps (s : MachineState) (p : s.pc=0x2e08#64) (valid : b2e08Sym.res.obligs s) :
    Steps signImage s 2 5 (b2e08 s) :=
  symRun_sound b2e08Sym b2e08At s p valid

def b2e10Words : List (BitVec 32) := [0x01dc2023#32]
theorem b2e10At : CodeAt signImage 0x2e10#64 b2e10Words :=
  Code.codeAt 1924 b2e10Words (by decide) (by decide +kernel)
def b2e10 (s : MachineState) := (StoreKind.write s (s.getReg .x24+signExtend12 0#12) (s.getReg .x29) .w).setPC (s.pc+4)
theorem b2e10_steps (s : MachineState) (p : s.pc=0x2e10#64) (valid : accessValid (s.getReg .x24+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b2e10 s) := by
  have hf : fetch signImage s=some (.base (.SW .x24 .x29 0#12)) := (CodeAt.fetch b2e10At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SW .x24 .x29 0#12))=some (.store .w .x24 .x29 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl

def b2e14Words : List (BitVec 32) := [0x07016c83#32]
theorem b2e14At : CodeAt signImage 0x2e14#64 b2e14Words :=
  Code.codeAt 1925 b2e14Words (by decide) (by decide +kernel)
def b2e14 (s : MachineState) := (s.setReg .x25 (LoadKind.read s (s.getReg .x2+signExtend12 112#12) .wu)).setPC (s.pc+4)
theorem b2e14_steps (s : MachineState) (p : s.pc=0x2e14#64) (valid : accessValid (s.getReg .x2+signExtend12 112#12) 4=true) :
    Steps signImage s 1 1 (b2e14 s) := by
  have hf : fetch signImage s=some (.base (.LWU .x25 .x2 112#12)) := (CodeAt.fetch b2e14At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x25 .x2 112#12))=some (.load .wu .x25 .x2 (signExtend12 112#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2e18Words : List (BitVec 32) := [0x020edb13#32,0x001b8b93#32,0x004c0c13#32,0xff9be0e3#32]
theorem b2e18At : CodeAt signImage 0x2e18#64 b2e18Words :=
  Code.codeAt 1926 b2e18Words (by decide) (by decide +kernel)
shrincs_block b2e18Sym := symRun {noAlias:=true} b2e18Words 0x2e18#64 5
abbrev b2e18 (s : MachineState) := b2e18Sym.res.toState s
theorem b2e18_steps (s : MachineState) (p : s.pc=0x2e18#64) (valid : b2e18Sym.res.obligs s) :
    Steps signImage s 4 4 (b2e18 s) :=
  symRun_sound b2e18Sym b2e18At s p valid

def b2e28Words : List (BitVec 32) := [0x01d00a93#32,0x000b0c63#32]
theorem b2e28At : CodeAt signImage 0x2e28#64 b2e28Words :=
  Code.codeAt 1930 b2e28Words (by decide) (by decide +kernel)
shrincs_block b2e28Sym := symRun {noAlias:=true} b2e28Words 0x2e28#64 3
abbrev b2e28 (s : MachineState) := b2e28Sym.res.toState s
theorem b2e28_steps (s : MachineState) (p : s.pc=0x2e28#64) (valid : b2e28Sym.res.obligs s) :
    Steps signImage s 2 2 (b2e28 s) :=
  symRun_sound b2e28Sym b2e28At s p valid

def b2e30Words : List (BitVec 32) := [0x001c8e93#32]
theorem b2e30At : CodeAt signImage 0x2e30#64 b2e30Words :=
  Code.codeAt 1932 b2e30Words (by decide) (by decide +kernel)
shrincs_block b2e30Sym := symRun {noAlias:=true} b2e30Words 0x2e30#64 2
abbrev b2e30 (s : MachineState) := b2e30Sym.res.toState s
theorem b2e30_steps (s : MachineState) (p : s.pc=0x2e30#64) (valid : b2e30Sym.res.obligs s) :
    Steps signImage s 1 1 (b2e30 s) :=
  symRun_sound b2e30Sym b2e30At s p valid

def b2e34Words : List (BitVec 32) := [0x07d12823#32]
theorem b2e34At : CodeAt signImage 0x2e34#64 b2e34Words :=
  Code.codeAt 1933 b2e34Words (by decide) (by decide +kernel)
def b2e34 (s : MachineState) := (StoreKind.write s (s.getReg .x2+signExtend12 112#12) (s.getReg .x29) .w).setPC (s.pc+4)
theorem b2e34_steps (s : MachineState) (p : s.pc=0x2e34#64) (valid : accessValid (s.getReg .x2+signExtend12 112#12) 4=true) :
    Steps signImage s 1 1 (b2e34 s) := by
  have hf : fetch signImage s=some (.base (.SW .x2 .x29 112#12)) := (CodeAt.fetch b2e34At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SW .x2 .x29 112#12))=some (.store .w .x2 .x29 (signExtend12 112#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl

def b2e38Words : List (BitVec 32) := [0x002c9c93#32,0x019e0cb3#32]
theorem b2e38At : CodeAt signImage 0x2e38#64 b2e38Words :=
  Code.codeAt 1934 b2e38Words (by decide) (by decide +kernel)
shrincs_block b2e38Sym := symRun {noAlias:=true} b2e38Words 0x2e38#64 3
abbrev b2e38 (s : MachineState) := b2e38Sym.res.toState s
theorem b2e38_steps (s : MachineState) (p : s.pc=0x2e38#64) (valid : b2e38Sym.res.obligs s) :
    Steps signImage s 2 2 (b2e38 s) :=
  symRun_sound b2e38Sym b2e38At s p valid
#print axioms b2dfc_steps
end ShrincsGolfCandidate.Caps2833.WirePackProof.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b2e40Words : List (BitVec 32) := [0x016ca023#32]
theorem b2e40At : CodeAt signImage 0x2e40#64 b2e40Words :=
  Code.codeAt 1936 b2e40Words (by decide) (by decide +kernel)
def b2e40 (s : MachineState) := (StoreKind.write s (s.getReg .x25+signExtend12 0#12) (s.getReg .x22) .w).setPC (s.pc+4)
theorem b2e40_steps (s : MachineState) (p : s.pc=0x2e40#64) (valid : accessValid (s.getReg .x25+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b2e40 s) := by
  have hf : fetch signImage s=some (.base (.SW .x25 .x22 0#12)) := (CodeAt.fetch b2e40At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SW .x25 .x22 0#12))=some (.store .w .x25 .x22 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl

def b2e44Words : List (BitVec 32) := [0x02400e93#32,0x03d60b33#32,0xfffb0b13#32,0x000a8b93#32,0x0100006f#32]
theorem b2e44At : CodeAt signImage 0x2e44#64 b2e44Words :=
  Code.codeAt 1937 b2e44Words (by decide) (by decide +kernel)
shrincs_block b2e44Sym := symRun {noAlias:=true} b2e44Words 0x2e44#64 6
abbrev b2e44 (s : MachineState) := b2e44Sym.res.toState s
theorem b2e44_steps (s : MachineState) (p : s.pc=0x2e44#64) (valid : b2e44Sym.res.obligs s) :
    Steps signImage s 5 8 (b2e44 s) :=
  symRun_sound b2e44Sym b2e44At s p valid

def b2e58Words : List (BitVec 32) := [0xfffb8b9b#32,0xfffa8a93#32,0x060b8a63#32]
theorem b2e58At : CodeAt signImage 0x2e58#64 b2e58Words :=
  Code.codeAt 1942 b2e58Words (by decide) (by decide +kernel)
shrincs_block b2e58Sym := symRun {noAlias:=true} b2e58Words 0x2e58#64 4
abbrev b2e58 (s : MachineState) := b2e58Sym.res.toState s
theorem b2e58_steps (s : MachineState) (p : s.pc=0x2e58#64) (valid : b2e58Sym.res.obligs s) :
    Steps signImage s 3 3 (b2e58 s) :=
  symRun_sound b2e58Sym b2e58At s p valid

def b2e64Words : List (BitVec 32) := [0x015b0eb3#32,0x020e9e93#32,0x01eede93#32,0x01df8eb3#32]
theorem b2e64At : CodeAt signImage 0x2e64#64 b2e64Words :=
  Code.codeAt 1945 b2e64Words (by decide) (by decide +kernel)
shrincs_block b2e64Sym := symRun {noAlias:=true} b2e64Words 0x2e64#64 5
abbrev b2e64 (s : MachineState) := b2e64Sym.res.toState s
theorem b2e64_steps (s : MachineState) (p : s.pc=0x2e64#64) (valid : b2e64Sym.res.obligs s) :
    Steps signImage s 4 4 (b2e64 s) :=
  symRun_sound b2e64Sym b2e64At s p valid

def b2e74Words : List (BitVec 32) := [0x07012c83#32]
theorem b2e74At : CodeAt signImage 0x2e74#64 b2e74Words :=
  Code.codeAt 1949 b2e74Words (by decide) (by decide +kernel)
def b2e74 (s : MachineState) := (s.setReg .x25 (LoadKind.read s (s.getReg .x2+signExtend12 112#12) .w)).setPC (s.pc+4)
theorem b2e74_steps (s : MachineState) (p : s.pc=0x2e74#64) (valid : accessValid (s.getReg .x2+signExtend12 112#12) 4=true) :
    Steps signImage s 1 1 (b2e74 s) := by
  have hf : fetch signImage s=some (.base (.LW .x25 .x2 112#12)) := (CodeAt.fetch b2e74At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LW .x25 .x2 112#12))=some (.load .w .x25 .x2 (signExtend12 112#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2e78Words : List (BitVec 32) := [0x000eec03#32]
theorem b2e78At : CodeAt signImage 0x2e78#64 b2e78Words :=
  Code.codeAt 1950 b2e78Words (by decide) (by decide +kernel)
def b2e78 (s : MachineState) := (s.setReg .x24 (LoadKind.read s (s.getReg .x29+signExtend12 0#12) .wu)).setPC (s.pc+4)
theorem b2e78_steps (s : MachineState) (p : s.pc=0x2e78#64) (valid : accessValid (s.getReg .x29+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b2e78 s) := by
  have hf : fetch signImage s=some (.base (.LWU .x24 .x29 0#12)) := (CodeAt.fetch b2e78At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x24 .x29 0#12))=some (.load .wu .x24 .x29 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2e7cWords : List (BitVec 32) := [0x020c8c63#32]
theorem b2e7cAt : CodeAt signImage 0x2e7c#64 b2e7cWords :=
  Code.codeAt 1951 b2e7cWords (by decide) (by decide +kernel)
shrincs_block b2e7cSym := symRun {noAlias:=true} b2e7cWords 0x2e7c#64 2
abbrev b2e7c (s : MachineState) := b2e7cSym.res.toState s
theorem b2e7c_steps (s : MachineState) (p : s.pc=0x2e7c#64) (valid : b2e7cSym.res.obligs s) :
    Steps signImage s 1 1 (b2e7c s) :=
  symRun_sound b2e7cSym b2e7cAt s p valid

def b2e80Words : List (BitVec 32) := [0x00000c93#32,0x02410d13#32]
theorem b2e80At : CodeAt signImage 0x2e80#64 b2e80Words :=
  Code.codeAt 1952 b2e80Words (by decide) (by decide +kernel)
shrincs_block b2e80Sym := symRun {noAlias:=true} b2e80Words 0x2e80#64 3
abbrev b2e80 (s : MachineState) := b2e80Sym.res.toState s
theorem b2e80_steps (s : MachineState) (p : s.pc=0x2e80#64) (valid : b2e80Sym.res.obligs s) :
    Steps signImage s 2 2 (b2e80 s) :=
  symRun_sound b2e80Sym b2e80At s p valid

def b2e88Words : List (BitVec 32) := [0x000d6e83#32]
theorem b2e88At : CodeAt signImage 0x2e88#64 b2e88Words :=
  Code.codeAt 1954 b2e88Words (by decide) (by decide +kernel)
def b2e88 (s : MachineState) := (s.setReg .x29 (LoadKind.read s (s.getReg .x26+signExtend12 0#12) .wu)).setPC (s.pc+4)
theorem b2e88_steps (s : MachineState) (p : s.pc=0x2e88#64) (valid : accessValid (s.getReg .x26+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b2e88 s) := by
  have hf : fetch signImage s=some (.base (.LWU .x29 .x26 0#12)) := (CodeAt.fetch b2e88At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x29 .x26 0#12))=some (.load .wu .x29 .x26 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2e8cWords : List (BitVec 32) := [0x034e8eb3#32,0x018e8eb3#32]
theorem b2e8cAt : CodeAt signImage 0x2e8c#64 b2e8cWords :=
  Code.codeAt 1955 b2e8cWords (by decide) (by decide +kernel)
shrincs_block b2e8cSym := symRun {noAlias:=true} b2e8cWords 0x2e8c#64 3
abbrev b2e8c (s : MachineState) := b2e8cSym.res.toState s
theorem b2e8c_steps (s : MachineState) (p : s.pc=0x2e8c#64) (valid : b2e8cSym.res.obligs s) :
    Steps signImage s 2 5 (b2e8c s) :=
  symRun_sound b2e8cSym b2e8cAt s p valid
#print axioms b2e40_steps
end ShrincsGolfCandidate.Caps2833.WirePackProof.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b2e94Words : List (BitVec 32) := [0x01dd2023#32]
theorem b2e94At : CodeAt signImage 0x2e94#64 b2e94Words :=
  Code.codeAt 1957 b2e94Words (by decide) (by decide +kernel)
def b2e94 (s : MachineState) := (StoreKind.write s (s.getReg .x26+signExtend12 0#12) (s.getReg .x29) .w).setPC (s.pc+4)
theorem b2e94_steps (s : MachineState) (p : s.pc=0x2e94#64) (valid : accessValid (s.getReg .x26+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b2e94 s) := by
  have hf : fetch signImage s=some (.base (.SW .x26 .x29 0#12)) := (CodeAt.fetch b2e94At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SW .x26 .x29 0#12))=some (.store .w .x26 .x29 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl

def b2e98Words : List (BitVec 32) := [0x07016d83#32]
theorem b2e98At : CodeAt signImage 0x2e98#64 b2e98Words :=
  Code.codeAt 1958 b2e98Words (by decide) (by decide +kernel)
def b2e98 (s : MachineState) := (s.setReg .x27 (LoadKind.read s (s.getReg .x2+signExtend12 112#12) .wu)).setPC (s.pc+4)
theorem b2e98_steps (s : MachineState) (p : s.pc=0x2e98#64) (valid : accessValid (s.getReg .x2+signExtend12 112#12) 4=true) :
    Steps signImage s 1 1 (b2e98 s) := by
  have hf : fetch signImage s=some (.base (.LWU .x27 .x2 112#12)) := (CodeAt.fetch b2e98At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x27 .x2 112#12))=some (.load .wu .x27 .x2 (signExtend12 112#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2e9cWords : List (BitVec 32) := [0x020edc13#32,0x001c8c93#32,0x004d0d13#32,0xffbce0e3#32]
theorem b2e9cAt : CodeAt signImage 0x2e9c#64 b2e9cWords :=
  Code.codeAt 1959 b2e9cWords (by decide) (by decide +kernel)
shrincs_block b2e9cSym := symRun {noAlias:=true} b2e9cWords 0x2e9c#64 5
abbrev b2e9c (s : MachineState) := b2e9cSym.res.toState s
theorem b2e9c_steps (s : MachineState) (p : s.pc=0x2e9c#64) (valid : b2e9cSym.res.obligs s) :
    Steps signImage s 4 4 (b2e9c s) :=
  symRun_sound b2e9cSym b2e9cAt s p valid

def b2eacWords : List (BitVec 32) := [0x000c1863#32]
theorem b2eacAt : CodeAt signImage 0x2eac#64 b2eacWords :=
  Code.codeAt 1963 b2eacWords (by decide) (by decide +kernel)
shrincs_block b2eacSym := symRun {noAlias:=true} b2eacWords 0x2eac#64 2
abbrev b2eac (s : MachineState) := b2eacSym.res.toState s
theorem b2eac_steps (s : MachineState) (p : s.pc=0x2eac#64) (valid : b2eacSym.res.obligs s) :
    Steps signImage s 1 1 (b2eac s) :=
  symRun_sound b2eacSym b2eacAt s p valid

def b2eb0Words : List (BitVec 32) := [0xfa9ff06f#32]
theorem b2eb0At : CodeAt signImage 0x2eb0#64 b2eb0Words :=
  Code.codeAt 1964 b2eb0Words (by decide) (by decide +kernel)
shrincs_block b2eb0Sym := symRun {noAlias:=true} b2eb0Words 0x2eb0#64 2
abbrev b2eb0 (s : MachineState) := b2eb0Sym.res.toState s
theorem b2eb0_steps (s : MachineState) (p : s.pc=0x2eb0#64) (valid : b2eb0Sym.res.obligs s) :
    Steps signImage s 1 1 (b2eb0 s) :=
  symRun_sound b2eb0Sym b2eb0At s p valid

def b2eb4Words : List (BitVec 32) := [0x00000d93#32,0xfa0c00e3#32]
theorem b2eb4At : CodeAt signImage 0x2eb4#64 b2eb4Words :=
  Code.codeAt 1965 b2eb4Words (by decide) (by decide +kernel)
shrincs_block b2eb4Sym := symRun {noAlias:=true} b2eb4Words 0x2eb4#64 3
abbrev b2eb4 (s : MachineState) := b2eb4Sym.res.toState s
theorem b2eb4_steps (s : MachineState) (p : s.pc=0x2eb4#64) (valid : b2eb4Sym.res.obligs s) :
    Steps signImage s 2 2 (b2eb4 s) :=
  symRun_sound b2eb4Sym b2eb4At s p valid

def b2ebcWords : List (BitVec 32) := [0x001d8e93#32]
theorem b2ebcAt : CodeAt signImage 0x2ebc#64 b2ebcWords :=
  Code.codeAt 1967 b2ebcWords (by decide) (by decide +kernel)
shrincs_block b2ebcSym := symRun {noAlias:=true} b2ebcWords 0x2ebc#64 2
abbrev b2ebc (s : MachineState) := b2ebcSym.res.toState s
theorem b2ebc_steps (s : MachineState) (p : s.pc=0x2ebc#64) (valid : b2ebcSym.res.obligs s) :
    Steps signImage s 1 1 (b2ebc s) :=
  symRun_sound b2ebcSym b2ebcAt s p valid

def b2ec0Words : List (BitVec 32) := [0x07d12823#32]
theorem b2ec0At : CodeAt signImage 0x2ec0#64 b2ec0Words :=
  Code.codeAt 1968 b2ec0Words (by decide) (by decide +kernel)
def b2ec0 (s : MachineState) := (StoreKind.write s (s.getReg .x2+signExtend12 112#12) (s.getReg .x29) .w).setPC (s.pc+4)
theorem b2ec0_steps (s : MachineState) (p : s.pc=0x2ec0#64) (valid : accessValid (s.getReg .x2+signExtend12 112#12) 4=true) :
    Steps signImage s 1 1 (b2ec0 s) := by
  have hf : fetch signImage s=some (.base (.SW .x2 .x29 112#12)) := (CodeAt.fetch b2ec0At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SW .x2 .x29 112#12))=some (.store .w .x2 .x29 (signExtend12 112#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl

def b2ec4Words : List (BitVec 32) := [0x002d9d93#32,0x01be0db3#32]
theorem b2ec4At : CodeAt signImage 0x2ec4#64 b2ec4Words :=
  Code.codeAt 1969 b2ec4Words (by decide) (by decide +kernel)
shrincs_block b2ec4Sym := symRun {noAlias:=true} b2ec4Words 0x2ec4#64 3
abbrev b2ec4 (s : MachineState) := b2ec4Sym.res.toState s
theorem b2ec4_steps (s : MachineState) (p : s.pc=0x2ec4#64) (valid : b2ec4Sym.res.obligs s) :
    Steps signImage s 2 2 (b2ec4 s) :=
  symRun_sound b2ec4Sym b2ec4At s p valid

def b2eccWords : List (BitVec 32) := [0x018da023#32]
theorem b2eccAt : CodeAt signImage 0x2ecc#64 b2eccWords :=
  Code.codeAt 1971 b2eccWords (by decide) (by decide +kernel)
def b2ecc (s : MachineState) := (StoreKind.write s (s.getReg .x27+signExtend12 0#12) (s.getReg .x24) .w).setPC (s.pc+4)
theorem b2ecc_steps (s : MachineState) (p : s.pc=0x2ecc#64) (valid : accessValid (s.getReg .x27+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b2ecc s) := by
  have hf : fetch signImage s=some (.base (.SW .x27 .x24 0#12)) := (CodeAt.fetch b2eccAt s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SW .x27 .x24 0#12))=some (.store .w .x27 .x24 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl
#print axioms b2e94_steps
end ShrincsGolfCandidate.Caps2833.WirePackProof.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b2ed0Words : List (BitVec 32) := [0xf89ff06f#32]
theorem b2ed0At : CodeAt signImage 0x2ed0#64 b2ed0Words :=
  Code.codeAt 1972 b2ed0Words (by decide) (by decide +kernel)
shrincs_block b2ed0Sym := symRun {noAlias:=true} b2ed0Words 0x2ed0#64 2
abbrev b2ed0 (s : MachineState) := b2ed0Sym.res.toState s
theorem b2ed0_steps (s : MachineState) (p : s.pc=0x2ed0#64) (valid : b2ed0Sym.res.obligs s) :
    Steps signImage s 1 1 (b2ed0 s) :=
  symRun_sound b2ed0Sym b2ed0At s p valid

def b2ed4Words : List (BitVec 32) := [0x24b00a93#32,0x00760463#32]
theorem b2ed4At : CodeAt signImage 0x2ed4#64 b2ed4Words :=
  Code.codeAt 1973 b2ed4Words (by decide) (by decide +kernel)
shrincs_block b2ed4Sym := symRun {noAlias:=true} b2ed4Words 0x2ed4#64 3
abbrev b2ed4 (s : MachineState) := b2ed4Sym.res.toState s
theorem b2ed4_steps (s : MachineState) (p : s.pc=0x2ed4#64) (valid : b2ed4Sym.res.obligs s) :
    Steps signImage s 2 2 (b2ed4 s) :=
  symRun_sound b2ed4Sym b2ed4At s p valid

def b2edcWords : List (BitVec 32) := [0x22100a93#32]
theorem b2edcAt : CodeAt signImage 0x2edc#64 b2edcWords :=
  Code.codeAt 1975 b2edcWords (by decide) (by decide +kernel)
shrincs_block b2edcSym := symRun {noAlias:=true} b2edcWords 0x2edc#64 2
abbrev b2edc (s : MachineState) := b2edcSym.res.toState s
theorem b2edc_steps (s : MachineState) (p : s.pc=0x2edc#64) (valid : b2edcSym.res.obligs s) :
    Steps signImage s 1 1 (b2edc s) :=
  symRun_sound b2edcSym b2edcAt s p valid

def b2ee0Words : List (BitVec 32) := [0x07016b03#32]
theorem b2ee0At : CodeAt signImage 0x2ee0#64 b2ee0Words :=
  Code.codeAt 1976 b2ee0Words (by decide) (by decide +kernel)
def b2ee0 (s : MachineState) := (s.setReg .x22 (LoadKind.read s (s.getReg .x2+signExtend12 112#12) .wu)).setPC (s.pc+4)
theorem b2ee0_steps (s : MachineState) (p : s.pc=0x2ee0#64) (valid : accessValid (s.getReg .x2+signExtend12 112#12) 4=true) :
    Steps signImage s 1 1 (b2ee0 s) := by
  have hf : fetch signImage s=some (.base (.LWU .x22 .x2 112#12)) := (CodeAt.fetch b2ee0At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x22 .x2 112#12))=some (.load .wu .x22 .x2 (signExtend12 112#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2ee4Words : List (BitVec 32) := [0xc80b00e3#32]
theorem b2ee4At : CodeAt signImage 0x2ee4#64 b2ee4Words :=
  Code.codeAt 1977 b2ee4Words (by decide) (by decide +kernel)
shrincs_block b2ee4Sym := symRun {noAlias:=true} b2ee4Words 0x2ee4#64 2
abbrev b2ee4 (s : MachineState) := b2ee4Sym.res.toState s
theorem b2ee4_steps (s : MachineState) (p : s.pc=0x2ee4#64) (valid : b2ee4Sym.res.obligs s) :
    Steps signImage s 1 1 (b2ee4 s) :=
  symRun_sound b2ee4Sym b2ee4At s p valid

def b2ee8Words : List (BitVec 32) := [0x00000b93#32,0x22100e93#32,0x03d60eb3#32,0x01d50eb3#32,0x279e8c13#32,0x00c0006f#32]
theorem b2ee8At : CodeAt signImage 0x2ee8#64 b2ee8Words :=
  Code.codeAt 1978 b2ee8Words (by decide) (by decide +kernel)
shrincs_block b2ee8Sym := symRun {noAlias:=true} b2ee8Words 0x2ee8#64 7
abbrev b2ee8 (s : MachineState) := b2ee8Sym.res.toState s
theorem b2ee8_steps (s : MachineState) (p : s.pc=0x2ee8#64) (valid : b2ee8Sym.res.obligs s) :
    Steps signImage s 6 9 (b2ee8 s) :=
  symRun_sound b2ee8Sym b2ee8At s p valid

def b2f00Words : List (BitVec 32) := [0x001b8b93#32,0xc76b80e3#32]
theorem b2f00At : CodeAt signImage 0x2f00#64 b2f00Words :=
  Code.codeAt 1984 b2f00Words (by decide) (by decide +kernel)
shrincs_block b2f00Sym := symRun {noAlias:=true} b2f00Words 0x2f00#64 3
abbrev b2f00 (s : MachineState) := b2f00Sym.res.toState s
theorem b2f00_steps (s : MachineState) (p : s.pc=0x2f00#64) (valid : b2f00Sym.res.obligs s) :
    Steps signImage s 2 2 (b2f00 s) :=
  symRun_sound b2f00Sym b2f00At s p valid

def b2f08Words : List (BitVec 32) := [0x005b9d93#32,0x41ba8cbb#32,0x02000e93#32,0x01dce463#32]
theorem b2f08At : CodeAt signImage 0x2f08#64 b2f08Words :=
  Code.codeAt 1986 b2f08Words (by decide) (by decide +kernel)
shrincs_block b2f08Sym := symRun {noAlias:=true} b2f08Words 0x2f08#64 5
abbrev b2f08 (s : MachineState) := b2f08Sym.res.toState s
theorem b2f08_steps (s : MachineState) (p : s.pc=0x2f08#64) (valid : b2f08Sym.res.obligs s) :
    Steps signImage s 4 4 (b2f08 s) :=
  symRun_sound b2f08Sym b2f08At s p valid

def b2f18Words : List (BitVec 32) := [0x02000c93#32]
theorem b2f18At : CodeAt signImage 0x2f18#64 b2f18Words :=
  Code.codeAt 1990 b2f18Words (by decide) (by decide +kernel)
shrincs_block b2f18Sym := symRun {noAlias:=true} b2f18Words 0x2f18#64 2
abbrev b2f18 (s : MachineState) := b2f18Sym.res.toState s
theorem b2f18_steps (s : MachineState) (p : s.pc=0x2f18#64) (valid : b2f18Sym.res.obligs s) :
    Steps signImage s 1 1 (b2f18 s) :=
  symRun_sound b2f18Sym b2f18At s p valid

def b2f1cWords : List (BitVec 32) := [0x002b9e93#32,0x01de0eb3#32]
theorem b2f1cAt : CodeAt signImage 0x2f1c#64 b2f1cWords :=
  Code.codeAt 1991 b2f1cWords (by decide) (by decide +kernel)
shrincs_block b2f1cSym := symRun {noAlias:=true} b2f1cWords 0x2f1c#64 3
abbrev b2f1c (s : MachineState) := b2f1cSym.res.toState s
theorem b2f1c_steps (s : MachineState) (p : s.pc=0x2f1c#64) (valid : b2f1cSym.res.obligs s) :
    Steps signImage s 2 2 (b2f1c s) :=
  symRun_sound b2f1cSym b2f1cAt s p valid
#print axioms b2ed0_steps
end ShrincsGolfCandidate.Caps2833.WirePackProof.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b2f24Words : List (BitVec 32) := [0x000ead03#32]
theorem b2f24At : CodeAt signImage 0x2f24#64 b2f24Words :=
  Code.codeAt 1993 b2f24Words (by decide) (by decide +kernel)
def b2f24 (s : MachineState) := (s.setReg .x26 (LoadKind.read s (s.getReg .x29+signExtend12 0#12) .w)).setPC (s.pc+4)
theorem b2f24_steps (s : MachineState) (p : s.pc=0x2f24#64) (valid : accessValid (s.getReg .x29+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b2f24 s) := by
  have hf : fetch signImage s=some (.base (.LW .x26 .x29 0#12)) := (CodeAt.fetch b2f24At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LW .x26 .x29 0#12))=some (.load .w .x26 .x29 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2f28Words : List (BitVec 32) := [0x01bc0db3#32,0x0340006f#32]
theorem b2f28At : CodeAt signImage 0x2f28#64 b2f28Words :=
  Code.codeAt 1994 b2f28Words (by decide) (by decide +kernel)
shrincs_block b2f28Sym := symRun {noAlias:=true} b2f28Words 0x2f28#64 3
abbrev b2f28 (s : MachineState) := b2f28Sym.res.toState s
theorem b2f28_steps (s : MachineState) (p : s.pc=0x2f28#64) (valid : b2f28Sym.res.obligs s) :
    Steps signImage s 2 2 (b2f28 s) :=
  symRun_sound b2f28Sym b2f28At s p valid

def b2f30Words : List (BitVec 32) := [0x001994bb#32,0x003ddf1b#32]
theorem b2f30At : CodeAt signImage 0x2f30#64 b2f30Words :=
  Code.codeAt 1996 b2f30Words (by decide) (by decide +kernel)
shrincs_block b2f30Sym := symRun {noAlias:=true} b2f30Words 0x2f30#64 3
abbrev b2f30 (s : MachineState) := b2f30Sym.res.toState s
theorem b2f30_steps (s : MachineState) (p : s.pc=0x2f30#64) (valid : b2f30Sym.res.obligs s) :
    Steps signImage s 2 2 (b2f30 s) :=
  symRun_sound b2f30Sym b2f30At s p valid

def b2f38Words : List (BitVec 32) := [0x050f4403#32]
theorem b2f38At : CodeAt signImage 0x2f38#64 b2f38Words :=
  Code.codeAt 1998 b2f38Words (by decide) (by decide +kernel)
def b2f38 (s : MachineState) := (s.setReg .x8 (LoadKind.read s (s.getReg .x30+signExtend12 80#12) .bu)).setPC (s.pc+4)
theorem b2f38_steps (s : MachineState) (p : s.pc=0x2f38#64) (valid : accessValid (s.getReg .x30+signExtend12 80#12) 1=true) :
    Steps signImage s 1 1 (b2f38 s) := by
  have hf : fetch signImage s=some (.base (.LBU .x8 .x30 80#12)) := (CodeAt.fetch b2f38At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LBU .x8 .x30 80#12))=some (.load .bu .x8 .x30 (signExtend12 80#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2f3cWords : List (BitVec 32) := [0xfff4c493#32,0x009d74b3#32,0x01d49ebb#32,0x01d46eb3#32]
theorem b2f3cAt : CodeAt signImage 0x2f3c#64 b2f3cWords :=
  Code.codeAt 1999 b2f3cWords (by decide) (by decide +kernel)
shrincs_block b2f3cSym := symRun {noAlias:=true} b2f3cWords 0x2f3c#64 5
abbrev b2f3c (s : MachineState) := b2f3cSym.res.toState s
theorem b2f3c_steps (s : MachineState) (p : s.pc=0x2f3c#64) (valid : b2f3cSym.res.obligs s) :
    Steps signImage s 4 4 (b2f3c s) :=
  symRun_sound b2f3cSym b2f3cAt s p valid

def b2f4cWords : List (BitVec 32) := [0x05df0823#32]
theorem b2f4cAt : CodeAt signImage 0x2f4c#64 b2f4cWords :=
  Code.codeAt 2003 b2f4cWords (by decide) (by decide +kernel)
def b2f4c (s : MachineState) := (StoreKind.write s (s.getReg .x30+signExtend12 80#12) (s.getReg .x29) .b).setPC (s.pc+4)
theorem b2f4c_steps (s : MachineState) (p : s.pc=0x2f4c#64) (valid : accessValid (s.getReg .x30+signExtend12 80#12) 1=true) :
    Steps signImage s 1 1 (b2f4c s) := by
  have hf : fetch signImage s=some (.base (.SB .x30 .x29 80#12)) := (CodeAt.fetch b2f4cAt s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SB .x30 .x29 80#12))=some (.store .b .x30 .x29 (signExtend12 80#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl

def b2f50Words : List (BitVec 32) := [0x001d5d3b#32,0x401c8cbb#32,0x01b08db3#32,0xfa0c82e3#32]
theorem b2f50At : CodeAt signImage 0x2f50#64 b2f50Words :=
  Code.codeAt 2004 b2f50Words (by decide) (by decide +kernel)
shrincs_block b2f50Sym := symRun {noAlias:=true} b2f50Words 0x2f50#64 5
abbrev b2f50 (s : MachineState) := b2f50Sym.res.toState s
theorem b2f50_steps (s : MachineState) (p : s.pc=0x2f50#64) (valid : b2f50Sym.res.obligs s) :
    Steps signImage s 4 4 (b2f50 s) :=
  symRun_sound b2f50Sym b2f50At s p valid

def b2f60Words : List (BitVec 32) := [0x007dfe93#32,0x41d900b3#32,0xfd90e4e3#32]
theorem b2f60At : CodeAt signImage 0x2f60#64 b2f60Words :=
  Code.codeAt 2008 b2f60Words (by decide) (by decide +kernel)
shrincs_block b2f60Sym := symRun {noAlias:=true} b2f60Words 0x2f60#64 4
abbrev b2f60 (s : MachineState) := b2f60Sym.res.toState s
theorem b2f60_steps (s : MachineState) (p : s.pc=0x2f60#64) (valid : b2f60Sym.res.obligs s) :
    Steps signImage s 3 3 (b2f60 s) :=
  symRun_sound b2f60Sym b2f60At s p valid

def b2f6cWords : List (BitVec 32) := [0x000c8093#32,0xfc1ff06f#32]
theorem b2f6cAt : CodeAt signImage 0x2f6c#64 b2f6cWords :=
  Code.codeAt 2011 b2f6cWords (by decide) (by decide +kernel)
shrincs_block b2f6cSym := symRun {noAlias:=true} b2f6cWords 0x2f6c#64 3
abbrev b2f6c (s : MachineState) := b2f6cSym.res.toState s
theorem b2f6c_steps (s : MachineState) (p : s.pc=0x2f6c#64) (valid : b2f6cSym.res.obligs s) :
    Steps signImage s 2 2 (b2f6c s) :=
  symRun_sound b2f6cSym b2f6cAt s p valid

def b2f74Words : List (BitVec 32) := [0x00000b13#32,0x00070a93#32,0xc40714e3#32]
theorem b2f74At : CodeAt signImage 0x2f74#64 b2f74Words :=
  Code.codeAt 2013 b2f74Words (by decide) (by decide +kernel)
shrincs_block b2f74Sym := symRun {noAlias:=true} b2f74Words 0x2f74#64 4
abbrev b2f74 (s : MachineState) := b2f74Sym.res.toState s
theorem b2f74_steps (s : MachineState) (p : s.pc=0x2f74#64) (valid : b2f74Sym.res.obligs s) :
    Steps signImage s 3 3 (b2f74 s) :=
  symRun_sound b2f74Sym b2f74At s p valid
#print axioms b2f24_steps
end ShrincsGolfCandidate.Caps2833.WirePackProof.Block
end

section

namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Mul0
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open Block
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
def state (s : MachineState) := (b2bb0 (b2bac (b2ba8 (b2ba0 (b2b9c s)))))
def value (s : MachineState) : Word :=
  (s.getWord32 (s.getReg .x25)).zeroExtend 64 * s.getReg .x24 + s.getReg .x21
def written (s : MachineState) := s.setWord32 (s.getReg .x25) ((value s).truncate 32)
def cap (s : MachineState) := ((written s).getWord32 (s.getReg .x2+112)).zeroExtend 64
theorem run (s : MachineState) (p : s.pc = 0x2b9c#64)
    (pa : accessValid (s.getReg .x25) 4=true) (sp : accessValid (s.getReg .x2+112#64) 4=true) :
    Steps signImage s 9 12 (state s) := by
  let a := b2b9c s
  let b := b2ba0 a
  let c := b2ba8 b
  let d := b2bac c
  have p1 : a.pc=0x2ba0#64 := by change s.pc+4=_;rw [p];rfl
  have p2 : b.pc=0x2ba8#64 := rfl
  have p3 : c.pc=0x2bac#64 := rfl
  have p4 : d.pc=0x2bb0#64 := rfl
  have A : accessValid (s.getReg .x25+signExtend12 0#12) 4=true := by
    change accessValid (s.getReg .x25+0#64) 4=true
    simpa only [BitVec.add_zero] using pa
  exact ((((b2b9c_steps s p A).trans (b2ba0_steps a p1 (by trivial))).trans
    (b2ba8_steps b p2 A)).trans (b2bac_steps c p3 sp)).trans (b2bb0_steps d p4 (by trivial))

theorem effect (s : MachineState) :
    (state s).getReg .x21=value s >>> 32 ∧
    (state s).getReg .x25=s.getReg .x25+4 ∧
    (state s).getReg .x23=s.getReg .x23+1 ∧
    (state s).getReg .x22=cap s ∧
    (∀q,(state s).getMem q=(written s).getMem q) ∧
    (state s).pc=(if (s.getReg .x23+1).ult (cap s) then 0x2b9c#64 else 0x2bc0#64) := by
  have addr (v : Word) : v+signExtend12 0#12=v := by
    change v+0#64=v;exact BitVec.add_zero v
  simp only [state,b2b9c,b2ba0,b2ba8,b2bac,b2bb0,Result.toState_pc,Result.toState_getReg,
    b2ba0Sym.res,b2bb0Sym.res,RegFile.get,E.eval,BinOp.eval,LoadKind.read,StoreKind.write,addr]
  exact ⟨rfl,rfl,rfl,rfl,fun _=>rfl,rfl⟩
#print axioms run
#print axioms effect
end ShrincsGolfCandidate.Caps2833.WirePackProof.Mul0
end

section

namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Mul1
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open Block
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
def state (s : MachineState) := (b2c08 (b2c04 (b2c00 (b2bf8 (b2bf4 s)))))
def value (s : MachineState) : Word :=
  (s.getWord32 (s.getReg .x25)).zeroExtend 64 * s.getReg .x21 + s.getReg .x23
def written (s : MachineState) := s.setWord32 (s.getReg .x25) ((value s).truncate 32)
def cap (s : MachineState) := ((written s).getWord32 (s.getReg .x2+112)).zeroExtend 64
theorem run (s : MachineState) (p : s.pc = 0x2bf4#64)
    (pa : accessValid (s.getReg .x25) 4=true) (sp : accessValid (s.getReg .x2+112#64) 4=true) :
    Steps signImage s 9 12 (state s) := by
  let a := b2bf4 s
  let b := b2bf8 a
  let c := b2c00 b
  let d := b2c04 c
  have p1 : a.pc=0x2bf8#64 := by change s.pc+4=_;rw [p];rfl
  have p2 : b.pc=0x2c00#64 := rfl
  have p3 : c.pc=0x2c04#64 := rfl
  have p4 : d.pc=0x2c08#64 := rfl
  have A : accessValid (s.getReg .x25+signExtend12 0#12) 4=true := by
    change accessValid (s.getReg .x25+0#64) 4=true
    simpa only [BitVec.add_zero] using pa
  exact ((((b2bf4_steps s p A).trans (b2bf8_steps a p1 (by trivial))).trans
    (b2c00_steps b p2 A)).trans (b2c04_steps c p3 sp)).trans (b2c08_steps d p4 (by trivial))

theorem effect (s : MachineState) :
    (state s).getReg .x23=value s >>> 32 ∧
    (state s).getReg .x25=s.getReg .x25+4 ∧
    (state s).getReg .x24=s.getReg .x24+1 ∧
    (state s).getReg .x22=cap s ∧
    (∀q,(state s).getMem q=(written s).getMem q) ∧
    (state s).pc=(if (s.getReg .x24+1).ult (cap s) then 0x2bf4#64 else 0x2c18#64) := by
  have addr (v : Word) : v+signExtend12 0#12=v := by
    change v+0#64=v;exact BitVec.add_zero v
  simp only [state,b2bf4,b2bf8,b2c00,b2c04,b2c08,Result.toState_pc,Result.toState_getReg,
    b2bf8Sym.res,b2c08Sym.res,RegFile.get,E.eval,BinOp.eval,LoadKind.read,StoreKind.write,addr]
  exact ⟨rfl,rfl,rfl,rfl,fun _=>rfl,rfl⟩
#print axioms run
#print axioms effect
end ShrincsGolfCandidate.Caps2833.WirePackProof.Mul1
end
