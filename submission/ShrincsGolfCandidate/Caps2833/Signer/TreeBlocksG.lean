import ShrincsGolfCandidate.Caps2833.Signer.Code
import ShrincsGolfCandidate.F5_2871.Machine.RvTactic

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Block
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b166cWords : List (BitVec 32) := [0x0c2a8513#32,0xf7dff06f#32]
theorem b166cAt : CodeAt signImage 0x166c#64 b166cWords :=
  Code.codeAt 411 b166cWords (by decide) (by decide +kernel)
shrincs_block b166cSym := symRun {noAlias:=true} b166cWords 0x166c#64 3
abbrev b166c (s : MachineState) := b166cSym.res.toState s
theorem b166c_steps (s : MachineState) (p : s.pc=0x166c#64) (valid : b166cSym.res.obligs s) :
    Steps signImage s 2 2 (b166c s) :=
  symRun_sound b166cSym b166cAt s p valid

def b1674Words : List (BitVec 32) := [0x17605863#32]
theorem b1674At : CodeAt signImage 0x1674#64 b1674Words :=
  Code.codeAt 413 b1674Words (by decide) (by decide +kernel)
shrincs_block b1674Sym := symRun {noAlias:=true} b1674Words 0x1674#64 2
abbrev b1674 (s : MachineState) := b1674Sym.res.toState s
theorem b1674_steps (s : MachineState) (p : s.pc=0x1674#64) (valid : b1674Sym.res.obligs s) :
    Steps signImage s 1 1 (b1674 s) :=
  symRun_sound b1674Sym b1674At s p valid

def b1678Words : List (BitVec 32) := [0x02041513#32,0x01855513#32,0x000016b7#32,0x0206871b#32,0x00e50733#32,0x00344793#32,0x00100813#32,0x01800893#32,0x00020337#32,0x00009537#32,0xcef5039b#32,0x00005537#32]
theorem b1678At : CodeAt signImage 0x1678#64 b1678Words :=
  Code.codeAt 414 b1678Words (by decide) (by decide +kernel)
shrincs_block b1678Sym := symRun {noAlias:=true} b1678Words 0x1678#64 13
abbrev b1678 (s : MachineState) := b1678Sym.res.toState s
theorem b1678_steps (s : MachineState) (p : s.pc=0x1678#64) (valid : b1678Sym.res.obligs s) :
    Steps signImage s 12 12 (b1678 s) :=
  symRun_sound b1678Sym b1678At s p valid

def b16a8Words : List (BitVec 32) := [0x6b150e1b#32,0x00010eb7#32]
theorem b16a8At : CodeAt signImage 0x16a8#64 b16a8Words :=
  Code.codeAt 426 b16a8Words (by decide) (by decide +kernel)
shrincs_block b16a8Sym := symRun {noAlias:=true} b16a8Words 0x16a8#64 3
abbrev b16a8 (s : MachineState) := b16a8Sym.res.toState s
theorem b16a8_steps (s : MachineState) (p : s.pc=0x16a8#64) (valid : b16a8Sym.res.obligs s) :
    Steps signImage s 2 2 (b16a8 s) :=
  symRun_sound b16a8Sym b16a8At s p valid

def b16b0Words : List (BitVec 32) := [0x000b0f13#32,0xfffb0b13#32,0x008b4513#32,0x00a7e533#32,0x01681fbb#32,0x00051663#32]
theorem b16b0At : CodeAt signImage 0x16b0#64 b16b0Words :=
  Code.codeAt 428 b16b0Words (by decide) (by decide +kernel)
shrincs_block b16b0Sym := symRun {noAlias:=true} b16b0Words 0x16b0#64 7
abbrev b16b0 (s : MachineState) := b16b0Sym.res.toState s
theorem b16b0_steps (s : MachineState) (p : s.pc=0x16b0#64) (valid : b16b0Sym.res.obligs s) :
    Steps signImage s 6 6 (b16b0 s) :=
  symRun_sound b16b0Sym b16b0At s p valid

def b16c8Words : List (BitVec 32) := [0x03e00a93#32,0x00c0006f#32]
theorem b16c8At : CodeAt signImage 0x16c8#64 b16c8Words :=
  Code.codeAt 434 b16c8Words (by decide) (by decide +kernel)
shrincs_block b16c8Sym := symRun {noAlias:=true} b16c8Words 0x16c8#64 3
abbrev b16c8 (s : MachineState) := b16c8Sym.res.toState s
theorem b16c8_steps (s : MachineState) (p : s.pc=0x16c8#64) (valid : b16c8Sym.res.obligs s) :
    Steps signImage s 2 2 (b16c8 s) :=
  symRun_sound b16c8Sym b16c8At s p valid

def b16d0Words : List (BitVec 32) := [0x020f9513#32,0x02055a93#32]
theorem b16d0At : CodeAt signImage 0x16d0#64 b16d0Words :=
  Code.codeAt 436 b16d0Words (by decide) (by decide +kernel)
shrincs_block b16d0Sym := symRun {noAlias:=true} b16d0Words 0x16d0#64 3
abbrev b16d0 (s : MachineState) := b16d0Sym.res.toState s
theorem b16d0_steps (s : MachineState) (p : s.pc=0x16d0#64) (valid : b16d0Sym.res.obligs s) :
    Steps signImage s 2 2 (b16d0 s) :=
  symRun_sound b16d0Sym b16d0At s p valid

def b16d8Words : List (BitVec 32) := [0x001f9c13#32,0x00070c93#32]
theorem b16d8At : CodeAt signImage 0x16d8#64 b16d8Words :=
  Code.codeAt 438 b16d8Words (by decide) (by decide +kernel)
shrincs_block b16d8Sym := symRun {noAlias:=true} b16d8Words 0x16d8#64 3
abbrev b16d8 (s : MachineState) := b16d8Sym.res.toState s
theorem b16d8_steps (s : MachineState) (p : s.pc=0x16d8#64) (valid : b16d8Sym.res.obligs s) :
    Steps signImage s 2 2 (b16d8 s) :=
  symRun_sound b16d8Sym b16d8At s p valid

def b16e0Words : List (BitVec 32) := [0x020c1513#32,0x02055513#32,0x03150533#32,0x00650533#32,0x001c0593#32,0x02059593#32,0x0205d593#32,0x031585b3#32,0x006585b3#32,0x00053603#32,0x00853283#32,0x01053503#32]
theorem b16e0At : CodeAt signImage 0x16e0#64 b16e0Words :=
  Code.codeAt 440 b16e0Words (by decide) (by decide +kernel)
shrincs_block b16e0Sym := symRun {noAlias:=true} b16e0Words 0x16e0#64 13
abbrev b16e0 (s : MachineState) := b16e0Sym.res.toState s
theorem b16e0_steps (s : MachineState) (p : s.pc=0x16e0#64) (valid : b16e0Sym.res.obligs s) :
    Steps signImage s 12 18 (b16e0 s) :=
  symRun_sound b16e0Sym b16e0At s p valid

def b1710Words : List (BitVec 32) := [0x0005b483#32,0x0085b903#32,0x0105b583#32,0x03913c23#32,0x05313023#32,0x04c13423#32,0x03051513#32,0x00556533#32,0x04a13823#32,0x04913c23#32,0x03059593#32,0x0125e533#32]
theorem b1710At : CodeAt signImage 0x1710#64 b1710Words :=
  Code.codeAt 452 b1710Words (by decide) (by decide +kernel)
shrincs_block b1710Sym := symRun {noAlias:=true} b1710Words 0x1710#64 13
abbrev b1710 (s : MachineState) := b1710Sym.res.toState s
theorem b1710_steps (s : MachineState) (p : s.pc=0x1710#64) (valid : b1710Sym.res.obligs s) :
    Steps signImage s 12 12 (b1710 s) :=
  symRun_sound b1710Sym b1710At s p valid
#print axioms b166c_steps
end ShrincsGolfCandidate.Caps2833.Signer.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Block
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b1740Words : List (BitVec 32) := [0x06a13023#32,0x06013423#32,0x06013823#32,0x03810513#32,0x04000593#32,0x01810613#32,0x00000293#32]
theorem b1740At : CodeAt signImage 0x1740#64 b1740Words :=
  Code.codeAt 464 b1740Words (by decide) (by decide +kernel)
shrincs_block b1740Sym := symRun {noAlias:=true} b1740Words 0x1740#64 8
abbrev b1740 (s : MachineState) := b1740Sym.res.toState s
theorem b1740_steps (s : MachineState) (p : s.pc=0x1740#64) (valid : b1740Sym.res.obligs s) :
    Steps signImage s 7 7 (b1740 s) :=
  symRun_sound b1740Sym b1740At s p valid

def b175cWords : List (BitVec 32) := [0x00000073#32]
theorem b175cAt : CodeAt signImage 0x175c#64 b175cWords :=
  Code.codeAt 471 b175cWords (by decide) (by decide +kernel)
theorem b175c_fetch (s : MachineState) (p : s.pc=0x175c#64) :
    fetch signImage s=some (.base .ECALL) := (CodeAt.fetch b175cAt s p).trans rfl

def b1760Words : List (BitVec 32) := [0x03013503#32,0x02813583#32,0x02013603#32,0x01813283#32,0x00aa3c23#32,0x00ba3823#32,0x00ca3423#32,0x005a3023#32,0x020f9513#32,0x02055513#32,0x03150533#32,0x00650533#32]
theorem b1760At : CodeAt signImage 0x1760#64 b1760Words :=
  Code.codeAt 472 b1760Words (by decide) (by decide +kernel)
shrincs_block b1760Sym := symRun {noAlias:=true} b1760Words 0x1760#64 13
abbrev b1760 (s : MachineState) := b1760Sym.res.toState s
theorem b1760_steps (s : MachineState) (p : s.pc=0x1760#64) (valid : b1760Sym.res.obligs s) :
    Steps signImage s 12 15 (b1760 s) :=
  symRun_sound b1760Sym b1760At s p valid

def b1790Words : List (BitVec 32) := [0x008a3583#32,0x000a3603#32,0x010a3283#32,0x018a3483#32,0x01059593#32,0x0105d593#32,0x0272f2b3#32,0x0274f4b3#32,0x03c484b3#32,0x005482b3#32,0x0272f2b3#32,0x00c53023#32]
theorem b1790At : CodeAt signImage 0x1790#64 b1790Words :=
  Code.codeAt 484 b1790Words (by decide) (by decide +kernel)
shrincs_block b1790Sym := symRun {noAlias:=true} b1790Words 0x1790#64 13
abbrev b1790 (s : MachineState) := b1790Sym.res.toState s
theorem b1790_steps (s : MachineState) (p : s.pc=0x1790#64) (valid : b1790Sym.res.obligs s) :
    Steps signImage s 12 24 (b1790 s) :=
  symRun_sound b1790Sym b1790At s p valid

def b17c0Words : List (BitVec 32) := [0x00b53423#32,0x00553823#32,0x002c0c13#32,0x001f8f93#32,0xfffa8a93#32,0x01dc8cb3#32,0xf00a94e3#32]
theorem b17c0At : CodeAt signImage 0x17c0#64 b17c0Words :=
  Code.codeAt 496 b17c0Words (by decide) (by decide +kernel)
shrincs_block b17c0Sym := symRun {noAlias:=true} b17c0Words 0x17c0#64 8
abbrev b17c0 (s : MachineState) := b17c0Sym.res.toState s
theorem b17c0_steps (s : MachineState) (p : s.pc=0x17c0#64) (valid : b17c0Sym.res.obligs s) :
    Steps signImage s 7 7 (b17c0 s) :=
  symRun_sound b17c0Sym b17c0At s p valid

def b17dcWords : List (BitVec 32) := [0x00d70733#32,0xede848e3#32]
theorem b17dcAt : CodeAt signImage 0x17dc#64 b17dcWords :=
  Code.codeAt 503 b17dcWords (by decide) (by decide +kernel)
shrincs_block b17dcSym := symRun {noAlias:=true} b17dcWords 0x17dc#64 3
abbrev b17dc (s : MachineState) := b17dcSym.res.toState s
theorem b17dc_steps (s : MachineState) (p : s.pc=0x17dc#64) (valid : b17dcSym.res.obligs s) :
    Steps signImage s 2 2 (b17dc s) :=
  symRun_sound b17dcSym b17dcAt s p valid

def b17e4Words : List (BitVec 32) := [0x0a0d4a63#32]
theorem b17e4At : CodeAt signImage 0x17e4#64 b17e4Words :=
  Code.codeAt 505 b17e4Words (by decide) (by decide +kernel)
shrincs_block b17e4Sym := symRun {noAlias:=true} b17e4Words 0x17e4#64 2
abbrev b17e4 (s : MachineState) := b17e4Sym.res.toState s
theorem b17e4_steps (s : MachineState) (p : s.pc=0x17e4#64) (valid : b17e4Sym.res.obligs s) :
    Steps signImage s 1 1 (b17e4 s) :=
  symRun_sound b17e4Sym b17e4At s p valid

def b17e8Words : List (BitVec 32) := [0x00300513#32,0x00a41a63#32]
theorem b17e8At : CodeAt signImage 0x17e8#64 b17e8Words :=
  Code.codeAt 506 b17e8Words (by decide) (by decide +kernel)
shrincs_block b17e8Sym := symRun {noAlias:=true} b17e8Words 0x17e8#64 3
abbrev b17e8 (s : MachineState) := b17e8Sym.res.toState s
theorem b17e8_steps (s : MachineState) (p : s.pc=0x17e8#64) (valid : b17e8Sym.res.obligs s) :
    Steps signImage s 2 2 (b17e8 s) :=
  symRun_sound b17e8Sym b17e8At s p valid

def b17f0Words : List (BitVec 32) := [0x07b00513#32,0x03a56063#32]
theorem b17f0At : CodeAt signImage 0x17f0#64 b17f0Words :=
  Code.codeAt 508 b17f0Words (by decide) (by decide +kernel)
shrincs_block b17f0Sym := symRun {noAlias:=true} b17f0Words 0x17f0#64 3
abbrev b17f0 (s : MachineState) := b17f0Sym.res.toState s
theorem b17f0_steps (s : MachineState) (p : s.pc=0x17f0#64) (valid : b17f0Sym.res.obligs s) :
    Steps signImage s 2 2 (b17f0 s) :=
  symRun_sound b17f0Sym b17f0At s p valid

def b17f8Words : List (BitVec 32) := [0x200d6613#32,0x01c0006f#32]
theorem b17f8At : CodeAt signImage 0x17f8#64 b17f8Words :=
  Code.codeAt 510 b17f8Words (by decide) (by decide +kernel)
shrincs_block b17f8Sym := symRun {noAlias:=true} b17f8Words 0x17f8#64 3
abbrev b17f8 (s : MachineState) := b17f8Sym.res.toState s
theorem b17f8_steps (s : MachineState) (p : s.pc=0x17f8#64) (valid : b17f8Sym.res.obligs s) :
    Steps signImage s 2 2 (b17f8 s) :=
  symRun_sound b17f8Sym b17f8At s p valid
#print axioms b1740_steps
end ShrincsGolfCandidate.Caps2833.Signer.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Block
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b1800Words : List (BitVec 32) := [0x00813503#32,0x01a5063b#32,0x00200513#32,0x00a67663#32]
theorem b1800At : CodeAt signImage 0x1800#64 b1800Words :=
  Code.codeAt 512 b1800Words (by decide) (by decide +kernel)
shrincs_block b1800Sym := symRun {noAlias:=true} b1800Words 0x1800#64 5
abbrev b1800 (s : MachineState) := b1800Sym.res.toState s
theorem b1800_steps (s : MachineState) (p : s.pc=0x1800#64) (valid : b1800Sym.res.obligs s) :
    Steps signImage s 4 4 (b1800 s) :=
  symRun_sound b1800Sym b1800At s p valid

def b1810Words : List (BitVec 32) := [0x0880006f#32]
theorem b1810At : CodeAt signImage 0x1810#64 b1810Words :=
  Code.codeAt 516 b1810Words (by decide) (by decide +kernel)
shrincs_block b1810Sym := symRun {noAlias:=true} b1810Words 0x1810#64 2
abbrev b1810 (s : MachineState) := b1810Sym.res.toState s
theorem b1810_steps (s : MachineState) (p : s.pc=0x1810#64) (valid : b1810Sym.res.obligs s) :
    Steps signImage s 1 1 (b1810 s) :=
  symRun_sound b1810Sym b1810At s p valid

def b1814Words : List (BitVec 32) := [0x0c2d061b#32]
theorem b1814At : CodeAt signImage 0x1814#64 b1814Words :=
  Code.codeAt 517 b1814Words (by decide) (by decide +kernel)
shrincs_block b1814Sym := symRun {noAlias:=true} b1814Words 0x1814#64 2
abbrev b1814 (s : MachineState) := b1814Sym.res.toState s
theorem b1814_steps (s : MachineState) (p : s.pc=0x1814#64) (valid : b1814Sym.res.obligs s) :
    Steps signImage s 1 1 (b1814 s) :=
  symRun_sound b1814Sym b1814At s p valid

def b1818Words : List (BitVec 32) := [0x01013503#32,0x00451513#32,0x00ffb597#32,0xcf458593#32,0x00a58533#32,0x00241413#32,0x00850533#32]
theorem b1818At : CodeAt signImage 0x1818#64 b1818Words :=
  Code.codeAt 518 b1818Words (by decide) (by decide +kernel)
shrincs_block b1818Sym := symRun {noAlias:=true} b1818Words 0x1818#64 8
abbrev b1818 (s : MachineState) := b1818Sym.res.toState s
theorem b1818_steps (s : MachineState) (p : s.pc=0x1818#64) (valid : b1818Sym.res.obligs s) :
    Steps signImage s 7 7 (b1818 s) :=
  symRun_sound b1818Sym b1818At s p valid

def b1834Words : List (BitVec 32) := [0x00052503#32]
theorem b1834At : CodeAt signImage 0x1834#64 b1834Words :=
  Code.codeAt 525 b1834Words (by decide) (by decide +kernel)
def b1834 (s : MachineState) := (s.setReg .x10 (LoadKind.read s (s.getReg .x10+signExtend12 0#12) .w)).setPC (s.pc+4)
theorem b1834_steps (s : MachineState) (p : s.pc=0x1834#64) (valid : accessValid (s.getReg .x10+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b1834 s) := by
  have hf : fetch signImage s=some (.base (.LW .x10 .x10 0#12)) := (CodeAt.fetch b1834At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LW .x10 .x10 0#12))=some (.load .w .x10 .x10 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b1838Words : List (BitVec 32) := [0x01800593#32,0x000126b7#32,0x8106869b#32,0x00020737#32,0x00300793#32]
theorem b1838At : CodeAt signImage 0x1838#64 b1838Words :=
  Code.codeAt 526 b1838Words (by decide) (by decide +kernel)
shrincs_block b1838Sym := symRun {noAlias:=true} b1838Words 0x1838#64 6
abbrev b1838 (s : MachineState) := b1838Sym.res.toState s
theorem b1838_steps (s : MachineState) (p : s.pc=0x1838#64) (valid : b1838Sym.res.obligs s) :
    Steps signImage s 5 5 (b1838 s) :=
  symRun_sound b1838Sym b1838At s p valid

def b184cWords : List (BitVec 32) := [0x00060813#32,0x02051613#32,0x00184893#32,0x02089893#32,0x0208d893#32,0x02b888b3#32,0x00e888b3#32,0x0108b283#32,0x02065613#32,0x02b60633#32,0x00d60633#32,0x00563823#32]
theorem b184cAt : CodeAt signImage 0x184c#64 b184cWords :=
  Code.codeAt 531 b184cWords (by decide) (by decide +kernel)
shrincs_block b184cSym := symRun {noAlias:=true} b184cWords 0x184c#64 13
abbrev b184c (s : MachineState) := b184cSym.res.toState s
theorem b184c_steps (s : MachineState) (p : s.pc=0x184c#64) (valid : b184cSym.res.obligs s) :
    Steps signImage s 12 18 (b184c s) :=
  symRun_sound b184cSym b184cAt s p valid

def b187cWords : List (BitVec 32) := [0x0088b283#32,0x00563423#32,0x0008b883#32,0x01163023#32,0x0018561b#32,0x00150513#32,0xfb07ece3#32]
theorem b187cAt : CodeAt signImage 0x187c#64 b187cWords :=
  Code.codeAt 543 b187cWords (by decide) (by decide +kernel)
shrincs_block b187cSym := symRun {noAlias:=true} b187cWords 0x187c#64 8
abbrev b187c (s : MachineState) := b187cSym.res.toState s
theorem b187c_steps (s : MachineState) (p : s.pc=0x187c#64) (valid : b187cSym.res.obligs s) :
    Steps signImage s 7 7 (b187c s) :=
  symRun_sound b187cSym b187cAt s p valid

def b1898Words : List (BitVec 32) := [0x0d813083#32,0x0d013403#32,0x0c813483#32,0x0c013903#32,0x0b813983#32,0x0b013a03#32,0x0a813a83#32,0x0a013b03#32,0x09813b83#32,0x09013c03#32,0x08813c83#32,0x08013d03#32]
theorem b1898At : CodeAt signImage 0x1898#64 b1898Words :=
  Code.codeAt 550 b1898Words (by decide) (by decide +kernel)
shrincs_block b1898Sym := symRun {noAlias:=true} b1898Words 0x1898#64 13
abbrev b1898 (s : MachineState) := b1898Sym.res.toState s
theorem b1898_steps (s : MachineState) (p : s.pc=0x1898#64) (valid : b1898Sym.res.obligs s) :
    Steps signImage s 12 12 (b1898 s) :=
  symRun_sound b1898Sym b1898At s p valid

def b18c8Words : List (BitVec 32) := [0x07813d83#32,0x0e010113#32,0x00008067#32]
theorem b18c8At : CodeAt signImage 0x18c8#64 b18c8Words :=
  Code.codeAt 562 b18c8Words (by decide) (by decide +kernel)
shrincs_block b18c8Sym := symRun {noAlias:=true} b18c8Words 0x18c8#64 4
abbrev b18c8 (s : MachineState) := b18c8Sym.res.toState s
theorem b18c8_steps (s : MachineState) (p : s.pc=0x18c8#64) (valid : b18c8Sym.res.obligs s) :
    Steps signImage s 3 3 (b18c8 s) :=
  symRun_sound b18c8Sym b18c8At s p valid
#print axioms b1800_steps
end ShrincsGolfCandidate.Caps2833.Signer.Block
end
