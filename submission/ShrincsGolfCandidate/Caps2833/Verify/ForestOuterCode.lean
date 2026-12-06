import ShrincsGolfCandidate.Caps2833.Verify.Code
import ShrincsGolfCandidate.F5_2871.Machine.RvTactic

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Verify.Block
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b2fc8Words : List (BitVec 32) := [0x001b08b7#32]
theorem b2fc8At : CodeAt verifyImage 0x2fc8#64 b2fc8Words :=
  Code.codeAt 2034 b2fc8Words (by decide) (by decide +kernel)
shrincs_block b2fc8Sym := symRun {noAlias:=true} b2fc8Words 0x2fc8#64 2
abbrev b2fc8 (s : MachineState) := b2fc8Sym.res.toState s
theorem b2fc8_steps (s : MachineState) (p : s.pc=0x2fc8#64) (valid : b2fc8Sym.res.obligs s) :
    Steps verifyImage s 1 1 (b2fc8 s) :=
  symRun_sound b2fc8Sym b2fc8At s p valid

def b2fccWords : List (BitVec 32) := [0x0008a503#32]
theorem b2fccAt : CodeAt verifyImage 0x2fcc#64 b2fccWords :=
  Code.codeAt 2035 b2fccWords (by decide) (by decide +kernel)
def b2fcc (s : MachineState) := (s.setReg .x10 (LoadKind.read s (s.getReg .x17+signExtend12 0#12) .w)).setPC (s.pc+4)
theorem b2fcc_steps (s : MachineState) (p : s.pc=0x2fcc#64) (valid : accessValid (s.getReg .x17+signExtend12 0#12) 4=true) :
    Steps verifyImage s 1 1 (b2fcc s) := by
  have hf : fetch verifyImage s=some (.base (.LW .x10 .x17 0#12)) := (CodeAt.fetch b2fccAt s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LW .x10 .x17 0#12))=some (.load .w .x10 .x17 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2fd0Words : List (BitVec 32) := [0x16050063#32]
theorem b2fd0At : CodeAt verifyImage 0x2fd0#64 b2fd0Words :=
  Code.codeAt 2036 b2fd0Words (by decide) (by decide +kernel)
shrincs_block b2fd0Sym := symRun {noAlias:=true} b2fd0Words 0x2fd0#64 2
abbrev b2fd0 (s : MachineState) := b2fd0Sym.res.toState s
theorem b2fd0_steps (s : MachineState) (p : s.pc=0x2fd0#64) (valid : b2fd0Sym.res.obligs s) :
    Steps verifyImage s 1 1 (b2fd0 s) :=
  symRun_sound b2fd0Sym b2fd0At s p valid

def b2fd4Words : List (BitVec 32) := [0x00000313#32,0x00000393#32,0xfff00e13#32,0x00300e93#32,0x023e9e93#32,0x00190f37#32,0x000095b7#32,0xcef58f9b#32,0x0180006f#32]
theorem b2fd4At : CodeAt verifyImage 0x2fd4#64 b2fd4Words :=
  Code.codeAt 2037 b2fd4Words (by decide) (by decide +kernel)
shrincs_block b2fd4Sym := symRun {noAlias:=true} b2fd4Words 0x2fd4#64 10
abbrev b2fd4 (s : MachineState) := b2fd4Sym.res.toState s
theorem b2fd4_steps (s : MachineState) (p : s.pc=0x2fd4#64) (valid : b2fd4Sym.res.obligs s) :
    Steps verifyImage s 9 9 (b2fd4 s) :=
  symRun_sound b2fd4Sym b2fd4At s p valid

def b300cWords : List (BitVec 32) := [0xf2c4a283#32]
theorem b300cAt : CodeAt verifyImage 0x300c#64 b300cWords :=
  Code.codeAt 2051 b300cWords (by decide) (by decide +kernel)
def b300c (s : MachineState) := (s.setReg .x5 (LoadKind.read s (s.getReg .x9+signExtend12 3884#12) .w)).setPC (s.pc+4)
theorem b300c_steps (s : MachineState) (p : s.pc=0x300c#64) (valid : accessValid (s.getReg .x9+signExtend12 3884#12) 4=true) :
    Steps verifyImage s 1 1 (b300c s) := by
  have hf : fetch verifyImage s=some (.base (.LW .x5 .x9 3884#12)) := (CodeAt.fetch b300cAt s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LW .x5 .x9 3884#12))=some (.load .w .x5 .x9 (signExtend12 3884#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b3010Words : List (BitVec 32) := [0x03138593#32,0x02059593#32,0x03d5b5b3#32,0x01e585b3#32,0x0005b903#32,0x0085b603#32,0x0105b583#32,0x0062dabb#32,0x001af293#32,0x00029a63#32]
theorem b3010At : CodeAt verifyImage 0x3010#64 b3010Words :=
  Code.codeAt 2052 b3010Words (by decide) (by decide +kernel)
shrincs_block b3010Sym := symRun {noAlias:=true} b3010Words 0x3010#64 11
abbrev b3010 (s : MachineState) := b3010Sym.res.toState s
theorem b3010_steps (s : MachineState) (p : s.pc=0x3010#64) (valid : b3010Sym.res.obligs s) :
    Steps verifyImage s 10 13 (b3010 s) :=
  symRun_sound b3010Sym b3010At s p valid

def b3038Words : List (BitVec 32) := [0x00080a13#32,0x00070293#32,0x00078993#32,0x01c0006f#32]
theorem b3038At : CodeAt verifyImage 0x3038#64 b3038Words :=
  Code.codeAt 2062 b3038Words (by decide) (by decide +kernel)
shrincs_block b3038Sym := symRun {noAlias:=true} b3038Words 0x3038#64 5
abbrev b3038 (s : MachineState) := b3038Sym.res.toState s
theorem b3038_steps (s : MachineState) (p : s.pc=0x3038#64) (valid : b3038Sym.res.obligs s) :
    Steps verifyImage s 4 4 (b3038 s) :=
  symRun_sound b3038Sym b3038At s p valid

def b3048Words : List (BitVec 32) := [0x00090a13#32,0x00060293#32,0x00058993#32,0x00078593#32,0x00070613#32,0x00080913#32]
theorem b3048At : CodeAt verifyImage 0x3048#64 b3048Words :=
  Code.codeAt 2066 b3048Words (by decide) (by decide +kernel)
shrincs_block b3048Sym := symRun {noAlias:=true} b3048Words 0x3048#64 7
abbrev b3048 (s : MachineState) := b3048Sym.res.toState s
theorem b3048_steps (s : MachineState) (p : s.pc=0x3048#64) (valid : b3048Sym.res.obligs s) :
    Steps verifyImage s 6 6 (b3048 s) :=
  symRun_sound b3048Sym b3048At s p valid

def b3060Words : List (BitVec 32) := [0x01c5043b#32,0x02041513#32,0x01855513#32,0x001ada9b#32,0x00ca9a93#32,0x00aa8533#32,0x01450513#32]
theorem b3060At : CodeAt verifyImage 0x3060#64 b3060Words :=
  Code.codeAt 2072 b3060Words (by decide) (by decide +kernel)
shrincs_block b3060Sym := symRun {noAlias:=true} b3060Words 0x3060#64 8
abbrev b3060 (s : MachineState) := b3060Sym.res.toState s
theorem b3060_steps (s : MachineState) (p : s.pc=0x3060#64) (valid : b3060Sym.res.obligs s) :
    Steps verifyImage s 7 7 (b3060 s) :=
  symRun_sound b3060Sym b3060At s p valid

def b30fcWords : List (BitVec 32) := [0x03f67633#32,0x03f2f733#32,0x02d70733#32,0x00c70633#32,0x03f677b3#32,0x01059593#32,0x0105d593#32,0x03379613#32,0x00365613#32,0x00b66733#32,0x00d7d793#32,0x00050813#32,0xecdff06f#32]
theorem b30fcAt : CodeAt verifyImage 0x30fc#64 b30fcWords :=
  Code.codeAt 2111 b30fcWords (by decide) (by decide +kernel)
shrincs_block b30fcSym := symRun {noAlias:=true} b30fcWords 0x30fc#64 14
abbrev b30fc (s : MachineState) := b30fcSym.res.toState s
theorem b30fc_steps (s : MachineState) (p : s.pc=0x30fc#64) (valid : b30fcSym.res.obligs s) :
    Steps verifyImage s 13 25 (b30fc s) :=
  symRun_sound b30fcSym b30fcAt s p valid
#print axioms b2fc8_steps
end ShrincsGolfCandidate.Caps2833.Verify.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.Block
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b1714Words : List (BitVec 32) := [0x005633b3#32]
theorem b1714At : CodeAt verifyImage 0x1714#64 b1714Words :=
  Code.codeAt 453 b1714Words (by decide) (by decide +kernel)
shrincs_block b1714Sym := symRun {noAlias:=true} b1714Words 0x1714#64 2
abbrev b1714 (s : MachineState) := b1714Sym.res.toState s
theorem b1714_steps (s : MachineState) (p : s.pc=0x1714#64) (valid : b1714Sym.res.obligs s) :
    Steps verifyImage s 1 1 (b1714 s) :=
  symRun_sound b1714Sym b1714At s p valid

def b1718Words : List (BitVec 32) := [0x01141e3b#32,0xfff38393#32,0x0053f2b3#32,0x0063f333#32,0x0065beb3#32,0x40560633#32,0x41d60633#32,0x406585b3#32,0x01c3f2b3#32,0xfff8889b#32,0x00d2e6b3#32,0x05688463#32]
theorem b1718At : CodeAt verifyImage 0x1718#64 b1718Words :=
  Code.codeAt 454 b1718Words (by decide) (by decide +kernel)
shrincs_block b1718Sym := symRun {noAlias:=true} b1718Words 0x1718#64 13
abbrev b1718 (s : MachineState) := b1718Sym.res.toState s
theorem b1718_steps (s : MachineState) (p : s.pc=0x1718#64) (valid : b1718Sym.res.obligs s) :
    Steps verifyImage s 12 12 (b1718 s) :=
  symRun_sound b1718Sym b1718At s p valid

def b1748Words : List (BitVec 32) := [0x02089293#32,0x0202d293#32,0xfc028313#32,0x00034663#32]
theorem b1748At : CodeAt verifyImage 0x1748#64 b1748Words :=
  Code.codeAt 466 b1748Words (by decide) (by decide +kernel)
shrincs_block b1748Sym := symRun {noAlias:=true} b1748Words 0x1748#64 5
abbrev b1748 (s : MachineState) := b1748Sym.res.toState s
theorem b1748_steps (s : MachineState) (p : s.pc=0x1748#64) (valid : b1748Sym.res.obligs s) :
    Steps verifyImage s 4 4 (b1748 s) :=
  symRun_sound b1748Sym b1748At s p valid

def b1758Words : List (BitVec 32) := [0x005792b3#32,0x0180006f#32]
theorem b1758At : CodeAt verifyImage 0x1758#64 b1758Words :=
  Code.codeAt 470 b1758Words (by decide) (by decide +kernel)
shrincs_block b1758Sym := symRun {noAlias:=true} b1758Words 0x1758#64 3
abbrev b1758 (s : MachineState) := b1758Sym.res.toState s
theorem b1758_steps (s : MachineState) (p : s.pc=0x1758#64) (valid : b1758Sym.res.obligs s) :
    Steps verifyImage s 2 2 (b1758 s) :=
  symRun_sound b1758Sym b1758At s p valid

def b1760Words : List (BitVec 32) := [0x011813b3#32,0x0017de13#32,0xfff2c293#32,0x005e52b3#32,0x0053e2b3#32]
theorem b1760At : CodeAt verifyImage 0x1760#64 b1760Words :=
  Code.codeAt 472 b1760Words (by decide) (by decide +kernel)
shrincs_block b1760Sym := symRun {noAlias:=true} b1760Words 0x1760#64 6
abbrev b1760 (s : MachineState) := b1760Sym.res.toState s
theorem b1760_steps (s : MachineState) (p : s.pc=0x1760#64) (valid : b1760Sym.res.obligs s) :
    Steps verifyImage s 5 5 (b1760 s) :=
  symRun_sound b1760Sym b1760At s p valid

def b1774Words : List (BitVec 32) := [0x011793b3#32,0x43f35313#32,0x00737333#32,0xf8561ae3#32]
theorem b1774At : CodeAt verifyImage 0x1774#64 b1774Words :=
  Code.codeAt 477 b1774Words (by decide) (by decide +kernel)
shrincs_block b1774Sym := symRun {noAlias:=true} b1774Words 0x1774#64 5
abbrev b1774 (s : MachineState) := b1774Sym.res.toState s
theorem b1774_steps (s : MachineState) (p : s.pc=0x1774#64) (valid : b1774Sym.res.obligs s) :
    Steps verifyImage s 4 4 (b1774 s) :=
  symRun_sound b1774Sym b1774At s p valid

def b1784Words : List (BitVec 32) := [0x0065b3b3#32,0xf91ff06f#32]
theorem b1784At : CodeAt verifyImage 0x1784#64 b1784Words :=
  Code.codeAt 481 b1784Words (by decide) (by decide +kernel)
shrincs_block b1784Sym := symRun {noAlias:=true} b1784Words 0x1784#64 3
abbrev b1784 (s : MachineState) := b1784Sym.res.toState s
theorem b1784_steps (s : MachineState) (p : s.pc=0x1784#64) (valid : b1784Sym.res.obligs s) :
    Steps verifyImage s 2 2 (b1784 s) :=
  symRun_sound b1784Sym b1784At s p valid

def b178cWords : List (BitVec 32) := [0x004f1793#32,0xba0f881b#32,0x010787b3#32,0x0087b803#32,0x0007b783#32,0x02071713#32,0x02075713#32,0x02e80833#32,0x02e7b8b3#32,0x01088833#32,0x02e78733#32,0x02069693#32]
theorem b178cAt : CodeAt verifyImage 0x178c#64 b178cWords :=
  Code.codeAt 483 b178cWords (by decide) (by decide +kernel)
shrincs_block b178cSym := symRun {noAlias:=true} b178cWords 0x178c#64 13
abbrev b178c (s : MachineState) := b178cSym.res.toState s
theorem b178c_steps (s : MachineState) (p : s.pc=0x178c#64) (valid : b178cSym.res.obligs s) :
    Steps verifyImage s 12 21 (b178c s) :=
  symRun_sound b178cSym b178cAt s p valid

def b17bcWords : List (BitVec 32) := [0x0206d693#32,0x00d709b3#32,0x00e9b4b3#32,0x009804b3#32,0x01013683#32,0x2496ee63#32]
theorem b17bcAt : CodeAt verifyImage 0x17bc#64 b17bcWords :=
  Code.codeAt 495 b17bcWords (by decide) (by decide +kernel)
shrincs_block b17bcSym := symRun {noAlias:=true} b17bcWords 0x17bc#64 7
abbrev b17bc (s : MachineState) := b17bcSym.res.toState s
theorem b17bc_steps (s : MachineState) (p : s.pc=0x17bc#64) (valid : b17bcSym.res.obligs s) :
    Steps verifyImage s 6 6 (b17bc s) :=
  symRun_sound b17bcSym b17bcAt s p valid

def b17d4Words : List (BitVec 32) := [0x0005051b#32,0x09110693#32,0x04113423#32,0x000b8b13#32,0x000f0b93#32,0x00000097#32,0x838080e7#32]
theorem b17d4At : CodeAt verifyImage 0x17d4#64 b17d4Words :=
  Code.codeAt 501 b17d4Words (by decide) (by decide +kernel)
shrincs_block b17d4Sym := symRun {noAlias:=true} b17d4Words 0x17d4#64 8
abbrev b17d4 (s : MachineState) := b17d4Sym.res.toState s
theorem b17d4_steps (s : MachineState) (p : s.pc=0x17d4#64) (valid : b17d4Sym.res.obligs s) :
    Steps verifyImage s 7 7 (b17d4 s) :=
  symRun_sound b17d4Sym b17d4At s p valid
#print axioms b1714_steps
end ShrincsGolfCandidate.Caps2833.Verify.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.Block
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b158cWords : List (BitVec 32) := [0x05b13c23#32,0x002f1313#32,0x02813503#32,0x00650533#32]
theorem b158cAt : CodeAt verifyImage 0x158c#64 b158cWords :=
  Code.codeAt 355 b158cWords (by decide) (by decide +kernel)
shrincs_block b158cSym := symRun {noAlias:=true} b158cWords 0x158c#64 5
abbrev b158c (s : MachineState) := b158cSym.res.toState s
theorem b158c_steps (s : MachineState) (p : s.pc=0x158c#64) (valid : b158cSym.res.obligs s) :
    Steps verifyImage s 4 4 (b158c s) :=
  symRun_sound b158cSym b158cAt s p valid

def b159cWords : List (BitVec 32) := [0x00052c03#32]
theorem b159cAt : CodeAt verifyImage 0x159c#64 b159cWords :=
  Code.codeAt 359 b159cWords (by decide) (by decide +kernel)
def b159c (s : MachineState) := (s.setReg .x24 (LoadKind.read s (s.getReg .x10+signExtend12 0#12) .w)).setPC (s.pc+4)
theorem b159c_steps (s : MachineState) (p : s.pc=0x159c#64) (valid : accessValid (s.getReg .x10+signExtend12 0#12) 4=true) :
    Steps verifyImage s 1 1 (b159c s) := by
  have hf : fetch verifyImage s=some (.base (.LW .x24 .x10 0#12)) := (CodeAt.fetch b159cAt s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LW .x24 .x10 0#12))=some (.load .w .x24 .x10 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b15a0Words : List (BitVec 32) := [0x018b153b#32,0xfff54513#32,0x01757cb3#32,0x018bdbb3#32,0x418080bb#32,0x0010b513#32,0x001415b3#32,0x017585b3#32,0xfff50513#32,0x00b57933#32,0xffdf0813#32,0x00183513#32]
theorem b15a0At : CodeAt verifyImage 0x15a0#64 b15a0Words :=
  Code.codeAt 360 b15a0Words (by decide) (by decide +kernel)
shrincs_block b15a0Sym := symRun {noAlias:=true} b15a0Words 0x15a0#64 13
abbrev b15a0 (s : MachineState) := b15a0Sym.res.toState s
theorem b15a0_steps (s : MachineState) (p : s.pc=0x15a0#64) (valid : b15a0Sym.res.obligs s) :
    Steps verifyImage s 12 12 (b15a0 s) :=
  symRun_sound b15a0Sym b15a0At s p valid

def b15d0Words : List (BitVec 32) := [0x03013583#32,0x00a5f533#32,0x40a0053b#32,0x03e57513#32,0x00ac8dbb#32,0x003f1513#32,0x01f50533#32,0xbe053503#32,0x0c013583#32,0x0b813603#32,0x0b013683#32,0x0a813703#32]
theorem b15d0At : CodeAt verifyImage 0x15d0#64 b15d0Words :=
  Code.codeAt 372 b15d0Words (by decide) (by decide +kernel)
shrincs_block b15d0Sym := symRun {noAlias:=true} b15d0Words 0x15d0#64 13
abbrev b15d0 (s : MachineState) := b15d0Sym.res.toState s
theorem b15d0_steps (s : MachineState) (p : s.pc=0x15d0#64) (valid : b15d0Sym.res.obligs s) :
    Steps verifyImage s 12 12 (b15d0 s) :=
  symRun_sound b15d0Sym b15d0At s p valid

def b1600Words : List (BitVec 32) := [0x008f1893#32,0x020d9793#32,0x0147d793#32,0x02051513#32,0x00855513#32,0x01150533#32,0x00a78533#32,0x02450513#32,0x0ea13423#32,0x0f213823#32,0x0eb13c23#32,0x10c13023#32]
theorem b1600At : CodeAt verifyImage 0x1600#64 b1600Words :=
  Code.codeAt 384 b1600Words (by decide) (by decide +kernel)
shrincs_block b1600Sym := symRun {noAlias:=true} b1600Words 0x1600#64 13
abbrev b1600 (s : MachineState) := b1600Sym.res.toState s
theorem b1600_steps (s : MachineState) (p : s.pc=0x1600#64) (valid : b1600Sym.res.obligs s) :
    Steps verifyImage s 12 12 (b1600 s) :=
  symRun_sound b1600Sym b1600At s p valid

def b1630Words : List (BitVec 32) := [0x10d13423#32,0x10e13823#32,0x10013c23#32,0x12013023#32,0x0e810513#32,0x04000593#32,0x0c810613#32,0x00000293#32]
theorem b1630At : CodeAt verifyImage 0x1630#64 b1630Words :=
  Code.codeAt 396 b1630Words (by decide) (by decide +kernel)
shrincs_block b1630Sym := symRun {noAlias:=true} b1630Words 0x1630#64 9
abbrev b1630 (s : MachineState) := b1630Sym.res.toState s
theorem b1630_steps (s : MachineState) (p : s.pc=0x1630#64) (valid : b1630Sym.res.obligs s) :
    Steps verifyImage s 8 8 (b1630 s) :=
  symRun_sound b1630Sym b1630At s p valid

def b1650Words : List (BitVec 32) := [0x00000073#32]
theorem b1650At : CodeAt verifyImage 0x1650#64 b1650Words :=
  Code.codeAt 404 b1650Words (by decide) (by decide +kernel)
theorem b1650_fetch (s : MachineState) (p : s.pc=0x1650#64) :
    fetch verifyImage s=some (.base .ECALL) := (CodeAt.fetch b1650At s p).trans rfl

def b1654Words : List (BitVec 32) := [0x0d013503#32,0x0d813603#32,0x0e013683#32,0x0c813583#32,0x01457533#32,0x03a67633#32,0x03a6f6b3#32,0x035686b3#32,0x00c68633#32,0x03a67633#32,0x03061613#32,0x00a66633#32]
theorem b1654At : CodeAt verifyImage 0x1654#64 b1654Words :=
  Code.codeAt 405 b1654Words (by decide) (by decide +kernel)
shrincs_block b1654Sym := symRun {noAlias:=true} b1654Words 0x1654#64 13
abbrev b1654 (s : MachineState) := b1654Sym.res.toState s
theorem b1654_steps (s : MachineState) (p : s.pc=0x1654#64) (valid : b1654Sym.res.obligs s) :
    Steps verifyImage s 12 24 (b1654 s) :=
  symRun_sound b1654Sym b1654At s p valid

def b1684Words : List (BitVec 32) := [0x00c5e533#32,0x3a050263#32]
theorem b1684At : CodeAt verifyImage 0x1684#64 b1684Words :=
  Code.codeAt 417 b1684Words (by decide) (by decide +kernel)
shrincs_block b1684Sym := symRun {noAlias:=true} b1684Words 0x1684#64 3
abbrev b1684 (s : MachineState) := b1684Sym.res.toState s
theorem b1684_steps (s : MachineState) (p : s.pc=0x1684#64) (valid : b1684Sym.res.obligs s) :
    Steps verifyImage s 2 2 (b1684 s) :=
  symRun_sound b1684Sym b1684At s p valid

def b168cWords : List (BitVec 32) := [0x02013503#32,0x00af6533#32,0x00451713#32,0x00ffb697#32,0xf6068693#32,0x00e686b3#32,0x0086b783#32,0x00f60863#32]
theorem b168cAt : CodeAt verifyImage 0x168c#64 b168cWords :=
  Code.codeAt 419 b168cWords (by decide) (by decide +kernel)
shrincs_block b168cSym := symRun {noAlias:=true} b168cWords 0x168c#64 9
abbrev b168c (s : MachineState) := b168cSym.res.toState s
theorem b168c_steps (s : MachineState) (p : s.pc=0x168c#64) (valid : b168cSym.res.obligs s) :
    Steps verifyImage s 8 8 (b168c s) :=
  symRun_sound b168cSym b168cAt s p valid

def b16acWords : List (BitVec 32) := [0x00c7b6b3#32,0x00068a63#32]
theorem b16acAt : CodeAt verifyImage 0x16ac#64 b16acWords :=
  Code.codeAt 427 b16acWords (by decide) (by decide +kernel)
shrincs_block b16acSym := symRun {noAlias:=true} b16acWords 0x16ac#64 3
abbrev b16ac (s : MachineState) := b16acSym.res.toState s
theorem b16ac_steps (s : MachineState) (p : s.pc=0x16ac#64) (valid : b16acSym.res.obligs s) :
    Steps verifyImage s 2 2 (b16ac s) :=
  symRun_sound b16acSym b16acAt s p valid

def b16b4Words : List (BitVec 32) := [0x3780006f#32]
theorem b16b4At : CodeAt verifyImage 0x16b4#64 b16b4Words :=
  Code.codeAt 429 b16b4Words (by decide) (by decide +kernel)
shrincs_block b16b4Sym := symRun {noAlias:=true} b16b4Words 0x16b4#64 2
abbrev b16b4 (s : MachineState) := b16b4Sym.res.toState s
theorem b16b4_steps (s : MachineState) (p : s.pc=0x16b4#64) (valid : b16b4Sym.res.obligs s) :
    Steps verifyImage s 1 1 (b16b4 s) :=
  symRun_sound b16b4Sym b16b4At s p valid

def b16b8Words : List (BitVec 32) := [0x0006b683#32,0x00b6b6b3#32,0x36069663#32]
theorem b16b8At : CodeAt verifyImage 0x16b8#64 b16b8Words :=
  Code.codeAt 430 b16b8Words (by decide) (by decide +kernel)
shrincs_block b16b8Sym := symRun {noAlias:=true} b16b8Words 0x16b8#64 4
abbrev b16b8 (s : MachineState) := b16b8Sym.res.toState s
theorem b16b8_steps (s : MachineState) (p : s.pc=0x16b8#64) (valid : b16b8Sym.res.obligs s) :
    Steps verifyImage s 3 3 (b16b8 s) :=
  symRun_sound b16b8Sym b16b8At s p valid

def b16c4Words : List (BitVec 32) := [0x03113c23#32,0x05013023#32,0x01813783#32,0x00e78733#32,0x00073783#32,0x00873803#32,0x00ffb717#32,0xe7870713#32,0x06813883#32,0x01170733#32,0x06613023#32,0x00670733#32]
theorem b16c4At : CodeAt verifyImage 0x16c4#64 b16c4Words :=
  Code.codeAt 433 b16c4Words (by decide) (by decide +kernel)
shrincs_block b16c4Sym := symRun {noAlias:=true} b16c4Words 0x16c4#64 13
abbrev b16c4 (s : MachineState) := b16c4Sym.res.toState s
theorem b16c4_steps (s : MachineState) (p : s.pc=0x16c4#64) (valid : b16c4Sym.res.obligs s) :
    Steps verifyImage s 12 12 (b16c4 s) :=
  symRun_sound b16c4Sym b16c4At s p valid

def b16f4Words : List (BitVec 32) := [0x00072703#32]
theorem b16f4At : CodeAt verifyImage 0x16f4#64 b16f4Words :=
  Code.codeAt 445 b16f4Words (by decide) (by decide +kernel)
def b16f4 (s : MachineState) := (s.setReg .x14 (LoadKind.read s (s.getReg .x14+signExtend12 0#12) .w)).setPC (s.pc+4)
theorem b16f4_steps (s : MachineState) (p : s.pc=0x16f4#64) (valid : accessValid (s.getReg .x14+signExtend12 0#12) 4=true) :
    Steps verifyImage s 1 1 (b16f4 s) := by
  have hf : fetch verifyImage s=some (.base (.LW .x14 .x14 0#12)) := (CodeAt.fetch b16f4At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LW .x14 .x14 0#12))=some (.load .w .x14 .x14 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b16f8Words : List (BitVec 32) := [0x0015b893#32,0x41160633#32,0xfff58593#32,0x000108b7#32,0x00e8b8b3#32,0x00f88893#32,0x0380006f#32]
theorem b16f8At : CodeAt verifyImage 0x16f8#64 b16f8Words :=
  Code.codeAt 446 b16f8Words (by decide) (by decide +kernel)
shrincs_block b16f8Sym := symRun {noAlias:=true} b16f8Words 0x16f8#64 8
abbrev b16f8 (s : MachineState) := b16f8Sym.res.toState s
theorem b16f8_steps (s : MachineState) (p : s.pc=0x16f8#64) (valid : b16f8Sym.res.obligs s) :
    Steps verifyImage s 7 7 (b16f8 s) :=
  symRun_sound b16f8Sym b16f8At s p valid
#print axioms b158c_steps
end ShrincsGolfCandidate.Caps2833.Verify.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.Block
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b19e0Words : List (BitVec 32) := [0x0c013683#32,0x0b813503#32,0x0b013603#32,0x0a813583#32,0x02003703#32,0x02d71c63#32]
theorem b19e0At : CodeAt verifyImage 0x19e0#64 b19e0Words :=
  Code.codeAt 632 b19e0Words (by decide) (by decide +kernel)
shrincs_block b19e0Sym := symRun {noAlias:=true} b19e0Words 0x19e0#64 7
abbrev b19e0 (s : MachineState) := b19e0Sym.res.toState s
theorem b19e0_steps (s : MachineState) (p : s.pc=0x19e0#64) (valid : b19e0Sym.res.obligs s) :
    Steps verifyImage s 6 6 (b19e0 s) :=
  symRun_sound b19e0Sym b19e0At s p valid

def b19f8Words : List (BitVec 32) := [0x000096b7#32,0xcef6869b#32,0x02d67633#32,0x02d5f5b3#32,0x035585b3#32,0x00c585b3#32,0x02d5f5b3#32,0x02803603#32,0x01457533#32,0x03059593#32,0x00a5e533#32,0x00a64533#32,0x00a03433#32]
theorem b19f8At : CodeAt verifyImage 0x19f8#64 b19f8Words :=
  Code.codeAt 638 b19f8Words (by decide) (by decide +kernel)
shrincs_block b19f8Sym := symRun {noAlias:=true} b19f8Words 0x19f8#64 14
abbrev b19f8 (s : MachineState) := b19f8Sym.res.toState s
theorem b19f8_steps (s : MachineState) (p : s.pc=0x19f8#64) (valid : b19f8Sym.res.obligs s) :
    Steps verifyImage s 13 25 (b19f8 s) :=
  symRun_sound b19f8Sym b19f8At s p valid

def b1a2cWords : List (BitVec 32) := [0x00040513#32,0x18813083#32,0x18013403#32,0x17813483#32,0x17013903#32,0x16813983#32,0x16013a03#32,0x15813a83#32,0x15013b03#32,0x14813b83#32,0x14013c03#32,0x13813c83#32]
theorem b1a2cAt : CodeAt verifyImage 0x1a2c#64 b1a2cWords :=
  Code.codeAt 651 b1a2cWords (by decide) (by decide +kernel)
shrincs_block b1a2cSym := symRun {noAlias:=true} b1a2cWords 0x1a2c#64 13
abbrev b1a2c (s : MachineState) := b1a2cSym.res.toState s
theorem b1a2c_steps (s : MachineState) (p : s.pc=0x1a2c#64) (valid : b1a2cSym.res.obligs s) :
    Steps verifyImage s 12 12 (b1a2c s) :=
  symRun_sound b1a2cSym b1a2cAt s p valid

def b1a5cWords : List (BitVec 32) := [0x13013d03#32,0x12813d83#32,0x19010113#32,0x00008067#32]
theorem b1a5cAt : CodeAt verifyImage 0x1a5c#64 b1a5cWords :=
  Code.codeAt 663 b1a5cWords (by decide) (by decide +kernel)
shrincs_block b1a5cSym := symRun {noAlias:=true} b1a5cWords 0x1a5c#64 5
abbrev b1a5c (s : MachineState) := b1a5cSym.res.toState s
theorem b1a5c_steps (s : MachineState) (p : s.pc=0x1a5c#64) (valid : b1a5cSym.res.obligs s) :
    Steps verifyImage s 4 4 (b1a5c s) :=
  symRun_sound b1a5cSym b1a5cAt s p valid
#print axioms b19e0_steps
end ShrincsGolfCandidate.Caps2833.Verify.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.Block
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b17f0Words : List (BitVec 32) := [0x00ffb517#32,0xca450513#32,0x06813583#32,0x00b50533#32,0x06013583#32,0x00b50533#32]
theorem b17f0At : CodeAt verifyImage 0x17f0#64 b17f0Words :=
  Code.codeAt 508 b17f0Words (by decide) (by decide +kernel)
shrincs_block b17f0Sym := symRun {noAlias:=true} b17f0Words 0x17f0#64 7
abbrev b17f0 (s : MachineState) := b17f0Sym.res.toState s
theorem b17f0_steps (s : MachineState) (p : s.pc=0x17f0#64) (valid : b17f0Sym.res.obligs s) :
    Steps verifyImage s 6 6 (b17f0 s) :=
  symRun_sound b17f0Sym b17f0At s p valid

def b1808Words : List (BitVec 32) := [0x00056503#32]
theorem b1808At : CodeAt verifyImage 0x1808#64 b1808Words :=
  Code.codeAt 514 b1808Words (by decide) (by decide +kernel)
def b1808 (s : MachineState) := (s.setReg .x10 (LoadKind.read s (s.getReg .x10+signExtend12 0#12) .wu)).setPC (s.pc+4)
theorem b1808_steps (s : MachineState) (p : s.pc=0x1808#64) (valid : accessValid (s.getReg .x10+signExtend12 0#12) 4=true) :
    Steps verifyImage s 1 1 (b1808 s) := by
  have hf : fetch verifyImage s=some (.base (.LWU .x10 .x10 0#12)) := (CodeAt.fetch b1808At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x10 .x10 0#12))=some (.load .wu .x10 .x10 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b180cWords : List (BitVec 32) := [0x01800593#32,0x02b508b3#32,0x00011537#32,0x00a888b3#32,0x05713823#32,0x000b861b#32,0x000b0b93#32,0x07810513#32,0xfff00793#32,0x09110813#32,0x00813583#32,0x000d8693#32]
theorem b180cAt : CodeAt verifyImage 0x180c#64 b180cWords :=
  Code.codeAt 515 b180cWords (by decide) (by decide +kernel)
shrincs_block b180cSym := symRun {noAlias:=true} b180cWords 0x180c#64 13
abbrev b180c (s : MachineState) := b180cSym.res.toState s
theorem b180c_steps (s : MachineState) (p : s.pc=0x180c#64) (valid : b180cSym.res.obligs s) :
    Steps verifyImage s 12 15 (b180c s) :=
  symRun_sound b180cSym b180cAt s p valid

def b183cWords : List (BitVec 32) := [0x00090713#32,0x00000097#32,0x22c080e7#32]
theorem b183cAt : CodeAt verifyImage 0x183c#64 b183cWords :=
  Code.codeAt 527 b183cWords (by decide) (by decide +kernel)
shrincs_block b183cSym := symRun {noAlias:=true} b183cWords 0x183c#64 4
abbrev b183c (s : MachineState) := b183cSym.res.toState s
theorem b183c_steps (s : MachineState) (p : s.pc=0x183c#64) (valid : b183cSym.res.obligs s) :
    Steps verifyImage s 3 3 (b183c s) :=
  symRun_sound b183cSym b183cAt s p valid

def b1848Words : List (BitVec 32) := [0x04813083#32,0xfff00b13#32,0x05813d83#32,0xd20c00e3#32]
theorem b1848At : CodeAt verifyImage 0x1848#64 b1848Words :=
  Code.codeAt 530 b1848Words (by decide) (by decide +kernel)
shrincs_block b1848Sym := symRun {noAlias:=true} b1848Words 0x1848#64 5
abbrev b1848 (s : MachineState) := b1848Sym.res.toState s
theorem b1848_steps (s : MachineState) (p : s.pc=0x1848#64) (valid : b1848Sym.res.obligs s) :
    Steps verifyImage s 4 4 (b1848 s) :=
  symRun_sound b1848Sym b1848At s p valid

def b1858Words : List (BitVec 32) := [0x00000693#32,0x04013503#32,0x00a035b3#32,0x07813503#32,0x00900613#32,0x4186063b#32,0xfff58593#32,0x00c5f333#32,0x00ffb597#32,0xc5c58593#32,0x06813603#32,0x00c585b3#32]
theorem b1858At : CodeAt verifyImage 0x1858#64 b1858Words :=
  Code.codeAt 534 b1858Words (by decide) (by decide +kernel)
shrincs_block b1858Sym := symRun {noAlias:=true} b1858Words 0x1858#64 13
abbrev b1858 (s : MachineState) := b1858Sym.res.toState s
theorem b1858_steps (s : MachineState) (p : s.pc=0x1858#64) (valid : b1858Sym.res.obligs s) :
    Steps verifyImage s 12 12 (b1858 s) :=
  symRun_sound b1858Sym b1858At s p valid

def b1888Words : List (BitVec 32) := [0x06013703#32,0x00e58733#32,0x0144f7b3#32,0x08013583#32,0x08813603#32,0x0304d813#32,0x03813883#32,0x02088893#32,0x00130313#32,0x000124b7#32,0x0840006f#32]
theorem b1888At : CodeAt verifyImage 0x1888#64 b1888Words :=
  Code.codeAt 546 b1888Words (by decide) (by decide +kernel)
shrincs_block b1888Sym := symRun {noAlias:=true} b1888Words 0x1888#64 12
abbrev b1888 (s : MachineState) := b1888Sym.res.toState s
theorem b1888_steps (s : MachineState) (p : s.pc=0x1888#64) (valid : b1888Sym.res.obligs s) :
    Steps verifyImage s 11 11 (b1888 s) :=
  symRun_sound b1888Sym b1888At s p valid

def b18b4Words : List (BitVec 32) := [0x0fd13423#32,0x0f213823#32,0x0ea13c23#32,0x00b665b3#32,0x10b13023#32,0x10513423#32,0x007e6533#32,0x10a13823#32,0x10013c23#32,0x12013023#32,0x0e810513#32,0x04000593#32]
theorem b18b4At : CodeAt verifyImage 0x18b4#64 b18b4Words :=
  Code.codeAt 557 b18b4Words (by decide) (by decide +kernel)
shrincs_block b18b4Sym := symRun {noAlias:=true} b18b4Words 0x18b4#64 13
abbrev b18b4 (s : MachineState) := b18b4Sym.res.toState s
theorem b18b4_steps (s : MachineState) (p : s.pc=0x18b4#64) (valid : b18b4Sym.res.obligs s) :
    Steps verifyImage s 12 12 (b18b4 s) :=
  symRun_sound b18b4Sym b18b4At s p valid

def b18e4Words : List (BitVec 32) := [0x0c810613#32,0x00000293#32]
theorem b18e4At : CodeAt verifyImage 0x18e4#64 b18e4Words :=
  Code.codeAt 569 b18e4Words (by decide) (by decide +kernel)
shrincs_block b18e4Sym := symRun {noAlias:=true} b18e4Words 0x18e4#64 3
abbrev b18e4 (s : MachineState) := b18e4Sym.res.toState s
theorem b18e4_steps (s : MachineState) (p : s.pc=0x18e4#64) (valid : b18e4Sym.res.obligs s) :
    Steps verifyImage s 2 2 (b18e4 s) :=
  symRun_sound b18e4Sym b18e4At s p valid

def b18ecWords : List (BitVec 32) := [0x00000073#32]
theorem b18ecAt : CodeAt verifyImage 0x18ec#64 b18ecWords :=
  Code.codeAt 571 b18ecWords (by decide) (by decide +kernel)
theorem b18ec_fetch (s : MachineState) (p : s.pc=0x18ec#64) :
    fetch verifyImage s=some (.base .ECALL) := (CodeAt.fetch b18ecAt s p).trans rfl

def b18f0Words : List (BitVec 32) := [0x0c813503#32,0x0d013583#32,0x0d813603#32,0x0e013283#32,0x0ca13023#32,0x0ab13c23#32,0x0ac13823#32,0x0a513423#32,0x0145f5b3#32,0x03a67633#32,0x03a2f2b3#32,0x035282b3#32]
theorem b18f0At : CodeAt verifyImage 0x18f0#64 b18f0Words :=
  Code.codeAt 572 b18f0Words (by decide) (by decide +kernel)
shrincs_block b18f0Sym := symRun {noAlias:=true} b18f0Words 0x18f0#64 13
abbrev b18f0 (s : MachineState) := b18f0Sym.res.toState s
theorem b18f0_steps (s : MachineState) (p : s.pc=0x18f0#64) (valid : b18f0Sym.res.obligs s) :
    Steps verifyImage s 12 21 (b18f0 s) :=
  symRun_sound b18f0Sym b18f0At s p valid

def b1920Words : List (BitVec 32) := [0x00c28633#32,0x0026829b#32,0x0016869b#32,0x03a67633#32,0xc25c6ee3#32]
theorem b1920At : CodeAt verifyImage 0x1920#64 b1920Words :=
  Code.codeAt 584 b1920Words (by decide) (by decide +kernel)
shrincs_block b1920Sym := symRun {noAlias:=true} b1920Words 0x1920#64 6
abbrev b1920 (s : MachineState) := b1920Sym.res.toState s
theorem b1920_steps (s : MachineState) (p : s.pc=0x1920#64) (valid : b1920Sym.res.obligs s) :
    Steps verifyImage s 5 8 (b1920 s) :=
  symRun_sound b1920Sym b1920At s p valid

def b1934Words : List (BitVec 32) := [0x00098293#32,0x00078393#32,0x00080e13#32,0x02068863#32]
theorem b1934At : CodeAt verifyImage 0x1934#64 b1934Words :=
  Code.codeAt 589 b1934Words (by decide) (by decide +kernel)
shrincs_block b1934Sym := symRun {noAlias:=true} b1934Words 0x1934#64 5
abbrev b1934 (s : MachineState) := b1934Sym.res.toState s
theorem b1934_steps (s : MachineState) (p : s.pc=0x1934#64) (valid : b1934Sym.res.obligs s) :
    Steps verifyImage s 4 4 (b1934 s) :=
  symRun_sound b1934Sym b1934At s p valid

def b1944Words : List (BitVec 32) := [0x00072283#32]
theorem b1944At : CodeAt verifyImage 0x1944#64 b1944Words :=
  Code.codeAt 593 b1944Words (by decide) (by decide +kernel)
def b1944 (s : MachineState) := (s.setReg .x5 (LoadKind.read s (s.getReg .x14+signExtend12 0#12) .w)).setPC (s.pc+4)
theorem b1944_steps (s : MachineState) (p : s.pc=0x1944#64) (valid : accessValid (s.getReg .x14+signExtend12 0#12) 4=true) :
    Steps verifyImage s 1 1 (b1944 s) := by
  have hf : fetch verifyImage s=some (.base (.LW .x5 .x14 0#12)) := (CodeAt.fetch b1944At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LW .x5 .x14 0#12))=some (.load .w .x5 .x14 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b1948Words : List (BitVec 32) := [0x00dd83b3#32,0x005382b3#32,0x02029293#32,0x07013383#32,0x0272b2b3#32,0xc004839b#32,0x00728e33#32,0x000e3283#32,0x008e3383#32,0x010e3e03#32]
theorem b1948At : CodeAt verifyImage 0x1948#64 b1948Words :=
  Code.codeAt 594 b1948Words (by decide) (by decide +kernel)
shrincs_block b1948Sym := symRun {noAlias:=true} b1948Words 0x1948#64 11
abbrev b1948 (s : MachineState) := b1948Sym.res.toState s
theorem b1948_steps (s : MachineState) (p : s.pc=0x1948#64) (valid : b1948Sym.res.obligs s) :
    Steps verifyImage s 10 13 (b1948 s) :=
  symRun_sound b1948Sym b1948At s p valid

def b1970Words : List (BitVec 32) := [0x00dcdebb#32,0x00d30f33#32,0x001eff93#32,0x020f1f13#32,0x014f5f13#32,0x001ede9b#32,0x010e9e93#32,0x01e88f33#32,0x01df0eb3#32,0x03061613#32,0x030e1e13#32,0xf00f8ce3#32]
theorem b1970At : CodeAt verifyImage 0x1970#64 b1970Words :=
  Code.codeAt 604 b1970Words (by decide) (by decide +kernel)
shrincs_block b1970Sym := symRun {noAlias:=true} b1970Words 0x1970#64 13
abbrev b1970 (s : MachineState) := b1970Sym.res.toState s
theorem b1970_steps (s : MachineState) (p : s.pc=0x1970#64) (valid : b1970Sym.res.obligs s) :
    Steps verifyImage s 12 12 (b1970 s) :=
  symRun_sound b1970Sym b1970At s p valid

def b19a0Words : List (BitVec 32) := [0x0fd13423#32,0x0f213823#32,0x0e513c23#32,0x007e62b3#32,0x10513023#32,0x10a13423#32,0x00b665b3#32,0x10b13823#32,0x10013c23#32,0x12013023#32,0x0e810513#32,0x04000593#32]
theorem b19a0At : CodeAt verifyImage 0x19a0#64 b19a0Words :=
  Code.codeAt 616 b19a0Words (by decide) (by decide +kernel)
shrincs_block b19a0Sym := symRun {noAlias:=true} b19a0Words 0x19a0#64 13
abbrev b19a0 (s : MachineState) := b19a0Sym.res.toState s
theorem b19a0_steps (s : MachineState) (p : s.pc=0x19a0#64) (valid : b19a0Sym.res.obligs s) :
    Steps verifyImage s 12 12 (b19a0 s) :=
  symRun_sound b19a0Sym b19a0At s p valid

def b19d0Words : List (BitVec 32) := [0x0c810613#32,0x00000293#32]
theorem b19d0At : CodeAt verifyImage 0x19d0#64 b19d0Words :=
  Code.codeAt 628 b19d0Words (by decide) (by decide +kernel)
shrincs_block b19d0Sym := symRun {noAlias:=true} b19d0Words 0x19d0#64 3
abbrev b19d0 (s : MachineState) := b19d0Sym.res.toState s
theorem b19d0_steps (s : MachineState) (p : s.pc=0x19d0#64) (valid : b19d0Sym.res.obligs s) :
    Steps verifyImage s 2 2 (b19d0 s) :=
  symRun_sound b19d0Sym b19d0At s p valid

def b19d8Words : List (BitVec 32) := [0x00000073#32]
theorem b19d8At : CodeAt verifyImage 0x19d8#64 b19d8Words :=
  Code.codeAt 630 b19d8Words (by decide) (by decide +kernel)
theorem b19d8_fetch (s : MachineState) (p : s.pc=0x19d8#64) :
    fetch verifyImage s=some (.base .ECALL) := (CodeAt.fetch b19d8At s p).trans rfl

def b19dcWords : List (BitVec 32) := [0xf15ff06f#32]
theorem b19dcAt : CodeAt verifyImage 0x19dc#64 b19dcWords :=
  Code.codeAt 631 b19dcWords (by decide) (by decide +kernel)
shrincs_block b19dcSym := symRun {noAlias:=true} b19dcWords 0x19dc#64 2
abbrev b19dc (s : MachineState) := b19dcSym.res.toState s
theorem b19dc_steps (s : MachineState) (p : s.pc=0x19dc#64) (valid : b19dcSym.res.obligs s) :
    Steps verifyImage s 1 1 (b19dc s) :=
  symRun_sound b19dcSym b19dcAt s p valid
#print axioms b17f0_steps
end ShrincsGolfCandidate.Caps2833.Verify.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.Block
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b1464Words : List (BitVec 32) := [0xe7010113#32,0x18113423#32,0x18813023#32,0x16913c23#32,0x17213823#32,0x17313423#32,0x17413023#32,0x15513c23#32,0x15613823#32,0x15713423#32,0x15813023#32,0x13913c23#32]
theorem b1464At : CodeAt verifyImage 0x1464#64 b1464Words :=
  Code.codeAt 281 b1464Words (by decide) (by decide +kernel)
shrincs_block b1464Sym := symRun {noAlias:=true} b1464Words 0x1464#64 13
abbrev b1464 (s : MachineState) := b1464Sym.res.toState s
theorem b1464_steps (s : MachineState) (p : s.pc=0x1464#64) (valid : b1464Sym.res.obligs s) :
    Steps verifyImage s 12 12 (b1464 s) :=
  symRun_sound b1464Sym b1464At s p valid

def b1494Words : List (BitVec 32) := [0x13a13823#32,0x13b13423#32,0x00001537#32,0x08053583#32,0x0cb13023#32,0x0805051b#32,0x00853583#32,0x0ab13c23#32,0x01053583#32,0x0ab13823#32,0x01853583#32,0x00000f13#32]
theorem b1494At : CodeAt verifyImage 0x1494#64 b1494Words :=
  Code.codeAt 293 b1494Words (by decide) (by decide +kernel)
shrincs_block b1494Sym := symRun {noAlias:=true} b1494Words 0x1494#64 13
abbrev b1494 (s : MachineState) := b1494Sym.res.toState s
theorem b1494_steps (s : MachineState) (p : s.pc=0x1494#64) (valid : b1494Sym.res.obligs s) :
    Steps verifyImage s 12 12 (b1494 s) :=
  symRun_sound b1494Sym b1494At s p valid

def b14c4Words : List (BitVec 32) := [0xfff00b13#32,0x0ab13423#32,0x08053503#32,0x010b5a13#32,0x000055b7#32,0x6b158a9b#32,0x01f55593#32,0x01f5b593#32,0x0015c713#32,0x02558093#32,0xfff58613#32,0xfe100693#32]
theorem b14c4At : CodeAt verifyImage 0x14c4#64 b14c4Words :=
  Code.codeAt 305 b14c4Words (by decide) (by decide +kernel)
shrincs_block b14c4Sym := symRun {noAlias:=true} b14c4Words 0x14c4#64 13
abbrev b14c4 (s : MachineState) := b14c4Sym.res.toState s
theorem b14c4_steps (s : MachineState) (p : s.pc=0x14c4#64) (valid : b14c4Sym.res.obligs s) :
    Steps verifyImage s 12 12 (b14c4 s) :=
  symRun_sound b14c4Sym b14c4At s p valid

def b14f4Words : List (BitVec 32) := [0x01e69693#32,0x00d67633#32,0x00c50bb3#32,0x00271513#32,0x02a13023#32,0xfff5c513#32,0x02a13823#32,0x00e13423#32,0x00471713#32,0x00ffb517#32,0x01c50513#32,0x06e13423#32]
theorem b14f4At : CodeAt verifyImage 0x14f4#64 b14f4Words :=
  Code.codeAt 317 b14f4Words (by decide) (by decide +kernel)
shrincs_block b14f4Sym := symRun {noAlias:=true} b14f4Words 0x14f4#64 13
abbrev b14f4 (s : MachineState) := b14f4Sym.res.toState s
theorem b14f4_steps (s : MachineState) (p : s.pc=0x14f4#64) (valid : b14f4Sym.res.obligs s) :
    Steps verifyImage s 12 12 (b14f4 s) :=
  symRun_sound b14f4Sym b14f4At s p valid

def b1524Words : List (BitVec 32) := [0x00e50533#32,0x02a13423#32,0x00012fb7#32,0x00009537#32,0xcef50d1b#32,0x00ffb517#32,0x04050513#32,0x00a13c23#32,0x00100413#32,0xf8cef537#32,0x02451513#32,0xfff50513#32]
theorem b1524At : CodeAt verifyImage 0x1524#64 b1524Words :=
  Code.codeAt 329 b1524Words (by decide) (by decide +kernel)
shrincs_block b1524Sym := symRun {noAlias:=true} b1524Words 0x1524#64 13
abbrev b1524 (s : MachineState) := b1524Sym.res.toState s
theorem b1524_steps (s : MachineState) (p : s.pc=0x1524#64) (valid : b1524Sym.res.obligs s) :
    Steps verifyImage s 12 12 (b1524 s) :=
  symRun_sound b1524Sym b1524At s p valid

def b1554Words : List (BitVec 32) := [0x00a13823#32,0x00300513#32,0x02351513#32,0x06a13823#32,0xfff00d93#32,0x0240006f#32]
theorem b1554At : CodeAt verifyImage 0x1554#64 b1554Words :=
  Code.codeAt 341 b1554Words (by decide) (by decide +kernel)
shrincs_block b1554Sym := symRun {noAlias:=true} b1554Words 0x1554#64 7
abbrev b1554 (s : MachineState) := b1554Sym.res.toState s
theorem b1554_steps (s : MachineState) (p : s.pc=0x1554#64) (valid : b1554Sym.res.obligs s) :
    Steps verifyImage s 6 6 (b1554 s) :=
  symRun_sound b1554Sym b1554At s p valid

def b156cWords : List (BitVec 32) := [0x08b13023#32,0x08c13423#32]
theorem b156cAt : CodeAt verifyImage 0x156c#64 b156cWords :=
  Code.codeAt 347 b156cWords (by decide) (by decide +kernel)
shrincs_block b156cSym := symRun {noAlias:=true} b156cWords 0x156c#64 3
abbrev b156c (s : MachineState) := b156cSym.res.toState s
theorem b156c_steps (s : MachineState) (p : s.pc=0x156c#64) (valid : b156cSym.res.obligs s) :
    Steps verifyImage s 2 2 (b156c s) :=
  symRun_sound b156cSym b156cAt s p valid

def b1574Words : List (BitVec 32) := [0x05013f03#32,0x001f0f13#32,0xfffd8d93#32,0x00012fb7#32,0x00400513#32,0x44af0c63#32]
theorem b1574At : CodeAt verifyImage 0x1574#64 b1574Words :=
  Code.codeAt 349 b1574Words (by decide) (by decide +kernel)
shrincs_block b1574Sym := symRun {noAlias:=true} b1574Words 0x1574#64 7
abbrev b1574 (s : MachineState) := b1574Sym.res.toState s
theorem b1574_steps (s : MachineState) (p : s.pc=0x1574#64) (valid : b1574Sym.res.obligs s) :
    Steps verifyImage s 6 6 (b1574 s) :=
  symRun_sound b1574Sym b1574At s p valid
#print axioms b1464_steps
end ShrincsGolfCandidate.Caps2833.Verify.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.Block
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b1b94Words : List (BitVec 32) := [0x001f1293#32,0x00128c13#32,0x020c1c13#32,0x01dc5c13#32,0x018b8c33#32,0x00ac3023#32,0x03159513#32,0x00a66533#32,0x00228293#32,0x02029293#32,0x01d2d613#32,0x00cb8633#32]
theorem b1b94At : CodeAt verifyImage 0x1b94#64 b1b94Words :=
  Code.codeAt 741 b1b94Words (by decide) (by decide +kernel)
shrincs_block b1b94Sym := symRun {noAlias:=true} b1b94Words 0x1b94#64 13
abbrev b1b94 (s : MachineState) := b1b94Sym.res.toState s
theorem b1b94_steps (s : MachineState) (p : s.pc=0x1b94#64) (valid : b1b94Sym.res.obligs s) :
    Steps verifyImage s 12 12 (b1b94 s) :=
  symRun_sound b1b94Sym b1b94At s p valid

def b1bc4Words : List (BitVec 32) := [0x00a63023#32,0x19813503#32,0x00f5d593#32,0x01e595b3#32,0x00b56533#32,0x001f0f13#32,0x18a13c23#32,0x13cf0063#32]
theorem b1bc4At : CodeAt verifyImage 0x1bc4#64 b1bc4Words :=
  Code.codeAt 753 b1bc4Words (by decide) (by decide +kernel)
shrincs_block b1bc4Sym := symRun {noAlias:=true} b1bc4Words 0x1bc4#64 9
abbrev b1bc4 (s : MachineState) := b1bc4Sym.res.toState s
theorem b1bc4_steps (s : MachineState) (p : s.pc=0x1bc4#64) (valid : b1bc4Sym.res.obligs s) :
    Steps verifyImage s 8 8 (b1bc4 s) :=
  symRun_sound b1bc4Sym b1bc4At s p valid

def b1be4Words : List (BitVec 32) := [0x00088c63#32]
theorem b1be4At : CodeAt verifyImage 0x1be4#64 b1be4Words :=
  Code.codeAt 761 b1be4Words (by decide) (by decide +kernel)
shrincs_block b1be4Sym := symRun {noAlias:=true} b1be4Words 0x1be4#64 2
abbrev b1be4 (s : MachineState) := b1be4Sym.res.toState s
theorem b1be4_steps (s : MachineState) (p : s.pc=0x1be4#64) (valid : b1be4Sym.res.obligs s) :
    Steps verifyImage s 1 1 (b1be4 s) :=
  symRun_sound b1be4Sym b1be4At s p valid

def b1be8Words : List (BitVec 32) := [0x01e80533#32]
theorem b1be8At : CodeAt verifyImage 0x1be8#64 b1be8Words :=
  Code.codeAt 762 b1be8Words (by decide) (by decide +kernel)
shrincs_block b1be8Sym := symRun {noAlias:=true} b1be8Words 0x1be8#64 2
abbrev b1be8 (s : MachineState) := b1be8Sym.res.toState s
theorem b1be8_steps (s : MachineState) (p : s.pc=0x1be8#64) (valid : b1be8Sym.res.obligs s) :
    Steps verifyImage s 1 1 (b1be8 s) :=
  symRun_sound b1be8Sym b1be8At s p valid

def b1becWords : List (BitVec 32) := [0x00054283#32]
theorem b1becAt : CodeAt verifyImage 0x1bec#64 b1becWords :=
  Code.codeAt 763 b1becWords (by decide) (by decide +kernel)
def b1bec (s : MachineState) := (s.setReg .x5 (LoadKind.read s (s.getReg .x10+signExtend12 0#12) .bu)).setPC (s.pc+4)
theorem b1bec_steps (s : MachineState) (p : s.pc=0x1bec#64) (valid : accessValid (s.getReg .x10+signExtend12 0#12) 1=true) :
    Steps verifyImage s 1 1 (b1bec s) := by
  have hf : fetch verifyImage s=some (.base (.LBU .x5 .x10 0#12)) := (CodeAt.fetch b1becAt s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LBU .x5 .x10 0#12))=some (.load .bu .x5 .x10 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b1bf0Words : List (BitVec 32) := [0x034f05b3#32,0x00b885b3#32,0x0180006f#32]
theorem b1bf0At : CodeAt verifyImage 0x1bf0#64 b1bf0Words :=
  Code.codeAt 764 b1bf0Words (by decide) (by decide +kernel)
shrincs_block b1bf0Sym := symRun {noAlias:=true} b1bf0Words 0x1bf0#64 4
abbrev b1bf0 (s : MachineState) := b1bf0Sym.res.toState s
theorem b1bf0_steps (s : MachineState) (p : s.pc=0x1bf0#64) (valid : b1bf0Sym.res.obligs s) :
    Steps verifyImage s 3 6 (b1bf0 s) :=
  symRun_sound b1bf0Sym b1bf0At s p valid

def b1bfcWords : List (BitVec 32) := [0x00000293#32,0x01ee8533#32,0x02051513#32,0x029535b3#32,0x012585b3#32]
theorem b1bfcAt : CodeAt verifyImage 0x1bfc#64 b1bfcWords :=
  Code.codeAt 767 b1bfcWords (by decide) (by decide +kernel)
shrincs_block b1bfcSym := symRun {noAlias:=true} b1bfcWords 0x1bfc#64 6
abbrev b1bfc (s : MachineState) := b1bfcSym.res.toState s
theorem b1bfc_steps (s : MachineState) (p : s.pc=0x1bfc#64) (valid : b1bfcSym.res.obligs s) :
    Steps verifyImage s 5 8 (b1bfc s) :=
  symRun_sound b1bfcSym b1bfcAt s p valid

def b1c10Words : List (BitVec 32) := [0x0005b503#32,0x0085b603#32,0x0105b583#32,0x002f1c13#32,0x01868c33#32]
theorem b1c10At : CodeAt verifyImage 0x1c10#64 b1c10Words :=
  Code.codeAt 772 b1c10Words (by decide) (by decide +kernel)
shrincs_block b1c10Sym := symRun {noAlias:=true} b1c10Words 0x1c10#64 6
abbrev b1c10 (s : MachineState) := b1c10Sym.res.toState s
theorem b1c10_steps (s : MachineState) (p : s.pc=0x1c10#64) (valid : b1c10Sym.res.obligs s) :
    Steps verifyImage s 5 5 (b1c10 s) :=
  symRun_sound b1c10Sym b1c10At s p valid

def b1c24Words : List (BitVec 32) := [0x000c6c83#32]
theorem b1c24At : CodeAt verifyImage 0x1c24#64 b1c24Words :=
  Code.codeAt 777 b1c24Words (by decide) (by decide +kernel)
def b1c24 (s : MachineState) := (s.setReg .x25 (LoadKind.read s (s.getReg .x24+signExtend12 0#12) .wu)).setPC (s.pc+4)
theorem b1c24_steps (s : MachineState) (p : s.pc=0x1c24#64) (valid : accessValid (s.getReg .x24+signExtend12 0#12) 4=true) :
    Steps verifyImage s 1 1 (b1c24 s) := by
  have hf : fetch verifyImage s=some (.base (.LWU .x25 .x24 0#12)) := (CodeAt.fetch b1c24At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x25 .x24 0#12))=some (.load .wu .x25 .x24 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b1c28Words : List (BitVec 32) := [0x075f0c13#32,0x02fc0c33#32,0x030c0c13#32,0x0189fc33#32]
theorem b1c28At : CodeAt verifyImage 0x1c28#64 b1c28Words :=
  Code.codeAt 778 b1c28Words (by decide) (by decide +kernel)
shrincs_block b1c28Sym := symRun {noAlias:=true} b1c28Words 0x1c28#64 5
abbrev b1c28 (s : MachineState) := b1c28Sym.res.toState s
theorem b1c28_steps (s : MachineState) (p : s.pc=0x1c28#64) (valid : b1c28Sym.res.obligs s) :
    Steps verifyImage s 4 7 (b1c28 s) :=
  symRun_sound b1c28Sym b1c28At s p valid

def b1c38Words : List (BitVec 32) := [0x000fbc23#32,0x000fb823#32,0x000fb423#32,0x000fb023#32,0x018f1d13#32,0x01a40d33#32,0x02029d93#32,0x01bd0d33#32,0x1da13023#32,0x1ce13423#32]
theorem b1c38At : CodeAt verifyImage 0x1c38#64 b1c38Words :=
  Code.codeAt 782 b1c38Words (by decide) (by decide +kernel)
shrincs_block b1c38Sym := symRun {noAlias:=true} b1c38Words 0x1c38#64 11
abbrev b1c38 (s : MachineState) := b1c38Sym.res.toState s
theorem b1c38_steps (s : MachineState) (p : s.pc=0x1c38#64) (valid : b1c38Sym.res.obligs s) :
    Steps verifyImage s 10 10 (b1c38 s) :=
  symRun_sound b1c38Sym b1c38At s p valid

def b1c60Words : List (BitVec 32) := [0x000c0863#32]
theorem b1c60At : CodeAt verifyImage 0x1c60#64 b1c60Words :=
  Code.codeAt 792 b1c60Words (by decide) (by decide +kernel)
shrincs_block b1c60Sym := symRun {noAlias:=true} b1c60Words 0x1c60#64 2
abbrev b1c60 (s : MachineState) := b1c60Sym.res.toState s
theorem b1c60_steps (s : MachineState) (p : s.pc=0x1c60#64) (valid : b1c60Sym.res.obligs s) :
    Steps verifyImage s 1 1 (b1c60 s) :=
  symRun_sound b1c60Sym b1c60At s p valid

def b1c64Words : List (BitVec 32) := [0x00ac3023#32,0x00cc3423#32,0x00bc3823#32]
theorem b1c64At : CodeAt verifyImage 0x1c64#64 b1c64Words :=
  Code.codeAt 793 b1c64Words (by decide) (by decide +kernel)
shrincs_block b1c64Sym := symRun {noAlias:=true} b1c64Words 0x1c64#64 4
abbrev b1c64 (s : MachineState) := b1c64Sym.res.toState s
theorem b1c64_steps (s : MachineState) (p : s.pc=0x1c64#64) (valid : b1c64Sym.res.obligs s) :
    Steps verifyImage s 3 3 (b1c64 s) :=
  symRun_sound b1c64Sym b1c64At s p valid

def b1c70Words : List (BitVec 32) := [0xf392f2e3#32]
theorem b1c70At : CodeAt verifyImage 0x1c70#64 b1c70Words :=
  Code.codeAt 796 b1c70Words (by decide) (by decide +kernel)
shrincs_block b1c70Sym := symRun {noAlias:=true} b1c70Words 0x1c70#64 2
abbrev b1c70 (s : MachineState) := b1c70Sym.res.toState s
theorem b1c70_steps (s : MachineState) (p : s.pc=0x1c70#64) (valid : b1c70Sym.res.obligs s) :
    Steps verifyImage s 1 1 (b1c70 s) :=
  symRun_sound b1c70Sym b1c70At s p valid
#print axioms b1b94_steps
end ShrincsGolfCandidate.Caps2833.Verify.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.Block
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b1c74Words : List (BitVec 32) := [0x405c8cb3#32,0x034282b3#32,0x005c02b3#32,0x02828d13#32,0x0100006f#32]
theorem b1c74At : CodeAt verifyImage 0x1c74#64 b1c74Words :=
  Code.codeAt 797 b1c74Words (by decide) (by decide +kernel)
shrincs_block b1c74Sym := symRun {noAlias:=true} b1c74Words 0x1c74#64 6
abbrev b1c74 (s : MachineState) := b1c74Sym.res.toState s
theorem b1c74_steps (s : MachineState) (p : s.pc=0x1c74#64) (valid : b1c74Sym.res.obligs s) :
    Steps verifyImage s 5 8 (b1c74 s) :=
  symRun_sound b1c74Sym b1c74At s p valid

def b1c88Words : List (BitVec 32) := [0xfffc8c93#32,0x018d0d13#32,0xf00c82e3#32]
theorem b1c88At : CodeAt verifyImage 0x1c88#64 b1c88Words :=
  Code.codeAt 802 b1c88Words (by decide) (by decide +kernel)
shrincs_block b1c88Sym := symRun {noAlias:=true} b1c88Words 0x1c88#64 4
abbrev b1c88 (s : MachineState) := b1c88Sym.res.toState s
theorem b1c88_steps (s : MachineState) (p : s.pc=0x1c88#64) (valid : b1c88Sym.res.obligs s) :
    Steps verifyImage s 3 3 (b1c88 s) :=
  symRun_sound b1c88Sym b1c88At s p valid

def b1c94Words : List (BitVec 32) := [0x1ca13823#32,0x1cc13c23#32,0x1eb13823#32,0x1c010513#32,0x04000593#32,0x1a010613#32,0x00000293#32]
theorem b1c94At : CodeAt verifyImage 0x1c94#64 b1c94Words :=
  Code.codeAt 805 b1c94Words (by decide) (by decide +kernel)
shrincs_block b1c94Sym := symRun {noAlias:=true} b1c94Words 0x1c94#64 8
abbrev b1c94 (s : MachineState) := b1c94Sym.res.toState s
theorem b1c94_steps (s : MachineState) (p : s.pc=0x1c94#64) (valid : b1c94Sym.res.obligs s) :
    Steps verifyImage s 7 7 (b1c94 s) :=
  symRun_sound b1c94Sym b1c94At s p valid

def b1cb0Words : List (BitVec 32) := [0x00000073#32]
theorem b1cb0At : CodeAt verifyImage 0x1cb0#64 b1cb0Words :=
  Code.codeAt 812 b1cb0Words (by decide) (by decide +kernel)
theorem b1cb0_fetch (s : MachineState) (p : s.pc=0x1cb0#64) :
    fetch verifyImage s=some (.base .ECALL) := (CodeAt.fetch b1cb0At s p).trans rfl

def b1cb4Words : List (BitVec 32) := [0x1b013583#32,0x1b813603#32,0x1a013503#32,0x1a813283#32,0x0355f5b3#32,0x03567633#32,0x02760633#32,0x00b605b3#32]
theorem b1cb4At : CodeAt verifyImage 0x1cb4#64 b1cb4Words :=
  Code.codeAt 813 b1cb4Words (by decide) (by decide +kernel)
shrincs_block b1cb4Sym := symRun {noAlias:=true} b1cb4Words 0x1cb4#64 9
abbrev b1cb4 (s : MachineState) := b1cb4Sym.res.toState s
theorem b1cb4_steps (s : MachineState) (p : s.pc=0x1cb4#64) (valid : b1cb4Sym.res.obligs s) :
    Steps verifyImage s 8 17 (b1cb4 s) :=
  symRun_sound b1cb4Sym b1cb4At s p valid

def b1cd4Words : List (BitVec 32) := [0x1c013d83#32,0x00f29613#32,0x00f65613#32,0x0355f5b3#32,0x016d8db3#32,0x1db13023#32,0xf80c0ee3#32]
theorem b1cd4At : CodeAt verifyImage 0x1cd4#64 b1cd4Words :=
  Code.codeAt 821 b1cd4Words (by decide) (by decide +kernel)
shrincs_block b1cd4Sym := symRun {noAlias:=true} b1cd4Words 0x1cd4#64 8
abbrev b1cd4 (s : MachineState) := b1cd4Sym.res.toState s
theorem b1cd4_steps (s : MachineState) (p : s.pc=0x1cd4#64) (valid : b1cd4Sym.res.obligs s) :
    Steps verifyImage s 7 10 (b1cd4 s) :=
  symRun_sound b1cd4Sym b1cd4At s p valid

def b1cf0Words : List (BitVec 32) := [0xfead3823#32,0xfecd3c23#32,0x00bd3023#32,0xf8dff06f#32]
theorem b1cf0At : CodeAt verifyImage 0x1cf0#64 b1cf0Words :=
  Code.codeAt 828 b1cf0Words (by decide) (by decide +kernel)
shrincs_block b1cf0Sym := symRun {noAlias:=true} b1cf0Words 0x1cf0#64 5
abbrev b1cf0 (s : MachineState) := b1cf0Sym.res.toState s
theorem b1cf0_steps (s : MachineState) (p : s.pc=0x1cf0#64) (valid : b1cf0Sym.res.obligs s) :
    Steps verifyImage s 4 4 (b1cf0 s) :=
  symRun_sound b1cf0Sym b1cf0At s p valid
#print axioms b1c74_steps
end ShrincsGolfCandidate.Caps2833.Verify.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.Block
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b1a6cWords : List (BitVec 32) := [0xda010113#32,0x24813c23#32,0x24913823#32,0x25213423#32,0x25313023#32,0x23413c23#32,0x23513823#32,0x23613423#32,0x23713023#32,0x21813c23#32,0x21913823#32,0x21a13423#32]
theorem b1a6cAt : CodeAt verifyImage 0x1a6c#64 b1a6cWords :=
  Code.codeAt 667 b1a6cWords (by decide) (by decide +kernel)
shrincs_block b1a6cSym := symRun {noAlias:=true} b1a6cWords 0x1a6c#64 13
abbrev b1a6c (s : MachineState) := b1a6cSym.res.toState s
theorem b1a6c_steps (s : MachineState) (p : s.pc=0x1a6c#64) (valid : b1a6cSym.res.obligs s) :
    Steps verifyImage s 12 12 (b1a6c s) :=
  symRun_sound b1a6cSym b1a6cAt s p valid

def b1a9cWords : List (BitVec 32) := [0x21b13023#32,0x00050313#32,0x00005537#32,0x6b15039b#32,0x16013423#32,0x16013823#32,0x16013c23#32,0x18013023#32,0x18013423#32,0x18013823#32,0x18013c23#32,0x00861413#32]
theorem b1a9cAt : CodeAt verifyImage 0x1a9c#64 b1a9cWords :=
  Code.codeAt 679 b1a9cWords (by decide) (by decide +kernel)
shrincs_block b1a9cSym := symRun {noAlias:=true} b1a9cWords 0x1a9c#64 13
abbrev b1a9c (s : MachineState) := b1a9cSym.res.toState s
theorem b1a9c_steps (s : MachineState) (p : s.pc=0x1a9c#64) (valid : b1a9cSym.res.obligs s) :
    Steps verifyImage s 12 12 (b1a9c s) :=
  symRun_sound b1a9cSym b1a9cAt s p valid

def b1accWords : List (BitVec 32) := [0x02069513#32,0x01455513#32,0x00850433#32,0x00459513#32,0x00ffb297#32,0xa1828293#32,0x00a28533#32,0x00261293#32,0x00550533#32]
theorem b1accAt : CodeAt verifyImage 0x1acc#64 b1accWords :=
  Code.codeAt 691 b1accWords (by decide) (by decide +kernel)
shrincs_block b1accSym := symRun {noAlias:=true} b1accWords 0x1acc#64 10
abbrev b1acc (s : MachineState) := b1accSym.res.toState s
theorem b1acc_steps (s : MachineState) (p : s.pc=0x1acc#64) (valid : b1accSym.res.obligs s) :
    Steps verifyImage s 9 9 (b1acc s) :=
  symRun_sound b1accSym b1accAt s p valid

def b1af0Words : List (BitVec 32) := [0x00056e03#32]
theorem b1af0At : CodeAt verifyImage 0x1af0#64 b1af0Words :=
  Code.codeAt 700 b1af0Words (by decide) (by decide +kernel)
def b1af0 (s : MachineState) := (s.setReg .x28 (LoadKind.read s (s.getReg .x10+signExtend12 0#12) .wu)).setPC (s.pc+4)
theorem b1af0_steps (s : MachineState) (p : s.pc=0x1af0#64) (valid : accessValid (s.getReg .x10+signExtend12 0#12) 4=true) :
    Steps verifyImage s 1 1 (b1af0 s) := by
  have hf : fetch verifyImage s=some (.base (.LWU .x28 .x10 0#12)) := (CodeAt.fetch b1af0At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x28 .x10 0#12))=some (.load .wu .x28 .x10 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b1af4Words : List (BitVec 32) := [0x01871513#32,0x00850533#32,0x01c50513#32,0x02a13023#32,0x1e0e0e63#32]
theorem b1af4At : CodeAt verifyImage 0x1af4#64 b1af4Words :=
  Code.codeAt 701 b1af4Words (by decide) (by decide +kernel)
shrincs_block b1af4Sym := symRun {noAlias:=true} b1af4Words 0x1af4#64 6
abbrev b1af4 (s : MachineState) := b1af4Sym.res.toState s
theorem b1af4_steps (s : MachineState) (p : s.pc=0x1af4#64) (valid : b1af4Sym.res.obligs s) :
    Steps verifyImage s 5 5 (b1af4 s) :=
  symRun_sound b1af4Sym b1af4At s p valid

def b1b08Words : List (BitVec 32) := [0xffd60513#32,0x00153513#32,0x00b032b3#32,0x00a2f533#32,0x00051663#32]
theorem b1b08At : CodeAt verifyImage 0x1b08#64 b1b08Words :=
  Code.codeAt 706 b1b08Words (by decide) (by decide +kernel)
shrincs_block b1b08Sym := symRun {noAlias:=true} b1b08Words 0x1b08#64 6
abbrev b1b08 (s : MachineState) := b1b08Sym.res.toState s
theorem b1b08_steps (s : MachineState) (p : s.pc=0x1b08#64) (valid : b1b08Sym.res.obligs s) :
    Steps verifyImage s 5 5 (b1b08 s) :=
  symRun_sound b1b08Sym b1b08At s p valid

def b1b1cWords : List (BitVec 32) := [0x02de0eb3#32,0x0100006f#32]
theorem b1b1cAt : CodeAt verifyImage 0x1b1c#64 b1b1cWords :=
  Code.codeAt 711 b1b1cWords (by decide) (by decide +kernel)
shrincs_block b1b1cSym := symRun {noAlias:=true} b1b1cWords 0x1b1c#64 3
abbrev b1b1c (s : MachineState) := b1b1cSym.res.toState s
theorem b1b1c_steps (s : MachineState) (p : s.pc=0x1b1c#64) (valid : b1b1cSym.res.obligs s) :
    Steps verifyImage s 2 5 (b1b1c s) :=
  symRun_sound b1b1cSym b1b1cAt s p valid

def b1b24Words : List (BitVec 32) := [0x01400513#32,0x02a68533#32,0x07c50e93#32]
theorem b1b24At : CodeAt verifyImage 0x1b24#64 b1b24Words :=
  Code.codeAt 713 b1b24Words (by decide) (by decide +kernel)
shrincs_block b1b24Sym := symRun {noAlias:=true} b1b24Words 0x1b24#64 4
abbrev b1b24 (s : MachineState) := b1b24Sym.res.toState s
theorem b1b24_steps (s : MachineState) (p : s.pc=0x1b24#64) (valid : b1b24Sym.res.obligs s) :
    Steps verifyImage s 3 6 (b1b24 s) :=
  symRun_sound b1b24Sym b1b24At s p valid

def b1b30Words : List (BitVec 32) := [0x00000f13#32,0x1e010f93#32,0x01840413#32,0x00300493#32,0x02349493#32,0x00220937#32,0x00d7c6b3#32,0x00d039b3#32,0x05c00513#32,0x02a606b3#32,0x17000513#32,0x02a58533#32]
theorem b1b30At : CodeAt verifyImage 0x1b30#64 b1b30Words :=
  Code.codeAt 716 b1b30Words (by decide) (by decide +kernel)
shrincs_block b1b30Sym := symRun {noAlias:=true} b1b30Words 0x1b30#64 13
abbrev b1b30 (s : MachineState) := b1b30Sym.res.toState s
theorem b1b30_steps (s : MachineState) (p : s.pc=0x1b30#64) (valid : b1b30Sym.res.obligs s) :
    Steps verifyImage s 12 18 (b1b30 s) :=
  symRun_sound b1b30Sym b1b30At s p valid

def b1b60Words : List (BitVec 32) := [0x00ffc597#32,0x84858593#32,0x00a58533#32,0x00d506b3#32,0x69000793#32,0xfff98993#32,0x01800a13#32,0x00009537#32,0xcef50a9b#32,0x00100b13#32,0x020b1b13#32,0x02010b93#32,0x0540006f#32]
theorem b1b60At : CodeAt verifyImage 0x1b60#64 b1b60Words :=
  Code.codeAt 728 b1b60Words (by decide) (by decide +kernel)
shrincs_block b1b60Sym := symRun {noAlias:=true} b1b60Words 0x1b60#64 14
abbrev b1b60 (s : MachineState) := b1b60Sym.res.toState s
theorem b1b60_steps (s : MachineState) (p : s.pc=0x1b60#64) (valid : b1b60Sym.res.obligs s) :
    Steps verifyImage s 13 13 (b1b60 s) :=
  symRun_sound b1b60Sym b1b60At s p valid
#print axioms b1a6c_steps
end ShrincsGolfCandidate.Caps2833.Verify.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.Block
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b1d00Words : List (BitVec 32) := [0x02010513#32,0x18000593#32,0x00010613#32,0x00000293#32]
theorem b1d00At : CodeAt verifyImage 0x1d00#64 b1d00Words :=
  Code.codeAt 832 b1d00Words (by decide) (by decide +kernel)
shrincs_block b1d00Sym := symRun {noAlias:=true} b1d00Words 0x1d00#64 5
abbrev b1d00 (s : MachineState) := b1d00Sym.res.toState s
theorem b1d00_steps (s : MachineState) (p : s.pc=0x1d00#64) (valid : b1d00Sym.res.obligs s) :
    Steps verifyImage s 4 4 (b1d00 s) :=
  symRun_sound b1d00Sym b1d00At s p valid

def b1d10Words : List (BitVec 32) := [0x00000073#32]
theorem b1d10At : CodeAt verifyImage 0x1d10#64 b1d10Words :=
  Code.codeAt 836 b1d10Words (by decide) (by decide +kernel)
theorem b1d10_fetch (s : MachineState) (p : s.pc=0x1d10#64) :
    fetch verifyImage s=some (.base .ECALL) := (CodeAt.fetch b1d10At s p).trans rfl

def b1d14Words : List (BitVec 32) := [0x00013503#32,0x00813583#32,0x00a33023#32,0x01059593#32,0x0105d593#32,0x00b33423#32,0x01013503#32,0x01813583#32,0x00009637#32,0xcef6061b#32,0x02c57533#32,0x02c5f5b3#32]
theorem b1d14At : CodeAt verifyImage 0x1d14#64 b1d14Words :=
  Code.codeAt 837 b1d14Words (by decide) (by decide +kernel)
shrincs_block b1d14Sym := symRun {noAlias:=true} b1d14Words 0x1d14#64 13
abbrev b1d14 (s : MachineState) := b1d14Sym.res.toState s
theorem b1d14_steps (s : MachineState) (p : s.pc=0x1d14#64) (valid : b1d14Sym.res.obligs s) :
    Steps verifyImage s 12 18 (b1d14 s) :=
  symRun_sound b1d14Sym b1d14At s p valid

def b1d44Words : List (BitVec 32) := [0x027585b3#32,0x00a58533#32,0x02c57533#32,0x00a33823#32]
theorem b1d44At : CodeAt verifyImage 0x1d44#64 b1d44Words :=
  Code.codeAt 849 b1d44Words (by decide) (by decide +kernel)
shrincs_block b1d44Sym := symRun {noAlias:=true} b1d44Words 0x1d44#64 5
abbrev b1d44 (s : MachineState) := b1d44Sym.res.toState s
theorem b1d44_steps (s : MachineState) (p : s.pc=0x1d44#64) (valid : b1d44Sym.res.obligs s) :
    Steps verifyImage s 4 10 (b1d44 s) :=
  symRun_sound b1d44Sym b1d44At s p valid

def b1d54Words : List (BitVec 32) := [0x25813403#32,0x25013483#32,0x24813903#32,0x24013983#32,0x23813a03#32,0x23013a83#32,0x22813b03#32,0x22013b83#32,0x21813c03#32,0x21013c83#32,0x20813d03#32,0x20013d83#32]
theorem b1d54At : CodeAt verifyImage 0x1d54#64 b1d54Words :=
  Code.codeAt 853 b1d54Words (by decide) (by decide +kernel)
shrincs_block b1d54Sym := symRun {noAlias:=true} b1d54Words 0x1d54#64 13
abbrev b1d54 (s : MachineState) := b1d54Sym.res.toState s
theorem b1d54_steps (s : MachineState) (p : s.pc=0x1d54#64) (valid : b1d54Sym.res.obligs s) :
    Steps verifyImage s 12 12 (b1d54 s) :=
  symRun_sound b1d54Sym b1d54At s p valid

def b1d84Words : List (BitVec 32) := [0x26010113#32,0x00008067#32]
theorem b1d84At : CodeAt verifyImage 0x1d84#64 b1d84Words :=
  Code.codeAt 865 b1d84Words (by decide) (by decide +kernel)
shrincs_block b1d84Sym := symRun {noAlias:=true} b1d84Words 0x1d84#64 3
abbrev b1d84 (s : MachineState) := b1d84Sym.res.toState s
theorem b1d84_steps (s : MachineState) (p : s.pc=0x1d84#64) (valid : b1d84Sym.res.obligs s) :
    Steps verifyImage s 2 2 (b1d84 s) :=
  symRun_sound b1d84Sym b1d84At s p valid
#print axioms b1d00_steps
end ShrincsGolfCandidate.Caps2833.Verify.Block
end
