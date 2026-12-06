import ShrincsGolfCandidate.Caps2833.Signer.Code
import ShrincsGolfCandidate.F5_2871.Machine.RvTactic

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b2620Words : List (BitVec 32) := [0x00000513#32,0x00248593#32,0x40b006b3#32,0x01800613#32,0x02c686b3#32,0x00012737#32,0xc007071b#32,0x00e686b3#32,0x00d13c23#32,0x08a48693#32,0x00d13823#32,0x03200793#32]
theorem b2620At : CodeAt signImage 0x2620#64 b2620Words :=
  Code.codeAt 1416 b2620Words (by decide) (by decide +kernel)
shrincs_block b2620Sym := symRun {noAlias:=true} b2620Words 0x2620#64 13
abbrev b2620 (s : MachineState) := b2620Sym.res.toState s
theorem b2620_steps (s : MachineState) (p : s.pc=0x2620#64) (valid : b2620Sym.res.obligs s) :
    Steps signImage s 12 15 (b2620 s) :=
  symRun_sound b2620Sym b2620At s p valid

def b2650Words : List (BitVec 32) := [0x00190837#32,0x0088089b#32,0x0108029b#32,0x07000313#32,0x00800393#32,0xfff00e13#32,0x08700e93#32,0x00005f37#32,0xd30f0f1b#32,0x09410f93#32,0x0ac00913#32,0x08800993#32]
theorem b2650At : CodeAt signImage 0x2650#64 b2650Words :=
  Code.codeAt 1428 b2650Words (by decide) (by decide +kernel)
shrincs_block b2650Sym := symRun {noAlias:=true} b2650Words 0x2650#64 13
abbrev b2650 (s : MachineState) := b2650Sym.res.toState s
theorem b2650_steps (s : MachineState) (p : s.pc=0x2650#64) (valid : b2650Sym.res.obligs s) :
    Steps signImage s 12 12 (b2650 s) :=
  symRun_sound b2650Sym b2650At s p valid

def b2680Words : List (BitVec 32) := [0x00011a37#32,0x0200006f#32]
theorem b2680At : CodeAt signImage 0x2680#64 b2680Words :=
  Code.codeAt 1440 b2680Words (by decide) (by decide +kernel)
shrincs_block b2680Sym := symRun {noAlias:=true} b2680Words 0x2680#64 3
abbrev b2680 (s : MachineState) := b2680Sym.res.toState s
theorem b2680_steps (s : MachineState) (p : s.pc=0x2680#64) (valid : b2680Sym.res.obligs s) :
    Steps signImage s 2 2 (b2680 s) :=
  symRun_sound b2680Sym b2680At s p valid

def b2688Words : List (BitVec 32) := [0x08853693#32,0x00dad6bb#32,0x00150513#32,0x00251713#32,0x00ef8733#32]
theorem b2688At : CodeAt signImage 0x2688#64 b2688Words :=
  Code.codeAt 1442 b2688Words (by decide) (by decide +kernel)
shrincs_block b2688Sym := symRun {noAlias:=true} b2688Words 0x2688#64 6
abbrev b2688 (s : MachineState) := b2688Sym.res.toState s
theorem b2688_steps (s : MachineState) (p : s.pc=0x2688#64) (valid : b2688Sym.res.obligs s) :
    Steps signImage s 5 5 (b2688 s) :=
  symRun_sound b2688Sym b2688At s p valid

def b269cWords : List (BitVec 32) := [0x00d72023#32]
theorem b269cAt : CodeAt signImage 0x269c#64 b269cWords :=
  Code.codeAt 1447 b269cWords (by decide) (by decide +kernel)
def b269c (s : MachineState) := (StoreKind.write s (s.getReg .x14+signExtend12 0#12) (s.getReg .x13) .w).setPC (s.pc+4)
theorem b269c_steps (s : MachineState) (p : s.pc=0x269c#64) (valid : accessValid (s.getReg .x14+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b269c s) := by
  have hf : fetch signImage s=some (.base (.SW .x14 .x13 0#12)) := (CodeAt.fetch b269cAt s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SW .x14 .x13 0#12))=some (.store .w .x14 .x13 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl

def b26a0Words : List (BitVec 32) := [0x17250063#32]
theorem b26a0At : CodeAt signImage 0x26a0#64 b26a0Words :=
  Code.codeAt 1448 b26a0Words (by decide) (by decide +kernel)
shrincs_block b26a0Sym := symRun {noAlias:=true} b26a0Words 0x26a0#64 2
abbrev b26a0 (s : MachineState) := b26a0Sym.res.toState s
theorem b26a0_steps (s : MachineState) (p : s.pc=0x26a0#64) (valid : b26a0Sym.res.obligs s) :
    Steps signImage s 1 1 (b26a0 s) :=
  symRun_sound b26a0Sym b26a0At s p valid

def b26a4Words : List (BitVec 32) := [0x00f57e63#32]
theorem b26a4At : CodeAt signImage 0x26a4#64 b26a4Words :=
  Code.codeAt 1449 b26a4Words (by decide) (by decide +kernel)
shrincs_block b26a4Sym := symRun {noAlias:=true} b26a4Words 0x26a4#64 2
abbrev b26a4 (s : MachineState) := b26a4Sym.res.toState s
theorem b26a4_steps (s : MachineState) (p : s.pc=0x26a4#64) (valid : b26a4Sym.res.obligs s) :
    Steps signImage s 1 1 (b26a4 s) :=
  symRun_sound b26a4Sym b26a4At s p valid

def b26a8Words : List (BitVec 32) := [0x02c50bb3#32,0x010b8ab3#32,0x011b8b33#32,0x005b8bb3#32,0x00e00c13#32,0x0600006f#32]
theorem b26a8At : CodeAt signImage 0x26a8#64 b26a8Words :=
  Code.codeAt 1450 b26a8Words (by decide) (by decide +kernel)
shrincs_block b26a8Sym := symRun {noAlias:=true} b26a8Words 0x26a8#64 7
abbrev b26a8 (s : MachineState) := b26a8Sym.res.toState s
theorem b26a8_steps (s : MachineState) (p : s.pc=0x26a8#64) (valid : b26a8Sym.res.obligs s) :
    Steps signImage s 6 9 (b26a8 s) :=
  symRun_sound b26a8Sym b26a8At s p valid

def b26c0Words : List (BitVec 32) := [0x03357463#32]
theorem b26c0At : CodeAt signImage 0x26c0#64 b26c0Words :=
  Code.codeAt 1456 b26c0Words (by decide) (by decide +kernel)
shrincs_block b26c0Sym := symRun {noAlias:=true} b26c0Words 0x26c0#64 2
abbrev b26c0 (s : MachineState) := b26c0Sym.res.toState s
theorem b26c0_steps (s : MachineState) (p : s.pc=0x26c0#64) (valid : b26c0Sym.res.obligs s) :
    Steps signImage s 1 1 (b26c0 s) :=
  symRun_sound b26c0Sym b26c0At s p valid

def b26c4Words : List (BitVec 32) := [0x02c50bb3#32,0xb50a0a9b#32,0x015b8ab3#32,0xb58a0b1b#32,0x016b8b33#32,0xb60a0c1b#32,0x018b8bb3#32,0x00100c13#32,0x0380006f#32]
theorem b26c4At : CodeAt signImage 0x26c4#64 b26c4Words :=
  Code.codeAt 1457 b26c4Words (by decide) (by decide +kernel)
shrincs_block b26c4Sym := symRun {noAlias:=true} b26c4Words 0x26c4#64 10
abbrev b26c4 (s : MachineState) := b26c4Sym.res.toState s
theorem b26c4_steps (s : MachineState) (p : s.pc=0x26c4#64) (valid : b26c4Sym.res.obligs s) :
    Steps signImage s 9 12 (b26c4 s) :=
  symRun_sound b26c4Sym b26c4At s p valid
#print axioms b2620_steps
end ShrincsGolfCandidate.Caps2833.WirePackProof.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b26e8Words : List (BitVec 32) := [0xf7850b1b#32,0x01813a83#32,0x00bb7463#32]
theorem b26e8At : CodeAt signImage 0x26e8#64 b26e8Words :=
  Code.codeAt 1466 b26e8Words (by decide) (by decide +kernel)
shrincs_block b26e8Sym := symRun {noAlias:=true} b26e8Words 0x26e8#64 4
abbrev b26e8 (s : MachineState) := b26e8Sym.res.toState s
theorem b26e8_steps (s : MachineState) (p : s.pc=0x26e8#64) (valid : b26e8Sym.res.obligs s) :
    Steps signImage s 3 3 (b26e8 s) :=
  symRun_sound b26e8Sym b26e8At s p valid

def b26f4Words : List (BitVec 32) := [0x4b080a9b#32]
theorem b26f4At : CodeAt signImage 0x26f4#64 b26f4Words :=
  Code.codeAt 1469 b26f4Words (by decide) (by decide +kernel)
shrincs_block b26f4Sym := symRun {noAlias:=true} b26f4Words 0x26f4#64 2
abbrev b26f4 (s : MachineState) := b26f4Sym.res.toState s
theorem b26f4_steps (s : MachineState) (p : s.pc=0x26f4#64) (valid : b26f4Sym.res.obligs s) :
    Steps signImage s 1 1 (b26f4 s) :=
  symRun_sound b26f4Sym b26f4At s p valid

def b26f8Words : List (BitVec 32) := [0xf7850b13#32,0x02cb0b33#32,0x016a8ab3#32,0x008a8b13#32,0x010a8b93#32,0x01013683#32,0x00d53c33#32,0x41800c3b#32,0x00dc7c13#32]
theorem b26f8At : CodeAt signImage 0x26f8#64 b26f8Words :=
  Code.codeAt 1470 b26f8Words (by decide) (by decide +kernel)
shrincs_block b26f8Sym := symRun {noAlias:=true} b26f8Words 0x26f8#64 10
abbrev b26f8 (s : MachineState) := b26f8Sym.res.toState s
theorem b26f8_steps (s : MachineState) (p : s.pc=0x26f8#64) (valid : b26f8Sym.res.obligs s) :
    Steps signImage s 9 12 (b26f8 s) :=
  symRun_sound b26f8Sym b26f8At s p valid

def b271cWords : List (BitVec 32) := [0x000bbb83#32]
theorem b271cAt : CodeAt signImage 0x271c#64 b271cWords :=
  Code.codeAt 1479 b271cWords (by decide) (by decide +kernel)
shrincs_block b271cSym := symRun {noAlias:=true} b271cWords 0x271c#64 2
abbrev b271c (s : MachineState) := b271cSym.res.toState s
theorem b271c_steps (s : MachineState) (p : s.pc=0x271c#64) (valid : b271cSym.res.obligs s) :
    Steps signImage s 1 1 (b271c s) :=
  symRun_sound b271cSym b271cAt s p valid

def b2720Words : List (BitVec 32) := [0x006b5c83#32]
theorem b2720At : CodeAt signImage 0x2720#64 b2720Words :=
  Code.codeAt 1480 b2720Words (by decide) (by decide +kernel)
def b2720 (s : MachineState) := (s.setReg .x25 (LoadKind.read s (s.getReg .x22+signExtend12 6#12) .hu)).setPC (s.pc+4)
theorem b2720_steps (s : MachineState) (p : s.pc=0x2720#64) (valid : accessValid (s.getReg .x22+signExtend12 6#12) 2=true) :
    Steps signImage s 1 1 (b2720 s) := by
  have hf : fetch signImage s=some (.base (.LHU .x25 .x22 6#12)) := (CodeAt.fetch b2720At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LHU .x25 .x22 6#12))=some (.load .hu .x25 .x22 (signExtend12 6#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2724Words : List (BitVec 32) := [0x018b9bb3#32,0x000abc03#32,0x019beab3#32,0x02650bb3#32,0x04000c93#32,0x000b8d13#32,0x0340006f#32]
theorem b2724At : CodeAt signImage 0x2724#64 b2724Words :=
  Code.codeAt 1481 b2724Words (by decide) (by decide +kernel)
shrincs_block b2724Sym := symRun {noAlias:=true} b2724Words 0x2724#64 8
abbrev b2724 (s : MachineState) := b2724Sym.res.toState s
theorem b2724_steps (s : MachineState) (p : s.pc=0x2724#64) (valid : b2724Sym.res.obligs s) :
    Steps signImage s 7 10 (b2724 s) :=
  symRun_sound b2724Sym b2724At s p valid

def b2740Words : List (BitVec 32) := [0x01be143b#32,0x003d571b#32]
theorem b2740At : CodeAt signImage 0x2740#64 b2740Words :=
  Code.codeAt 1488 b2740Words (by decide) (by decide +kernel)
shrincs_block b2740Sym := symRun {noAlias:=true} b2740Words 0x2740#64 3
abbrev b2740 (s : MachineState) := b2740Sym.res.toState s
theorem b2740_steps (s : MachineState) (p : s.pc=0x2740#64) (valid : b2740Sym.res.obligs s) :
    Steps signImage s 2 2 (b2740 s) :=
  symRun_sound b2740Sym b2740At s p valid

def b2748Words : List (BitVec 32) := [0x05074683#32]
theorem b2748At : CodeAt signImage 0x2748#64 b2748Words :=
  Code.codeAt 1490 b2748Words (by decide) (by decide +kernel)
def b2748 (s : MachineState) := (s.setReg .x13 (LoadKind.read s (s.getReg .x14+signExtend12 80#12) .bu)).setPC (s.pc+4)
theorem b2748_steps (s : MachineState) (p : s.pc=0x2748#64) (valid : accessValid (s.getReg .x14+signExtend12 80#12) 1=true) :
    Steps signImage s 1 1 (b2748 s) := by
  have hf : fetch signImage s=some (.base (.LBU .x13 .x14 80#12)) := (CodeAt.fetch b2748At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LBU .x13 .x14 80#12))=some (.load .bu .x13 .x14 (signExtend12 80#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b274cWords : List (BitVec 32) := [0xfff44413#32,0x008c7433#32,0x00141433#32,0x0086e6b3#32]
theorem b274cAt : CodeAt signImage 0x274c#64 b274cWords :=
  Code.codeAt 1491 b274cWords (by decide) (by decide +kernel)
shrincs_block b274cSym := symRun {noAlias:=true} b274cWords 0x274c#64 5
abbrev b274c (s : MachineState) := b274cSym.res.toState s
theorem b274c_steps (s : MachineState) (p : s.pc=0x274c#64) (valid : b274cSym.res.obligs s) :
    Steps signImage s 4 4 (b274c s) :=
  symRun_sound b274cSym b274cAt s p valid

def b275cWords : List (BitVec 32) := [0x04d70823#32]
theorem b275cAt : CodeAt signImage 0x275c#64 b275cWords :=
  Code.codeAt 1495 b275cWords (by decide) (by decide +kernel)
def b275c (s : MachineState) := (StoreKind.write s (s.getReg .x14+signExtend12 80#12) (s.getReg .x13) .b).setPC (s.pc+4)
theorem b275c_steps (s : MachineState) (p : s.pc=0x275c#64) (valid : accessValid (s.getReg .x14+signExtend12 80#12) 1=true) :
    Steps signImage s 1 1 (b275c s) := by
  have hf : fetch signImage s=some (.base (.SB .x14 .x13 80#12)) := (CodeAt.fetch b275cAt s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SB .x14 .x13 80#12))=some (.store .b .x14 .x13 (signExtend12 80#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl
#print axioms b26e8_steps
end ShrincsGolfCandidate.Caps2833.WirePackProof.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b2760Words : List (BitVec 32) := [0x01bc5c33#32,0x41bc8cbb#32,0x01ad8d33#32,0x000c8c63#32]
theorem b2760At : CodeAt signImage 0x2760#64 b2760Words :=
  Code.codeAt 1496 b2760Words (by decide) (by decide +kernel)
shrincs_block b2760Sym := symRun {noAlias:=true} b2760Words 0x2760#64 5
abbrev b2760 (s : MachineState) := b2760Sym.res.toState s
theorem b2760_steps (s : MachineState) (p : s.pc=0x2760#64) (valid : b2760Sym.res.obligs s) :
    Steps signImage s 4 4 (b2760 s) :=
  symRun_sound b2760Sym b2760At s p valid

def b2770Words : List (BitVec 32) := [0x007d7093#32,0x40138db3#32,0xfd9de4e3#32]
theorem b2770At : CodeAt signImage 0x2770#64 b2770Words :=
  Code.codeAt 1500 b2770Words (by decide) (by decide +kernel)
shrincs_block b2770Sym := symRun {noAlias:=true} b2770Words 0x2770#64 4
abbrev b2770 (s : MachineState) := b2770Sym.res.toState s
theorem b2770_steps (s : MachineState) (p : s.pc=0x2770#64) (valid : b2770Sym.res.obligs s) :
    Steps signImage s 3 3 (b2770 s) :=
  symRun_sound b2770Sym b2770At s p valid

def b277cWords : List (BitVec 32) := [0x000c8d93#32,0xfc1ff06f#32]
theorem b277cAt : CodeAt signImage 0x277c#64 b277cWords :=
  Code.codeAt 1503 b277cWords (by decide) (by decide +kernel)
shrincs_block b277cSym := symRun {noAlias:=true} b277cWords 0x277c#64 3
abbrev b277c (s : MachineState) := b277cSym.res.toState s
theorem b277c_steps (s : MachineState) (p : s.pc=0x277c#64) (valid : b277cSym.res.obligs s) :
    Steps signImage s 2 2 (b277c s) :=
  symRun_sound b277cSym b277cAt s p valid

def b2784Words : List (BitVec 32) := [0x000b3b03#32,0x040b8b93#32,0x03000c13#32,0x0340006f#32]
theorem b2784At : CodeAt signImage 0x2784#64 b2784Words :=
  Code.codeAt 1505 b2784Words (by decide) (by decide +kernel)
shrincs_block b2784Sym := symRun {noAlias:=true} b2784Words 0x2784#64 5
abbrev b2784 (s : MachineState) := b2784Sym.res.toState s
theorem b2784_steps (s : MachineState) (p : s.pc=0x2784#64) (valid : b2784Sym.res.obligs s) :
    Steps signImage s 4 4 (b2784 s) :=
  symRun_sound b2784Sym b2784At s p valid

def b2794Words : List (BitVec 32) := [0x019e16bb#32,0x003bd71b#32]
theorem b2794At : CodeAt signImage 0x2794#64 b2794Words :=
  Code.codeAt 1509 b2794Words (by decide) (by decide +kernel)
shrincs_block b2794Sym := symRun {noAlias:=true} b2794Words 0x2794#64 3
abbrev b2794 (s : MachineState) := b2794Sym.res.toState s
theorem b2794_steps (s : MachineState) (p : s.pc=0x2794#64) (valid : b2794Sym.res.obligs s) :
    Steps signImage s 2 2 (b2794 s) :=
  symRun_sound b2794Sym b2794At s p valid

def b279cWords : List (BitVec 32) := [0x05074403#32]
theorem b279cAt : CodeAt signImage 0x279c#64 b279cWords :=
  Code.codeAt 1511 b279cWords (by decide) (by decide +kernel)
def b279c (s : MachineState) := (s.setReg .x8 (LoadKind.read s (s.getReg .x14+signExtend12 80#12) .bu)).setPC (s.pc+4)
theorem b279c_steps (s : MachineState) (p : s.pc=0x279c#64) (valid : accessValid (s.getReg .x14+signExtend12 80#12) 1=true) :
    Steps signImage s 1 1 (b279c s) := by
  have hf : fetch signImage s=some (.base (.LBU .x8 .x14 80#12)) := (CodeAt.fetch b279cAt s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LBU .x8 .x14 80#12))=some (.load .bu .x8 .x14 (signExtend12 80#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b27a0Words : List (BitVec 32) := [0xfff6c693#32,0x00db76b3#32,0x01a696b3#32,0x00d466b3#32]
theorem b27a0At : CodeAt signImage 0x27a0#64 b27a0Words :=
  Code.codeAt 1512 b27a0Words (by decide) (by decide +kernel)
shrincs_block b27a0Sym := symRun {noAlias:=true} b27a0Words 0x27a0#64 5
abbrev b27a0 (s : MachineState) := b27a0Sym.res.toState s
theorem b27a0_steps (s : MachineState) (p : s.pc=0x27a0#64) (valid : b27a0Sym.res.obligs s) :
    Steps signImage s 4 4 (b27a0 s) :=
  symRun_sound b27a0Sym b27a0At s p valid

def b27b0Words : List (BitVec 32) := [0x04d70823#32]
theorem b27b0At : CodeAt signImage 0x27b0#64 b27b0Words :=
  Code.codeAt 1516 b27b0Words (by decide) (by decide +kernel)
def b27b0 (s : MachineState) := (StoreKind.write s (s.getReg .x14+signExtend12 80#12) (s.getReg .x13) .b).setPC (s.pc+4)
theorem b27b0_steps (s : MachineState) (p : s.pc=0x27b0#64) (valid : accessValid (s.getReg .x14+signExtend12 80#12) 1=true) :
    Steps signImage s 1 1 (b27b0 s) := by
  have hf : fetch signImage s=some (.base (.SB .x14 .x13 80#12)) := (CodeAt.fetch b27b0At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SB .x14 .x13 80#12))=some (.store .b .x14 .x13 (signExtend12 80#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl

def b27b4Words : List (BitVec 32) := [0x019b5b33#32,0x419c0c3b#32,0x017c8bb3#32,0x000c0c63#32]
theorem b27b4At : CodeAt signImage 0x27b4#64 b27b4Words :=
  Code.codeAt 1517 b27b4Words (by decide) (by decide +kernel)
shrincs_block b27b4Sym := symRun {noAlias:=true} b27b4Words 0x27b4#64 5
abbrev b27b4 (s : MachineState) := b27b4Sym.res.toState s
theorem b27b4_steps (s : MachineState) (p : s.pc=0x27b4#64) (valid : b27b4Sym.res.obligs s) :
    Steps signImage s 4 4 (b27b4 s) :=
  symRun_sound b27b4Sym b27b4At s p valid

def b27c4Words : List (BitVec 32) := [0x007bfd13#32,0x41a38cb3#32,0xfd8ce4e3#32]
theorem b27c4At : CodeAt signImage 0x27c4#64 b27c4Words :=
  Code.codeAt 1521 b27c4Words (by decide) (by decide +kernel)
shrincs_block b27c4Sym := symRun {noAlias:=true} b27c4Words 0x27c4#64 4
abbrev b27c4 (s : MachineState) := b27c4Sym.res.toState s
theorem b27c4_steps (s : MachineState) (p : s.pc=0x27c4#64) (valid : b27c4Sym.res.obligs s) :
    Steps signImage s 3 3 (b27c4 s) :=
  symRun_sound b27c4Sym b27c4At s p valid
#print axioms b2760_steps
end ShrincsGolfCandidate.Caps2833.WirePackProof.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b27d0Words : List (BitVec 32) := [0x000c0c93#32,0xfc1ff06f#32]
theorem b27d0At : CodeAt signImage 0x27d0#64 b27d0Words :=
  Code.codeAt 1524 b27d0Words (by decide) (by decide +kernel)
shrincs_block b27d0Sym := symRun {noAlias:=true} b27d0Words 0x27d0#64 3
abbrev b27d0 (s : MachineState) := b27d0Sym.res.toState s
theorem b27d0_steps (s : MachineState) (p : s.pc=0x27d0#64) (valid : b27d0Sym.res.obligs s) :
    Steps signImage s 2 2 (b27d0 s) :=
  symRun_sound b27d0Sym b27d0At s p valid

def b27d8Words : List (BitVec 32) := [0xeaaee8e3#32]
theorem b27d8At : CodeAt signImage 0x27d8#64 b27d8Words :=
  Code.codeAt 1526 b27d8Words (by decide) (by decide +kernel)
shrincs_block b27d8Sym := symRun {noAlias:=true} b27d8Words 0x27d8#64 2
abbrev b27d8 (s : MachineState) := b27d8Sym.res.toState s
theorem b27d8_steps (s : MachineState) (p : s.pc=0x27d8#64) (valid : b27d8Sym.res.obligs s) :
    Steps signImage s 1 1 (b27d8 s) :=
  symRun_sound b27d8Sym b27d8At s p valid

def b27dcWords : List (BitVec 32) := [0x01e506b3#32,0x0036d693#32]
theorem b27dcAt : CodeAt signImage 0x27dc#64 b27dcWords :=
  Code.codeAt 1527 b27dcWords (by decide) (by decide +kernel)
shrincs_block b27dcSym := symRun {noAlias:=true} b27dcWords 0x27dc#64 3
abbrev b27dc (s : MachineState) := b27dcSym.res.toState s
theorem b27dc_steps (s : MachineState) (p : s.pc=0x27dc#64) (valid : b27dcSym.res.obligs s) :
    Steps signImage s 2 2 (b27dc s) :=
  symRun_sound b27dcSym b27dcAt s p valid

def b27e4Words : List (BitVec 32) := [0x0506c703#32]
theorem b27e4At : CodeAt signImage 0x27e4#64 b27e4Words :=
  Code.codeAt 1529 b27e4Words (by decide) (by decide +kernel)
def b27e4 (s : MachineState) := (s.setReg .x14 (LoadKind.read s (s.getReg .x13+signExtend12 80#12) .bu)).setPC (s.pc+4)
theorem b27e4_steps (s : MachineState) (p : s.pc=0x27e4#64) (valid : accessValid (s.getReg .x13+signExtend12 80#12) 1=true) :
    Steps signImage s 1 1 (b27e4 s) := by
  have hf : fetch signImage s=some (.base (.LBU .x14 .x13 80#12)) := (CodeAt.fetch b27e4At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LBU .x14 .x13 80#12))=some (.load .bu .x14 .x13 (signExtend12 80#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b27e8Words : List (BitVec 32) := [0x00757413#32,0x001afb13#32,0x008b1433#32,0x00876733#32]
theorem b27e8At : CodeAt signImage 0x27e8#64 b27e8Words :=
  Code.codeAt 1530 b27e8Words (by decide) (by decide +kernel)
shrincs_block b27e8Sym := symRun {noAlias:=true} b27e8Words 0x27e8#64 5
abbrev b27e8 (s : MachineState) := b27e8Sym.res.toState s
theorem b27e8_steps (s : MachineState) (p : s.pc=0x27e8#64) (valid : b27e8Sym.res.obligs s) :
    Steps signImage s 4 4 (b27e8 s) :=
  symRun_sound b27e8Sym b27e8At s p valid

def b27f8Words : List (BitVec 32) := [0x04e68823#32]
theorem b27f8At : CodeAt signImage 0x27f8#64 b27f8Words :=
  Code.codeAt 1534 b27f8Words (by decide) (by decide +kernel)
def b27f8 (s : MachineState) := (StoreKind.write s (s.getReg .x13+signExtend12 80#12) (s.getReg .x14) .b).setPC (s.pc+4)
theorem b27f8_steps (s : MachineState) (p : s.pc=0x27f8#64) (valid : accessValid (s.getReg .x13+signExtend12 80#12) 1=true) :
    Steps signImage s 1 1 (b27f8 s) := by
  have hf : fetch signImage s=some (.base (.SB .x13 .x14 80#12)) := (CodeAt.fetch b27f8At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SB .x13 .x14 80#12))=some (.store .b .x13 .x14 (signExtend12 80#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl

def b27fcWords : List (BitVec 32) := [0xe8dff06f#32]
theorem b27fcAt : CodeAt signImage 0x27fc#64 b27fcWords :=
  Code.codeAt 1535 b27fcWords (by decide) (by decide +kernel)
shrincs_block b27fcSym := symRun {noAlias:=true} b27fcWords 0x27fc#64 2
abbrev b27fc (s : MachineState) := b27fcSym.res.toState s
theorem b27fc_steps (s : MachineState) (p : s.pc=0x27fc#64) (valid : b27fcSym.res.obligs s) :
    Steps signImage s 1 1 (b27fc s) :=
  symRun_sound b27fcSym b27fcAt s p valid

def b2800Words : List (BitVec 32) := [0x00000613#32,0x00005537#32,0xb4050513#32,0x000126b7#32,0xba06871b#32,0x06000793#32,0x00800813#32,0xfff00893#32,0x08410313#32,0x07410393#32,0x00400e13#32,0x0580006f#32]
theorem b2800At : CodeAt signImage 0x2800#64 b2800Words :=
  Code.codeAt 1536 b2800Words (by decide) (by decide +kernel)
shrincs_block b2800Sym := symRun {noAlias:=true} b2800Words 0x2800#64 13
abbrev b2800 (s : MachineState) := b2800Sym.res.toState s
theorem b2800_steps (s : MachineState) (p : s.pc=0x2800#64) (valid : b2800Sym.res.obligs s) :
    Steps signImage s 12 12 (b2800 s) :=
  symRun_sound b2800Sym b2800At s p valid

def b2830Words : List (BitVec 32) := [0x00359e93#32,0x00449293#32,0x00ffa597#32,0xd1c58593#32,0x005585b3#32,0x00261f13#32,0x01e58fb3#32]
theorem b2830At : CodeAt signImage 0x2830#64 b2830Words :=
  Code.codeAt 1548 b2830Words (by decide) (by decide +kernel)
shrincs_block b2830Sym := symRun {noAlias:=true} b2830Words 0x2830#64 8
abbrev b2830 (s : MachineState) := b2830Sym.res.toState s
theorem b2830_steps (s : MachineState) (p : s.pc=0x2830#64) (valid : b2830Sym.res.obligs s) :
    Steps signImage s 7 7 (b2830 s) :=
  symRun_sound b2830Sym b2830At s p valid

def b284cWords : List (BitVec 32) := [0x000faf83#32]
theorem b284cAt : CodeAt signImage 0x284c#64 b284cWords :=
  Code.codeAt 1555 b284cWords (by decide) (by decide +kernel)
def b284c (s : MachineState) := (s.setReg .x31 (LoadKind.read s (s.getReg .x31+signExtend12 0#12) .w)).setPC (s.pc+4)
theorem b284c_steps (s : MachineState) (p : s.pc=0x284c#64) (valid : accessValid (s.getReg .x31+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b284c s) := by
  have hf : fetch signImage s=some (.base (.LW .x31 .x31 0#12)) := (CodeAt.fetch b284cAt s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LW .x31 .x31 0#12))=some (.load .w .x31 .x31 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl
#print axioms b27d0_steps
end ShrincsGolfCandidate.Caps2833.WirePackProof.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b2850Words : List (BitVec 32) := [0x00de8eb3#32,0xbe0ebe83#32,0x020f9413#32,0x02045413#32,0x028ed433#32,0x01e30933#32]
theorem b2850At : CodeAt signImage 0x2850#64 b2850Words :=
  Code.codeAt 1556 b2850Words (by decide) (by decide +kernel)
shrincs_block b2850Sym := symRun {noAlias:=true} b2850Words 0x2850#64 7
abbrev b2850 (s : MachineState) := b2850Sym.res.toState s
theorem b2850_steps (s : MachineState) (p : s.pc=0x2850#64) (valid : b2850Sym.res.obligs s) :
    Steps signImage s 6 9 (b2850 s) :=
  symRun_sound b2850Sym b2850At s p valid

def b2868Words : List (BitVec 32) := [0x00892023#32]
theorem b2868At : CodeAt signImage 0x2868#64 b2868Words :=
  Code.codeAt 1562 b2868Words (by decide) (by decide +kernel)
def b2868 (s : MachineState) := (StoreKind.write s (s.getReg .x18+signExtend12 0#12) (s.getReg .x8) .w).setPC (s.pc+4)
theorem b2868_steps (s : MachineState) (p : s.pc=0x2868#64) (valid : accessValid (s.getReg .x18+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b2868 s) := by
  have hf : fetch signImage s=some (.base (.SW .x18 .x8 0#12)) := (CodeAt.fetch b2868At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SW .x18 .x8 0#12))=some (.store .w .x18 .x8 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl

def b286cWords : List (BitVec 32) := [0x03f40fb3#32,0x41fe8ebb#32,0x01e38f33#32,0x00160613#32]
theorem b286cAt : CodeAt signImage 0x286c#64 b286cWords :=
  Code.codeAt 1563 b286cWords (by decide) (by decide +kernel)
shrincs_block b286cSym := symRun {noAlias:=true} b286cWords 0x286c#64 5
abbrev b286c (s : MachineState) := b286cSym.res.toState s
theorem b286c_steps (s : MachineState) (p : s.pc=0x286c#64) (valid : b286cSym.res.obligs s) :
    Steps signImage s 4 7 (b286c s) :=
  symRun_sound b286cSym b286cAt s p valid

def b287cWords : List (BitVec 32) := [0x01df2023#32]
theorem b287cAt : CodeAt signImage 0x287c#64 b287cWords :=
  Code.codeAt 1567 b287cWords (by decide) (by decide +kernel)
def b287c (s : MachineState) := (StoreKind.write s (s.getReg .x30+signExtend12 0#12) (s.getReg .x29) .w).setPC (s.pc+4)
theorem b287c_steps (s : MachineState) (p : s.pc=0x287c#64) (valid : accessValid (s.getReg .x30+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b287c s) := by
  have hf : fetch signImage s=some (.base (.SW .x30 .x29 0#12)) := (CodeAt.fetch b287cAt s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SW .x30 .x29 0#12))=some (.store .w .x30 .x29 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl

def b2880Words : List (BitVec 32) := [0x0dc60463#32]
theorem b2880At : CodeAt signImage 0x2880#64 b2880Words :=
  Code.codeAt 1568 b2880Words (by decide) (by decide +kernel)
shrincs_block b2880Sym := symRun {noAlias:=true} b2880Words 0x2880#64 2
abbrev b2880 (s : MachineState) := b2880Sym.res.toState s
theorem b2880_steps (s : MachineState) (p : s.pc=0x2880#64) (valid : b2880Sym.res.obligs s) :
    Steps signImage s 1 1 (b2880 s) :=
  symRun_sound b2880Sym b2880At s p valid

def b2884Words : List (BitVec 32) := [0x02061593#32,0x0205d593#32,0x0035c593#32,0x00459293#32,0x00e28eb3#32,0x008eb283#32,0x000ebf03#32,0x02f60eb3#32,0x00ae8fb3#32,0x04000913#32,0x0340006f#32]
theorem b2884At : CodeAt signImage 0x2884#64 b2884Words :=
  Code.codeAt 1569 b2884Words (by decide) (by decide +kernel)
shrincs_block b2884Sym := symRun {noAlias:=true} b2884Words 0x2884#64 12
abbrev b2884 (s : MachineState) := b2884Sym.res.toState s
theorem b2884_steps (s : MachineState) (p : s.pc=0x2884#64) (valid : b2884Sym.res.obligs s) :
    Steps signImage s 11 14 (b2884 s) :=
  symRun_sound b2884Sym b2884At s p valid

def b28b0Words : List (BitVec 32) := [0x0138943b#32,0x003fda9b#32]
theorem b28b0At : CodeAt signImage 0x28b0#64 b28b0Words :=
  Code.codeAt 1580 b28b0Words (by decide) (by decide +kernel)
shrincs_block b28b0Sym := symRun {noAlias:=true} b28b0Words 0x28b0#64 3
abbrev b28b0 (s : MachineState) := b28b0Sym.res.toState s
theorem b28b0_steps (s : MachineState) (p : s.pc=0x28b0#64) (valid : b28b0Sym.res.obligs s) :
    Steps signImage s 2 2 (b28b0 s) :=
  symRun_sound b28b0Sym b28b0At s p valid

def b28b8Words : List (BitVec 32) := [0x050acb03#32]
theorem b28b8At : CodeAt signImage 0x28b8#64 b28b8Words :=
  Code.codeAt 1582 b28b8Words (by decide) (by decide +kernel)
def b28b8 (s : MachineState) := (s.setReg .x22 (LoadKind.read s (s.getReg .x21+signExtend12 80#12) .bu)).setPC (s.pc+4)
theorem b28b8_steps (s : MachineState) (p : s.pc=0x28b8#64) (valid : accessValid (s.getReg .x21+signExtend12 80#12) 1=true) :
    Steps signImage s 1 1 (b28b8 s) := by
  have hf : fetch signImage s=some (.base (.LBU .x22 .x21 80#12)) := (CodeAt.fetch b28b8At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LBU .x22 .x21 80#12))=some (.load .bu .x22 .x21 (signExtend12 80#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b28bcWords : List (BitVec 32) := [0xfff44413#32,0x008f7433#32,0x01441433#32,0x008b6433#32]
theorem b28bcAt : CodeAt signImage 0x28bc#64 b28bcWords :=
  Code.codeAt 1583 b28bcWords (by decide) (by decide +kernel)
shrincs_block b28bcSym := symRun {noAlias:=true} b28bcWords 0x28bc#64 5
abbrev b28bc (s : MachineState) := b28bcSym.res.toState s
theorem b28bc_steps (s : MachineState) (p : s.pc=0x28bc#64) (valid : b28bcSym.res.obligs s) :
    Steps signImage s 4 4 (b28bc s) :=
  symRun_sound b28bcSym b28bcAt s p valid

def b28ccWords : List (BitVec 32) := [0x048a8823#32]
theorem b28ccAt : CodeAt signImage 0x28cc#64 b28ccWords :=
  Code.codeAt 1587 b28ccWords (by decide) (by decide +kernel)
def b28cc (s : MachineState) := (StoreKind.write s (s.getReg .x21+signExtend12 80#12) (s.getReg .x8) .b).setPC (s.pc+4)
theorem b28cc_steps (s : MachineState) (p : s.pc=0x28cc#64) (valid : accessValid (s.getReg .x21+signExtend12 80#12) 1=true) :
    Steps signImage s 1 1 (b28cc s) := by
  have hf : fetch signImage s=some (.base (.SB .x21 .x8 80#12)) := (CodeAt.fetch b28ccAt s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SB .x21 .x8 80#12))=some (.store .b .x21 .x8 (signExtend12 80#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl
#print axioms b2850_steps
end ShrincsGolfCandidate.Caps2833.WirePackProof.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b28d0Words : List (BitVec 32) := [0x013f5f33#32,0x4139093b#32,0x01f98fb3#32,0x00090c63#32]
theorem b28d0At : CodeAt signImage 0x28d0#64 b28d0Words :=
  Code.codeAt 1588 b28d0Words (by decide) (by decide +kernel)
shrincs_block b28d0Sym := symRun {noAlias:=true} b28d0Words 0x28d0#64 5
abbrev b28d0 (s : MachineState) := b28d0Sym.res.toState s
theorem b28d0_steps (s : MachineState) (p : s.pc=0x28d0#64) (valid : b28d0Sym.res.obligs s) :
    Steps signImage s 4 4 (b28d0 s) :=
  symRun_sound b28d0Sym b28d0At s p valid

def b28e0Words : List (BitVec 32) := [0x007ffa13#32,0x414809b3#32,0xfd29e4e3#32]
theorem b28e0At : CodeAt signImage 0x28e0#64 b28e0Words :=
  Code.codeAt 1592 b28e0Words (by decide) (by decide +kernel)
shrincs_block b28e0Sym := symRun {noAlias:=true} b28e0Words 0x28e0#64 4
abbrev b28e0 (s : MachineState) := b28e0Sym.res.toState s
theorem b28e0_steps (s : MachineState) (p : s.pc=0x28e0#64) (valid : b28e0Sym.res.obligs s) :
    Steps signImage s 3 3 (b28e0 s) :=
  symRun_sound b28e0Sym b28e0At s p valid

def b28ecWords : List (BitVec 32) := [0x00090993#32,0xfc1ff06f#32]
theorem b28ecAt : CodeAt signImage 0x28ec#64 b28ecWords :=
  Code.codeAt 1595 b28ecWords (by decide) (by decide +kernel)
shrincs_block b28ecSym := symRun {noAlias:=true} b28ecWords 0x28ec#64 3
abbrev b28ec (s : MachineState) := b28ecSym.res.toState s
theorem b28ec_steps (s : MachineState) (p : s.pc=0x28ec#64) (valid : b28ecSym.res.obligs s) :
    Steps signImage s 2 2 (b28ec s) :=
  symRun_sound b28ecSym b28ecAt s p valid

def b28f4Words : List (BitVec 32) := [0x00ae8eb3#32,0x040e8e93#32,0x02000f13#32,0x0340006f#32]
theorem b28f4At : CodeAt signImage 0x28f4#64 b28f4Words :=
  Code.codeAt 1597 b28f4Words (by decide) (by decide +kernel)
shrincs_block b28f4Sym := symRun {noAlias:=true} b28f4Words 0x28f4#64 5
abbrev b28f4 (s : MachineState) := b28f4Sym.res.toState s
theorem b28f4_steps (s : MachineState) (p : s.pc=0x28f4#64) (valid : b28f4Sym.res.obligs s) :
    Steps signImage s 4 4 (b28f4 s) :=
  symRun_sound b28f4Sym b28f4At s p valid

def b2904Words : List (BitVec 32) := [0x01f8943b#32,0x003ed99b#32]
theorem b2904At : CodeAt signImage 0x2904#64 b2904Words :=
  Code.codeAt 1601 b2904Words (by decide) (by decide +kernel)
shrincs_block b2904Sym := symRun {noAlias:=true} b2904Words 0x2904#64 3
abbrev b2904 (s : MachineState) := b2904Sym.res.toState s
theorem b2904_steps (s : MachineState) (p : s.pc=0x2904#64) (valid : b2904Sym.res.obligs s) :
    Steps signImage s 2 2 (b2904 s) :=
  symRun_sound b2904Sym b2904At s p valid

def b290cWords : List (BitVec 32) := [0x0509ca03#32]
theorem b290cAt : CodeAt signImage 0x290c#64 b290cWords :=
  Code.codeAt 1603 b290cWords (by decide) (by decide +kernel)
def b290c (s : MachineState) := (s.setReg .x20 (LoadKind.read s (s.getReg .x19+signExtend12 80#12) .bu)).setPC (s.pc+4)
theorem b290c_steps (s : MachineState) (p : s.pc=0x290c#64) (valid : accessValid (s.getReg .x19+signExtend12 80#12) 1=true) :
    Steps signImage s 1 1 (b290c s) := by
  have hf : fetch signImage s=some (.base (.LBU .x20 .x19 80#12)) := (CodeAt.fetch b290cAt s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LBU .x20 .x19 80#12))=some (.load .bu .x20 .x19 (signExtend12 80#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2910Words : List (BitVec 32) := [0xfff44413#32,0x0082f433#32,0x01241433#32,0x008a6433#32]
theorem b2910At : CodeAt signImage 0x2910#64 b2910Words :=
  Code.codeAt 1604 b2910Words (by decide) (by decide +kernel)
shrincs_block b2910Sym := symRun {noAlias:=true} b2910Words 0x2910#64 5
abbrev b2910 (s : MachineState) := b2910Sym.res.toState s
theorem b2910_steps (s : MachineState) (p : s.pc=0x2910#64) (valid : b2910Sym.res.obligs s) :
    Steps signImage s 4 4 (b2910 s) :=
  symRun_sound b2910Sym b2910At s p valid

def b2920Words : List (BitVec 32) := [0x04898823#32]
theorem b2920At : CodeAt signImage 0x2920#64 b2920Words :=
  Code.codeAt 1608 b2920Words (by decide) (by decide +kernel)
def b2920 (s : MachineState) := (StoreKind.write s (s.getReg .x19+signExtend12 80#12) (s.getReg .x8) .b).setPC (s.pc+4)
theorem b2920_steps (s : MachineState) (p : s.pc=0x2920#64) (valid : accessValid (s.getReg .x19+signExtend12 80#12) 1=true) :
    Steps signImage s 1 1 (b2920 s) := by
  have hf : fetch signImage s=some (.base (.SB .x19 .x8 80#12)) := (CodeAt.fetch b2920At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SB .x19 .x8 80#12))=some (.store .b .x19 .x8 (signExtend12 80#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl

def b2924Words : List (BitVec 32) := [0x01f2d2b3#32,0x41ff0f3b#32,0x01df8eb3#32,0xf00f00e3#32]
theorem b2924At : CodeAt signImage 0x2924#64 b2924Words :=
  Code.codeAt 1609 b2924Words (by decide) (by decide +kernel)
shrincs_block b2924Sym := symRun {noAlias:=true} b2924Words 0x2924#64 5
abbrev b2924 (s : MachineState) := b2924Sym.res.toState s
theorem b2924_steps (s : MachineState) (p : s.pc=0x2924#64) (valid : b2924Sym.res.obligs s) :
    Steps signImage s 4 4 (b2924 s) :=
  symRun_sound b2924Sym b2924At s p valid

def b2934Words : List (BitVec 32) := [0x007ef913#32,0x41280fb3#32,0xfdefe4e3#32]
theorem b2934At : CodeAt signImage 0x2934#64 b2934Words :=
  Code.codeAt 1613 b2934Words (by decide) (by decide +kernel)
shrincs_block b2934Sym := symRun {noAlias:=true} b2934Words 0x2934#64 4
abbrev b2934 (s : MachineState) := b2934Sym.res.toState s
theorem b2934_steps (s : MachineState) (p : s.pc=0x2934#64) (valid : b2934Sym.res.obligs s) :
    Steps signImage s 3 3 (b2934 s) :=
  symRun_sound b2934Sym b2934At s p valid
#print axioms b28d0_steps
end ShrincsGolfCandidate.Caps2833.WirePackProof.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b2940Words : List (BitVec 32) := [0x000f0f93#32,0xfc1ff06f#32]
theorem b2940At : CodeAt signImage 0x2940#64 b2940Words :=
  Code.codeAt 1616 b2940Words (by decide) (by decide +kernel)
shrincs_block b2940Sym := symRun {noAlias:=true} b2940Words 0x2940#64 3
abbrev b2940 (s : MachineState) := b2940Sym.res.toState s
theorem b2940_steps (s : MachineState) (p : s.pc=0x2940#64) (valid : b2940Sym.res.obligs s) :
    Steps signImage s 2 2 (b2940 s) :=
  symRun_sound b2940Sym b2940At s p valid

def b2948Words : List (BitVec 32) := [0x00813f03#32,0x699f3603#32,0x04000693#32,0x00005737#32,0xcc070713#32,0x00800793#32,0xfff00813#32,0x0340006f#32]
theorem b2948At : CodeAt signImage 0x2948#64 b2948Words :=
  Code.codeAt 1618 b2948Words (by decide) (by decide +kernel)
shrincs_block b2948Sym := symRun {noAlias:=true} b2948Words 0x2948#64 9
abbrev b2948 (s : MachineState) := b2948Sym.res.toState s
theorem b2948_steps (s : MachineState) (p : s.pc=0x2948#64) (valid : b2948Sym.res.obligs s) :
    Steps signImage s 8 8 (b2948 s) :=
  symRun_sound b2948Sym b2948At s p valid

def b2968Words : List (BitVec 32) := [0x011813bb#32,0x00375e1b#32]
theorem b2968At : CodeAt signImage 0x2968#64 b2968Words :=
  Code.codeAt 1626 b2968Words (by decide) (by decide +kernel)
shrincs_block b2968Sym := symRun {noAlias:=true} b2968Words 0x2968#64 3
abbrev b2968 (s : MachineState) := b2968Sym.res.toState s
theorem b2968_steps (s : MachineState) (p : s.pc=0x2968#64) (valid : b2968Sym.res.obligs s) :
    Steps signImage s 2 2 (b2968 s) :=
  symRun_sound b2968Sym b2968At s p valid

def b2970Words : List (BitVec 32) := [0x050e4e83#32]
theorem b2970At : CodeAt signImage 0x2970#64 b2970Words :=
  Code.codeAt 1628 b2970Words (by decide) (by decide +kernel)
def b2970 (s : MachineState) := (s.setReg .x29 (LoadKind.read s (s.getReg .x28+signExtend12 80#12) .bu)).setPC (s.pc+4)
theorem b2970_steps (s : MachineState) (p : s.pc=0x2970#64) (valid : accessValid (s.getReg .x28+signExtend12 80#12) 1=true) :
    Steps signImage s 1 1 (b2970 s) := by
  have hf : fetch signImage s=some (.base (.LBU .x29 .x28 80#12)) := (CodeAt.fetch b2970At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LBU .x29 .x28 80#12))=some (.load .bu .x29 .x28 (signExtend12 80#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2974Words : List (BitVec 32) := [0xfff3c393#32,0x007673b3#32,0x00639333#32,0x006ee333#32]
theorem b2974At : CodeAt signImage 0x2974#64 b2974Words :=
  Code.codeAt 1629 b2974Words (by decide) (by decide +kernel)
shrincs_block b2974Sym := symRun {noAlias:=true} b2974Words 0x2974#64 5
abbrev b2974 (s : MachineState) := b2974Sym.res.toState s
theorem b2974_steps (s : MachineState) (p : s.pc=0x2974#64) (valid : b2974Sym.res.obligs s) :
    Steps signImage s 4 4 (b2974 s) :=
  symRun_sound b2974Sym b2974At s p valid

def b2984Words : List (BitVec 32) := [0x046e0823#32]
theorem b2984At : CodeAt signImage 0x2984#64 b2984Words :=
  Code.codeAt 1633 b2984Words (by decide) (by decide +kernel)
def b2984 (s : MachineState) := (StoreKind.write s (s.getReg .x28+signExtend12 80#12) (s.getReg .x6) .b).setPC (s.pc+4)
theorem b2984_steps (s : MachineState) (p : s.pc=0x2984#64) (valid : accessValid (s.getReg .x28+signExtend12 80#12) 1=true) :
    Steps signImage s 1 1 (b2984 s) := by
  have hf : fetch signImage s=some (.base (.SB .x28 .x6 80#12)) := (CodeAt.fetch b2984At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SB .x28 .x6 80#12))=some (.store .b .x28 .x6 (signExtend12 80#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl

def b2988Words : List (BitVec 32) := [0x01165633#32,0x411686bb#32,0x00e88733#32,0x00068c63#32]
theorem b2988At : CodeAt signImage 0x2988#64 b2988Words :=
  Code.codeAt 1634 b2988Words (by decide) (by decide +kernel)
shrincs_block b2988Sym := symRun {noAlias:=true} b2988Words 0x2988#64 5
abbrev b2988 (s : MachineState) := b2988Sym.res.toState s
theorem b2988_steps (s : MachineState) (p : s.pc=0x2988#64) (valid : b2988Sym.res.obligs s) :
    Steps signImage s 4 4 (b2988 s) :=
  symRun_sound b2988Sym b2988At s p valid

def b2998Words : List (BitVec 32) := [0x00777313#32,0x406788b3#32,0xfcd8e4e3#32]
theorem b2998At : CodeAt signImage 0x2998#64 b2998Words :=
  Code.codeAt 1638 b2998Words (by decide) (by decide +kernel)
shrincs_block b2998Sym := symRun {noAlias:=true} b2998Words 0x2998#64 4
abbrev b2998 (s : MachineState) := b2998Sym.res.toState s
theorem b2998_steps (s : MachineState) (p : s.pc=0x2998#64) (valid : b2998Sym.res.obligs s) :
    Steps signImage s 3 3 (b2998 s) :=
  symRun_sound b2998Sym b2998At s p valid

def b29a4Words : List (BitVec 32) := [0x00068893#32,0xfc1ff06f#32]
theorem b29a4At : CodeAt signImage 0x29a4#64 b29a4Words :=
  Code.codeAt 1641 b29a4Words (by decide) (by decide +kernel)
shrincs_block b29a4Sym := symRun {noAlias:=true} b29a4Words 0x29a4#64 3
abbrev b29a4 (s : MachineState) := b29a4Sym.res.toState s
theorem b29a4_steps (s : MachineState) (p : s.pc=0x29a4#64) (valid : b29a4Sym.res.obligs s) :
    Steps signImage s 2 2 (b29a4 s) :=
  symRun_sound b29a4Sym b29a4At s p valid

def b29acWords : List (BitVec 32) := [0x6a1f3603#32,0x03000693#32,0x00005737#32,0xd0070713#32,0x00800793#32,0xfff00813#32,0x0340006f#32]
theorem b29acAt : CodeAt signImage 0x29ac#64 b29acWords :=
  Code.codeAt 1643 b29acWords (by decide) (by decide +kernel)
shrincs_block b29acSym := symRun {noAlias:=true} b29acWords 0x29ac#64 8
abbrev b29ac (s : MachineState) := b29acSym.res.toState s
theorem b29ac_steps (s : MachineState) (p : s.pc=0x29ac#64) (valid : b29acSym.res.obligs s) :
    Steps signImage s 7 7 (b29ac s) :=
  symRun_sound b29acSym b29acAt s p valid
#print axioms b2940_steps
end ShrincsGolfCandidate.Caps2833.WirePackProof.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b29c8Words : List (BitVec 32) := [0x011813bb#32,0x00375e1b#32]
theorem b29c8At : CodeAt signImage 0x29c8#64 b29c8Words :=
  Code.codeAt 1650 b29c8Words (by decide) (by decide +kernel)
shrincs_block b29c8Sym := symRun {noAlias:=true} b29c8Words 0x29c8#64 3
abbrev b29c8 (s : MachineState) := b29c8Sym.res.toState s
theorem b29c8_steps (s : MachineState) (p : s.pc=0x29c8#64) (valid : b29c8Sym.res.obligs s) :
    Steps signImage s 2 2 (b29c8 s) :=
  symRun_sound b29c8Sym b29c8At s p valid

def b29d0Words : List (BitVec 32) := [0x050e4e83#32]
theorem b29d0At : CodeAt signImage 0x29d0#64 b29d0Words :=
  Code.codeAt 1652 b29d0Words (by decide) (by decide +kernel)
def b29d0 (s : MachineState) := (s.setReg .x29 (LoadKind.read s (s.getReg .x28+signExtend12 80#12) .bu)).setPC (s.pc+4)
theorem b29d0_steps (s : MachineState) (p : s.pc=0x29d0#64) (valid : accessValid (s.getReg .x28+signExtend12 80#12) 1=true) :
    Steps signImage s 1 1 (b29d0 s) := by
  have hf : fetch signImage s=some (.base (.LBU .x29 .x28 80#12)) := (CodeAt.fetch b29d0At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LBU .x29 .x28 80#12))=some (.load .bu .x29 .x28 (signExtend12 80#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b29d4Words : List (BitVec 32) := [0xfff3c393#32,0x007673b3#32,0x00639333#32,0x006ee333#32]
theorem b29d4At : CodeAt signImage 0x29d4#64 b29d4Words :=
  Code.codeAt 1653 b29d4Words (by decide) (by decide +kernel)
shrincs_block b29d4Sym := symRun {noAlias:=true} b29d4Words 0x29d4#64 5
abbrev b29d4 (s : MachineState) := b29d4Sym.res.toState s
theorem b29d4_steps (s : MachineState) (p : s.pc=0x29d4#64) (valid : b29d4Sym.res.obligs s) :
    Steps signImage s 4 4 (b29d4 s) :=
  symRun_sound b29d4Sym b29d4At s p valid

def b29e4Words : List (BitVec 32) := [0x046e0823#32]
theorem b29e4At : CodeAt signImage 0x29e4#64 b29e4Words :=
  Code.codeAt 1657 b29e4Words (by decide) (by decide +kernel)
def b29e4 (s : MachineState) := (StoreKind.write s (s.getReg .x28+signExtend12 80#12) (s.getReg .x6) .b).setPC (s.pc+4)
theorem b29e4_steps (s : MachineState) (p : s.pc=0x29e4#64) (valid : accessValid (s.getReg .x28+signExtend12 80#12) 1=true) :
    Steps signImage s 1 1 (b29e4 s) := by
  have hf : fetch signImage s=some (.base (.SB .x28 .x6 80#12)) := (CodeAt.fetch b29e4At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SB .x28 .x6 80#12))=some (.store .b .x28 .x6 (signExtend12 80#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl

def b29e8Words : List (BitVec 32) := [0x01165633#32,0x411686bb#32,0x00e88733#32,0x00068c63#32]
theorem b29e8At : CodeAt signImage 0x29e8#64 b29e8Words :=
  Code.codeAt 1658 b29e8Words (by decide) (by decide +kernel)
shrincs_block b29e8Sym := symRun {noAlias:=true} b29e8Words 0x29e8#64 5
abbrev b29e8 (s : MachineState) := b29e8Sym.res.toState s
theorem b29e8_steps (s : MachineState) (p : s.pc=0x29e8#64) (valid : b29e8Sym.res.obligs s) :
    Steps signImage s 4 4 (b29e8 s) :=
  symRun_sound b29e8Sym b29e8At s p valid

def b29f8Words : List (BitVec 32) := [0x00777313#32,0x406788b3#32,0xfcd8e4e3#32]
theorem b29f8At : CodeAt signImage 0x29f8#64 b29f8Words :=
  Code.codeAt 1662 b29f8Words (by decide) (by decide +kernel)
shrincs_block b29f8Sym := symRun {noAlias:=true} b29f8Words 0x29f8#64 4
abbrev b29f8 (s : MachineState) := b29f8Sym.res.toState s
theorem b29f8_steps (s : MachineState) (p : s.pc=0x29f8#64) (valid : b29f8Sym.res.obligs s) :
    Steps signImage s 3 3 (b29f8 s) :=
  symRun_sound b29f8Sym b29f8At s p valid

def b2a04Words : List (BitVec 32) := [0x00068893#32,0xfc1ff06f#32]
theorem b2a04At : CodeAt signImage 0x2a04#64 b2a04Words :=
  Code.codeAt 1665 b2a04Words (by decide) (by decide +kernel)
shrincs_block b2a04Sym := symRun {noAlias:=true} b2a04Words 0x2a04#64 3
abbrev b2a04 (s : MachineState) := b2a04Sym.res.toState s
theorem b2a04_steps (s : MachineState) (p : s.pc=0x2a04#64) (valid : b2a04Sym.res.obligs s) :
    Steps signImage s 2 2 (b2a04 s) :=
  symRun_sound b2a04Sym b2a04At s p valid

def b2a0cWords : List (BitVec 32) := [0x00000613#32,0x6a9f3703#32]
theorem b2a0cAt : CodeAt signImage 0x2a0c#64 b2a0cWords :=
  Code.codeAt 1667 b2a0cWords (by decide) (by decide +kernel)
shrincs_block b2a0cSym := symRun {noAlias:=true} b2a0cWords 0x2a0c#64 3
abbrev b2a0c (s : MachineState) := b2a0cSym.res.toState s
theorem b2a0c_steps (s : MachineState) (p : s.pc=0x2a0c#64) (valid : b2a0cSym.res.obligs s) :
    Steps signImage s 2 2 (b2a0c s) :=
  symRun_sound b2a0cSym b2a0cAt s p valid

def b2a14Words : List (BitVec 32) := [0x6a7f5783#32]
theorem b2a14At : CodeAt signImage 0x2a14#64 b2a14Words :=
  Code.codeAt 1669 b2a14Words (by decide) (by decide +kernel)
def b2a14 (s : MachineState) := (s.setReg .x15 (LoadKind.read s (s.getReg .x30+signExtend12 1703#12) .hu)).setPC (s.pc+4)
theorem b2a14_steps (s : MachineState) (p : s.pc=0x2a14#64) (valid : accessValid (s.getReg .x30+signExtend12 1703#12) 2=true) :
    Steps signImage s 1 1 (b2a14 s) := by
  have hf : fetch signImage s=some (.base (.LHU .x15 .x30 1703#12)) := (CodeAt.fetch b2a14At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LHU .x15 .x30 1703#12))=some (.load .hu .x15 .x30 (signExtend12 1703#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2a18Words : List (BitVec 32) := [0x000126b7#32,0xba06869b#32,0x01071713#32,0x00f76733#32,0x0017571b#32]
theorem b2a18At : CodeAt signImage 0x2a18#64 b2a18Words :=
  Code.codeAt 1670 b2a18Words (by decide) (by decide +kernel)
shrincs_block b2a18Sym := symRun {noAlias:=true} b2a18Words 0x2a18#64 6
abbrev b2a18 (s : MachineState) := b2a18Sym.res.toState s
theorem b2a18_steps (s : MachineState) (p : s.pc=0x2a18#64) (valid : b2a18Sym.res.obligs s) :
    Steps signImage s 5 5 (b2a18 s) :=
  symRun_sound b2a18Sym b2a18At s p valid
#print axioms b29c8_steps
end ShrincsGolfCandidate.Caps2833.WirePackProof.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b2a2cWords : List (BitVec 32) := [0x08e12a23#32]
theorem b2a2cAt : CodeAt signImage 0x2a2c#64 b2a2cWords :=
  Code.codeAt 1675 b2a2cWords (by decide) (by decide +kernel)
def b2a2c (s : MachineState) := (StoreKind.write s (s.getReg .x2+signExtend12 148#12) (s.getReg .x14) .w).setPC (s.pc+4)
theorem b2a2c_steps (s : MachineState) (p : s.pc=0x2a2c#64) (valid : accessValid (s.getReg .x2+signExtend12 148#12) 4=true) :
    Steps signImage s 1 1 (b2a2c s) := by
  have hf : fetch signImage s=some (.base (.SW .x2 .x14 148#12)) := (CodeAt.fetch b2a2cAt s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SW .x2 .x14 148#12))=some (.store .w .x2 .x14 (signExtend12 148#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl

def b2a30Words : List (BitVec 32) := [0x000f4703#32]
theorem b2a30At : CodeAt signImage 0x2a30#64 b2a30Words :=
  Code.codeAt 1676 b2a30Words (by decide) (by decide +kernel)
def b2a30 (s : MachineState) := (s.setReg .x14 (LoadKind.read s (s.getReg .x30+signExtend12 0#12) .bu)).setPC (s.pc+4)
theorem b2a30_steps (s : MachineState) (p : s.pc=0x2a30#64) (valid : accessValid (s.getReg .x30+signExtend12 0#12) 1=true) :
    Steps signImage s 1 1 (b2a30 s) := by
  have hf : fetch signImage s=some (.base (.LBU .x14 .x30 0#12)) := (CodeAt.fetch b2a30At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LBU .x14 .x30 0#12))=some (.load .bu .x14 .x30 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2a34Words : List (BitVec 32) := [0x08412303#32]
theorem b2a34At : CodeAt signImage 0x2a34#64 b2a34Words :=
  Code.codeAt 1677 b2a34Words (by decide) (by decide +kernel)
def b2a34 (s : MachineState) := (s.setReg .x6 (LoadKind.read s (s.getReg .x2+signExtend12 132#12) .w)).setPC (s.pc+4)
theorem b2a34_steps (s : MachineState) (p : s.pc=0x2a34#64) (valid : accessValid (s.getReg .x2+signExtend12 132#12) 4=true) :
    Steps signImage s 1 1 (b2a34 s) := by
  have hf : fetch signImage s=some (.base (.LW .x6 .x2 132#12)) := (CodeAt.fetch b2a34At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LW .x6 .x2 132#12))=some (.load .w .x6 .x2 (signExtend12 132#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2a38Words : List (BitVec 32) := [0x08812803#32]
theorem b2a38At : CodeAt signImage 0x2a38#64 b2a38Words :=
  Code.codeAt 1678 b2a38Words (by decide) (by decide +kernel)
def b2a38 (s : MachineState) := (s.setReg .x16 (LoadKind.read s (s.getReg .x2+signExtend12 136#12) .w)).setPC (s.pc+4)
theorem b2a38_steps (s : MachineState) (p : s.pc=0x2a38#64) (valid : accessValid (s.getReg .x2+signExtend12 136#12) 4=true) :
    Steps signImage s 1 1 (b2a38 s) := by
  have hf : fetch signImage s=some (.base (.LW .x16 .x2 136#12)) := (CodeAt.fetch b2a38At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LW .x16 .x2 136#12))=some (.load .w .x16 .x2 (signExtend12 136#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2a3cWords : List (BitVec 32) := [0x0017f793#32,0x00f76733#32]
theorem b2a3cAt : CodeAt signImage 0x2a3c#64 b2a3cWords :=
  Code.codeAt 1679 b2a3cWords (by decide) (by decide +kernel)
shrincs_block b2a3cSym := symRun {noAlias:=true} b2a3cWords 0x2a3c#64 3
abbrev b2a3c (s : MachineState) := b2a3cSym.res.toState s
theorem b2a3c_steps (s : MachineState) (p : s.pc=0x2a3c#64) (valid : b2a3cSym.res.obligs s) :
    Steps signImage s 2 2 (b2a3c s) :=
  symRun_sound b2a3cSym b2a3cAt s p valid

def b2a44Words : List (BitVec 32) := [0x00ef0023#32]
theorem b2a44At : CodeAt signImage 0x2a44#64 b2a44Words :=
  Code.codeAt 1681 b2a44Words (by decide) (by decide +kernel)
def b2a44 (s : MachineState) := (StoreKind.write s (s.getReg .x30+signExtend12 0#12) (s.getReg .x14) .b).setPC (s.pc+4)
theorem b2a44_steps (s : MachineState) (p : s.pc=0x2a44#64) (valid : accessValid (s.getReg .x30+signExtend12 0#12) 1=true) :
    Steps signImage s 1 1 (b2a44 s) := by
  have hf : fetch signImage s=some (.base (.SB .x30 .x14 0#12)) := (CodeAt.fetch b2a44At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SB .x30 .x14 0#12))=some (.store .b .x30 .x14 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl

def b2a48Words : List (BitVec 32) := [0x00680833#32,0xfff8071b#32,0xffe73393#32,0x00180713#32,0x02081793#32]
theorem b2a48At : CodeAt signImage 0x2a48#64 b2a48Words :=
  Code.codeAt 1682 b2a48Words (by decide) (by decide +kernel)
shrincs_block b2a48Sym := symRun {noAlias:=true} b2a48Words 0x2a48#64 6
abbrev b2a48 (s : MachineState) := b2a48Sym.res.toState s
theorem b2a48_steps (s : MachineState) (p : s.pc=0x2a48#64) (valid : b2a48Sym.res.obligs s) :
    Steps signImage s 5 5 (b2a48 s) :=
  symRun_sound b2a48Sym b2a48At s p valid

def b2a5cWords : List (BitVec 32) := [0x08c12883#32]
theorem b2a5cAt : CodeAt signImage 0x2a5c#64 b2a5cWords :=
  Code.codeAt 1687 b2a5cWords (by decide) (by decide +kernel)
def b2a5c (s : MachineState) := (s.setReg .x17 (LoadKind.read s (s.getReg .x2+signExtend12 140#12) .w)).setPC (s.pc+4)
theorem b2a5c_steps (s : MachineState) (p : s.pc=0x2a5c#64) (valid : accessValid (s.getReg .x2+signExtend12 140#12) 4=true) :
    Steps signImage s 1 1 (b2a5c s) := by
  have hf : fetch signImage s=some (.base (.LW .x17 .x2 140#12)) := (CodeAt.fetch b2a5cAt s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LW .x17 .x2 140#12))=some (.load .w .x17 .x2 (signExtend12 140#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2a60Words : List (BitVec 32) := [0x02071713#32,0x02f73733#32,0x00175e13#32,0x01088833#32,0xfff8071b#32,0xffd73e93#32,0x00280713#32,0x00180793#32,0x02079793#32,0x02071713#32,0x02f73733#32,0x00175713#32]
theorem b2a60At : CodeAt signImage 0x2a60#64 b2a60Words :=
  Code.codeAt 1688 b2a60Words (by decide) (by decide +kernel)
shrincs_block b2a60Sym := symRun {noAlias:=true} b2a60Words 0x2a60#64 13
abbrev b2a60 (s : MachineState) := b2a60Sym.res.toState s
theorem b2a60_steps (s : MachineState) (p : s.pc=0x2a60#64) (valid : b2a60Sym.res.obligs s) :
    Steps signImage s 12 18 (b2a60 s) :=
  symRun_sound b2a60Sym b2a60At s p valid

def b2a90Words : List (BitVec 32) := [0x02081793#32,0x0207d793#32,0x02f70733#32,0xaaaab7b7#32,0xaab7879b#32,0x02079893#32]
theorem b2a90At : CodeAt signImage 0x2a90#64 b2a90Words :=
  Code.codeAt 1700 b2a90Words (by decide) (by decide +kernel)
shrincs_block b2a90Sym := symRun {noAlias:=true} b2a90Words 0x2a90#64 7
abbrev b2a90 (s : MachineState) := b2a90Sym.res.toState s
theorem b2a90_steps (s : MachineState) (p : s.pc=0x2a90#64) (valid : b2a90Sym.res.obligs s) :
    Steps signImage s 6 9 (b2a90 s) :=
  symRun_sound b2a90Sym b2a90At s p valid
#print axioms b2a2c_steps
end ShrincsGolfCandidate.Caps2833.WirePackProof.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b2aa8Words : List (BitVec 32) := [0x09012f03#32]
theorem b2aa8At : CodeAt signImage 0x2aa8#64 b2aa8Words :=
  Code.codeAt 1706 b2aa8Words (by decide) (by decide +kernel)
def b2aa8 (s : MachineState) := (s.setReg .x30 (LoadKind.read s (s.getReg .x2+signExtend12 144#12) .w)).setPC (s.pc+4)
theorem b2aa8_steps (s : MachineState) (p : s.pc=0x2aa8#64) (valid : accessValid (s.getReg .x2+signExtend12 144#12) 4=true) :
    Steps signImage s 1 1 (b2aa8 s) := by
  have hf : fetch signImage s=some (.base (.LW .x30 .x2 144#12)) := (CodeAt.fetch b2aa8At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LW .x30 .x2 144#12))=some (.load .w .x30 .x2 (signExtend12 144#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2aacWords : List (BitVec 32) := [0x011787b3#32,0x02f73733#32,0x00175f93#32,0x010f0833#32,0xfff8071b#32,0xffc73f13#32,0x00380713#32,0x00280893#32,0x02089893#32,0x02071713#32,0x03173733#32,0x00175713#32]
theorem b2aacAt : CodeAt signImage 0x2aac#64 b2aacWords :=
  Code.codeAt 1707 b2aacWords (by decide) (by decide +kernel)
shrincs_block b2aacSym := symRun {noAlias:=true} b2aacWords 0x2aac#64 13
abbrev b2aac (s : MachineState) := b2aacSym.res.toState s
theorem b2aac_steps (s : MachineState) (p : s.pc=0x2aac#64) (valid : b2aacSym.res.obligs s) :
    Steps signImage s 12 18 (b2aac s) :=
  symRun_sound b2aacSym b2aacAt s p valid

def b2adcWords : List (BitVec 32) := [0x00180893#32,0x02089893#32,0x0208d893#32,0x03170733#32,0x02f73733#32,0x00175713#32,0x02081813#32,0x02085793#32,0x02f70733#32,0x00275413#32]
theorem b2adcAt : CodeAt signImage 0x2adc#64 b2adcWords :=
  Code.codeAt 1719 b2adcWords (by decide) (by decide +kernel)
shrincs_block b2adcSym := symRun {noAlias:=true} b2adcWords 0x2adc#64 11
abbrev b2adc (s : MachineState) := b2adcSym.res.toState s
theorem b2adc_steps (s : MachineState) (p : s.pc=0x2adc#64) (valid : b2adcSym.res.obligs s) :
    Steps signImage s 10 19 (b2adc s) :=
  symRun_sound b2adcSym b2adcAt s p valid

def b2b04Words : List (BitVec 32) := [0x08016703#32]
theorem b2b04At : CodeAt signImage 0x2b04#64 b2b04Words :=
  Code.codeAt 1729 b2b04Words (by decide) (by decide +kernel)
def b2b04 (s : MachineState) := (s.setReg .x14 (LoadKind.read s (s.getReg .x2+signExtend12 128#12) .wu)).setPC (s.pc+4)
theorem b2b04_steps (s : MachineState) (p : s.pc=0x2b04#64) (valid : accessValid (s.getReg .x2+signExtend12 128#12) 4=true) :
    Steps signImage s 1 1 (b2b04 s) := by
  have hf : fetch signImage s=some (.base (.LWU .x14 .x2 128#12)) := (CodeAt.fetch b2b04At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x14 .x2 128#12))=some (.load .wu .x14 .x2 (signExtend12 128#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2b08Words : List (BitVec 32) := [0x07c16783#32]
theorem b2b08At : CodeAt signImage 0x2b08#64 b2b08Words :=
  Code.codeAt 1730 b2b08Words (by decide) (by decide +kernel)
def b2b08 (s : MachineState) := (s.setReg .x15 (LoadKind.read s (s.getReg .x2+signExtend12 124#12) .wu)).setPC (s.pc+4)
theorem b2b08_steps (s : MachineState) (p : s.pc=0x2b08#64) (valid : accessValid (s.getReg .x2+signExtend12 124#12) 4=true) :
    Steps signImage s 1 1 (b2b08 s) := by
  have hf : fetch signImage s=some (.base (.LWU .x15 .x2 124#12)) := (CodeAt.fetch b2b08At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x15 .x2 124#12))=some (.load .wu .x15 .x2 (signExtend12 124#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2b0cWords : List (BitVec 32) := [0x07816803#32]
theorem b2b0cAt : CodeAt signImage 0x2b0c#64 b2b0cWords :=
  Code.codeAt 1731 b2b0cWords (by decide) (by decide +kernel)
def b2b0c (s : MachineState) := (s.setReg .x16 (LoadKind.read s (s.getReg .x2+signExtend12 120#12) .wu)).setPC (s.pc+4)
theorem b2b0c_steps (s : MachineState) (p : s.pc=0x2b0c#64) (valid : accessValid (s.getReg .x2+signExtend12 120#12) 4=true) :
    Steps signImage s 1 1 (b2b0c s) := by
  have hf : fetch signImage s=some (.base (.LWU .x16 .x2 120#12)) := (CodeAt.fetch b2b0cAt s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x16 .x2 120#12))=some (.load .wu .x16 .x2 (signExtend12 120#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2b10Words : List (BitVec 32) := [0x07416883#32]
theorem b2b10At : CodeAt signImage 0x2b10#64 b2b10Words :=
  Code.codeAt 1732 b2b10Words (by decide) (by decide +kernel)
def b2b10 (s : MachineState) := (s.setReg .x17 (LoadKind.read s (s.getReg .x2+signExtend12 116#12) .wu)).setPC (s.pc+4)
theorem b2b10_steps (s : MachineState) (p : s.pc=0x2b10#64) (valid : accessValid (s.getReg .x2+signExtend12 116#12) 4=true) :
    Steps signImage s 1 1 (b2b10 s) := by
  have hf : fetch signImage s=some (.base (.LWU .x17 .x2 116#12)) := (CodeAt.fetch b2b10At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x17 .x2 116#12))=some (.load .wu .x17 .x2 (signExtend12 116#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2b14Words : List (BitVec 32) := [0x00ffa497#32,0x9e048493#32,0x005482b3#32,0x407003bb#32,0x01c3f3b3#32,0x00638333#32,0x41d003bb#32,0x01f3f3b3#32,0x00638333#32,0x41e003bb#32,0x0083f3b3#32,0x0063833b#32]
theorem b2b14At : CodeAt signImage 0x2b14#64 b2b14Words :=
  Code.codeAt 1733 b2b14Words (by decide) (by decide +kernel)
shrincs_block b2b14Sym := symRun {noAlias:=true} b2b14Words 0x2b14#64 13
abbrev b2b14 (s : MachineState) := b2b14Sym.res.toState s
theorem b2b14_steps (s : MachineState) (p : s.pc=0x2b14#64) (valid : b2b14Sym.res.obligs s) :
    Steps signImage s 12 12 (b2b14 s) :=
  symRun_sound b2b14Sym b2b14At s p valid

def b2b44Words : List (BitVec 32) := [0x00400393#32,0x02410e13#32,0x09410f93#32,0x00800913#32,0xfff00993#32,0x00009eb7#32,0xcefe8a1b#32,0x0100006f#32]
theorem b2b44At : CodeAt signImage 0x2b44#64 b2b44Words :=
  Code.codeAt 1745 b2b44Words (by decide) (by decide +kernel)
shrincs_block b2b44Sym := symRun {noAlias:=true} b2b44Words 0x2b44#64 9
abbrev b2b44 (s : MachineState) := b2b44Sym.res.toState s
theorem b2b44_steps (s : MachineState) (p : s.pc=0x2b44#64) (valid : b2b44Sym.res.obligs s) :
    Steps signImage s 8 8 (b2b44 s) :=
  symRun_sound b2b44Sym b2b44At s p valid

def b2b64Words : List (BitVec 32) := [0x0016061b#32,0x00500e93#32,0x45d60c63#32]
theorem b2b64At : CodeAt signImage 0x2b64#64 b2b64Words :=
  Code.codeAt 1753 b2b64Words (by decide) (by decide +kernel)
shrincs_block b2b64Sym := symRun {noAlias:=true} b2b64Words 0x2b64#64 4
abbrev b2b64 (s : MachineState) := b2b64Sym.res.toState s
theorem b2b64_steps (s : MachineState) (p : s.pc=0x2b64#64) (valid : b2b64Sym.res.obligs s) :
    Steps signImage s 3 3 (b2b64 s) :=
  symRun_sound b2b64Sym b2b64At s p valid
#print axioms b2aa8_steps
end ShrincsGolfCandidate.Caps2833.WirePackProof.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b2b70Words : List (BitVec 32) := [0x06012823#32]
theorem b2b70At : CodeAt signImage 0x2b70#64 b2b70Words :=
  Code.codeAt 1756 b2b70Words (by decide) (by decide +kernel)
def b2b70 (s : MachineState) := (StoreKind.write s (s.getReg .x2+signExtend12 112#12) (s.getReg .x0) .w).setPC (s.pc+4)
theorem b2b70_steps (s : MachineState) (p : s.pc=0x2b70#64) (valid : accessValid (s.getReg .x2+signExtend12 112#12) 4=true) :
    Steps signImage s 1 1 (b2b70 s) := by
  have hf : fetch signImage s=some (.base (.SW .x2 .x0 112#12)) := (CodeAt.fetch b2b70At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SW .x2 .x0 112#12))=some (.store .w .x2 .x0 (signExtend12 112#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl

def b2b74Words : List (BitVec 32) := [0x02400a93#32,0x2c761663#32]
theorem b2b74At : CodeAt signImage 0x2b74#64 b2b74Words :=
  Code.codeAt 1757 b2b74Words (by decide) (by decide +kernel)
shrincs_block b2b74Sym := symRun {noAlias:=true} b2b74Words 0x2b74#64 3
abbrev b2b74 (s : MachineState) := b2b74Sym.res.toState s
theorem b2b74_steps (s : MachineState) (p : s.pc=0x2b74#64) (valid : b2b74Sym.res.obligs s) :
    Steps signImage s 2 2 (b2b74 s) :=
  symRun_sound b2b74Sym b2b74At s p valid

def b2b7cWords : List (BitVec 32) := [0x3e030c63#32]
theorem b2b7cAt : CodeAt signImage 0x2b7c#64 b2b7cWords :=
  Code.codeAt 1759 b2b7cWords (by decide) (by decide +kernel)
shrincs_block b2b7cSym := symRun {noAlias:=true} b2b7cWords 0x2b7c#64 2
abbrev b2b7c (s : MachineState) := b2b7cSym.res.toState s
theorem b2b7c_steps (s : MachineState) (p : s.pc=0x2b7c#64) (valid : b2b7cSym.res.obligs s) :
    Steps signImage s 1 1 (b2b7c s) :=
  symRun_sound b2b7cSym b2b7cAt s p valid

def b2b80Words : List (BitVec 32) := [0x00000b93#32]
theorem b2b80At : CodeAt signImage 0x2b80#64 b2b80Words :=
  Code.codeAt 1760 b2b80Words (by decide) (by decide +kernel)
shrincs_block b2b80Sym := symRun {noAlias:=true} b2b80Words 0x2b80#64 2
abbrev b2b80 (s : MachineState) := b2b80Sym.res.toState s
theorem b2b80_steps (s : MachineState) (p : s.pc=0x2b80#64) (valid : b2b80Sym.res.obligs s) :
    Steps signImage s 1 1 (b2b80 s) :=
  symRun_sound b2b80Sym b2b80At s p valid

def b2b84Words : List (BitVec 32) := [0x00c5ec03#32]
theorem b2b84At : CodeAt signImage 0x2b84#64 b2b84Words :=
  Code.codeAt 1761 b2b84Words (by decide) (by decide +kernel)
def b2b84 (s : MachineState) := (s.setReg .x24 (LoadKind.read s (s.getReg .x11+signExtend12 12#12) .wu)).setPC (s.pc+4)
theorem b2b84_steps (s : MachineState) (p : s.pc=0x2b84#64) (valid : accessValid (s.getReg .x11+signExtend12 12#12) 4=true) :
    Steps signImage s 1 1 (b2b84 s) := by
  have hf : fetch signImage s=some (.base (.LWU .x24 .x11 12#12)) := (CodeAt.fetch b2b84At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x24 .x11 12#12))=some (.load .wu .x24 .x11 (signExtend12 12#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2b88Words : List (BitVec 32) := [0x00100e93#32]
theorem b2b88At : CodeAt signImage 0x2b88#64 b2b88Words :=
  Code.codeAt 1762 b2b88Words (by decide) (by decide +kernel)
shrincs_block b2b88Sym := symRun {noAlias:=true} b2b88Words 0x2b88#64 2
abbrev b2b88 (s : MachineState) := b2b88Sym.res.toState s
theorem b2b88_steps (s : MachineState) (p : s.pc=0x2b88#64) (valid : b2b88Sym.res.obligs s) :
    Steps signImage s 1 1 (b2b88 s) :=
  symRun_sound b2b88Sym b2b88At s p valid

def b2b8cWords : List (BitVec 32) := [0x07d12823#32]
theorem b2b8cAt : CodeAt signImage 0x2b8c#64 b2b8cWords :=
  Code.codeAt 1763 b2b8cWords (by decide) (by decide +kernel)
def b2b8c (s : MachineState) := (StoreKind.write s (s.getReg .x2+signExtend12 112#12) (s.getReg .x29) .w).setPC (s.pc+4)
theorem b2b8c_steps (s : MachineState) (p : s.pc=0x2b8c#64) (valid : accessValid (s.getReg .x2+signExtend12 112#12) 4=true) :
    Steps signImage s 1 1 (b2b8c s) := by
  have hf : fetch signImage s=some (.base (.SW .x2 .x29 112#12)) := (CodeAt.fetch b2b8cAt s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SW .x2 .x29 112#12))=some (.store .w .x2 .x29 (signExtend12 112#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl

def b2b90Words : List (BitVec 32) := [0x02612223#32]
theorem b2b90At : CodeAt signImage 0x2b90#64 b2b90Words :=
  Code.codeAt 1764 b2b90Words (by decide) (by decide +kernel)
def b2b90 (s : MachineState) := (StoreKind.write s (s.getReg .x2+signExtend12 36#12) (s.getReg .x6) .w).setPC (s.pc+4)
theorem b2b90_steps (s : MachineState) (p : s.pc=0x2b90#64) (valid : accessValid (s.getReg .x2+signExtend12 36#12) 4=true) :
    Steps signImage s 1 1 (b2b90 s) := by
  have hf : fetch signImage s=some (.base (.SW .x2 .x6 36#12)) := (CodeAt.fetch b2b90At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SW .x2 .x6 36#12))=some (.store .w .x2 .x6 (signExtend12 36#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl

def b2b94Words : List (BitVec 32) := [0x02410c93#32,0x00070a93#32]
theorem b2b94At : CodeAt signImage 0x2b94#64 b2b94Words :=
  Code.codeAt 1765 b2b94Words (by decide) (by decide +kernel)
shrincs_block b2b94Sym := symRun {noAlias:=true} b2b94Words 0x2b94#64 3
abbrev b2b94 (s : MachineState) := b2b94Sym.res.toState s
theorem b2b94_steps (s : MachineState) (p : s.pc=0x2b94#64) (valid : b2b94Sym.res.obligs s) :
    Steps signImage s 2 2 (b2b94 s) :=
  symRun_sound b2b94Sym b2b94At s p valid

def b2b9cWords : List (BitVec 32) := [0x000cee83#32]
theorem b2b9cAt : CodeAt signImage 0x2b9c#64 b2b9cWords :=
  Code.codeAt 1767 b2b9cWords (by decide) (by decide +kernel)
def b2b9c (s : MachineState) := (s.setReg .x29 (LoadKind.read s (s.getReg .x25+signExtend12 0#12) .wu)).setPC (s.pc+4)
theorem b2b9c_steps (s : MachineState) (p : s.pc=0x2b9c#64) (valid : accessValid (s.getReg .x25+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b2b9c s) := by
  have hf : fetch signImage s=some (.base (.LWU .x29 .x25 0#12)) := (CodeAt.fetch b2b9cAt s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x29 .x25 0#12))=some (.load .wu .x29 .x25 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl
#print axioms b2b70_steps
end ShrincsGolfCandidate.Caps2833.WirePackProof.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b2ba0Words : List (BitVec 32) := [0x038e8eb3#32,0x015e8eb3#32]
theorem b2ba0At : CodeAt signImage 0x2ba0#64 b2ba0Words :=
  Code.codeAt 1768 b2ba0Words (by decide) (by decide +kernel)
shrincs_block b2ba0Sym := symRun {noAlias:=true} b2ba0Words 0x2ba0#64 3
abbrev b2ba0 (s : MachineState) := b2ba0Sym.res.toState s
theorem b2ba0_steps (s : MachineState) (p : s.pc=0x2ba0#64) (valid : b2ba0Sym.res.obligs s) :
    Steps signImage s 2 5 (b2ba0 s) :=
  symRun_sound b2ba0Sym b2ba0At s p valid

def b2ba8Words : List (BitVec 32) := [0x01dca023#32]
theorem b2ba8At : CodeAt signImage 0x2ba8#64 b2ba8Words :=
  Code.codeAt 1770 b2ba8Words (by decide) (by decide +kernel)
def b2ba8 (s : MachineState) := (StoreKind.write s (s.getReg .x25+signExtend12 0#12) (s.getReg .x29) .w).setPC (s.pc+4)
theorem b2ba8_steps (s : MachineState) (p : s.pc=0x2ba8#64) (valid : accessValid (s.getReg .x25+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b2ba8 s) := by
  have hf : fetch signImage s=some (.base (.SW .x25 .x29 0#12)) := (CodeAt.fetch b2ba8At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SW .x25 .x29 0#12))=some (.store .w .x25 .x29 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl

def b2bacWords : List (BitVec 32) := [0x07016b03#32]
theorem b2bacAt : CodeAt signImage 0x2bac#64 b2bacWords :=
  Code.codeAt 1771 b2bacWords (by decide) (by decide +kernel)
def b2bac (s : MachineState) := (s.setReg .x22 (LoadKind.read s (s.getReg .x2+signExtend12 112#12) .wu)).setPC (s.pc+4)
theorem b2bac_steps (s : MachineState) (p : s.pc=0x2bac#64) (valid : accessValid (s.getReg .x2+signExtend12 112#12) 4=true) :
    Steps signImage s 1 1 (b2bac s) := by
  have hf : fetch signImage s=some (.base (.LWU .x22 .x2 112#12)) := (CodeAt.fetch b2bacAt s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x22 .x2 112#12))=some (.load .wu .x22 .x2 (signExtend12 112#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2bb0Words : List (BitVec 32) := [0x020eda93#32,0x001b8b93#32,0x004c8c93#32,0xff6be0e3#32]
theorem b2bb0At : CodeAt signImage 0x2bb0#64 b2bb0Words :=
  Code.codeAt 1772 b2bb0Words (by decide) (by decide +kernel)
shrincs_block b2bb0Sym := symRun {noAlias:=true} b2bb0Words 0x2bb0#64 5
abbrev b2bb0 (s : MachineState) := b2bb0Sym.res.toState s
theorem b2bb0_steps (s : MachineState) (p : s.pc=0x2bb0#64) (valid : b2bb0Sym.res.obligs s) :
    Steps signImage s 4 4 (b2bb0 s) :=
  symRun_sound b2bb0Sym b2bb0At s p valid

def b2bc0Words : List (BitVec 32) := [0x000a8e63#32]
theorem b2bc0At : CodeAt signImage 0x2bc0#64 b2bc0Words :=
  Code.codeAt 1776 b2bc0Words (by decide) (by decide +kernel)
shrincs_block b2bc0Sym := symRun {noAlias:=true} b2bc0Words 0x2bc0#64 2
abbrev b2bc0 (s : MachineState) := b2bc0Sym.res.toState s
theorem b2bc0_steps (s : MachineState) (p : s.pc=0x2bc0#64) (valid : b2bc0Sym.res.obligs s) :
    Steps signImage s 1 1 (b2bc0 s) :=
  symRun_sound b2bc0Sym b2bc0At s p valid

def b2bc4Words : List (BitVec 32) := [0x001b0e93#32]
theorem b2bc4At : CodeAt signImage 0x2bc4#64 b2bc4Words :=
  Code.codeAt 1777 b2bc4Words (by decide) (by decide +kernel)
shrincs_block b2bc4Sym := symRun {noAlias:=true} b2bc4Words 0x2bc4#64 2
abbrev b2bc4 (s : MachineState) := b2bc4Sym.res.toState s
theorem b2bc4_steps (s : MachineState) (p : s.pc=0x2bc4#64) (valid : b2bc4Sym.res.obligs s) :
    Steps signImage s 1 1 (b2bc4 s) :=
  symRun_sound b2bc4Sym b2bc4At s p valid

def b2bc8Words : List (BitVec 32) := [0x07d12823#32]
theorem b2bc8At : CodeAt signImage 0x2bc8#64 b2bc8Words :=
  Code.codeAt 1778 b2bc8Words (by decide) (by decide +kernel)
def b2bc8 (s : MachineState) := (StoreKind.write s (s.getReg .x2+signExtend12 112#12) (s.getReg .x29) .w).setPC (s.pc+4)
theorem b2bc8_steps (s : MachineState) (p : s.pc=0x2bc8#64) (valid : accessValid (s.getReg .x2+signExtend12 112#12) 4=true) :
    Steps signImage s 1 1 (b2bc8 s) := by
  have hf : fetch signImage s=some (.base (.SW .x2 .x29 112#12)) := (CodeAt.fetch b2bc8At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SW .x2 .x29 112#12))=some (.store .w .x2 .x29 (signExtend12 112#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl

def b2bccWords : List (BitVec 32) := [0x002b1b13#32,0x016e0b33#32]
theorem b2bccAt : CodeAt signImage 0x2bcc#64 b2bccWords :=
  Code.codeAt 1779 b2bccWords (by decide) (by decide +kernel)
shrincs_block b2bccSym := symRun {noAlias:=true} b2bccWords 0x2bcc#64 3
abbrev b2bcc (s : MachineState) := b2bccSym.res.toState s
theorem b2bcc_steps (s : MachineState) (p : s.pc=0x2bcc#64) (valid : b2bccSym.res.obligs s) :
    Steps signImage s 2 2 (b2bcc s) :=
  symRun_sound b2bccSym b2bccAt s p valid

def b2bd4Words : List (BitVec 32) := [0x015b2023#32]
theorem b2bd4At : CodeAt signImage 0x2bd4#64 b2bd4Words :=
  Code.codeAt 1781 b2bd4Words (by decide) (by decide +kernel)
def b2bd4 (s : MachineState) := (StoreKind.write s (s.getReg .x22+signExtend12 0#12) (s.getReg .x21) .w).setPC (s.pc+4)
theorem b2bd4_steps (s : MachineState) (p : s.pc=0x2bd4#64) (valid : accessValid (s.getReg .x22+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b2bd4 s) := by
  have hf : fetch signImage s=some (.base (.SW .x22 .x21 0#12)) := (CodeAt.fetch b2bd4At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SW .x22 .x21 0#12))=some (.store .w .x22 .x21 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl

def b2bd8Words : List (BitVec 32) := [0x07012b03#32]
theorem b2bd8At : CodeAt signImage 0x2bd8#64 b2bd8Words :=
  Code.codeAt 1782 b2bd8Words (by decide) (by decide +kernel)
def b2bd8 (s : MachineState) := (s.setReg .x22 (LoadKind.read s (s.getReg .x2+signExtend12 112#12) .w)).setPC (s.pc+4)
theorem b2bd8_steps (s : MachineState) (p : s.pc=0x2bd8#64) (valid : accessValid (s.getReg .x2+signExtend12 112#12) 4=true) :
    Steps signImage s 1 1 (b2bd8 s) := by
  have hf : fetch signImage s=some (.base (.LW .x22 .x2 112#12)) := (CodeAt.fetch b2bd8At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LW .x22 .x2 112#12))=some (.load .w .x22 .x2 (signExtend12 112#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl
#print axioms b2ba0_steps
end ShrincsGolfCandidate.Caps2833.WirePackProof.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b2bdcWords : List (BitVec 32) := [0x000b0b1b#32,0x3a0b0263#32]
theorem b2bdcAt : CodeAt signImage 0x2bdc#64 b2bdcWords :=
  Code.codeAt 1783 b2bdcWords (by decide) (by decide +kernel)
shrincs_block b2bdcSym := symRun {noAlias:=true} b2bdcWords 0x2bdc#64 3
abbrev b2bdc (s : MachineState) := b2bdcSym.res.toState s
theorem b2bdc_steps (s : MachineState) (p : s.pc=0x2bdc#64) (valid : b2bdcSym.res.obligs s) :
    Steps signImage s 2 2 (b2bdc s) :=
  symRun_sound b2bdcSym b2bdcAt s p valid

def b2be4Words : List (BitVec 32) := [0x0085ea83#32]
theorem b2be4At : CodeAt signImage 0x2be4#64 b2be4Words :=
  Code.codeAt 1785 b2be4Words (by decide) (by decide +kernel)
def b2be4 (s : MachineState) := (s.setReg .x21 (LoadKind.read s (s.getReg .x11+signExtend12 8#12) .wu)).setPC (s.pc+4)
theorem b2be4_steps (s : MachineState) (p : s.pc=0x2be4#64) (valid : accessValid (s.getReg .x11+signExtend12 8#12) 4=true) :
    Steps signImage s 1 1 (b2be4 s) := by
  have hf : fetch signImage s=some (.base (.LWU .x21 .x11 8#12)) := (CodeAt.fetch b2be4At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x21 .x11 8#12))=some (.load .wu .x21 .x11 (signExtend12 8#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2be8Words : List (BitVec 32) := [0x00000c13#32,0x02410c93#32,0x00078b93#32]
theorem b2be8At : CodeAt signImage 0x2be8#64 b2be8Words :=
  Code.codeAt 1786 b2be8Words (by decide) (by decide +kernel)
shrincs_block b2be8Sym := symRun {noAlias:=true} b2be8Words 0x2be8#64 4
abbrev b2be8 (s : MachineState) := b2be8Sym.res.toState s
theorem b2be8_steps (s : MachineState) (p : s.pc=0x2be8#64) (valid : b2be8Sym.res.obligs s) :
    Steps signImage s 3 3 (b2be8 s) :=
  symRun_sound b2be8Sym b2be8At s p valid

def b2bf4Words : List (BitVec 32) := [0x000cee83#32]
theorem b2bf4At : CodeAt signImage 0x2bf4#64 b2bf4Words :=
  Code.codeAt 1789 b2bf4Words (by decide) (by decide +kernel)
def b2bf4 (s : MachineState) := (s.setReg .x29 (LoadKind.read s (s.getReg .x25+signExtend12 0#12) .wu)).setPC (s.pc+4)
theorem b2bf4_steps (s : MachineState) (p : s.pc=0x2bf4#64) (valid : accessValid (s.getReg .x25+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b2bf4 s) := by
  have hf : fetch signImage s=some (.base (.LWU .x29 .x25 0#12)) := (CodeAt.fetch b2bf4At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x29 .x25 0#12))=some (.load .wu .x29 .x25 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2bf8Words : List (BitVec 32) := [0x035e8eb3#32,0x017e8eb3#32]
theorem b2bf8At : CodeAt signImage 0x2bf8#64 b2bf8Words :=
  Code.codeAt 1790 b2bf8Words (by decide) (by decide +kernel)
shrincs_block b2bf8Sym := symRun {noAlias:=true} b2bf8Words 0x2bf8#64 3
abbrev b2bf8 (s : MachineState) := b2bf8Sym.res.toState s
theorem b2bf8_steps (s : MachineState) (p : s.pc=0x2bf8#64) (valid : b2bf8Sym.res.obligs s) :
    Steps signImage s 2 5 (b2bf8 s) :=
  symRun_sound b2bf8Sym b2bf8At s p valid

def b2c00Words : List (BitVec 32) := [0x01dca023#32]
theorem b2c00At : CodeAt signImage 0x2c00#64 b2c00Words :=
  Code.codeAt 1792 b2c00Words (by decide) (by decide +kernel)
def b2c00 (s : MachineState) := (StoreKind.write s (s.getReg .x25+signExtend12 0#12) (s.getReg .x29) .w).setPC (s.pc+4)
theorem b2c00_steps (s : MachineState) (p : s.pc=0x2c00#64) (valid : accessValid (s.getReg .x25+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b2c00 s) := by
  have hf : fetch signImage s=some (.base (.SW .x25 .x29 0#12)) := (CodeAt.fetch b2c00At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SW .x25 .x29 0#12))=some (.store .w .x25 .x29 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl

def b2c04Words : List (BitVec 32) := [0x07016b03#32]
theorem b2c04At : CodeAt signImage 0x2c04#64 b2c04Words :=
  Code.codeAt 1793 b2c04Words (by decide) (by decide +kernel)
def b2c04 (s : MachineState) := (s.setReg .x22 (LoadKind.read s (s.getReg .x2+signExtend12 112#12) .wu)).setPC (s.pc+4)
theorem b2c04_steps (s : MachineState) (p : s.pc=0x2c04#64) (valid : accessValid (s.getReg .x2+signExtend12 112#12) 4=true) :
    Steps signImage s 1 1 (b2c04 s) := by
  have hf : fetch signImage s=some (.base (.LWU .x22 .x2 112#12)) := (CodeAt.fetch b2c04At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x22 .x2 112#12))=some (.load .wu .x22 .x2 (signExtend12 112#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2c08Words : List (BitVec 32) := [0x020edb93#32,0x001c0c13#32,0x004c8c93#32,0xff6c60e3#32]
theorem b2c08At : CodeAt signImage 0x2c08#64 b2c08Words :=
  Code.codeAt 1794 b2c08Words (by decide) (by decide +kernel)
shrincs_block b2c08Sym := symRun {noAlias:=true} b2c08Words 0x2c08#64 5
abbrev b2c08 (s : MachineState) := b2c08Sym.res.toState s
theorem b2c08_steps (s : MachineState) (p : s.pc=0x2c08#64) (valid : b2c08Sym.res.obligs s) :
    Steps signImage s 4 4 (b2c08 s) :=
  symRun_sound b2c08Sym b2c08At s p valid

def b2c18Words : List (BitVec 32) := [0x000b8e63#32]
theorem b2c18At : CodeAt signImage 0x2c18#64 b2c18Words :=
  Code.codeAt 1798 b2c18Words (by decide) (by decide +kernel)
shrincs_block b2c18Sym := symRun {noAlias:=true} b2c18Words 0x2c18#64 2
abbrev b2c18 (s : MachineState) := b2c18Sym.res.toState s
theorem b2c18_steps (s : MachineState) (p : s.pc=0x2c18#64) (valid : b2c18Sym.res.obligs s) :
    Steps signImage s 1 1 (b2c18 s) :=
  symRun_sound b2c18Sym b2c18At s p valid

def b2c1cWords : List (BitVec 32) := [0x001b0e93#32]
theorem b2c1cAt : CodeAt signImage 0x2c1c#64 b2c1cWords :=
  Code.codeAt 1799 b2c1cWords (by decide) (by decide +kernel)
shrincs_block b2c1cSym := symRun {noAlias:=true} b2c1cWords 0x2c1c#64 2
abbrev b2c1c (s : MachineState) := b2c1cSym.res.toState s
theorem b2c1c_steps (s : MachineState) (p : s.pc=0x2c1c#64) (valid : b2c1cSym.res.obligs s) :
    Steps signImage s 1 1 (b2c1c s) :=
  symRun_sound b2c1cSym b2c1cAt s p valid
#print axioms b2bdc_steps
end ShrincsGolfCandidate.Caps2833.WirePackProof.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b2c20Words : List (BitVec 32) := [0x07d12823#32]
theorem b2c20At : CodeAt signImage 0x2c20#64 b2c20Words :=
  Code.codeAt 1800 b2c20Words (by decide) (by decide +kernel)
def b2c20 (s : MachineState) := (StoreKind.write s (s.getReg .x2+signExtend12 112#12) (s.getReg .x29) .w).setPC (s.pc+4)
theorem b2c20_steps (s : MachineState) (p : s.pc=0x2c20#64) (valid : accessValid (s.getReg .x2+signExtend12 112#12) 4=true) :
    Steps signImage s 1 1 (b2c20 s) := by
  have hf : fetch signImage s=some (.base (.SW .x2 .x29 112#12)) := (CodeAt.fetch b2c20At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SW .x2 .x29 112#12))=some (.store .w .x2 .x29 (signExtend12 112#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl

def b2c24Words : List (BitVec 32) := [0x002b1b13#32,0x016e0b33#32]
theorem b2c24At : CodeAt signImage 0x2c24#64 b2c24Words :=
  Code.codeAt 1801 b2c24Words (by decide) (by decide +kernel)
shrincs_block b2c24Sym := symRun {noAlias:=true} b2c24Words 0x2c24#64 3
abbrev b2c24 (s : MachineState) := b2c24Sym.res.toState s
theorem b2c24_steps (s : MachineState) (p : s.pc=0x2c24#64) (valid : b2c24Sym.res.obligs s) :
    Steps signImage s 2 2 (b2c24 s) :=
  symRun_sound b2c24Sym b2c24At s p valid

def b2c2cWords : List (BitVec 32) := [0x017b2023#32]
theorem b2c2cAt : CodeAt signImage 0x2c2c#64 b2c2cWords :=
  Code.codeAt 1803 b2c2cWords (by decide) (by decide +kernel)
def b2c2c (s : MachineState) := (StoreKind.write s (s.getReg .x22+signExtend12 0#12) (s.getReg .x23) .w).setPC (s.pc+4)
theorem b2c2c_steps (s : MachineState) (p : s.pc=0x2c2c#64) (valid : accessValid (s.getReg .x22+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b2c2c s) := by
  have hf : fetch signImage s=some (.base (.SW .x22 .x23 0#12)) := (CodeAt.fetch b2c2cAt s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SW .x22 .x23 0#12))=some (.store .w .x22 .x23 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl

def b2c30Words : List (BitVec 32) := [0x07012b03#32]
theorem b2c30At : CodeAt signImage 0x2c30#64 b2c30Words :=
  Code.codeAt 1804 b2c30Words (by decide) (by decide +kernel)
def b2c30 (s : MachineState) := (s.setReg .x22 (LoadKind.read s (s.getReg .x2+signExtend12 112#12) .w)).setPC (s.pc+4)
theorem b2c30_steps (s : MachineState) (p : s.pc=0x2c30#64) (valid : accessValid (s.getReg .x2+signExtend12 112#12) 4=true) :
    Steps signImage s 1 1 (b2c30 s) := by
  have hf : fetch signImage s=some (.base (.LW .x22 .x2 112#12)) := (CodeAt.fetch b2c30At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LW .x22 .x2 112#12))=some (.load .w .x22 .x2 (signExtend12 112#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2c34Words : List (BitVec 32) := [0x000b0b1b#32,0x340b0c63#32]
theorem b2c34At : CodeAt signImage 0x2c34#64 b2c34Words :=
  Code.codeAt 1805 b2c34Words (by decide) (by decide +kernel)
shrincs_block b2c34Sym := symRun {noAlias:=true} b2c34Words 0x2c34#64 3
abbrev b2c34 (s : MachineState) := b2c34Sym.res.toState s
theorem b2c34_steps (s : MachineState) (p : s.pc=0x2c34#64) (valid : b2c34Sym.res.obligs s) :
    Steps signImage s 2 2 (b2c34 s) :=
  symRun_sound b2c34Sym b2c34At s p valid

def b2c3cWords : List (BitVec 32) := [0x0045ea83#32]
theorem b2c3cAt : CodeAt signImage 0x2c3c#64 b2c3cWords :=
  Code.codeAt 1807 b2c3cWords (by decide) (by decide +kernel)
def b2c3c (s : MachineState) := (s.setReg .x21 (LoadKind.read s (s.getReg .x11+signExtend12 4#12) .wu)).setPC (s.pc+4)
theorem b2c3c_steps (s : MachineState) (p : s.pc=0x2c3c#64) (valid : accessValid (s.getReg .x11+signExtend12 4#12) 4=true) :
    Steps signImage s 1 1 (b2c3c s) := by
  have hf : fetch signImage s=some (.base (.LWU .x21 .x11 4#12)) := (CodeAt.fetch b2c3cAt s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x21 .x11 4#12))=some (.load .wu .x21 .x11 (signExtend12 4#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2c40Words : List (BitVec 32) := [0x00000c13#32,0x02410c93#32,0x00080b93#32]
theorem b2c40At : CodeAt signImage 0x2c40#64 b2c40Words :=
  Code.codeAt 1808 b2c40Words (by decide) (by decide +kernel)
shrincs_block b2c40Sym := symRun {noAlias:=true} b2c40Words 0x2c40#64 4
abbrev b2c40 (s : MachineState) := b2c40Sym.res.toState s
theorem b2c40_steps (s : MachineState) (p : s.pc=0x2c40#64) (valid : b2c40Sym.res.obligs s) :
    Steps signImage s 3 3 (b2c40 s) :=
  symRun_sound b2c40Sym b2c40At s p valid

def b2c4cWords : List (BitVec 32) := [0x000cee83#32]
theorem b2c4cAt : CodeAt signImage 0x2c4c#64 b2c4cWords :=
  Code.codeAt 1811 b2c4cWords (by decide) (by decide +kernel)
def b2c4c (s : MachineState) := (s.setReg .x29 (LoadKind.read s (s.getReg .x25+signExtend12 0#12) .wu)).setPC (s.pc+4)
theorem b2c4c_steps (s : MachineState) (p : s.pc=0x2c4c#64) (valid : accessValid (s.getReg .x25+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b2c4c s) := by
  have hf : fetch signImage s=some (.base (.LWU .x29 .x25 0#12)) := (CodeAt.fetch b2c4cAt s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x29 .x25 0#12))=some (.load .wu .x29 .x25 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2c50Words : List (BitVec 32) := [0x035e8eb3#32,0x017e8eb3#32]
theorem b2c50At : CodeAt signImage 0x2c50#64 b2c50Words :=
  Code.codeAt 1812 b2c50Words (by decide) (by decide +kernel)
shrincs_block b2c50Sym := symRun {noAlias:=true} b2c50Words 0x2c50#64 3
abbrev b2c50 (s : MachineState) := b2c50Sym.res.toState s
theorem b2c50_steps (s : MachineState) (p : s.pc=0x2c50#64) (valid : b2c50Sym.res.obligs s) :
    Steps signImage s 2 5 (b2c50 s) :=
  symRun_sound b2c50Sym b2c50At s p valid

def b2c58Words : List (BitVec 32) := [0x01dca023#32]
theorem b2c58At : CodeAt signImage 0x2c58#64 b2c58Words :=
  Code.codeAt 1814 b2c58Words (by decide) (by decide +kernel)
def b2c58 (s : MachineState) := (StoreKind.write s (s.getReg .x25+signExtend12 0#12) (s.getReg .x29) .w).setPC (s.pc+4)
theorem b2c58_steps (s : MachineState) (p : s.pc=0x2c58#64) (valid : accessValid (s.getReg .x25+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b2c58 s) := by
  have hf : fetch signImage s=some (.base (.SW .x25 .x29 0#12)) := (CodeAt.fetch b2c58At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SW .x25 .x29 0#12))=some (.store .w .x25 .x29 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl
#print axioms b2c20_steps
end ShrincsGolfCandidate.Caps2833.WirePackProof.Block
end
