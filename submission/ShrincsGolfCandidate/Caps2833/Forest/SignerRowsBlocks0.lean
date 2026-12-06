import ShrincsGolfCandidate.Caps2833.Signer.Code
import ShrincsGolfCandidate.F5_2871.Machine.RvTactic

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.SignerRows.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b3308Words : List (BitVec 32) := [0x76098c13#32,0x00680cb7#32,0x00400d13#32,0x00500d93#32,0x00100a93#32,0x00b00513#32,0x0100006f#32]
theorem b3308At : CodeAt signImage 0x3308#64 b3308Words :=
  Code.codeAt 2242 b3308Words (by decide) (by decide +kernel)
shrincs_block b3308Sym := symRun {noAlias:=true} b3308Words 0x3308#64 8
abbrev b3308 (s : MachineState) := b3308Sym.res.toState s
theorem b3308_steps (s : MachineState) (p : s.pc=0x3308#64) (valid : b3308Sym.res.obligs s) :
    Steps signImage s 7 7 (b3308 s) :=
  symRun_sound b3308Sym b3308At s p valid

def b3324Words : List (BitVec 32) := [0xfff4051b#32,0x001a8a93#32,0x0e040263#32]
theorem b3324At : CodeAt signImage 0x3324#64 b3324Words :=
  Code.codeAt 2249 b3324Words (by decide) (by decide +kernel)
shrincs_block b3324Sym := symRun {noAlias:=true} b3324Words 0x3324#64 4
abbrev b3324 (s : MachineState) := b3324Sym.res.toState s
theorem b3324_steps (s : MachineState) (p : s.pc=0x3324#64) (valid : b3324Sym.res.obligs s) :
    Steps signImage s 3 3 (b3324 s) :=
  symRun_sound b3324Sym b3324At s p valid

def b3330Words : List (BitVec 32) := [0x00050413#32,0x10000b13#32,0x02ad4463#32]
theorem b3330At : CodeAt signImage 0x3330#64 b3330Words :=
  Code.codeAt 2252 b3330Words (by decide) (by decide +kernel)
shrincs_block b3330Sym := symRun {noAlias:=true} b3330Words 0x3330#64 4
abbrev b3330 (s : MachineState) := b3330Sym.res.toState s
theorem b3330_steps (s : MachineState) (p : s.pc=0x3330#64) (valid : b3330Sym.res.obligs s) :
    Steps signImage s 3 3 (b3330 s) :=
  symRun_sound b3330Sym b3330At s p valid

def b333cWords : List (BitVec 32) := [0x04040c63#32]
theorem b333cAt : CodeAt signImage 0x333c#64 b333cWords :=
  Code.codeAt 2255 b333cWords (by decide) (by decide +kernel)
shrincs_block b333cSym := symRun {noAlias:=true} b333cWords 0x333c#64 2
abbrev b333c (s : MachineState) := b333cSym.res.toState s
theorem b333c_steps (s : MachineState) (p : s.pc=0x333c#64) (valid : b333cSym.res.obligs s) :
    Steps signImage s 1 1 (b333c s) :=
  symRun_sound b333cSym b333cAt s p valid

def b3340Words : List (BitVec 32) := [0x00100513#32,0x06a41063#32]
theorem b3340At : CodeAt signImage 0x3340#64 b3340Words :=
  Code.codeAt 2256 b3340Words (by decide) (by decide +kernel)
shrincs_block b3340Sym := symRun {noAlias:=true} b3340Words 0x3340#64 3
abbrev b3340 (s : MachineState) := b3340Sym.res.toState s
theorem b3340_steps (s : MachineState) (p : s.pc=0x3340#64) (valid : b3340Sym.res.obligs s) :
    Steps signImage s 2 2 (b3340 s) :=
  symRun_sound b3340Sym b3340At s p valid

def b3348Words : List (BitVec 32) := [0x001b0537#32]
theorem b3348At : CodeAt signImage 0x3348#64 b3348Words :=
  Code.codeAt 2258 b3348Words (by decide) (by decide +kernel)
shrincs_block b3348Sym := symRun {noAlias:=true} b3348Words 0x3348#64 2
abbrev b3348 (s : MachineState) := b3348Sym.res.toState s
theorem b3348_steps (s : MachineState) (p : s.pc=0x3348#64) (valid : b3348Sym.res.obligs s) :
    Steps signImage s 1 1 (b3348 s) :=
  symRun_sound b3348Sym b3348At s p valid

def b334cWords : List (BitVec 32) := [0x00056503#32]
theorem b334cAt : CodeAt signImage 0x334c#64 b334cWords :=
  Code.codeAt 2259 b334cWords (by decide) (by decide +kernel)
def b334c (s : MachineState) := (s.setReg .x10 (LoadKind.read s (s.getReg .x10+signExtend12 0#12) .wu)).setPC (s.pc+4)
theorem b334c_steps (s : MachineState) (p : s.pc=0x334c#64) (valid : accessValid (s.getReg .x10+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b334c s) := by
  have hf : fetch signImage s=some (.base (.LWU .x10 .x10 0#12)) := (CodeAt.fetch b334cAt s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x10 .x10 0#12))=some (.load .wu .x10 .x10 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b3350Words : List (BitVec 32) := [0x01b00593#32,0xfca5e8e3#32]
theorem b3350At : CodeAt signImage 0x3350#64 b3350Words :=
  Code.codeAt 2260 b3350Words (by decide) (by decide +kernel)
shrincs_block b3350Sym := symRun {noAlias:=true} b3350Words 0x3350#64 3
abbrev b3350 (s : MachineState) := b3350Sym.res.toState s
theorem b3350_steps (s : MachineState) (p : s.pc=0x3350#64) (valid : b3350Sym.res.obligs s) :
    Steps signImage s 2 2 (b3350 s) :=
  symRun_sound b3350Sym b3350At s p valid

def b3358Words : List (BitVec 32) := [0x01000593#32,0x0440006f#32]
theorem b3358At : CodeAt signImage 0x3358#64 b3358Words :=
  Code.codeAt 2262 b3358Words (by decide) (by decide +kernel)
shrincs_block b3358Sym := symRun {noAlias:=true} b3358Words 0x3358#64 3
abbrev b3358 (s : MachineState) := b3358Sym.res.toState s
theorem b3358_steps (s : MachineState) (p : s.pc=0x3358#64) (valid : b3358Sym.res.obligs s) :
    Steps signImage s 2 2 (b3358 s) :=
  symRun_sound b3358Sym b3358At s p valid

def b3360Words : List (BitVec 32) := [0x00b00513#32,0x00a40463#32]
theorem b3360At : CodeAt signImage 0x3360#64 b3360Words :=
  Code.codeAt 2264 b3360Words (by decide) (by decide +kernel)
shrincs_block b3360Sym := symRun {noAlias:=true} b3360Words 0x3360#64 3
abbrev b3360 (s : MachineState) := b3360Sym.res.toState s
theorem b3360_steps (s : MachineState) (p : s.pc=0x3360#64) (valid : b3360Sym.res.obligs s) :
    Steps signImage s 2 2 (b3360 s) :=
  symRun_sound b3360Sym b3360At s p valid

def b3368Words : List (BitVec 32) := [0x03b41e63#32]
theorem b3368At : CodeAt signImage 0x3368#64 b3368Words :=
  Code.codeAt 2266 b3368Words (by decide) (by decide +kernel)
shrincs_block b3368Sym := symRun {noAlias:=true} b3368Words 0x3368#64 2
abbrev b3368 (s : MachineState) := b3368Sym.res.toState s
theorem b3368_steps (s : MachineState) (p : s.pc=0x3368#64) (valid : b3368Sym.res.obligs s) :
    Steps signImage s 1 1 (b3368 s) :=
  symRun_sound b3368Sym b3368At s p valid

def b336cWords : List (BitVec 32) := [0x00800693#32,0x01b40463#32]
theorem b336cAt : CodeAt signImage 0x336c#64 b336cWords :=
  Code.codeAt 2267 b336cWords (by decide) (by decide +kernel)
shrincs_block b336cSym := symRun {noAlias:=true} b336cWords 0x336c#64 3
abbrev b336c (s : MachineState) := b336cSym.res.toState s
theorem b336c_steps (s : MachineState) (p : s.pc=0x336c#64) (valid : b336cSym.res.obligs s) :
    Steps signImage s 2 2 (b336c s) :=
  symRun_sound b336cSym b336cAt s p valid

def b3374Words : List (BitVec 32) := [0x00400693#32]
theorem b3374At : CodeAt signImage 0x3374#64 b3374Words :=
  Code.codeAt 2269 b3374Words (by decide) (by decide +kernel)
shrincs_block b3374Sym := symRun {noAlias:=true} b3374Words 0x3374#64 2
abbrev b3374 (s : MachineState) := b3374Sym.res.toState s
theorem b3374_steps (s : MachineState) (p : s.pc=0x3374#64) (valid : b3374Sym.res.obligs s) :
    Steps signImage s 1 1 (b3374 s) :=
  symRun_sound b3374Sym b3374At s p valid
#print axioms b3308_steps
end ShrincsGolfCandidate.Caps2833.Forest.SignerRows.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.SignerRows.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b3378Words : List (BitVec 32) := [0x000a3603#32,0x02e00513#32,0x00610737#32,0x00040593#32,0xffffe097#32,0xcb4080e7#32]
theorem b3378At : CodeAt signImage 0x3378#64 b3378Words :=
  Code.codeAt 2270 b3378Words (by decide) (by decide +kernel)
shrincs_block b3378Sym := symRun {noAlias:=true} b3378Words 0x3378#64 7
abbrev b3378 (s : MachineState) := b3378Sym.res.toState s
theorem b3378_steps (s : MachineState) (p : s.pc=0x3378#64) (valid : b3378Sym.res.obligs s) :
    Steps signImage s 6 6 (b3378 s) :=
  symRun_sound b3378Sym b3378At s p valid

def b3390Words : List (BitVec 32) := [0x0140006f#32]
theorem b3390At : CodeAt signImage 0x3390#64 b3390Words :=
  Code.codeAt 2276 b3390Words (by decide) (by decide +kernel)
shrincs_block b3390Sym := symRun {noAlias:=true} b3390Words 0x3390#64 2
abbrev b3390 (s : MachineState) := b3390Sym.res.toState s
theorem b3390_steps (s : MachineState) (p : s.pc=0x3390#64) (valid : b3390Sym.res.obligs s) :
    Steps signImage s 1 1 (b3390 s) :=
  symRun_sound b3390Sym b3390At s p valid

def b3394Words : List (BitVec 32) := [0x001b0537#32]
theorem b3394At : CodeAt signImage 0x3394#64 b3394Words :=
  Code.codeAt 2277 b3394Words (by decide) (by decide +kernel)
shrincs_block b3394Sym := symRun {noAlias:=true} b3394Words 0x3394#64 2
abbrev b3394 (s : MachineState) := b3394Sym.res.toState s
theorem b3394_steps (s : MachineState) (p : s.pc=0x3394#64) (valid : b3394Sym.res.obligs s) :
    Steps signImage s 1 1 (b3394 s) :=
  symRun_sound b3394Sym b3394At s p valid

def b3398Words : List (BitVec 32) := [0x00056503#32]
theorem b3398At : CodeAt signImage 0x3398#64 b3398Words :=
  Code.codeAt 2278 b3398Words (by decide) (by decide +kernel)
def b3398 (s : MachineState) := (s.setReg .x10 (LoadKind.read s (s.getReg .x10+signExtend12 0#12) .wu)).setPC (s.pc+4)
theorem b3398_steps (s : MachineState) (p : s.pc=0x3398#64) (valid : accessValid (s.getReg .x10+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b3398 s) := by
  have hf : fetch signImage s=some (.base (.LWU .x10 .x10 0#12)) := (CodeAt.fetch b3398At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x10 .x10 0#12))=some (.load .wu .x10 .x10 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b339cWords : List (BitVec 32) := [0x00100593#32]
theorem b339cAt : CodeAt signImage 0x339c#64 b339cWords :=
  Code.codeAt 2279 b339cWords (by decide) (by decide +kernel)
shrincs_block b339cSym := symRun {noAlias:=true} b339cWords 0x339c#64 2
abbrev b339c (s : MachineState) := b339cSym.res.toState s
theorem b339c_steps (s : MachineState) (p : s.pc=0x339c#64) (valid : b339cSym.res.obligs s) :
    Steps signImage s 1 1 (b339c s) :=
  symRun_sound b339cSym b339cAt s p valid

def b33a0Words : List (BitVec 32) := [0x00a59b3b#32]
theorem b33a0At : CodeAt signImage 0x33a0#64 b33a0Words :=
  Code.codeAt 2280 b33a0Words (by decide) (by decide +kernel)
shrincs_block b33a0Sym := symRun {noAlias:=true} b33a0Words 0x33a0#64 2
abbrev b33a0 (s : MachineState) := b33a0Sym.res.toState s
theorem b33a0_steps (s : MachineState) (p : s.pc=0x33a0#64) (valid : b33a0Sym.res.obligs s) :
    Steps signImage s 1 1 (b33a0 s) :=
  symRun_sound b33a0Sym b33a0At s p valid

def b33a4Words : List (BitVec 32) := [0x00000493#32,0x001af513#32,0x03850533#32,0x01956bb3#32,0xff540513#32,0x00a03933#32,0x00390913#32,0x020b1b13#32,0x020b5b13#32]
theorem b33a4At : CodeAt signImage 0x33a4#64 b33a4Words :=
  Code.codeAt 2281 b33a4Words (by decide) (by decide +kernel)
shrincs_block b33a4Sym := symRun {noAlias:=true} b33a4Words 0x33a4#64 10
abbrev b33a4 (s : MachineState) := b33a4Sym.res.toState s
theorem b33a4_steps (s : MachineState) (p : s.pc=0x33a4#64) (valid : b33a4Sym.res.obligs s) :
    Steps signImage s 9 12 (b33a4 s) :=
  symRun_sound b33a4Sym b33a4At s p valid

def b33c8Words : List (BitVec 32) := [0x0b810513#32,0x00040593#32,0x00048613#32,0x00090693#32,0x00000713#32,0x00000097#32,0x32c080e7#32]
theorem b33c8At : CodeAt signImage 0x33c8#64 b33c8Words :=
  Code.codeAt 2290 b33c8Words (by decide) (by decide +kernel)
shrincs_block b33c8Sym := symRun {noAlias:=true} b33c8Words 0x33c8#64 8
abbrev b33c8 (s : MachineState) := b33c8Sym.res.toState s
theorem b33c8_steps (s : MachineState) (p : s.pc=0x33c8#64) (valid : b33c8Sym.res.obligs s) :
    Steps signImage s 7 7 (b33c8 s) :=
  symRun_sound b33c8Sym b33c8At s p valid

def b33e4Words : List (BitVec 32) := [0x0c813503#32,0x00abb823#32,0x0c013503#32,0x00abb423#32,0x0b813503#32,0x00abb023#32,0x0014849b#32,0xfffb0b13#32,0x018b8b93#32,0xfc0b10e3#32]
theorem b33e4At : CodeAt signImage 0x33e4#64 b33e4Words :=
  Code.codeAt 2297 b33e4Words (by decide) (by decide +kernel)
shrincs_block b33e4Sym := symRun {noAlias:=true} b33e4Words 0x33e4#64 11
abbrev b33e4 (s : MachineState) := b33e4Sym.res.toState s
theorem b33e4_steps (s : MachineState) (p : s.pc=0x33e4#64) (valid : b33e4Sym.res.obligs s) :
    Steps signImage s 10 10 (b33e4 s) :=
  symRun_sound b33e4Sym b33e4At s p valid

def b340cWords : List (BitVec 32) := [0xf19ff06f#32]
theorem b340cAt : CodeAt signImage 0x340c#64 b340cWords :=
  Code.codeAt 2307 b340cWords (by decide) (by decide +kernel)
shrincs_block b340cSym := symRun {noAlias:=true} b340cWords 0x340c#64 2
abbrev b340c (s : MachineState) := b340cSym.res.toState s
theorem b340c_steps (s : MachineState) (p : s.pc=0x340c#64) (valid : b340cSym.res.obligs s) :
    Steps signImage s 1 1 (b340c s) :=
  symRun_sound b340cSym b340cAt s p valid
#print axioms b3378_steps
end ShrincsGolfCandidate.Caps2833.Forest.SignerRows.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.SignerTop.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b3410Words : List (BitVec 32) := [0x001b06b7#32]
theorem b3410At : CodeAt signImage 0x3410#64 b3410Words :=
  Code.codeAt 2308 b3410Words (by decide) (by decide +kernel)
shrincs_block b3410Sym := symRun {noAlias:=true} b3410Words 0x3410#64 2
abbrev b3410 (s : MachineState) := b3410Sym.res.toState s
theorem b3410_steps (s : MachineState) (p : s.pc=0x3410#64) (valid : b3410Sym.res.obligs s) :
    Steps signImage s 1 1 (b3410 s) :=
  symRun_sound b3410Sym b3410At s p valid

def b3414Words : List (BitVec 32) := [0x0006af03#32]
theorem b3414At : CodeAt signImage 0x3414#64 b3414Words :=
  Code.codeAt 2309 b3414Words (by decide) (by decide +kernel)
def b3414 (s : MachineState) := (s.setReg .x30 (LoadKind.read s (s.getReg .x13+signExtend12 0#12) .w)).setPC (s.pc+4)
theorem b3414_steps (s : MachineState) (p : s.pc=0x3414#64) (valid : accessValid (s.getReg .x13+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b3414 s) := by
  have hf : fetch signImage s=some (.base (.LW .x30 .x13 0#12)) := (CodeAt.fetch b3414At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LW .x30 .x13 0#12))=some (.load .w .x30 .x13 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b3418Words : List (BitVec 32) := [0x1be05a63#32]
theorem b3418At : CodeAt signImage 0x3418#64 b3418Words :=
  Code.codeAt 2310 b3418Words (by decide) (by decide +kernel)
shrincs_block b3418Sym := symRun {noAlias:=true} b3418Words 0x3418#64 2
abbrev b3418 (s : MachineState) := b3418Sym.res.toState s
theorem b3418_steps (s : MachineState) (p : s.pc=0x3418#64) (valid : b3418Sym.res.obligs s) :
    Steps signImage s 1 1 (b3418 s) :=
  symRun_sound b3418Sym b3418At s p valid

def b341cWords : List (BitVec 32) := [0x01800713#32,0x001907b7#32,0x00680837#32,0x00009537#32,0xcef5089b#32,0x00005537#32,0x6b15031b#32,0x00100393#32]
theorem b341cAt : CodeAt signImage 0x341c#64 b341cWords :=
  Code.codeAt 2311 b341cWords (by decide) (by decide +kernel)
shrincs_block b341cSym := symRun {noAlias:=true} b341cWords 0x341c#64 9
abbrev b341c (s : MachineState) := b341cSym.res.toState s
theorem b341c_steps (s : MachineState) (p : s.pc=0x341c#64) (valid : b341cSym.res.obligs s) :
    Steps signImage s 8 8 (b341c s) :=
  symRun_sound b341cSym b341cAt s p valid

def b343cWords : List (BitVec 32) := [0x0006ee83#32]
theorem b343cAt : CodeAt signImage 0x343c#64 b343cWords :=
  Code.codeAt 2319 b343cWords (by decide) (by decide +kernel)
def b343c (s : MachineState) := (s.setReg .x29 (LoadKind.read s (s.getReg .x13+signExtend12 0#12) .wu)).setPC (s.pc+4)
theorem b343c_steps (s : MachineState) (p : s.pc=0x343c#64) (valid : accessValid (s.getReg .x13+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b343c s) := by
  have hf : fetch signImage s=some (.base (.LWU .x29 .x13 0#12)) := (CodeAt.fetch b343cAt s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x29 .x13 0#12))=some (.load .wu .x29 .x13 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b3440Words : List (BitVec 32) := [0x000f0e13#32]
theorem b3440At : CodeAt signImage 0x3440#64 b3440Words :=
  Code.codeAt 2320 b3440Words (by decide) (by decide +kernel)
shrincs_block b3440Sym := symRun {noAlias:=true} b3440Words 0x3440#64 2
abbrev b3440 (s : MachineState) := b3440Sym.res.toState s
theorem b3440_steps (s : MachineState) (p : s.pc=0x3440#64) (valid : b3440Sym.res.obligs s) :
    Steps signImage s 1 1 (b3440 s) :=
  symRun_sound b3440Sym b3440At s p valid

def b3444Words : List (BitVec 32) := [0xf2ca2503#32]
theorem b3444At : CodeAt signImage 0x3444#64 b3444Words :=
  Code.codeAt 2321 b3444Words (by decide) (by decide +kernel)
def b3444 (s : MachineState) := (s.setReg .x10 (LoadKind.read s (s.getReg .x20+signExtend12 3884#12) .w)).setPC (s.pc+4)
theorem b3444_steps (s : MachineState) (p : s.pc=0x3444#64) (valid : accessValid (s.getReg .x20+signExtend12 3884#12) 4=true) :
    Steps signImage s 1 1 (b3444 s) := by
  have hf : fetch signImage s=some (.base (.LW .x10 .x20 3884#12)) := (CodeAt.fetch b3444At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LW .x10 .x20 3884#12))=some (.load .w .x10 .x20 (signExtend12 3884#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b3448Words : List (BitVec 32) := [0x41ee85bb#32,0x03158613#32,0x02061613#32,0x00b5553b#32,0x00154513#32,0x02051513#32,0x02055513#32,0x02e50533#32,0x01050533#32]
theorem b3448At : CodeAt signImage 0x3448#64 b3448Words :=
  Code.codeAt 2322 b3448Words (by decide) (by decide +kernel)
shrincs_block b3448Sym := symRun {noAlias:=true} b3448Words 0x3448#64 10
abbrev b3448 (s : MachineState) := b3448Sym.res.toState s
theorem b3448_steps (s : MachineState) (p : s.pc=0x3448#64) (valid : b3448Sym.res.obligs s) :
    Steps signImage s 9 12 (b3448 s) :=
  symRun_sound b3448Sym b3448At s p valid

def b346cWords : List (BitVec 32) := [0x01053583#32]
theorem b346cAt : CodeAt signImage 0x346c#64 b346cWords :=
  Code.codeAt 2331 b346cWords (by decide) (by decide +kernel)
shrincs_block b346cSym := symRun {noAlias:=true} b346cWords 0x346c#64 2
abbrev b346c (s : MachineState) := b346cSym.res.toState s
theorem b346c_steps (s : MachineState) (p : s.pc=0x346c#64) (valid : b346cSym.res.obligs s) :
    Steps signImage s 1 1 (b346c s) :=
  symRun_sound b346cSym b346cAt s p valid

def b3470Words : List (BitVec 32) := [0x02065613#32,0x02e60633#32,0x00f60633#32]
theorem b3470At : CodeAt signImage 0x3470#64 b3470Words :=
  Code.codeAt 2332 b3470Words (by decide) (by decide +kernel)
shrincs_block b3470Sym := symRun {noAlias:=true} b3470Words 0x3470#64 4
abbrev b3470 (s : MachineState) := b3470Sym.res.toState s
theorem b3470_steps (s : MachineState) (p : s.pc=0x3470#64) (valid : b3470Sym.res.obligs s) :
    Steps signImage s 3 6 (b3470 s) :=
  symRun_sound b3470Sym b3470At s p valid

def b347cWords : List (BitVec 32) := [0x00b63823#32,0x00853583#32,0x00b63423#32,0x00053503#32,0x00000f93#32,0xffff0f13#32,0x00a63023#32,0x008f1413#32,0x01440413#32,0x00c0006f#32]
theorem b347cAt : CodeAt signImage 0x347c#64 b347cWords :=
  Code.codeAt 2335 b347cWords (by decide) (by decide +kernel)
shrincs_block b347cSym := symRun {noAlias:=true} b347cWords 0x347c#64 11
abbrev b347c (s : MachineState) := b347cSym.res.toState s
theorem b347c_steps (s : MachineState) (p : s.pc=0x347c#64) (valid : b347cSym.res.obligs s) :
    Steps signImage s 10 10 (b347c s) :=
  symRun_sound b347cSym b347cAt s p valid
#print axioms b3410_steps
end ShrincsGolfCandidate.Caps2833.Forest.SignerTop.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.SignerTop.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b34a4Words : List (BitVec 32) := [0x001f8f9b#32,0x120f9263#32]
theorem b34a4At : CodeAt signImage 0x34a4#64 b34a4Words :=
  Code.codeAt 2345 b34a4Words (by decide) (by decide +kernel)
shrincs_block b34a4Sym := symRun {noAlias:=true} b34a4Words 0x34a4#64 3
abbrev b34a4 (s : MachineState) := b34a4Sym.res.toState s
theorem b34a4_steps (s : MachineState) (p : s.pc=0x34a4#64) (valid : b34a4Sym.res.obligs s) :
    Steps signImage s 2 2 (b34a4 s) :=
  symRun_sound b34a4Sym b34a4At s p valid

def b34acWords : List (BitVec 32) := [0x020f9493#32,0x0144d513#32,0x00a40933#32,0x001f9513#32,0x02051593#32,0x0205d593#32,0x02e585b3#32,0x010585b3#32,0x00150513#32,0x02051513#32,0x02055513#32,0x02e50533#32,0x010502b3#32]
theorem b34acAt : CodeAt signImage 0x34ac#64 b34acWords :=
  Code.codeAt 2347 b34acWords (by decide) (by decide +kernel)
shrincs_block b34acSym := symRun {noAlias:=true} b34acWords 0x34ac#64 14
abbrev b34ac (s : MachineState) := b34acSym.res.toState s
theorem b34ac_steps (s : MachineState) (p : s.pc=0x34ac#64) (valid : b34acSym.res.obligs s) :
    Steps signImage s 13 19 (b34ac s) :=
  symRun_sound b34acSym b34acAt s p valid

def b34e0Words : List (BitVec 32) := [0x0005ba83#32,0x0085b503#32,0x0105b603#32,0x0002bb03#32,0x0082b583#32,0x0102b283#32]
theorem b34e0At : CodeAt signImage 0x34e0#64 b34e0Words :=
  Code.codeAt 2360 b34e0Words (by decide) (by decide +kernel)
shrincs_block b34e0Sym := symRun {noAlias:=true} b34e0Words 0x34e0#64 7
abbrev b34e0 (s : MachineState) := b34e0Sym.res.toState s
theorem b34e0_steps (s : MachineState) (p : s.pc=0x34e0#64) (valid : b34e0Sym.res.obligs s) :
    Steps signImage s 6 6 (b34e0 s) :=
  symRun_sound b34e0Sym b34e0At s p valid

def b34f8Words : List (BitVec 32) := [0x0b213c23#32]
theorem b34f8At : CodeAt signImage 0x34f8#64 b34f8Words :=
  Code.codeAt 2366 b34f8Words (by decide) (by decide +kernel)
shrincs_block b34f8Sym := symRun {noAlias:=true} b34f8Words 0x34f8#64 2
abbrev b34f8 (s : MachineState) := b34f8Sym.res.toState s
theorem b34f8_steps (s : MachineState) (p : s.pc=0x34f8#64) (valid : b34f8Sym.res.obligs s) :
    Steps signImage s 1 1 (b34f8 s) :=
  symRun_sound b34f8Sym b34f8At s p valid

def b34fcWords : List (BitVec 32) := [0x000a3903#32]
theorem b34fcAt : CodeAt signImage 0x34fc#64 b34fcWords :=
  Code.codeAt 2367 b34fcWords (by decide) (by decide +kernel)
shrincs_block b34fcSym := symRun {noAlias:=true} b34fcWords 0x34fc#64 2
abbrev b34fc (s : MachineState) := b34fcSym.res.toState s
theorem b34fc_steps (s : MachineState) (p : s.pc=0x34fc#64) (valid : b34fcSym.res.obligs s) :
    Steps signImage s 1 1 (b34fc s) :=
  symRun_sound b34fcSym b34fcAt s p valid

def b3500Words : List (BitVec 32) := [0x0d213023#32,0x0d513423#32,0x0ca13823#32,0x0d613c23#32,0x0eb13023#32,0x0ec13423#32,0x0e513823#32,0x03de0263#32]
theorem b3500At : CodeAt signImage 0x3500#64 b3500Words :=
  Code.codeAt 2368 b3500Words (by decide) (by decide +kernel)
shrincs_block b3500Sym := symRun {noAlias:=true} b3500Words 0x3500#64 9
abbrev b3500 (s : MachineState) := b3500Sym.res.toState s
theorem b3500_steps (s : MachineState) (p : s.pc=0x3500#64) (valid : b3500Sym.res.obligs s) :
    Steps signImage s 8 8 (b3500 s) :=
  symRun_sound b3500Sym b3500At s p valid

def b3520Words : List (BitVec 32) := [0x03d61613#32,0x00a66533#32,0x0ca13823#32,0x03d29293#32,0x00b2e533#32,0x0ea13023#32,0x0e013423#32,0x0e013823#32]
theorem b3520At : CodeAt signImage 0x3520#64 b3520Words :=
  Code.codeAt 2376 b3520Words (by decide) (by decide +kernel)
shrincs_block b3520Sym := symRun {noAlias:=true} b3520Words 0x3520#64 9
abbrev b3520 (s : MachineState) := b3520Sym.res.toState s
theorem b3520_steps (s : MachineState) (p : s.pc=0x3520#64) (valid : b3520Sym.res.obligs s) :
    Steps signImage s 8 8 (b3520 s) :=
  symRun_sound b3520Sym b3520At s p valid

def b3540Words : List (BitVec 32) := [0x0b810513#32,0x04000593#32,0x02010613#32,0x00000293#32]
theorem b3540At : CodeAt signImage 0x3540#64 b3540Words :=
  Code.codeAt 2384 b3540Words (by decide) (by decide +kernel)
shrincs_block b3540Sym := symRun {noAlias:=true} b3540Words 0x3540#64 5
abbrev b3540 (s : MachineState) := b3540Sym.res.toState s
theorem b3540_steps (s : MachineState) (p : s.pc=0x3540#64) (valid : b3540Sym.res.obligs s) :
    Steps signImage s 4 4 (b3540 s) :=
  symRun_sound b3540Sym b3540At s p valid

def b3550Words : List (BitVec 32) := [0x00000073#32]
theorem b3550At : CodeAt signImage 0x3550#64 b3550Words :=
  Code.codeAt 2388 b3550Words (by decide) (by decide +kernel)
theorem b3550_fetch (s : MachineState) (p : s.pc=0x3550#64) :
    fetch signImage s=some (.base .ECALL) := (CodeAt.fetch b3550At s p).trans rfl
#print axioms b34a4_steps
end ShrincsGolfCandidate.Caps2833.Forest.SignerTop.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.SignerTop.Block
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b3554Words : List (BitVec 32) := [0x02013503#32,0x02813583#32,0x03013603#32,0x03813283#32,0x00a13c23#32,0x00b13823#32,0x00c13423#32,0x00513023#32,0xf20f08e3#32]
theorem b3554At : CodeAt signImage 0x3554#64 b3554Words :=
  Code.codeAt 2389 b3554Words (by decide) (by decide +kernel)
shrincs_block b3554Sym := symRun {noAlias:=true} b3554Words 0x3554#64 10
abbrev b3554 (s : MachineState) := b3554Sym.res.toState s
theorem b3554_steps (s : MachineState) (p : s.pc=0x3554#64) (valid : b3554Sym.res.obligs s) :
    Steps signImage s 9 9 (b3554 s) :=
  symRun_sound b3554Sym b3554At s p valid

def b3578Words : List (BitVec 32) := [0x0204d493#32,0x02e484b3#32,0x010484b3#32]
theorem b3578At : CodeAt signImage 0x3578#64 b3578Words :=
  Code.codeAt 2398 b3578Words (by decide) (by decide +kernel)
shrincs_block b3578Sym := symRun {noAlias:=true} b3578Words 0x3578#64 4
abbrev b3578 (s : MachineState) := b3578Sym.res.toState s
theorem b3578_steps (s : MachineState) (p : s.pc=0x3578#64) (valid : b3578Sym.res.obligs s) :
    Steps signImage s 3 6 (b3578 s) :=
  symRun_sound b3578Sym b3578At s p valid

def b3584Words : List (BitVec 32) := [0x03167633#32,0x0312f2b3#32,0x026282b3#32,0x00c28633#32,0x03167633#32,0x01059593#32,0x0105d593#32,0x03361293#32,0x0032d293#32,0x00b2e5b3#32,0x00d65613#32]
theorem b3584At : CodeAt signImage 0x3584#64 b3584Words :=
  Code.codeAt 2401 b3584Words (by decide) (by decide +kernel)
shrincs_block b3584Sym := symRun {noAlias:=true} b3584Words 0x3584#64 12
abbrev b3584 (s : MachineState) := b3584Sym.res.toState s
theorem b3584_steps (s : MachineState) (p : s.pc=0x3584#64) (valid : b3584Sym.res.obligs s) :
    Steps signImage s 11 23 (b3584 s) :=
  symRun_sound b3584Sym b3584At s p valid

def b35b0Words : List (BitVec 32) := [0x00a4b023#32,0x00b4b423#32,0x001f8f93#32,0x01efd53b#32,0x00c4b823#32,0xee0504e3#32]
theorem b35b0At : CodeAt signImage 0x35b0#64 b35b0Words :=
  Code.codeAt 2412 b35b0Words (by decide) (by decide +kernel)
shrincs_block b35b0Sym := symRun {noAlias:=true} b35b0Words 0x35b0#64 7
abbrev b35b0 (s : MachineState) := b35b0Sym.res.toState s
theorem b35b0_steps (s : MachineState) (p : s.pc=0x35b0#64) (valid : b35b0Sym.res.obligs s) :
    Steps signImage s 6 6 (b35b0 s) :=
  symRun_sound b35b0Sym b35b0At s p valid

def b35c8Words : List (BitVec 32) := [0xe7c3cae3#32]
theorem b35c8At : CodeAt signImage 0x35c8#64 b35c8Words :=
  Code.codeAt 2418 b35c8Words (by decide) (by decide +kernel)
shrincs_block b35c8Sym := symRun {noAlias:=true} b35c8Words 0x35c8#64 2
abbrev b35c8 (s : MachineState) := b35c8Sym.res.toState s
theorem b35c8_steps (s : MachineState) (p : s.pc=0x35c8#64) (valid : b35c8Sym.res.obligs s) :
    Steps signImage s 1 1 (b35c8 s) :=
  symRun_sound b35c8Sym b35c8At s p valid

def b35ccWords : List (BitVec 32) := [0x01813503#32,0xfea9b023#32,0x01013503#32,0xfea9b423#32,0x00813503#32,0xfea9b823#32,0x00013583#32,0x00000513#32,0xfeb9bc23#32]
theorem b35ccAt : CodeAt signImage 0x35cc#64 b35ccWords :=
  Code.codeAt 2419 b35ccWords (by decide) (by decide +kernel)
shrincs_block b35ccSym := symRun {noAlias:=true} b35ccWords 0x35cc#64 10
abbrev b35cc (s : MachineState) := b35ccSym.res.toState s
theorem b35cc_steps (s : MachineState) (p : s.pc=0x35cc#64) (valid : b35ccSym.res.obligs s) :
    Steps signImage s 9 9 (b35cc s) :=
  symRun_sound b35ccSym b35ccAt s p valid
#print axioms b3554_steps
end ShrincsGolfCandidate.Caps2833.Forest.SignerTop.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.SignerTop.Joined
open ShrincsGolfCandidate.Caps2833.Signer
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b34f8Words : List (BitVec 32) := [0x0b213c23#32,0x000a3903#32,0x0d213023#32,0x0d513423#32,0x0ca13823#32,0x0d613c23#32,0x0eb13023#32,0x0ec13423#32,0x0e513823#32,0x03de0263#32]
theorem b34f8At : CodeAt signImage 0x34f8#64 b34f8Words :=
  Code.codeAt 2366 b34f8Words (by decide) (by decide +kernel)
shrincs_block b34f8Sym := symRun {noAlias:=true} b34f8Words 0x34f8#64 11
abbrev b34f8 (s : MachineState) := b34f8Sym.res.toState s
theorem b34f8_steps (s : MachineState) (p : s.pc=0x34f8#64) (valid : b34f8Sym.res.obligs s) :
    Steps signImage s 10 10 (b34f8 s) :=
  symRun_sound b34f8Sym b34f8At s p valid

def b346cWords : List (BitVec 32) := [0x01053583#32,0x02065613#32,0x02e60633#32,0x00f60633#32,0x00b63823#32,0x00853583#32,0x00b63423#32,0x00053503#32,0x00000f93#32,0xffff0f13#32,0x00a63023#32,0x008f1413#32,0x01440413#32,0x00c0006f#32]
theorem b346cAt : CodeAt signImage 0x346c#64 b346cWords :=
  Code.codeAt 2331 b346cWords (by decide) (by decide +kernel)
shrincs_block b346cSym := symRun {noAlias:=true} b346cWords 0x346c#64 15
abbrev b346c (s : MachineState) := b346cSym.res.toState s
theorem b346c_steps (s : MachineState) (p : s.pc=0x346c#64) (valid : b346cSym.res.obligs s) :
    Steps signImage s 14 17 (b346c s) :=
  symRun_sound b346cSym b346cAt s p valid

def b3578Words : List (BitVec 32) := [0x0204d493#32,0x02e484b3#32,0x010484b3#32,0x03167633#32,0x0312f2b3#32,0x026282b3#32,0x00c28633#32,0x03167633#32,0x01059593#32,0x0105d593#32,0x03361293#32,0x0032d293#32,0x00b2e5b3#32,0x00d65613#32]
theorem b3578At : CodeAt signImage 0x3578#64 b3578Words :=
  Code.codeAt 2398 b3578Words (by decide) (by decide +kernel)
shrincs_block b3578Sym := symRun {noAlias:=true} b3578Words 0x3578#64 15
abbrev b3578 (s : MachineState) := b3578Sym.res.toState s
theorem b3578_steps (s : MachineState) (p : s.pc=0x3578#64) (valid : b3578Sym.res.obligs s) :
    Steps signImage s 14 29 (b3578 s) :=
  symRun_sound b3578Sym b3578At s p valid
#print axioms b34f8_steps
end ShrincsGolfCandidate.Caps2833.Forest.SignerTop.Joined
end
