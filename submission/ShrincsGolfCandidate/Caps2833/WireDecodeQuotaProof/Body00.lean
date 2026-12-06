import ShrincsGolfCandidate.Caps2833.Verify.Code
import ShrincsGolfCandidate.F5_2871.Machine.RvTactic

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WireDecodeQuotaProof.Block
open ShrincsGolfCandidate.Caps2833.Verify
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b2388Words : List (BitVec 32) := [0x00000293#32,0x00813503#32,0x02051513#32,0x02055513#32,0x06000313#32]
theorem b2388At : CodeAt verifyImage 0x2388#64 b2388Words :=
  Code.codeAt 1250 b2388Words (by decide) (by decide +kernel)
shrincs_block b2388Sym := symRun {noAlias:=true} b2388Words 0x2388#64 6
abbrev b2388 (s : MachineState) := b2388Sym.res.toState s
theorem b2388_steps (s : MachineState) (p : s.pc=0x2388#64) (valid : b2388Sym.res.obligs s) :
    Steps verifyImage s 5 5 (b2388 s) :=
  symRun_sound b2388Sym b2388At s p valid

def b239cWords : List (BitVec 32) := [0x000057b7#32,0xb8078393#32,0x00651e13#32,0x00ffb797#32,0x2e078793#32,0x01c78e33#32,0x001c17b7#32,0x02078e9b#32]
theorem b239cAt : CodeAt verifyImage 0x239c#64 b239cWords :=
  Code.codeAt 1255 b239cWords (by decide) (by decide +kernel)
shrincs_block b239cSym := symRun {noAlias:=true} b239cWords 0x239c#64 9
abbrev b239c (s : MachineState) := b239cSym.res.toState s
theorem b239c_steps (s : MachineState) (p : s.pc=0x239c#64) (valid : b239cSym.res.obligs s) :
    Steps verifyImage s 8 8 (b239c s) :=
  symRun_sound b239cSym b239cAt s p valid

def b23bcWords : List (BitVec 32) := [0x00400f13#32,0x00451893#32,0x00ffa517#32,0x0f050f93#32,0x011f8fb3#32,0x02810413#32,0x16200493#32]
theorem b23bcAt : CodeAt verifyImage 0x23bc#64 b23bcWords :=
  Code.codeAt 1263 b23bcWords (by decide) (by decide +kernel)
shrincs_block b23bcSym := symRun {noAlias:=true} b23bcWords 0x23bc#64 8
abbrev b23bc (s : MachineState) := b23bcSym.res.toState s
theorem b23bc_steps (s : MachineState) (p : s.pc=0x23bc#64) (valid : b23bcSym.res.obligs s) :
    Steps verifyImage s 7 7 (b23bc s) :=
  symRun_sound b23bcSym b23bcAt s p valid

def b23d8Words : List (BitVec 32) := [0x00080a13#32,0x0180006f#32]
theorem b23d8At : CodeAt verifyImage 0x23d8#64 b23d8Words :=
  Code.codeAt 1270 b23d8Words (by decide) (by decide +kernel)
shrincs_block b23d8Sym := symRun {noAlias:=true} b23d8Words 0x23d8#64 3
abbrev b23d8 (s : MachineState) := b23d8Sym.res.toState s
theorem b23d8_steps (s : MachineState) (p : s.pc=0x23d8#64) (valid : b23d8Sym.res.obligs s) :
    Steps verifyImage s 2 2 (b23d8 s) :=
  symRun_sound b23d8Sym b23d8At s p valid

def b23e0Words : List (BitVec 32) := [0x01d989b3#32,0x0129b023#32,0x00128293#32,0x00a9b423#32,0x13e28663#32]
theorem b23e0At : CodeAt verifyImage 0x23e0#64 b23e0Words :=
  Code.codeAt 1272 b23e0Words (by decide) (by decide +kernel)
shrincs_block b23e0Sym := symRun {noAlias:=true} b23e0Words 0x23e0#64 6
abbrev b23e0 (s : MachineState) := b23e0Sym.res.toState s
theorem b23e0_steps (s : MachineState) (p : s.pc=0x23e0#64) (valid : b23e0Sym.res.obligs s) :
    Steps verifyImage s 5 5 (b23e0 s) :=
  symRun_sound b23e0Sym b23e0At s p valid

def b23f4Words : List (BitVec 32) := [0x02628533#32,0x02013783#32,0x00f507b3#32,0x0067da9b#32,0x003a9793#32,0x0507b783#32]
theorem b23f4At : CodeAt verifyImage 0x23f4#64 b23f4Words :=
  Code.codeAt 1277 b23f4Words (by decide) (by decide +kernel)
shrincs_block b23f4Sym := symRun {noAlias:=true} b23f4Words 0x23f4#64 7
abbrev b23f4 (s : MachineState) := b23f4Sym.res.toState s
theorem b23f4_steps (s : MachineState) (p : s.pc=0x23f4#64) (valid : b23f4Sym.res.obligs s) :
    Steps verifyImage s 6 9 (b23f4 s) :=
  symRun_sound b23f4Sym b23f4At s p valid

def b240cWords : List (BitVec 32) := [0x02057993#32,0x00a7d933#32,0x02098463#32]
theorem b240cAt : CodeAt verifyImage 0x240c#64 b240cWords :=
  Code.codeAt 1283 b240cWords (by decide) (by decide +kernel)
shrincs_block b240cSym := symRun {noAlias:=true} b240cWords 0x240c#64 4
abbrev b240c (s : MachineState) := b240cSym.res.toState s
theorem b240c_steps (s : MachineState) (p : s.pc=0x240c#64) (valid : b240cSym.res.obligs s) :
    Steps verifyImage s 3 3 (b240c s) :=
  symRun_sound b240cSym b240cAt s p valid

def b2418Words : List (BitVec 32) := [0x001a8a93#32,0x009a9663#32]
theorem b2418At : CodeAt verifyImage 0x2418#64 b2418Words :=
  Code.codeAt 1286 b2418Words (by decide) (by decide +kernel)
shrincs_block b2418Sym := symRun {noAlias:=true} b2418Words 0x2418#64 3
abbrev b2418 (s : MachineState) := b2418Sym.res.toState s
theorem b2418_steps (s : MachineState) (p : s.pc=0x2418#64) (valid : b2418Sym.res.obligs s) :
    Steps verifyImage s 2 2 (b2418 s) :=
  symRun_sound b2418Sym b2418At s p valid

def b2420Words : List (BitVec 32) := [0x00074a83#32]
theorem b2420At : CodeAt verifyImage 0x2420#64 b2420Words :=
  Code.codeAt 1288 b2420Words (by decide) (by decide +kernel)
def b2420 (s : MachineState) := (s.setReg .x21 (LoadKind.read s (s.getReg .x14+signExtend12 0#12) .bu)).setPC (s.pc+4)
theorem b2420_steps (s : MachineState) (p : s.pc=0x2420#64) (valid : accessValid (s.getReg .x14+signExtend12 0#12) 1=true) :
    Steps verifyImage s 1 1 (b2420 s) := by
  have hf : fetch verifyImage s=some (.base (.LBU .x21 .x14 0#12)) := (CodeAt.fetch b2420At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LBU .x21 .x14 0#12))=some (.load .bu .x21 .x14 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2424Words : List (BitVec 32) := [0x00c0006f#32]
theorem b2424At : CodeAt verifyImage 0x2424#64 b2424Words :=
  Code.codeAt 1289 b2424Words (by decide) (by decide +kernel)
shrincs_block b2424Sym := symRun {noAlias:=true} b2424Words 0x2424#64 2
abbrev b2424 (s : MachineState) := b2424Sym.res.toState s
theorem b2424_steps (s : MachineState) (p : s.pc=0x2424#64) (valid : b2424Sym.res.obligs s) :
    Steps verifyImage s 1 1 (b2424 s) :=
  symRun_sound b2424Sym b2424At s p valid
#print axioms b2388_steps
end ShrincsGolfCandidate.Caps2833.WireDecodeQuotaProof.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDecodeQuotaProof.Block
open ShrincsGolfCandidate.Caps2833.Verify
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b2428Words : List (BitVec 32) := [0x003a9a93#32,0x050aba83#32]
theorem b2428At : CodeAt verifyImage 0x2428#64 b2428Words :=
  Code.codeAt 1290 b2428Words (by decide) (by decide +kernel)
shrincs_block b2428Sym := symRun {noAlias:=true} b2428Words 0x2428#64 3
abbrev b2428 (s : MachineState) := b2428Sym.res.toState s
theorem b2428_steps (s : MachineState) (p : s.pc=0x2428#64) (valid : b2428Sym.res.obligs s) :
    Steps verifyImage s 2 2 (b2428 s) :=
  symRun_sound b2428Sym b2428At s p valid

def b2430Words : List (BitVec 32) := [0x413007bb#32,0x00fa97b3#32,0x01278933#32]
theorem b2430At : CodeAt verifyImage 0x2430#64 b2430Words :=
  Code.codeAt 1292 b2430Words (by decide) (by decide +kernel)
shrincs_block b2430Sym := symRun {noAlias:=true} b2430Words 0x2430#64 4
abbrev b2430 (s : MachineState) := b2430Sym.res.toState s
theorem b2430_steps (s : MachineState) (p : s.pc=0x2430#64) (valid : b2430Sym.res.obligs s) :
    Steps verifyImage s 3 3 (b2430 s) :=
  symRun_sound b2430Sym b2430At s p valid

def b243cWords : List (BitVec 32) := [0x00750533#32,0x0065551b#32,0x00351513#32,0x05053a83#32]
theorem b243cAt : CodeAt verifyImage 0x243c#64 b243cWords :=
  Code.codeAt 1295 b243cWords (by decide) (by decide +kernel)
shrincs_block b243cSym := symRun {noAlias:=true} b243cWords 0x243c#64 5
abbrev b243c (s : MachineState) := b243cSym.res.toState s
theorem b243c_steps (s : MachineState) (p : s.pc=0x243c#64) (valid : b243cSym.res.obligs s) :
    Steps verifyImage s 4 4 (b243c s) :=
  symRun_sound b243cSym b243cAt s p valid

def b244cWords : List (BitVec 32) := [0x000a051b#32,0x08050863#32]
theorem b244cAt : CodeAt verifyImage 0x244c#64 b244cWords :=
  Code.codeAt 1299 b244cWords (by decide) (by decide +kernel)
shrincs_block b244cSym := symRun {noAlias:=true} b244cWords 0x244c#64 3
abbrev b244c (s : MachineState) := b244cSym.res.toState s
theorem b244c_steps (s : MachineState) (p : s.pc=0x244c#64) (valid : b244cSym.res.obligs s) :
    Steps verifyImage s 2 2 (b244c s) :=
  symRun_sound b244cSym b244cAt s p valid

def b2454Words : List (BitVec 32) := [0x00229513#32,0x00af8533#32]
theorem b2454At : CodeAt verifyImage 0x2454#64 b2454Words :=
  Code.codeAt 1301 b2454Words (by decide) (by decide +kernel)
shrincs_block b2454Sym := symRun {noAlias:=true} b2454Words 0x2454#64 3
abbrev b2454 (s : MachineState) := b2454Sym.res.toState s
theorem b2454_steps (s : MachineState) (p : s.pc=0x2454#64) (valid : b2454Sym.res.obligs s) :
    Steps verifyImage s 2 2 (b2454 s) :=
  symRun_sound b2454Sym b2454At s p valid

def b245cWords : List (BitVec 32) := [0x00056803#32]
theorem b245cAt : CodeAt verifyImage 0x245c#64 b245cWords :=
  Code.codeAt 1303 b245cWords (by decide) (by decide +kernel)
def b245c (s : MachineState) := (s.setReg .x16 (LoadKind.read s (s.getReg .x10+signExtend12 0#12) .wu)).setPC (s.pc+4)
theorem b245c_steps (s : MachineState) (p : s.pc=0x245c#64) (valid : accessValid (s.getReg .x10+signExtend12 0#12) 4=true) :
    Steps verifyImage s 1 1 (b245c s) := by
  have hf : fetch verifyImage s=some (.base (.LWU .x16 .x10 0#12)) := (CodeAt.fetch b245cAt s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x16 .x10 0#12))=some (.load .wu .x16 .x10 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2460Words : List (BitVec 32) := [0x00000513#32]
theorem b2460At : CodeAt verifyImage 0x2460#64 b2460Words :=
  Code.codeAt 1304 b2460Words (by decide) (by decide +kernel)
shrincs_block b2460Sym := symRun {noAlias:=true} b2460Words 0x2460#64 2
abbrev b2460 (s : MachineState) := b2460Sym.res.toState s
theorem b2460_steps (s : MachineState) (p : s.pc=0x2460#64) (valid : b2460Sym.res.obligs s) :
    Steps verifyImage s 1 1 (b2460 s) :=
  symRun_sound b2460Sym b2460At s p valid

def b2464Words : List (BitVec 32) := [0x020a1a13#32,0x01ea5a13#32]
theorem b2464At : CodeAt verifyImage 0x2464#64 b2464Words :=
  Code.codeAt 1305 b2464Words (by decide) (by decide +kernel)
shrincs_block b2464Sym := symRun {noAlias:=true} b2464Words 0x2464#64 3
abbrev b2464 (s : MachineState) := b2464Sym.res.toState s
theorem b2464_steps (s : MachineState) (p : s.pc=0x2464#64) (valid : b2464Sym.res.obligs s) :
    Steps verifyImage s 2 2 (b2464 s) :=
  symRun_sound b2464Sym b2464At s p valid

def b24e0Words : List (BitVec 32) := [0x00000a13#32]
theorem b24e0At : CodeAt verifyImage 0x24e0#64 b24e0Words :=
  Code.codeAt 1336 b24e0Words (by decide) (by decide +kernel)
shrincs_block b24e0Sym := symRun {noAlias:=true} b24e0Words 0x24e0#64 2
abbrev b24e0 (s : MachineState) := b24e0Sym.res.toState s
theorem b24e0_steps (s : MachineState) (p : s.pc=0x24e0#64) (valid : b24e0Sym.res.obligs s) :
    Steps verifyImage s 1 1 (b24e0 s) :=
  symRun_sound b24e0Sym b24e0At s p valid

def b24e4Words : List (BitVec 32) := [0x013ad7b3#32,0x00429993#32,0x013e0ab3#32,0x008abb03#32]
theorem b24e4At : CodeAt verifyImage 0x24e4#64 b24e4Words :=
  Code.codeAt 1337 b24e4Words (by decide) (by decide +kernel)
shrincs_block b24e4Sym := symRun {noAlias:=true} b24e4Words 0x24e4#64 5
abbrev b24e4 (s : MachineState) := b24e4Sym.res.toState s
theorem b24e4_steps (s : MachineState) (p : s.pc=0x24e4#64) (valid : b24e4Sym.res.obligs s) :
    Steps verifyImage s 4 4 (b24e4 s) :=
  symRun_sound b24e4Sym b24e4At s p valid
#print axioms b2428_steps
end ShrincsGolfCandidate.Caps2833.WireDecodeQuotaProof.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDecodeQuotaProof.Block
open ShrincsGolfCandidate.Caps2833.Verify
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b24f4Words : List (BitVec 32) := [0x00d7f7b3#32,0x02051513#32,0x00f56533#32,0xd8ab66e3#32]
theorem b24f4At : CodeAt verifyImage 0x24f4#64 b24f4Words :=
  Code.codeAt 1341 b24f4Words (by decide) (by decide +kernel)
shrincs_block b24f4Sym := symRun {noAlias:=true} b24f4Words 0x24f4#64 5
abbrev b24f4 (s : MachineState) := b24f4Sym.res.toState s
theorem b24f4_steps (s : MachineState) (p : s.pc=0x24f4#64) (valid : b24f4Sym.res.obligs s) :
    Steps verifyImage s 4 4 (b24f4 s) :=
  symRun_sound b24f4Sym b24f4At s p valid

def b2504Words : List (BitVec 32) := [0xed651ee3#32]
theorem b2504At : CodeAt verifyImage 0x2504#64 b2504Words :=
  Code.codeAt 1345 b2504Words (by decide) (by decide +kernel)
shrincs_block b2504Sym := symRun {noAlias:=true} b2504Words 0x2504#64 2
abbrev b2504 (s : MachineState) := b2504Sym.res.toState s
theorem b2504_steps (s : MachineState) (p : s.pc=0x2504#64) (valid : b2504Sym.res.obligs s) :
    Steps verifyImage s 1 1 (b2504 s) :=
  symRun_sound b2504Sym b2504At s p valid

def b2508Words : List (BitVec 32) := [0x000ab783#32,0xecf96ae3#32]
theorem b2508At : CodeAt verifyImage 0x2508#64 b2508Words :=
  Code.codeAt 1346 b2508Words (by decide) (by decide +kernel)
shrincs_block b2508Sym := symRun {noAlias:=true} b2508Words 0x2508#64 3
abbrev b2508 (s : MachineState) := b2508Sym.res.toState s
theorem b2508_steps (s : MachineState) (p : s.pc=0x2508#64) (valid : b2508Sym.res.obligs s) :
    Steps verifyImage s 2 2 (b2508 s) :=
  symRun_sound b2508Sym b2508At s p valid

def b2510Words : List (BitVec 32) := [0xd7dff06f#32]
theorem b2510At : CodeAt verifyImage 0x2510#64 b2510Words :=
  Code.codeAt 1348 b2510Words (by decide) (by decide +kernel)
shrincs_block b2510Sym := symRun {noAlias:=true} b2510Words 0x2510#64 2
abbrev b2510 (s : MachineState) := b2510Sym.res.toState s
theorem b2510_steps (s : MachineState) (p : s.pc=0x2510#64) (valid : b2510Sym.res.obligs s) :
    Steps verifyImage s 1 1 (b2510 s) :=
  symRun_sound b2510Sym b2510At s p valid

def b2514Words : List (BitVec 32) := [0x00000813#32,0xfcdff06f#32]
theorem b2514At : CodeAt verifyImage 0x2514#64 b2514Words :=
  Code.codeAt 1349 b2514Words (by decide) (by decide +kernel)
shrincs_block b2514Sym := symRun {noAlias:=true} b2514Words 0x2514#64 3
abbrev b2514 (s : MachineState) := b2514Sym.res.toState s
theorem b2514_steps (s : MachineState) (p : s.pc=0x2514#64) (valid : b2514Sym.res.obligs s) :
    Steps verifyImage s 2 2 (b2514 s) :=
  symRun_sound b2514Sym b2514At s p valid

def b251cWords : List (BitVec 32) := [0x00000713#32,0x08810793#32,0x00400293#32,0x00ffa517#32,0xfec50693#32,0x011686b3#32,0x02810893#32]
theorem b251cAt : CodeAt verifyImage 0x251c#64 b251cWords :=
  Code.codeAt 1351 b251cWords (by decide) (by decide +kernel)
shrincs_block b251cSym := symRun {noAlias:=true} b251cWords 0x251c#64 8
abbrev b251c (s : MachineState) := b251cSym.res.toState s
theorem b251c_steps (s : MachineState) (p : s.pc=0x251c#64) (valid : b251cSym.res.obligs s) :
    Steps verifyImage s 7 7 (b251c s) :=
  symRun_sound b251cSym b251cAt s p valid

def b2538Words : List (BitVec 32) := [0x00080393#32,0x01c0006f#32]
theorem b2538At : CodeAt verifyImage 0x2538#64 b2538Words :=
  Code.codeAt 1358 b2538Words (by decide) (by decide +kernel)
shrincs_block b2538Sym := symRun {noAlias:=true} b2538Words 0x2538#64 3
abbrev b2538 (s : MachineState) := b2538Sym.res.toState s
theorem b2538_steps (s : MachineState) (p : s.pc=0x2538#64) (valid : b2538Sym.res.obligs s) :
    Steps verifyImage s 2 2 (b2538 s) :=
  symRun_sound b2538Sym b2538At s p valid

def b2540Words : List (BitVec 32) := [0x00000813#32]
theorem b2540At : CodeAt verifyImage 0x2540#64 b2540Words :=
  Code.codeAt 1360 b2540Words (by decide) (by decide +kernel)
shrincs_block b2540Sym := symRun {noAlias:=true} b2540Words 0x2540#64 2
abbrev b2540 (s : MachineState) := b2540Sym.res.toState s
theorem b2540_steps (s : MachineState) (p : s.pc=0x2540#64) (valid : b2540Sym.res.obligs s) :
    Steps verifyImage s 1 1 (b2540 s) :=
  symRun_sound b2540Sym b2540At s p valid

def b2544Words : List (BitVec 32) := [0x00000393#32,0x00678333#32,0x00170713#32]
theorem b2544At : CodeAt verifyImage 0x2544#64 b2544Words :=
  Code.codeAt 1361 b2544Words (by decide) (by decide +kernel)
shrincs_block b2544Sym := symRun {noAlias:=true} b2544Words 0x2544#64 4
abbrev b2544 (s : MachineState) := b2544Sym.res.toState s
theorem b2544_steps (s : MachineState) (p : s.pc=0x2544#64) (valid : b2544Sym.res.obligs s) :
    Steps verifyImage s 3 3 (b2544 s) :=
  symRun_sound b2544Sym b2544At s p valid

def b2550Words : List (BitVec 32) := [0x00a32023#32]
theorem b2550At : CodeAt verifyImage 0x2550#64 b2550Words :=
  Code.codeAt 1364 b2550Words (by decide) (by decide +kernel)
def b2550 (s : MachineState) := (StoreKind.write s (s.getReg .x6+signExtend12 0#12) (s.getReg .x10) .w).setPC (s.pc+4)
theorem b2550_steps (s : MachineState) (p : s.pc=0x2550#64) (valid : accessValid (s.getReg .x6+signExtend12 0#12) 4=true) :
    Steps verifyImage s 1 1 (b2550 s) := by
  have hf : fetch verifyImage s=some (.base (.SW .x6 .x10 0#12)) := (CodeAt.fetch b2550At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SW .x6 .x10 0#12))=some (.store .w .x6 .x10 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl
#print axioms b24f4_steps
end ShrincsGolfCandidate.Caps2833.WireDecodeQuotaProof.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDecodeQuotaProof.Block
open ShrincsGolfCandidate.Caps2833.Verify
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b2610Words : List (BitVec 32) := [0x02812603#32]
theorem b2610At : CodeAt verifyImage 0x2610#64 b2610Words :=
  Code.codeAt 1412 b2610Words (by decide) (by decide +kernel)
def b2610 (s : MachineState) := (s.setReg .x12 (LoadKind.read s (s.getReg .x2+signExtend12 40#12) .w)).setPC (s.pc+4)
theorem b2610_steps (s : MachineState) (p : s.pc=0x2610#64) (valid : accessValid (s.getReg .x2+signExtend12 40#12) 4=true) :
    Steps verifyImage s 1 1 (b2610 s) := by
  have hf : fetch verifyImage s=some (.base (.LW .x12 .x2 40#12)) := (CodeAt.fetch b2610At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LW .x12 .x2 40#12))=some (.load .w .x12 .x2 (signExtend12 40#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2614Words : List (BitVec 32) := [0x02e0a537#32,0x6ed5051b#32,0xc6c568e3#32]
theorem b2614At : CodeAt verifyImage 0x2614#64 b2614Words :=
  Code.codeAt 1413 b2614Words (by decide) (by decide +kernel)
shrincs_block b2614Sym := symRun {noAlias:=true} b2614Words 0x2614#64 4
abbrev b2614 (s : MachineState) := b2614Sym.res.toState s
theorem b2614_steps (s : MachineState) (p : s.pc=0x2614#64) (valid : b2614Sym.res.obligs s) :
    Steps verifyImage s 3 3 (b2614 s) :=
  symRun_sound b2614Sym b2614At s p valid

def b2620Words : List (BitVec 32) := [0x0b900393#32,0x00400313#32,0xffc00713#32,0x00100793#32,0x07810813#32,0x01c0006f#32]
theorem b2620At : CodeAt verifyImage 0x2620#64 b2620Words :=
  Code.codeAt 1416 b2620Words (by decide) (by decide +kernel)
shrincs_block b2620Sym := symRun {noAlias:=true} b2620Words 0x2620#64 7
abbrev b2620 (s : MachineState) := b2620Sym.res.toState s
theorem b2620_steps (s : MachineState) (p : s.pc=0x2620#64) (valid : b2620Sym.res.obligs s) :
    Steps verifyImage s 6 6 (b2620 s) :=
  symRun_sound b2620Sym b2620At s p valid

def b2638Words : List (BitVec 32) := [0x00000513#32]
theorem b2638At : CodeAt verifyImage 0x2638#64 b2638Words :=
  Code.codeAt 1422 b2638Words (by decide) (by decide +kernel)
shrincs_block b2638Sym := symRun {noAlias:=true} b2638Words 0x2638#64 2
abbrev b2638 (s : MachineState) := b2638Sym.res.toState s
theorem b2638_steps (s : MachineState) (p : s.pc=0x2638#64) (valid : b2638Sym.res.obligs s) :
    Steps verifyImage s 1 1 (b2638 s) :=
  symRun_sound b2638Sym b2638At s p valid

def b263cWords : List (BitVec 32) := [0x40a6063b#32,0xfff2839b#32,0x00170713#32,0x00088313#32,0x0c088a63#32]
theorem b263cAt : CodeAt verifyImage 0x263c#64 b263cWords :=
  Code.codeAt 1423 b263cWords (by decide) (by decide +kernel)
shrincs_block b263cSym := symRun {noAlias:=true} b263cWords 0x263c#64 6
abbrev b263c (s : MachineState) := b263cSym.res.toState s
theorem b263c_steps (s : MachineState) (p : s.pc=0x263c#64) (valid : b263cSym.res.obligs s) :
    Steps verifyImage s 5 5 (b263c s) :=
  symRun_sound b263cSym b263cAt s p valid

def b2650Words : List (BitVec 32) := [0xfff30893#32,0x02039513#32,0x02055513#32,0x00088293#32,0x06a8fc63#32]
theorem b2650At : CodeAt verifyImage 0x2650#64 b2650Words :=
  Code.codeAt 1428 b2650Words (by decide) (by decide +kernel)
shrincs_block b2650Sym := symRun {noAlias:=true} b2650Words 0x2650#64 6
abbrev b2650 (s : MachineState) := b2650Sym.res.toState s
theorem b2650_steps (s : MachineState) (p : s.pc=0x2650#64) (valid : b2650Sym.res.obligs s) :
    Steps verifyImage s 5 5 (b2650 s) :=
  symRun_sound b2650Sym b2650At s p valid

def b2664Words : List (BitVec 32) := [0x00088293#32,0x00c0006f#32]
theorem b2664At : CodeAt verifyImage 0x2664#64 b2664Words :=
  Code.codeAt 1433 b2664Words (by decide) (by decide +kernel)
shrincs_block b2664Sym := symRun {noAlias:=true} b2664Words 0x2664#64 3
abbrev b2664 (s : MachineState) := b2664Sym.res.toState s
theorem b2664_steps (s : MachineState) (p : s.pc=0x2664#64) (valid : b2664Sym.res.obligs s) :
    Steps verifyImage s 2 2 (b2664 s) :=
  symRun_sound b2664Sym b2664At s p valid

def b266cWords : List (BitVec 32) := [0x0002851b#32,0x06757463#32]
theorem b266cAt : CodeAt verifyImage 0x266c#64 b266cWords :=
  Code.codeAt 1435 b266cWords (by decide) (by decide +kernel)
shrincs_block b266cSym := symRun {noAlias:=true} b266cWords 0x266c#64 3
abbrev b266c (s : MachineState) := b266cSym.res.toState s
theorem b266c_steps (s : MachineState) (p : s.pc=0x266c#64) (valid : b266cSym.res.obligs s) :
    Steps verifyImage s 2 2 (b266c s) :=
  symRun_sound b266cSym b266cAt s p valid

def b2674Words : List (BitVec 32) := [0x00538533#32,0x00150513#32,0x0015551b#32,0x00657663#32]
theorem b2674At : CodeAt verifyImage 0x2674#64 b2674Words :=
  Code.codeAt 1437 b2674Words (by decide) (by decide +kernel)
shrincs_block b2674Sym := symRun {noAlias:=true} b2674Words 0x2674#64 5
abbrev b2674 (s : MachineState) := b2674Sym.res.toState s
theorem b2674_steps (s : MachineState) (p : s.pc=0x2674#64) (valid : b2674Sym.res.obligs s) :
    Steps verifyImage s 4 4 (b2674 s) :=
  symRun_sound b2674Sym b2674At s p valid

def b2684Words : List (BitVec 32) := [0x00000e13#32,0x0300006f#32]
theorem b2684At : CodeAt verifyImage 0x2684#64 b2684Words :=
  Code.codeAt 1441 b2684Words (by decide) (by decide +kernel)
shrincs_block b2684Sym := symRun {noAlias:=true} b2684Words 0x2684#64 3
abbrev b2684 (s : MachineState) := b2684Sym.res.toState s
theorem b2684_steps (s : MachineState) (p : s.pc=0x2684#64) (valid : b2684Sym.res.obligs s) :
    Steps verifyImage s 2 2 (b2684 s) :=
  symRun_sound b2684Sym b2684At s p valid
#print axioms b2610_steps
end ShrincsGolfCandidate.Caps2833.WireDecodeQuotaProof.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDecodeQuotaProof.Block
open ShrincsGolfCandidate.Caps2833.Verify
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b26b8Words : List (BitVec 32) := [0x000e0e1b#32,0x01c66863#32]
theorem b26b8At : CodeAt verifyImage 0x26b8#64 b26b8Words :=
  Code.codeAt 1454 b26b8Words (by decide) (by decide +kernel)
shrincs_block b26b8Sym := symRun {noAlias:=true} b26b8Words 0x26b8#64 3
abbrev b26b8 (s : MachineState) := b26b8Sym.res.toState s
theorem b26b8_steps (s : MachineState) (p : s.pc=0x26b8#64) (valid : b26b8Sym.res.obligs s) :
    Steps verifyImage s 2 2 (b26b8 s) :=
  symRun_sound b26b8Sym b26b8At s p valid

def b26c0Words : List (BitVec 32) := [0x00050293#32,0xfbc674e3#32]
theorem b26c0At : CodeAt verifyImage 0x26c0#64 b26c0Words :=
  Code.codeAt 1456 b26c0Words (by decide) (by decide +kernel)
shrincs_block b26c0Sym := symRun {noAlias:=true} b26c0Words 0x26c0#64 3
abbrev b26c0 (s : MachineState) := b26c0Sym.res.toState s
theorem b26c0_steps (s : MachineState) (p : s.pc=0x26c0#64) (valid : b26c0Sym.res.obligs s) :
    Steps verifyImage s 2 2 (b26c0 s) :=
  symRun_sound b26c0Sym b26c0At s p valid

def b26c8Words : List (BitVec 32) := [0x0080006f#32]
theorem b26c8At : CodeAt verifyImage 0x26c8#64 b26c8Words :=
  Code.codeAt 1458 b26c8Words (by decide) (by decide +kernel)
shrincs_block b26c8Sym := symRun {noAlias:=true} b26c8Words 0x26c8#64 2
abbrev b26c8 (s : MachineState) := b26c8Sym.res.toState s
theorem b26c8_steps (s : MachineState) (p : s.pc=0x26c8#64) (valid : b26c8Sym.res.obligs s) :
    Steps verifyImage s 1 1 (b26c8 s) :=
  symRun_sound b26c8Sym b26c8At s p valid

def b26ccWords : List (BitVec 32) := [0xfbc670e3#32]
theorem b26ccAt : CodeAt verifyImage 0x26cc#64 b26ccWords :=
  Code.codeAt 1459 b26ccWords (by decide) (by decide +kernel)
shrincs_block b26ccSym := symRun {noAlias:=true} b26ccWords 0x26cc#64 2
abbrev b26cc (s : MachineState) := b26ccSym.res.toState s
theorem b26cc_steps (s : MachineState) (p : s.pc=0x26cc#64) (valid : b26ccSym.res.obligs s) :
    Steps verifyImage s 1 1 (b26cc s) :=
  symRun_sound b26ccSym b26ccAt s p valid

def b26d0Words : List (BitVec 32) := [0xfff5039b#32,0xf99ff06f#32]
theorem b26d0At : CodeAt verifyImage 0x26d0#64 b26d0Words :=
  Code.codeAt 1460 b26d0Words (by decide) (by decide +kernel)
shrincs_block b26d0Sym := symRun {noAlias:=true} b26d0Words 0x26d0#64 3
abbrev b26d0 (s : MachineState) := b26d0Sym.res.toState s
theorem b26d0_steps (s : MachineState) (p : s.pc=0x26d0#64) (valid : b26d0Sym.res.obligs s) :
    Steps verifyImage s 2 2 (b26d0 s) :=
  symRun_sound b26d0Sym b26d0At s p valid

def b26d8Words : List (BitVec 32) := [0x00289513#32,0x00a80533#32,0x02029393#32,0x0203d393#32]
theorem b26d8At : CodeAt verifyImage 0x26d8#64 b26d8Words :=
  Code.codeAt 1462 b26d8Words (by decide) (by decide +kernel)
shrincs_block b26d8Sym := symRun {noAlias:=true} b26d8Words 0x26d8#64 5
abbrev b26d8 (s : MachineState) := b26d8Sym.res.toState s
theorem b26d8_steps (s : MachineState) (p : s.pc=0x26d8#64) (valid : b26d8Sym.res.obligs s) :
    Steps verifyImage s 4 4 (b26d8 s) :=
  symRun_sound b26d8Sym b26d8At s p valid

def b26e8Words : List (BitVec 32) := [0x00552023#32]
theorem b26e8At : CodeAt verifyImage 0x26e8#64 b26e8Words :=
  Code.codeAt 1466 b26e8Words (by decide) (by decide +kernel)
def b26e8 (s : MachineState) := (StoreKind.write s (s.getReg .x10+signExtend12 0#12) (s.getReg .x5) .w).setPC (s.pc+4)
theorem b26e8_steps (s : MachineState) (p : s.pc=0x26e8#64) (valid : accessValid (s.getReg .x10+signExtend12 0#12) 4=true) :
    Steps verifyImage s 1 1 (b26e8 s) := by
  have hf : fetch verifyImage s=some (.base (.SW .x10 .x5 0#12)) := (CodeAt.fetch b26e8At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.SW .x10 .x5 0#12))=some (.store .w .x10 .x5 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,StoreKind.width,valid,if_true]
  rfl

def b26ecWords : List (BitVec 32) := [0xf463e6e3#32]
theorem b26ecAt : CodeAt verifyImage 0x26ec#64 b26ecWords :=
  Code.codeAt 1467 b26ecWords (by decide) (by decide +kernel)
shrincs_block b26ecSym := symRun {noAlias:=true} b26ecWords 0x26ec#64 2
abbrev b26ec (s : MachineState) := b26ecSym.res.toState s
theorem b26ec_steps (s : MachineState) (p : s.pc=0x26ec#64) (valid : b26ecSym.res.obligs s) :
    Steps verifyImage s 1 1 (b26ec s) :=
  symRun_sound b26ecSym b26ecAt s p valid

def b271cWords : List (BitVec 32) := [0xf21ff06f#32]
theorem b271cAt : CodeAt verifyImage 0x271c#64 b271cWords :=
  Code.codeAt 1479 b271cWords (by decide) (by decide +kernel)
shrincs_block b271cSym := symRun {noAlias:=true} b271cWords 0x271c#64 2
abbrev b271c (s : MachineState) := b271cSym.res.toState s
theorem b271c_steps (s : MachineState) (p : s.pc=0x271c#64) (valid : b271cSym.res.obligs s) :
    Steps verifyImage s 1 1 (b271c s) :=
  symRun_sound b271cSym b271cAt s p valid

def b2720Words : List (BitVec 32) := [0x07816503#32]
theorem b2720At : CodeAt verifyImage 0x2720#64 b2720Words :=
  Code.codeAt 1480 b2720Words (by decide) (by decide +kernel)
def b2720 (s : MachineState) := (s.setReg .x10 (LoadKind.read s (s.getReg .x2+signExtend12 120#12) .wu)).setPC (s.pc+4)
theorem b2720_steps (s : MachineState) (p : s.pc=0x2720#64) (valid : accessValid (s.getReg .x2+signExtend12 120#12) 4=true) :
    Steps verifyImage s 1 1 (b2720 s) := by
  have hf : fetch verifyImage s=some (.base (.LWU .x10 .x2 120#12)) := (CodeAt.fetch b2720At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x10 .x2 120#12))=some (.load .wu .x10 .x2 (signExtend12 120#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl
#print axioms b26b8_steps
end ShrincsGolfCandidate.Caps2833.WireDecodeQuotaProof.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDecodeQuotaProof.Block
open ShrincsGolfCandidate.Caps2833.Verify
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b2724Words : List (BitVec 32) := [0x0006e703#32]
theorem b2724At : CodeAt verifyImage 0x2724#64 b2724Words :=
  Code.codeAt 1481 b2724Words (by decide) (by decide +kernel)
def b2724 (s : MachineState) := (s.setReg .x14 (LoadKind.read s (s.getReg .x13+signExtend12 0#12) .wu)).setPC (s.pc+4)
theorem b2724_steps (s : MachineState) (p : s.pc=0x2724#64) (valid : accessValid (s.getReg .x13+signExtend12 0#12) 4=true) :
    Steps verifyImage s 1 1 (b2724 s) := by
  have hf : fetch verifyImage s=some (.base (.LWU .x14 .x13 0#12)) := (CodeAt.fetch b2724At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x14 .x13 0#12))=some (.load .wu .x14 .x13 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2728Words : List (BitVec 32) := [0x08816783#32]
theorem b2728At : CodeAt verifyImage 0x2728#64 b2728Words :=
  Code.codeAt 1482 b2728Words (by decide) (by decide +kernel)
def b2728 (s : MachineState) := (s.setReg .x15 (LoadKind.read s (s.getReg .x2+signExtend12 136#12) .wu)).setPC (s.pc+4)
theorem b2728_steps (s : MachineState) (p : s.pc=0x2728#64) (valid : accessValid (s.getReg .x2+signExtend12 136#12) 4=true) :
    Steps verifyImage s 1 1 (b2728 s) := by
  have hf : fetch verifyImage s=some (.base (.LWU .x15 .x2 136#12)) := (CodeAt.fetch b2728At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x15 .x2 136#12))=some (.load .wu .x15 .x2 (signExtend12 136#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b272cWords : List (BitVec 32) := [0x00000613#32,0x02a70733#32]
theorem b272cAt : CodeAt verifyImage 0x272c#64 b272cWords :=
  Code.codeAt 1483 b272cWords (by decide) (by decide +kernel)
shrincs_block b272cSym := symRun {noAlias:=true} b272cWords 0x272c#64 3
abbrev b272c (s : MachineState) := b272cSym.res.toState s
theorem b272c_steps (s : MachineState) (p : s.pc=0x272c#64) (valid : b272cSym.res.obligs s) :
    Steps verifyImage s 2 5 (b272c s) :=
  symRun_sound b272cSym b272cAt s p valid

def b2734Words : List (BitVec 32) := [0x07c12803#32]
theorem b2734At : CodeAt verifyImage 0x2734#64 b2734Words :=
  Code.codeAt 1485 b2734Words (by decide) (by decide +kernel)
def b2734 (s : MachineState) := (s.setReg .x16 (LoadKind.read s (s.getReg .x2+signExtend12 124#12) .w)).setPC (s.pc+4)
theorem b2734_steps (s : MachineState) (p : s.pc=0x2734#64) (valid : accessValid (s.getReg .x2+signExtend12 124#12) 4=true) :
    Steps verifyImage s 1 1 (b2734 s) := by
  have hf : fetch verifyImage s=some (.base (.LW .x16 .x2 124#12)) := (CodeAt.fetch b2734At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LW .x16 .x2 124#12))=some (.load .w .x16 .x2 (signExtend12 124#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2738Words : List (BitVec 32) := [0x00f70733#32,0x00e5b823#32,0xfff54513#32,0x00a80533#32]
theorem b2738At : CodeAt verifyImage 0x2738#64 b2738Words :=
  Code.codeAt 1486 b2738Words (by decide) (by decide +kernel)
shrincs_block b2738Sym := symRun {noAlias:=true} b2738Words 0x2738#64 5
abbrev b2738 (s : MachineState) := b2738Sym.res.toState s
theorem b2738_steps (s : MachineState) (p : s.pc=0x2738#64) (valid : b2738Sym.res.obligs s) :
    Steps verifyImage s 4 4 (b2738 s) :=
  symRun_sound b2738Sym b2738At s p valid

def b2748Words : List (BitVec 32) := [0x0046e703#32]
theorem b2748At : CodeAt verifyImage 0x2748#64 b2748Words :=
  Code.codeAt 1490 b2748Words (by decide) (by decide +kernel)
def b2748 (s : MachineState) := (s.setReg .x14 (LoadKind.read s (s.getReg .x13+signExtend12 4#12) .wu)).setPC (s.pc+4)
theorem b2748_steps (s : MachineState) (p : s.pc=0x2748#64) (valid : accessValid (s.getReg .x13+signExtend12 4#12) 4=true) :
    Steps verifyImage s 1 1 (b2748 s) := by
  have hf : fetch verifyImage s=some (.base (.LWU .x14 .x13 4#12)) := (CodeAt.fetch b2748At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x14 .x13 4#12))=some (.load .wu .x14 .x13 (signExtend12 4#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b274cWords : List (BitVec 32) := [0x02051513#32]
theorem b274cAt : CodeAt verifyImage 0x274c#64 b274cWords :=
  Code.codeAt 1491 b274cWords (by decide) (by decide +kernel)
shrincs_block b274cSym := symRun {noAlias:=true} b274cWords 0x274c#64 2
abbrev b274c (s : MachineState) := b274cSym.res.toState s
theorem b274c_steps (s : MachineState) (p : s.pc=0x274c#64) (valid : b274cSym.res.obligs s) :
    Steps verifyImage s 1 1 (b274c s) :=
  symRun_sound b274cSym b274cAt s p valid

def b2750Words : List (BitVec 32) := [0x08c16783#32]
theorem b2750At : CodeAt verifyImage 0x2750#64 b2750Words :=
  Code.codeAt 1492 b2750Words (by decide) (by decide +kernel)
def b2750 (s : MachineState) := (s.setReg .x15 (LoadKind.read s (s.getReg .x2+signExtend12 140#12) .wu)).setPC (s.pc+4)
theorem b2750_steps (s : MachineState) (p : s.pc=0x2750#64) (valid : accessValid (s.getReg .x2+signExtend12 140#12) 4=true) :
    Steps verifyImage s 1 1 (b2750 s) := by
  have hf : fetch verifyImage s=some (.base (.LWU .x15 .x2 140#12)) := (CodeAt.fetch b2750At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x15 .x2 140#12))=some (.load .wu .x15 .x2 (signExtend12 140#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2754Words : List (BitVec 32) := [0x02055513#32,0x02a70533#32]
theorem b2754At : CodeAt verifyImage 0x2754#64 b2754Words :=
  Code.codeAt 1493 b2754Words (by decide) (by decide +kernel)
shrincs_block b2754Sym := symRun {noAlias:=true} b2754Words 0x2754#64 3
abbrev b2754 (s : MachineState) := b2754Sym.res.toState s
theorem b2754_steps (s : MachineState) (p : s.pc=0x2754#64) (valid : b2754Sym.res.obligs s) :
    Steps verifyImage s 2 5 (b2754 s) :=
  symRun_sound b2754Sym b2754At s p valid

def b275cWords : List (BitVec 32) := [0x08012703#32]
theorem b275cAt : CodeAt verifyImage 0x275c#64 b275cWords :=
  Code.codeAt 1495 b275cWords (by decide) (by decide +kernel)
def b275c (s : MachineState) := (s.setReg .x14 (LoadKind.read s (s.getReg .x2+signExtend12 128#12) .w)).setPC (s.pc+4)
theorem b275c_steps (s : MachineState) (p : s.pc=0x275c#64) (valid : accessValid (s.getReg .x2+signExtend12 128#12) 4=true) :
    Steps verifyImage s 1 1 (b275c s) := by
  have hf : fetch verifyImage s=some (.base (.LW .x14 .x2 128#12)) := (CodeAt.fetch b275cAt s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LW .x14 .x2 128#12))=some (.load .w .x14 .x2 (signExtend12 128#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl
#print axioms b2724_steps
end ShrincsGolfCandidate.Caps2833.WireDecodeQuotaProof.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDecodeQuotaProof.Block
open ShrincsGolfCandidate.Caps2833.Verify
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b2760Words : List (BitVec 32) := [0x00f50533#32,0x00a5bc23#32,0xfff84513#32,0x00a70533#32]
theorem b2760At : CodeAt verifyImage 0x2760#64 b2760Words :=
  Code.codeAt 1496 b2760Words (by decide) (by decide +kernel)
shrincs_block b2760Sym := symRun {noAlias:=true} b2760Words 0x2760#64 5
abbrev b2760 (s : MachineState) := b2760Sym.res.toState s
theorem b2760_steps (s : MachineState) (p : s.pc=0x2760#64) (valid : b2760Sym.res.obligs s) :
    Steps verifyImage s 4 4 (b2760 s) :=
  symRun_sound b2760Sym b2760At s p valid

def b2770Words : List (BitVec 32) := [0x0086e783#32]
theorem b2770At : CodeAt verifyImage 0x2770#64 b2770Words :=
  Code.codeAt 1500 b2770Words (by decide) (by decide +kernel)
def b2770 (s : MachineState) := (s.setReg .x15 (LoadKind.read s (s.getReg .x13+signExtend12 8#12) .wu)).setPC (s.pc+4)
theorem b2770_steps (s : MachineState) (p : s.pc=0x2770#64) (valid : accessValid (s.getReg .x13+signExtend12 8#12) 4=true) :
    Steps verifyImage s 1 1 (b2770 s) := by
  have hf : fetch verifyImage s=some (.base (.LWU .x15 .x13 8#12)) := (CodeAt.fetch b2770At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x15 .x13 8#12))=some (.load .wu .x15 .x13 (signExtend12 8#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2774Words : List (BitVec 32) := [0x02051513#32]
theorem b2774At : CodeAt verifyImage 0x2774#64 b2774Words :=
  Code.codeAt 1501 b2774Words (by decide) (by decide +kernel)
shrincs_block b2774Sym := symRun {noAlias:=true} b2774Words 0x2774#64 2
abbrev b2774 (s : MachineState) := b2774Sym.res.toState s
theorem b2774_steps (s : MachineState) (p : s.pc=0x2774#64) (valid : b2774Sym.res.obligs s) :
    Steps verifyImage s 1 1 (b2774 s) :=
  symRun_sound b2774Sym b2774At s p valid

def b2778Words : List (BitVec 32) := [0x09016803#32]
theorem b2778At : CodeAt verifyImage 0x2778#64 b2778Words :=
  Code.codeAt 1502 b2778Words (by decide) (by decide +kernel)
def b2778 (s : MachineState) := (s.setReg .x16 (LoadKind.read s (s.getReg .x2+signExtend12 144#12) .wu)).setPC (s.pc+4)
theorem b2778_steps (s : MachineState) (p : s.pc=0x2778#64) (valid : accessValid (s.getReg .x2+signExtend12 144#12) 4=true) :
    Steps verifyImage s 1 1 (b2778 s) := by
  have hf : fetch verifyImage s=some (.base (.LWU .x16 .x2 144#12)) := (CodeAt.fetch b2778At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x16 .x2 144#12))=some (.load .wu .x16 .x2 (signExtend12 144#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b277cWords : List (BitVec 32) := [0x02055513#32,0x02a78533#32]
theorem b277cAt : CodeAt verifyImage 0x277c#64 b277cWords :=
  Code.codeAt 1503 b277cWords (by decide) (by decide +kernel)
shrincs_block b277cSym := symRun {noAlias:=true} b277cWords 0x277c#64 3
abbrev b277c (s : MachineState) := b277cSym.res.toState s
theorem b277c_steps (s : MachineState) (p : s.pc=0x277c#64) (valid : b277cSym.res.obligs s) :
    Steps verifyImage s 2 5 (b277c s) :=
  symRun_sound b277cSym b277cAt s p valid

def b2784Words : List (BitVec 32) := [0x08412783#32]
theorem b2784At : CodeAt verifyImage 0x2784#64 b2784Words :=
  Code.codeAt 1505 b2784Words (by decide) (by decide +kernel)
def b2784 (s : MachineState) := (s.setReg .x15 (LoadKind.read s (s.getReg .x2+signExtend12 132#12) .w)).setPC (s.pc+4)
theorem b2784_steps (s : MachineState) (p : s.pc=0x2784#64) (valid : accessValid (s.getReg .x2+signExtend12 132#12) 4=true) :
    Steps verifyImage s 1 1 (b2784 s) := by
  have hf : fetch verifyImage s=some (.base (.LW .x15 .x2 132#12)) := (CodeAt.fetch b2784At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LW .x15 .x2 132#12))=some (.load .w .x15 .x2 (signExtend12 132#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b2788Words : List (BitVec 32) := [0x01050533#32,0x02a5b023#32,0xfff74513#32,0x00a78533#32]
theorem b2788At : CodeAt verifyImage 0x2788#64 b2788Words :=
  Code.codeAt 1506 b2788Words (by decide) (by decide +kernel)
shrincs_block b2788Sym := symRun {noAlias:=true} b2788Words 0x2788#64 5
abbrev b2788 (s : MachineState) := b2788Sym.res.toState s
theorem b2788_steps (s : MachineState) (p : s.pc=0x2788#64) (valid : b2788Sym.res.obligs s) :
    Steps verifyImage s 4 4 (b2788 s) :=
  symRun_sound b2788Sym b2788At s p valid

def b2798Words : List (BitVec 32) := [0x00c6e683#32]
theorem b2798At : CodeAt verifyImage 0x2798#64 b2798Words :=
  Code.codeAt 1510 b2798Words (by decide) (by decide +kernel)
def b2798 (s : MachineState) := (s.setReg .x13 (LoadKind.read s (s.getReg .x13+signExtend12 12#12) .wu)).setPC (s.pc+4)
theorem b2798_steps (s : MachineState) (p : s.pc=0x2798#64) (valid : accessValid (s.getReg .x13+signExtend12 12#12) 4=true) :
    Steps verifyImage s 1 1 (b2798 s) := by
  have hf : fetch verifyImage s=some (.base (.LWU .x13 .x13 12#12)) := (CodeAt.fetch b2798At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x13 .x13 12#12))=some (.load .wu .x13 .x13 (signExtend12 12#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b279cWords : List (BitVec 32) := [0x09416703#32]
theorem b279cAt : CodeAt verifyImage 0x279c#64 b279cWords :=
  Code.codeAt 1511 b279cWords (by decide) (by decide +kernel)
def b279c (s : MachineState) := (s.setReg .x14 (LoadKind.read s (s.getReg .x2+signExtend12 148#12) .wu)).setPC (s.pc+4)
theorem b279c_steps (s : MachineState) (p : s.pc=0x279c#64) (valid : accessValid (s.getReg .x2+signExtend12 148#12) 4=true) :
    Steps verifyImage s 1 1 (b279c s) := by
  have hf : fetch verifyImage s=some (.base (.LWU .x14 .x2 148#12)) := (CodeAt.fetch b279cAt s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LWU .x14 .x2 148#12))=some (.load .wu .x14 .x2 (signExtend12 148#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl

def b27a0Words : List (BitVec 32) := [0x02051513#32,0x02055513#32,0x02a68533#32,0x00e50533#32,0x02a5b423#32]
theorem b27a0At : CodeAt verifyImage 0x27a0#64 b27a0Words :=
  Code.codeAt 1512 b27a0Words (by decide) (by decide +kernel)
shrincs_block b27a0Sym := symRun {noAlias:=true} b27a0Words 0x27a0#64 6
abbrev b27a0 (s : MachineState) := b27a0Sym.res.toState s
theorem b27a0_steps (s : MachineState) (p : s.pc=0x27a0#64) (valid : b27a0Sym.res.obligs s) :
    Steps verifyImage s 5 8 (b27a0 s) :=
  symRun_sound b27a0Sym b27a0At s p valid
#print axioms b2760_steps
end ShrincsGolfCandidate.Caps2833.WireDecodeQuotaProof.Block
end
