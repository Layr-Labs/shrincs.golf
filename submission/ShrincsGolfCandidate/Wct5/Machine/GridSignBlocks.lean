import ShrincsGolfCandidate.Wct5.Machine.RvTactic
import ShrincsGolfCandidate.Wct5.Machine.Images
import ShrincsGolfCandidate.Wct5.Machine.GridWords

namespace ShrincsGolfCandidate.Wct5.Machine.GridSignBlocks

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Wct5.Machine.Rv ShrincsGolfCandidate.Wct5.Machine.Images
set_option maxRecDepth 16000

private theorem slice {a : Word} {ws : List (BitVec 32)} (ha : 0x1000 ≤ a.toNat)
    (hal : a.toNat % 4 = 0) (hb : a.toNat + 4*ws.length < 2^64)
    (hw : (signImage.code.drop ((a.toNat-0x1000)/4)).take ws.length = ws) : CodeAt signImage a ws :=
  ⟨ha,hal,hb,hw ▸ List.take_prefix _ _⟩

def entryCode : List (BitVec 32) := [
  0x6200006f#32
]
shrincs_block entrySym := symRun {} entryCode 0x1340#64 4
private theorem entryAt : CodeAt signImage 0x1340#64 entryCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev entryState (s : MachineState) : MachineState := entrySym.res.toState s
theorem entrySteps (s : MachineState) (hp : s.pc = 0x1340#64) :
    Steps signImage s entrySym.res.steps entrySym.res.cycles (entryState s) :=
  symRun_sound entrySym entryAt s hp (by simp [Result.obligs, entrySym.res, Oblig.all])

def frontCode : List (BitVec 32) := [
  0x00001db7#32, 0xdb8db403#32, 0xdc0db483#32, 0xdc8db903#32, 0x02c41c13#32, 0x02cc5c13#32,
  0x00000c93#32, 0x00000d13#32, 0x01041993#32, 0x0349d993#32, 0x2b800793#32, 0x12f9f263#32
]
shrincs_block frontSym := symRun {} frontCode 0x1960#64 15
private theorem frontAt : CodeAt signImage 0x1960#64 frontCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev frontState (s : MachineState) : MachineState := frontSym.res.toState s
theorem frontSteps (s : MachineState) (hp : s.pc = 0x1960#64) :
    Steps signImage s frontSym.res.steps frontSym.res.cycles (frontState s) :=
  symRun_sound frontSym frontAt s hp (by simp [Result.obligs, frontSym.res, Oblig.all])

def initCode : List (BitVec 32) := [
  0x03849a13#32, 0x038a5a13#32, 0x02049e93#32, 0x038ede93#32, 0x008e9e93#32, 0x01da6a33#32,
  0x00849e93#32, 0x038ede93#32, 0x010e9e93#32, 0x01da6a33#32, 0x03091e93#32, 0x038ede93#32,
  0x018e9e93#32, 0x01da6a33#32, 0x01891e93#32, 0x038ede93#32, 0x020e9e93#32, 0x01da6a33#32,
  0xfff00a93#32, 0x00100b13#32, 0x00000b93#32
]
shrincs_block initSym := symRun {} initCode 0x1990#64 24
private theorem initAt : CodeAt signImage 0x1990#64 initCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev initState (s : MachineState) : MachineState := initSym.res.toState s
theorem initSteps (s : MachineState) (hp : s.pc = 0x1990#64) :
    Steps signImage s initSym.res.steps initSym.res.cycles (initState s) :=
  symRun_sound initSym initAt s hp (by simp [Result.obligs, initSym.res, Oblig.all])

def preCode : List (BitVec 32) := [
  0x0ffa7293#32, 0x008a5a13#32, 0x005a8ab3#32, 0x001a8a93#32, 0x08400313#32, 0x0a6afc63#32
]
shrincs_block preSym := symRun {} preCode 0x19e4#64 9
private theorem preAt : CodeAt signImage 0x19e4#64 preCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev preState (s : MachineState) : MachineState := preSym.res.toState s
theorem preSteps (s : MachineState) (hp : s.pc = 0x19e4#64) :
    Steps signImage s preSym.res.steps preSym.res.cycles (preState s) :=
  symRun_sound preSym preAt s hp (by simp [Result.obligs, preSym.res, Oblig.all])

def callCode : List (BitVec 32) := [
  0x0c0003ef#32
]
shrincs_block callSym := symRun {} callCode 0x19fc#64 4
private theorem callAt : CodeAt signImage 0x19fc#64 callCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev callState (s : MachineState) : MachineState := callSym.res.toState s
theorem callSteps (s : MachineState) (hp : s.pc = 0x19fc#64) :
    Steps signImage s callSym.res.steps callSym.res.cycles (callState s) :=
  symRun_sound callSym callAt s hp (by simp [Result.obligs, callSym.res, Oblig.all])

def postCode : List (BitVec 32) := [
  0x00ab8bb3#32, 0x001b0b13#32, 0x00600293#32, 0xfc5b1ce3#32
]
shrincs_block postSym := symRun {} postCode 0x1a00#64 7
private theorem postAt : CodeAt signImage 0x1a00#64 postCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev postState (s : MachineState) : MachineState := postSym.res.toState s
theorem postSteps (s : MachineState) (hp : s.pc = 0x1a00#64) :
    Steps signImage s postSym.res.steps postSym.res.cycles (postState s) :=
  symRun_sound postSym postAt s hp (by simp [Result.obligs, postSym.res, Oblig.all])

def writeCode : List (BitVec 32) := [
  0x02fb8bb3#32, 0x013b8bb3#32, 0x01c41e93#32, 0x033ede93#32, 0x014e9e93#32, 0x01dc6c33#32,
  0x03345e93#32, 0x021e9e93#32, 0x01dc6c33#32, 0x02849e93#32, 0x033ede93#32, 0x02ee9e93#32,
  0x01dc6c33#32, 0x01849e93#32, 0x03bede93#32, 0x03be9e93#32, 0x01dc6c33#32, 0x01049e93#32,
  0x038ede93#32, 0x01dcecb3#32, 0x03b4de93#32, 0x008e9e93#32, 0x01dcecb3#32, 0x03891e93#32,
  0x038ede93#32, 0x00de9e93#32, 0x01dcecb3#32, 0x02091e93#32, 0x033ede93#32, 0x015e9e93#32,
  0x01dcecb3#32, 0x022b9e93#32, 0x01dcecb3#32, 0x01ebdd13#32, 0xdb8dbc23#32, 0xdd9db023#32,
  0xddadb423#32, 0x00000513#32, 0x00100293#32
]
shrincs_block writeSym := symRun {} writeCode 0x1a10#64 42
private theorem writeAt : CodeAt signImage 0x1a10#64 writeCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev writeState (s : MachineState) : MachineState := writeSym.res.toState s
theorem writeSteps (s : MachineState) (hp : s.pc = 0x1a10#64) (hb : s.getReg .x27 = 4096#64) :
    Steps signImage s writeSym.res.steps writeSym.res.cycles (writeState s) :=
  symRun_sound writeSym writeAt s hp (by simp [Result.obligs, writeSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hb] <;> decide)

def rejectCode : List (BitVec 32) := [
  0x00100513#32, 0x00100293#32
]
shrincs_block rejectSym := symRun {} rejectCode 0x1ab0#64 5
private theorem rejectAt : CodeAt signImage 0x1ab0#64 rejectCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev rejectState (s : MachineState) : MachineState := rejectSym.res.toState s
theorem rejectSteps (s : MachineState) (hp : s.pc = 0x1ab0#64) :
    Steps signImage s rejectSym.res.steps rejectSym.res.cycles (rejectState s) :=
  symRun_sound rejectSym rejectAt s hp (by simp [Result.obligs, rejectSym.res, Oblig.all])

end ShrincsGolfCandidate.Wct5.Machine.GridSignBlocks
