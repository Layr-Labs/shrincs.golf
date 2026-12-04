import ShrincsGolfCandidate.Wct5.Machine.RvTactic
import ShrincsGolfCandidate.Wct5.Machine.Images

namespace ShrincsGolfCandidate.Wct5.Machine.GridSignBlocks

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Wct5.Machine.Rv ShrincsGolfCandidate.Wct5.Machine.Images
set_option maxRecDepth 16000

private theorem slice {a : Word} {ws : List (BitVec 32)} (ha : 0x1000 ≤ a.toNat)
    (hal : a.toNat % 4 = 0) (hb : a.toNat + 4*ws.length < 2^64)
    (hw : (signImage.code.drop ((a.toNat-0x1000)/4)).take ws.length = ws) : CodeAt signImage a ws :=
  ⟨ha,hal,hb,hw ▸ List.take_prefix _ _⟩

def entryCode : List (BitVec 32) := [0x7100006f#32]
shrincs_block entrySym := symRun {} entryCode 0x1400#64 4
private theorem entryAt : CodeAt signImage 0x1400#64 entryCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev entryState (s : MachineState) := entrySym.res.toState s
theorem entrySteps (s : MachineState) (hp : s.pc=0x1400#64) :
    Steps signImage s entrySym.res.steps entrySym.res.cycles (entryState s) :=
  symRun_sound entrySym entryAt s hp (by simp [Result.obligs,entrySym.res,Oblig.all] <;> decide)

def frontCode : List (BitVec 32) := [0x00001db7#32, 0xd98db483#32, 0xda0db903#32, 0xda8db983#32, 0x0054d293#32, 0x0114d313#32, 0x0062e2b3#32, 0x0012f293#32, 0xd8029663#32]
shrincs_block frontSym := symRun {} frontCode 0x1b10#64 12
private theorem frontAt : CodeAt signImage 0x1b10#64 frontCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev frontState (s : MachineState) := frontSym.res.toState s
theorem frontSteps (s : MachineState) (hp : s.pc=0x1b10#64) :
    Steps signImage s frontSym.res.steps frontSym.res.cycles (frontState s) :=
  symRun_sound frontSym frontAt s hp (by simp [Result.obligs,frontSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval] <;> decide)

def initCode : List (BitVec 32) := [0x03591a13#32, 0x039a5a13#32, 0x01e91e93#32, 0x039ede93#32, 0x008e9e93#32, 0x01da6a33#32, 0x00791e93#32, 0x039ede93#32, 0x010e9e93#32, 0x01da6a33#32, 0x03099e93#32, 0x039ede93#32, 0x018e9e93#32, 0x01da6a33#32, 0x01999e93#32, 0x039ede93#32, 0x020e9e93#32, 0x01da6a33#32, 0xfff00a93#32, 0x00100b13#32, 0x00000b93#32]
shrincs_block initSym := symRun {} initCode 0x1b34#64 24
private theorem initAt : CodeAt signImage 0x1b34#64 initCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev initState (s : MachineState) := initSym.res.toState s
theorem initSteps (s : MachineState) (hp : s.pc=0x1b34#64) :
    Steps signImage s initSym.res.steps initSym.res.cycles (initState s) :=
  symRun_sound initSym initAt s hp (by simp [Result.obligs,initSym.res,Oblig.all] <;> decide)

def preCode : List (BitVec 32) := [0x0ffa7293#32, 0x008a5a13#32, 0x005a8ab3#32, 0x001a8a93#32, 0x09300313#32, 0xd26af063#32]
shrincs_block preSym := symRun {} preCode 0x1b88#64 9
private theorem preAt : CodeAt signImage 0x1b88#64 preCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev preState (s : MachineState) := preSym.res.toState s
theorem preSteps (s : MachineState) (hp : s.pc=0x1b88#64) :
    Steps signImage s preSym.res.steps preSym.res.cycles (preState s) :=
  symRun_sound preSym preAt s hp (by simp [Result.obligs,preSym.res,Oblig.all] <;> decide)

def callCode : List (BitVec 32) := [0x0f4003ef#32]
shrincs_block callSym := symRun {} callCode 0x1ba0#64 4
private theorem callAt : CodeAt signImage 0x1ba0#64 callCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev callState (s : MachineState) := callSym.res.toState s
theorem callSteps (s : MachineState) (hp : s.pc=0x1ba0#64) :
    Steps signImage s callSym.res.steps callSym.res.cycles (callState s) :=
  symRun_sound callSym callAt s hp (by simp [Result.obligs,callSym.res,Oblig.all] <;> decide)

def postCode : List (BitVec 32) := [0x00ab8bb3#32, 0x001b0b13#32, 0x00600293#32, 0xfc5b1ce3#32]
shrincs_block postSym := symRun {} postCode 0x1ba4#64 7
private theorem postAt : CodeAt signImage 0x1ba4#64 postCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev postState (s : MachineState) := postSym.res.toState s
theorem postSteps (s : MachineState) (hp : s.pc=0x1ba4#64) :
    Steps signImage s postSym.res.steps postSym.res.cycles (postState s) :=
  symRun_sound postSym postAt s hp (by simp [Result.obligs,postSym.res,Oblig.all] <;> decide)

def writeCode : List (BitVec 32) := [0x03b49c13#32, 0x03bc5c13#32, 0x02f49e93#32, 0x035ede93#32, 0x005e9e93#32, 0x01dc6c33#32, 0x00c49e93#32, 0x01eede93#32, 0x010e9e93#32, 0x01dc6c33#32, 0x00b99e93#32, 0x032ede93#32, 0x032e9e93#32, 0x01dc6c33#32, 0xd98dbc23#32, 0x00098c13#32, 0x035c5c13#32, 0x00048e93#32, 0x034ede93#32, 0x00be9e93#32, 0x01dc6c33#32, 0x03c91e93#32, 0x03cede93#32, 0x017e9e93#32, 0x01dc6c33#32, 0x02591e93#32, 0x030ede93#32, 0x01be9e93#32, 0x01dc6c33#32, 0x00e91e93#32, 0x030ede93#32, 0x02be9e93#32, 0x01dc6c33#32, 0x00291e93#32, 0x03bede93#32, 0x03be9e93#32, 0x01dc6c33#32, 0xdb8db023#32, 0x00090c13#32, 0x03ec5c13#32, 0x03799e93#32, 0x037ede93#32, 0x002e9e93#32, 0x01dc6c33#32, 0x02099e93#32, 0x030ede93#32, 0x00be9e93#32, 0x01dc6c33#32, 0x023b9e93#32, 0x023ede93#32, 0x01be9e93#32, 0x01dc6c33#32, 0xdb8db423#32, 0x00000513#32, 0x00100293#32]
shrincs_block writeSym := symRun {} writeCode 0x1bb4#64 58
private theorem writeAt : CodeAt signImage 0x1bb4#64 writeCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev writeState (s : MachineState) := writeSym.res.toState s
theorem writeSteps (s : MachineState) (hp : s.pc=0x1bb4#64) (hb : s.getReg .x27 = 4096#64) :
    Steps signImage s writeSym.res.steps writeSym.res.cycles (writeState s) :=
  symRun_sound writeSym writeAt s hp (by simp [Result.obligs,writeSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hb] <;> decide)

def rejectCode : List (BitVec 32) := [0x00100293#32, 0x00100513#32]
shrincs_block rejectSym := symRun {} rejectCode 0x10bc#64 5
private theorem rejectAt : CodeAt signImage 0x10bc#64 rejectCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev rejectState (s : MachineState) := rejectSym.res.toState s
theorem rejectSteps (s : MachineState) (hp : s.pc=0x10bc#64) :
    Steps signImage s rejectSym.res.steps rejectSym.res.cycles (rejectState s) :=
  symRun_sound rejectSym rejectAt s hp (by simp [Result.obligs,rejectSym.res,Oblig.all] <;> decide)

theorem successFetch (s : MachineState) (hp : s.pc=0x1c90#64) : fetch signImage s = some (.base .ECALL) := by
  have hc : CodeAt signImage 0x1c90#64 [0x00000073#32] := slice (by decide) (by decide) (by decide) rfl
  rw [CodeAt.fetch hc s hp]; rfl

theorem rejectFetch (s : MachineState) (hp : s.pc=0x10c4#64) : fetch signImage s = some (.base .ECALL) := by
  have hc : CodeAt signImage 0x10c4#64 [0x00000073#32] := slice (by decide) (by decide) (by decide) rfl
  rw [CodeAt.fetch hc s hp]; rfl

end ShrincsGolfCandidate.Wct5.Machine.GridSignBlocks
