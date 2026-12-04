import ShrincsGolfCandidate.Wct5.Machine.RvTactic
import ShrincsGolfCandidate.Wct5.Machine.Images

namespace ShrincsGolfCandidate.Wct5.Machine.BipVerifyBlocks

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Wct5.Machine.Rv ShrincsGolfCandidate.Wct5.Machine.Images
set_option maxRecDepth 16000

private theorem slice {a : Word} {ws : List (BitVec 32)} (ha : 0x1000 ≤ a.toNat)
    (hal : a.toNat % 4 = 0) (hb : a.toNat + 4*ws.length < 2^64)
    (hw : (verifyImage.code.drop ((a.toNat-0x1000)/4)).take ws.length = ws) : CodeAt verifyImage a ws :=
  ⟨ha,hal,hb,hw ▸ List.take_prefix _ _⟩

def entryCode : List (BitVec 32) := [
  0x1910006f#32
]
shrincs_block entrySym := symRun {} entryCode 0x1000#64 3
private theorem entryAt : CodeAt verifyImage 0x1000#64 entryCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev entryState (s : MachineState) : MachineState := entrySym.res.toState s
theorem entrySteps (s : MachineState) (hp : s.pc = 0x1000#64) :
    Steps verifyImage s entrySym.res.steps entrySym.res.cycles (entryState s) := by
  exact symRun_sound entrySym entryAt s hp (by simp [Result.obligs, entrySym.res, Oblig.all])

def frontCode : List (BitVec 32) := [
  0x00001db7#32, 0xd98db403#32, 0xda0db483#32, 0xda8db903#32, 0x00891b93#32, 0x023bdb93#32,
  0x1fd472b7#32, 0x5cc2829b#32, 0x185bf663#32
]
shrincs_block frontSym := symRun {} frontCode 0x1990#64 11
private theorem frontAt : CodeAt verifyImage 0x1990#64 frontCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev frontState (s : MachineState) : MachineState := frontSym.res.toState s
theorem frontSteps (s : MachineState) (hp : s.pc = 0x1990#64) :
    Steps verifyImage s frontSym.res.steps frontSym.res.cycles (frontState s) := by
  exact symRun_sound frontSym frontAt s hp (by simp [Result.obligs, frontSym.res, Oblig.all])

def initCode : List (BitVec 32) := [
  0x09200a93#32, 0x00500b13#32, 0x00000a13#32
]
shrincs_block initSym := symRun {} initCode 0x19b4#64 5
private theorem initAt : CodeAt verifyImage 0x19b4#64 initCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev initState (s : MachineState) : MachineState := initSym.res.toState s
theorem initSteps (s : MachineState) (hp : s.pc = 0x19b4#64) :
    Steps verifyImage s initSym.res.steps initSym.res.cycles (initState s) := by
  exact symRun_sound initSym initAt s hp (by simp [Result.obligs, initSym.res, Oblig.all])

def callCode : List (BitVec 32) := [
  0x188003ef#32
]
shrincs_block callSym := symRun {} callCode 0x19c0#64 3
private theorem callAt : CodeAt verifyImage 0x19c0#64 callCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev callState (s : MachineState) : MachineState := callSym.res.toState s
theorem callSteps (s : MachineState) (hp : s.pc = 0x19c0#64) :
    Steps verifyImage s callSym.res.steps callSym.res.cycles (callState s) := by
  exact symRun_sound callSym callAt s hp (by simp [Result.obligs, callSym.res, Oblig.all])

def testCode : List (BitVec 32) := [
  0x00abf663#32
]
shrincs_block testSym := symRun {} testCode 0x19c4#64 3
private theorem testAt : CodeAt verifyImage 0x19c4#64 testCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev testState (s : MachineState) : MachineState := testSym.res.toState s
theorem testSteps (s : MachineState) (hp : s.pc = 0x19c4#64) :
    Steps verifyImage s testSym.res.steps testSym.res.cycles (testState s) := by
  exact symRun_sound testSym testAt s hp (by simp [Result.obligs, testSym.res, Oblig.all])

def missCode : List (BitVec 32) := [
  0xfffa8a93#32, 0xff5ff06f#32
]
shrincs_block missSym := symRun {} missCode 0x19c8#64 4
private theorem missAt : CodeAt verifyImage 0x19c8#64 missCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev missState (s : MachineState) : MachineState := missSym.res.toState s
theorem missSteps (s : MachineState) (hp : s.pc = 0x19c8#64) :
    Steps verifyImage s missSym.res.steps missSym.res.cycles (missState s) := by
  exact symRun_sound missSym missAt s hp (by simp [Result.obligs, missSym.res, Oblig.all])

def foundCode : List (BitVec 32) := [
  0x008a1a13#32, 0x015a6a33#32, 0x40ab8bb3#32, 0xfffa8a93#32, 0xfffb0b13#32, 0xfc0b1ee3#32
]
shrincs_block foundSym := symRun {} foundCode 0x19d0#64 8
private theorem foundAt : CodeAt verifyImage 0x19d0#64 foundCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev foundState (s : MachineState) : MachineState := foundSym.res.toState s
theorem foundSteps (s : MachineState) (hp : s.pc = 0x19d0#64) :
    Steps verifyImage s foundSym.res.steps foundSym.res.cycles (foundState s) := by
  exact symRun_sound foundSym foundAt s hp (by simp [Result.obligs, foundSym.res, Oblig.all])

def gapsCode : List (BitVec 32) := [
  0x008a1293#32, 0x405a0a33#32, 0x000102b7#32, 0x1012829b#32, 0x01029293#32, 0x10028293#32,
  0x405a0a33#32, 0x010102b7#32, 0x1012829b#32, 0x00f29293#32, 0x08028293#32, 0x0142f2b3#32,
  0x12029263#32
]
shrincs_block gapsSym := symRun {} gapsCode 0x19e8#64 15
private theorem gapsAt : CodeAt verifyImage 0x19e8#64 gapsCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev gapsState (s : MachineState) : MachineState := gapsSym.res.toState s
theorem gapsSteps (s : MachineState) (hp : s.pc = 0x19e8#64) :
    Steps verifyImage s gapsSym.res.steps gapsSym.res.cycles (gapsState s) := by
  exact symRun_sound gapsSym gapsAt s hp (by simp [Result.obligs, gapsSym.res, Oblig.all])

def writeCode : List (BitVec 32) := [
  0x03b41e93#32, 0x03bede93#32, 0x000e8c13#32, 0x03041e93#32, 0x035ede93#32, 0x006e9e93#32,
  0x01dc6c33#32, 0x00e41e93#32, 0x01eede93#32, 0x012e9e93#32, 0x01dc6c33#32, 0x02949e93#32,
  0x034ede93#32, 0x034e9e93#32, 0x01dc6c33#32, 0x02549e93#32, 0x03cede93#32, 0x000e8c93#32,
  0x039a1e93#32, 0x039ede93#32, 0x004e9e93#32, 0x01dcecb3#32, 0x01549e93#32, 0x030ede93#32,
  0x00be9e93#32, 0x01dcecb3#32, 0x031a1e93#32, 0x039ede93#32, 0x01be9e93#32, 0x01dcecb3#32,
  0x00549e93#32, 0x030ede93#32, 0x022e9e93#32, 0x01dcecb3#32, 0x029a1e93#32, 0x039ede93#32,
  0x032e9e93#32, 0x01dcecb3#32, 0x03b4de93#32, 0x039e9e93#32, 0x01dcecb3#32, 0x03e91e93#32,
  0x03eede93#32, 0x03ee9e93#32, 0x01dcecb3#32, 0x03591e93#32, 0x037ede93#32, 0x000e8d13#32,
  0x021a1e93#32, 0x039ede93#32, 0x009e9e93#32, 0x01dd6d33#32, 0x02591e93#32, 0x030ede93#32,
  0x010e9e93#32, 0x01dd6d33#32, 0x019a1e93#32, 0x039ede93#32, 0x020e9e93#32, 0x01dd6d33#32,
  0x03245e93#32, 0x027e9e93#32, 0x01dd6d33#32, 0x03549e93#32, 0x035ede93#32, 0x035e9e93#32,
  0x01dd6d33#32, 0xd98dbc23#32, 0xdb9db023#32, 0xdbadb423#32, 0x000012b7#32, 0xcccff06f#32
]
shrincs_block writeSym := symRun {} writeCode 0x1a1c#64 74
private theorem writeAt : CodeAt verifyImage 0x1a1c#64 writeCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev writeState (s : MachineState) : MachineState := writeSym.res.toState s
theorem writeSteps (s : MachineState) (hp : s.pc = 0x1a1c#64) (hb : s.getReg .x27 = 4096#64) :
    Steps verifyImage s writeSym.res.steps writeSym.res.cycles (writeState s) := by
  exact symRun_sound writeSym writeAt s hp (by simp [Result.obligs, writeSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hb] <;> decide)

def rejectCode : List (BitVec 32) := [
  0x00100293#32, 0x00100513#32
]
shrincs_block rejectSym := symRun {} rejectCode 0x1b3c#64 4
private theorem rejectAt : CodeAt verifyImage 0x1b3c#64 rejectCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev rejectState (s : MachineState) : MachineState := rejectSym.res.toState s
theorem rejectSteps (s : MachineState) (hp : s.pc = 0x1b3c#64) :
    Steps verifyImage s rejectSym.res.steps rejectSym.res.cycles (rejectState s) := by
  exact symRun_sound rejectSym rejectAt s hp (by simp [Result.obligs, rejectSym.res, Oblig.all])

end ShrincsGolfCandidate.Wct5.Machine.BipVerifyBlocks
