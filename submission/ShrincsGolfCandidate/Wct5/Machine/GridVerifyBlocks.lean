import ShrincsGolfCandidate.Wct5.Machine.RvTactic
import ShrincsGolfCandidate.Wct5.Machine.Images
import ShrincsGolfCandidate.Wct5.Machine.GridWords

namespace ShrincsGolfCandidate.Wct5.Machine.GridVerifyBlocks

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Wct5.Machine.Rv ShrincsGolfCandidate.Wct5.Machine.Images
set_option maxRecDepth 16000

private theorem slice {a : Word} {ws : List (BitVec 32)} (ha : 0x1000 ≤ a.toNat)
    (hal : a.toNat % 4 = 0) (hb : a.toNat + 4*ws.length < 2^64)
    (hw : (verifyImage.code.drop ((a.toNat-0x1000)/4)).take ws.length = ws) : CodeAt verifyImage a ws :=
  ⟨ha,hal,hb,hw ▸ List.take_prefix _ _⟩

def entryCode : List (BitVec 32) := [
  0x7d80006f#32
]
shrincs_block entrySym := symRun {} entryCode 0x1000#64 3
private theorem entryAt : CodeAt verifyImage 0x1000#64 entryCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev entryState (s : MachineState) : MachineState := entrySym.res.toState s
theorem entrySteps (s : MachineState) (hp : s.pc = 0x1000#64) :
    Steps verifyImage s entrySym.res.steps entrySym.res.cycles (entryState s) := by
  exact symRun_sound entrySym entryAt s hp (by simp [Result.obligs, entrySym.res, Oblig.all])

def frontCode : List (BitVec 32) := [
  0x00001db7#32, 0xdb8db403#32, 0xdc0db483#32, 0xdc8db903#32, 0x02c41c13#32, 0x02cc5c13#32,
  0x00000c93#32, 0x00000d13#32, 0x03891b93#32, 0x038bdb93#32, 0x01eb9b93#32, 0x0224d293#32,
  0x005bebb3#32, 0x2b800293#32, 0x025bf9b3#32, 0x025bdbb3#32, 0x126fd2b7#32, 0x6802829b#32,
  0x125bfa63#32
]
shrincs_block frontSym := symRun {} frontCode 0x17d8#64 21
private theorem frontAt : CodeAt verifyImage 0x17d8#64 frontCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev frontState (s : MachineState) : MachineState := frontSym.res.toState s
theorem frontSteps (s : MachineState) (hp : s.pc = 0x17d8#64) :
    Steps verifyImage s frontSym.res.steps frontSym.res.cycles (frontState s) := by
  exact symRun_sound frontSym frontAt s hp (by simp [Result.obligs, frontSym.res, Oblig.all])

def initCode : List (BitVec 32) := [
  0x08300a93#32, 0x00500b13#32, 0x00000a13#32
]
shrincs_block initSym := symRun {} initCode 0x1824#64 5
private theorem initAt : CodeAt verifyImage 0x1824#64 initCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev initState (s : MachineState) : MachineState := initSym.res.toState s
theorem initSteps (s : MachineState) (hp : s.pc = 0x1824#64) :
    Steps verifyImage s initSym.res.steps initSym.res.cycles (initState s) := by
  exact symRun_sound initSym initAt s hp (by simp [Result.obligs, initSym.res, Oblig.all])

def callCode : List (BitVec 32) := [
  0x130003ef#32
]
shrincs_block callSym := symRun {} callCode 0x1830#64 3
private theorem callAt : CodeAt verifyImage 0x1830#64 callCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev callState (s : MachineState) : MachineState := callSym.res.toState s
theorem callSteps (s : MachineState) (hp : s.pc = 0x1830#64) :
    Steps verifyImage s callSym.res.steps callSym.res.cycles (callState s) := by
  exact symRun_sound callSym callAt s hp (by simp [Result.obligs, callSym.res, Oblig.all])

def testCode : List (BitVec 32) := [
  0x00abf663#32
]
shrincs_block testSym := symRun {} testCode 0x1834#64 3
private theorem testAt : CodeAt verifyImage 0x1834#64 testCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev testState (s : MachineState) : MachineState := testSym.res.toState s
theorem testSteps (s : MachineState) (hp : s.pc = 0x1834#64) :
    Steps verifyImage s testSym.res.steps testSym.res.cycles (testState s) := by
  exact symRun_sound testSym testAt s hp (by simp [Result.obligs, testSym.res, Oblig.all])

def missCode : List (BitVec 32) := [
  0xfffa8a93#32, 0xff5ff06f#32
]
shrincs_block missSym := symRun {} missCode 0x1838#64 4
private theorem missAt : CodeAt verifyImage 0x1838#64 missCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev missState (s : MachineState) : MachineState := missSym.res.toState s
theorem missSteps (s : MachineState) (hp : s.pc = 0x1838#64) :
    Steps verifyImage s missSym.res.steps missSym.res.cycles (missState s) := by
  exact symRun_sound missSym missAt s hp (by simp [Result.obligs, missSym.res, Oblig.all])

def foundCode : List (BitVec 32) := [
  0x008a1a13#32, 0x015a6a33#32, 0x40ab8bb3#32, 0xfffa8a93#32, 0xfffb0b13#32, 0xfc0b1ee3#32
]
shrincs_block foundSym := symRun {} foundCode 0x1840#64 8
private theorem foundAt : CodeAt verifyImage 0x1840#64 foundCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev foundState (s : MachineState) : MachineState := foundSym.res.toState s
theorem foundSteps (s : MachineState) (hp : s.pc = 0x1840#64) :
    Steps verifyImage s foundSym.res.steps foundSym.res.cycles (foundState s) := by
  exact symRun_sound foundSym foundAt s hp (by simp [Result.obligs, foundSym.res, Oblig.all])

def gapsCode : List (BitVec 32) := [
  0x008a1293#32, 0x405a0a33#32, 0x000102b7#32, 0x1012829b#32, 0x01029293#32, 0x10028293#32,
  0x405a0a33#32
]
shrincs_block gapsSym := symRun {} gapsCode 0x1858#64 9
private theorem gapsAt : CodeAt verifyImage 0x1858#64 gapsCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev gapsState (s : MachineState) : MachineState := gapsSym.res.toState s
theorem gapsSteps (s : MachineState) (hp : s.pc = 0x1858#64) :
    Steps verifyImage s gapsSym.res.steps gapsSym.res.cycles (gapsState s) := by
  exact symRun_sound gapsSym gapsAt s hp (by simp [Result.obligs, gapsSym.res, Oblig.all])

def writeCode : List (BitVec 32) := [
  0x01f41e93#32, 0x033ede93#32, 0x017e9e93#32, 0x01dc6c33#32, 0x02499e93#32, 0x01dc6c33#32,
  0x01241e93#32, 0x033ede93#32, 0x033e9e93#32, 0x01dc6c33#32, 0x038a1e93#32, 0x038ede93#32,
  0x01dcecb3#32, 0x00541e93#32, 0x033ede93#32, 0x00be9e93#32, 0x01dcecb3#32, 0x030a1e93#32,
  0x038ede93#32, 0x018e9e93#32, 0x01dcecb3#32, 0x03b45e93#32, 0x023e9e93#32, 0x01dcecb3#32,
  0x03849e93#32, 0x038ede93#32, 0x028e9e93#32, 0x01dcecb3#32, 0x028a1e93#32, 0x038ede93#32,
  0x030e9e93#32, 0x01dcecb3#32, 0x03349e93#32, 0x03bede93#32, 0x03be9e93#32, 0x01dcecb3#32,
  0x02b49e93#32, 0x038ede93#32, 0x01dd6d33#32, 0x020a1e93#32, 0x038ede93#32, 0x008e9e93#32,
  0x01dd6d33#32, 0x01e49e93#32, 0x033ede93#32, 0x013e9e93#32, 0x01dd6d33#32, 0x018a1e93#32,
  0x038ede93#32, 0x020e9e93#32, 0x01dd6d33#32, 0xdb8dbc23#32, 0xdd9db023#32, 0xddadb423#32,
  0x000012b7#32, 0xeb4ff06f#32
]
shrincs_block writeSym := symRun {} writeCode 0x1874#64 58
private theorem writeAt : CodeAt verifyImage 0x1874#64 writeCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev writeState (s : MachineState) : MachineState := writeSym.res.toState s
theorem writeSteps (s : MachineState) (hp : s.pc = 0x1874#64) (hb : s.getReg .x27 = 4096#64) :
    Steps verifyImage s writeSym.res.steps writeSym.res.cycles (writeState s) := by
  exact symRun_sound writeSym writeAt s hp (by simp [Result.obligs, writeSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hb] <;> decide)

def rejectCode : List (BitVec 32) := [
  0x00100513#32, 0x00100293#32
]
shrincs_block rejectSym := symRun {} rejectCode 0x1954#64 4
private theorem rejectAt : CodeAt verifyImage 0x1954#64 rejectCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev rejectState (s : MachineState) : MachineState := rejectSym.res.toState s
theorem rejectSteps (s : MachineState) (hp : s.pc = 0x1954#64) :
    Steps verifyImage s rejectSym.res.steps rejectSym.res.cycles (rejectState s) := by
  exact symRun_sound rejectSym rejectAt s hp (by simp [Result.obligs, rejectSym.res, Oblig.all])

end ShrincsGolfCandidate.Wct5.Machine.GridVerifyBlocks
