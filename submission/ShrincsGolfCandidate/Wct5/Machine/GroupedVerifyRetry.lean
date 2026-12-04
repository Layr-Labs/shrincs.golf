import ShrincsGolfCandidate.Wct5.Machine.RvTactic
import ShrincsGolfCandidate.Wct5.Machine.Images

namespace ShrincsGolfCandidate.Wct5.Machine.GroupedVerifyRetry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Wct5.Machine.Rv
open ShrincsGolfCandidate.Wct5.Machine.Images (verifyImage)
set_option maxRecDepth 16000

private theorem slice {a : Word} {ws : List (BitVec 32)} (ha : 0x1000 ≤ a.toNat)
    (hal : a.toNat % 4 = 0) (hb : a.toNat + 4*ws.length < 2^64)
    (hw : (verifyImage.code.drop ((a.toNat-0x1000)/4)).take ws.length = ws) : CodeAt verifyImage a ws :=
  ⟨ha,hal,hb,hw ▸ List.take_prefix _ _⟩

def msgPostCode : List (BitVec 32) := [
  0x24050ce3#32
]
shrincs_block msgPostSym := symRun {} msgPostCode 0x1074#64 3
theorem msgPostAt : CodeAt verifyImage 0x1074#64 msgPostCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev msgPostState (s : MachineState) := msgPostSym.res.toState s
theorem msgPostSteps (s : MachineState) (hp : s.pc = 0x1074#64)  :
    Steps verifyImage s msgPostSym.res.steps msgPostSym.res.cycles (msgPostState s) := by
  exact symRun_sound msgPostSym msgPostAt s hp (by simp [Result.obligs, msgPostSym.res, Oblig.all])

def msgGuardCode : List (BitVec 32) := [
  0x000013b7#32, 0x0003b303#32, 0x02035e13#32, 0x003e7e13#32, 0x00300e93#32, 0x01de0c63#32
]
shrincs_block msgGuardSym := symRun {} msgGuardCode 0x1acc#64 8
theorem msgGuardAt : CodeAt verifyImage 0x1acc#64 msgGuardCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev msgGuardState (s : MachineState) := msgGuardSym.res.toState s
theorem msgGuardSteps (s : MachineState) (hp : s.pc = 0x1acc#64)  :
    Steps verifyImage s msgGuardSym.res.steps msgGuardSym.res.cycles (msgGuardState s) := by
  exact symRun_sound msgGuardSym msgGuardAt s hp (by simp [Result.obligs, msgGuardSym.res, Oblig.all])

def msgIncCode : List (BitVec 32) := [
  0x00100e93#32, 0x020e9e93#32, 0x01d30333#32, 0x0063b023#32, 0xd64ff06f#32
]
shrincs_block msgIncSym := symRun {} msgIncCode 0x1ae4#64 7
theorem msgIncAt : CodeAt verifyImage 0x1ae4#64 msgIncCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev msgIncState (s : MachineState) := msgIncSym.res.toState s
theorem msgIncSteps (s : MachineState) (hp : s.pc = 0x1ae4#64) (hb : s.getReg .x7 = 4096#64) :
    Steps verifyImage s msgIncSym.res.steps msgIncSym.res.cycles (msgIncState s) := by
  exact symRun_sound msgIncSym msgIncAt s hp (by simp [Result.obligs, msgIncSym.res, Oblig.all, Oblig.holds, Addr.eval,E.eval,hb]; decide)

def msgEndCode : List (BitVec 32) := [
  0xfd4ff06f#32
]
shrincs_block msgEndSym := symRun {} msgEndCode 0x1af8#64 3
theorem msgEndAt : CodeAt verifyImage 0x1af8#64 msgEndCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev msgEndState (s : MachineState) := msgEndSym.res.toState s
theorem msgEndSteps (s : MachineState) (hp : s.pc = 0x1af8#64)  :
    Steps verifyImage s msgEndSym.res.steps msgEndSym.res.cycles (msgEndState s) := by
  exact symRun_sound msgEndSym msgEndAt s hp (by simp [Result.obligs, msgEndSym.res, Oblig.all])

def msgHashCode : List (BitVec 32) := [
  0x00000293#32, 0x00038513#32, 0x04000593#32, 0x00001637#32, 0x24060613#32, 0x00000073#32
]
shrincs_block msgHashSym := symRun {} msgHashCode 0x1058#64 8
theorem msgHashAt : CodeAt verifyImage 0x1058#64 msgHashCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev msgHashState (s : MachineState) := msgHashSym.res.toState s
theorem msgHashSteps (s : MachineState) (hp : s.pc = 0x1058#64)  :
    Steps verifyImage s msgHashSym.res.steps msgHashSym.res.cycles (msgHashState s) := by
  exact symRun_sound msgHashSym msgHashAt s hp (by simp [Result.obligs, msgHashSym.res, Oblig.all])

def wotsPostCode : List (BitVec 32) := [
  0x06050ce3#32
]
shrincs_block wotsPostSym := symRun {} wotsPostCode 0x1284#64 3
theorem wotsPostAt : CodeAt verifyImage 0x1284#64 wotsPostCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev wotsPostState (s : MachineState) := wotsPostSym.res.toState s
theorem wotsPostSteps (s : MachineState) (hp : s.pc = 0x1284#64)  :
    Steps verifyImage s wotsPostSym.res.steps wotsPostSym.res.cycles (wotsPostState s) := by
  exact symRun_sound wotsPostSym wotsPostAt s hp (by simp [Result.obligs, wotsPostSym.res, Oblig.all])

def wotsGuardCode : List (BitVec 32) := [
  0x00001337#32, 0x00033e03#32, 0x018e5e93#32, 0x001efe93#32, 0x00100f13#32, 0x01ee8c63#32
]
shrincs_block wotsGuardSym := symRun {} wotsGuardCode 0x1afc#64 8
theorem wotsGuardAt : CodeAt verifyImage 0x1afc#64 wotsGuardCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev wotsGuardState (s : MachineState) := wotsGuardSym.res.toState s
theorem wotsGuardSteps (s : MachineState) (hp : s.pc = 0x1afc#64)  :
    Steps verifyImage s wotsGuardSym.res.steps wotsGuardSym.res.cycles (wotsGuardState s) := by
  exact symRun_sound wotsGuardSym wotsGuardAt s hp (by simp [Result.obligs, wotsGuardSym.res, Oblig.all])

def wotsIncCode : List (BitVec 32) := [
  0x00100e93#32, 0x018e9e93#32, 0x01de0e33#32, 0x01c33023#32, 0xf44ff06f#32
]
shrincs_block wotsIncSym := symRun {} wotsIncCode 0x1b14#64 7
theorem wotsIncAt : CodeAt verifyImage 0x1b14#64 wotsIncCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev wotsIncState (s : MachineState) := wotsIncSym.res.toState s
theorem wotsIncSteps (s : MachineState) (hp : s.pc = 0x1b14#64) (hb : s.getReg .x6 = 4096#64) :
    Steps verifyImage s wotsIncSym.res.steps wotsIncSym.res.cycles (wotsIncState s) := by
  exact symRun_sound wotsIncSym wotsIncAt s hp (by simp [Result.obligs, wotsIncSym.res, Oblig.all, Oblig.holds, Addr.eval,E.eval,hb]; decide)

def wotsEndCode : List (BitVec 32) := [
  0xfa4ff06f#32
]
shrincs_block wotsEndSym := symRun {} wotsEndCode 0x1b28#64 3
theorem wotsEndAt : CodeAt verifyImage 0x1b28#64 wotsEndCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev wotsEndState (s : MachineState) := wotsEndSym.res.toState s
theorem wotsEndSteps (s : MachineState) (hp : s.pc = 0x1b28#64)  :
    Steps verifyImage s wotsEndSym.res.steps wotsEndSym.res.cycles (wotsEndState s) := by
  exact symRun_sound wotsEndSym wotsEndAt s hp (by simp [Result.obligs, wotsEndSym.res, Oblig.all])

def wotsHashCode : List (BitVec 32) := [
  0x00000293#32, 0x00030513#32, 0x04000593#32, 0x00001637#32, 0x20060613#32, 0x00000073#32
]
shrincs_block wotsHashSym := symRun {} wotsHashCode 0x1268#64 8
theorem wotsHashAt : CodeAt verifyImage 0x1268#64 wotsHashCode :=
  slice (by decide) (by decide) (by decide) rfl
abbrev wotsHashState (s : MachineState) := wotsHashSym.res.toState s
theorem wotsHashSteps (s : MachineState) (hp : s.pc = 0x1268#64)  :
    Steps verifyImage s wotsHashSym.res.steps wotsHashSym.res.cycles (wotsHashState s) := by
  exact symRun_sound wotsHashSym wotsHashAt s hp (by simp [Result.obligs, wotsHashSym.res, Oblig.all])

/-- On a rejected digest the branch enters the retry block. The positive branch
    enters the same continuation used by the scalar verifier. -/
theorem msgPost_pc (s : MachineState) : (msgPostState s).pc =
    if s.getReg .x10 = 0#64 then 0x1acc#64 else 0x1078#64 := by
  simp [msgPostState,Result.toState_pc,msgPostSym.res,E.eval,CmpOp.eval]

theorem msgGuard_pc (s : MachineState) : (msgGuardState s).pc =
    if (((s.getMem 4096#64) >>> 32) &&& 3#64) = 3#64 then 0x1af8#64 else 0x1ae4#64 := by
  simp [msgGuardState,Result.toState_pc,msgGuardSym.res,E.eval,CmpOp.eval,BinOp.eval]

/-- A failed final candidate enters the verifier failure routine. -/
theorem msgEnd_pc (s : MachineState) : (msgEndState s).pc = 0x12cc#64 := rfl

abbrev msgNext (s : MachineState) := msgIncState (msgGuardState s)

theorem msgNext_pc (s : MachineState) : (msgNext s).pc = 0x1058#64 := rfl

theorem msgNext_header (s : MachineState) :
    (msgNext s).getMem 4096#64 = s.getMem 4096#64 + 4294967296#64 := rfl

theorem msgNext_frame (s : MachineState) (a : Word) (ha : a ≠ 4096#64) :
    (msgNext s).getMem a = s.getMem a := by
  change (if a = 4096#64 then _ else s.getMem a) = _
  simp [ha]

theorem msgNext_steps (s : MachineState) (hp : s.pc = 0x1acc#64)
    (hr : (((s.getMem 4096#64) >>> 32) &&& 3#64) ≠ 3#64) :
    Steps verifyImage s 11 11 (msgNext s) := by
  have hp' := msgGuard_pc s
  rw [if_neg hr] at hp'
  exact (msgGuardSteps s hp).trans (msgIncSteps (msgGuardState s) hp' rfl)

theorem msgExhaust_steps (s : MachineState) (hp : s.pc = 0x1acc#64)
    (hr : (((s.getMem 4096#64) >>> 32) &&& 3#64) = 3#64) :
    Steps verifyImage s 7 7 (msgEndState (msgGuardState s)) := by
  have hp' := msgGuard_pc s
  rw [if_pos hr] at hp'
  exact (msgGuardSteps s hp).trans (msgEndSteps (msgGuardState s) hp')

/-- The retry issues exactly one 64-byte query with the original input and output buffers. -/
theorem msgHash_args (s : MachineState) :
    (msgHashState (msgNext s)).pc = 0x106c#64 ∧
    (msgHashState (msgNext s)).getReg .x5 = 0#64 ∧
    (msgHashState (msgNext s)).getReg .x10 = 4096#64 ∧
    (msgHashState (msgNext s)).getReg .x11 = 64#64 ∧
    (msgHashState (msgNext s)).getReg .x12 = 0x1240#64 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- On a rejected digest the branch enters the retry block. The positive branch
    enters the same continuation used by the scalar verifier. -/
theorem wotsPost_pc (s : MachineState) : (wotsPostState s).pc =
    if s.getReg .x10 = 0#64 then 0x1afc#64 else 0x1288#64 := by
  simp [wotsPostState,Result.toState_pc,wotsPostSym.res,E.eval,CmpOp.eval]

theorem wotsGuard_pc (s : MachineState) : (wotsGuardState s).pc =
    if (((s.getMem 4096#64) >>> 24) &&& 1#64) = 1#64 then 0x1b28#64 else 0x1b14#64 := by
  simp [wotsGuardState,Result.toState_pc,wotsGuardSym.res,E.eval,CmpOp.eval,BinOp.eval]

/-- A failed final candidate enters the verifier failure routine. -/
theorem wotsEnd_pc (s : MachineState) : (wotsEndState s).pc = 0x12cc#64 := rfl

abbrev wotsNext (s : MachineState) := wotsIncState (wotsGuardState s)

theorem wotsNext_pc (s : MachineState) : (wotsNext s).pc = 0x1268#64 := rfl

theorem wotsNext_header (s : MachineState) :
    (wotsNext s).getMem 4096#64 = s.getMem 4096#64 + 16777216#64 := rfl

theorem wotsNext_frame (s : MachineState) (a : Word) (ha : a ≠ 4096#64) :
    (wotsNext s).getMem a = s.getMem a := by
  change (if a = 4096#64 then _ else s.getMem a) = _
  simp [ha]

theorem wotsNext_steps (s : MachineState) (hp : s.pc = 0x1afc#64)
    (hr : (((s.getMem 4096#64) >>> 24) &&& 1#64) ≠ 1#64) :
    Steps verifyImage s 11 11 (wotsNext s) := by
  have hp' := wotsGuard_pc s
  rw [if_neg hr] at hp'
  exact (wotsGuardSteps s hp).trans (wotsIncSteps (wotsGuardState s) hp' rfl)

theorem wotsExhaust_steps (s : MachineState) (hp : s.pc = 0x1afc#64)
    (hr : (((s.getMem 4096#64) >>> 24) &&& 1#64) = 1#64) :
    Steps verifyImage s 7 7 (wotsEndState (wotsGuardState s)) := by
  have hp' := wotsGuard_pc s
  rw [if_pos hr] at hp'
  exact (wotsGuardSteps s hp).trans (wotsEndSteps (wotsGuardState s) hp')

/-- The retry issues exactly one 64-byte query with the original input and output buffers. -/
theorem wotsHash_args (s : MachineState) :
    (wotsHashState (wotsNext s)).pc = 0x127c#64 ∧
    (wotsHashState (wotsNext s)).getReg .x5 = 0#64 ∧
    (wotsHashState (wotsNext s)).getReg .x10 = 4096#64 ∧
    (wotsHashState (wotsNext s)).getReg .x11 = 64#64 ∧
    (wotsHashState (wotsNext s)).getReg .x12 = 0x1200#64 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end ShrincsGolfCandidate.Wct5.Machine.GroupedVerifyRetry
