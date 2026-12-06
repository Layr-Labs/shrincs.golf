import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodePrefix
import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeWire
import ShrincsGolfCandidate.F139_2846.Machine.RvPath

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeQuotient

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeFrame
open ShrincsGolfCandidate.F139_2846.Machine.VerifyInputs (Loaded)

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

def wireOffset (i : Fin 5) : Nat := 2612 + 12 * i.val
def wireAddr (i : Fin 5) : Word := BitVec.ofNat 64 (80 + wireOffset i)
def shiftBits (i : Fin 5) : Word := BitVec.ofNat 64 (8 * (wireAddr i).toNat)

structure ReadAt (s : MachineState) (i : Fin 5) : Prop where
  pc : s.pc = 0x15f8#64
  maskHi : s.getReg .x19 = 8589934584#64
  shift : s.getReg .x24 = shiftBits i
  input : s.getReg .x25 = wireAddr i
  maskLo : s.getReg .x27 = 3064#64

private def readState (i : Fin 5) : SymState :=
  let regs := RegFile.init.set .x19 (.c 8589934584#64)
  let regs := regs.set .x24 (.c (shiftBits i))
  let regs := regs.set .x25 (.c (wireAddr i))
  { SymState.init with regs := regs.set .x27 (.c 3064#64) }

shrincs_block readQ0 := pathRun {} verifyImage 0x1648#64 22 0x15f8#64 (readState 0)
shrincs_block readQ1 := pathRun {} verifyImage 0x1648#64 22 0x15f8#64 (readState 1)
shrincs_block readQ2 := pathRun {} verifyImage 0x1648#64 22 0x15f8#64 (readState 2)
shrincs_block readQ3 := pathRun {} verifyImage 0x1648#64 22 0x15f8#64 (readState 3)
shrincs_block readQ4 := pathRun {} verifyImage 0x1648#64 22 0x15f8#64 (readState 4)

private def readResult (i : Fin 5) : Result :=
  [readQ0.res, readQ1.res, readQ2.res, readQ3.res, readQ4.res][i.val]

private theorem readRun (i : Fin 5) :
    pathRun {} verifyImage 0x1648#64 22 0x15f8#64 (readState i) = some (readResult i) := by
  fin_cases i
  exacts [readQ0, readQ1, readQ2, readQ3, readQ4]

private def loadExpr (p : Word) : E :=
  let a := alignToDword p
  if byteOffset p = 0 then .ld (.c a)
  else .bin .or (.bin .sll (.ld (.c (a + 8#64))) (.c (-32#64)))
    (.bin .srl (.ld (.c a)) (.c 32#64))

private theorem loadExpr_eval (s : MachineState) (p : Word)
    (h : byteOffset p = 0 ∨ byteOffset p = 4) :
    (loadExpr p).eval s = VerifyDecodeWire.unaligned s p := by
  rcases h with h | h
  · simp only [loadExpr, VerifyDecodeWire.unaligned, h, Nat.mul_zero, if_true, E.eval]
  · simp only [loadExpr, VerifyDecodeWire.unaligned, h, if_neg (by decide : (4 : Nat) ≠ 0),
      if_neg (by decide : (8 : Nat) * 4 ≠ 0), E.eval, BinOp.eval]
    exact BitVec.or_comm _ _

private theorem readLow (s : MachineState) (i : Fin 5) :
    ((readResult i).toState s).getReg .x12 = VerifyDecodeWire.unaligned s (wireAddr i) := by
  have he : (readResult i).st.regs.get .x12 = loadExpr (wireAddr i) := by
    fin_cases i <;> rfl
  rw [Result.toState_getReg, he]
  exact loadExpr_eval s _ (by fin_cases i <;> decide)

private theorem readHigh (s : MachineState) (i : Fin 5) :
    ((readResult i).toState s).getReg .x11 = VerifyDecodeWire.unaligned s (wireAddr i + 8#64) := by
  have he : (readResult i).st.regs.get .x11 = loadExpr (wireAddr i + 8#64) := by
    fin_cases i <;> rfl
  rw [Result.toState_getReg, he]
  exact loadExpr_eval s _ (by fin_cases i <;> decide)

private theorem readState_eq (s : MachineState) (i : Fin 5) (hs : ReadAt s i) :
    (readState i).toState s 0x15f8#64 = s := by
  refine MachineState.ext' ?_ rfl rfl hs.pc.symm rfl rfl rfl rfl
  funext r
  cases r <;> first | rfl | exact hs.maskHi.symm | exact hs.shift.symm |
    exact hs.input.symm | exact hs.maskLo.symm

abbrev readClobbers : List Reg := [.x11, .x12, .x13, .x14, .x15, .x19, .x24, .x25, .x27]

/-- Read the two overlapping, possibly unaligned words that carry the
    low 96 bits of an authentication quotient. -/
theorem read (s : MachineState) (i : Fin 5) (msg : Message) (pk : PublicKey)
    (raw : Bytes SIG_BYTES) (hs : ReadAt s i) (h : Loaded s msg pk raw) :
    ∃ k t, k ≤ 20 ∧ Steps verifyImage s k k t ∧ t.pc = 0x1648#64 ∧
      t.getReg .x12 = raw.extractLsb' (8 * wireOffset i) 64 ∧
      t.getReg .x11 = raw.extractLsb' (8 * (wireOffset i + 8)) 64 ∧
      t.getReg .x19 = 8589934584#64 ∧ t.getReg .x24 = shiftBits i ∧
      t.getReg .x25 = wireAddr i ∧ t.getReg .x27 = 3064#64 ∧
      t.mem = s.mem ∧ RegsPreserved readClobbers s t := by
  let r := readResult i
  let t := r.toState s
  have ho : ∀ o ∈ r.st.obl, o.holds s := by
    fin_cases i <;> simp [r, readResult, readQ0.res, readQ1.res, readQ2.res, readQ3.res, readQ4.res]
  have hst := (pathRun_sound {} verifyImage 0x1648#64 s 22 0x15f8#64 (readState i) r (readRun i) ho).1
  rw [readState_eq s i hs] at hst
  have hsteps : r.cycles = r.steps := by fin_cases i <;> rfl
  have hmax : r.steps ≤ 20 := by fin_cases i <;> decide
  have hl := VerifyDecodeWire.read s msg pk raw h (wireOffset i) (by fin_cases i <;> decide)
  have hh := VerifyDecodeWire.read s msg pk raw h (wireOffset i + 8) (by fin_cases i <;> decide)
  refine ⟨r.steps, t, hmax, hst.of_eq rfl hsteps, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ((readResult i).toState s).pc = _
    fin_cases i <;> rfl
  · have he : wireAddr i = VerifyDecodeWire.wireBase + BitVec.ofNat 64 (wireOffset i) := by
      fin_cases i <;> rfl
    exact (readLow s i).trans ((congrArg (VerifyDecodeWire.unaligned s) he).trans hl)
  · have he : wireAddr i + 8#64 = VerifyDecodeWire.wireBase + BitVec.ofNat 64 (wireOffset i + 8) := by
      fin_cases i <;> rfl
    exact (readHigh s i).trans ((congrArg (VerifyDecodeWire.unaligned s) he).trans hh)
  · dsimp only [t, r]
    fin_cases i <;> rfl
  · dsimp only [t, r]
    fin_cases i <;> rfl
  · dsimp only [t, r]
    fin_cases i <;> rfl
  · dsimp only [t, r]
    fin_cases i <;> rfl
  · dsimp only [t, r]
    fin_cases i <;> rfl
  · dsimp only [t, r]
    apply SymState.regsPreserved
    fin_cases i <;> rfl

end ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeQuotient
