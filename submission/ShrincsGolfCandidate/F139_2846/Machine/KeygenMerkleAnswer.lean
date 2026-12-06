import ShrincsGolfCandidate.F139_2846.Machine.Base
import ShrincsGolfCandidate.F139_2846.Machine.NodeSlots

namespace ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots

set_option maxRecDepth 8000

def AnswerAt (s : MachineState) (a : BitVec 256) : Prop :=
  s.getMem 0x1180#64 = a.extractLsb' 0 64 ∧
  s.getMem 0x1188#64 = a.extractLsb' 64 64 ∧
  s.getMem 0x1190#64 = a.extractLsb' 128 64 ∧
  s.getMem 0x1198#64 = a.extractLsb' 192 64

private theorem fixed_remu (w : Word) : rv64_remu w 139#64 = w % 139#64 := rfl

private theorem merkleHigh (a : BitVec 256) :
    (digitWord (a.extractLsb' 128 64) (a.extractLsb' 192 64) <<< 56) |||
      ((a.extractLsb' 64 64 <<< 8) >>> 8) = (merkleWords a).2 := by
  rw [packNodeM_high, loNodeM_hi_rv64, digitWord_answer, BitVec.or_comm] <;> rfl

shrincs_block treeAnswer := pathRun {} keygenImage 0x111c#64 22 0x10e8#64 SymState.init
shrincs_block leafAnswer := pathRun {} keygenImage 0x12c4#64 22 0x1290#64 SymState.init

abbrev radixClobbers : List Reg := [.x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17]

/-- Convert the root HASH answer after a tree merge into its two-word NodeM
    representation. All four raw limbs stay in the answer buffer. -/
theorem tree_words (s : MachineState) (a : BitVec 256)
    (hpc : s.pc = 0x10e8#64) (ha : AnswerAt s a) :
    ∃ t, Steps keygenImage s 21 30 t ∧ t.pc = 0x111c#64 ∧
      t.getReg .x10 = (merkleWords a).1 ∧ t.getReg .x11 = (merkleWords a).2 ∧
      RegsPreserved radixClobbers s t ∧ (∀ w, t.getMem w = s.getMem w) := by
  have ho : ∀ o ∈ treeAnswer.res.st.obl, o.holds s := by simp [treeAnswer.res]
  obtain ⟨hs, _, _⟩ :=
    pathRun_sound {} keygenImage 0x111c#64 s 22 0x10e8#64 SymState.init
      treeAnswer.res treeAnswer ho
  rw [← hpc, SymState.init_toState] at hs
  obtain ⟨h0, h1, h2, h3⟩ := ha
  refine ⟨treeAnswer.res.toState s, hs, rfl, h0, ?_,
    Base.SymState.regsPreserved (st := treeAnswer.res.st) rfl s _, fun _ => rfl⟩
  simpa (config := {decide := true}) [treeAnswer.res, RegFile.get, E.eval, BinOp.eval,
    h1, h2, h3, fixed_remu, digitWord] using merkleHigh a

/-- Convert the compression answer before returning a WOTS leaf. -/
theorem leaf_words (s : MachineState) (a : BitVec 256)
    (hpc : s.pc = 0x1290#64) (ha : AnswerAt s a) :
    ∃ t, Steps keygenImage s 21 30 t ∧ t.pc = 0x12c4#64 ∧
      t.getReg .x10 = (merkleWords a).1 ∧ t.getReg .x11 = (merkleWords a).2 ∧
      RegsPreserved radixClobbers s t ∧ (∀ w, t.getMem w = s.getMem w) := by
  have ho : ∀ o ∈ leafAnswer.res.st.obl, o.holds s := by simp [leafAnswer.res]
  obtain ⟨hs, _, _⟩ :=
    pathRun_sound {} keygenImage 0x12c4#64 s 22 0x1290#64 SymState.init
      leafAnswer.res leafAnswer ho
  rw [← hpc, SymState.init_toState] at hs
  obtain ⟨h0, h1, h2, h3⟩ := ha
  refine ⟨leafAnswer.res.toState s, hs, rfl, h0, ?_,
    Base.SymState.regsPreserved (st := leafAnswer.res.st) rfl s _, fun _ => rfl⟩
  simpa (config := {decide := true}) [leafAnswer.res, RegFile.get, E.eval, BinOp.eval,
    h1, h2, h3, fixed_remu, digitWord] using merkleHigh a

end ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer
