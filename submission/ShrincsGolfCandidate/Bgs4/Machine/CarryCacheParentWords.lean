import ShrincsGolfCandidate.Bgs4.Machine.CarryCacheParentSetup

namespace ShrincsGolfCandidate.Bgs4.Machine.CarryCache
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4 Scheme Wire TopCache
open Machine.Rv Machine.Base Machine.BuildTree Machine.Images CarryCacheData
set_option maxRecDepth 4000
set_option maxHeartbeats 200000
set_option Elab.async false

theorem parent_mem_at (s : MachineState) (a : Word) :
    (parentState s).getMem a = memEval s parentSetupSym.res.st.mem a :=
  SymState.toState_getMem _ _ _ _

def parentHeaderExpr : E := .bin .or
  (.bin .or (.c 0x3200#64) (.bin .sll (.reg .x22) (.c 16#64)))
  (.bin .sll (.reg .x19) (.c 28#64))

theorem parent_header_mem (s : MachineState) : (parentState s).getMem 0x1000#64 = parentHeaderExpr.eval s := by
  rw [parent_mem_at]
  exact readMem_sound (cfg := {}) (k := ⟨none,0x1000#64⟩) (os := [])
    (show readMem {} ⟨none,0x1000#64⟩ parentSetupSym.res.st.mem = some (parentHeaderExpr,[]) from rfl)
    s (by simp)

theorem parent_header_eval (s : MachineState) : parentHeaderExpr.eval s =
    ((0x3200#64 ||| (s.getReg .x22 <<< (16 : Nat))) ||| (s.getReg .x19 <<< (28 : Nat))) := by
  simp only [parentHeaderExpr,E.eval,BinOp.eval,
    show (16#64 : Word).toNat % 64 = 16 from rfl,
    show (28#64 : Word).toNat % 64 = 28 from rfl]

theorem parent_word0 (s : MachineState) : (parentState s).getMem 0x1000#64 =
    ((0x3200#64 ||| (s.getReg .x22 <<< (16 : Nat))) ||| (s.getReg .x19 <<< (28 : Nat))) :=
  (parent_header_mem s).trans (parent_header_eval s)


def parentChildExpr (off : Nat) : E := .ld (.bin .add
  (.bin .sll (.bin .add (.reg .x23) (.reg .x22)) (.c 5#64)) (.c (BitVec.ofNat 64 (2097152+off))))

theorem parentChild_eval (s : MachineState) (off : Nat) : (parentChildExpr off).eval s =
    s.getMem ((s.getReg .x23+s.getReg .x22) <<< (5 : Nat) + BitVec.ofNat 64 (2097152+off)) := by
  simp only [parentChildExpr,E.eval,BinOp.eval,show (5#64 : Word).toNat % 64 = 5 from rfl]

theorem parent_word1 (s : MachineState) : (parentState s).getMem 4104#64 = 0#64 := by
  rw [parent_mem_at]
  have h := readMem_sound (cfg := {}) (k := ⟨none,4104#64⟩) (os := [])
    (show readMem {} ⟨none,4104#64⟩ parentSetupSym.res.st.mem = some (E.c 0#64,[]) from rfl)
    s (by simp)
  exact h

theorem parent_word2 (s : MachineState) : (parentState s).getMem 4112#64 = s.getMem ((s.getReg .x23+s.getReg .x22) <<< (5 : Nat) + 2097152#64) := by
  rw [parent_mem_at]
  have h := readMem_sound (cfg := {}) (k := ⟨none,4112#64⟩) (os := [])
    (show readMem {} ⟨none,4112#64⟩ parentSetupSym.res.st.mem = some (parentChildExpr 0,[]) from rfl)
    s (by simp)
  exact h.trans (parentChild_eval s 0)

theorem parent_word3 (s : MachineState) : (parentState s).getMem 4120#64 = s.getMem ((s.getReg .x23+s.getReg .x22) <<< (5 : Nat) + 2097160#64) := by
  rw [parent_mem_at]
  have h := readMem_sound (cfg := {}) (k := ⟨none,4120#64⟩) (os := [])
    (show readMem {} ⟨none,4120#64⟩ parentSetupSym.res.st.mem = some (parentChildExpr 8,[]) from rfl)
    s (by simp)
  exact h.trans (parentChild_eval s 8)

theorem parent_word4 (s : MachineState) : (parentState s).getMem 4128#64 = s.getMem ((s.getReg .x23+s.getReg .x22) <<< (5 : Nat) + 2097168#64) := by
  rw [parent_mem_at]
  have h := readMem_sound (cfg := {}) (k := ⟨none,4128#64⟩) (os := [])
    (show readMem {} ⟨none,4128#64⟩ parentSetupSym.res.st.mem = some (parentChildExpr 16,[]) from rfl)
    s (by simp)
  exact h.trans (parentChild_eval s 16)

theorem parent_word5 (s : MachineState) : (parentState s).getMem 4136#64 = s.getMem ((s.getReg .x23+s.getReg .x22) <<< (5 : Nat) + 2097176#64) := by
  rw [parent_mem_at]
  have h := readMem_sound (cfg := {}) (k := ⟨none,4136#64⟩) (os := [])
    (show readMem {} ⟨none,4136#64⟩ parentSetupSym.res.st.mem = some (parentChildExpr 24,[]) from rfl)
    s (by simp)
  exact h.trans (parentChild_eval s 24)

theorem parent_word6 (s : MachineState) : (parentState s).getMem 4144#64 = 0#64 := by
  rw [parent_mem_at]
  have h := readMem_sound (cfg := {}) (k := ⟨none,4144#64⟩) (os := [])
    (show readMem {} ⟨none,4144#64⟩ parentSetupSym.res.st.mem = some (E.c 0#64,[]) from rfl)
    s (by simp)
  exact h

theorem parent_word7 (s : MachineState) : (parentState s).getMem 4152#64 = 0#64 := by
  rw [parent_mem_at]
  have h := readMem_sound (cfg := {}) (k := ⟨none,4152#64⟩) (os := [])
    (show readMem {} ⟨none,4152#64⟩ parentSetupSym.res.st.mem = some (E.c 0#64,[]) from rfl)
    s (by simp)
  exact h

end ShrincsGolfCandidate.Bgs4.Machine.CarryCache
