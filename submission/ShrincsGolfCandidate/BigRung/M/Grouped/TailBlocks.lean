import ShrincsGolfCandidate.BigRung.M.Lib.Table
import ShrincsGolfCandidate.BigRung.Image.GroupedImages
import ShrincsGolfCandidate.BigRung.M.Lib.Block

namespace ShrincsGolfCandidate.BigRung.M.Grouped
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Image (signImage verifyImage)
open ShrincsGolfCandidate.BigRung.M.Lib (block)

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

def compress0 (w0 w1 w2 w3 : Word) : Word :=
  (0 : Word) ||| ((w0 <<< 39) >>> 45) ||| (((w0 <<< 16) >>> 47) <<< 19) ||| (((w0 <<< 0) >>> 54) <<< 36) ||| (((w1 <<< 57) >>> 57) <<< 46) ||| (((w1 <<< 40) >>> 53) <<< 53)

def compress1 (w0 w1 w2 w3 : Word) : Word :=
  (0 : Word) ||| ((w1 <<< 34) >>> 58) ||| (((w1 <<< 0) >>> 36) <<< 6) ||| (((w2 <<< 34) >>> 34) <<< 34)

def compress2 (w0 w1 w2 w3 : Word) : Word :=
  (0 : Word) ||| ((w2 <<< 0) >>> 30) ||| (((w3 <<< 34) >>> 34) <<< 34)

def compress3 (w0 w1 w2 w3 : Word) : Word :=
  (0 : Word) ||| ((w3 <<< 2) >>> 32)

def compressMemory (s : MachineState) (a : Word) : Word :=
  if a = 5352 then compress3 (s.getMem 5328) (s.getMem 5336) (s.getMem 5344) (s.getMem 5352) else
  if a = 5344 then compress2 (s.getMem 5328) (s.getMem 5336) (s.getMem 5344) (s.getMem 5352) else
  if a = 5336 then compress1 (s.getMem 5328) (s.getMem 5336) (s.getMem 5344) (s.getMem 5352) else
  if a = 5328 then compress0 (s.getMem 5328) (s.getMem 5336) (s.getMem 5344) (s.getMem 5352) else
  s.getMem a

def expand0 (w0 w1 w2 w3 : Word) : Word :=
  (0 : Word) ||| (((w0 <<< 45) >>> 45) <<< 6) ||| (((w0 <<< 28) >>> 47) <<< 31) ||| (((w0 <<< 18) >>> 54) <<< 54)

def expand1 (w0 w1 w2 w3 : Word) : Word :=
  (0 : Word) ||| ((w0 <<< 11) >>> 57) ||| (((w0 <<< 0) >>> 53) <<< 13) ||| (((w1 <<< 58) >>> 58) <<< 24) ||| (((w1 <<< 30) >>> 36) <<< 36)

def expand2 (w0 w1 w2 w3 : Word) : Word :=
  (0 : Word) ||| ((w1 <<< 0) >>> 34) ||| (((w2 <<< 30) >>> 30) <<< 30)

def expand3 (w0 w1 w2 w3 : Word) : Word :=
  (0 : Word) ||| ((w2 <<< 0) >>> 34) ||| (((w3 <<< 32) >>> 32) <<< 30)

def expandMemory (s : MachineState) (a : Word) : Word :=
  if a = 5352 then expand3 (s.getMem 5328) (s.getMem 5336) (s.getMem 5344) (s.getMem 5352) else
  if a = 5344 then expand2 (s.getMem 5328) (s.getMem 5336) (s.getMem 5344) (s.getMem 5352) else
  if a = 5336 then expand1 (s.getMem 5328) (s.getMem 5336) (s.getMem 5344) (s.getMem 5352) else
  if a = 5328 then expand0 (s.getMem 5328) (s.getMem 5336) (s.getMem 5344) (s.getMem 5352) else
  s.getMem a

shrincs_block compressRun := pathRun {} signImage 0x11fc 59 0x11e8 SymState.init
shrincs_block expandRun := pathRun {} verifyImage 0x187c 59 0x1000 SymState.init
shrincs_block groupedTableRun := pathRun {} verifyImage 0x1008 900 0x187c SymState.init

theorem compress_run (s : MachineState) (pc : s.pc = 0x11e8) :
    ∃ t, Steps signImage s 58 58 t ∧ fetch signImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1 ∧ t.getReg .x10 = 0 ∧ ∀ a, t.getMem a = compressMemory s a := by
  have run := block compressRun s pc (by simp [compressRun.res])
  exact ⟨_, run.1, run.2 rfl, rfl, rfl, fun a => rfl⟩

theorem expand_run (s : MachineState) (pc : s.pc = 0x1000) :
    ∃ t, Steps verifyImage s 57 57 t ∧ t.pc = 0x187c ∧ t.getReg .x9 = 5328 ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ a, t.getMem a = expandMemory s a := by
  have run := block expandRun s pc (by simp [expandRun.res])
  exact ⟨_, run.1, rfl, rfl, rfl, fun a => rfl⟩

/-- The suffix reconstructs the count tables after the public tail has been expanded. -/
theorem grouped_table_run (s : MachineState) (pc : s.pc = 0x187c) :
    ∃ t, Steps verifyImage s 835 982 t ∧ t.pc = 0x1008 ∧
      t.getReg .x9 = s.getReg .x9 ∧ t.getReg .x2 = BitVec.ofNat 64 Rv.DATA.base ∧
      ∀ a, t.getMem a = Lib.Table.mem s a := by
  have run := block groupedTableRun s pc (by simp [groupedTableRun.res])
  exact ⟨_, run.1, rfl, rfl, rfl, fun _ => rfl⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3200000 in
theorem grouped_table_mem_congr (s t : MachineState) (hm : ∀ a, s.getMem a = t.getMem a) (a : Word) :
    Lib.Table.mem s a = Lib.Table.mem t a := by
  simp only [Lib.Table.mem, Lib.Table.tableList, Lib.Table.tableRef.res, memEval, Addr.eval, E.eval, hm]

end ShrincsGolfCandidate.BigRung.M.Grouped
