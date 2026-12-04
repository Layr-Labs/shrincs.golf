import ShrincsGolfCandidate.BigRung.Image.GroupedImages
import ShrincsGolfCandidate.BigRung.M.Lib.Block
import ShrincsGolfCandidate.BigRung.M.Lib.Table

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
shrincs_block tableRun := pathRun {} verifyImage 0x1750 900 0x1000 Lib.ZeroReset.state
shrincs_block expandRun := pathRun {} verifyImage 0x1008 59 0x1750 SymState.init

theorem compress_run (s : MachineState) (pc : s.pc = 0x11e8) :
    ∃ t, Steps signImage s 58 58 t ∧ fetch signImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1 ∧ t.getReg .x10 = 0 ∧ ∀ a, t.getMem a = compressMemory s a := by
  have run := block compressRun s pc (by simp [compressRun.res])
  exact ⟨_, run.1, run.2 rfl, rfl, rfl, fun a => rfl⟩

/-- The verifier's startup code (word 0 jumps to it): the data table, `sp = DATA.base`, then the expansion. -/
theorem table_run (s : MachineState) (pc : s.pc = 0x1000) (reset : Lib.ZeroReset.cleared s) :
    ∃ t, Steps verifyImage s 631 778 t ∧ t.pc = 0x1750 ∧ t.getReg .x2 = BitVec.ofNat 64 Rv.DATA.base ∧
      ∀ a, t.getMem a = Lib.Table.mem s a := by
  have run := Lib.ZeroReset.block tableRun s pc reset (by simp [tableRun.res])
  exact ⟨_, run, rfl, rfl, fun a => rfl⟩

theorem expand_run (s : MachineState) (pc : s.pc = 0x1750) :
    ∃ t, Steps verifyImage s 56 56 t ∧ t.pc = 0x1008 ∧ t.getReg .x9 = 5328 ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ a, t.getMem a = expandMemory s a := by
  have run := block expandRun s pc (by simp [expandRun.res])
  exact ⟨_, run.1, rfl, rfl, rfl, fun a => rfl⟩

end ShrincsGolfCandidate.BigRung.M.Grouped
