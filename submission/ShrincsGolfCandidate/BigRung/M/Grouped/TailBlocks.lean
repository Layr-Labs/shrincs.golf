import ShrincsGolfCandidate.BigRung.M.Grouped.TailModel
import ShrincsGolfCandidate.BigRung.Image.GroupedImages
import ShrincsGolfCandidate.BigRung.M.Lib.Block
import ShrincsGolfCandidate.BigRung.M.Lib.CntInit

namespace ShrincsGolfCandidate.BigRung.M.Grouped
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Image (signImage verifyImage)
open ShrincsGolfCandidate.BigRung.M.Lib (block)

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000


def rawCounter0 (w0 w1 w2 w3 : Word) : Word :=
  ((w0 <<< 39) >>> 39)

def rawCounter1 (w0 w1 w2 w3 : Word) : Word :=
  ((w0 <<< 16) >>> 41)

def rawCounter2 (w0 w1 w2 w3 : Word) : Word :=
  ((w0 >>> 48) ||| (((w1 <<< 57) >>> 57) <<< 16))

def rawCounter3 (w0 w1 w2 w3 : Word) : Word :=
  ((w1 <<< 34) >>> 41)

def rawCounter4 (w0 w1 w2 w3 : Word) : Word :=
  ((w1 <<< 11) >>> 41)

def compressWord0 (w0 w1 w2 w3 q0 q1 q2 q3 q4 r : Word) : Word :=
  (((((((q0 <<< 54) >>> 54) ||| (((q1 <<< 54) >>> 54) <<< 10)) ||| (((q2 <<< 54) >>> 54) <<< 20)) ||| (((q3 <<< 54) >>> 54) <<< 30)) ||| (((q4 <<< 54) >>> 54) <<< 40)) ||| (((r <<< 50) >>> 50) <<< 50))

def compress0 (w0 w1 w2 w3 : Word) : Word :=
  let q0 := rawCounter0 w0 w1 w2 w3 / 106
  let q1 := rawCounter1 w0 w1 w2 w3 / 106
  let q2 := rawCounter2 w0 w1 w2 w3 / 106
  let q3 := rawCounter3 w0 w1 w2 w3 / 106
  let q4 := rawCounter4 w0 w1 w2 w3 / 106
  let r := wordRank q0 q1 q2 q3 q4
  compressWord0 w0 w1 w2 w3 q0 q1 q2 q3 q4 r

def compressWord1 (w0 w1 w2 w3 q0 q1 q2 q3 q4 r : Word) : Word :=
  ((((r <<< 35) >>> 49) ||| ((w1 >>> 53) <<< 15)) ||| (((w2 <<< 26) >>> 26) <<< 26))

def compress1 (w0 w1 w2 w3 : Word) : Word :=
  let q0 := rawCounter0 w0 w1 w2 w3 / 106
  let q1 := rawCounter1 w0 w1 w2 w3 / 106
  let q2 := rawCounter2 w0 w1 w2 w3 / 106
  let q3 := rawCounter3 w0 w1 w2 w3 / 106
  let q4 := rawCounter4 w0 w1 w2 w3 / 106
  let r := wordRank q0 q1 q2 q3 q4
  compressWord1 w0 w1 w2 w3 q0 q1 q2 q3 q4 r

def compressWord2 (w0 w1 w2 w3 q0 q1 q2 q3 q4 r : Word) : Word :=
  ((w2 >>> 38) ||| (((w3 <<< 26) >>> 26) <<< 26))

def compress2 (w0 w1 w2 w3 : Word) : Word :=
  let q0 := rawCounter0 w0 w1 w2 w3 / 106
  let q1 := rawCounter1 w0 w1 w2 w3 / 106
  let q2 := rawCounter2 w0 w1 w2 w3 / 106
  let q3 := rawCounter3 w0 w1 w2 w3 / 106
  let q4 := rawCounter4 w0 w1 w2 w3 / 106
  let r := wordRank q0 q1 q2 q3 q4
  compressWord2 w0 w1 w2 w3 q0 q1 q2 q3 q4 r

def compressWord3 (w0 w1 w2 w3 q0 q1 q2 q3 q4 r : Word) : Word :=
  ((w3 <<< 2) >>> 40)

def compress3 (w0 w1 w2 w3 : Word) : Word :=
  let q0 := rawCounter0 w0 w1 w2 w3 / 106
  let q1 := rawCounter1 w0 w1 w2 w3 / 106
  let q2 := rawCounter2 w0 w1 w2 w3 / 106
  let q3 := rawCounter3 w0 w1 w2 w3 / 106
  let q4 := rawCounter4 w0 w1 w2 w3 / 106
  let r := wordRank q0 q1 q2 q3 q4
  compressWord3 w0 w1 w2 w3 q0 q1 q2 q3 q4 r
def compressMemory (s : MachineState) (a : Word) : Word :=
  if a = 5352 then compress3 (s.getMem 5328) (s.getMem 5336) (s.getMem 5344) (s.getMem 5352) else
  if a = 5344 then compress2 (s.getMem 5328) (s.getMem 5336) (s.getMem 5344) (s.getMem 5352) else
  if a = 5336 then compress1 (s.getMem 5328) (s.getMem 5336) (s.getMem 5344) (s.getMem 5352) else
  if a = 5328 then compress0 (s.getMem 5328) (s.getMem 5336) (s.getMem 5344) (s.getMem 5352) else
  s.getMem a

def rawRank (w0 w1 w2 w3 : Word) : Word :=
  ((w0 >>> 50) ||| (((w1 <<< 49) >>> 49) <<< 14))

def rawLow0 (w0 w1 w2 w3 : Word) : Word :=
  ((w0 <<< 54) >>> 54)

def rawLow1 (w0 w1 w2 w3 : Word) : Word :=
  ((w0 <<< 44) >>> 54)

def rawLow2 (w0 w1 w2 w3 : Word) : Word :=
  ((w0 <<< 34) >>> 54)

def rawLow3 (w0 w1 w2 w3 : Word) : Word :=
  ((w0 <<< 24) >>> 54)

def rawLow4 (w0 w1 w2 w3 : Word) : Word :=
  ((w0 <<< 14) >>> 54)

def expandWord0 (w0 w1 w2 w3 q0 q1 q2 q3 q4 : Word) : Word :=
  ((((q0 <<< 39) >>> 39) ||| (((q1 <<< 41) >>> 41) <<< 25)) ||| (((q2 <<< 48) >>> 48) <<< 48))

def expand0 (w0 w1 w2 w3 : Word) : Word :=
  let r := rawRank w0 w1 w2 w3
  let q0 := wordJoin (rawLow0 w0 w1 w2 w3) (wordHigh0 r)
  let q1 := wordJoin (rawLow1 w0 w1 w2 w3) (wordHigh1 r)
  let q2 := wordJoin (rawLow2 w0 w1 w2 w3) (wordHigh2 r)
  let q3 := wordJoin (rawLow3 w0 w1 w2 w3) (wordHigh3 r)
  let q4 := wordJoin (rawLow4 w0 w1 w2 w3) (wordHigh4 r)
  expandWord0 w0 w1 w2 w3 q0 q1 q2 q3 q4

def expandWord1 (w0 w1 w2 w3 q0 q1 q2 q3 q4 : Word) : Word :=
  (((((q2 <<< 41) >>> 57) ||| (((q3 <<< 41) >>> 41) <<< 7)) ||| (((q4 <<< 41) >>> 41) <<< 30)) ||| (((w1 <<< 38) >>> 53) <<< 53))

def expand1 (w0 w1 w2 w3 : Word) : Word :=
  let r := rawRank w0 w1 w2 w3
  let q0 := wordJoin (rawLow0 w0 w1 w2 w3) (wordHigh0 r)
  let q1 := wordJoin (rawLow1 w0 w1 w2 w3) (wordHigh1 r)
  let q2 := wordJoin (rawLow2 w0 w1 w2 w3) (wordHigh2 r)
  let q3 := wordJoin (rawLow3 w0 w1 w2 w3) (wordHigh3 r)
  let q4 := wordJoin (rawLow4 w0 w1 w2 w3) (wordHigh4 r)
  expandWord1 w0 w1 w2 w3 q0 q1 q2 q3 q4

def expandWord2 (w0 w1 w2 w3 q0 q1 q2 q3 q4 : Word) : Word :=
  ((w1 >>> 26) ||| (((w2 <<< 38) >>> 38) <<< 38))

def expand2 (w0 w1 w2 w3 : Word) : Word :=
  let r := rawRank w0 w1 w2 w3
  let q0 := wordJoin (rawLow0 w0 w1 w2 w3) (wordHigh0 r)
  let q1 := wordJoin (rawLow1 w0 w1 w2 w3) (wordHigh1 r)
  let q2 := wordJoin (rawLow2 w0 w1 w2 w3) (wordHigh2 r)
  let q3 := wordJoin (rawLow3 w0 w1 w2 w3) (wordHigh3 r)
  let q4 := wordJoin (rawLow4 w0 w1 w2 w3) (wordHigh4 r)
  expandWord2 w0 w1 w2 w3 q0 q1 q2 q3 q4

def expandWord3 (w0 w1 w2 w3 q0 q1 q2 q3 q4 : Word) : Word :=
  ((w2 >>> 26) ||| (((w3 <<< 40) >>> 40) <<< 38))

def expand3 (w0 w1 w2 w3 : Word) : Word :=
  let r := rawRank w0 w1 w2 w3
  let q0 := wordJoin (rawLow0 w0 w1 w2 w3) (wordHigh0 r)
  let q1 := wordJoin (rawLow1 w0 w1 w2 w3) (wordHigh1 r)
  let q2 := wordJoin (rawLow2 w0 w1 w2 w3) (wordHigh2 r)
  let q3 := wordJoin (rawLow3 w0 w1 w2 w3) (wordHigh3 r)
  let q4 := wordJoin (rawLow4 w0 w1 w2 w3) (wordHigh4 r)
  expandWord3 w0 w1 w2 w3 q0 q1 q2 q3 q4
def expandMemory (s : MachineState) (a : Word) : Word :=
  if a = 5352 then expand3 (s.getMem 5328) (s.getMem 5336) (s.getMem 5344) (s.getMem 5352) else
  if a = 5344 then expand2 (s.getMem 5328) (s.getMem 5336) (s.getMem 5344) (s.getMem 5352) else
  if a = 5336 then expand1 (s.getMem 5328) (s.getMem 5336) (s.getMem 5344) (s.getMem 5352) else
  if a = 5328 then expand0 (s.getMem 5328) (s.getMem 5336) (s.getMem 5344) (s.getMem 5352) else
  s.getMem a
shrincs_block compressRun := pathRun {} signImage 0x11fc 90 0x11e8 SymState.init
-- CNTINIT (`j` at the entry, the routine, `j` back to the expansion code at +0x750).
shrincs_block initV := pathRun {} verifyImage 0x1750 1500 0x1000 Lib.CntInit.seed
shrincs_block expandRun := pathRun {} verifyImage 0x1008 92 0x1750 SymState.init

theorem initV_keys : Lib.CntInit.keysInTab initV.res.st.mem = true := by decide

theorem initV_vals : ∀ j < 64, Lib.CntInit.lookW initV.res.st.mem (Lib.CntInit.tabAddr j) =
    some (Image.dataDw j) := by decide

/-- **CNTINIT** in the verifier: from the entry, the count tables are built at `DATA.base`, `sp` moves down
by 512, and no other memory changes. -/
theorem init_run (s : MachineState) (pc : s.pc = 0x1000)
    (hz : ∀ j < 64, s.getMem (Lib.CntInit.tabAddr j) = 0) :
    ∃ u, Steps verifyImage s 1346 1346 u ∧ u.pc = 0x1750 ∧ u.getReg .x2 = s.getReg .x2 + 0xfffffffffffffe00 ∧
      (∀ j < 64, u.getMem (Lib.CntInit.tabAddr j) = Image.dataDw j) ∧
      ∀ a, ¬ Lib.CntInit.InTab a → u.getMem a = s.getMem a :=
  ⟨initV.res.toState s, Lib.CntInit.block_seed initV s pc hz (by simp [initV.res]), rfl, rfl,
    fun j hj => Lib.CntInit.lookW_sound s _ _ _ (initV_vals j hj),
    fun a ha => Lib.CntInit.memEval_miss s _ a initV_keys ha⟩

theorem compress_run (s : MachineState) (pc : s.pc = 0x11e8) :
    ∃ t, Steps signImage s 88 115 t ∧ fetch signImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1 ∧ t.getReg .x10 = 0 ∧ ∀ a, t.getMem a = compressMemory s a := by
  have run := block compressRun s pc (by simp [compressRun.res])
  exact ⟨_, run.1, run.2 rfl, rfl, rfl, fun a => rfl⟩

theorem expand_run (s : MachineState) (pc : s.pc = 0x1750) :
    ∃ t, Steps verifyImage s 90 129 t ∧ t.pc = 0x1008 ∧ t.getReg .x9 = 5328 ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ a, t.getMem a = expandMemory s a := by
  have run := block expandRun s pc (by simp [expandRun.res])
  exact ⟨_, run.1, rfl, rfl, rfl, fun a => rfl⟩

end ShrincsGolfCandidate.BigRung.M.Grouped
