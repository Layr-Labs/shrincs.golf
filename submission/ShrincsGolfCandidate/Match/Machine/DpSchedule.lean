-- Modified 2026-12-17 (Yukon, link Q5 = our P2+P4 ported): signer row-call block as counted loops; base Yukon link Q4 on Sikloon-btc PR 991 (b9c953c8), itself from PiHiker PR 984 and matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link Q4 = our P7 ported): packer emit64 helper moved into the dead hole at 0x2440; base Yukon link Q3 on Sikloon-btc PR 991 (b9c953c8), itself from PiHiker PR 984 and matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link Q3 = our P6 ported): packer muladd helper moved into the route-code nop hole at 0x651c, idea from zereraz submission 8ff7dc82; base Yukon link Q2 on Sikloon-btc PR 991 (b9c953c8), itself from PiHiker PR 984 and matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link Q2 = our P5 ported): two sign boot routines moved into unreachable holes; base Yukon link Q1 on Sikloon-btc PR 991 (b9c953c8), itself from PiHiker PR 984 and matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link Q1 = our P1 ported): never-executed sign nops filled with relocated code; base Sikloon-btc PR 991 (b9c953c8), itself from PiHiker PR 984 and matejbester PR 974.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Restore 1050 table words through the aligned byte-index window.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 (Yukon, two unpack passes): the window decoder and its exit jump are removed; the slot at 0x8338 holds the end of the second unpack header and the six words that set the table cursor.
import ShrincsGolfCandidate.Match.Machine.RankInstall
import ShrincsGolfCandidate.Match.Machine.DpCalls
import ShrincsGolfCandidate.Match.Machine.FoldStream
import ShrincsGolfCandidate.Match.Machine.SigWindow

/-! # The three table calls and their concrete PC layout

Link Q5 (our P2 + P4 ported): the two eleven-row tables run their regular rows as counted loops;
the width 43 loop takes the constant step 21, the width 54 loop the alternating step 27/26. -/

namespace ShrincsGolfCandidate.S2769.Machine.DpBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp

set_option maxRecDepth 8000
set_option maxHeartbeats 1400000

/-- The six words at 0x8344: the table cursor after the 1050 unpacked words and the constant
scratch row. -/
def contCode : List (BitVec 32) := [0x00ff54b7#32, 0xa4048493#32, 0x00fe15b7#32, 0x80058593#32, 0x00100393#32, 0x0075b023#32]
/-- The nine words at 0x8338: the second half of the second unpack header (`LzSg.slotCode`),
then `contCode`. -/
def prepareCode : List (BitVec 32) := [0x52058593#32, 0x01000637#32, 0x1d80016f#32] ++ contCode
shrincs_block prepareBlock := symRun {} contCode 0x8344#64 6

def seedACode : List (BitVec 32) := [0x00100513#32, 0xb51f90ef#32]
shrincs_block seedABlock := symRun {} seedACode 0x835c#64 3

/-- Loop registers of the width 43 table: count 22, stop at 232 (link P4: the step is the
constant 21, so no increment registers; link Q5 = our P2 + P4 ported). -/
def setACode : List (BitVec 32) := [0x01600513#32, 0x0e800293#32]
shrincs_block setABlock := symRun {} setACode 0x8364#64 3

/-- Rows 0..9 of the width 43 table: `addi x12,x11,-344 ; jal x1,0x1e94` and the constant step
`addi x10,x10,21 ; bne x10,x5,loop`. -/
def loopACode : List (BitVec 32) := 0xea858613#32 :: 0xb25f90ef#32 :: stepKCode

theorem loopA_head :
    decodeInstruction 0xea858613#32 = some (.base (.ADDI .x12 .x11 3752#12)) ∧
    decodeInstruction 0xb25f90ef#32 = some (.base (.JAL .x1 2071332#21)) ∧
    signExtend12 3752#12 = -W (8*43) ∧ addr 0x836c 1 + signExtend21 2071332#21 = 0x1e94 ∧
    ((addr 0x836c 1 + 4#64) &&& ~~~1#64) = addr 0x836c 2 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem loopA_spans : ∀ i < 9, widthAt 43 11 (0+i) = 43 ∧
    dpSpan 43 11 (0+i+1) + 21 = dpSpan 43 11 (0+i+2) ∧ dpSpan 43 11 (0+i+2) ≠ 232 := by
  decide

theorem loopA_last : widthAt 43 11 (0+9) = 43 ∧ dpSpan 43 11 (0+9+1) + 21 = 232 := by
  decide

/-- Row 10 of the width 43 table. -/
def lastACode : List (BitVec 32) := [0xea858613#32, 0x18f00513#32, 0xb11f90ef#32]

theorem lastA_calls : ∀ i < 1, Call lastACode 0x837c i 43 11 (10+i) := by
  intro i hi
  rw [show i = 0 by omega]
  exact ⟨0xea858613#32, 0x18f00513#32, 0xb11f90ef#32, 3752#12, 399#12, 2071312#21,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem size_sub (w p lo n : Nat) :
    (chunks w p lo n).length = 8*dpStart w p (lo+n+1) - 8*dpStart w p (lo+1) := by
  have h := chunks_size w p lo n
  omega

theorem plain_length : (chunks 43 11 0 11).length = 12512 := by
  rw [size_sub]
  rfl

theorem plain_cycles : 2 + (groupCost 43 11 0 (9+1) + (9+1)) + groupCost 43 11 10 1 = 64712 := by
  rfl

def resumeBCode : List (BitVec 32) := [0x00fea5b7#32, 0x80058593#32]
shrincs_block resumeBBlock := symRun {} resumeBCode 0x8388#64 3

def tailBCode : List (BitVec 32) :=
  [0xeb058613#32, 0x0d200513#32, 0xafdf90ef#32,
   0xeb058613#32, 0x18f00513#32, 0xaf1f90ef#32]

theorem tailB_calls : ∀ i < 2, Call tailBCode 0x8390 i 43 9 (9+i) := by
  intro i hi
  have h : i=0 ∨ i=1 := by omega
  rcases h with rfl | rfl
  · exact ⟨0xeb058613#32, 0x0d200513#32, 0xafdf90ef#32, 3760#12, 210#12, 2071292#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xeb058613#32, 0x18f00513#32, 0xaf1f90ef#32, 3760#12, 399#12, 2071280#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem tailB_length : (chunks 43 9 9 2).length = 4872 := by
  rw [size_sub]
  rfl

theorem tailB_cycles : groupCost 43 9 9 2 = 15010 := by rfl

def resumeCCode : List (BitVec 32) := [0x00fe15b7#32, 0x80058593#32]
shrincs_block resumeCBlock := symRun {} resumeCCode 0x83a8#64 3

def seedCCode : List (BitVec 32) := [0x00100513#32, 0xafdf90ef#32]
shrincs_block seedCBlock := symRun {} seedCCode 0x83b0#64 3

/-- Loop registers of the width 54 table: count 27, increments 27 and 53-27, stop at 266. -/
def setCCode : List (BitVec 32) := [0x01b00513#32, 0x01b00313#32, 0x03500393#32, 0x10a00293#32]
shrincs_block setCBlock := symRun {} setCCode 0x83b8#64 5

/-- Rows 0..8 of the width 54 table: `addi x12,x11,-432 ; jal x1,0x1e94` and the loop step. -/
def loopCCode : List (BitVec 32) := 0xe5058613#32 :: 0xac9f90ef#32 :: stepCode

theorem loopC_head :
    decodeInstruction 0xe5058613#32 = some (.base (.ADDI .x12 .x11 3664#12)) ∧
    decodeInstruction 0xac9f90ef#32 = some (.base (.JAL .x1 2071240#21)) ∧
    signExtend12 3664#12 = -W (8*54) ∧ addr 0x83c8 1 + signExtend21 2071240#21 = 0x1e94 ∧
    ((addr 0x83c8 1 + 4#64) &&& ~~~1#64) = addr 0x83c8 2 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem loopC_spans : ∀ i < 8, widthAt 54 10 (0+i) = 54 ∧
    dpSpan 54 10 (0+i+1) + tog 27 53 i = dpSpan 54 10 (0+i+2) ∧ dpSpan 54 10 (0+i+2) ≠ 266 := by
  decide

theorem loopC_last : widthAt 54 10 (0+8) = 54 ∧ dpSpan 54 10 (0+8+1) + tog 27 53 8 = 266 := by
  decide

/-- Rows 9 and 10 of the width 54 table. -/
def lastCCode : List (BitVec 32) :=
  [0xe5058613#32, 0x1bc00513#32, 0xab1f90ef#32,
   0xe5858613#32, 0x1bc00513#32, 0xaa5f90ef#32]

theorem lastC_calls : ∀ i < 2, Call lastCCode 0x83dc i 54 10 (9+i) := by
  intro i hi
  have h : i=0 ∨ i=1 := by omega
  rcases h with rfl | rfl
  · exact ⟨0xe5058613#32, 0x1bc00513#32, 0xab1f90ef#32, 3664#12, 444#12, 2071216#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5858613#32, 0x1bc00513#32, 0xaa5f90ef#32, 3672#12, 444#12, 2071204#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem broad_length : (chunks 54 10 0 11).length = 16696 := by
  rw [size_sub]
  rfl

theorem broad_cycles : 4 + (groupCost 54 10 0 (8+1) + 2*(8+1)) + groupCost 54 10 9 2 = 69952 := by
  rfl

def handoffCode : List (BitVec 32) := [
  0x00ff3137#32, 0x97010113#32, 0xc29ff06f#32]
shrincs_block handoffBlock := symRun {} handoffCode 0x84e8#64 4

def synthCode := prepareCode ++ seedACode ++ setACode ++ loopACode ++ lastACode ++
  resumeBCode ++ tailBCode ++ resumeCCode ++ seedCCode ++ setCCode ++ loopCCode ++ lastCCode ++
  RankBoot.code ++ handoffCode

theorem synth_length : synthCode.length = 111 := by rfl

structure Schedule (im : Image) : Prop where
  engine : Engine im
  prepare : CodeAt im 0x8338 prepareCode
  seedA : CodeAt im 0x835c seedACode
  setA : CodeAt im 0x8364 setACode
  loopA : CodeAt im 0x836c loopACode
  lastA : CodeAt im 0x837c lastACode
  resumeB : CodeAt im 0x8388 resumeBCode
  tailB : CodeAt im 0x8390 tailBCode
  resumeC : CodeAt im 0x83a8 resumeCCode
  seedC : CodeAt im 0x83b0 seedCCode
  setC : CodeAt im 0x83b8 setCCode
  loopC : CodeAt im 0x83c8 loopCCode
  lastC : CodeAt im 0x83dc lastCCode
  ranks : CodeAt im 0x83f4 RankBoot.code
  handoff : CodeAt im 0x84e8 handoffCode

/-- Link Q2 (our P5): the shared routines are placed by the runtime, not by the boot listing. -/
theorem schedule {im : Image} (hc : CodeAt im 0x8338 synthCode) (eng : Engine im) :
    Schedule im :=
  ⟨eng,
   CodeAt.sub hc 0 9 (by decide),
   CodeAt.sub hc 9 2 (by decide),
   CodeAt.sub hc 11 2 (by decide),
   CodeAt.sub hc 13 4 (by decide),
   CodeAt.sub hc 17 3 (by decide),
   CodeAt.sub hc 20 2 (by decide),
   CodeAt.sub hc 22 6 (by decide),
   CodeAt.sub hc 28 2 (by decide),
   CodeAt.sub hc 30 2 (by decide),
   CodeAt.sub hc 32 4 (by decide),
   CodeAt.sub hc 36 5 (by decide),
   CodeAt.sub hc 41 6 (by decide),
   CodeAt.sub hc 47 61 (by decide),
   CodeAt.sub hc 108 3 (by decide)⟩

end ShrincsGolfCandidate.S2769.Machine.DpBoot
