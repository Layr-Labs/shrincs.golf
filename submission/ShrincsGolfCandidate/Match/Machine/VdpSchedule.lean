-- Modified 2026-12-17 (Yukon, link T2 = our S3): verifier rank tables generated at boot, after yukonautominer's RankCwGen (submission d3e68eb1, PR 996); base Yukon link T1 on Sikloon-btc PR 1000 (215bf696), itself from PiHiker PR 993, PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, link T1 = our S2/P3+P4): verifier row-call block as counted loops; base Sikloon-btc PR 1000 (215bf696), itself from PiHiker PR 993, PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, pad chain on PR 993): the verifier code behind the path core moved down by 50 words; addresses and jump words follow.
-- Modified 2026-12-17 (Yukon, path links on PR 993): the verifier code behind the path routes moved down by 164 words; addresses and jump words follow.
-- PiHiker 2026-12-16. Share verifier chain setup just before the two walk loops.
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Batch row copies in groups of four.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
-- Modified 2026-12-16 by PiHiker. Share the verifier's two WOTS loop bodies with an x1 return link.
import ShrincsGolfCandidate.Match.Machine.RankCwInstall
-- Modified 2026-12-16 by PiHiker. Concrete short verifier schedule.
import ShrincsGolfCandidate.Match.Machine.VdpCalls
import ShrincsGolfCandidate.Match.Machine.FoldStream

namespace ShrincsGolfCandidate.S2769.Machine.Vdp

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp
open DpBoot (saved ScanRegs Apart read_away Pad CellRow scratch window runVal pad_write
  segment emit_segment spanBounds segment_length last)

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


def prepareCode : List (BitVec 32) := [
  0x00010413#32, 0x00ff44b7#32, 0xc9048493#32, 0x00fe15b7#32, 0x80058593#32,
  0x00100393#32, 0x0075b023#32, 0x1b640513#32, 0x288000ef#32]
shrincs_block prepareBlock := symRun {} prepareCode 0x3b6c#64 10

def seedACode : List (BitVec 32) := [0x00100513#32, 0xfb9ff0ef#32]
shrincs_block seedABlock := symRun {} seedACode 0x3b90#64 3

/-- Loop registers of the width 43 table: count 22, stop at 232 (link P4: the step is the
constant 21, so no increment registers). -/
def setACode : List (BitVec 32) := [0x01600b13#32, 0x0e800c93#32]
shrincs_block setABlock := symRun {} setACode 0x3b98#64 3

/-- Rows 0..9 of the width 43 table: `addi x12,x11,-344 ; addi x10,x22,0 ; jal x1,0x3b30` and
the constant step `addi x22,x22,21 ; bne x22,x25,loop`. -/
def loopACode : List (BitVec 32) := 0xea858613#32 :: 0x000b0513#32 :: 0xf89ff0ef#32 :: stepKCode

theorem loopA_head :
    decodeInstruction 0xea858613#32 = some (.base (.ADDI .x12 .x11 3752#12)) ∧
    decodeInstruction 0x000b0513#32 = some (.base (.ADDI .x10 .x22 0#12)) ∧
    decodeInstruction 0xf89ff0ef#32 = some (.base (.JAL .x1 2097032#21)) ∧
    signExtend12 3752#12 = -W (8*43) ∧ signExtend12 0#12 = 0#64 ∧
    addr 0x3ba0 2 + signExtend21 2097032#21 = 0x3b30 ∧
    ((addr 0x3ba0 2 + 4#64) &&& ~~~1#64) = addr 0x3ba0 3 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem loopA_spans : ∀ i < 9, widthAt 43 11 (0+i) = 43 ∧
    dpSpan 43 11 (0+i+1) + 21 = dpSpan 43 11 (0+i+2) ∧ dpSpan 43 11 (0+i+2) ≠ 232 := by
  decide

theorem loopA_last : widthAt 43 11 (0+9) = 43 ∧ dpSpan 43 11 (0+9+1) + 21 = 232 := by
  decide

/-- Row 10 of the width 43 table. -/
def lastACode : List (BitVec 32) := [0xea858613#32, 0x18f00513#32, 0xf75ff0ef#32]

theorem lastA_calls : ∀ i < 1, Call lastACode 0x3bb4 i 43 11 (10+i) := by
  intro i hi
  rw [show i = 0 by omega]
  exact ⟨0xea858613#32, 0x18f00513#32, 0xf75ff0ef#32, 3752#12, 399#12, 2097012#21,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem size_sub (w p lo n : Nat) :
    (chunks w p lo n).length = 8*dpStart w p (lo+n+1) - 8*dpStart w p (lo+1) := by
  have h := chunks_size w p lo n
  omega

theorem plain_length : (chunks 43 11 0 11).length = 12512 := by
  rw [size_sub]
  rfl

theorem plain_cycles : 2 + (groupCost 43 11 0 (9+1) + 2*(9+1)) + groupCost 43 11 10 1 = 35510 := by
  rfl

def resumeBCode : List (BitVec 32) := [0x00fea5b7#32, 0x80058593#32]
shrincs_block resumeBBlock := symRun {} resumeBCode 0x3bc0#64 3

def tailBCode : List (BitVec 32) :=
  [0xeb058613#32, 0x0d200513#32, 0xf61ff0ef#32,
   0xeb058613#32, 0x18f00513#32, 0xf55ff0ef#32]

theorem tailB_calls : ∀ i < 2, Call tailBCode 0x3bc8 i 43 9 (9+i) := by
  intro i hi
  have h : i=0 ∨ i=1 := by omega
  rcases h with rfl | rfl
  · exact ⟨0xeb058613#32, 0x0d200513#32, 0xf61ff0ef#32, 3760#12, 210#12, 2096992#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xeb058613#32, 0x18f00513#32, 0xf55ff0ef#32, 3760#12, 399#12, 2096980#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem tailB_length : (chunks 43 9 9 2).length = 4872 := by
  rw [size_sub]
  rfl

theorem tailB_cycles : groupCost 43 9 9 2 = 7426 := by rfl

def resumeCCode : List (BitVec 32) := [0x00fe15b7#32, 0x80058593#32]
shrincs_block resumeCBlock := symRun {} resumeCCode 0x3be0#64 3

def seedCCode : List (BitVec 32) := [0x00100513#32, 0xf61ff0ef#32]
shrincs_block seedCBlock := symRun {} seedCCode 0x3be8#64 3

/-- Loop registers of the width 54 table: count 27, increments 27 and 53-27, stop at 266. -/
def setCCode : List (BitVec 32) := [0x01b00b13#32, 0x01b00b93#32, 0x03500c13#32, 0x10a00c93#32]
shrincs_block setCBlock := symRun {} setCCode 0x3bf0#64 5

/-- Rows 0..8 of the width 54 table:
`addi x12,x11,-432 ; addi x10,x22,0 ; jal x1,0x3b30` and the loop step. -/
def loopCCode : List (BitVec 32) := 0xe5058613#32 :: 0x000b0513#32 :: 0xf29ff0ef#32 :: stepCode

theorem loopC_head :
    decodeInstruction 0xe5058613#32 = some (.base (.ADDI .x12 .x11 3664#12)) ∧
    decodeInstruction 0x000b0513#32 = some (.base (.ADDI .x10 .x22 0#12)) ∧
    decodeInstruction 0xf29ff0ef#32 = some (.base (.JAL .x1 2096936#21)) ∧
    signExtend12 3664#12 = -W (8*54) ∧ signExtend12 0#12 = 0#64 ∧
    addr 0x3c00 2 + signExtend21 2096936#21 = 0x3b30 ∧
    ((addr 0x3c00 2 + 4#64) &&& ~~~1#64) = addr 0x3c00 3 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem loopC_spans : ∀ i < 8, widthAt 54 10 (0+i) = 54 ∧
    dpSpan 54 10 (0+i+1) + tog 27 53 i = dpSpan 54 10 (0+i+2) ∧ dpSpan 54 10 (0+i+2) ≠ 266 := by
  decide

theorem loopC_last : widthAt 54 10 (0+8) = 54 ∧ dpSpan 54 10 (0+8+1) + tog 27 53 8 = 266 := by
  decide

/-- Rows 9 and 10 of the width 54 table. -/
def lastCCode : List (BitVec 32) :=
  [0xe5058613#32, 0x1bc00513#32, 0xf11ff0ef#32,
   0xe5858613#32, 0x1bc00513#32, 0xf05ff0ef#32]

theorem lastC_calls : ∀ i < 2, Call lastCCode 0x3c18 i 54 10 (9+i) := by
  intro i hi
  have h : i=0 ∨ i=1 := by omega
  rcases h with rfl | rfl
  · exact ⟨0xe5058613#32, 0x1bc00513#32, 0xf11ff0ef#32, 3664#12, 444#12, 2096912#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5858613#32, 0x1bc00513#32, 0xf05ff0ef#32, 3672#12, 444#12, 2096900#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem broad_length : (chunks 54 10 0 11).length = 16696 := by
  rw [size_sub]
  rfl

theorem broad_cycles : 4 + (groupCost 54 10 0 (8+1) + 3*(8+1)) + groupCost 54 10 9 2 = 37097 := by
  rfl

def handoffCode : List (BitVec 32) := [
  0x000010b7#32, 0x00408093#32, 0x00fa0137#32, 0xc00fe06f#32]
shrincs_block handoffBlock := symRun {} handoffCode 0x3e04#64 5

def foldExit : List (BitVec 32) := [0xd5dff06f#32]
shrincs_block foldExitBlock := symRun {} foldExit 0x3e34#64 2

def synthCode := runtimeCode ++ prepareCode ++ seedACode ++ setACode ++ loopACode ++ lastACode ++
  resumeBCode ++ tailBCode ++ resumeCCode ++ seedCCode ++ setCCode ++ loopCCode ++ lastCCode ++
  RankBoot.cwCode ++ handoffCode ++ FoldStream.bodyCode ++ foldExit ++ Bulk.code

theorem synth_length : synthCode.length = 236 := by rfl

structure Schedule (im : Image) : Prop where
  engine : Engine im
  prepare : CodeAt im 0x3b6c prepareCode
  seedA : CodeAt im 0x3b90 seedACode
  setA : CodeAt im 0x3b98 setACode
  loopA : CodeAt im 0x3ba0 loopACode
  lastA : CodeAt im 0x3bb4 lastACode
  resumeB : CodeAt im 0x3bc0 resumeBCode
  tailB : CodeAt im 0x3bc8 tailBCode
  resumeC : CodeAt im 0x3be0 resumeCCode
  seedC : CodeAt im 0x3be8 seedCCode
  setC : CodeAt im 0x3bf0 setCCode
  loopC : CodeAt im 0x3c00 loopCCode
  lastC : CodeAt im 0x3c18 lastCCode
  ranks : CodeAt im 0x3c30 RankBoot.cwCode
  handoff : CodeAt im 0x3e04 handoffCode
  folds : CodeAt im 0x3e14 FoldStream.bodyCode
  exitFold : CodeAt im 0x3e34 foldExit

theorem schedule {im : Image} (hc : CodeAt im 0x3ac8 synthCode) : Schedule im :=
  ⟨engine (CodeAt.sub hc 0 41 (by decide)) (CodeAt.sub hc 220 16 (by decide)),
   CodeAt.sub hc 41 9 (by decide),
   CodeAt.sub hc 50 2 (by decide),
   CodeAt.sub hc 52 2 (by decide),
   CodeAt.sub hc 54 5 (by decide),
   CodeAt.sub hc 59 3 (by decide),
   CodeAt.sub hc 62 2 (by decide),
   CodeAt.sub hc 64 6 (by decide),
   CodeAt.sub hc 70 2 (by decide),
   CodeAt.sub hc 72 2 (by decide),
   CodeAt.sub hc 74 4 (by decide),
   CodeAt.sub hc 78 6 (by decide),
   CodeAt.sub hc 84 6 (by decide),
   CodeAt.sub hc 90 117 (by decide),
   CodeAt.sub hc 207 4 (by decide),
   CodeAt.sub hc 211 8 (by decide),
   CodeAt.sub hc 219 1 (by decide)⟩


end ShrincsGolfCandidate.S2769.Machine.Vdp
