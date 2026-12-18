-- Modified 2026-12-18 (Yukon, merge M8: RKursatV's verifier from PR 1029 (b9562a43)): this file is RKursatV's PR 1029 version (verify foldhole, tramp and psplit); verifier 2,371 code words + 960 data bytes = 10,444 bytes.
-- Modified 2026-12-18 (Yukon, verify psplit): prepare words 0..5 run at 0x1c80 and 0x1d14 (dead words of ht_verify); words 6..8 stay at 0x30d8; the schedule from 0x30f0 on moved down by 6 words, its calls re-encoded; the start-up code is 255 words.
-- Modified 2026-12-18 (Yukon, verify tramp): the handoff runs at 0x18d0 (dead words of bgs_verify) behind a one-word jump at 0x3404; the start-up code is 261 words.
-- Modified 2026-12-18 (Yukon, verify foldhole): the fold-stream body and its exit jump live at 0x20e4 (dead words of the packed-key routine); the start-up code is 264 words; the fold call and exit jumps follow.
-- Modified 2026-12-18 (Yukon, P6 = Y6 on PR 1016: verifier info rows as a byte stream): verifier pcs behind the tail unpacker moved up 8 bytes; the rank install `RankBoot.vsgCode` is 154 words; handoff, fold body and its exit follow at 0x3404/0x3414/0x3434 (jumps re-encoded); 273 boot words; the verifier stores the 72 info rows as header nibbles and big-endian bytes (cut C5): disk 960 bytes at 0xfffc40, verifier 10,528 bytes.
-- Modified 2026-12-18 (Yukon, P3 = Y3 on PR 1016: verifier rounds generator): verifier pcs behind the tail unpacker moved up 40 bytes; the rank install `RankBoot.vsgCode` is 152 words; handoff, fold body and its exit follow at 0x33fc/0x340c/0x342c (jumps re-encoded); 271 boot words; the verifier stores round rows 0, 1, 2 and 14 and generates rows 3..13 at start-up (cut C3): disk 1,440 bytes at 0xfffa60, verifier 10,912 bytes.
-- Modified 2026-12-18 (Yukon, P2 = Y2 on PR 1016: verifier info rows copy): verifier pcs behind the tail unpacker moved up 64 bytes; the rank install `RankBoot.vsgCode` is 142 words; handoff, fold body and its exit follow at 0x33d4/0x33e4/0x3404 (jumps re-encoded); 261 boot words; the verifier stores info rows 0..31 and 48..71 and copies rows 32..47 from rows 0..15 at start-up (cut C4): disk 1,520 bytes at 0xfffa10, verifier 10,952 bytes.
-- Modified 2026-12-18 (Yukon, P1 = Y1 on PR 1016: verifier divisor fill): verifier pcs behind the tail unpacker moved up 36 bytes (dictionary loop 40); the rank install is the verifier's `RankBoot.vsgCode` (126 words); handoff, fold body and its exit follow at 0x3394/0x33a4/0x33c4 (jumps re-encoded); 245 boot words; the verifier stores divisors 0..9, 41, 42 and fills the 32 equal cells 9..40 at start-up (cut C2): disk 1,648 bytes at 0xfff990, verifier 11,016 bytes.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): the rank install at 0x319c is `RankBoot.sgCode` (PR 996's 85-word generator and the 32-word tail unpacker, 117 words for 61), as in our level m; the handoff, fold body, its exit and the bulk copy move up by 56 words (0x3370, 0x3380, 0x33a0, 0x33a4) and the jumps into and out of them follow; the boot region is 236 words; the row groups cost 110 fewer cycles per call.
-- Modified 2026-12-17 by ty-perbole. Relink verifier helpers, fold and startup after sharing path routes.
-- Modified 2026-12-16 by ty-perbole. Count plain and table pairs, join parity paths.
-- Modified 2026-12-16 by ty-perbole. Adapt Sikloon-btc PR 994 (9a7f6b94) path schedules to a shorter fold and packed startup.
-- Modified 2026-12-16. Count the mask loop and share the pair-output routines.
-- Modified 2026-12-16. Share the indexed verifier-chain loads and setup, then relocate startup.
-- Modified 2026-12-16. Rebase prasincs PR 992 boot loops on PiHiker PR 993 key generation and short verifier.
-- Modified 2026-12-16. Rebase prasincs PR 992 P3/P4 verifier loops onto Sikloon-btc PR 991 and adjust handoff, cycle counts and size.
-- Modified 2026-12-16 (Yukon, digit calls): the verifier code behind the suffix groups moved down by 122 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, scan loop): the verifier code behind the long-division scan moved down by 210 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, limb loop): the verifier code behind the suffix limb copy moved down by 250 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, group loop): the verifier code behind the suffix groups moved down by 580 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, link P4): constant-step loop for the width-43 row table; base Yukon link P3 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link P3): verifier row-call block as counted loops; base Yukon link P2 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Batch row copies in groups of four.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
-- Modified 2026-12-16 by PiHiker. Share the verifier's two WOTS loop bodies with an x1 return link.
import ShrincsGolfCandidate.Match.Machine.RankInstall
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


/-- Prepare words 0..2 and a jump, in the dead words 177..180 of ht_verify. -/
def prepareA : List (BitVec 32) := [0x00010413#32, 0x00ff44b7#32, 0xc9048493#32, 0x0880006f#32]
shrincs_block prepareABlock := symRun {} prepareA 0x1c80#64 5

/-- Prepare words 3..5 and a jump back, in the dead words 214..217 of ht_verify. -/
def prepareB : List (BitVec 32) := [0x00fe15b7#32, 0x80058593#32, 0x00100393#32, 0x3b80106f#32]
shrincs_block prepareBBlock := symRun {} prepareB 0x1d14#64 5

def prepareCode : List (BitVec 32) := [0x0075b023#32, 0x1b640513#32, 0x804ff0ef#32]
shrincs_block prepareBlock := symRun {} prepareCode 0x30d8#64 4

def seedACode : List (BitVec 32) := [0x00100513#32, 0xfd1ff0ef#32]
shrincs_block seedABlock := symRun {} seedACode 0x30e4#64 3

/-- Loop registers of the width 43 table: count 22, stop at 232 (link P4: the step is the
constant 21, so no increment registers). -/
def setACode : List (BitVec 32) := [0x01600b13#32, 0x0e800c93#32]
shrincs_block setABlock := symRun {} setACode 0x30ec#64 3

/-- Rows 0..9 of the width 43 table: `addi x12,x11,-344 ; addi x10,x22,0 ; jal x1,0x309c` and
the constant step `addi x22,x22,21 ; bne x22,x25,loop`. -/
def loopACode : List (BitVec 32) := 0xea858613#32 :: 0x000b0513#32 :: 0xfa1ff0ef#32 :: stepKCode

theorem loopA_head :
    decodeInstruction 0xea858613#32 = some (.base (.ADDI .x12 .x11 3752#12)) ∧
    decodeInstruction 0x000b0513#32 = some (.base (.ADDI .x10 .x22 0#12)) ∧
    decodeInstruction 0xfa1ff0ef#32 = some (.base (.JAL .x1 2097056#21)) ∧
    signExtend12 3752#12 = -W (8*43) ∧ signExtend12 0#12 = 0#64 ∧
    addr 0x30f4 2 + signExtend21 2097056#21 = 0x309c ∧
    ((addr 0x30f4 2 + 4#64) &&& ~~~1#64) = addr 0x30f4 3 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem loopA_spans : ∀ i < 9, widthAt 43 11 (0+i) = 43 ∧
    dpSpan 43 11 (0+i+1) + 21 = dpSpan 43 11 (0+i+2) ∧ dpSpan 43 11 (0+i+2) ≠ 232 := by
  decide

theorem loopA_last : widthAt 43 11 (0+9) = 43 ∧ dpSpan 43 11 (0+9+1) + 21 = 232 := by
  decide

/-- Row 10 of the width 43 table. -/
def lastACode : List (BitVec 32) := [0xea858613#32, 0x18f00513#32, 0xf8dff0ef#32]

theorem lastA_calls : ∀ i < 1, Call lastACode 0x3108 i 43 11 (10+i) := by
  intro i hi
  rw [show i = 0 by omega]
  exact ⟨0xea858613#32, 0x18f00513#32, 0xf8dff0ef#32, 3752#12, 399#12, 2097036#21,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem size_sub (w p lo n : Nat) :
    (chunks w p lo n).length = 8*dpStart w p (lo+n+1) - 8*dpStart w p (lo+1) := by
  have h := chunks_size w p lo n
  omega

theorem plain_length : (chunks 43 11 0 11).length = 12512 := by
  rw [size_sub]
  rfl

theorem plain_cycles : 2 + (groupCost 43 11 0 (9+1) + 2*(9+1)) + groupCost 43 11 10 1 = 34300 := by
  rfl

def resumeBCode : List (BitVec 32) := [0x00fea5b7#32, 0x80058593#32]
shrincs_block resumeBBlock := symRun {} resumeBCode 0x3114#64 3

def tailBCode : List (BitVec 32) :=
  [0xeb058613#32, 0x0d200513#32, 0xf79ff0ef#32,
   0xeb058613#32, 0x18f00513#32, 0xf6dff0ef#32]

theorem tailB_calls : ∀ i < 2, Call tailBCode 0x311c i 43 9 (9+i) := by
  intro i hi
  have h : i=0 ∨ i=1 := by omega
  rcases h with rfl | rfl
  · exact ⟨0xeb058613#32, 0x0d200513#32, 0xf79ff0ef#32, 3760#12, 210#12, 2097016#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xeb058613#32, 0x18f00513#32, 0xf6dff0ef#32, 3760#12, 399#12, 2097004#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem tailB_length : (chunks 43 9 9 2).length = 4872 := by
  rw [size_sub]
  rfl

theorem tailB_cycles : groupCost 43 9 9 2 = 7206 := by rfl

def resumeCCode : List (BitVec 32) := [0x00fe15b7#32, 0x80058593#32]
shrincs_block resumeCBlock := symRun {} resumeCCode 0x3134#64 3

def seedCCode : List (BitVec 32) := [0x00100513#32, 0xf79ff0ef#32]
shrincs_block seedCBlock := symRun {} seedCCode 0x313c#64 3

/-- Loop registers of the width 54 table: count 27, increments 27 and 53-27, stop at 266. -/
def setCCode : List (BitVec 32) := [0x01b00b13#32, 0x01b00b93#32, 0x03500c13#32, 0x10a00c93#32]
shrincs_block setCBlock := symRun {} setCCode 0x3144#64 5

/-- Rows 0..8 of the width 54 table:
`addi x12,x11,-432 ; addi x10,x22,0 ; jal x1,0x309c` and the loop step. -/
def loopCCode : List (BitVec 32) := 0xe5058613#32 :: 0x000b0513#32 :: 0xf41ff0ef#32 :: stepCode

theorem loopC_head :
    decodeInstruction 0xe5058613#32 = some (.base (.ADDI .x12 .x11 3664#12)) ∧
    decodeInstruction 0x000b0513#32 = some (.base (.ADDI .x10 .x22 0#12)) ∧
    decodeInstruction 0xf41ff0ef#32 = some (.base (.JAL .x1 2096960#21)) ∧
    signExtend12 3664#12 = -W (8*54) ∧ signExtend12 0#12 = 0#64 ∧
    addr 0x3154 2 + signExtend21 2096960#21 = 0x309c ∧
    ((addr 0x3154 2 + 4#64) &&& ~~~1#64) = addr 0x3154 3 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem loopC_spans : ∀ i < 8, widthAt 54 10 (0+i) = 54 ∧
    dpSpan 54 10 (0+i+1) + tog 27 53 i = dpSpan 54 10 (0+i+2) ∧ dpSpan 54 10 (0+i+2) ≠ 266 := by
  decide

theorem loopC_last : widthAt 54 10 (0+8) = 54 ∧ dpSpan 54 10 (0+8+1) + tog 27 53 8 = 266 := by
  decide

/-- Rows 9 and 10 of the width 54 table. -/
def lastCCode : List (BitVec 32) :=
  [0xe5058613#32, 0x1bc00513#32, 0xf29ff0ef#32,
   0xe5858613#32, 0x1bc00513#32, 0xf1dff0ef#32]

theorem lastC_calls : ∀ i < 2, Call lastCCode 0x316c i 54 10 (9+i) := by
  intro i hi
  have h : i=0 ∨ i=1 := by omega
  rcases h with rfl | rfl
  · exact ⟨0xe5058613#32, 0x1bc00513#32, 0xf29ff0ef#32, 3664#12, 444#12, 2096936#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5858613#32, 0x1bc00513#32, 0xf1dff0ef#32, 3672#12, 444#12, 2096924#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem broad_length : (chunks 54 10 0 11).length = 16696 := by
  rw [size_sub]
  rfl

theorem broad_cycles : 4 + (groupCost 54 10 0 (8+1) + 3*(8+1)) + groupCost 54 10 9 2 = 35887 := by
  rfl

def handoffCode : List (BitVec 32) := [
  0x000010b7#32, 0x00408093#32, 0x00fa0137#32, 0x1350006f#32]
shrincs_block handoffBlock := symRun {} handoffCode 0x18d0#64 5

/-- The jump from the end of the rank install to the handoff. -/
def handoffJump : List (BitVec 32) := [0xce4fe06f#32]
shrincs_block handoffJumpBlock := symRun {} handoffJump 0x33ec#64 2

def foldExit : List (BitVec 32) := [0x7e10006f#32]
shrincs_block foldExitBlock := symRun {} foldExit 0x2104#64 2

def synthCode := runtimeCode ++ prepareCode ++ seedACode ++ setACode ++ loopACode ++ lastACode ++
  resumeBCode ++ tailBCode ++ resumeCCode ++ seedCCode ++ setCCode ++ loopCCode ++ lastCCode ++
  RankBoot.vsgCode ++ handoffJump ++ Bulk.code

theorem synth_length : synthCode.length = 255 := by rfl

structure Schedule (im : Image) : Prop where
  engine : Engine im
  prepare : CodeAt im 0x30d8 prepareCode
  prepA : CodeAt im 0x1c80 prepareA
  prepB : CodeAt im 0x1d14 prepareB
  seedA : CodeAt im 0x30e4 seedACode
  setA : CodeAt im 0x30ec setACode
  loopA : CodeAt im 0x30f4 loopACode
  lastA : CodeAt im 0x3108 lastACode
  resumeB : CodeAt im 0x3114 resumeBCode
  tailB : CodeAt im 0x311c tailBCode
  resumeC : CodeAt im 0x3134 resumeCCode
  seedC : CodeAt im 0x313c seedCCode
  setC : CodeAt im 0x3144 setCCode
  loopC : CodeAt im 0x3154 loopCCode
  lastC : CodeAt im 0x316c lastCCode
  ranks : CodeAt im 0x3184 RankBoot.vsgCode
  handoffJ : CodeAt im 0x33ec handoffJump
  handoff : CodeAt im 0x18d0 handoffCode
  folds : CodeAt im 0x20e4 FoldStream.bodyCode
  exitFold : CodeAt im 0x2104 foldExit

theorem schedule {im : Image} (hc : CodeAt im 0x3034 synthCode)
    (hf : CodeAt im 0x20e4 (FoldStream.bodyCode ++ foldExit))
    (hh : CodeAt im 0x18d0 handoffCode)
    (hA : CodeAt im 0x1c80 prepareA) (hB : CodeAt im 0x1d14 prepareB) : Schedule im :=
  ⟨engine (CodeAt.sub hc 0 41 (by decide)) (CodeAt.sub hc 239 16 (by decide)),
   CodeAt.sub hc 41 3 (by decide),
   hA,
   hB,
   CodeAt.sub hc 44 2 (by decide),
   CodeAt.sub hc 46 2 (by decide),
   CodeAt.sub hc 48 5 (by decide),
   CodeAt.sub hc 53 3 (by decide),
   CodeAt.sub hc 56 2 (by decide),
   CodeAt.sub hc 58 6 (by decide),
   CodeAt.sub hc 64 2 (by decide),
   CodeAt.sub hc 66 2 (by decide),
   CodeAt.sub hc 68 4 (by decide),
   CodeAt.sub hc 72 6 (by decide),
   CodeAt.sub hc 78 6 (by decide),
   CodeAt.sub hc 84 154 (by decide),
   CodeAt.sub hc 238 1 (by decide),
   hh,
   CodeAt.sub hf 0 8 (by decide),
   CodeAt.sub hf 8 1 (by decide)⟩


end ShrincsGolfCandidate.S2769.Machine.Vdp
