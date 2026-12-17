-- Modified 2026-12-17 (Yukon, link U3): sign boot row/emit routine (15 words) moved into never-executed sign padding at 0x2414; base Yukon link U2 on Sikloon-btc PR 1002 (725df6cd), itself from PR 1000, PiHiker PR 993, PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, link U1 = our T3): signer row-call block as counted loops; orphan LzTape.lean removed; base Sikloon-btc PR 1002 (725df6cd), itself from PR 1000, PiHiker PR 993, PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, signer tail as a third unpack pass): the rank install at 0x79dc is `RankBoot.sgCode3` (the generator and the third-pass header, 89 words for 117); the handoff moves to 0x7b40; the generator is 207 words.
-- Modified 2026-12-17 (Yukon, rank tables generated at start-up on PR 993): the rank install at 0x79dc is the signer's `RankBoot.sgCode` (PR 996's 85-word generator and the 32-word tail unpacker, 117 words in place of 61); the handoff moves to 0x7bb0 (its jump back to 0x1584 follows); the generator is 235 words.
-- Modified 2026-12-17 (Yukon, two unpack passes on PR 993): the prepare slot at 0x7878 starts with the three start words of the two unpack passes and keeps the table cursor and scratch words; the window decoder and its exit jump leave the generator (189 -> 179 words), as on the PR 989 line.
-- Modified 2026-12-17 (Yukon, quad routine for the digits 7..10): the signer packer is 12 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, quad routine shared with the chain loop): the signer packer is 22 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, packed path quads): the signer packer is 84 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, helper moves on PR 993): muladd and emit_var leave the packer for the never-executed padding at 0x651c and 0x1e94, as in PR 989; the packer is 25 words shorter.
-- Modified 2026-12-17 (Yukon, hole fill on PR 993): carry, reread and fOpen move into never-executed padding (0x61d4, 0x6694, 0x1c48) as in the hole-fill layout of PR 989; the signer tail is 96 words shorter.
-- Modified 2026-12-17 (Yukon, chunk join): the signer header is 80 words shorter; the packer address, lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, shared route tails): the signer packer is 96 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- PiHiker, 2026-12-16. Share the signer conversion loop and fit two startup routines in the released slots.
-- PiHiker, 2026-12-16. Pack the route operands into a single LUI and share the decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Restore 1050 table words through the aligned byte-index window.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
import ShrincsGolfCandidate.Match.Machine.RankCwInstall
import ShrincsGolfCandidate.Match.Machine.DpCalls
import ShrincsGolfCandidate.Match.Machine.FoldStream
import ShrincsGolfCandidate.Match.Machine.SigWindow

/-! # The three table calls and their concrete PC layout

Link T3 (our S1 = P2 + P4): the two eleven-row tables run their regular rows as counted loops;
the width 43 loop takes the constant step 21, the width 54 loop the alternating step 27/26. -/

namespace ShrincsGolfCandidate.S2769.Machine.DpBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp

set_option maxRecDepth 8000
set_option maxHeartbeats 1400000

/-- The six words at 0x7848: the table cursor after the 1050 unpacked words and the constant
scratch row. -/
def contCode : List (BitVec 32) := [0x00ff54b7#32, 0xa4048493#32, 0x00fe15b7#32, 0x80058593#32, 0x00100393#32, 0x0075b023#32]
/-- The nine words at 0x783c: the three start words of the two unpack passes (`LzSg.startCode`),
then `contCode`. -/
def prepareCode : List (BitVec 32) := [0x00010513#32, 0xd2df916f#32, 0xf65f916f#32] ++ contCode
shrincs_block prepareBlock := symRun {} contCode 0x7848#64 6

def seedACode : List (BitVec 32) := [0x00100513#32, 0xbcdfa0ef#32]
shrincs_block seedABlock := symRun {} seedACode 0x7860#64 3

/-- Loop registers of the width 43 table: count 22, stop at 232 (link P4: the step is the
constant 21, so no increment registers; link T3 = our S1/P2+P4). -/
def setACode : List (BitVec 32) := [0x01600513#32, 0x0e800293#32]
shrincs_block setABlock := symRun {} setACode 0x7868#64 3

/-- Rows 0..9 of the width 43 table: `addi x12,x11,-344 ; jal x1,0x2414` and the constant step
`addi x10,x10,21 ; bne x10,x5,loop`. -/
def loopACode : List (BitVec 32) := 0xea858613#32 :: 0xba1fa0ef#32 :: stepKCode

theorem loopA_head :
    decodeInstruction 0xea858613#32 = some (.base (.ADDI .x12 .x11 3752#12)) ∧
    decodeInstruction 0xba1fa0ef#32 = some (.base (.JAL .x1 2075552#21)) ∧
    signExtend12 3752#12 = -W (8*43) ∧ addr 0x7870 1 + signExtend21 2075552#21 = 0x2414 ∧
    ((addr 0x7870 1 + 4#64) &&& ~~~1#64) = addr 0x7870 2 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem loopA_spans : ∀ i < 9, widthAt 43 11 (0+i) = 43 ∧
    dpSpan 43 11 (0+i+1) + 21 = dpSpan 43 11 (0+i+2) ∧ dpSpan 43 11 (0+i+2) ≠ 232 := by
  decide

theorem loopA_last : widthAt 43 11 (0+9) = 43 ∧ dpSpan 43 11 (0+9+1) + 21 = 232 := by
  decide

/-- Row 10 of the width 43 table. -/
def lastACode : List (BitVec 32) := [0xea858613#32, 0x18f00513#32, 0xb8dfa0ef#32]

theorem lastA_calls : ∀ i < 1, Call lastACode 0x7880 i 43 11 (10+i) := by
  intro i hi
  rw [show i = 0 by omega]
  exact ⟨0xea858613#32, 0x18f00513#32, 0xb8dfa0ef#32, 3752#12, 399#12, 2075532#21,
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
shrincs_block resumeBBlock := symRun {} resumeBCode 0x788c#64 3

def tailBCode : List (BitVec 32) :=
  [0xeb058613#32, 0x0d200513#32, 0xb79fa0ef#32,
   0xeb058613#32, 0x18f00513#32, 0xb6dfa0ef#32]

theorem tailB_calls : ∀ i < 2, Call tailBCode 0x7894 i 43 9 (9+i) := by
  intro i hi
  have h : i=0 ∨ i=1 := by omega
  rcases h with rfl | rfl
  · exact ⟨0xeb058613#32, 0x0d200513#32, 0xb79fa0ef#32, 3760#12, 210#12, 2075512#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xeb058613#32, 0x18f00513#32, 0xb6dfa0ef#32, 3760#12, 399#12, 2075500#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem tailB_length : (chunks 43 9 9 2).length = 4872 := by
  rw [size_sub]
  rfl

theorem tailB_cycles : groupCost 43 9 9 2 = 15010 := by rfl

def resumeCCode : List (BitVec 32) := [0x00fe15b7#32, 0x80058593#32]
shrincs_block resumeCBlock := symRun {} resumeCCode 0x78ac#64 3

def seedCCode : List (BitVec 32) := [0x00100513#32, 0xb79fa0ef#32]
shrincs_block seedCBlock := symRun {} seedCCode 0x78b4#64 3

/-- Loop registers of the width 54 table: count 27, increments 27 and 53-27, stop at 266. -/
def setCCode : List (BitVec 32) := [0x01b00513#32, 0x01b00313#32, 0x03500393#32, 0x10a00293#32]
shrincs_block setCBlock := symRun {} setCCode 0x78bc#64 5

/-- Rows 0..8 of the width 54 table: `addi x12,x11,-432 ; jal x1,0x2414` and the loop step. -/
def loopCCode : List (BitVec 32) := 0xe5058613#32 :: 0xb45fa0ef#32 :: stepCode

theorem loopC_head :
    decodeInstruction 0xe5058613#32 = some (.base (.ADDI .x12 .x11 3664#12)) ∧
    decodeInstruction 0xb45fa0ef#32 = some (.base (.JAL .x1 2075460#21)) ∧
    signExtend12 3664#12 = -W (8*54) ∧ addr 0x78cc 1 + signExtend21 2075460#21 = 0x2414 ∧
    ((addr 0x78cc 1 + 4#64) &&& ~~~1#64) = addr 0x78cc 2 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem loopC_spans : ∀ i < 8, widthAt 54 10 (0+i) = 54 ∧
    dpSpan 54 10 (0+i+1) + tog 27 53 i = dpSpan 54 10 (0+i+2) ∧ dpSpan 54 10 (0+i+2) ≠ 266 := by
  decide

theorem loopC_last : widthAt 54 10 (0+8) = 54 ∧ dpSpan 54 10 (0+8+1) + tog 27 53 8 = 266 := by
  decide

/-- Rows 9 and 10 of the width 54 table. -/
def lastCCode : List (BitVec 32) :=
  [0xe5058613#32, 0x1bc00513#32, 0xb2dfa0ef#32,
   0xe5858613#32, 0x1bc00513#32, 0xb21fa0ef#32]

theorem lastC_calls : ∀ i < 2, Call lastCCode 0x78e0 i 54 10 (9+i) := by
  intro i hi
  have h : i=0 ∨ i=1 := by omega
  rcases h with rfl | rfl
  · exact ⟨0xe5058613#32, 0x1bc00513#32, 0xb2dfa0ef#32, 3664#12, 444#12, 2075436#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5858613#32, 0x1bc00513#32, 0xb21fa0ef#32, 3672#12, 444#12, 2075424#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem broad_length : (chunks 54 10 0 11).length = 16696 := by
  rw [size_sub]
  rfl

theorem broad_cycles : 4 + (groupCost 54 10 0 (8+1) + 2*(8+1)) + groupCost 54 10 9 2 = 69952 := by
  rfl

def handoffCode : List (BitVec 32) := [
  0x00ff3137#32, 0x97010113#32, 0xb21f906f#32]
shrincs_block handoffBlock := symRun {} handoffCode 0x7a5c#64 4

def synthCode := scanBoot ++ prepareCode ++ seedACode ++ setACode ++ loopACode ++ lastACode ++
  resumeBCode ++ tailBCode ++ resumeCCode ++ seedCCode ++ setCCode ++ loopCCode ++ lastCCode ++
  RankBoot.sgCode3 ++ handoffCode

theorem synth_length : synthCode.length = 150 := by rfl

structure Schedule (im : Image) : Prop where
  engine : Engine im
  prepare : CodeAt im 0x783c prepareCode
  seedA : CodeAt im 0x7860 seedACode
  setA : CodeAt im 0x7868 setACode
  loopA : CodeAt im 0x7870 loopACode
  lastA : CodeAt im 0x7880 lastACode
  resumeB : CodeAt im 0x788c resumeBCode
  tailB : CodeAt im 0x7894 tailBCode
  resumeC : CodeAt im 0x78ac resumeCCode
  seedC : CodeAt im 0x78b4 seedCCode
  setC : CodeAt im 0x78bc setCCode
  loopC : CodeAt im 0x78cc loopCCode
  lastC : CodeAt im 0x78e0 lastCCode
  ranks : CodeAt im 0x78f8 RankBoot.sgCode3
  handoff : CodeAt im 0x7a5c handoffCode

/-- Link U3: the row/emit routine is placed by the runtime (0x2414), not by the boot listing. -/
theorem schedule {im : Image} (hc : CodeAt im 0x7810 synthCode) (hr : CodeAt im 0x2414 rowHole) :
    Schedule im :=
  ⟨engine (CodeAt.sub hc 0 11 (by decide)) hr,
   CodeAt.sub hc 11 9 (by decide),
   CodeAt.sub hc 20 2 (by decide),
   CodeAt.sub hc 22 2 (by decide),
   CodeAt.sub hc 24 4 (by decide),
   CodeAt.sub hc 28 3 (by decide),
   CodeAt.sub hc 31 2 (by decide),
   CodeAt.sub hc 33 6 (by decide),
   CodeAt.sub hc 39 2 (by decide),
   CodeAt.sub hc 41 2 (by decide),
   CodeAt.sub hc 43 4 (by decide),
   CodeAt.sub hc 47 5 (by decide),
   CodeAt.sub hc 52 6 (by decide),
   CodeAt.sub hc 58 89 (by decide),
   CodeAt.sub hc 147 3 (by decide)⟩

end ShrincsGolfCandidate.S2769.Machine.DpBoot
