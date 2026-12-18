-- Modified 2026-12-17 (Yukon, X2: signer relink from 0x5114 on PR 1008): signer pcs at or after 0x5144 relinked; re-encoded jumps; `synthCode` is the scan loop and the boot code (119 words; `rankSplit` loses its 3 unused words); the 12 NOPs at 0x5114 and the 3 unused words at 0x52cc are dropped and the 15-word boot row/emit routine moves into the never-executed spare pickCode words at 0x2414 (as our link U3 on PR 1002).
-- Modified 2026-12-17 (Yukon, X1b: fold table generator in the conversion pad on PR 1008): the two glue calls (0x52b8, 0x52c4) reach the fold table generator at 0x156c; RKursatV's FoldGen.tabCode (public PR 998, submission 61aa268a) moves from the signer end (0x7930) to 0x156c.
-- Modified 2026-12-17 (Yukon, signer fold tables from PR 998's generator): the fold glue (`glueCode`, 11 words) takes 11 of the 14 unused words after the jump at 0x529c; it calls RKursatV's fold table generator (FoldGen.tabCode, public PR 998, submission 61aa268a) twice.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 signer): the 61 words of the pair install at 0x5268 are `rankSplit`: the 13 entry words of PR 996's generator, a jump to its loop (appended at 0x7810), 14 unused words, its final word and the unchanged tail unpacker at 0x52dc; the hole keeps its size; the first word at 0x51ac (the slot of the second pass, `LzSg.slotCode`) is `addi a0,a1,474`.
-- Modified 2026-12-16. Move the transform driver into the space recovered by sharing the conversion loop.
-- Modified 2026-12-16. Share the leaf initializers and embed the signer startup inside the vacated space.
-- Modified 2026-12-16. Share header reconstruction across 41 scanner calls and relocate the signer packer and startup by 80 words.
-- Modified 2026-12-16. Adapt prasincs PR 992 P2/P4 counted signer rows to the two-pass startup from PR 991. Keep the scan and row helpers in the boot region.
-- Modified 2026-12-16 (Yukon, link P7): packer emit64 helper moved into the dead hole at 0x2440 (continues the hole fills of links P1/P5); base Yukon link P6 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link P6): packer muladd helper moved into the route-code nop hole at 0x651c, idea from zereraz submission 8ff7dc82; base Yukon link P5 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link P5): two sign boot routines moved into unreachable holes; base Yukon link P4 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link P4): constant-step loop for the width-43 row table; base Yukon link P3 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link P2): boot row calls of the signer tables run as two counted loops; base Yukon link P1 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link P1): never-executed sign nops filled with relocated code; base PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16. Store three path parameters in one instruction and share their decoder.
-- Modified 2026-12-16. Combine Sikloon-btc PR 991 packed startup and verifier with zereraz PR 989 and prasincs PR 986 signer layout on PiHiker PR 984.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Restore 1050 table words through the aligned byte-index window.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 (Yukon, two unpack passes): the window decoder and its exit jump are removed; the slot at 0x51ac holds the end of the second unpack header and the six words that set the table cursor.
import ShrincsGolfCandidate.Match.Machine.RankInstall
import ShrincsGolfCandidate.Match.Machine.RankCwBlocks
import ShrincsGolfCandidate.Match.Machine.DpCalls
import ShrincsGolfCandidate.Match.Machine.FoldStream
import ShrincsGolfCandidate.Match.Machine.SigWindow

/-! # The three table calls and their concrete PC layout -/

namespace ShrincsGolfCandidate.S2769.Machine.DpBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp

set_option maxRecDepth 8000
set_option maxHeartbeats 1400000

/-- The six words at 0x514c: the table cursor after the 1050 unpacked words and the constant
scratch row. -/
def contCode : List (BitVec 32) := [0x00ff54b7#32, 0xa4048493#32, 0x00fe15b7#32, 0x80058593#32, 0x00100393#32, 0x0075b023#32]
/-- The nine words at 0x5140: the second half of the second unpack header (`LzSg.slotCode`),
then `contCode`. -/
def prepareCode : List (BitVec 32) := [0x1da58513#32, 0x01000637#32, 0x1cc0016f#32] ++ contCode
shrincs_block prepareBlock := symRun {} contCode 0x514c#64 6

def seedACode : List (BitVec 32) := [0x00100513#32, 0xac8fd0ef#32]
shrincs_block seedABlock := symRun {} seedACode 0x5164#64 3

/-- Loop registers of the width 43 table: count 22, stop at 232 (link P4: the step is the
constant 21, so no increment registers). -/
def setACode : List (BitVec 32) := [0x01600513#32, 0x0e800293#32]
shrincs_block setABlock := symRun {} setACode 0x516c#64 3

/-- Rows 0..9 of the width 43 table: `addi x12,x11,-344 ; jal x1,0x2414` and the constant step
`addi x10,x10,21 ; bne x10,x5,loop`. -/
def loopACode : List (BitVec 32) := 0xea858613#32 :: 0xa9cfd0ef#32 :: stepKCode

theorem loopA_head :
    decodeInstruction 0xea858613#32 = some (.base (.ADDI .x12 .x11 3752#12)) ∧
    decodeInstruction 0xa9cfd0ef#32 = some (.base (.JAL .x1 2085532#21)) ∧
    signExtend12 3752#12 = -W (8*43) ∧ addr 0x5174 1 + signExtend21 2085532#21 = 0x2414 ∧
    ((addr 0x5174 1 + 4#64) &&& ~~~1#64) = addr 0x5174 2 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem loopA_spans : ∀ i < 9, widthAt 43 11 (0+i) = 43 ∧
    dpSpan 43 11 (0+i+1) + 21 = dpSpan 43 11 (0+i+2) ∧ dpSpan 43 11 (0+i+2) ≠ 232 := by
  decide

theorem loopA_last : widthAt 43 11 (0+9) = 43 ∧ dpSpan 43 11 (0+9+1) + 21 = 232 := by
  decide

/-- Row 10 of the width 43 table. -/
def lastACode : List (BitVec 32) := [0xea858613#32, 0x18f00513#32, 0xa88fd0ef#32]

theorem lastA_calls : ∀ i < 1, Call lastACode 0x5184 i 43 11 (10+i) := by
  intro i hi
  rw [show i = 0 by omega]
  exact ⟨0xea858613#32, 0x18f00513#32, 0xa88fd0ef#32, 3752#12, 399#12, 2085512#21,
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
shrincs_block resumeBBlock := symRun {} resumeBCode 0x5190#64 3

def tailBCode : List (BitVec 32) :=
  [0xeb058613#32, 0x0d200513#32, 0xa74fd0ef#32,
   0xeb058613#32, 0x18f00513#32, 0xa68fd0ef#32]

theorem tailB_calls : ∀ i < 2, Call tailBCode 0x5198 i 43 9 (9+i) := by
  intro i hi
  have h : i=0 ∨ i=1 := by omega
  rcases h with rfl | rfl
  · exact ⟨0xeb058613#32, 0x0d200513#32, 0xa74fd0ef#32, 3760#12, 210#12, 2085492#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xeb058613#32, 0x18f00513#32, 0xa68fd0ef#32, 3760#12, 399#12, 2085480#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem tailB_length : (chunks 43 9 9 2).length = 4872 := by
  rw [size_sub]
  rfl

theorem tailB_cycles : groupCost 43 9 9 2 = 15010 := by rfl

def resumeCCode : List (BitVec 32) := [0x00fe15b7#32, 0x80058593#32]
shrincs_block resumeCBlock := symRun {} resumeCCode 0x51b0#64 3

def seedCCode : List (BitVec 32) := [0x00100513#32, 0xa74fd0ef#32]
shrincs_block seedCBlock := symRun {} seedCCode 0x51b8#64 3

/-- Loop registers of the width 54 table: count 27, increments 27 and 53-27, stop at 266. -/
def setCCode : List (BitVec 32) := [0x01b00513#32, 0x01b00313#32, 0x03500393#32, 0x10a00293#32]
shrincs_block setCBlock := symRun {} setCCode 0x51c0#64 5

/-- Rows 0..8 of the width 54 table: `addi x12,x11,-432 ; jal x1,0x2414` and the loop step. -/
def loopCCode : List (BitVec 32) := 0xe5058613#32 :: 0xa40fd0ef#32 :: stepCode

theorem loopC_head :
    decodeInstruction 0xe5058613#32 = some (.base (.ADDI .x12 .x11 3664#12)) ∧
    decodeInstruction 0xa40fd0ef#32 = some (.base (.JAL .x1 2085440#21)) ∧
    signExtend12 3664#12 = -W (8*54) ∧ addr 0x51d0 1 + signExtend21 2085440#21 = 0x2414 ∧
    ((addr 0x51d0 1 + 4#64) &&& ~~~1#64) = addr 0x51d0 2 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem loopC_spans : ∀ i < 8, widthAt 54 10 (0+i) = 54 ∧
    dpSpan 54 10 (0+i+1) + tog 27 53 i = dpSpan 54 10 (0+i+2) ∧ dpSpan 54 10 (0+i+2) ≠ 266 := by
  decide

theorem loopC_last : widthAt 54 10 (0+8) = 54 ∧ dpSpan 54 10 (0+8+1) + tog 27 53 8 = 266 := by
  decide

/-- Rows 9 and 10 of the width 54 table. -/
def lastCCode : List (BitVec 32) :=
  [0xe5058613#32, 0x1bc00513#32, 0xa28fd0ef#32,
   0xe5858613#32, 0x1bc00513#32, 0xa1cfd0ef#32]

theorem lastC_calls : ∀ i < 2, Call lastCCode 0x51e4 i 54 10 (9+i) := by
  intro i hi
  have h : i=0 ∨ i=1 := by omega
  rcases h with rfl | rfl
  · exact ⟨0xe5058613#32, 0x1bc00513#32, 0xa28fd0ef#32, 3664#12, 444#12, 2085416#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5858613#32, 0x1bc00513#32, 0xa1cfd0ef#32, 3672#12, 444#12, 2085404#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem broad_length : (chunks 54 10 0 11).length = 16696 := by
  rw [size_sub]
  rfl

theorem broad_cycles : 4 + (groupCost 54 10 0 (8+1) + 2*(8+1)) + groupCost 54 10 9 2 = 69952 := by
  rfl

def handoffCode : List (BitVec 32) := [
  0x00ff3137#32, 0x97010113#32, 0xb18fc06f#32]
shrincs_block handoffBlock := symRun {} handoffCode 0x52e4#64 4

/-- The fold glue at 0x5234 (the entry jump comes here first): `t5` = 0x8000, `t6` = 72, then
RKursatV's table generator (`FoldGen.tabCode`, PR 998, at 0x156c since Yukon X1b) for the odd table (43 cells a
row, modulus 7) at 0xff3c90 and the even table (54 cells, modulus 6) after it, with the descriptors read
through `sp`; then the jump to the unpacking stage at 0x52f0. -/
def glueCode : List (BitVec 32) := [0x00008f37#32, 0x04800f93#32, 0x02a00613#32, 0x00700693#32, 0x00ff4537#32, 0xc9050513#32, 0xb20fc0ef#32, 0x03500613#32, 0x00600693#32, 0xb14fc0ef#32, 0x0940006f#32]

/-- The 61 words of the old pair install: the 13 entry words of PR 996's generator, a jump to its
loop (appended after the last runtime word at 0x7798), the fold glue (the 3 unused words after it
are dropped, Yukon X2), its final
word, and the tail unpacker that follows it. -/
def rankSplit : List (BitVec 32) := RankBoot.CwGen.sl 0 13 ++ (0x5680206f#32 ::
  (glueCode ++ (RankBoot.CwGen.sl 84 1 ++ RankBoot.Tail.code)))

def synthCode := scanBoot ++ prepareCode ++ seedACode ++ setACode ++ loopACode ++ lastACode ++
  resumeBCode ++ tailBCode ++ resumeCCode ++ seedCCode ++ setCCode ++ loopCCode ++ lastCCode ++
  rankSplit ++ handoffCode

theorem synth_length : synthCode.length = 119 := by rfl

structure Schedule (im : Image) : Prop where
  engine : Engine im
  prepare : CodeAt im 0x5140 prepareCode
  seedA : CodeAt im 0x5164 seedACode
  setA : CodeAt im 0x516c setACode
  loopA : CodeAt im 0x5174 loopACode
  lastA : CodeAt im 0x5184 lastACode
  resumeB : CodeAt im 0x5190 resumeBCode
  tailB : CodeAt im 0x5198 tailBCode
  resumeC : CodeAt im 0x51b0 resumeCCode
  seedC : CodeAt im 0x51b8 seedCCode
  setC : CodeAt im 0x51c0 setCCode
  loopC : CodeAt im 0x51d0 loopCCode
  lastC : CodeAt im 0x51e4 lastCCode
  rankEntry : CodeAt im 0x51fc (RankBoot.CwGen.sl 0 13)
  rankJump : CodeAt im 0x5230 [0x5680206f#32]
  foldGlue : CodeAt im 0x5234 glueCode
  rankFin : CodeAt im 0x5260 (RankBoot.CwGen.sl 84 1)
  rankTail : CodeAt im 0x5264 RankBoot.Tail.code
  handoff : CodeAt im 0x52e4 handoffCode

/-- Yukon X2: the row/emit routine is placed by the runtime (0x2414), not by the boot listing. -/
theorem schedule {im : Image} (hc : CodeAt im 0x5114 synthCode) (hr : CodeAt im 0x2414 rowHole) :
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
   CodeAt.sub hc 58 13 (by decide),
   CodeAt.sub hc 71 1 (by decide),
   CodeAt.sub hc 72 11 (by decide),
   CodeAt.sub hc 83 1 (by decide),
   CodeAt.sub hc 84 32 (by decide),
   CodeAt.sub hc 116 3 (by decide)⟩

end ShrincsGolfCandidate.S2769.Machine.DpBoot
