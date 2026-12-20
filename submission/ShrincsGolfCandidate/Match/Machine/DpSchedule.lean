-- Yukon, C18: the signer's fallback calls the lazy walk's pieces (idea: RKursatV, submission 979dcf0d, change 18); the signer relinked -368 B (ours)
-- Modified 2026-12-20 (Yukon, R3B: site 1's unrolled init calls the shared init; the shared init's stores as a loop; the signer relinked -116 B; ours)
-- Modified 2026-12-20 (Yukon, R3A: dead/no-op words removed (C: decoder words 51..57; parent; D) and the signer relinked -72 B; ours)
-- Modified 2026-12-20 (Yukon, F1: signer fallback cut 1, the signer's schedule becomes a copy of the keygen's `scheduleK` (K schedule proofs restored from our U2 tree; xori fold in the copy, xori idea: gunjoh001, submission 9261ebb4) and the signer is relinked -180 B; ours)
-- Modified 2026-12-20 (Yukon, XO: the signer's slot pair `xori x7,x7,4; add x6,x6,x7` becomes `xori x6,x28,4` at its 6 sites (SrRead.indexCode 14 -> 13 words) and the signer is relinked; idea: gunjoh001, submission 9261ebb4 (peephole), relink ours)
-- Modified 2026-12-19 (Yukon, SR: mechanical signer relink, 3 dead nop words dropped from the signer image and every jump and code address across them re-encoded; ours)
-- Modified 2026-12-18 (Yukon, S1: R1's start-up words in dead runtime words): the slot's last word jumps to R1's start-up words at 0x20b8; idea: hashsmasher420, submission dff842df (PR 1017).
-- Modified 2026-12-18 (Yukon, R1: packer route table): the slot's last word jumps to the appended start-up words (0x71d4).
-- Modified 2026-12-18 (Yukon, merge M: hashsmasher420's gen-in-holes from PR 1017 (submission dff842df) on ty-perbole's PR 1016 (1faf5c68)): the jump at 0x529c reaches the generator loop at 0x1f90 and the two glue calls reach `FoldGen.tabCode` at 0x24e0 (were 0x74cc/0x75ec).
-- Modified 2026-12-17. Relink signer startup for the 6,451-word runtime after integrating the PR 1007 header with PR 1008.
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


namespace ShrincsGolfCandidate.S2769.Machine.DpBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp

set_option maxRecDepth 8000
set_option maxHeartbeats 1400000

def contCode : List (BitVec 32) := [0x00ff54b7#32, 0xa4048493#32, 0x00fe15b7#32, 0x80058593#32, 0x00100393#32, 0x0075b023#32]
def prepareCode : List (BitVec 32) := [0x1da58513#32, 0x01000637#32, 0x9e0fd06f#32] ++ contCode
shrincs_block prepareBlock := symRun {} contCode 0x4edc#64 6

def seedACode : List (BitVec 32) := [0x00100513#32, 0xfb9ff0ef#32]
shrincs_block seedABlock := symRun {} seedACode 0x4ef4#64 3

def setACode : List (BitVec 32) := [0x01600513#32, 0x0e800293#32]
shrincs_block setABlock := symRun {} setACode 0x4efc#64 3

def loopACode : List (BitVec 32) := 0xea858613#32 :: 0xf8dff0ef#32 :: stepKCode

theorem loopA_head :
    decodeInstruction 0xea858613#32 = some (.base (.ADDI .x12 .x11 3752#12)) ∧
    decodeInstruction 0xf8dff0ef#32 = some (.base (.JAL .x1 2097036#21)) ∧
    signExtend12 3752#12 = -W (8*43) ∧ addr 0x4f04 1 + signExtend21 2097036#21 = 0x4e94 ∧
    ((addr 0x4f04 1 + 4#64) &&& ~~~1#64) = addr 0x4f04 2 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem loopA_spans : ∀ i < 9, widthAt 43 11 (0+i) = 43 ∧
    dpSpan 43 11 (0+i+1) + 21 = dpSpan 43 11 (0+i+2) ∧ dpSpan 43 11 (0+i+2) ≠ 232 := by
  decide

theorem loopA_last : widthAt 43 11 (0+9) = 43 ∧ dpSpan 43 11 (0+9+1) + 21 = 232 := by
  decide

def lastACode : List (BitVec 32) := [0xea858613#32, 0x18f00513#32, 0xf79ff0ef#32]

theorem lastA_calls : ∀ i < 1, Call lastACode 0x4f14 i 43 11 (10+i) := by
  intro i hi
  rw [show i = 0 by omega]
  exact ⟨0xea858613#32, 0x18f00513#32, 0xf79ff0ef#32, 3752#12, 399#12, 2097016#21,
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
shrincs_block resumeBBlock := symRun {} resumeBCode 0x4f20#64 3

def tailBCode : List (BitVec 32) :=
  [0xeb058613#32, 0x0d200513#32, 0xf65ff0ef#32,
   0xeb058613#32, 0x18f00513#32, 0xf59ff0ef#32]

theorem tailB_calls : ∀ i < 2, Call tailBCode 0x4f28 i 43 9 (9+i) := by
  intro i hi
  have h : i=0 ∨ i=1 := by omega
  rcases h with rfl | rfl
  · exact ⟨0xeb058613#32, 0x0d200513#32, 0xf65ff0ef#32, 3760#12, 210#12, 2096996#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xeb058613#32, 0x18f00513#32, 0xf59ff0ef#32, 3760#12, 399#12, 2096984#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem tailB_length : (chunks 43 9 9 2).length = 4872 := by
  rw [size_sub]
  rfl

theorem tailB_cycles : groupCost 43 9 9 2 = 15010 := by rfl

def resumeCCode : List (BitVec 32) := [0x00fe15b7#32, 0x80058593#32]
shrincs_block resumeCBlock := symRun {} resumeCCode 0x4f40#64 3

def seedCCode : List (BitVec 32) := [0x00100513#32, 0xf65ff0ef#32]
shrincs_block seedCBlock := symRun {} seedCCode 0x4f48#64 3

def setCCode : List (BitVec 32) := [0x01b00513#32, 0x01b00313#32, 0x03500393#32, 0x10a00293#32]
shrincs_block setCBlock := symRun {} setCCode 0x4f50#64 5

def loopCCode : List (BitVec 32) := 0xe5058613#32 :: 0xf31ff0ef#32 :: stepCode

theorem loopC_head :
    decodeInstruction 0xe5058613#32 = some (.base (.ADDI .x12 .x11 3664#12)) ∧
    decodeInstruction 0xf31ff0ef#32 = some (.base (.JAL .x1 2096944#21)) ∧
    signExtend12 3664#12 = -W (8*54) ∧ addr 0x4f60 1 + signExtend21 2096944#21 = 0x4e94 ∧
    ((addr 0x4f60 1 + 4#64) &&& ~~~1#64) = addr 0x4f60 2 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem loopC_spans : ∀ i < 8, widthAt 54 10 (0+i) = 54 ∧
    dpSpan 54 10 (0+i+1) + tog 27 53 i = dpSpan 54 10 (0+i+2) ∧ dpSpan 54 10 (0+i+2) ≠ 266 := by
  decide

theorem loopC_last : widthAt 54 10 (0+8) = 54 ∧ dpSpan 54 10 (0+8+1) + tog 27 53 8 = 266 := by
  decide

def lastCCode : List (BitVec 32) :=
  [0xe5058613#32, 0x1bc00513#32, 0xf19ff0ef#32,
   0xe5858613#32, 0x1bc00513#32, 0xf0dff0ef#32]

theorem lastC_calls : ∀ i < 2, Call lastCCode 0x4f74 i 54 10 (9+i) := by
  intro i hi
  have h : i=0 ∨ i=1 := by omega
  rcases h with rfl | rfl
  · exact ⟨0xe5058613#32, 0x1bc00513#32, 0xf19ff0ef#32, 3664#12, 444#12, 2096920#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5858613#32, 0x1bc00513#32, 0xf0dff0ef#32, 3672#12, 444#12, 2096908#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem broad_length : (chunks 54 10 0 11).length = 16696 := by
  rw [size_sub]
  rfl

theorem broad_cycles : 4 + (groupCost 54 10 0 (8+1) + 2*(8+1)) + groupCost 54 10 9 2 = 69952 := by
  rfl

def handoffCode : List (BitVec 32) := [
  0x00ff3137#32, 0x97010113#32, 0xd88fc06f#32]
shrincs_block handoffBlock := symRun {} handoffCode 0x5074#64 4

/-- The fold glue at 0x4fc4 (the entry jump comes here first): `t5` = 0x8000, `t6` = 72, then
RKursatV's table generator (`FoldGen.tabCode`, PR 998, placed in dead runtime words at 0x24e0) for the odd table (43 cells a
row, modulus 7) at 0xff3c90 and the even table (54 cells, modulus 6) after it, with the descriptors read
through `sp`; then the jump to the unpacking stage at 0x5080. -/
def glueCode : List (BitVec 32) := [0x00008f37#32, 0x04800f93#32, 0x02a00613#32, 0x00700693#32, 0x00ff4537#32, 0xc9050513#32, 0xd04fd0ef#32, 0x03500613#32, 0x00600693#32, 0xcf8fd0ef#32, 0x0940006f#32]

/-- The 61 words of the old pair install: the 13 entry words of PR 996's generator, a jump to its
loop (placed in dead runtime words at 0x1f90), the fold glue, its final
word, and the tail unpacker that follows it. -/
def rankSplit : List (BitVec 32) := RankBoot.CwGen.sl 0 13 ++ (0xfd1fc06f#32 ::
  (glueCode ++ (RankBoot.CwGen.sl 84 1 ++ RankBoot.Tail.code)))

def synthCode := runtimeCode ++ prepareCode ++ seedACode ++ setACode ++ loopACode ++ lastACode ++
  resumeBCode ++ tailBCode ++ resumeCCode ++ seedCCode ++ setCCode ++ loopCCode ++ lastCCode ++
  rankSplit ++ handoffCode

theorem synth_length : synthCode.length = 134 := by rfl

structure Schedule (im : Image) : Prop where
  engine : Engine im
  prepare : CodeAt im 0x4ed0 prepareCode
  seedA : CodeAt im 0x4ef4 seedACode
  setA : CodeAt im 0x4efc setACode
  loopA : CodeAt im 0x4f04 loopACode
  lastA : CodeAt im 0x4f14 lastACode
  resumeB : CodeAt im 0x4f20 resumeBCode
  tailB : CodeAt im 0x4f28 tailBCode
  resumeC : CodeAt im 0x4f40 resumeCCode
  seedC : CodeAt im 0x4f48 seedCCode
  setC : CodeAt im 0x4f50 setCCode
  loopC : CodeAt im 0x4f60 loopCCode
  lastC : CodeAt im 0x4f74 lastCCode
  rankEntry : CodeAt im 0x4f8c (RankBoot.CwGen.sl 0 13)
  rankJump : CodeAt im 0x4fc0 [0xfd1fc06f#32]
  foldGlue : CodeAt im 0x4fc4 glueCode
  rankFin : CodeAt im 0x4ff0 (RankBoot.CwGen.sl 84 1)
  rankTail : CodeAt im 0x4ff4 RankBoot.Tail.code
  handoff : CodeAt im 0x5074 handoffCode

theorem schedule {im : Image} (hc : CodeAt im 0x4e68 synthCode) : Schedule im :=
  ⟨engine (CodeAt.sub hc 0 26 (by decide)),
   CodeAt.sub hc 26 9 (by decide),
   CodeAt.sub hc 35 2 (by decide),
   CodeAt.sub hc 37 2 (by decide),
   CodeAt.sub hc 39 4 (by decide),
   CodeAt.sub hc 43 3 (by decide),
   CodeAt.sub hc 46 2 (by decide),
   CodeAt.sub hc 48 6 (by decide),
   CodeAt.sub hc 54 2 (by decide),
   CodeAt.sub hc 56 2 (by decide),
   CodeAt.sub hc 58 4 (by decide),
   CodeAt.sub hc 62 5 (by decide),
   CodeAt.sub hc 67 6 (by decide),
   CodeAt.sub hc 73 13 (by decide),
   CodeAt.sub hc 86 1 (by decide),
   CodeAt.sub hc 87 11 (by decide),
   CodeAt.sub hc 98 1 (by decide),
   CodeAt.sub hc 99 32 (by decide),
   CodeAt.sub hc 131 3 (by decide)⟩

end ShrincsGolfCandidate.S2769.Machine.DpBoot
