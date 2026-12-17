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
import ShrincsGolfCandidate.Match.Machine.RankInstall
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

/-- The six words at 0x7884: the table cursor after the 1050 unpacked words and the constant
scratch row. -/
def contCode : List (BitVec 32) := [0x00ff54b7#32, 0xa4048493#32, 0x00fe15b7#32, 0x80058593#32, 0x00100393#32, 0x0075b023#32]
/-- The nine words at 0x7878: the three start words of the two unpack passes (`LzSg.startCode`),
then `contCode`. -/
def prepareCode : List (BitVec 32) := [0x02810513#32, 0xcf1f916f#32, 0xf29f916f#32] ++ contCode
shrincs_block prepareBlock := symRun {} contCode 0x7884#64 6

def seedACode : List (BitVec 32) := [0x00100513#32, 0xfb9ff0ef#32]
shrincs_block seedABlock := symRun {} seedACode 0x789c#64 3

def plainCode : List (BitVec 32) :=
  [0xea858613#32, 0x01600513#32, 0xf91ff0ef#32,
   0xea858613#32, 0x02b00513#32, 0xf85ff0ef#32,
   0xea858613#32, 0x04000513#32, 0xf79ff0ef#32,
   0xea858613#32, 0x05500513#32, 0xf6dff0ef#32,
   0xea858613#32, 0x06a00513#32, 0xf61ff0ef#32,
   0xea858613#32, 0x07f00513#32, 0xf55ff0ef#32,
   0xea858613#32, 0x09400513#32, 0xf49ff0ef#32,
   0xea858613#32, 0x0a900513#32, 0xf3dff0ef#32,
   0xea858613#32, 0x0be00513#32, 0xf31ff0ef#32,
   0xea858613#32, 0x0d300513#32, 0xf25ff0ef#32,
   0xea858613#32, 0x18f00513#32, 0xf19ff0ef#32]

theorem plain_calls : ∀ i < 11, Call plainCode 0x78a4 i 43 11 (0+i) := by
  intro i hi
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0xea858613#32, 0x01600513#32, 0xf91ff0ef#32, 3752#12, 22#12, 2097040#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xea858613#32, 0x02b00513#32, 0xf85ff0ef#32, 3752#12, 43#12, 2097028#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xea858613#32, 0x04000513#32, 0xf79ff0ef#32, 3752#12, 64#12, 2097016#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xea858613#32, 0x05500513#32, 0xf6dff0ef#32, 3752#12, 85#12, 2097004#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xea858613#32, 0x06a00513#32, 0xf61ff0ef#32, 3752#12, 106#12, 2096992#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xea858613#32, 0x07f00513#32, 0xf55ff0ef#32, 3752#12, 127#12, 2096980#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xea858613#32, 0x09400513#32, 0xf49ff0ef#32, 3752#12, 148#12, 2096968#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xea858613#32, 0x0a900513#32, 0xf3dff0ef#32, 3752#12, 169#12, 2096956#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xea858613#32, 0x0be00513#32, 0xf31ff0ef#32, 3752#12, 190#12, 2096944#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xea858613#32, 0x0d300513#32, 0xf25ff0ef#32, 3752#12, 211#12, 2096932#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xea858613#32, 0x18f00513#32, 0xf19ff0ef#32, 3752#12, 399#12, 2096920#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem size_sub (w p lo n : Nat) :
    (chunks w p lo n).length = 8*dpStart w p (lo+n+1) - 8*dpStart w p (lo+1) := by
  have h := chunks_size w p lo n
  omega

theorem plain_length : (chunks 43 11 0 11).length = 12512 := by
  rw [size_sub]
  rfl

theorem plain_cycles : groupCost 43 11 0 11 = 64700 := by rfl

def resumeBCode : List (BitVec 32) := [0x00fea5b7#32, 0x80058593#32]
shrincs_block resumeBBlock := symRun {} resumeBCode 0x7928#64 3

def tailBCode : List (BitVec 32) :=
  [0xeb058613#32, 0x0d200513#32, 0xf05ff0ef#32,
   0xeb058613#32, 0x18f00513#32, 0xef9ff0ef#32]

theorem tailB_calls : ∀ i < 2, Call tailBCode 0x7930 i 43 9 (9+i) := by
  intro i hi
  have h : i=0 ∨ i=1 := by omega
  rcases h with rfl | rfl
  · exact ⟨0xeb058613#32, 0x0d200513#32, 0xf05ff0ef#32, 3760#12, 210#12, 2096900#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xeb058613#32, 0x18f00513#32, 0xef9ff0ef#32, 3760#12, 399#12, 2096888#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem tailB_length : (chunks 43 9 9 2).length = 4872 := by
  rw [size_sub]
  rfl

theorem tailB_cycles : groupCost 43 9 9 2 = 15010 := by rfl

def resumeCCode : List (BitVec 32) := [0x00fe15b7#32, 0x80058593#32]
shrincs_block resumeCBlock := symRun {} resumeCCode 0x7948#64 3

def seedCCode : List (BitVec 32) := [0x00100513#32, 0xf05ff0ef#32]
shrincs_block seedCBlock := symRun {} seedCCode 0x7950#64 3

def broadCode : List (BitVec 32) :=
  [0xe5058613#32, 0x01b00513#32, 0xeddff0ef#32,
   0xe5058613#32, 0x03600513#32, 0xed1ff0ef#32,
   0xe5058613#32, 0x05000513#32, 0xec5ff0ef#32,
   0xe5058613#32, 0x06b00513#32, 0xeb9ff0ef#32,
   0xe5058613#32, 0x08500513#32, 0xeadff0ef#32,
   0xe5058613#32, 0x0a000513#32, 0xea1ff0ef#32,
   0xe5058613#32, 0x0ba00513#32, 0xe95ff0ef#32,
   0xe5058613#32, 0x0d500513#32, 0xe89ff0ef#32,
   0xe5058613#32, 0x0ef00513#32, 0xe7dff0ef#32,
   0xe5058613#32, 0x1bc00513#32, 0xe71ff0ef#32,
   0xe5858613#32, 0x1bc00513#32, 0xe65ff0ef#32]

theorem broad_calls : ∀ i < 11, Call broadCode 0x7958 i 54 10 (0+i) := by
  intro i hi
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0xe5058613#32, 0x01b00513#32, 0xeddff0ef#32, 3664#12, 27#12, 2096860#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5058613#32, 0x03600513#32, 0xed1ff0ef#32, 3664#12, 54#12, 2096848#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5058613#32, 0x05000513#32, 0xec5ff0ef#32, 3664#12, 80#12, 2096836#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5058613#32, 0x06b00513#32, 0xeb9ff0ef#32, 3664#12, 107#12, 2096824#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5058613#32, 0x08500513#32, 0xeadff0ef#32, 3664#12, 133#12, 2096812#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5058613#32, 0x0a000513#32, 0xea1ff0ef#32, 3664#12, 160#12, 2096800#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5058613#32, 0x0ba00513#32, 0xe95ff0ef#32, 3664#12, 186#12, 2096788#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5058613#32, 0x0d500513#32, 0xe89ff0ef#32, 3664#12, 213#12, 2096776#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5058613#32, 0x0ef00513#32, 0xe7dff0ef#32, 3664#12, 239#12, 2096764#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5058613#32, 0x1bc00513#32, 0xe71ff0ef#32, 3664#12, 444#12, 2096752#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5858613#32, 0x1bc00513#32, 0xe65ff0ef#32, 3672#12, 444#12, 2096740#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem broad_length : (chunks 54 10 0 11).length = 16696 := by
  rw [size_sub]
  rfl

theorem broad_cycles : groupCost 54 10 0 11 = 69930 := by rfl

/-- Glue at 0x79dc: generate RO_FOLD_ODD at 0xff3c90 and RO_FOLD_EVEN at 0xff42a0
using `FoldGen.tabCode` at 0x7b10, plus the final zero pad cell at 0xff4a3c. -/
def foldPre1Code : List (BitVec 32) := [
  0x00fff137#32, 0x14010113#32, 0x00ff4537#32, 0xc9050513#32,
  0x00008f37#32, 0x04800f93#32, 0x02a00613#32, 0x00700693#32]
def foldPre2Code : List (BitVec 32) := [0x03500613#32, 0x00600693#32]
def foldGlueCode : List (BitVec 32) :=
  foldPre1Code ++ [0x114000ef#32] ++ foldPre2Code ++ [0x108000ef#32, 0x00052023#32]
shrincs_block foldPre1Block := symRun {} foldPre1Code 0x79dc#64 8
shrincs_block foldPre2Block := symRun {} foldPre2Code 0x7a00#64 2

/-- The 28-word position-independent fold table generator (`FoldGen.tabCode`), placed at 0x7b10. -/
def foldTabCode : List (BitVec 32) := [
  0x00900713#32, 0x00015283#32, 0x00210113#32, 0x00052023#32, 0x00450513#32, 0x00003337#32, 0x5c030313#32, 0x00060393#32,
  0x00000e13#32, 0x02de7e33#32, 0x001e0e13#32, 0x00f2fe93#32, 0x01de0e33#32, 0x00fe7e13#32, 0x0042d293#32, 0x01cf1eb3#32,
  0x01d36333#32, 0x03fe0eb3#32, 0x006e8eb3#32, 0x01d52023#32, 0x00450513#32, 0xfff38393#32, 0xfc0396e3#32, 0xfff70713#32,
  0xfa0712e3#32, 0x00052023#32, 0x00450513#32, 0x00008067#32]

def handoffCode : List (BitVec 32) := [
  0x00ff3137#32, 0x97010113#32, 0xa79f906f#32]
shrincs_block handoffBlock := symRun {} handoffCode 0x7b04#64 4

def synthCode := runtimeCode ++ prepareCode ++ seedACode ++ plainCode ++ resumeBCode ++
  tailBCode ++ resumeCCode ++ seedCCode ++ broadCode ++ foldGlueCode ++ RankBoot.code ++
  handoffCode ++ foldTabCode

theorem synth_length : synthCode.length = 220 := by rfl

structure Schedule (im : Image) : Prop where
  engine : Engine im
  prepare : CodeAt im 0x7878 prepareCode
  seedA : CodeAt im 0x789c seedACode
  plain : CodeAt im 0x78a4 plainCode
  resumeB : CodeAt im 0x7928 resumeBCode
  tailB : CodeAt im 0x7930 tailBCode
  resumeC : CodeAt im 0x7948 resumeCCode
  seedC : CodeAt im 0x7950 seedCCode
  broad : CodeAt im 0x7958 broadCode
  foldGlue : CodeAt im 0x79dc foldGlueCode
  ranks : CodeAt im 0x7a10 RankBoot.code
  handoff : CodeAt im 0x7b04 handoffCode
  foldTab : CodeAt im 0x7b10 foldTabCode

theorem schedule {im : Image} (hc : CodeAt im 0x7810 synthCode) : Schedule im :=
  ⟨engine (CodeAt.sub hc 0 26 (by decide)),
   CodeAt.sub hc 26 9 (by decide),
   CodeAt.sub hc 35 2 (by decide),
   CodeAt.sub hc 37 33 (by decide),
   CodeAt.sub hc 70 2 (by decide),
   CodeAt.sub hc 72 6 (by decide),
   CodeAt.sub hc 78 2 (by decide),
   CodeAt.sub hc 80 2 (by decide),
   CodeAt.sub hc 82 33 (by decide),
   CodeAt.sub hc 115 13 (by decide),
   CodeAt.sub hc 128 61 (by decide),
   CodeAt.sub hc 189 3 (by decide),
   CodeAt.sub hc 192 28 (by decide)⟩

end ShrincsGolfCandidate.S2769.Machine.DpBoot
