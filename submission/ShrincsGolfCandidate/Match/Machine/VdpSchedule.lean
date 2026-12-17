-- Modified 2026-12-17 (Yukon, pad chain on PR 993): the verifier code behind the path core moved down by 50 words; addresses and jump words follow.
-- Modified 2026-12-17 (Yukon, path links on PR 993): the verifier code behind the path routes moved down by 164 words; addresses and jump words follow.
-- PiHiker 2026-12-16. Share verifier chain setup just before the two walk loops.
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Batch row copies in groups of four.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
-- Modified 2026-12-16 by PiHiker. Share the verifier's two WOTS loop bodies with an x1 return link.
import ShrincsGolfCandidate.Match.Machine.RankInstall
-- Modified 2026-12-16 by PiHiker. Concrete short verifier schedule.
import ShrincsGolfCandidate.Match.Machine.VdpCalls
import ShrincsGolfCandidate.Match.Machine.FoldStream
import ShrincsGolfCandidate.Match.Machine.FoldGen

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
  0x00ff4537#32, 0xc9050513#32, 0x00fe15b7#32, 0x80058593#32, 0x00100393#32, 0x0075b023#32,
  0x00008f37#32, 0x04800f93#32, 0x02a00613#32, 0x00700693#32, 0x29c000ef#32, 0x03500613#32,
  0x00600693#32, 0x290000ef#32, 0x00052023#32, 0x00450493#32]
abbrev prepACode : List (BitVec 32) := prepareCode.take 10
abbrev prepBCode : List (BitVec 32) := (prepareCode.drop 11).take 2
abbrev prepCCode : List (BitVec 32) := prepareCode.drop 15
shrincs_block prepABlock := symRun {} prepACode 0x30cc#64 11
shrincs_block prepBBlock := symRun {} prepBCode 0x30f8#64 3
shrincs_block prepCBlock := symRun {} prepCCode 0x3108#64 2

def seedACode : List (BitVec 32) := [0x00100513#32, 0xf9dff0ef#32]
shrincs_block seedABlock := symRun {} seedACode 0x310c#64 3

def plainCode : List (BitVec 32) :=
  [0xea858613#32, 0x01600513#32, 0xf61ff0ef#32,
   0xea858613#32, 0x02b00513#32, 0xf55ff0ef#32,
   0xea858613#32, 0x04000513#32, 0xf49ff0ef#32,
   0xea858613#32, 0x05500513#32, 0xf3dff0ef#32,
   0xea858613#32, 0x06a00513#32, 0xf31ff0ef#32,
   0xea858613#32, 0x07f00513#32, 0xf25ff0ef#32,
   0xea858613#32, 0x09400513#32, 0xf19ff0ef#32,
   0xea858613#32, 0x0a900513#32, 0xf0dff0ef#32,
   0xea858613#32, 0x0be00513#32, 0xf01ff0ef#32,
   0xea858613#32, 0x0d300513#32, 0xef5ff0ef#32,
   0xea858613#32, 0x18f00513#32, 0xee9ff0ef#32]

theorem plain_calls : ∀ i < 11, Call plainCode 0x3114 i 43 11 (0+i) := by
  intro i hi
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0xea858613#32, 0x01600513#32, 0xf61ff0ef#32, 3752#12, 22#12, 2096992#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xea858613#32, 0x02b00513#32, 0xf55ff0ef#32, 3752#12, 43#12, 2096980#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xea858613#32, 0x04000513#32, 0xf49ff0ef#32, 3752#12, 64#12, 2096968#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xea858613#32, 0x05500513#32, 0xf3dff0ef#32, 3752#12, 85#12, 2096956#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xea858613#32, 0x06a00513#32, 0xf31ff0ef#32, 3752#12, 106#12, 2096944#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xea858613#32, 0x07f00513#32, 0xf25ff0ef#32, 3752#12, 127#12, 2096932#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xea858613#32, 0x09400513#32, 0xf19ff0ef#32, 3752#12, 148#12, 2096920#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xea858613#32, 0x0a900513#32, 0xf0dff0ef#32, 3752#12, 169#12, 2096908#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xea858613#32, 0x0be00513#32, 0xf01ff0ef#32, 3752#12, 190#12, 2096896#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xea858613#32, 0x0d300513#32, 0xef5ff0ef#32, 3752#12, 211#12, 2096884#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xea858613#32, 0x18f00513#32, 0xee9ff0ef#32, 3752#12, 399#12, 2096872#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem size_sub (w p lo n : Nat) :
    (chunks w p lo n).length = 8*dpStart w p (lo+n+1) - 8*dpStart w p (lo+1) := by
  have h := chunks_size w p lo n
  omega

theorem plain_length : (chunks 43 11 0 11).length = 12512 := by
  rw [size_sub]
  rfl

theorem plain_cycles : groupCost 43 11 0 11 = 22658 := by rfl

def resumeBCode : List (BitVec 32) := [0x00fea5b7#32, 0x80058593#32]
shrincs_block resumeBBlock := symRun {} resumeBCode 0x3198#64 3

def tailBCode : List (BitVec 32) :=
  [0xeb058613#32, 0x0d200513#32, 0xed5ff0ef#32,
   0xeb058613#32, 0x18f00513#32, 0xec9ff0ef#32]

theorem tailB_calls : ∀ i < 2, Call tailBCode 0x31a0 i 43 9 (9+i) := by
  intro i hi
  have h : i=0 ∨ i=1 := by omega
  rcases h with rfl | rfl
  · exact ⟨0xeb058613#32, 0x0d200513#32, 0xed5ff0ef#32, 3760#12, 210#12, 2096852#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xeb058613#32, 0x18f00513#32, 0xec9ff0ef#32, 3760#12, 399#12, 2096840#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem tailB_length : (chunks 43 9 9 2).length = 4872 := by
  rw [size_sub]
  rfl

theorem tailB_cycles : groupCost 43 9 9 2 = 7310 := by rfl

def resumeCCode : List (BitVec 32) := [0x00fe15b7#32, 0x80058593#32]
shrincs_block resumeCBlock := symRun {} resumeCCode 0x31b8#64 3

def seedCCode : List (BitVec 32) := [0x00100513#32, 0xee9ff0ef#32]
shrincs_block seedCBlock := symRun {} seedCCode 0x31c0#64 3

def broadCode : List (BitVec 32) :=
  [0xe5058613#32, 0x01b00513#32, 0xeadff0ef#32,
   0xe5058613#32, 0x03600513#32, 0xea1ff0ef#32,
   0xe5058613#32, 0x05000513#32, 0xe95ff0ef#32,
   0xe5058613#32, 0x06b00513#32, 0xe89ff0ef#32,
   0xe5058613#32, 0x08500513#32, 0xe7dff0ef#32,
   0xe5058613#32, 0x0a000513#32, 0xe71ff0ef#32,
   0xe5058613#32, 0x0ba00513#32, 0xe65ff0ef#32,
   0xe5058613#32, 0x0d500513#32, 0xe59ff0ef#32,
   0xe5058613#32, 0x0ef00513#32, 0xe4dff0ef#32,
   0xe5058613#32, 0x1bc00513#32, 0xe41ff0ef#32,
   0xe5858613#32, 0x1bc00513#32, 0xe35ff0ef#32]

theorem broad_calls : ∀ i < 11, Call broadCode 0x31c8 i 54 10 (0+i) := by
  intro i hi
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0xe5058613#32, 0x01b00513#32, 0xeadff0ef#32, 3664#12, 27#12, 2096812#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5058613#32, 0x03600513#32, 0xea1ff0ef#32, 3664#12, 54#12, 2096800#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5058613#32, 0x05000513#32, 0xe95ff0ef#32, 3664#12, 80#12, 2096788#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5058613#32, 0x06b00513#32, 0xe89ff0ef#32, 3664#12, 107#12, 2096776#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5058613#32, 0x08500513#32, 0xe7dff0ef#32, 3664#12, 133#12, 2096764#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5058613#32, 0x0a000513#32, 0xe71ff0ef#32, 3664#12, 160#12, 2096752#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5058613#32, 0x0ba00513#32, 0xe65ff0ef#32, 3664#12, 186#12, 2096740#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5058613#32, 0x0d500513#32, 0xe59ff0ef#32, 3664#12, 213#12, 2096728#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5058613#32, 0x0ef00513#32, 0xe4dff0ef#32, 3664#12, 239#12, 2096716#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5058613#32, 0x1bc00513#32, 0xe41ff0ef#32, 3664#12, 444#12, 2096704#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5858613#32, 0x1bc00513#32, 0xe35ff0ef#32, 3672#12, 444#12, 2096692#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem broad_length : (chunks 54 10 0 11).length = 16696 := by
  rw [size_sub]
  rfl

theorem broad_cycles : groupCost 54 10 0 11 = 27163 := by rfl

def handoffCode : List (BitVec 32) := [
  0x000010b7#32, 0x00408093#32, 0x00fa0137#32, 0xec5fe06f#32]
shrincs_block handoffBlock := symRun {} handoffCode 0x3340#64 5

def synthCode := runtimeCode ++ prepareCode ++ seedACode ++ plainCode ++ resumeBCode ++
  tailBCode ++ resumeCCode ++ seedCCode ++ broadCode ++ RankBoot.code ++ handoffCode ++
  Bulk.code ++ FoldGen.tabCode

theorem synth_length : synthCode.length = 251 := by rfl

structure Schedule (im : Image) : Prop where
  engine : Engine im
  prepare : CodeAt im 0x30cc prepareCode
  seedA : CodeAt im 0x310c seedACode
  plain : CodeAt im 0x3114 plainCode
  resumeB : CodeAt im 0x3198 resumeBCode
  tailB : CodeAt im 0x31a0 tailBCode
  resumeC : CodeAt im 0x31b8 resumeCCode
  seedC : CodeAt im 0x31c0 seedCCode
  broad : CodeAt im 0x31c8 broadCode
  ranks : CodeAt im 0x324c RankBoot.code
  handoff : CodeAt im 0x3340 handoffCode
  tab : CodeAt im 0x3390 FoldGen.tabCode

theorem schedule {im : Image} (hc : CodeAt im 0x3014 synthCode) : Schedule im :=
  ⟨engine (CodeAt.sub hc 0 46 (by decide)) (CodeAt.sub hc 207 16 (by decide)),
   CodeAt.sub hc 46 16 (by decide),
   CodeAt.sub hc 62 2 (by decide),
   CodeAt.sub hc 64 33 (by decide),
   CodeAt.sub hc 97 2 (by decide),
   CodeAt.sub hc 99 6 (by decide),
   CodeAt.sub hc 105 2 (by decide),
   CodeAt.sub hc 107 2 (by decide),
   CodeAt.sub hc 109 33 (by decide),
   CodeAt.sub hc 142 61 (by decide),
   CodeAt.sub hc 203 4 (by decide),
   CodeAt.sub hc 223 28 (by decide)⟩


end ShrincsGolfCandidate.S2769.Machine.Vdp
