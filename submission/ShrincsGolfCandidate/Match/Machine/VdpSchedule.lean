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
  0x00100393#32, 0x0075b023#32, 0x1b640513#32, 0x1a0000ef#32]
shrincs_block prepareBlock := symRun {} prepareCode 0x314c#64 10

def seedACode : List (BitVec 32) := [0x00100513#32, 0xfb9ff0ef#32]
shrincs_block seedABlock := symRun {} seedACode 0x3170#64 3

def plainInitCode : List (BitVec 32) := [0x01600b13#32, 0x0e800b93#32]
shrincs_block plainInitBlock := symRun {} plainInitCode 0x3178#64 3

def plainHeadCode : List (BitVec 32) := [0xea858613#32, 0x000b0513#32, 0xf75ff0ef#32]
shrincs_block plainHeadBlock := symRun {} plainHeadCode 0x3180#64 4

def plainTailCode : List (BitVec 32) := [0x015b0b13#32, 0xff7b18e3#32]
shrincs_block plainTailBlock := symRun {} plainTailCode 0x318c#64 3

def plainLastCode : List (BitVec 32) := [0xea858613#32, 0x18f00513#32, 0xf61ff0ef#32]

def plainCode : List (BitVec 32) :=
  plainInitCode ++ plainHeadCode ++ plainTailCode ++ plainLastCode

theorem plainLast_call : Call plainLastCode 0x3194 0 43 11 10 :=
  ⟨0xea858613#32, 0x18f00513#32, 0xf61ff0ef#32, 3752#12, 399#12, 2096992#21,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem size_sub (w p lo n : Nat) :
    (chunks w p lo n).length = 8*dpStart w p (lo+n+1) - 8*dpStart w p (lo+1) := by
  have h := chunks_size w p lo n
  omega

theorem plain_length : (chunks 43 11 0 11).length = 12512 := by
  rw [size_sub]
  rfl

theorem plain_cycles : groupCost 43 11 0 11 = 22543 := by rfl

def resumeBCode : List (BitVec 32) := [0x00fea5b7#32, 0x80058593#32]
shrincs_block resumeBBlock := symRun {} resumeBCode 0x31a0#64 3

def tailBCode : List (BitVec 32) :=
  [0xeb058613#32, 0x0d200513#32, 0xf4dff0ef#32,
   0xeb058613#32, 0x18f00513#32, 0xf41ff0ef#32]

theorem tailB_calls : ∀ i < 2, Call tailBCode 0x31a8 i 43 9 (9+i) := by
  intro i hi
  have h : i=0 ∨ i=1 := by omega
  rcases h with rfl | rfl
  · exact ⟨0xeb058613#32, 0x0d200513#32, 0xf4dff0ef#32, 3760#12, 210#12, 2096972#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xeb058613#32, 0x18f00513#32, 0xf41ff0ef#32, 3760#12, 399#12, 2096960#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem tailB_length : (chunks 43 9 9 2).length = 4872 := by
  rw [size_sub]
  rfl

theorem tailB_cycles : groupCost 43 9 9 2 = 7311 := by rfl

def resumeCCode : List (BitVec 32) := [0x00fe15b7#32, 0x80058593#32]
shrincs_block resumeCBlock := symRun {} resumeCCode 0x31c0#64 3

def seedCCode : List (BitVec 32) := [0x00100513#32, 0xf61ff0ef#32]
shrincs_block seedCBlock := symRun {} seedCCode 0x31c8#64 3

def broadInitCode : List (BitVec 32) := [0x03500b13#32, 0x21200b93#32]
shrincs_block broadInitBlock := symRun {} broadInitCode 0x31d0#64 3

def broadHeadCode : List (BitVec 32) :=
  [0xe5058613#32, 0x001b5513#32, 0x00150513#32, 0xf19ff0ef#32]
shrincs_block broadHeadBlock := symRun {} broadHeadCode 0x31d8#64 5

def broadTailCode : List (BitVec 32) := [0x035b0b13#32, 0xff7b16e3#32]
shrincs_block broadTailBlock := symRun {} broadTailCode 0x31e8#64 3

def broadLastCode : List (BitVec 32) :=
  [0xe5058613#32, 0x1bc00513#32, 0xf05ff0ef#32,
   0xe5858613#32, 0x1bc00513#32, 0xef9ff0ef#32]

def broadCode : List (BitVec 32) :=
  broadInitCode ++ broadHeadCode ++ broadTailCode ++ broadLastCode

theorem broadLast_calls : ∀ i < 2, Call broadLastCode 0x31f0 i 54 10 (9+i) := by
  intro i hi
  have h : i=0 ∨ i=1 := by omega
  rcases h with rfl | rfl
  · exact ⟨0xe5058613#32, 0x1bc00513#32, 0xf05ff0ef#32, 3664#12, 444#12, 2096900#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5858613#32, 0x1bc00513#32, 0xef9ff0ef#32, 3672#12, 444#12, 2096888#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem broad_length : (chunks 54 10 0 11).length = 16696 := by
  rw [size_sub]
  rfl

theorem broad_cycles : groupCost 54 10 0 9 + groupCost 54 10 9 2 = 27071 := by rfl

def handoffCode : List (BitVec 32) := [
  0x000010b7#32, 0x00408093#32, 0x00fa0137#32, 0xf09fe06f#32]
shrincs_block handoffBlock := symRun {} handoffCode 0x32fc#64 5

def foldExit : List (BitVec 32) := [0xe45ff06f#32]
shrincs_block foldExitBlock := symRun {} foldExit 0x332c#64 2

def synthCode := runtimeCode ++ prepareCode ++ seedACode ++ plainCode ++ resumeBCode ++
  tailBCode ++ resumeCCode ++ seedCCode ++ broadCode ++ RankBoot.code ++ handoffCode ++
  FoldStream.bodyCode ++ foldExit ++ Bulk.code

theorem synth_length : synthCode.length = 183 := by rfl

structure Schedule (im : Image) : Prop where
  engine : Engine im
  prepare : CodeAt im 0x314c prepareCode
  seedA : CodeAt im 0x3170 seedACode
  plainInit : CodeAt im 0x3178 plainInitCode
  plainHead : CodeAt im 0x3180 plainHeadCode
  plainTail : CodeAt im 0x318c plainTailCode
  plainLast : CodeAt im 0x3194 plainLastCode
  resumeB : CodeAt im 0x31a0 resumeBCode
  tailB : CodeAt im 0x31a8 tailBCode
  resumeC : CodeAt im 0x31c0 resumeCCode
  seedC : CodeAt im 0x31c8 seedCCode
  broadInit : CodeAt im 0x31d0 broadInitCode
  broadHead : CodeAt im 0x31d8 broadHeadCode
  broadTail : CodeAt im 0x31e8 broadTailCode
  broadLast : CodeAt im 0x31f0 broadLastCode
  ranks : CodeAt im 0x3208 RankBoot.code
  handoff : CodeAt im 0x32fc handoffCode
  folds : CodeAt im 0x330c FoldStream.bodyCode
  exitFold : CodeAt im 0x332c foldExit

theorem schedule {im : Image} (hc : CodeAt im 0x3094 synthCode) : Schedule im :=
  ⟨engine (CodeAt.sub hc 0 46 (by decide)) (CodeAt.sub hc 167 16 (by decide)),
   CodeAt.sub hc 46 9 (by decide),
   CodeAt.sub hc 55 2 (by decide),
   CodeAt.sub hc 57 2 (by decide),
   CodeAt.sub hc 59 3 (by decide),
   CodeAt.sub hc 62 2 (by decide),
   CodeAt.sub hc 64 3 (by decide),
   CodeAt.sub hc 67 2 (by decide),
   CodeAt.sub hc 69 6 (by decide),
   CodeAt.sub hc 75 2 (by decide),
   CodeAt.sub hc 77 2 (by decide),
   CodeAt.sub hc 79 2 (by decide),
   CodeAt.sub hc 81 4 (by decide),
   CodeAt.sub hc 85 2 (by decide),
   CodeAt.sub hc 87 6 (by decide),
   CodeAt.sub hc 93 61 (by decide),
   CodeAt.sub hc 154 4 (by decide),
   CodeAt.sub hc 158 8 (by decide),
   CodeAt.sub hc 166 1 (by decide)⟩


end ShrincsGolfCandidate.S2769.Machine.Vdp
