-- Modified 2026-12-18 (Yukon, merge M9: kasimir47's verifier from PR 1035 (6439128f)): this file is kasimir47's PR 1035 version (verifier 2,256 code words + 1,296 data bytes = 10,320 bytes), on RKursatV's signer from PR 1037 (92501051).
-- Merge M9: this file imports FoldTab (the table generator, in FoldGen's namespace) instead of FoldGen.
-- Modified 2026-12-17. Relocate verifier startup by 70 words for the shorter fold of yukonautominer PR 1012.
-- Modified 2026-12-17. Adapt the bounded verifier rows from sharpbound PR 1010 to the PR 1008 rank generator and PR 998 fold generator.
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
import ShrincsGolfCandidate.Match.Machine.FoldTab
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


/-- Use the same two calls as the PR 1008 signer with a verifier-specific data base.
The second return falls through directly to the row setup. -/
def foldGlueCode : List (BitVec 32) := [
  0x00008f37#32, 0x04800f93#32, 0x02a00613#32, 0x00700693#32, 0x00ff4537#32,
  0xc9050513#32, 0x2e4000ef#32, 0x03500613#32, 0x00600693#32, 0x2d8000ef#32]

def prepareCode : List (BitVec 32) := [
  0x00ff54b7#32, 0xa4048493#32, 0x00fe15b7#32, 0x80058593#32, 0x00100393#32, 0x0075b023#32]
shrincs_block prepareBlock := symRun {} prepareCode 0x2ffc#64 6

def seedACode : List (BitVec 32) := [0x00100513#32, 0xf9dff0ef#32]
shrincs_block seedABlock := symRun {} seedACode 0x3014#64 3

def plainInitCode : List (BitVec 32) := [0x01600b13#32, 0x0e800b93#32]
shrincs_block plainInitBlock := symRun {} plainInitCode 0x301c#64 3

def plainHeadCode : List (BitVec 32) := [0xea858613#32, 0x000b0513#32, 0xf59ff0ef#32]
shrincs_block plainHeadBlock := symRun {} plainHeadCode 0x3024#64 4

def plainTailCode : List (BitVec 32) := [0x015b0b13#32, 0xff7b18e3#32]
shrincs_block plainTailBlock := symRun {} plainTailCode 0x3030#64 3

def plainLastCode : List (BitVec 32) := [0xea858613#32, 0x18f00513#32, 0xf45ff0ef#32]

def plainCode : List (BitVec 32) :=
  plainInitCode ++ plainHeadCode ++ plainTailCode ++ plainLastCode

theorem plainLast_call : Call plainLastCode 0x3038 0 43 11 10 :=
  ⟨0xea858613#32, 0x18f00513#32, 0xf45ff0ef#32, 3752#12, 399#12, 2096964#21,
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
shrincs_block resumeBBlock := symRun {} resumeBCode 0x3044#64 3

def tailBCode : List (BitVec 32) :=
  [0xeb058613#32, 0x0d200513#32, 0xf31ff0ef#32,
   0xeb058613#32, 0x18f00513#32, 0xf25ff0ef#32]

theorem tailB_calls : ∀ i < 2, Call tailBCode 0x304c i 43 9 (9+i) := by
  intro i hi
  have h : i=0 ∨ i=1 := by omega
  rcases h with rfl | rfl
  · exact ⟨0xeb058613#32, 0x0d200513#32, 0xf31ff0ef#32, 3760#12, 210#12, 2096944#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xeb058613#32, 0x18f00513#32, 0xf25ff0ef#32, 3760#12, 399#12, 2096932#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem tailB_length : (chunks 43 9 9 2).length = 4872 := by
  rw [size_sub]
  rfl

theorem tailB_cycles : groupCost 43 9 9 2 = 7311 := by rfl

def resumeCCode : List (BitVec 32) := [0x00fe15b7#32, 0x80058593#32]
shrincs_block resumeCBlock := symRun {} resumeCCode 0x3064#64 3

def seedCCode : List (BitVec 32) := [0x00100513#32, 0xf45ff0ef#32]
shrincs_block seedCBlock := symRun {} seedCCode 0x306c#64 3

def broadInitCode : List (BitVec 32) := [0x03500b13#32, 0x21200b93#32]
shrincs_block broadInitBlock := symRun {} broadInitCode 0x3074#64 3

def broadHeadCode : List (BitVec 32) :=
  [0xe5058613#32, 0x001b5513#32, 0x00150513#32, 0xefdff0ef#32]
shrincs_block broadHeadBlock := symRun {} broadHeadCode 0x307c#64 5

def broadTailCode : List (BitVec 32) := [0x035b0b13#32, 0xff7b16e3#32]
shrincs_block broadTailBlock := symRun {} broadTailCode 0x308c#64 3

def broadLastCode : List (BitVec 32) :=
  [0xe5058613#32, 0x1bc00513#32, 0xee9ff0ef#32,
   0xe5858613#32, 0x1bc00513#32, 0xeddff0ef#32]

def broadCode : List (BitVec 32) :=
  broadInitCode ++ broadHeadCode ++ broadTailCode ++ broadLastCode

theorem broadLast_calls : ∀ i < 2, Call broadLastCode 0x3094 i 54 10 (9+i) := by
  intro i hi
  have h : i=0 ∨ i=1 := by omega
  rcases h with rfl | rfl
  · exact ⟨0xe5058613#32, 0x1bc00513#32, 0xee9ff0ef#32, 3664#12, 444#12, 2096872#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5858613#32, 0x1bc00513#32, 0xeddff0ef#32, 3672#12, 444#12, 2096860#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem broad_length : (chunks 54 10 0 11).length = 16696 := by
  rw [size_sub]
  rfl

theorem broad_cycles : groupCost 54 10 0 9 + groupCost 54 10 9 2 = 27071 := by rfl

def handoffCode : List (BitVec 32) := [
  0x000010b7#32, 0x00408093#32, 0x00fa0137#32, 0xf85fe06f#32]
shrincs_block handoffBlock := symRun {} handoffCode 0x3280#64 5

def synthCode := runtimeCode ++ foldGlueCode ++ prepareCode ++ seedACode ++ plainCode ++ resumeBCode ++
  tailBCode ++ resumeCCode ++ seedCCode ++ broadCode ++ RankBoot.sgCode ++ handoffCode ++
  Bulk.code ++ FoldGen.tabCode

theorem synth_length : synthCode.length = 265 := by rfl

structure Schedule (im : Image) : Prop where
  engine : Engine im
  foldGlue : CodeAt im 0x2fd4 foldGlueCode
  prepare : CodeAt im 0x2ffc prepareCode
  seedA : CodeAt im 0x3014 seedACode
  plainInit : CodeAt im 0x301c plainInitCode
  plainHead : CodeAt im 0x3024 plainHeadCode
  plainTail : CodeAt im 0x3030 plainTailCode
  plainLast : CodeAt im 0x3038 plainLastCode
  resumeB : CodeAt im 0x3044 resumeBCode
  tailB : CodeAt im 0x304c tailBCode
  resumeC : CodeAt im 0x3064 resumeCCode
  seedC : CodeAt im 0x306c seedCCode
  broadInit : CodeAt im 0x3074 broadInitCode
  broadHead : CodeAt im 0x307c broadHeadCode
  broadTail : CodeAt im 0x308c broadTailCode
  broadLast : CodeAt im 0x3094 broadLastCode
  ranks : CodeAt im 0x30ac RankBoot.sgCode
  handoff : CodeAt im 0x3280 handoffCode
  folds : CodeAt im 0x32d0 FoldGen.tabCode

theorem schedule {im : Image} (hc : CodeAt im 0x2f1c synthCode) : Schedule im :=
  ⟨engine (CodeAt.sub hc 0 46 (by decide)) (CodeAt.sub hc 221 16 (by decide)),
   CodeAt.sub hc 46 10 (by decide),
   CodeAt.sub hc 56 6 (by decide),
   CodeAt.sub hc 62 2 (by decide),
   CodeAt.sub hc 64 2 (by decide),
   CodeAt.sub hc 66 3 (by decide),
   CodeAt.sub hc 69 2 (by decide),
   CodeAt.sub hc 71 3 (by decide),
   CodeAt.sub hc 74 2 (by decide),
   CodeAt.sub hc 76 6 (by decide),
   CodeAt.sub hc 82 2 (by decide),
   CodeAt.sub hc 84 2 (by decide),
   CodeAt.sub hc 86 2 (by decide),
   CodeAt.sub hc 88 4 (by decide),
   CodeAt.sub hc 92 2 (by decide),
   CodeAt.sub hc 94 6 (by decide),
   CodeAt.sub hc 100 117 (by decide),
   CodeAt.sub hc 217 4 (by decide),
   CodeAt.sub hc 237 28 (by decide)⟩

end ShrincsGolfCandidate.S2769.Machine.Vdp
