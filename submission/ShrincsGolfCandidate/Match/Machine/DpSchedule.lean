-- Modified 2026-12-17 (Yukon, link R4 = our P7 ported): packer emit64 helper moved into the dead hole at 0x2440; base Yukon link R3 on PiHiker PR 993 (d06764f3), itself from PiHiker PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, link R3 = our P6 ported): packer muladd helper moved into the route-code nop hole at 0x651c, idea from zereraz submission 8ff7dc82; base Yukon link R2 on PiHiker PR 993 (d06764f3), itself from PiHiker PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, link R2 = our P5 ported): two sign boot routines moved into unreachable holes; base Yukon link R1 on PiHiker PR 993 (d06764f3), itself from PiHiker PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, link R1 = our P1 ported): never-executed sign nops filled with relocated code; base PiHiker PR 993 (d06764f3), itself from PiHiker PR 984 and matejbester PR 974.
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

def prepareCode : List (BitVec 32) := [0x00010413#32, 0x00ff34b7#32, 0x97048493#32, 0x00fe15b7#32, 0x80058593#32, 0x00100393#32, 0x0075b023#32, 0x41a40513#32, 0x2440006f#32]
shrincs_block prepareBlock := symRun {} prepareCode 0x7cb8#64 10

def seedACode : List (BitVec 32) := [0x00100513#32, 0x9d0fa0ef#32]
shrincs_block seedABlock := symRun {} seedACode 0x7cdc#64 3

def plainCode : List (BitVec 32) :=
  [0xea858613#32, 0x01600513#32, 0x9a8fa0ef#32,
   0xea858613#32, 0x02b00513#32, 0x99cfa0ef#32,
   0xea858613#32, 0x04000513#32, 0x990fa0ef#32,
   0xea858613#32, 0x05500513#32, 0x984fa0ef#32,
   0xea858613#32, 0x06a00513#32, 0x978fa0ef#32,
   0xea858613#32, 0x07f00513#32, 0x96cfa0ef#32,
   0xea858613#32, 0x09400513#32, 0x960fa0ef#32,
   0xea858613#32, 0x0a900513#32, 0x954fa0ef#32,
   0xea858613#32, 0x0be00513#32, 0x948fa0ef#32,
   0xea858613#32, 0x0d300513#32, 0x93cfa0ef#32,
   0xea858613#32, 0x18f00513#32, 0x930fa0ef#32]

theorem plain_calls : ∀ i < 11, Call plainCode 0x7ce4 i 43 11 (0+i) := by
  intro i hi
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0xea858613#32, 0x01600513#32, 0x9a8fa0ef#32, 3752#12, 22#12, 2073000#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xea858613#32, 0x02b00513#32, 0x99cfa0ef#32, 3752#12, 43#12, 2072988#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xea858613#32, 0x04000513#32, 0x990fa0ef#32, 3752#12, 64#12, 2072976#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xea858613#32, 0x05500513#32, 0x984fa0ef#32, 3752#12, 85#12, 2072964#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xea858613#32, 0x06a00513#32, 0x978fa0ef#32, 3752#12, 106#12, 2072952#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xea858613#32, 0x07f00513#32, 0x96cfa0ef#32, 3752#12, 127#12, 2072940#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xea858613#32, 0x09400513#32, 0x960fa0ef#32, 3752#12, 148#12, 2072928#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xea858613#32, 0x0a900513#32, 0x954fa0ef#32, 3752#12, 169#12, 2072916#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xea858613#32, 0x0be00513#32, 0x948fa0ef#32, 3752#12, 190#12, 2072904#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xea858613#32, 0x0d300513#32, 0x93cfa0ef#32, 3752#12, 211#12, 2072892#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xea858613#32, 0x18f00513#32, 0x930fa0ef#32, 3752#12, 399#12, 2072880#21,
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
shrincs_block resumeBBlock := symRun {} resumeBCode 0x7d68#64 3

def tailBCode : List (BitVec 32) :=
  [0xeb058613#32, 0x0d200513#32, 0x91cfa0ef#32,
   0xeb058613#32, 0x18f00513#32, 0x910fa0ef#32]

theorem tailB_calls : ∀ i < 2, Call tailBCode 0x7d70 i 43 9 (9+i) := by
  intro i hi
  have h : i=0 ∨ i=1 := by omega
  rcases h with rfl | rfl
  · exact ⟨0xeb058613#32, 0x0d200513#32, 0x91cfa0ef#32, 3760#12, 210#12, 2072860#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xeb058613#32, 0x18f00513#32, 0x910fa0ef#32, 3760#12, 399#12, 2072848#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem tailB_length : (chunks 43 9 9 2).length = 4872 := by
  rw [size_sub]
  rfl

theorem tailB_cycles : groupCost 43 9 9 2 = 15010 := by rfl

def resumeCCode : List (BitVec 32) := [0x00fe15b7#32, 0x80058593#32]
shrincs_block resumeCBlock := symRun {} resumeCCode 0x7d88#64 3

def seedCCode : List (BitVec 32) := [0x00100513#32, 0x91cfa0ef#32]
shrincs_block seedCBlock := symRun {} seedCCode 0x7d90#64 3

def broadCode : List (BitVec 32) :=
  [0xe5058613#32, 0x01b00513#32, 0x8f4fa0ef#32,
   0xe5058613#32, 0x03600513#32, 0x8e8fa0ef#32,
   0xe5058613#32, 0x05000513#32, 0x8dcfa0ef#32,
   0xe5058613#32, 0x06b00513#32, 0x8d0fa0ef#32,
   0xe5058613#32, 0x08500513#32, 0x8c4fa0ef#32,
   0xe5058613#32, 0x0a000513#32, 0x8b8fa0ef#32,
   0xe5058613#32, 0x0ba00513#32, 0x8acfa0ef#32,
   0xe5058613#32, 0x0d500513#32, 0x8a0fa0ef#32,
   0xe5058613#32, 0x0ef00513#32, 0x894fa0ef#32,
   0xe5058613#32, 0x1bc00513#32, 0x888fa0ef#32,
   0xe5858613#32, 0x1bc00513#32, 0x87cfa0ef#32]

theorem broad_calls : ∀ i < 11, Call broadCode 0x7d98 i 54 10 (0+i) := by
  intro i hi
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0xe5058613#32, 0x01b00513#32, 0x8f4fa0ef#32, 3664#12, 27#12, 2072820#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5058613#32, 0x03600513#32, 0x8e8fa0ef#32, 3664#12, 54#12, 2072808#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5058613#32, 0x05000513#32, 0x8dcfa0ef#32, 3664#12, 80#12, 2072796#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5058613#32, 0x06b00513#32, 0x8d0fa0ef#32, 3664#12, 107#12, 2072784#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5058613#32, 0x08500513#32, 0x8c4fa0ef#32, 3664#12, 133#12, 2072772#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5058613#32, 0x0a000513#32, 0x8b8fa0ef#32, 3664#12, 160#12, 2072760#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5058613#32, 0x0ba00513#32, 0x8acfa0ef#32, 3664#12, 186#12, 2072748#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5058613#32, 0x0d500513#32, 0x8a0fa0ef#32, 3664#12, 213#12, 2072736#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5058613#32, 0x0ef00513#32, 0x894fa0ef#32, 3664#12, 239#12, 2072724#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5058613#32, 0x1bc00513#32, 0x888fa0ef#32, 3664#12, 444#12, 2072712#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5858613#32, 0x1bc00513#32, 0x87cfa0ef#32, 3672#12, 444#12, 2072700#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem broad_length : (chunks 54 10 0 11).length = 16696 := by
  rw [size_sub]
  rfl

theorem broad_cycles : groupCost 54 10 0 11 = 69930 := by rfl

def handoffCode : List (BitVec 32) := [
  0x00ff3137#32, 0x97010113#32, 0xe6cf906f#32]
shrincs_block handoffBlock := symRun {} handoffCode 0x7f10#64 4

def finishCode : List (BitVec 32) := [0xd9dff06f#32]
shrincs_block finishBlock := symRun {} finishCode 0x7f40#64 2

def synthCode := prepareCode ++ seedACode ++ plainCode ++ resumeBCode ++
  tailBCode ++ resumeCCode ++ seedCCode ++ broadCode ++ RankBoot.code ++ handoffCode ++
  SigWindow.bodyCode ++ finishCode

theorem synth_length : synthCode.length = 163 := by rfl

structure Schedule (im : Image) : Prop where
  engine : Engine im
  prepare : CodeAt im 0x7cb8 prepareCode
  seedA : CodeAt im 0x7cdc seedACode
  plain : CodeAt im 0x7ce4 plainCode
  resumeB : CodeAt im 0x7d68 resumeBCode
  tailB : CodeAt im 0x7d70 tailBCode
  resumeC : CodeAt im 0x7d88 resumeCCode
  seedC : CodeAt im 0x7d90 seedCCode
  broad : CodeAt im 0x7d98 broadCode
  ranks : CodeAt im 0x7e1c RankBoot.code
  handoff : CodeAt im 0x7f10 handoffCode
  stream : CodeAt im 0x7f1c SigWindow.bodyCode
  finish : CodeAt im 0x7f40 finishCode

/-- Link R2 (our P5): the shared routines are placed by the runtime, not by the boot listing. -/
theorem schedule {im : Image} (hc : CodeAt im 0x7cb8 synthCode) (eng : Engine im) :
    Schedule im :=
  ⟨eng,
   CodeAt.sub hc 0 9 (by decide),
   CodeAt.sub hc 9 2 (by decide),
   CodeAt.sub hc 11 33 (by decide),
   CodeAt.sub hc 44 2 (by decide),
   CodeAt.sub hc 46 6 (by decide),
   CodeAt.sub hc 52 2 (by decide),
   CodeAt.sub hc 54 2 (by decide),
   CodeAt.sub hc 56 33 (by decide),
   CodeAt.sub hc 89 61 (by decide),
   CodeAt.sub hc 150 3 (by decide),
   CodeAt.sub hc 153 9 (by decide),
   CodeAt.sub hc 162 1 (by decide)⟩

end ShrincsGolfCandidate.S2769.Machine.DpBoot
