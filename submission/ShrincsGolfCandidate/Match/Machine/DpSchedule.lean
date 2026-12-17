-- Signer boot schedule: LZ0 pre/rest + FoldGen + DP synthesizer + RankCwGen core (284 words at 0x7c64).
import ShrincsGolfCandidate.Match.Machine.RankInstall
import ShrincsGolfCandidate.Match.Machine.DpCalls
import ShrincsGolfCandidate.Match.Machine.FoldGen
import ShrincsGolfCandidate.Match.Machine.Lz0Data

/-! # The three table calls, LZ0/FoldGen/CwGen helpers, and their concrete PC layout -/

namespace ShrincsGolfCandidate.S2769.Machine.DpBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp

set_option maxRecDepth 8000
set_option maxHeartbeats 1400000

def seedACode : List (BitVec 32) := [0x00100513#32, 0xfddff0ef#32]
shrincs_block seedABlock := symRun {} seedACode 0x7ccc#64 3

def plainCode : List (BitVec 32) :=
  [0xea858613#32, 0x01600513#32, 0xfb5ff0ef#32,
   0xea858613#32, 0x02b00513#32, 0xfa9ff0ef#32,
   0xea858613#32, 0x04000513#32, 0xf9dff0ef#32,
   0xea858613#32, 0x05500513#32, 0xf91ff0ef#32,
   0xea858613#32, 0x06a00513#32, 0xf85ff0ef#32,
   0xea858613#32, 0x07f00513#32, 0xf79ff0ef#32,
   0xea858613#32, 0x09400513#32, 0xf6dff0ef#32,
   0xea858613#32, 0x0a900513#32, 0xf61ff0ef#32,
   0xea858613#32, 0x0be00513#32, 0xf55ff0ef#32,
   0xea858613#32, 0x0d300513#32, 0xf49ff0ef#32,
   0xea858613#32, 0x18f00513#32, 0xf3dff0ef#32]

theorem plain_calls : ∀ i < 11, Call plainCode 0x7cd4 i 43 11 (0+i) := by
  intro i hi
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0xea858613#32, 0x01600513#32, 0xfb5ff0ef#32, 3752#12, 22#12, 2097076#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xea858613#32, 0x02b00513#32, 0xfa9ff0ef#32, 3752#12, 43#12, 2097064#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xea858613#32, 0x04000513#32, 0xf9dff0ef#32, 3752#12, 64#12, 2097052#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xea858613#32, 0x05500513#32, 0xf91ff0ef#32, 3752#12, 85#12, 2097040#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xea858613#32, 0x06a00513#32, 0xf85ff0ef#32, 3752#12, 106#12, 2097028#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xea858613#32, 0x07f00513#32, 0xf79ff0ef#32, 3752#12, 127#12, 2097016#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xea858613#32, 0x09400513#32, 0xf6dff0ef#32, 3752#12, 148#12, 2097004#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xea858613#32, 0x0a900513#32, 0xf61ff0ef#32, 3752#12, 169#12, 2096992#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xea858613#32, 0x0be00513#32, 0xf55ff0ef#32, 3752#12, 190#12, 2096980#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xea858613#32, 0x0d300513#32, 0xf49ff0ef#32, 3752#12, 211#12, 2096968#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xea858613#32, 0x18f00513#32, 0xf3dff0ef#32, 3752#12, 399#12, 2096956#21,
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
shrincs_block resumeBBlock := symRun {} resumeBCode 0x7d58#64 3

def tailBCode : List (BitVec 32) :=
  [0xeb058613#32, 0x0d200513#32, 0xf29ff0ef#32,
   0xeb058613#32, 0x18f00513#32, 0xf1dff0ef#32]

theorem tailB_calls : ∀ i < 2, Call tailBCode 0x7d60 i 43 9 (9+i) := by
  intro i hi
  have h : i=0 ∨ i=1 := by omega
  rcases h with rfl | rfl
  · exact ⟨0xeb058613#32, 0x0d200513#32, 0xf29ff0ef#32, 3760#12, 210#12, 2096936#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xeb058613#32, 0x18f00513#32, 0xf1dff0ef#32, 3760#12, 399#12, 2096924#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem tailB_length : (chunks 43 9 9 2).length = 4872 := by
  rw [size_sub]
  rfl

theorem tailB_cycles : groupCost 43 9 9 2 = 15010 := by rfl

def resumeCCode : List (BitVec 32) := [0x00fe15b7#32, 0x80058593#32]
shrincs_block resumeCBlock := symRun {} resumeCCode 0x7d78#64 3

def seedCCode : List (BitVec 32) := [0x00100513#32, 0xf29ff0ef#32]
shrincs_block seedCBlock := symRun {} seedCCode 0x7d80#64 3

def broadCode : List (BitVec 32) :=
  [0xe5058613#32, 0x01b00513#32, 0xf01ff0ef#32,
   0xe5058613#32, 0x03600513#32, 0xef5ff0ef#32,
   0xe5058613#32, 0x05000513#32, 0xee9ff0ef#32,
   0xe5058613#32, 0x06b00513#32, 0xeddff0ef#32,
   0xe5058613#32, 0x08500513#32, 0xed1ff0ef#32,
   0xe5058613#32, 0x0a000513#32, 0xec5ff0ef#32,
   0xe5058613#32, 0x0ba00513#32, 0xeb9ff0ef#32,
   0xe5058613#32, 0x0d500513#32, 0xeadff0ef#32,
   0xe5058613#32, 0x0ef00513#32, 0xea1ff0ef#32,
   0xe5058613#32, 0x1bc00513#32, 0xe95ff0ef#32,
   0xe5858613#32, 0x1bc00513#32, 0xe89ff0ef#32]

theorem broad_calls : ∀ i < 11, Call broadCode 0x7d88 i 54 10 (0+i) := by
  intro i hi
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0xe5058613#32, 0x01b00513#32, 0xf01ff0ef#32, 3664#12, 27#12, 2096896#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5058613#32, 0x03600513#32, 0xef5ff0ef#32, 3664#12, 54#12, 2096884#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5058613#32, 0x05000513#32, 0xee9ff0ef#32, 3664#12, 80#12, 2096872#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5058613#32, 0x06b00513#32, 0xeddff0ef#32, 3664#12, 107#12, 2096860#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5058613#32, 0x08500513#32, 0xed1ff0ef#32, 3664#12, 133#12, 2096848#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5058613#32, 0x0a000513#32, 0xec5ff0ef#32, 3664#12, 160#12, 2096836#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5058613#32, 0x0ba00513#32, 0xeb9ff0ef#32, 3664#12, 186#12, 2096824#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5058613#32, 0x0d500513#32, 0xeadff0ef#32, 3664#12, 213#12, 2096812#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5058613#32, 0x0ef00513#32, 0xea1ff0ef#32, 3664#12, 239#12, 2096800#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5058613#32, 0x1bc00513#32, 0xe95ff0ef#32, 3664#12, 444#12, 2096788#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5858613#32, 0x1bc00513#32, 0xe89ff0ef#32, 3672#12, 444#12, 2096776#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem broad_length : (chunks 54 10 0 11).length = 16696 := by
  rw [size_sub]
  rfl

theorem broad_cycles : groupCost 54 10 0 11 = 69930 := by rfl

def rankHeadCode : List (BitVec 32) := [0x01000437#32, 0xcd040413#32]
shrincs_block rankHeadBlock := symRun {} rankHeadCode 0x7e0c#64 3

def restCallCode : List (BitVec 32) := [0x00640513#32, 0x00048593#32, 0x01000637#32, 0x06c000ef#32]
shrincs_block restCallBlock := symRun {} restCallCode 0x7f60#64 5

def handoffCode : List (BitVec 32) := [0x00ff3137#32, 0x97010113#32, 0xacdff06f#32]
shrincs_block handoffBlock := symRun {} handoffCode 0x7f70#64 4

def prepCode : List (BitVec 32) := [
  0x00010513#32, 0x00ff35b7#32, 0x97058593#32, 0x00ff4637#32, 0xc9060613#32, 0x048000ef#32,
  0x00750113#32, 0x00058513#32, 0x00008f37#32, 0x04800f93#32, 0x02a00613#32, 0x00700693#32, 0x0b8000ef#32,
  0x03500613#32, 0x00600693#32, 0x0ac000ef#32,
  0x00052023#32, 0x00450493#32, 0x00fe15b7#32, 0x80058593#32, 0x00100393#32, 0x0075b023#32, 0xcf9ff06f#32]

def lz0Sub : List (BitVec 32) := Lz0.code ++ [0x00008067#32]

def synthCode := runtimeCode ++ seedACode ++ plainCode ++ resumeBCode ++
  tailBCode ++ resumeCCode ++ seedCCode ++ broadCode ++ rankHeadCode ++
  RankBoot.CwGen.coreCode ++ restCallCode ++ handoffCode ++ prepCode ++
  lz0Sub ++ FoldGen.tabCode

theorem synth_length : synthCode.length = 284 := by rfl

structure Schedule (im : Image) : Prop where
  engine : Engine im
  seedA : CodeAt im 0x7ccc seedACode
  plain : CodeAt im 0x7cd4 plainCode
  resumeB : CodeAt im 0x7d58 resumeBCode
  tailB : CodeAt im 0x7d60 tailBCode
  resumeC : CodeAt im 0x7d78 resumeCCode
  seedC : CodeAt im 0x7d80 seedCCode
  broad : CodeAt im 0x7d88 broadCode
  rankHead : CodeAt im 0x7e0c rankHeadCode
  rankCore : CodeAt im 0x7e14 RankBoot.CwGen.coreCode
  restCall : CodeAt im 0x7f60 restCallCode
  handoff : CodeAt im 0x7f70 handoffCode
  prep : CodeAt im 0x7f7c prepCode
  lz0 : CodeAt im 0x7fd8 lz0Sub
  tab : CodeAt im 0x8064 FoldGen.tabCode

theorem schedule {im : Image} (hc : CodeAt im 0x7c64 synthCode) : Schedule im :=
  ⟨engine (CodeAt.sub hc 0 26 (by decide)),
   CodeAt.sub hc 26 2 (by decide),
   CodeAt.sub hc 28 33 (by decide),
   CodeAt.sub hc 61 2 (by decide),
   CodeAt.sub hc 63 6 (by decide),
   CodeAt.sub hc 69 2 (by decide),
   CodeAt.sub hc 71 2 (by decide),
   CodeAt.sub hc 73 33 (by decide),
   CodeAt.sub hc 106 2 (by decide),
   CodeAt.sub hc 108 83 (by decide),
   CodeAt.sub hc 191 4 (by decide),
   CodeAt.sub hc 195 3 (by decide),
   CodeAt.sub hc 198 23 (by decide),
   CodeAt.sub hc 221 35 (by decide),
   CodeAt.sub hc 256 28 (by decide)⟩

end ShrincsGolfCandidate.S2769.Machine.DpBoot
