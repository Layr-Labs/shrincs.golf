import ShrincsGolfCandidate.Match.Machine.RankInstall
import ShrincsGolfCandidate.Match.Machine.RankCwInstall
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
def prepareB : List (BitVec 32) := [0x00fe15b7#32, 0x80058593#32, 0x00100393#32, 0x4d80006f#32]
shrincs_block prepareBBlock := symRun {} prepareB 0x1d14#64 5
def prepareCode : List (BitVec 32) := [0x0075b023#32]
shrincs_block prepareBlock := symRun {} prepareCode 0x21f8#64 2
def seedACode : List (BitVec 32) := [0x00100513#32, 0x341000ef#32]
shrincs_block seedABlock := symRun {} seedACode 0x21fc#64 3
def setACode : List (BitVec 32) := [0x01600b13#32, 0x0e800c93#32]
shrincs_block setABlock := symRun {} setACode 0x2204#64 3
def jumpACode : List (BitVec 32) := [0x3550006f#32]
shrincs_block jumpABlock := symRun {} jumpACode 0x220c#64 2
def loopACode : List (BitVec 32) := 0xea858613#32 :: 0x000b0513#32 :: 0xf51ff0ef#32 :: stepKCode
theorem loopA_head :
    decodeInstruction 0xea858613#32 = some (.base (.ADDI .x12 .x11 3752#12)) ∧
    decodeInstruction 0x000b0513#32 = some (.base (.ADDI .x10 .x22 0#12)) ∧
    decodeInstruction 0xf51ff0ef#32 = some (.base (.JAL .x1 2096976#21)) ∧
    signExtend12 3752#12 = -W (8*43) ∧ signExtend12 0#12 = 0#64 ∧
    addr 0x2d60 2 + signExtend21 2096976#21 = 0x2cb8 ∧
    ((addr 0x2d60 2 + 4#64) &&& ~~~1#64) = addr 0x2d60 3 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem loopA_spans : ∀ i < 9, widthAt 43 11 (0+i) = 43 ∧
    dpSpan 43 11 (0+i+1) + 21 = dpSpan 43 11 (0+i+2) ∧ dpSpan 43 11 (0+i+2) ≠ 232 := by
  decide
theorem loopA_last : widthAt 43 11 (0+9) = 43 ∧ dpSpan 43 11 (0+9+1) + 21 = 232 := by
  decide
def jumpLCode : List (BitVec 32) := [0xa60ff06f#32]
shrincs_block jumpLBlock := symRun {} jumpLCode 0x2d74#64 2
def lastACode : List (BitVec 32) := [0xea858613#32, 0x18f00513#32, 0x4dd000ef#32]
theorem lastA_calls : ∀ i < 1, Call lastACode 0x1fd4 i 43 11 (10+i) := by
  intro i hi
  rw [show i = 0 by omega]
  exact ⟨0xea858613#32, 0x18f00513#32, 0x4dd000ef#32, 3752#12, 399#12, 3292#21,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem size_sub (w p lo n : Nat) :
    (chunks w p lo n).length = 8*dpStart w p (lo+n+1) - 8*dpStart w p (lo+1) := by
  have h := chunks_size w p lo n
  omega
theorem plain_length : (chunks 43 11 0 11).length = 12512 := by
  rw [size_sub]
  rfl
theorem plain_cycles : 2 + (groupCost 43 11 0 (9+1) + 2*(9+1)) + groupCost 43 11 10 1 = 26385 := by
  rfl
def resumeBCode : List (BitVec 32) := [0x00fea5b7#32, 0x80058593#32]
shrincs_block resumeBBlock := symRun {} resumeBCode 0x1fe0#64 3
def tailBCode : List (BitVec 32) :=
  [0xeb058613#32, 0x0d200513#32, 0x4c9000ef#32,
   0xeb058613#32, 0x18f00513#32, 0x4bd000ef#32]
theorem tailB_calls : ∀ i < 2, Call tailBCode 0x1fe8 i 43 9 (9+i) := by
  intro i hi
  have h : i=0 ∨ i=1 := by omega
  rcases h with rfl | rfl
  · exact ⟨0xeb058613#32, 0x0d200513#32, 0x4c9000ef#32, 3760#12, 210#12, 3272#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xeb058613#32, 0x18f00513#32, 0x4bd000ef#32, 3760#12, 399#12, 3260#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem tailB_length : (chunks 43 9 9 2).length = 4872 := by
  rw [size_sub]
  rfl
theorem tailB_cycles : groupCost 43 9 9 2 = 8891 := by rfl
def resumeCCode : List (BitVec 32) := [0x00fe15b7#32, 0x80058593#32]
def jumpBCode : List (BitVec 32) := [0x5790006f#32]
shrincs_block jumpBBlock := symRun {} jumpBCode 0x2000#64 2
shrincs_block resumeCBlock := symRun {} resumeCCode 0x2d78#64 3
def seedCCode : List (BitVec 32) := [0x00100513#32, 0xfbdff0ef#32]
shrincs_block seedCBlock := symRun {} seedCCode 0x2d80#64 3
def setCCode : List (BitVec 32) := [0x01b00b13#32, 0x01b00b93#32, 0x03500c13#32, 0x10a00c93#32]
shrincs_block setCBlock := symRun {} setCCode 0x2d88#64 5
def loopCCode : List (BitVec 32) := 0xe5058613#32 :: 0x000b0513#32 :: 0xf19ff0ef#32 :: stepCode
theorem loopC_head :
    decodeInstruction 0xe5058613#32 = some (.base (.ADDI .x12 .x11 3664#12)) ∧
    decodeInstruction 0x000b0513#32 = some (.base (.ADDI .x10 .x22 0#12)) ∧
    decodeInstruction 0xf19ff0ef#32 = some (.base (.JAL .x1 2096920#21)) ∧
    signExtend12 3664#12 = -W (8*54) ∧ signExtend12 0#12 = 0#64 ∧
    addr 0x2d98 2 + signExtend21 2096920#21 = 0x2cb8 ∧
    ((addr 0x2d98 2 + 4#64) &&& ~~~1#64) = addr 0x2d98 3 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem loopC_spans : ∀ i < 8, widthAt 54 10 (0+i) = 54 ∧
    dpSpan 54 10 (0+i+1) + tog 27 53 i = dpSpan 54 10 (0+i+2) ∧ dpSpan 54 10 (0+i+2) ≠ 266 := by
  decide
theorem loopC_last : widthAt 54 10 (0+8) = 54 ∧ dpSpan 54 10 (0+8+1) + tog 27 53 8 = 266 := by
  decide
def lastCCode : List (BitVec 32) :=
  [0xe5058613#32, 0x1bc00513#32, 0xf01ff0ef#32,
   0xe5858613#32, 0x1bc00513#32, 0xef5ff0ef#32]
theorem lastC_calls : ∀ i < 2, Call lastCCode 0x2db0 i 54 10 (9+i) := by
  intro i hi
  have h : i=0 ∨ i=1 := by omega
  rcases h with rfl | rfl
  · exact ⟨0xe5058613#32, 0x1bc00513#32, 0xf01ff0ef#32, 3664#12, 444#12, 2096896#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5858613#32, 0x1bc00513#32, 0xef5ff0ef#32, 3672#12, 444#12, 2096884#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem broad_length : (chunks 54 10 0 11).length = 16696 := by
  rw [size_sub]
  rfl
theorem broad_cycles : 4 + (groupCost 54 10 0 (8+1) + 3*(8+1)) + groupCost 54 10 9 2 = 32366 := by
  rfl
def handoffCode : List (BitVec 32) := [
  0x000010b7#32, 0x00408093#32, 0x00fa0137#32, 0x1350006f#32]
shrincs_block handoffBlock := symRun {} handoffCode 0x18d0#64 5
def handoffJump : List (BitVec 32) := [0x8a1fe06f#32]
shrincs_block handoffJumpBlock := symRun {} handoffJump 0x3030#64 2
def synthCode := runtimeCode ++ loopACode ++ jumpLCode ++
  resumeCCode ++ seedCCode ++ setCCode ++ loopCCode ++ lastCCode ++
  RankBoot.vsgCode ++ handoffJump
theorem synth_length : synthCode.length = 223 := by rfl
def holeACode := [0x0075b023#32, 0x1b640513#32] ++ prepareCode ++ seedACode ++ setACode ++ jumpACode
def holeBCode := lastACode ++ resumeBCode ++ tailBCode ++ jumpBCode
structure Schedule (im : Image) : Prop where
  engine : Engine im
  prepare : CodeAt im 0x21f8 prepareCode
  prepB : CodeAt im 0x1d14 prepareB
  seedA : CodeAt im 0x21fc seedACode
  setA : CodeAt im 0x2204 setACode
  jumpA : CodeAt im 0x220c jumpACode
  loopA : CodeAt im 0x2d60 loopACode
  jumpL : CodeAt im 0x2d74 jumpLCode
  lastA : CodeAt im 0x1fd4 lastACode
  resumeB : CodeAt im 0x1fe0 resumeBCode
  tailB : CodeAt im 0x1fe8 tailBCode
  jumpB : CodeAt im 0x2000 jumpBCode
  resumeC : CodeAt im 0x2d78 resumeCCode
  seedC : CodeAt im 0x2d80 seedCCode
  setC : CodeAt im 0x2d88 setCCode
  loopC : CodeAt im 0x2d98 loopCCode
  lastC : CodeAt im 0x2db0 lastCCode
  ranks : CodeAt im 0x2dc8 RankBoot.vsgCode
  handoffJ : CodeAt im 0x3030 handoffJump
  handoff : CodeAt im 0x18d0 handoffCode
theorem schedule {im : Image} (hc : CodeAt im 0x2cb8 synthCode)
    (hh : CodeAt im 0x18d0 handoffCode) (hB : CodeAt im 0x1d14 prepareB)
    (hx : CodeAt im 0x21f0 holeACode) (hy : CodeAt im 0x1fd4 holeBCode) : Schedule im :=
  ⟨engine (CodeAt.sub hc 0 42 (by decide)),
   CodeAt.sub hx 2 1 (by decide),
   hB,
   CodeAt.sub hx 3 2 (by decide),
   CodeAt.sub hx 5 2 (by decide),
   CodeAt.sub hx 7 1 (by decide),
   CodeAt.sub hc 42 5 (by decide),
   CodeAt.sub hc 47 1 (by decide),
   CodeAt.sub hy 0 3 (by decide),
   CodeAt.sub hy 3 2 (by decide),
   CodeAt.sub hy 5 6 (by decide),
   CodeAt.sub hy 11 1 (by decide),
   CodeAt.sub hc 48 2 (by decide),
   CodeAt.sub hc 50 2 (by decide),
   CodeAt.sub hc 52 4 (by decide),
   CodeAt.sub hc 56 6 (by decide),
   CodeAt.sub hc 62 6 (by decide),
   CodeAt.sub hc 68 154 (by decide),
   CodeAt.sub hc 222 1 (by decide),
   hh⟩
end ShrincsGolfCandidate.S2769.Machine.Vdp
