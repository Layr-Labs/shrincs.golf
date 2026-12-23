-- Modified 2026-12-22 (Yukon, P6e / Cut 1: simplified `VdpSchedule` for `row2` + `vSeq` at 0x2ab0..0x2bc0; idea: public notes 43b83921, 14bfdedf)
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

def prepACode : List (BitVec 32) := [0x00010413#32, 0x00ff54b7#32, 0xa4048493#32, 0x0880006f#32]
shrincs_block prepABlock := symRun {} prepACode 0x1bd4#64 4
def prepBCode : List (BitVec 32) := [0x00fe15b7#32, 0x80058593#32, 0x00100393#32, 0x6b10006f#32]
shrincs_block prepBBlock := symRun {} prepBCode 0x1c68#64 4
def prepareCode : List (BitVec 32) := [0x0075b023#32]
shrincs_block prepareBlock := symRun {} prepareCode 0x2b24#64 3

def glueACode : List (BitVec 32) := [0x00008f37#32, 0x04800f93#32, 0x00ff4537#32, 0x7440006f#32]
def glueBCode : List (BitVec 32) := [0xc9050513#32, 0x02a00613#32, 0x00700693#32, 0x209000ef#32, 0x00450513#32,
  0x03500613#32, 0x00600693#32, 0x1f9000ef#32, 0xbb9ff06f#32]

def seedACode : List (BitVec 32) := [
  0x0074b023#32, 0x00848493#32, 0x00058a93#32, 0xea800a13#32,
  0x01600b13#32, 0x01500b93#32, 0x02a00c13#32, 0x0e800c93#32, 0x06000d6f#32]
shrincs_block seedABlock := symRun {} seedACode 0x2b28#64 10

def lastACode : List (BitVec 32) := [0x18f00513#32, 0xf61ff0ef#32]
shrincs_block lastABlock := symRun {} lastACode 0x2b4c#64 3

def tailBCode : List (BitVec 32) := [
  0x00fea5b7#32, 0x80058593#32, 0xeb000a13#32,
  0x0d200513#32, 0xf4dff0ef#32, 0x18f00513#32, 0xf45ff0ef#32]
shrincs_block tailBHead := symRun {} (tailBCode.take 5) 0x2b54#64 6
shrincs_block tailBTail := symRun {} (tailBCode.drop 5) 0x2b68#64 3

def seedCCode : List (BitVec 32) := [
  0x000a8593#32, 0x0074b023#32, 0x00848493#32, 0xe5000a13#32,
  0x01b00b13#32, 0x01b00b93#32, 0x03500c13#32, 0x10a00c93#32, 0x01800d6f#32]
shrincs_block seedCBlock := symRun {} seedCCode 0x2b70#64 10

def lastCCode : List (BitVec 32) := [
  0x1bc00513#32, 0xf19ff0ef#32, 0xe5800a13#32, 0xf11ff0ef#32, 0x01c0006f#32]
shrincs_block lastC1Block := symRun {} (lastCCode.take 2) 0x2b94#64 3
shrincs_block lastC2Block := symRun {} ((lastCCode.drop 2).take 2) 0x2b9c#64 3
shrincs_block lastCJmpBlock := symRun {} (lastCCode.drop 4) 0x2ba4#64 2

/-- At 0x1858, in `bgs_verify`'s dead words. -/
def handoffCode : List (BitVec 32) := [
  0x000010b7#32, 0x00408093#32, 0x00fa0137#32, 0x0b10006f#32]
shrincs_block handoffBlock := symRun {} handoffCode 0x1858#64 5

def handoffJCode : List (BitVec 32) := [0xf48ff06f#32]
shrincs_block handoffJBlock := symRun {} handoffJCode 0x2110#64 1

def foldExit : List (BitVec 32) := [0x7e10006f#32]
shrincs_block foldExitBlock := symRun {} foldExit 0x201c#64 2

def synthCode : List (BitVec 32) :=
  runtimeCode ++ prepareCode ++ seedACode ++ lastACode ++
  tailBCode ++ seedCCode ++ lastCCode ++ vSeqCode ++ RankBoot.vsgCode

theorem synth_length : synthCode.length = 149 := by rfl

theorem loopA_spans : ∀ i < 10, widthAt 43 11 (0 + i) = 43 ∧
    (i + 1 < 10 → dpSpan 43 11 (0 + i + 1) + tog 21 42 i = dpSpan 43 11 (0 + i + 2) ∧ dpSpan 43 11 (0 + i + 2) ≠ 232) ∧
    (i + 1 = 10 → dpSpan 43 11 (0 + i + 1) + tog 21 42 i = 232) := by decide

theorem loopC_spans : ∀ i < 9, widthAt 54 10 (0 + i) = 54 ∧
    (i + 1 < 9 → dpSpan 54 10 (0 + i + 1) + tog 27 53 i = dpSpan 54 10 (0 + i + 2) ∧ dpSpan 54 10 (0 + i + 2) ≠ 266) ∧
    (i + 1 = 9 → dpSpan 54 10 (0 + i + 1) + tog 27 53 i = 266) := by decide

private theorem size_sub (w p lo n : Nat) :
    (chunks w p lo n).length = 8 * dpStart w p (lo + n + 1) - 8 * dpStart w p (lo + 1) := by
  have h := chunks_size w p lo n; omega

theorem plain_length : (chunks 43 11 0 11).length = 12512 := by rw [size_sub]; rfl
theorem tailB_length : (chunks 43 9 9 2).length = 4872 := by rw [size_sub]; rfl
theorem broad_length : (chunks 54 10 0 11).length = 16696 := by rw [size_sub]; rfl

theorem plain_bounds : ∀ j < 11, 0xff4a48 + (chunks 43 11 0 j).length + 16 * r2Pairs 43 11 j ≤ 0xffcf70 := by
  intro j hj; rw [size_sub]; interval_cases j <;> decide
theorem tailB_bounds : ∀ j < 2, 0xff7b28 + (chunks 43 9 9 j).length + 16 * r2Pairs 43 9 (9 + j) ≤ 0xffcf70 := by
  intro j hj; rw [size_sub]; interval_cases j <;> decide
theorem broad_bounds : ∀ j < 11, 0xff8e38 + (chunks 54 10 0 j).length + 16 * r2Pairs 54 10 j ≤ 0xffcf70 := by
  intro j hj; rw [size_sub]; interval_cases j <;> decide

structure Schedule (im : Image) : Prop where
  engine : Engine im
  prepA : CodeAt im 0x1bd4 prepACode
  prepB : CodeAt im 0x1c68 prepBCode
  prepare : CodeAt im 0x2b24 prepareCode
  seedA : CodeAt im 0x2b28 seedACode
  lastA : CodeAt im 0x2b4c lastACode
  tailB : CodeAt im 0x2b54 tailBCode
  seedC : CodeAt im 0x2b70 seedCCode
  lastC : CodeAt im 0x2b94 lastCCode
  vSeq : CodeAt im 0x2ba8 vSeqCode
  ranks : CodeAt im 0x2bc0 RankBoot.vsgCode
  mid : CodeAt im 0x1efc RankBoot.Tail.vmidCode
  fin : CodeAt im 0x20f4 RankBoot.Tail.vendCode
  early : CodeAt im 0x2818 RankBoot.Tail.vearlyCode
  late : CodeAt im 0x2a78 RankBoot.Tail.vlateCode
  handoffJ : CodeAt im 0x2110 handoffJCode
  headH : CodeAt im 0x1080 RankBoot.Tail.headH
  patchA : CodeAt im 0x13d4 RankBoot.Tail.patchA
  patchB : CodeAt im 0x1448 RankBoot.Tail.patchB
  handoff : CodeAt im 0x1858 handoffCode
  glueA : CodeAt im 0x18ac glueACode
  glueB : CodeAt im 0x1ffc glueBCode

theorem schedule {im : Image} (hc : CodeAt im 0x2ab0 synthCode)
    (hga : CodeAt im 0x18ac glueACode) (hgb : CodeAt im 0x1ffc glueBCode) (hh : CodeAt im 0x1858 handoffCode)
    (hpa : CodeAt im 0x1bd4 prepACode) (hpb : CodeAt im 0x1c68 prepBCode)
    (hqh : CodeAt im 0x1080 RankBoot.Tail.headH) (hqa : CodeAt im 0x13d4 RankBoot.Tail.patchA) (hqb : CodeAt im 0x1448 RankBoot.Tail.patchB)
    (hmid : CodeAt im 0x1efc RankBoot.Tail.vmidCode) (hfin : CodeAt im 0x20f4 RankBoot.Tail.vendCode)
    (hea : CodeAt im 0x2818 RankBoot.Tail.vearlyCode) (hla : CodeAt im 0x2a78 RankBoot.Tail.vlateCode)
    (hhj : CodeAt im 0x2110 handoffJCode) : Schedule im :=
  ⟨engine (CodeAt.sub hc 0 29 (by decide)),
   hpa, hpb,
   CodeAt.sub hc 29 1 (by decide),
   CodeAt.sub hc 30 9 (by decide),
   CodeAt.sub hc 39 2 (by decide),
   CodeAt.sub hc 41 7 (by decide),
   CodeAt.sub hc 48 9 (by decide),
   CodeAt.sub hc 57 5 (by decide),
   CodeAt.sub hc 62 6 (by decide),
   CodeAt.sub hc 68 81 (by decide),
   hmid, hfin, hea, hla, hhj, hqh, hqa, hqb, hh, hga, hgb⟩

end ShrincsGolfCandidate.S2769.Machine.Vdp
