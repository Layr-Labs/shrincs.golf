import ShrincsGolfCandidate.Match.Machine.FoldRun
import ShrincsGolfCandidate.Match.Machine.DpInstall
import ShrincsGolfCandidate.Match.Machine.LzSg
import ShrincsGolfCandidate.Match.Machine.FoldGen
import ShrincsGolfCandidate.Match.Machine.BootPack
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine.DpBoot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
def entry := BootPack.signBootEntry
def rear := 0x1f80206f#32
abbrev s2Slot : List (BitVec 32) := BootPack.s2SlotCode
theorem s2Slot_length : s2Slot.length = 143 := BootPack.s2SlotCode_len
def embedded := s2Slot ++ (Lz.SgC.lzLoopCode ++ LzSg.retCode)
theorem embedded_length : embedded.length = 168 := by
  rw [embedded, List.length_append, s2Slot_length]; rfl
abbrev setupSteps := NttBoot.bootSteps + synthSteps + LzSg.stageSteps + 12169
abbrev setupCycles := NttBoot.bootCycles + synthSteps + LzSg.stageSteps + 17299
def layerParams : List (BitVec 32) :=
  [0x00000437#32, 0x09955137#32, 0x09a00993#32, 0x2f40206f#32, 0x00001437#32, 0x139da137#32, 0x13b00993#32, 0x2e40206f#32,
  0x00002437#32, 0x08c55137#32, 0x08d00993#32, 0x2d40206f#32, 0x00003437#32, 0x0a4c9137#32, 0x0a600993#32, 0x2c40206f#32]
theorem layerParams_len : layerParams.length = 16 := rfl
end ShrincsGolfCandidate.S2769.Machine.DpBoot
