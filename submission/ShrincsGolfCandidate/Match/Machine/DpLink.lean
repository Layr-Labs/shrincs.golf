-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 signer): the rank part is PR 996's (`RankBoot.sgCompact` at 0xfffb20); the install runs the entry words of the generator in place, its loop appended at 0x7810 and the tail unpacker (`sg_install_split`, 24,369 steps for 22,699): synthSteps 172,428 -> 174,098.
-- Modified 2026-12-16. Move the transform driver into the space recovered by sharing the conversion loop.
-- Modified 2026-12-16. Adapt prasincs PR 992 P2/P4 counted signer rows to the two-pass startup from PR 991. Keep the scan and row helpers in the boot region.
-- Modified 2026-12-16 (Yukon, two unpack passes): restore starts after the two unpack passes, from the table words at 0xff2970 and the rank stream at 0xfff520.
import ShrincsGolfCandidate.Match.Machine.FoldRun
import ShrincsGolfCandidate.Match.Machine.DpJoin
import ShrincsGolfCandidate.Match.Machine.RankCwInstall
import ShrincsGolfCandidate.Match.Machine.LzSg
import ShrincsGolfCandidate.Match.Machine.FoldGen
import ShrincsGolfCandidate.Match.Machine.BootPack

section
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine.DpBoot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
variable {im : Image} {s t : MachineState} {pre : List Byte}
abbrev synthSteps := 174098
theorem restore (h : Schedule im) (hp : s.pc = 0x51b8)
    (empty : Blank s) (pre0 : DataAt SigWindow.dst 0xff2970 s)
    (end0 : DataAt RankBoot.sgCompact 0xfffb20 s) (size : pre.length = 4896)
    (hloop : CodeAt im 0x7810 (RankBoot.CwGen.sl 13 71)) (hback : CodeAt im 0x792c [0x9adfd06f#32])
    (full : pre ++ FoldStream.dst = SigWindow.dst) :
    ∃ t, Steps im s synthSteps synthSteps t ∧ t.pc = 0x1604 ∧
      t.getReg .x2 = W 0xff2970 ∧ t.getMem (W (0xfe05f0+74616)) = 0#64 ∧
      DataAt (pre ++ FoldStream.dst ++ tables ++ fixedTail) 0xff2970 t ∧
      MemEqOutside [(0xfe05f0,0x1000000)] s t := by
  have len : (pre ++ FoldStream.dst).length = 8400 := by
    rw [List.length_append,size,FoldStream.dst_len]
  obtain ⟨u,su,up,ur,ud,uz,pad,pref,um⟩ := copy_prefix h hp empty pre0
  rw [← full] at pref
  obtain ⟨v,uv,vp,vd,vm⟩ := tables_run h up ur ud uz pad
  have together : MemEqOutside [(0xfe05f0,0xffcf70)] s v := by
    intro x hx
    simp at hx
    exact (vm x (by simp [scratch];omega)).trans (um x (by simp [scratch];omega))
  have padOk : v.getMem (W (0xfe05f0+74616)) = 0#64 := by
    refine (vm _ ?_).trans ((um _ ?_).trans (empty _ (by decide) (by decide))) <;>
      simp [scratch,W]
  have d := vm.keep pref (by decide) (by rw [len]) (by decide)
  have r := joinData d vd (by rw [len]) (by rw [len])
  have packed : DataAt RankBoot.sgCompact 0xfffb20 v := by
    apply keep_data end0 _ (by rw [RankBoot.sgCompact_len];decide)
    intro x hx _
    exact together x (by simp;omega)
  obtain ⟨w,vw,wp,fin,wf⟩ := RankBoot.sg_install_split h.rankEntry h.rankJump hloop hback h.rankFin h.rankTail vp packed
  have wt := symRun_sound handoffBlock h.handoff w wp trivial
  have saved : DataAt (pre ++ FoldStream.dst ++ tables) 0xff2970 w := by
    apply keep_data r _ (by rw [List.length_append,len,table_bytes];decide)
    intro x _ hi
    rw [List.length_append,len,table_bytes] at hi
    exact wf x (by simp;omega)
  have frame : MemEqOutside [(0xfe05f0,0x1000000)] s w := by
    intro x hx
    simp at hx
    exact (wf x (by simp;omega)).trans (together x (by simp;omega))
  have a := joinData saved fin (by rw [List.length_append,len,table_bytes])
    (by rw [List.length_append,len,table_bytes])
  exact ⟨_,((su.trans uv).trans vw).trans wt,rfl,rfl,(wf _ (by simp [W])).trans padOk,a,frame⟩
end ShrincsGolfCandidate.S2769.Machine.DpBoot
end

set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine.DpBoot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
def entry := BootPack.signBootEntry
def rear := 0xcf1ff06f#32
abbrev s2Slot : List (BitVec 32) := BootPack.s2SlotCode
theorem s2Slot_length : s2Slot.length = 137 := BootPack.s2SlotCode_len
def embedded := s2Slot
theorem embedded_length : embedded.length = 137 := s2Slot_length
abbrev setupSteps := NttBoot.bootSteps + synthSteps + LzSg.stageSteps + 12169
abbrev setupCycles := NttBoot.bootCycles + synthSteps + LzSg.stageSteps + 17299
def layerParams : List (BitVec 32) :=
  [0x00000437#32, 0x09955137#32, 0x09a00993#32, 0x2f40206f#32, 0x00001437#32, 0x139da137#32, 0x13b00993#32, 0x2e40206f#32,
  0x00002437#32, 0x08c55137#32, 0x08d00993#32, 0x2d40206f#32, 0x00003437#32, 0x0a4c9137#32, 0x0a600993#32, 0x2c40206f#32]
theorem layerParams_len : layerParams.length = 16 := rfl
end ShrincsGolfCandidate.S2769.Machine.DpBoot
