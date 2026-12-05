import ShrincsGolfCandidate.Bgs4.CarryMachine.CodeAt
import ShrincsGolfCandidate.Bgs4.Machine.CarryCacheBuild
import ShrincsGolfCandidate.Bgs4.Machine.CarryCachedLayerCall

namespace ShrincsGolfCandidate.Bgs4.CarryMachine.Layouts
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4 Machine.Rv Machine.Base Machine.BuildTree
open CarryMachine.Images
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

set_option maxRecDepth 16000 in
theorem htBuildTreeLayout_sign :
    HtBuildTreeLayout signImage Machine.AutoLayout.SG_PC_ht_build_tree Machine.AutoLayout.SG_PC_run_chain
      Machine.AutoLayout.SG_PC_write_sig_node Machine.AutoLayout.SG_PC_hout_red where
  hBaseAl := by decide
  hSeg0a := CodeAt.of_take (by decide) (by decide) (by rw [List.length_take, hbtSeg0_len]; decide) rfl
  hSeg0b := CodeAt.of_take (by decide) (by decide) (by rw [List.length_drop, hbtSeg0_len]; decide) rfl
  hSeg1 := by
    rw [show Machine.AutoLayout.SG_PC_ht_build_tree + BitVec.ofNat 64 (4 * 76) = 0x22dc#64 by decide]
    exact CarryMachine.CodeAt.codeAt_chainIdxBuild_sign
  hSeg2 := CodeAt.of_take (by decide) (by decide) (by rw [hbtSeg2_len]; decide) rfl
  hSeg3 := CodeAt.of_take (by decide) (by decide) (by rw [hbtSeg3_len]; decide) rfl
  hSeg4 := CodeAt.of_take (by decide) (by decide) (by rw [hbtSeg4_len]; decide) rfl
  hSeg5 := CodeAt.of_take (by decide) (by decide) (by rw [hbtSeg5_len]; decide) rfl
  hSeg6 := CodeAt.of_take (by decide) (by decide) (by rw [hbtSeg6_len]; decide) rfl
  hSeg7 := CodeAt.of_take (by decide) (by decide) (by rw [hbtSeg7_len]; decide) rfl
  hRunChain := CarryMachine.CodeAt.codeAt_runChain_sign
  hWriteSig := CarryMachine.CodeAt.codeAt_writeSigNode_sign
  hHoutRed := CarryMachine.CodeAt.codeAt_houtRed_sign
  hCallRC1 := fun s hpc => jal_step_of_word (w := 0x9a1ff0ef#32) (off := 0x1ff9a0#21)
    (fetch_at_word (idx := 1206) rfl s (by simpa [Machine.AutoLayout.SG_PC_ht_build_tree] using hpc) (by decide))
    rfl hpc (by decide) (by decide)
  hCallWSN1 := fun s hpc => jal_step_of_word (w := 0xa5dff0ef#32) (off := 0x1ffa5c#21)
    (fetch_at_word (idx := 1214) rfl s (by simpa [Machine.AutoLayout.SG_PC_ht_build_tree] using hpc) (by decide))
    rfl hpc (by decide) (by decide)
  hCallRC2 := fun s hpc => jal_step_of_word (w := 0x959ff0ef#32) (off := 0x1ff958#21)
    (fetch_at_word (idx := 1224) rfl s (by simpa [Machine.AutoLayout.SG_PC_ht_build_tree] using hpc) (by decide))
    rfl hpc (by decide) (by decide)
  hCallRC3 := fun s hpc => jal_step_of_word (w := 0x949ff0ef#32) (off := 0x1ff948#21)
    (fetch_at_word (idx := 1228) rfl s (by simpa [Machine.AutoLayout.SG_PC_ht_build_tree] using hpc) (by decide))
    rfl hpc (by decide) (by decide)
  hCallHR1 := fun s hpc => jal_step_of_word (w := 0x929ff0ef#32) (off := 0x1ff928#21)
    (fetch_at_word (idx := 1276) rfl s (by simpa [Machine.AutoLayout.SG_PC_ht_build_tree] using hpc) (by decide))
    rfl hpc (by decide) (by decide)
  hCallWSN2 := fun s hpc => jal_step_of_word (w := 0x931ff0ef#32) (off := 0x1ff930#21)
    (fetch_at_word (idx := 1289) rfl s (by simpa [Machine.AutoLayout.SG_PC_ht_build_tree] using hpc) (by decide))
    rfl hpc (by decide) (by decide)
  hCallHR2 := fun s hpc => jal_step_of_word (w := 0xfdcff0ef#32) (off := 0x1ff7dc#21)
    (fetch_at_word (idx := 1359) rfl s (by simpa [Machine.AutoLayout.SG_PC_ht_build_tree] using hpc) (by decide))
    rfl hpc (by decide) (by decide)
  hPad := ⟨Machine.AutoLayout.SG_PC_hbt_pad_leaf,
    CodeAt.of_take (by decide) (by decide) (by rw [hbtPadCode_len]; decide) rfl,
    fun s hpc => by
      have hf : fetch signImage s = some (.base (.BGEU .x22 .x5 0x6cc#13)) := by
        rw [fetch_at_word (idx := 1146) rfl s (by simpa [Machine.AutoLayout.SG_PC_ht_build_tree] using hpc) (by decide)]; rfl
      have h := Steps.of_bgeu hf
      rwa [hpc, show Machine.AutoLayout.SG_PC_ht_build_tree + BitVec.ofNat 64 (4 * 15) + 4#64 =
          Machine.AutoLayout.SG_PC_ht_build_tree + BitVec.ofNat 64 (4 * 16) by decide,
        show Machine.AutoLayout.SG_PC_ht_build_tree + BitVec.ofNat 64 (4 * 15) + signExtend13 0x6cc#13 =
          Machine.AutoLayout.SG_PC_hbt_pad_leaf by decide] at h,
    fun s hpc => by
      have hf : fetch signImage s = some (.base (.JAL .x0 0x1ffa14#21)) := by
        rw [fetch_at_word (idx := 1621) rfl s (by simpa [Machine.AutoLayout.SG_PC_hbt_pad_leaf] using hpc) (by decide)]; rfl
      have h := Steps.of_j0 hf
      rwa [hpc, show Machine.AutoLayout.SG_PC_hbt_pad_leaf + BitVec.ofNat 64 (4 * 40) + signExtend21 0x1ffa14#21 =
          Machine.AutoLayout.SG_PC_ht_build_tree + BitVec.ofNat 64 (4 * 111) by decide] at h⟩


theorem cache : Machine.CarryCache.Layout signImage where
  codeAt := CodeAt.of_take (by decide) (by decide) (by decide) rfl
  runChain := CarryMachine.CodeAt.codeAt_runChain_sign
  writeSig := CarryMachine.CodeAt.codeAt_writeSigNode_sign
  houtRed := CarryMachine.CodeAt.codeAt_houtRed_sign

theorem cachedLayer : Machine.CarryCachedLayer.Layout signImage where
  codeAt := CodeAt.of_take (by decide) (by decide) (by decide) rfl
  runChain := CarryMachine.CodeAt.codeAt_runChain_sign
  writeSig := CarryMachine.CodeAt.codeAt_writeSigNode_sign
  houtRed := CarryMachine.CodeAt.codeAt_houtRed_sign

end ShrincsGolfCandidate.Bgs4.CarryMachine.Layouts
