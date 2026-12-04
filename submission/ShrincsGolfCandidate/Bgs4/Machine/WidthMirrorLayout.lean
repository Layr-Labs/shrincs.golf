import ShrincsGolfCandidate.Bgs4.Machine.WidthHookMirror
import ShrincsGolfCandidate.Bgs4.Machine.BuildTree
import ShrincsGolfCandidate.Bgs4.Machine.VerTree
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthHooks
open ShrincsGolf Riscv RiscvZkvm.Rv64 Rv Base Images BuildTree
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000
private theorem jal_step_of_word {image : Image} {s : MachineState} {pc target retPc : Word}
    {w : BitVec 32} {off : BitVec 21}
    (hfetch : fetch image s = decodeInstruction w)
    (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (hpc : s.pc = pc)
    (hret : pc + 4#64 = retPc)
    (htgt : pc + signExtend21 off = target) :
    Steps image s 1 1 ((s.setReg .x1 retPc).setPC target) := by
  rw [hdec] at hfetch
  have hst := Steps.of_jal_ra hfetch
  rwa [hpc, hret, htgt] at hst

private theorem fetch_at_word {image : Image} {idx : Nat} {w : BitVec 32}
    (hget : image.code[idx]? = some w)
    (s : MachineState) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * idx))
    (hfit : 0x1000 + 4 * image.code.length < 2 ^ 64) :
    fetch image s = decodeInstruction w := by
  have hca : CodeAt image 0x1000#64 image.code := CodeAt.self image.code hfit
  have hpc' : s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * idx) := by
    rw [hpc]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  exact CodeAt.fetch_at hca idx w hget s hpc'

theorem mirrorVerTree : CodeAt verifyMirror VR_PC_ht_ver_tree VerTree.htVerTreeCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem mirrorVerChain : CodeAt verifyMirror VR_PC_run_chain runChainCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem mirrorVerRead : CodeAt verifyMirror VR_PC_read_sig_node readSigNodeCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

set_option maxRecDepth 16000 in
theorem mirrorBuildTree :
    HtBuildTreeLayout signMirror SG_PC_ht_build_tree SG_PC_run_chain SG_PC_write_sig_node where
  hBaseAl := by decide
  hSeg0 := CodeAt.of_take (by decide) (by decide) (by decide) rfl
  hSeg1 := CodeAt.of_take (by decide) (by decide) (by decide) rfl
  hSeg2 := CodeAt.of_take (by decide) (by decide) (by decide) rfl
  hSeg3 := CodeAt.of_take (by decide) (by decide) (by decide) rfl
  hSeg4 := CodeAt.of_take (by decide) (by decide) (by decide) rfl
  hSeg5 := CodeAt.of_take (by decide) (by decide) (by decide) rfl
  hRunChain := CodeAt.of_take (by decide) (by decide) (by decide) rfl
  hWriteSig := CodeAt.of_take (by decide) (by decide) (by decide) rfl
  hCallRC1 := fun s hpc => jal_step_of_word (w := 0x9fdff0ef#32) (off := 0x1ff9fc#21)
    (fetch_at_word (idx := 1005) rfl s (by simpa [SG_PC_ht_build_tree] using hpc) (by decide))
    rfl hpc (by decide) (by decide)
  hCallWSN1 := fun s hpc => jal_step_of_word (w := 0xa75ff0ef#32) (off := 0x1ffa74#21)
    (fetch_at_word (idx := 1007) rfl s (by simpa [SG_PC_ht_build_tree] using hpc) (by decide))
    rfl hpc (by decide) (by decide)
  hCallRC2 := fun s hpc => jal_step_of_word (w := 0x9d5ff0ef#32) (off := 0x1ff9d4#21)
    (fetch_at_word (idx := 1015) rfl s (by simpa [SG_PC_ht_build_tree] using hpc) (by decide))
    rfl hpc (by decide) (by decide)
  hCallRC3 := fun s hpc => jal_step_of_word (w := 0x9c5ff0ef#32) (off := 0x1ff9c4#21)
    (fetch_at_word (idx := 1019) rfl s (by simpa [SG_PC_ht_build_tree] using hpc) (by decide))
    rfl hpc (by decide) (by decide)
  hCallWSN2 := fun s hpc => jal_step_of_word (w := 0x95dff0ef#32) (off := 0x1ff95c#21)
    (fetch_at_word (idx := 1077) rfl s (by simpa [SG_PC_ht_build_tree] using hpc) (by decide))
    rfl hpc (by decide) (by decide)


#print axioms mirrorBuildTree
end ShrincsGolfCandidate.Bgs4.Machine.WidthHooks
