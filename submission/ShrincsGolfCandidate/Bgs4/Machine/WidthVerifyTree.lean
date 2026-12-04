import ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyTreeTypes
import ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyTreeQuery
import ShrincsGolfCandidate.Bgs4.Machine.WidthLiftTree
import ShrincsGolfCandidate.Bgs4.Machine.WidthMirrorVerify
import ShrincsGolfCandidate.Bgs4.Machine.WidthMirrorLayout
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Wire Scheme Rv Base Images VerTree WidthHooks
local instance : WidthLiftTree.Layout verifyMirror := ⟨mirrorVerTree,mirrorVerRead,mirrorVerChain⟩
local instance : WidthLift.Gate verifyMirror (VR_PC_run_chain+92#64) := verifyGate_1b3c
local instance : WidthLift.Gate verifyMirror (VR_PC_ht_ver_tree+248#64) := verifyGate_1c8c
local instance : WidthLift.Gate verifyMirror (VR_PC_ht_ver_tree+448#64) := verifyGate_1d54
theorem subtree : Subtree := by
  intro l tree height leaf sigNodeIdx vf chains auth hl hh1 hh2 hlf chainLen authLen sigBound vfBound layerGood treeGood leafGood heightEq s pc r9 r18 r19 r20 r21 r24 r25 al slo shi digits chainMem authMem
  subst heightEq
  have run := WidthLiftTree.htVerTree_spec (mirror:=verifyMirror) l tree (htHeight l) leaf sigNodeIdx vf chains auth
    hl hh1 hh2 hlf chainLen authLen sigBound vfBound s pc r9 r18 r19 r20 r21 r24 r25 al slo shi digits chainMem authMem
  have typed := trans_tree ⟨l,layerGood⟩ ⟨tree,treeGood⟩ ⟨leaf,leafGood⟩ vf chains auth vfBound chainLen authLen
  rw [←typed]
  apply run.realize
  rintro t a c r ⟨p,r14,r15,r16,next,regs,mem,steps,cycles,blocks,calls⟩ _ rel
  have rs := rel.steps
  have rc := rel.cycles
  rw [calls] at rs rc
  exact ⟨by omega,p,r14,r15,r16,next,regs,mem,by omega,by omega,rel.blocks.trans blocks,rel.calls.trans calls⟩
#print axioms subtree
end ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyTree
