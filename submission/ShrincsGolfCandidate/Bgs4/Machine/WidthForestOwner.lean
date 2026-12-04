import ShrincsGolfCandidate.Bgs4.Machine.WidthForestRank
import ShrincsGolfCandidate.Bgs4.Machine.WidthForestActual
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyForest
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base Wire Scheme Codebook Images TablesAndCtrs CodebookHelpers WidthVerifyInterface
open private verBgsLayerClob verBgsLayerMem from ShrincsGolfCandidate.Bgs4.Machine.VerifyProof
set_option maxRecDepth 14000
set_option maxHeartbeats 1400000

private def ChildState (child : Option Node) (l : Row) (v : MachineState) : Prop := match child with
    | none => l.val=BGS_R-1
    | some cr => l.val<BGS_R-1 ∧ v.getReg .x23=nodeLo0 cr ∧ v.getReg .x24=nodeLo1 cr ∧ v.getReg .x25=BitVec.ofNat 64 (nodeHiBit cr)

theorem runOwner (ans : BitVec 256) (gd : GoodDigest) (hd : decodeHMsg ans=some gd)
    (sig : WidthWire.Short) (pk : PublicKey) (l : Row) (child : Option Node) (s : MachineState)
    (pc : s.pc=VR_PC_ver_bgs_layer) (x4 : s.getReg .x4=BitVec.ofNat 64 gd.pos.toNat)
    (x8 : s.getReg .x8=BitVec.ofNat 64 l.val) (x20 : s.getReg .x20=BitVec.ofNat 64 (bgsLayerSigBase l.val))
    (x27 : s.getReg .x27=hMsgW1 ans)
    (childOK : match child with
      | none => l.val=BGS_R-1
      | some cr => l.val<BGS_R-1 ∧ s.getReg .x23=nodeLo0 cr ∧ s.getReg .x24=nodeLo1 cr ∧ s.getReg .x25=BitVec.ofNat 64 (nodeHiBit cr))
    (view : HtInputs sig pk (rowFlags gd (l.val+1)) s) (tables : Tables ans s) :
    let owner := if l.val=0 then gd.uIdx.val else if h : l.val-1<BGS_R then (gd.leaves ⟨l.val-1,h⟩).val else 0
    let sl := sliceNodes (WidthPublic.parsed (WidthFlags.forest gd) sig).nodes (bgsLayerSigBase l.val) (BGS_L+1)
    WidthLift.Run WidthImages.verifyImage s
      (bgsVerifyLayerM gd.pos.toNat l.val owner (gd.leaves l).val (bgsUnrank (gd.ranks l)) child sl) 2873
      (fun t res c => t.pc=(if l.val=0 then 0x133c#64 else VR_PC_ver_bgs_layer) ∧
        t.getReg .x8=(if l.val=0 then 0xffffffffffffffff#64 else BitVec.ofNat 64 (l.val-1)) ∧
        t.getReg .x18=BitVec.ofNat 64 owner ∧ t.getReg .x20=BitVec.ofNat 64 (bgsLayerSigBase l.val+(BGS_L+1)) ∧
        t.getReg .x23=nodeLo0 res ∧ t.getReg .x24=nodeLo1 res ∧ t.getReg .x25=BitVec.ofNat 64 (nodeHiBit res) ∧
        RegsPreserved verBgsLayerClob s t ∧ DataEq s t ∧ HtInputs sig pk (rowFlags gd l.val) t ∧ c.cycles≤11673) := by
  intro owner sl
  obtain ⟨k,c,v,bk,bc,path,pv,rv,mv,viewv,digits⟩ := route ans gd hd l.val l.isLt sig pk s pc x8 x20 view tables
  have xv4 := (rv .x4 (by decide)).trans x4
  have xv8 := (rv .x8 (by decide)).trans x8
  have xv20 := (rv .x20 (by decide)).trans x20
  have xv27 := (rv .x27 (by decide)).trans x27
  have tv := tables_move mv tables
  have childv : ChildState child l v := by
    cases child with
    | none => exact childOK
    | some cr => exact ⟨childOK.1,(rv .x23 (by decide)).trans childOK.2.1,
        (rv .x24 (by decide)).trans childOK.2.2.1,(rv .x25 (by decide)).trans childOK.2.2.2⟩
  have run := verBgsLayer_simRun actualChain nodeGate leafGate ans gd hd (WidthPublic.parsed (rowFlags gd l.val) sig).nodes
    l.val l.isLt child v pv xv4 xv8 xv20 xv27 childv (WidthVerifyNodes.all_nodes viewv) tv.ccap tv.dp digits
  have eqsl : sl=sliceNodes (WidthPublic.parsed (rowFlags gd l.val) sig).nodes (bgsLayerSigBase l.val) (BGS_L+1) := by
    obtain ⟨extra,eq⟩ := has_suffix gd l
    dsimp only [sl]
    rw [eq]
    exact WidthPublic.slice_stable _ _ _ _ _ (row_front gd l)
  rw [eqsl]
  apply (WidthLift.Run.steps_then path run).conseq (by omega)
  rintro t res cost ⟨d,⟨pc,x8,x18,x20,x23,x24,x25,regs,mem,_,cy⟩,_,rfl⟩ _
  have nf := flags_local mem (fields viewv)
  refine ⟨pc,x8,x18,x20,x23,x24,x25,rv.trans regs (by decide) (fun _ h=>h),mv.trans (frames_of_local mem),
    move (frames_of_local mem) viewv nf,?_⟩
  simp only [ExecCost.add,WidthLift.plain];omega
end ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyForest
