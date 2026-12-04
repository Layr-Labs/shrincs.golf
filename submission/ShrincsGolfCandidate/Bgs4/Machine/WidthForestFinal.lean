import ShrincsGolfCandidate.Bgs4.Machine.WidthForestLogical
import ShrincsGolfCandidate.Bgs4.Machine.WidthForestBounds
import ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyForestQuery
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyForest
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Rv Base Wire Codebook Scheme Images
open TablesAndCtrs SigMem CodebookHelpers VerTree Security.FiniteTable VerifyProof WidthVerifyInterface
set_option maxRecDepth 12000
set_option maxHeartbeats 120000
attribute [local irreducible] WidthLift.Run WidthLift.trans bgsVerifyFtsM WidthPublic.parsed WidthFlags.forest
theorem physical (ans : BitVec 256) (gd : GoodDigest) (hd : decodeHMsg ans=some gd)
    (sig : WidthWire.Short) (pk : PublicKey) (s : MachineState) (pc : s.pc=VR_PC_ver_bgs_layer)
    (x4 : s.getReg .x4=BitVec.ofNat 64 gd.pos.toNat) (x8 : s.getReg .x8=BitVec.ofNat 64 (BGS_R-1))
    (x20 : s.getReg .x20=0) (x27 : s.getReg .x27=hMsgW1 ans) (v : HtInputs sig pk [] s) (tb : Tables ans s) :
    Base.SimRun WidthImages.verifyImage s
      (WidthProjected.run (bgsVerifyFtsM gd (WidthPublic.parsed (WidthFlags.forest gd) sig).nodes)) 53446
      (fun t rt c => t.pc=0x13f8 ∧ t.getReg .x2=s.getReg .x2 ∧ t.getReg .x4=s.getReg .x4 ∧
       t.getReg .x23=nodeLo0 rt ∧ t.getReg .x24=nodeLo1 rt ∧ t.getReg .x25=BitVec.ofNat 64 (nodeHiBit rt) ∧
       HtInputs sig pk (WidthFlags.forest gd) t ∧ c.cycles≤124816) := by
  let ns := (WidthPublic.parsed (WidthFlags.forest gd) sig).nodes
  rw [←WidthForestQuery.trans_forest gd ns]
  have r := logical ans gd hd sig pk s pc x4 x8 x20 x27 v tb
  apply (count (p:=bgsVerifyFtsM gd ns) r 486 (forest_calls gd ns)).realize
  rintro t rt c real ⟨⟨epc,y23,y24,y25,regs,vf,cy⟩,nc⟩ steps rel
  have st := rel.steps
  have ct := rel.cycles
  exact ⟨by omega,epc,regs .x2 (by decide),regs .x4 (by decide),y23,y24,y25,vf,by omega⟩
#print axioms physical
end ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyForest
