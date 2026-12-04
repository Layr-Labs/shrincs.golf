import ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyDecode
import ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyEval
import ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyArgs
import ShrincsGolfCandidate.Bgs4.Machine.WidthHtActual
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyTop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Rv Base Wire Codebook Scheme Images
open TablesAndCtrs CodebookHelpers WidthVerifyInterface
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

def Forest : Prop := ∀ (ans : BitVec 256) (gd : GoodDigest),decodeHMsg ans=some gd →
  ∀ (sig : WidthWire.Short) (pk : PublicKey) (s : MachineState), s.pc=VR_PC_ver_bgs_layer →
  s.getReg .x4=BitVec.ofNat 64 gd.pos.toNat → s.getReg .x8=BitVec.ofNat 64 (BGS_R-1) →
  s.getReg .x20=0 → s.getReg .x27=hMsgW1 ans → HtInputs sig pk [] s → WidthVerifyForest.Tables ans s →
  SimRun WidthImages.verifyImage s
    (WidthProjected.run (bgsVerifyFtsM gd (WidthPublic.parsed (WidthFlags.forest gd) sig).nodes)) 53446
    (fun t rt c => t.pc=0x13f8 ∧ t.getReg .x2=s.getReg .x2 ∧ t.getReg .x4=s.getReg .x4 ∧
      t.getReg .x23=nodeLo0 rt ∧ t.getReg .x24=nodeLo1 rt ∧ t.getReg .x25=BitVec.ofNat 64 (nodeHiBit rt) ∧
      HtInputs sig pk (WidthFlags.forest gd) t ∧ c.cycles≤124816)

def Begin : Prop := ∀ (msg : Message) (pk : PublicKey) (sig : WidthWire.Short) (s : MachineState),
  WidthCounter.rankField (WidthWire.short sig).2.2<1820 →
  WidthVerifySetup.Setup (initialState WidthImages.submission .verify (msg,pk,sig)) s →
  WidthVerifyPublic.SigBytes s sig → HtInputs sig pk [] (WidthVerifyStart.good s) ∧
    CCapTableAt (WidthVerifyStart.good s) ∧ BgsDpTableAt (WidthVerifyStart.good s)

def Done (n : Nat) (t : MachineState) (out : Option Unit) (c : ExecCost) := fetch WidthImages.verifyImage t=some (.base .ECALL) ∧
    t.getReg .x5=1#64 ∧ (if t.getReg .x10=0#64 then some () else none)=out ∧ c.cycles≤n

theorem after (forest : Forest) (sig : WidthWire.Short) (pk : PublicKey) (s : MachineState)
    (raw : BitVec 256) (pc : s.pc=0x1074) (sp : s.getReg .x2=BitVec.ofNat 64 MEMORY_BYTES)
    (h : WidthVerifyHash.DigValid raw s) (v : HtInputs sig pk [] s) (cc : CCapTableAt s) (dp : BgsDpTableAt s) :
    SimRun WidthImages.verifyImage s (WidthVerifyEval.tail sig pk raw) 235000 (Done 580000) := by
  obtain ⟨k,c,t,bk,bc,st,dec⟩ := WidthVerifyHead.decode sig pk raw s pc h v cc dp
  cases gate : decodeHMsg raw with
  | none =>
    simp only [WidthVerifyEval.tail,gate]
    simp only [WidthVerifyHead.Decoded,gate] at dec
    refine (SimRun.of_steps_val (none : Option Unit) st).conseq (by omega) ?_
    rintro u a co ⟨rfl,rfl,rfl⟩ _
    exact ⟨dec.1,dec.2.1,by simp [dec.2.2],by dsimp;omega⟩
  | some gd =>
    simp only [WidthVerifyEval.tail,gate]
    simp only [WidthVerifyHead.Decoded,gate] at dec
    obtain ⟨start,x2,x4,x8,x20,x27,vw,tb⟩ := dec
    have fr := forest raw gd gate sig pk t start x4 x8 x20 x27 vw tb
    have rest := SimRun.bind (m₂:=181263) (ideal₂:=htCheck sig pk gd)
      (P₂:=fun _ _ _ u a cost => Done 454873 u a cost) fr (fun u root _ fs _ =>
        WidthHt.actualTight sig pk gd root u fs.1 (fs.2.1.trans (x2.trans sp)) (fs.2.2.1.trans x4)
          fs.2.2.2.1 fs.2.2.2.2.1 fs.2.2.2.2.2.1 fs.2.2.2.2.2.2.1)
    apply (SimRun.steps_then st rest).conseq (by omega)
    rintro u a co ⟨d,⟨q,rt,x,y,fx,_,⟨op,halt,out,cy⟩,_,rfl⟩,_,rfl⟩ _
    exact ⟨op,halt,out,by have bound := fx.2.2.2.2.2.2.2;dsimp [ExecCost.add];omega⟩

theorem run (beginning : Begin) (forest : Forest) (msg : Message) (pk : PublicKey) (sig : WidthWire.Short) :
    SimRun WidthImages.verifyImage (initialState WidthImages.submission .verify (msg,pk,sig))
      (WidthPublic.verify (msg,pk,sig)) 250000 (Done 597799) := by
  by_cases fit : WidthCounter.rankField (WidthWire.short sig).2.2<1820
  · obtain ⟨k,c,s,bk,bc,setup,st,pc,sp,bytes⟩ := WidthVerifyStart.entered msg pk sig fit
    obtain ⟨input,cc,dp⟩ := beginning msg pk sig s fit setup bytes
    have args := WidthVerifyArgs.ready msg pk sig s setup bytes
    have first := WidthVerifyHash.run msg (WidthPublic.parsed [] sig) (WidthVerifyStart.good s) args
    rw [WidthVerifyEval.eval sig pk msg fit]
    have rest := SimRun.bind (m₂:=235000) (ideal₂:=WidthVerifyEval.tail sig pk)
      (P₂:=fun _ _ _ t a c=>Done 580000 t a c) first (fun t raw _ post _ => by
        obtain ⟨pc,sp',dig,frm,_⟩ := post
        have frame := WidthVerifyHead.hashFrame frm
        obtain ⟨cc',dp'⟩ := WidthVerifyHead.lowTables frame cc dp
        exact after forest sig pk t raw pc (sp'.trans sp) dig (WidthVerifyHead.view frame input) cc' dp')
    apply (SimRun.steps_then st rest).conseq (by omega)
    rintro t a co ⟨d,⟨u,raw,x,y,⟨_,_,_,_,cx⟩,_,⟨op,halt,out,cy⟩,_,rfl⟩,_,rfl⟩ _
    exact ⟨op,halt,out,by dsimp [ExecCost.add];unfold ORACLE_QUERY_RISCV_CYCLES at cx;omega⟩
  · obtain ⟨k,c,t,bk,bc,st,op,halt,out,ideal⟩ := WidthVerifyStart.rejected msg pk sig (Nat.le_of_not_gt fit)
    rw [ideal]
    apply (SimRun.of_steps_val (none : Option Unit) st).conseq (by omega)
    rintro u a co ⟨rfl,rfl,rfl⟩ _
    exact ⟨op,halt,by simp [out],by dsimp;omega⟩

end ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyTop
