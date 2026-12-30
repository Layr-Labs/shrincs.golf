import ShrincsGolfCandidate.Match.Machine.KgBoot
import ShrincsGolfCandidate.Match.Machine.FoldSpec
import ShrincsGolfCandidate.Match.Machine.FoldGen
import ShrincsGolfCandidate.Match.Machine.WotsDpRows
import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.S2795.Machine.RodInit
import ShrincsGolfCandidate.Match.Machine.SrTwins
import ShrincsGolfCandidate.Match.Machine.Hash
import ShrincsGolfCandidate.Match.Machine.SrChain
import ShrincsGolfCandidate.Match.Machine.SrSum
import ShrincsGolfCandidate.Match.Machine.ImgKeygen
import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldPrf
import ShrincsGolfCandidate.Match.Machine.SrLazyTree
import ShrincsGolfCandidate.Match.Machine.SrBatchNeed
import ShrincsGolfCandidate.Match.Machine.SrTopBlk
import ShrincsGolfCandidate.Match.SkelScheme
import ShrincsGolfCandidate.Match.BudHard
import ShrincsGolfCandidate.Match.Machine.SrTopMain
import ShrincsGolfCandidate.Match.CosetNTT
import ShrincsGolfCandidate.Match.Machine.FoldRun
import ShrincsGolfCandidate.Match.Machine.PkCalls
local macro "om" : tactic => `(tactic| omega)
local macro "dc" : tactic => `(tactic| decide)
local notation "W64" => BitVec.ofNat 64
local notation "BVE" => BitVec.eq_of_toNat_eq
local notation "BVZ" => BitVec.add_zero
local notation "BVO" => BitVec.toNat_ofNat
local notation "BVA" => BitVec.toNat_add
local notation "NML" => Nat.mod_eq_of_lt
local notation "MGR" => RiscvZkvm.Rv64.MachineState.getReg_setPC
local notation "MGM" => RiscvZkvm.Rv64.MachineState.getMem_setPC
local notation "SGR" => ShrincsGolfCandidate.M167_2832.Machine.Rv.SymState.toState_getReg
local notation "SPC" => ShrincsGolfCandidate.M167_2832.Machine.Rv.SymState.toState_pc
local notation "SGM" => ShrincsGolfCandidate.M167_2832.Machine.Rv.SymState.toState_getMem
local notation "BVN" => ShrincsGolfCandidate.S2795.Machine.Base.bv_ofNat_toNat_of_lt
set_option debug.skipKernelTC true
section
namespace ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2769.Top
set_option maxRecDepth 8000
theorem emu_steps {g g':MachineState} {k c:Nat}
    (hst:SafeSteps allocatedImage g k c g') :
    ∀ {h:MachineState},HostMatches s54KgUops64 h g ->
     ∃ h' hk hc,hk ≤ 30*k /\ hc ≤ 30*k /\
      Steps emuKeygenImage h hk hc h' /\
      HostMatches s54KgUops64 h' g':=by
 induction hst with
 | refl s =>
  intro h hm
  exact ⟨h,0,0,by om,by om,Steps.refl h,hm⟩
 | @step s t u i k' c' hf hs hsafe _ _ ih =>
  intro h hm
  obtain ⟨h1,hk1,hc1,hle1,hce1,st1,hm1⟩:=emu_ordinary_step hm hf hs hsafe
  obtain ⟨h2,hk2,hc2,hle2,hce2,st2,hm2⟩:=ih hm1
  exact ⟨h2,hk1+hk2,hc1+hc2,by om,by om,st1.trans st2,hm2⟩
theorem SafeSimRun0.emulate {g:MachineState} {α:Type}
    {ideal:OracleComp HashSpec α} {m:Nat}
    {P:MachineState -> α -> ExecCost -> Prop}
    (hrun:SafeSimRun0 allocatedImage g ideal m P) :
    ∀ {h:MachineState},HostMatches s54KgUops64 h g ->
     ∀ (fuel:Nat),30*m ≤ fuel ->
      ∀ {β:Type} (cont:α -> OracleComp HashSpec β) (R:Execution -> β -> Nat -> Nat -> Prop),
       (∀ t a c h' hk hc,P t a c -> c.steps ≤ m ->
        hk ≤ 30*c.steps -> hc ≤ 30*c.steps ->
        HostMatches s54KgUops64 h' t ->
        ExecSim (fun e b tailBlks tailCalls =>
         R (e.charge (hc+ORACLE_QUERY_RISCV_CYCLES*c.blocks) c.blocks)
          b (c.blocks+tailBlks) (c.calls+tailCalls))
         (Riscv.execute emuKeygenImage (fuel - hk) h') (cont a)) ->
       ExecSim R (Riscv.execute emuKeygenImage fuel h) (ideal >>= cont):=by
 induction hrun with
 | @of_steps_val s t k cyc α val hst =>
  intro h hm fuel hfuel β cont R hcont
  obtain ⟨h',hk,hc,hle,hce,rst,hm'⟩:=emu_steps hst hm
  have hfk:fuel - hk+hk=fuel:=by om
  rw [← hfk,rst.execute (fuel - hk),pure_bind]
  apply ExecSim.map_left (fun r => r.charge hc 0)
  have hres:=hcont t val ⟨k,cyc,0,0⟩ h' hk hc ⟨rfl,rfl,rfl⟩ le_rfl hle hce hm'
  simpa [Nat.mul_zero,Nat.add_zero] using hres
 | @of_hash s q hf ht0 hv hsafe hq _ =>
  intro h hm fuel hfuel β cont R hcont
  obtain ⟨he,ke,hke,ste,hfe,hpe,hs0,hs1,hs2,hs4,ht3,h5,h10,h11,h12,hmem⟩ :=
   emu_ecall_pre hm hf
  obtain ⟨hv_he,hq_he⟩:=emu_hash_input_eq hm h10 h11 h12 hmem hv hsafe
  have hke_fuel:(fuel - ke)+ke=fuel:=by om
  rw [← hke_fuel,ste.execute (fuel - ke)]
  apply ExecSim.map_left (fun r => r.charge ke 0)
  have h1_fuel:(fuel - ke - 1)+1=fuel - ke:=by om
  rw [← h1_fuel,execute_hash (fuel - ke - 1) hfe (h5.trans ht0) hv_he,hq_he,hq]
  apply ExecSim.query_bind
  intro a
  apply ExecSim.map_left (fun r => r.charge (ORACLE_QUERY_RISCV_CYCLES*q.blocks) q.blocks)
  obtain ⟨h',stpost,hm'⟩:=emu_hash_post a hm hpe hs0 hs1 hs2 hs4 ht3 h12 hmem hv hsafe
  have hpost_fuel:(fuel - ke - 1 - 3)+3=fuel - ke - 1:=by om
  rw [← hpost_fuel,stpost.execute (fuel - ke - 1 - 3)]
  apply ExecSim.map_left (fun r => r.charge 6 0)
  have hsub:fuel - ke - 1 - 3=fuel - (ke+4):=by om
  rw [hsub]
  have hres:=hcont (writeHash s a) a ⟨1,ORACLE_QUERY_RISCV_CYCLES*q.blocks,q.blocks,1⟩
   h' (ke+4) (ke+6) ⟨rfl,rfl⟩ le_rfl (by dsimp only;om) (by dsimp only;om) hm'
  refine hres.conseq ?_
  intro e b tailBlks tailCalls hr
  have hchg:((e.charge 6 0).charge (ORACLE_QUERY_RISCV_CYCLES*q.blocks) q.blocks).charge ke 0 =
      e.charge (ke+6+ORACLE_QUERY_RISCV_CYCLES*q.blocks) q.blocks:=by
   simp only [charge_charge,Nat.zero_add,Nat.add_zero]
   congr 1;om
  rw [hchg];exact hr
 | @bind_var s α β ideal₁ ideal₂ m₁ M m₂ P₁ P₂ _ hm' hbound _ ih₁ ih₂ =>
  intro h hm fuel hfuel γ cont R hcont
  rw [bind_assoc]
  apply ih₁ hm fuel (by om) (fun a => ideal₂ a >>= cont) R
  intro t a c₁ h1 hk₁ hc₁ hp₁ hst₁ hle₁ hce₁ hm₁
  have hbd:=hbound t a c₁ hp₁ hst₁
  apply ih₂ t a c₁ hp₁ hst₁ hm₁ (fuel - hk₁) (by om) cont
   (fun e b tailBlks tailCalls =>
    R (e.charge (hc₁+ORACLE_QUERY_RISCV_CYCLES*c₁.blocks) c₁.blocks)
     b (c₁.blocks+tailBlks) (c₁.calls+tailCalls))
  intro u b c₂ h2 hk₂ hc₂ hp₂ hst₂ hle₂ hce₂ hm₂
  have hsub:fuel - hk₁ - hk₂=fuel - (hk₁+hk₂):=by om
  rw [hsub]
  have hres:=hcont u b (c₁.add c₂) h2 (hk₁+hk₂) (hc₁+hc₂)
   ⟨t,a,c₁,c₂,hp₁,hst₁,hp₂,hst₂,rfl⟩
   (by simp [ExecCost.add];om)
   (by simp [ExecCost.add];om)
   (by simp [ExecCost.add];om) hm₂
  refine hres.conseq ?_
  intro e g tailBlks tailCalls hr
  have hchg:(e.charge (hc₂+ORACLE_QUERY_RISCV_CYCLES*c₂.blocks) c₂.blocks).charge
        (hc₁+ORACLE_QUERY_RISCV_CYCLES*c₁.blocks) c₁.blocks =
      e.charge (hc₁+hc₂+ORACLE_QUERY_RISCV_CYCLES*(c₁.add c₂).blocks) (c₁.add c₂).blocks:=by
   simp only [charge_charge,ExecCost.add]
   congr 1;ring
  rw [hchg]
  simpa [ExecCost.add,Nat.add_assoc] using hr
 | @ghost s α γ g0 y m P _ ih =>
  intro h hm fuel hfuel β cont R hcont
  classical
  have ex : ∀ a,Out (Prod.fst <$> y) a → ∃ g,Out y (a,g) := fun a ha => ha (fun a => ∃ g,Out y (a,g)) <| by
   rw [map_eq_bind_pure_comp];exact (Out.all y).bind fun x hx => (show ∃ g,Out y (x.1,g) from ⟨x.2,hx⟩)
  obtain ⟨f,hf1,hf2⟩ : ∃ f : α → γ → γ,(∀ a g,Out (Prod.fst <$> y) a → Out y (a,f a g)) ∧ ∀ a g,Out y (a,g) → f a g = g :=
   ⟨fun a g => if Out y (a,g) then g else if h:∃ g,Out y (a,g) then h.choose else g,fun a g ha => by
    dsimp only;split_ifs with h1 h2
    · exact h1
    · exact h2.choose_spec
    · exact absurd (ex a ha) h2,fun a g h => if_pos h⟩
  rw [← PathInv.congr (f:=fun b => cont (b.1,f b.1 b.2)) ((Out.all y).mono fun b hb => by rw [hf2 b.1 b.2 hb])]
  exact execSim_ghost_base g0 (fun b => cont (b.1,f b.1 b.2)) y R _ fun g =>
   ih hm fuel hfuel (fun a => cont (a,f a g)) R fun t a c h' hk hc hp hst hle hce hm' =>
    hcont t (a,f a g) c h' hk hc ⟨hp.1,hf1 a g hp.2⟩ hst hle hce hm'
 | @conseq s α ideal m₁ m₂ P₁ P₂ _ hm' himp ih =>
  intro h hm fuel hfuel β cont R hcont
  apply ih hm fuel (by om) cont R
  intro t a c h' hk hc hp hst hle hce hm''
  exact hcont t a c h' hk hc (himp t a c hp hst) (Nat.le_trans hst hm') hle hce hm''
private theorem readBuffer_of_mem_eq {s1 s2:MachineState} (hm:∀ a,s1.getMem a=s2.getMem a)
    (addr n:Nat):readBuffer s1 addr n=readBuffer s2 addr n:=by
 unfold readBuffer;congr 1;apply Finset.sum_congr rfl
 intro i _;simp only [MachineState.getByte,hm]
def emuKgCycles (KS KB:Nat):Nat:=2500000+30*KS+ORACLE_QUERY_RISCV_CYCLES*KB+100
def GuestKgRun (KS KB:Nat):Prop :=
 ∀ sk:SecretKey,SafeSimRun s54KgImage (natKgInit sk) (keygenIdealS searchP sk) KS (fun t pk c =>
  fetch s54KgImage t=some (.base .ECALL) /\ t.getReg .x5=1#64 /\ t.getReg .x10=0#64 /\
  readBuffer t 32 16=pk /\ c.blocks ≤ KB)
theorem initialState_emuKg (imgs:Program -> Image) (code:imgs .keygen=emuKeygenImage)
    (sk:SecretKey):initialState (sub69 layout69 imgs) .keygen sk=emuKgInit sk:=by
 simp only [initialState,emuKgInit,sub69,code,inputBuffers,layout69,List.foldl]
theorem emu_keygen_sim_of_guest {KS KB:Nat} (hlim:emuKgCycles KS KB < CYCLE_LIMIT)
    (hrun:GuestKgRun KS KB)
    (imgs:Program -> Image) (code:imgs .keygen=emuKeygenImage) (sk:SecretKey) :
    ExecSim
     (fun e pk blks _ => e.exit=.success /\ readBuffer e.state 32 16=pk /\
      e.compressions=blks /\ e.cycles ≤ emuKgCycles KS KB)
     (Riscv.execute (imgs .keygen) CYCLE_LIMIT (initialState (sub69 layout69 imgs) .keygen sk))
     (keygenIdealS searchP sk):=by
 rw [initialState_emuKg imgs code sk,code]
 obtain ⟨h0,kboot,hkboot,stboot,hm0⟩:=boot_unpack sk
 unfold emuKgCycles at hlim
 have hboot_fuel:(CYCLE_LIMIT - kboot)+kboot=CYCLE_LIMIT:=by om
 rw [← hboot_fuel,stboot.execute (CYCLE_LIMIT - kboot)]
 apply ExecSim.map_left (fun r => r.charge kboot 0)
 have hbind:keygenIdealS searchP sk >>= pure=keygenIdealS searchP sk:=bind_pure _
 rw [← hbind]
 apply SafeSimRun0.emulate (Cert.transfer (hrun sk)) hm0 (CYCLE_LIMIT - kboot) (by om) pure
 intro t pk c h' hk hc ⟨v,rv,⟨a,b,d,z,hbl⟩,_⟩ hst hle hce hm'
 obtain ⟨hfe,h5,h10,hpk⟩:=Cert.finish rv a b d z
 obtain ⟨he,ke,hke,ste,hfe_he,_,_,_,_,_,_,h5_he,h10_he,_,_,hmem_he⟩ :=
  emu_ecall_pre hm' hfe
 have hke_fuel:(CYCLE_LIMIT - kboot - hk - ke)+ke=CYCLE_LIMIT - kboot - hk:=by om
 rw [← hke_fuel,ste.execute (CYCLE_LIMIT - kboot - hk - ke)]
 apply ExecSim.map_left (fun r => r.charge ke 0)
 have h1_fuel:(CYCLE_LIMIT - kboot - hk - ke - 1)+1=CYCLE_LIMIT - kboot - hk - ke:=by om
 rw [← h1_fuel,execute_halt (CYCLE_LIMIT - kboot - hk - ke - 1) hfe_he (h5_he.trans h5)]
 apply ExecSim.pure
 have hrb_he:readBuffer he 32 16=readBuffer h' 32 16:=readBuffer_of_mem_eq hmem_he 32 16
 have hrb_t:readBuffer h' 32 16=readBuffer t 32 16 :=
  hm'.readBuffer_eq (Or.inl (by dc))
 refine ⟨?_,?_,?_,?_⟩
 · simp [Execution.charge,h10_he,h10]
 · simp only [Execution.charge];rw [hrb_he,hrb_t,hpk]
 · simp [Execution.charge]
 · simp only [Execution.charge,emuKgCycles]
   have hb:=Nat.mul_le_mul_left ORACLE_QUERY_RISCV_CYCLES hbl
   have hs:=Nat.mul_le_mul_left 30 hst
   om
theorem emu_keygen_ok_of_guest {KS KB:Nat} (hlim:emuKgCycles KS KB < CYCLE_LIMIT)
    (hrun:GuestKgRun KS KB) (imgs:Program -> Image) (code:imgs .keygen=emuKeygenImage) :
    ProgOkP layout69 imgs .keygen:=by
 intro h sk
 let sub:=sub69 layout69 imgs
 have sim:=emu_keygen_sim_of_guest hlim hrun imgs code sk
 have ho:=eval_run_output sub .keygen sk h
 have hb:=eval_run_compressions sub .keygen sk h
 have hy:=eval_run_cycles sub .keygen sk h
 have ha:=hashCalls_run sub .keygen sk h
 obtain ⟨h1,h2,h3,h4⟩:=sim.eval h
 refine ⟨?_,(hb.trans h3).trans (compBlocks_map h _ _).symm,
  (ha.trans (sim.hashCalls_eq h)).trans (hashCalls_map h _ _).symm,hy ▸ lt_of_le_of_lt h4 hlim⟩
 refine ho.trans ((if_pos h1).trans ?_)
 change some (readBuffer _ 32 16) = evalWithAnswerFn h (some <$> keygenIdealS searchP sk)
 rw [evalWithAnswerFn_map]
 exact congrArg some h2
end ShrincsGolfCandidate.S2769.Machine.S54Kg
end
section
set_option Elab.async false
namespace ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2795.Machine.Img ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine.Survive (DataAt paddedFoldTable)
open ShrincsGolfCandidate.S2769.Machine.Survive.Fold91 (row91)
open ShrincsGolfCandidate.S2769.Machine.FoldGen
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
def s54MsWords:List Word:=[
 0x19c#64,0x5#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,0x0#64,
 0xe5d80#64,0x55140#64,0x1c5c#64,0x80000#64,0xffffffffffdb8000#64,0x16#64,0x6ffe3200#64,0xffffffffffdb8000#64,
 0x1f3cc0#64,0x11970#64,0x5dd#64,0x100#64,0xdb6000#64,0xb#64,0x5ffc3200#64,0xdb8000#64,
 0x24d540#64,0x6660#64,0x222#64,0x80#64,0xdba000#64,0xa#64,0x4ff83200#64,0xdbc000#64,
 0x28ad40#64,0x28e0#64,0xda#64,0x1000000024#64,0xdbe000#64,0x9#64,0x3ff03200#64,0xdc0000#64,
 0x2a0940#64,0x1e00#64,0xa0#64,0x20#64,0xdc2000#64,0x8#64,0x2fe03200#64,0xdc4000#64,
 0x2bdd40#64,0x16b0#64,0x79#64,0x10#64,0xdc6000#64,0x7#64,0x1fc03200#64,0xdc8000#64,
 0x2a1540#64,0x1a40#64,0x8c#64,0x20#64,0xdc4000#64,0x8#64,0xf803200#64,0xdcc000#64,
 0x41e540#64,0x270#64,0xd#64,0x1#64,0xddb800#64,0x3#64,0xffffffffff003200#64,0xddc000#64,
 0x44e540#64,0xf0#64,0x5#64,0x1#64,0xddc000#64,0x3#64,0xffffffffee003200#64,0xddd000#64
]
def S54MsTabAt (s:MachineState) (tb:Word):Prop :=
 ∀ i < 80,s.getMem (tb+W64 (8*i))=s54MsWords.getD i 0
theorem S54MsTabAt.of_memEqOutside {ranges:List (Nat × Nat)} {s t:MachineState} {tb:Word}
    (hm:MemEqOutside ranges s t) (h:S54MsTabAt s tb)
    (hdisj:∀ i < 80,∀ r ∈ ranges,(tb+W64 (8*i)).toNat < r.1 \/ r.2 ≤ (tb+W64 (8*i)).toNat) :
    S54MsTabAt t tb:=fun i hi =>
 (hm _ (hdisj i hi)).trans (h i hi)
private theorem mem24:MEMORY_BYTES=2 ^ 24:=rfl
theorem safeStep_lhu {im:Image} {s:MachineState} {rd rs:Reg} {off:BitVec 12}
    (hf:fetch im s=some (.base (.LHU rd rs off))) {a:Nat}
    (addr:s.getReg rs+signExtend12 off=W64 a)
    (ha:a % 2=0) (hz:a+2 ≤ MEMORY_BYTES) (hsafe:a < VM_LO \/ VM_HI ≤ a) :
    SafeSteps im s 1 1 ((s.setReg rd ((s.getHalfword (W64 a)).zeroExtend 64)).setPC (s.pc+4)):=by
 have hm:=mem24
 have acc:accessValid (W64 a) 2=true:=by
  apply accessValid_of_nat <;> rw [BVN (by om)] <;> om
 have step:ordinaryStep s (.base (.LHU rd rs off)) =
     some ((s.setReg rd ((s.getHalfword (W64 a)).zeroExtend 64)).setPC (s.pc+4)):=by
  simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,addr,acc]
 have hs:SafeInstr s (.base (.LHU rd rs off)):=by
  simp only [SafeInstr,memAccess,addr,SafeWord]
  rw [BVN (by om)]
  exact hsafe
 exact SafeSteps.step hf step hs trivial (SafeSteps.refl _)
shrincs_block cellABlockRaw := rawRun {} cellACode 0x1000#64 10
shrincs_block spBlockRaw := rawRun {} spCode 0x1000#64 1
shrincs_block proBlockRaw := rawRun {} proCode 0x1000#64 1
shrincs_block cellBBlockRaw := rawRun {} cellBCode 0x1000#64 3
shrincs_block rowABlockRaw := rawRun {} rowACode 0x1000#64 5
shrincs_block tailBlockRaw := rawRun {} tailCode 0x1000#64 2

theorem safeStep_sw {im:Image} {s:MachineState} {rs1 rs2:Reg} {off:BitVec 12}
    (hf:fetch im s=some (.base (.SW rs1 rs2 off))) {p v:Nat}
    (addr:s.getReg rs1+signExtend12 off=W64 p) (val:s.getReg rs2=W64 v)
    (ha:p % 4=0) (hz:p+4 ≤ MEMORY_BYTES) (hsafe:p < VM_LO \/ VM_HI ≤ p) (hg:Guard s (.base (.SW rs1 rs2 off)):=by exact True.intro) :
    SafeSteps im s 1 1 ((s.setWord32 (W64 p) (BitVec.ofNat 32 v)).setPC (s.pc+4)):=by
 have hm:=mem24
 have acc:accessValid (W64 p) 4=true:=by
  apply accessValid_of_nat <;> rw [BVN (by om)] <;> om
 have step:ordinaryStep s (.base (.SW rs1 rs2 off)) =
     some ((s.setWord32 (W64 p) (BitVec.ofNat 32 v)).setPC (s.pc+4)):=by
  have e:(W64 v).truncate 32=BitVec.ofNat 32 v:=by
   apply BVE;simp
  simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,addr,acc,val,e]
 have hs:SafeInstr s (.base (.SW rs1 rs2 off)):=by
  simp only [SafeInstr,memAccess,addr,SafeWord]
  rw [BVN (by om)]
  exact hsafe
 exact SafeSteps.step hf step hs hg (SafeSteps.refl _)
private abbrev fgProCode:=CODE_boot_fg.take 6
shrincs_block fgProBlock:=rawRun {} fgProCode 0x1000#64 8
private theorem codeAt_tab26:CodeAt s54KgImage 0x1018#64 (tabCode.take 26):=by
 have h:CODE_boot_fg.drop 6=tabCode.take 26:=by dc
 rw [← h]
 exact CodeAt.sub codeAt_boot_fg 6 26 (by dc)
private theorem fg_cell_loop {im:Image} {pc:Word} (hc:CodeAt im pc (tabCode.take 26))
    {m:Nat} (hm1:1 ≤ m) (hm:m < 16) :
    ∀ n e q M ptr (s:MachineState),1 ≤ n -> s.pc=pc+W 36 -> CellRegs s m e q M n ptr ->
     e < 2 ^ 16 -> q < 16 -> M < 2 ^ 31 -> ptr % 4=0 -> ptr+4*n ≤ VM_LO ->
     ∃ t,SafeSteps im s (14*n) (20*n) t /\ t.pc=pc+W 92 /\ Wrote s t ptr (cellsFrom m n e q M) /\
      t.getReg .x10=W (ptr+4*n) /\ RegsPreserved [.x5,.x6,.x7,.x10,.x28,.x29] s t:=by
 have hmem:=mem24
 have hvl:VM_LO=0xf80000:=rfl
 intro n
 induction n with
 | zero => intro _ _ _ _ _ h;om
 | succ n ih =>
  intro e q M ptr s _ hpc r he hq hM hp hz
  have hcA:CodeAt im (pc+W 36) cellACode:=by
   have hc':=CodeAt.sub hc 9 10 (by dc)
   have heq:((tabCode.take 26).drop 9).take 10=cellACode:=by dc
   rwa [heq] at hc'
  let u1:=cellABlock.res.st.toState s (cellABlock.res.pc.eval s+((pc+W 36) - 0x1000#64))
  have hrA:SafeSteps im s 10 16 u1:=symRun_safe_reloc (cellABlockRaw.trans (show some cellABlockRaw.res = some cellABlock.res from rfl)) (by dc) hcA s hpc trivial
  have hu1_pc:u1.pc=pc+W 76:=by
   simp only [u1,SPC,cellABlock.res,E.eval]
   exact bv_reloc_off pc _ _ _ rfl
  have hu1_pres:RegsPreserved [.x5,.x6,.x28,.x29] s u1:=SymState.regsPreserved rfl s _
  have hu1_mem:∀ a,u1.getMem a=s.getMem a:=SymState.memEq_of_nil rfl s _
  have hm0:W m ≠ 0#64:=by
   intro h;have:=congrArg BitVec.toNat h;rw [BVN (by om)] at this;simp at this;om
  have hqv:(rv64_remu (W q) (W m)+1#64+(W e &&& 15#64)) &&& 15#64=W (qNext m q e):=by
   apply BVE
   have h1:q % m < m:=Nat.mod_lt _ (by om)
   have h2:e % 16 < 16:=Nat.mod_lt _ (by dc)
   rw [and15,BVA,BVA,rv64_remu_toNat _ _ hm0,and15]
   simp only [BVN (show q < 2 ^ 64 by om),BVN (show m < 2 ^ 64 by om),
    BVN (show e < 2 ^ 64 by om),
    BVN (show qNext m q e < 2 ^ 64 from (qNext_lt m q e).trans (by dc)),
    show (1#64:Word).toNat=1 from rfl]
   rw [NML (by om:q % m+1 < 2 ^ 64),
    NML (by om:q % m+1+e % 16 < 2 ^ 64)]
   rfl
  have hq':=qNext_lt m q e
  have hshl:(W 32768 <<< ((W (qNext m q e)).toNat % 64))=W (32768*2 ^ qNext m q e):=by
   apply BVE
   rw [BitVec.toNat_shiftLeft,BVN (show qNext m q e < 2 ^ 64 by om),
    BVN (show 32768 < 2 ^ 64 by dc),
    NML (by om:qNext m q e < 64),Nat.shiftLeft_eq]
   have:2 ^ qNext m q e ≤ 2 ^ 15:=Nat.pow_le_pow_right (by dc) (by om)
   rw [BVN (by om)]
   exact NML (by om)
  have hMn:=mNext_lt hM hq'
  have hor:W M ||| W (32768*2 ^ qNext m q e)=W (mNext M (qNext m q e)):=by
   apply BVE
   have:2 ^ qNext m q e ≤ 2 ^ 15:=Nat.pow_le_pow_right (by dc) (by om)
   rw [BitVec.toNat_or,BVN (by om),BVN (by om),
    BVN (by om)]
   rfl
  have hu1_x28:u1.getReg .x28=W (qNext m q e):=by
   simp only [u1,SGR,cellABlock.res,RegFile.get,E.eval,BinOp.eval,
    r.x28,r.x13,r.x5]
   exact hqv
  have hu1_x6:u1.getReg .x6=W (mNext M (qNext m q e)):=by
   simp only [u1,SGR,cellABlock.res,RegFile.get,E.eval,BinOp.eval,
    r.x28,r.x13,r.x5,r.x6,r.x30]
   rw [hqv,hshl,hor]
  have hu1_x5:u1.getReg .x5=W (e / 16):=by
   simp only [u1,SGR,cellABlock.res,RegFile.get,E.eval,BinOp.eval,r.x5]
   apply BVE
   rw [BitVec.toNat_ushiftRight,BVN (show e < 2 ^ 64 by om),
    BVN (show e / 16 < 2 ^ 64 by om),Nat.shiftRight_eq_div_pow]
   rfl
  have hu1_x29:u1.getReg .x29=W (qNext m q e*72+mNext M (qNext m q e)):=by
   simp only [u1,SGR,cellABlock.res,RegFile.get,E.eval,BinOp.eval,
    r.x28,r.x13,r.x5,r.x6,r.x30,r.x31]
   rw [hqv,hshl,hor,← BitVec.ofNat_mul,bv_ofNat_add]
  have hu1_x10:u1.getReg .x10=W ptr:=(hu1_pres .x10 (by dc)).trans r.x10
  have hfS:fetch im u1=some (.base (.SW .x10 .x29 0#12)):=by
   rw [CodeAt.fetch_at hc 19 0x1d52023#32 (by dc) u1 (by rw [hu1_pc])];rfl
  let v:=qNext m q e*72+mNext M (qNext m q e)
  have hrS:=safeStep_sw hfS (p:=ptr) (v:=v) (by rw [hu1_x10];exact BVZ _) hu1_x29 hp
   (by om) (Or.inl (by om))
  let u2:=(u1.setWord32 (W64 ptr) (BitVec.ofNat 32 v)).setPC (u1.pc+4)
  have hu2_pc:u2.pc=pc+W 80:=by
   show u1.pc+4=_;rw [hu1_pc,BitVec.add_assoc];rfl
  have hw1:Wrote s u2 ptr [cellVal (qNext m q e) (mNext M (qNext m q e))]:=by
   have h:=Wrote.one u1 hp (by om) (show v % 2 ^ 32 < 2 ^ 32 from Nat.mod_lt _ (by dc))
   have e2:BitVec.ofNat 32 (v % 2 ^ 32)=BitVec.ofNat 32 v:=by
    apply BVE;simp
   rw [e2] at h
   have h':Wrote s (u1.setWord32 (W64 ptr) (BitVec.ofNat 32 v)) ptr [v % 2 ^ 32] :=
    ⟨h.cells,fun a ha hz ho => (h.out a ha hz ho).trans (w32_congr hu1_mem a),
     fun k hk => (h.keys k hk).trans (hu1_mem k)⟩
   exact h'.congr (fun _ => MGM)
  have hcB:CodeAt im (pc+W 80) cellBCode:=by
   have hc':=CodeAt.sub hc 20 3 (by dc)
   have heq:((tabCode.take 26).drop 20).take 3=cellBCode:=by dc
   rwa [heq] at hc'
  let u3:=cellBBlock.res.st.toState u2 (cellBBlock.res.pc.eval u2+((pc+W 80) - 0x1000#64))
  have hrB:SafeSteps im u2 3 3 u3:=symRun_safe_reloc (cellBBlockRaw.trans (show some cellBBlockRaw.res = some cellBBlock.res from rfl)) (by dc) hcB u2 hu2_pc trivial
  have hu3_pres:RegsPreserved [.x7,.x10] u2 u3:=SymState.regsPreserved rfl u2 _
  have hu3_mem:∀ a,u3.getMem a=u2.getMem a:=SymState.memEq_of_nil rfl u2 _
  have hu2_reg:∀ r,u2.getReg r=u1.getReg r:=fun _ => rfl
  have hu3_x7:u3.getReg .x7=W n:=by
   simp only [u3,SGR,cellBBlock.res,RegFile.get,E.eval,BinOp.eval,hu2_reg,
    (hu1_pres .x7 (by dc)).trans r.x7]
   exact bv_add_neg_one (by om)
  have hu3_x10:u3.getReg .x10=W (ptr+4):=by
   simp only [u3,SGR,cellBBlock.res,RegFile.get,E.eval,BinOp.eval,hu2_reg,hu1_x10]
   exact bv_ofNat_add _ _
  have hu3_pc:u3.pc=if n=0 then pc+W 92 else pc+W 36:=by
   simp only [u3,SPC,cellBBlock.res,E.eval,CmpOp.eval,BinOp.eval,hu2_reg,
    (hu1_pres .x7 (by dc)).trans r.x7]
   rw [bv_add_neg_one (show n+1 < 2 ^ 64 by om)]
   by_cases hn:n=0
   · subst hn;rw [if_pos rfl];simp only [bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
     exact bv_reloc_off pc _ _ _ rfl
   · rw [if_neg hn]
     have:(W n != 0#64)=true:=by
      simp only [bne_iff_ne,ne_eq];intro h
      have:=congrArg BitVec.toNat h;rw [BVN (by om)] at this;simp at this;om
     simp only [this,↓reduceIte]
     exact bv_reloc_off pc _ _ _ rfl
  have hpres3:RegsPreserved [.x5,.x6,.x7,.x10,.x28,.x29] s u3:=fun r hr =>
   (hu3_pres r (fun h => hr (by
       simp only [List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with h | h <;> simp [h]))).trans
    ((hu2_reg r).trans (hu1_pres r (fun h => hr (by
     simp only [List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with h | h | h | h <;> simp [h]))))
  have hw3:Wrote s u3 ptr [cellVal (qNext m q e) (mNext M (qNext m q e))] :=
   hw1.congr hu3_mem
  by_cases hn:n=0
  · subst hn
    rw [if_pos rfl] at hu3_pc
    refine ⟨u3,?_,hu3_pc,?_,hu3_x10,hpres3⟩
    · exact SafeSteps.of_eq ((hrA.trans hrS).trans hrB) (by om) (by om)
    · simpa [cellsFrom] using hw3
  · rw [if_neg hn] at hu3_pc
    have r3:CellRegs u3 m (e / 16) (qNext m q e) (mNext M (qNext m q e)) n (ptr+4) :=
     ⟨(hu3_pres .x5 (by dc)).trans hu1_x5,(hu3_pres .x28 (by dc)).trans hu1_x28,
      (hu3_pres .x6 (by dc)).trans hu1_x6,hu3_x7,hu3_x10,
      (hu3_pres .x13 (by dc)).trans ((hu1_pres .x13 (by dc)).trans r.x13),
      (hu3_pres .x30 (by dc)).trans ((hu1_pres .x30 (by dc)).trans r.x30),
      (hu3_pres .x31 (by dc)).trans ((hu1_pres .x31 (by dc)).trans r.x31)⟩
    obtain ⟨t,hrt,htpc,hwt,ht10,htpres⟩ :=
     ih (e / 16) _ _ (ptr+4) u3 (by om) hu3_pc r3 (by om) hq' hMn (by om) (by om)
    refine ⟨t,SafeSteps.of_eq (((hrA.trans hrS).trans hrB).trans hrt) (by om) (by om),htpc,?_,
     by rw [ht10];congr 1;om,?_⟩
    · have:=hw3.append (by simpa using hwt) hp (by simp [cellsFrom_length];om)
      simpa [cellsFrom] using this
    · exact hpres3.trans htpres (fun _ h => h) (fun _ h => h)
private theorem fg_row_run {im:Image} {pc:Word} (hc:CodeAt im pc (tabCode.take 26))
    {m w:Nat} (hm1:1 ≤ m) (hm:m < 16) (hw:2 ≤ w) {dp ptr k e:Nat}
    (s:MachineState) (hpc:s.pc=pc+W 4) (r:RowRegs s m w dp ptr k)
    (hk:1 ≤ k) (hk9:k ≤ 9)
    (hd2:dp % 2=0) (hdlo:VM_HI ≤ dp) (hdz:dp+2 ≤ MEMORY_BYTES)
    (he:(s.getHalfword (W dp)).toNat=e) (hp:ptr % 4=0) (hz:ptr+4*w ≤ VM_LO) :
    ∃ t,SafeSteps im s (10+14*(w - 1)) (10+20*(w - 1)) t /\
     t.pc=(if k=1 then pc+W 100 else pc+W 4) /\ Wrote s t ptr (rowCells m w e) /\
     RowRegs t m w (dp+2) (ptr+4*w) (k - 1) /\
     RegsPreserved [.x2,.x5,.x6,.x7,.x10,.x14,.x28,.x29] s t:=by
 have hmem:=mem24
 have hvl:VM_LO=0xf80000:=rfl
 have hfL:fetch im s=some (.base (.LHU .x5 .x2 0#12)):=by
  rw [CodeAt.fetch_at hc 1 0x15283#32 (by dc) s (by rw [hpc])];rfl
 have hrL:=safeStep_lhu hfL (a:=dp) (by rw [r.x2];exact BVZ _) hd2 hdz (Or.inr hdlo)
 let u1:=(s.setReg .x5 ((s.getHalfword (W64 dp)).zeroExtend 64)).setPC (s.pc+4)
 have hu1_pc:u1.pc=pc+W 8:=by show s.pc+4=_;rw [hpc,BitVec.add_assoc];rfl
 have hu1_x5:u1.getReg .x5=W e:=by
  simp only [u1,MGR]
  rw [MachineState.getReg_setReg_eq (by dc)]
  apply BVE
  rw [BitVec.toNat_setWidth,he,BVN (by have:=(s.getHalfword (W dp)).isLt;om)]
  have:=(s.getHalfword (W dp)).isLt
  om
 have hu1_reg:∀ x,x ≠ .x5 -> u1.getReg x=s.getReg x:=fun x hx => by
  simp only [u1,MGR]
  exact MachineState.getReg_setReg_ne s _ _ _ (Ne.symm hx)
 have hu1_mem:∀ a,u1.getMem a=s.getMem a:=fun _ => rfl
 have hcS:CodeAt im (pc+W 8) spCode:=by
  have hc':=CodeAt.sub hc 2 1 (by dc)
  have heq:((tabCode.take 26).drop 2).take 1=spCode:=by dc
  rwa [heq] at hc'
 let u2:=spBlock.res.st.toState u1 (spBlock.res.pc.eval u1+((pc+W 8) - 0x1000#64))
 have hrS:SafeSteps im u1 1 1 u2:=symRun_safe_reloc (spBlockRaw.trans (show some spBlockRaw.res = some spBlock.res from rfl)) (by dc) hcS u1 hu1_pc trivial
 have hu2_pc:u2.pc=pc+W 12:=by
  simp only [u2,SPC,spBlock.res,E.eval];exact bv_reloc_off pc _ _ _ rfl
 have hu2_pres:RegsPreserved [.x2] u1 u2:=SymState.regsPreserved rfl u1 _
 have hu2_mem:∀ a,u2.getMem a=u1.getMem a:=SymState.memEq_of_nil rfl u1 _
 have hu2_x2:u2.getReg .x2=W (dp+2):=by
  simp only [u2,SGR,spBlock.res,RegFile.get,E.eval,BinOp.eval,
   hu1_reg .x2 (by dc),r.x2]
  exact bv_ofNat_add _ _
 have hu2_x10:u2.getReg .x10=W ptr :=
  (hu2_pres .x10 (by dc)).trans ((hu1_reg .x10 (by dc)).trans r.x10)
 have hfZ:fetch im u2=some (.base (.SW .x10 .x0 0#12)):=by
  rw [CodeAt.fetch_at hc 3 0x52023#32 (by dc) u2 (by rw [hu2_pc])];rfl
 have hrZ:=safeStep_sw hfZ (p:=ptr) (v:=0) (by rw [hu2_x10];exact BVZ _) rfl hp
  (by om) (Or.inl (by om))
 let u3:=(u2.setWord32 (W64 ptr) (BitVec.ofNat 32 0)).setPC (u2.pc+4)
 have hu3_pc:u3.pc=pc+W 16:=by show u2.pc+4=_;rw [hu2_pc,BitVec.add_assoc];rfl
 have hw3:Wrote s u3 ptr [0]:=by
  have h:=Wrote.one u2 hp (by om) (show 0 < 2 ^ 32 by dc)
  have hm2:∀ k,u2.getMem k=s.getMem k:=fun k => (hu2_mem k).trans (hu1_mem k)
  have h':Wrote s (u2.setWord32 (W64 ptr) (BitVec.ofNat 32 0)) ptr [0] :=
   ⟨h.cells,fun a ha hz ho => (h.out a ha hz ho).trans (w32_congr hm2 a),fun k hk => (h.keys k hk).trans (hm2 k)⟩
  exact h'.congr (fun _ => MGM)
 have hu3_reg:∀ x,u3.getReg x=u2.getReg x:=fun _ => rfl
 have hcA:CodeAt im (pc+W 16) rowACode:=by
  have hc':=CodeAt.sub hc 4 5 (by dc)
  have heq:((tabCode.take 26).drop 4).take 5=rowACode:=by dc
  rwa [heq] at hc'
 let u4:=rowABlock.res.st.toState u3 (rowABlock.res.pc.eval u3+((pc+W 16) - 0x1000#64))
 have hrA:SafeSteps im u3 5 5 u4:=symRun_safe_reloc (rowABlockRaw.trans (show some rowABlockRaw.res = some rowABlock.res from rfl)) (by dc) hcA u3 hu3_pc trivial
 have hu4_pc:u4.pc=pc+W 36:=by
  simp only [u4,SPC,rowABlock.res,E.eval];exact bv_reloc_off pc _ _ _ rfl
 have hu4_pres:RegsPreserved [.x6,.x7,.x10,.x28] u3 u4:=SymState.regsPreserved rfl u3 _
 have hu4_mem:∀ a,u4.getMem a=u3.getMem a:=SymState.memEq_of_nil rfl u3 _
 have hs_u3:∀ x,x ≠ .x2 -> x ≠ .x5 -> u3.getReg x=s.getReg x:=fun x h2 h5 =>
  (hu3_reg x).trans ((hu2_pres x (by simp [h2])).trans (hu1_reg x h5))
 have hu4_x10:u4.getReg .x10=W (ptr+4):=by
  simp only [u4,SGR,rowABlock.res,RegFile.get,E.eval,BinOp.eval,hu3_reg,hu2_x10]
  exact bv_ofNat_add _ _
 have hu4_x7:u4.getReg .x7=W (w - 1):=by
  simp only [u4,SGR,rowABlock.res,RegFile.get,E.eval]
  rw [hs_u3 .x12 (by dc) (by dc),r.x12]
 have hu4_x6:u4.getReg .x6=W 13760:=by
  simp only [u4,SGR,rowABlock.res,RegFile.get,E.eval]
 have hu4_x28:u4.getReg .x28=W 0:=by
  simp only [u4,SGR,rowABlock.res,RegFile.get,E.eval]
 have hu4_keep:∀ x,x ≠ .x2 -> x ≠ .x5 -> x ≠ .x6 -> x ≠ .x7 -> x ≠ .x10 -> x ≠ .x28 -> u4.getReg x=s.getReg x :=
  fun x h2 h5 h6 h7 h10 h28 => (hu4_pres x (by simp [h6,h7,h10,h28])).trans (hs_u3 x h2 h5)
 have hu4_x5:u4.getReg .x5=W e :=
  (hu4_pres .x5 (by dc)).trans ((hu3_reg .x5).trans ((hu2_pres .x5 (by dc)).trans hu1_x5))
 have hcr:CellRegs u4 m e 0 13760 (w - 1) (ptr+4) :=
  ⟨hu4_x5,hu4_x28,hu4_x6,hu4_x7,hu4_x10,
   (hu4_keep .x13 (by dc) (by dc) (by dc) (by dc) (by dc) (by dc)).trans r.x13,
   (hu4_keep .x30 (by dc) (by dc) (by dc) (by dc) (by dc) (by dc)).trans r.x30,
   (hu4_keep .x31 (by dc) (by dc) (by dc) (by dc) (by dc) (by dc)).trans r.x31⟩
 have he16:e < 2 ^ 16:=by rw [← he];exact (s.getHalfword (W dp)).isLt
 obtain ⟨u5,hrC,hu5_pc,hw5,hu5_x10,hu5_pres⟩ :=
  fg_cell_loop hc hm1 hm (w - 1) e 0 13760 (ptr+4) u4 (by om) hu4_pc hcr he16 (by dc) (by dc)
   (by om) (by om)
 have hcT:CodeAt im (pc+W 92) tailCode:=by
  have hc':=CodeAt.sub hc 23 2 (by dc)
  have heq:((tabCode.take 26).drop 23).take 2=tailCode:=by dc
  rwa [heq] at hc'
 let u6:=tailBlock.res.st.toState u5 (tailBlock.res.pc.eval u5+((pc+W 92) - 0x1000#64))
 have hrT:SafeSteps im u5 2 2 u6:=symRun_safe_reloc (tailBlockRaw.trans (show some tailBlockRaw.res = some tailBlock.res from rfl)) (by dc) hcT u5 hu5_pc trivial
 have hu6_pres:RegsPreserved [.x14] u5 u6:=SymState.regsPreserved rfl u5 _
 have hu6_mem:∀ a,u6.getMem a=u5.getMem a:=SymState.memEq_of_nil rfl u5 _
 have hu5_keep:∀ x,x ≠ .x2 -> x ≠ .x5 -> x ≠ .x6 -> x ≠ .x7 -> x ≠ .x10 -> x ≠ .x28 -> x ≠ .x29 ->
     u5.getReg x=s.getReg x:=fun x h2 h5 h6 h7 h10 h28 h29 =>
  (hu5_pres x (by simp [h5,h6,h7,h10,h28,h29])).trans (hu4_keep x h2 h5 h6 h7 h10 h28)
 have hu5_x14:u5.getReg .x14=W k :=
  (hu5_keep .x14 (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc)).trans r.x14
 have hu6_x14:u6.getReg .x14=W (k - 1):=by
  simp only [u6,SGR,tailBlock.res,RegFile.get,E.eval,BinOp.eval,hu5_x14]
  rw [show k=(k - 1)+1 by om,Nat.add_sub_cancel]
  exact bv_add_neg_one (by om)
 have hu6_pc:u6.pc=if k=1 then pc+W 100 else pc+W 4:=by
  simp only [u6,SPC,tailBlock.res,E.eval,CmpOp.eval,BinOp.eval,hu5_x14]
  rw [show W k=W ((k - 1)+1) by congr 1;om,bv_add_neg_one (by om),bne_W _ (by om)]
  by_cases hk1:k - 1=0
  · rw [if_pos (show k=1 by om),if_neg (show ¬ (decide (k - 1 ≠ 0)=true) by simp [hk1])]
    exact bv_reloc_off pc _ _ _ rfl
  · rw [if_neg (show ¬ k=1 by om),if_pos (show decide (k - 1 ≠ 0)=true by simp [hk1])]
    exact bv_reloc_off pc _ _ _ rfl
 have hu6_keep:∀ x,x ≠ .x2 -> x ≠ .x5 -> x ≠ .x6 -> x ≠ .x7 -> x ≠ .x10 -> x ≠ .x14 -> x ≠ .x28 -> x ≠ .x29 ->
     u6.getReg x=s.getReg x:=fun x h2 h5 h6 h7 h10 h14 h28 h29 =>
  (hu6_pres x (by simp [h14])).trans (hu5_keep x h2 h5 h6 h7 h10 h28 h29)
 refine ⟨u6,SafeSteps.of_eq (((((hrL.trans hrS).trans hrZ).trans hrA).trans hrC).trans hrT) (by om) (by om),
  hu6_pc,?_,⟨?_,?_,?_,?_,hu6_x14,?_,?_⟩,?_⟩
 · have hw4:Wrote s u4 ptr [0]:=hw3.congr hu4_mem
   have h:=hw4.append (by simpa using hw5) hp (by simp [cellsFrom_length];om)
   have h':=h.congr hu6_mem
   simpa [rowCells] using h'
 · rw [hu6_pres .x2 (by dc),hu5_pres .x2 (by dc),hu4_pres .x2 (by dc),hu3_reg,hu2_x2]
 · rw [hu6_pres .x10 (by dc),hu5_x10];congr 1;om
 · exact (hu6_keep .x12 (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc)
    (by dc)).trans r.x12
 · exact (hu6_keep .x13 (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc)
    (by dc)).trans r.x13
 · exact (hu6_keep .x30 (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc)
    (by dc)).trans r.x30
 · exact (hu6_keep .x31 (by dc) (by dc) (by dc) (by dc) (by dc) (by dc) (by dc)
    (by dc)).trans r.x31
 · intro x hx
   simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hx
   obtain ⟨h2,h5,h6,h7,h10,h14,h28,h29⟩:=hx
   exact hu6_keep x h2 h5 h6 h7 h10 h14 h28 h29
private theorem fg_rows_run {im:Image} {pc:Word} (hc:CodeAt im pc (tabCode.take 26))
    {m w:Nat} (hm1:1 ≤ m) (hm:m < 16) (hw:2 ≤ w) :
    ∀ (ds:List Nat) (s:MachineState) (dp ptr:Nat),
     1 ≤ ds.length -> ds.length ≤ 9 -> s.pc=pc+W 4 -> RowRegs s m w dp ptr ds.length ->
     dp % 2=0 -> VM_HI ≤ dp -> dp+2*ds.length ≤ MEMORY_BYTES ->
     (∀ i < ds.length,(s.getHalfword (W (dp+2*i))).toNat=ds.getD i 0) ->
     ptr % 4=0 -> ptr+4*w*ds.length ≤ VM_LO -> ptr+4*w*(ds.length - 1) ≤ dp - dp % 4 ->
     ∃ t,SafeSteps im s (ds.length*(10+14*(w - 1))) (ds.length*(10+20*(w - 1))) t /\
      t.pc=pc+W 100 /\ Wrote s t ptr (ds.flatMap (rowCells m w)) /\
      RowRegs t m w (dp+2*ds.length) (ptr+4*w*ds.length) 0 /\
      RegsPreserved [.x2,.x5,.x6,.x7,.x10,.x14,.x28,.x29] s t:=by
 have hmem:=mem24
 have hvl:VM_LO=0xf80000:=rfl
 intro ds
 induction ds with
 | nil => intro _ _ _ h;simp at h
 | cons e rest ih =>
  intro s dp ptr _ hlen hpc r hd2 hdlo hdz hdesc hp hz hsep
  simp only [List.length_cons] at hlen hdz hz hsep r hdesc ⊢
  obtain ⟨u,hru,hupc,hwu,ru,hupres⟩ :=
   fg_row_run hc hm1 hm hw s hpc r (by om) hlen hd2 hdlo (by om)
    (by simpa using hdesc 0 (by om)) hp (by nlinarith)
  by_cases hrest:rest=[]
  · subst hrest
    simp only [List.length_nil,Nat.zero_add,if_pos] at hupc ru ⊢
    refine ⟨u,SafeSteps.of_eq hru (by om) (by om),by simpa using hupc,by simpa using hwu,
     by simpa using ru,hupres⟩
  · have hl:1 ≤ rest.length:=by
     cases rest with
     | nil => exact absurd rfl hrest
     | cons _ _ => simp
    rw [if_neg (by om)] at hupc
    have hdesc':∀ i < rest.length,(u.getHalfword (W (dp+2+2*i))).toNat=rest.getD i 0:=by
     intro i hi
     have h:=hdesc (i+1) (by om)
     rw [show dp+2*(i+1)=dp+2+2*i by om,List.getD_cons_succ] at h
     rw [← h,half_w32 u (by om) (by om),half_w32 s (by om) (by om)]
     have hw4:4*w ≤ 4*w*rest.length:=Nat.le_mul_of_pos_right _ (by om)
     have hl1:4*w*(rest.length+1 - 1)=4*w*rest.length:=by rw [Nat.add_sub_cancel]
     rw [hwu.out _ (by om) (by om) (Or.inr (by
      rw [rowCells_length m w e (by om)]
      have:dp - dp % 4 ≤ dp+2+2*i - (dp+2+2*i) % 4:=by om
      om))]
    have ru':RowRegs u m w (dp+2) (ptr+4*w) rest.length:=by simpa using ru
    have hsep':ptr+4*w+4*w*(rest.length - 1) ≤ dp+2 - (dp+2) % 4:=by
     have e1:4*w*(rest.length+1 - 1)=4*w+4*w*(rest.length - 1):=by
      rw [show rest.length+1 - 1=(rest.length - 1)+1 by om,Nat.mul_add,Nat.mul_one];ring
     have:dp - dp % 4 ≤ dp+2 - (dp+2) % 4:=by om
     om
    obtain ⟨t,hrt,htpc,hwt,rt,htpres⟩ :=
     ih u (dp+2) (ptr+4*w) hl (by om) hupc ru' (by om) (by om) (by om) hdesc' (by om)
      (by nlinarith) hsep'
    refine ⟨t,SafeSteps.of_eq (hru.trans hrt) (by ring) (by ring),htpc,?_,?_,?_⟩
    · have h:=hwu.append (by rw [rowCells_length m w e (by om)];exact hwt) hp
       (by rw [rowCells_length m w e (by om),List.length_flatMap]
           simp only [rowCells_length m w _ (by om),List.map_const',List.sum_replicate,smul_eq_mul]
           nlinarith)
      simpa using h
    · have e1:dp+2+2*rest.length=dp+2*(rest.length+1):=by ring
      have e2:ptr+4*w+4*w*rest.length=ptr+4*w*(rest.length+1):=by ring
      rw [← e1,← e2];exact rt
    · exact hupres.trans htpres (fun _ h => h) (fun _ h => h)
theorem fg_boot_run (s:MachineState) (hpc:s.pc=0x1000#64) (hx2:s.getReg .x2=0xffffb8#64)
    (hdesc:∀ i < 9,(s.getHalfword (W (0xffffb8+2*i))).toNat=descOdd.getD i 0) :
    ∃ t,SafeSteps s54KgImage s 5390 7658 t /\ t.pc=S54_PC_boot_ms_row /\
     t.getReg .x2=0xffffca#64 /\ DataAt (paddedFoldTable (row91 3)) 0x3900 t /\
     (∀ k:Word,k.toNat < 0x3900 \/ 0x3f10 ≤ k.toNat -> t.getMem k=s.getMem k):=by
 have hmem:=mem24
 have hvl:VM_LO=0xf80000:=rfl
 have hc0:CodeAt s54KgImage 0x1000#64 fgProCode:=CodeAt.sub codeAt_boot_fg 0 6 (by dc)
 let u0:=fgProBlock.res.st.toState s (fgProBlock.res.pc.eval s+(0x1000#64 - 0x1000#64))
 have hr0:SafeSteps s54KgImage s 6 6 u0:=symRun_safe_reloc fgProBlock (by dc) hc0 s hpc trivial
 have hu0_pc:u0.pc=0x1018#64:=by simp only [u0,SPC,fgProBlock.res,E.eval];rfl
 have hu0_pres:RegsPreserved [.x10,.x12,.x13,.x30,.x31] s u0:=SymState.regsPreserved rfl s _
 have hu0_mem:∀ a,u0.getMem a=s.getMem a:=SymState.memEq_of_nil rfl s _
 have hcP:CodeAt s54KgImage (0x1018#64+W 0) proCode:=by
  have hc':=CodeAt.sub codeAt_tab26 0 1 (by dc)
  have heq:((tabCode.take 26).drop 0).take 1=proCode:=by dc
  rwa [heq] at hc'
 let u1:=proBlock.res.st.toState u0 (proBlock.res.pc.eval u0+((0x1018#64+W 0) - 0x1000#64))
 have hrP:SafeSteps s54KgImage u0 1 1 u1 :=
  symRun_safe_reloc (proBlockRaw.trans (show some proBlockRaw.res = some proBlock.res from rfl)) (by dc) hcP u0 (by rw [hu0_pc];rfl) trivial
 have hu1_pc:u1.pc=0x1018#64+W 4:=by
  simp only [u1,SPC,proBlock.res,E.eval];exact bv_reloc_off 0x1018#64 _ _ _ rfl
 have hu1_pres:RegsPreserved [.x14] u0 u1:=SymState.regsPreserved rfl u0 _
 have hu1_mem:∀ a,u1.getMem a=u0.getMem a:=SymState.memEq_of_nil rfl u0 _
 have r1:RowRegs u1 7 43 0xffffb8 0x3900 descOdd.length:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hu1_pres .x2 (by dc),hu0_pres .x2 (by dc),hx2]
  · rw [hu1_pres .x10 (by dc)];simp only [u0,SGR,fgProBlock.res,RegFile.get,E.eval]
  · rw [hu1_pres .x12 (by dc)];simp only [u0,SGR,fgProBlock.res,RegFile.get,E.eval]
  · rw [hu1_pres .x13 (by dc)];simp only [u0,SGR,fgProBlock.res,RegFile.get,E.eval]
  · simp only [u1,SGR,proBlock.res,RegFile.get,E.eval];dc
  · rw [hu1_pres .x30 (by dc)];simp only [u0,SGR,fgProBlock.res,RegFile.get,E.eval]
  · rw [hu1_pres .x31 (by dc)];simp only [u0,SGR,fgProBlock.res,RegFile.get,E.eval]
 have hdesc1:∀ i < descOdd.length,(u1.getHalfword (W (0xffffb8+2*i))).toNat=descOdd.getD i 0:=by
  intro i hi
  unfold MachineState.getHalfword
  rw [hu1_mem,hu0_mem]
  exact hdesc i hi
 obtain ⟨u2,hrR,hu2_pc,hw2,r2,-⟩ :=
  fg_rows_run codeAt_tab26 (m:=7) (w:=43) (by dc) (by dc) (by dc) descOdd u1 0xffffb8 0x3900
   (by dc) (by dc) hu1_pc r1 (by dc) (by dc) (by dc) hdesc1 (by dc) (by dc) (by dc)
 have hfZ:fetch s54KgImage u2=some (.base (.SW .x10 .x0 0#12)):=by
  rw [CodeAt.fetch_at codeAt_tab26 25 0x52023#32 (by dc) u2 (by rw [hu2_pc])];rfl
 have hrZ:=safeStep_sw hfZ (p:=0x3900+4*43*9) (v:=0)
  (by rw [r2.x10];exact BVZ _) rfl (by dc) (by dc) (Or.inl (by dc))
 let u3:=(u2.setWord32 (W (0x3900+4*43*9)) (BitVec.ofNat 32 0)).setPC (u2.pc+4)
 have hu3_pc:u3.pc=S54_PC_boot_ms_row:=by show u2.pc+4=_;rw [hu2_pc];rfl
 have hw3:Wrote u2 u3 (0x3900+4*43*9) [0] :=
  (Wrote.one u2 (by dc) (by dc) (show 0 < 2 ^ 32 by dc)).congr (fun _ => MGM)
 have hw12:Wrote s u2 0x3900 (descOdd.flatMap (rowCells 7 43)) :=
  ⟨hw2.cells,fun a ha hz ho => (hw2.out a ha hz ho).trans (w32_congr (fun k => (hu1_mem k).trans (hu0_mem k)) a),
   fun k hk => (hw2.keys k hk).trans ((hu1_mem k).trans (hu0_mem k))⟩
 have hlen:(descOdd.flatMap (rowCells 7 43)).length=9*43:=by
  rw [List.length_flatMap]
  simp only [rowCells_length 7 43 _ (by dc),List.map_const',List.sum_replicate,smul_eq_mul];rfl
 have hw:Wrote s u3 0x3900 (tabCells 7 43 descOdd):=by
  have h:=hw12.append (by rw [hlen,show 0x3900+4*(9*43)=0x3900+4*43*9 by ring];exact hw3)
   (by dc) (by rw [hlen];dc)
  simpa [tabCells] using h
 refine ⟨u3,SafeSteps.of_eq (((hr0.trans hrP).trans hrR).trans hrZ) (by dc) (by dc),hu3_pc,
  by change u2.getReg .x2=_;rw [r2.x2];rfl,?_,?_⟩
 · intro i hi
   rw [← tabWords_odd3] at hi ⊢
   exact dataAt_of_cells (t:=u3) hw.cells (by dc)
    (by rw [tabCells_length _ _ _ (by dc)];dc) i hi
 · intro k hk
   refine hw.keys k ?_
   rw [tabCells_length _ _ _ (by dc)]
   exact hk
namespace S54Dec
def stepPC (p:Word) (i:Nat):Word:=p+W64 (4*i)
def plain (w:BitVec 32) :=
 match decodeInstruction w with
 | none => true
 | some i => match classify i with
   | none => true
   | some m => !watch m

theorem plainTrace {xs:List (BitVec 32)} (e:xs.all plain=true)
 {s cfg p n σ}:Trace s cfg xs p n σ := by
 induction xs generalizing σ n p with
 | nil => cases n <;> trivial
 | cons w ws ih =>
   simp only [List.all_cons,Bool.and_eq_true] at e
   cases n with
   | zero => trivial
   | succ n =>
    rw [Trace]
    cases hd:decodeInstruction w with
    | none => trivial
    | some i =>
     simp only
     cases hc:classify i with
     | none => trivial
     | some m =>
       have b:=e.1
       simp only [plain,hd,hc,Bool.not_eq_true'] at b
       simp only [b,Bool.false_eq_true,↓reduceIte]
       split <;> first | trivial | exact ih e.2

theorem plainDrop {xs:List (BitVec 32)} (e:xs.all plain=true) (i:Nat)
 {s cfg p n σ}:Trace s cfg (xs.drop i) p n σ :=
 plainTrace (List.all_eq_true.mpr fun w h => List.all_eq_true.mp e w (List.mem_of_mem_drop h))
def walkSafe (code:List (BitVec 32)) (p:Word):Nat -> Nat -> SymState -> Option Result
 | 0,_,_ => none
 | fuel+1,i,st =>
  if i < code.length then
   match rawRunAux {} (code.drop i) (stepPC p i) 128 st with
   | some r =>
    if r.st.obl.isEmpty && symRunConstSafe {} (code.drop i) (stepPC p i) 128 st then
     match r.pc with
     | .c v =>
      let j:=(v.toNat - p.toNat) / 4
      if j=0 \/ code.length ≤ j then some r
      else if v=stepPC p j then
       match walkSafe code p fuel j r.st with
       | some t => some { t with steps:=r.steps+t.steps,cycles:=r.cycles+t.cycles }
       | none => none
      else none
     | _ => none
    else none
   | none => none
  else none
theorem walkSafe_sound {img:Image} {code:List (BitVec 32)} {p:Word}
    (hcode:CodeAt img p code) (s:MachineState) (fuel i:Nat) (st:SymState) (out:Result)
    (clean:code.all plain=true) (hw:walkSafe code p fuel i st=some out) :
    SafeSteps img (st.toState s (stepPC p i)) out.steps out.cycles (out.toState s):=by
 induction fuel generalizing i st out with
 | zero => simp [walkSafe] at hw
 | succ fuel ih =>
  rw [walkSafe] at hw
  split at hw <;> try contradiction
  rename_i hi
  split at hw <;> try contradiction
  rename_i r hr
  split at hw <;> try contradiction
  rename_i hcs
  simp only [Bool.and_eq_true] at hcs
  obtain ⟨ho,hsafe⟩:=hcs
  have hc:CodeAt img (stepPC p i) (code.drop i):=by
   have h:=CodeAt.sub hcode i (code.length - i) (by om)
   rw [← List.length_drop,List.take_length] at h
   exact h
  have steps:=(symRunAux_safe_sound {} img s (code.drop i) (stepPC p i) 128 st r hr hsafe (plainDrop clean i) hc (by
   have h:r.st.obl=[]:=by simpa using ho
   simp [h])).1
  split at hw <;> try contradiction
  rename_i v hv
  dsimp only at hw
  split at hw
  · cases hw;exact steps
  split at hw <;> try contradiction
  rename_i hp
  split at hw <;> try contradiction
  rename_i t ht
  cases hw
  have h:=ih _ _ _ ht
  have he:r.toState s=r.st.toState s (stepPC p ((v.toNat - p.toNat) / 4)):=by
   unfold Result.toState
   rw [hv];exact congrArg (r.st.toState s) hp
  rw [he] at steps
  exact steps.trans h
def seedVals:List Word :=
 [0x22205dd1c5c4749#64,0x8c007900a000da#64,0x3a0845130005000d#64,
  0x3604370538243907#64,0x7000320032003705#64]
def DataRegion (s:MachineState):Prop :=
 (∀ k < 5,s.getMem (W64 (0xffffc8+8*k))=seedVals.getD k 0) /\
 (∀ a:Word,0xfffd30 ≤ a.toNat -> a.toNat < 0xffffb8 -> s.getMem a=0#64)
def seed:SymState :=
 ⟨RegFile.init.set .x2 (.c 0xffffca#64),
  [(⟨none,0xffffc8#64⟩,.c 0x22205dd1c5c4749#64),
   (⟨none,0xffffd0#64⟩,.c 0x8c007900a000da#64),
   (⟨none,0xffffd8#64⟩,.c 0x3a0845130005000d#64),
   (⟨none,0xffffe0#64⟩,.c 0x3604370538243907#64),
   (⟨none,0xffffe8#64⟩,.c 0x7000320032003705#64)],[]⟩
theorem seed_eq (s:MachineState) (hpc:s.pc=S54_PC_boot_ms_row)
    (hsp:s.getReg .x2=0xffffca#64) (h:DataRegion s) :
    seed.toState s S54_PC_boot_ms_row=s:=by
 apply MachineState.ext' <;> try rfl
 · funext r
   cases r <;> first | rfl | exact hsp.symm
 · funext a
   change memEval s seed.mem a=s.getMem a
   change (if a=0xffffc8#64 then 0x22205dd1c5c4749#64 else
    if a=0xffffd0#64 then 0x8c007900a000da#64 else
    if a=0xffffd8#64 then 0x3a0845130005000d#64 else
    if a=0xffffe0#64 then 0x3604370538243907#64 else
    if a=0xffffe8#64 then 0x7000320032003705#64 else s.getMem a)=_
   split
   · subst a;exact (h.1 0 (by dc)).symm
   · split
     · subst a;exact (h.1 1 (by dc)).symm
     · split
       · subst a;exact (h.1 2 (by dc)).symm
       · split
         · subst a;exact (h.1 3 (by dc)).symm
         · split
           · subst a;exact (h.1 4 (by dc)).symm
           · rfl
 · exact hpc.symm
shrincs_block msTrace:=walkSafe CODE_boot_ms_row S54_PC_boot_ms_row 80 0 seed
private def fixedEntry (p:Addr × E):Bool :=
 match p with
 | (⟨none,a⟩,.c v) =>
  if 0xfffd30 ≤ a.toNat /\ a.toNat < 0xffffb8 then true
  else (List.range 5).any fun k => a == W64 (0xffffc8+8*k) && v == seedVals.getD k 0
 | _ => false
private def fixed (ws:SymMem):Bool:=ws.all fixedEntry
private theorem mem_fixed (ws:SymMem) (h:fixed ws=true) (s:MachineState) (hs:DataRegion s)
    (a:Word) :
    memEval s ws a=if a.toNat < 0xfffd30 \/ 0xffffb8 ≤ a.toNat then s.getMem a else memEval initialMachine ws a:=by
 induction ws with
 | nil =>
  rw [memEval_nil,memEval_nil]
  split
  · rfl
  · next hn => exact hs.2 a (by om) (by om)
 | cons p ps ih =>
  simp only [fixed,List.all_cons,Bool.and_eq_true] at h
  obtain ⟨⟨b,k⟩,e⟩:=p
  cases b <;> cases e <;> dsimp only [fixedEntry] at h <;> try exact absurd h.1 Bool.false_ne_true
  next v =>
   rw [memEval_cons,memEval_cons,ih h.2]
   change (if a=k then v else _)=if _ then _ else (if a=k then v else _)
   by_cases hk:0xfffd30 ≤ k.toNat /\ k.toNat < 0xffffb8
   · by_cases hl:a.toNat < 0xfffd30 \/ 0xffffb8 ≤ a.toNat
     · simp only [if_pos hl,if_neg (show a ≠ k from by intro he;subst a;om)]
     · simp only [if_neg hl]
   · have hseed:∃ i < 5,k=W64 (0xffffc8+8*i) /\ v=seedVals.getD i 0:=by
      have ha:=h.1
      rw [if_neg hk,List.any_eq_true] at ha
      obtain ⟨i,hi1,hi2⟩:=ha
      rw [List.mem_range] at hi1
      simp only [Bool.and_eq_true,beq_iff_eq] at hi2
      exact ⟨i,hi1,hi2.1,hi2.2⟩
     obtain ⟨i,hi,rfl,rfl⟩:=hseed
     have hkr:0xffffb8 ≤ (W64 (0xffffc8+8*i)).toNat:=by
      rw [BVN (by om)];om
     by_cases ha:a.toNat < 0xfffd30 \/ 0xffffb8 ≤ a.toNat
     · simp only [if_pos ha];split
       · subst a;exact (hs.1 i hi).symm
       · rfl
     · simp only [if_neg ha,if_neg (show a ≠ W64 (0xffffc8+8*i) from by intro he;subst a;om)]
private theorem fixed_end:fixed msTrace.res.st.mem=true:=by decide +kernel
private theorem rows_eq:∀ k < 80,
    memEval initialMachine msTrace.res.st.mem (W64 (0xfffd30+8*k)) =
     s54MsWords.getD k 0:=by decide +kernel
theorem boot_ms_row (s:MachineState) (hpc:s.pc=S54_PC_boot_ms_row)
    (hsp:s.getReg .x2=0xffffca#64) (h:DataRegion s) :
    ∃ t,SafeSteps s54KgImage s msTrace.res.steps msTrace.res.cycles t /\
     t.pc=S54_PC_ht_tree /\ t.getReg .x2=0xfffd30#64 /\
     t.getReg .x3=0x1000#64 /\ t.getReg .x8=48#64 /\
     S54MsTabAt t 0xfffd30#64 /\
     (∀ a:Word,a.toNat < 0xfffd30 \/ 0xffffb8 ≤ a.toNat -> t.getMem a=s.getMem a):=by
 have hst:=walkSafe_sound codeAt_boot_ms_row s 80 0 seed msTrace.res (by decide +kernel) msTrace
 have he:seed.toState s (stepPC S54_PC_boot_ms_row 0)=s:=seed_eq s hpc hsp h
 rw [he] at hst
 refine ⟨msTrace.res.toState s,hst,rfl,rfl,rfl,rfl,?_,?_⟩
 · intro i hi
   have hv:¬ ((W64 (0xfffd30+8*i)).toNat < 0xfffd30 \/
       0xffffb8 ≤ (W64 (0xfffd30+8*i)).toNat):=by
    rw [BVN (by om)];om
   rw [bv_ofNat_add]
   exact (mem_fixed _ fixed_end s h _).trans ((if_neg hv).trans (rows_eq i hi))
 · intro a ha
   exact (mem_fixed _ fixed_end s h a).trans (if_pos ha)
end S54Dec
theorem s54KgData_words:∀ i < 9,
    bytesToWordLE ((s54KgData.drop (8*i)).take 8) =
     ([0x5000400020000#64,0x2559e74902580f77#64,0x22205dd1c5c4749#64,
      0x8c007900a000da#64,0x3a0845130005000d#64,0x3604370538243907#64,
      0x7000320032003705#64,
      0xd2f581f1dfa668aa#64,0x39ca44caa1947b60#64]:List Word).getD i 0:=by decide +kernel
theorem s54Kg_desc_halves:∀ i < 9,
    ((initialMachine.writeBytesAsWords 0xffffb8#64 s54KgData).getHalfword (W (0xffffb8+2*i))).toNat =
     descOdd.getD i 0:=by decide +kernel
theorem natKgInit_fold (sk:SecretKey):natKgInit sk =
    ((RodInit.dataSt 0xffffb8 s54KgData).writeBytesAsWords (W64 0) (bytes sk)).setReg .x2
     (W64 0xffffb8):=by
 unfold natKgInit
 rfl
theorem s54Kg_init (sk:SecretKey):let s:=natKgInit sk
    s.pc=0x1000#64 /\ s.getReg .x2=0xffffb8#64 /\ SkSeedInMem s (skSeedOf sk) /\
    (∀ i < 9,(s.getHalfword (W (0xffffb8+2*i))).toNat=descOdd.getD i 0) /\
    S54Dec.DataRegion s /\
    s.getMem 0xfffff0#64=W64 (htRoot 3 % 2 ^ 64) /\
    s.getMem 0xfffff8#64=W64 (htRoot 3 / 2 ^ 64) /\
    (∀ a:Word,32 ≤ a.toNat -> a.toNat < 0xffffb8 -> s.getMem a=0#64):=by
 rw [natKgInit_fold]
 set d:=RodInit.dataSt 0xffffb8 s54KgData with hd
 have m:∀ a,((d.writeBytesAsWords (W64 0) (bytes sk)).setReg .x2 (W64 0xffffb8)).getMem a =
     (d.writeBytesAsWords (W64 0) (bytes sk)).getMem a:=fun _ => rfl
 have hne:∀ a:Word,32 ≤ a.toNat -> (d.writeBytesAsWords (W64 0) (bytes sk)).getMem a=d.getMem a :=
  fun a ha => RodInit.load_ne _ 0 32 _ _ (RodInit.len_bytes sk) (by dc) (.inr ha)
 have hdata:∀ i < 9,d.getMem (W64 (0xffffb8+8*i)) =
     bytesToWordLE ((s54KgData.drop (8*i)).take 8):=fun i hi =>
  RodInit.load_word s54KgData i 0xffffb8 initialMachine (by rw [s54Kg_dataLen];dc) (by rw [s54Kg_dataLen];om)
 refine ⟨by simp only [hd,MachineState.pc_setReg,MachineState.pc_writeBytesAsWords];rfl,
  MachineState.getReg_setReg_eq (by dc),
  ⟨(m _).trans ((RodInit.load_bytes _ 0 sk rfl (by dc) 2 (by dc)).trans (RodInit.seed_lo sk)),
   (m _).trans ((RodInit.load_bytes _ 0 sk rfl (by dc) 3 (by dc)).trans (RodInit.seed_hi sk))⟩,
  ?_,?_,?_,?_,?_⟩
 · intro i hi
   unfold MachineState.getHalfword
   have ha:(W (0xffffb8+2*i)).toNat=0xffffb8+2*i:=BVN (by om)
   rw [m,hne _ (by rw [align_toNat (by om)];om)]
   exact s54Kg_desc_halves i hi
 · refine ⟨fun k hk => ?_,fun a h1 h2 => ?_⟩
   · have e:0xffffc8+8*k=0xffffb8+8*(2+k):=by om
     rw [e,m,hne _ (by rw [BVN (by om)];om),hdata (2+k) (by om),s54KgData_words (2+k) (by om)]
     rcases (by om:k=0 \/ k=1 \/ k=2 \/ k=3 \/ k=4) with rfl | rfl | rfl | rfl | rfl <;> rfl
   · rw [m,hne a (by om)]
     exact RodInit.load_ne initialMachine 0xffffb8 72 s54KgData a s54Kg_dataLen (by dc) (.inl h2)
 · rw [show (0xfffff0#64:Word)=W64 (0xffffb8+8*7) by dc,
    m,hne _ (by dc),hdata 7 (by dc),s54KgData_words 7 (by dc)]
   dc
 · rw [show (0xfffff8#64:Word)=W64 (0xffffb8+8*8) by dc,
    m,hne _ (by dc),hdata 8 (by dc),s54KgData_words 8 (by dc)]
   dc
 · intro a h1 h2
   rw [m,hne a h1]
   exact RodInit.load_ne initialMachine 0xffffb8 72 s54KgData a s54Kg_dataLen (by dc) (.inl h2)
theorem s54Kg_start (sk:SecretKey) :
    ∃ u,SafeSteps s54KgImage (natKgInit sk) (5390+S54Dec.msTrace.res.steps) (7658+S54Dec.msTrace.res.cycles) u /\
     u.pc=S54_PC_ht_tree /\ u.getReg .x2=0xfffd30#64 /\
     u.getReg .x3=0x1000#64 /\ u.getReg .x8=48#64 /\
     SkSeedInMem u (skSeedOf sk) /\ S54MsTabAt u 0xfffd30#64 /\
     DataAt (paddedFoldTable (row91 3)) 0x3900 u /\
     u.getMem 0xfffff0#64=W64 (htRoot 3 % 2 ^ 64) /\
     u.getMem 0xfffff8#64=W64 (htRoot 3 / 2 ^ 64) /\
     (∀ a:Word,32 ≤ a.toNat -> a.toNat < 0x3900 -> u.getMem a=0#64) /\
     (∀ a:Word,0x3f10 ≤ a.toNat -> a.toNat < 0xfffd30 -> u.getMem a=0#64):=by
 obtain ⟨hpc,hx2,hsk,hdesc,hreg,hr0,hr1,hzero⟩:=s54Kg_init sk
 obtain ⟨t1,hrt1,ht1_pc,ht1_x2,hfold,hmem1⟩:=fg_boot_run (natKgInit sk) hpc hx2 hdesc
 have hreg1:S54Dec.DataRegion t1:=⟨fun k hk =>
  (hmem1 _ (Or.inr (by rw [BVN (by om)];om))).trans (hreg.1 k hk),
  fun a h1 h2 => (hmem1 a (Or.inr (by om))).trans (hreg.2 a h1 h2)⟩
 obtain ⟨u,hrt2,hupc,ux2,ux3,ux8,hmstab,hmem2⟩ :=
  S54Dec.boot_ms_row t1 ht1_pc ht1_x2 hreg1
 have hmem0:∀ a:Word,(a.toNat < 0x3900 \/ (0x3f10 ≤ a.toNat /\ a.toNat < 0xfffd30)) \/ 0xffffb8 ≤ a.toNat ->
     u.getMem a=(natKgInit sk).getMem a:=fun a ha => by
  have ha2:a.toNat < 0xfffd30 \/ 0xffffb8 ≤ a.toNat:=by om
  have ha1:a.toNat < 0x3900 \/ 0x3f10 ≤ a.toNat:=by om
  exact (hmem2 a ha2).trans (hmem1 a ha1)
 refine ⟨u,hrt1.trans hrt2,hupc,ux2,ux3,ux8,
  ⟨(hmem0 _ (Or.inl (Or.inl (by dc)))).trans hsk.1,
   (hmem0 _ (Or.inl (Or.inl (by dc)))).trans hsk.2⟩,
  hmstab,?_,
  (hmem0 _ (Or.inr (by dc))).trans hr0,
  (hmem0 _ (Or.inr (by dc))).trans hr1,
  fun a h1 h2 => (hmem0 a (Or.inl (Or.inl h2))).trans (hzero a h1 (by om)),
  fun a h1 h2 => (hmem0 a (Or.inl (Or.inr ⟨h1,h2⟩))).trans (hzero a (by om) (by om))⟩
 intro i hi
 have hlen:(paddedFoldTable (row91 3)).length=1552:=by rw [← tabWords_odd3,wordsLE_length',pairWords_length,tabCells_length _ _ _ (by dc)];rfl
 rw [hmem2 _ (Or.inl (by rw [BVN (by om)];om))]
 exact hfold i hi
end ShrincsGolfCandidate.S2769.Machine.S54Kg
end
section
set_option Elab.async false
section S54KgSrSortBlk
namespace ShrincsGolfCandidate.S2769.Machine.S54Kg.Tw
open ShrincsGolfCandidate.S2769.Machine.Sr
 (Srt mrg mrg_nil_left mrg_nil_right mrg_cons mrg_perm mrg_length mrg_srt
  Runs runs_one tw tw_mem tw_iff Dup tw_iff_dup dup_iff_count exists_dup_iff
  CODE_sort ad Arr keyAt)
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
set_option maxRecDepth 8000
abbrev ss (i n:Nat):List (BitVec 32):=(CODE_sort.drop i).take n
namespace Compact
def CODE_sort:List (BitVec 32):=[
 0x3c9613#32,0x10060063#32,0x50293#32,0xc50333#32,0xd2b023#32,0x1868693#32,0x828293#32,0xfe62eae3#32,0x800713#32,0x8c77e63#32,0x293#32,0xe287b3#32,
 0xc7e463#32,0x60793#32,0xe78833#32,0xc86463#32,0x60813#32,0x550333#32,0x558e33#32,0x80293#32,0x10586b3#32,0xf503b3#32,0x38793#32,0x1050833#32,
 0x33e83#32,0x3bf03#32,0x2f37863#32,0x303f063#32,0xeb883#32,0xf3f83#32,0x1f8ea63#32,0x1f89e63#32,0x8eb883#32,0x8f3f83#32,0x11fe863#32,0x1de3023#32,
 0x830313#32,0xc0006f#32,0x1ee3023#32,0x838393#32,0x8e0e13#32,0xfade6ee3#32,0xf8c2e2e3#32,0x50293#32,0x58513#32,0x28593#32,0x171713#32,0xf69ff06f#32,
 0x893#32,0xc50633#32,0xff860613#32,0x2c57c63#32,0x53e83#32,0x853f03#32,0x850513#32,0xeb283#32,0xf3303#32,0xfe6294e3#32,0x8eb283#32,0x8f3303#32,
 0xfc629ee3#32,0x100893#32,0x11e8b23#32,0x11f0b23#32,0xfcdff06f#32,0x8067#32]
end Compact
def SortBody (image:Image) (b:Word):Prop :=
 CodeAt image b CODE_sort \/ CodeAt image b Compact.CODE_sort
theorem SortBody.piece {image:Image} {b:Word} (hc:SortBody image b) (i n:Nat)
    (h:i+n ≤ CODE_sort.length /\ i+n ≤ Compact.CODE_sort.length /\ ss i n=(Compact.CODE_sort.drop i).take n) :
    CodeAt image (ad b i) (ss i n):=by
 rcases hc with h0 | h0
 · exact CodeAt.sub h0 i n h.1
 · rw [h.2.2]
   exact CodeAt.sub h0 i n h.2.1
shrincs_block bA:=rawRun {} (ss 0 2) 0x1000#64 9
shrincs_block bB:=rawRun {} (ss 2 2) 0x1000#64 2
shrincs_block bF:=rawRun {} (ss 4 4) 0x1000#64 9
shrincs_block bG:=rawRun {} (ss 8 1) 0x1000#64 1
shrincs_block bP:=rawRun {} (ss 9 1) 0x1000#64 9
shrincs_block bP2:=rawRun {} (ss 10 1) 0x1000#64 1
shrincs_block bR1:=rawRun {} (ss 11 2) 0x1000#64 9
shrincs_block bR2:=rawRun {} (ss 13 1) 0x1000#64 1
shrincs_block bR3:=rawRun {} (ss 14 2) 0x1000#64 9
shrincs_block bR4:=rawRun {} (ss 16 1) 0x1000#64 1
shrincs_block bR5:=rawRun {} (ss 17 7) 0x1000#64 7
shrincs_block bS1:=rawRun {} (ss 24 3) 0x1000#64 9
shrincs_block bS2:=rawRun {} (ss 27 1) 0x1000#64 9
shrincs_block bS3:=rawRun {} (ss 28 3) 0x1000#64 9
shrincs_block bS4:=rawRun {} (ss 31 1) 0x1000#64 9
shrincs_block bS5:=rawRun {} (ss 32 3) 0x1000#64 9
shrincs_block bL:=rawRun {} (ss 35 3) 0x1000#64 3
shrincs_block bQ:=rawRun {} (ss 40 2) 0x1000#64 9
shrincs_block bRt:=rawRun {} (ss 38 4) 0x1000#64 9
shrincs_block bE:=rawRun {} (ss 42 1) 0x1000#64 9
shrincs_block bW:=rawRun {} (ss 43 5) 0x1000#64 5
shrincs_block bT0:=rawRun {} (ss 48 5) 0x1000#64 5
shrincs_block bT1:=rawRun {} (ss 53 1) 0x1000#64 9
shrincs_block bT2:=rawRun {} (ss 54 6) 0x1000#64 9
shrincs_block bT3:=rawRun {} (ss 60 3) 0x1000#64 9
shrincs_block bT4:=rawRun { noAlias:=true } (ss 63 8) 0x1000#64 8
variable {image:Image} {b:Word}
structure Stp (image:Image) (b:Word) (n p:Nat) (cl:List Reg) (s t:MachineState):Prop where
 run:SafeSteps image s n n t
 pc:t.pc=ad b p
 regs:RegsPreserved cl s t
abbrev Ok (a:Word):Prop:=safeAccessValid a 8=true
theorem pcT {b off x y:Word} {c:Bool} {P:Prop} [Decidable P] {p q:Nat} (h:c=true <-> P) (hx:off+(x - 0x1000#64)=W64 (4*p))
    (hy:off+(y - 0x1000#64)=W64 (4*q)):(if c=true then x else y)+(b+off - 0x1000#64)=ad b (if P then p else q):=by
 by_cases hp:P
 · rw [if_pos (h.mpr hp),if_pos hp];exact bv_reloc_off _ _ _ _ hx
 · rw [if_neg (fun e => hp (h.mp e)),if_neg hp];exact bv_reloc_off _ _ _ _ hy
theorem pcF {b off x y:Word} {c:Bool} {P:Prop} [Decidable P] {p q:Nat} (h:c=true <-> ¬ P) (hx:off+(x - 0x1000#64)=W64 (4*q))
    (hy:off+(y - 0x1000#64)=W64 (4*p)):(if c=true then x else y)+(b+off - 0x1000#64)=ad b (if P then p else q):=by
 by_cases hp:P
 · rw [if_neg (fun e => h.mp e hp),if_pos hp];exact bv_reloc_off _ _ _ _ hy
 · rw [if_pos (h.mpr hp),if_neg hp];exact bv_reloc_off _ _ _ _ hx
theorem cU (x y:Word):x.ult y=true <-> x.toNat < y.toNat:=by simp [BitVec.ult]
theorem cV (x y:Word):(!x.ult y)=true <-> ¬ x.toNat < y.toNat:=by simp [BitVec.ult]
theorem cE (x y:Word):(x == y)=true <-> x=y:=by simp
theorem cN (x y:Word):(x != y)=true <-> ¬ x=y:=by simp
local macro "kg_sr_c" : tactic => `(tactic| first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)
theorem sA (hc:CodeAt image b CODE_sort) (s:MachineState) (hpc:s.pc=ad b 0) :
    ∃ t,Stp image b 2 (if s.getReg .x25 <<< 3=0#64 then 71 else 2) [.x12] s t /\
     t.getReg .x12=s.getReg .x25 <<< 3 /\
     ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc bA rfl (CodeAt.sub hc 0 2 (by dc)) s hpc (by trivial),?_,SymState.regsPreserved rfl s _⟩,
  (rfl),SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [bA.res,E.eval];exact pcT (by kg_sr_c) rfl rfl
theorem sB (hc:SortBody image b) (s:MachineState) (hpc:s.pc=ad b 2) :
    ∃ t,Stp image b 2 4 [.x5,.x6] s t /\
     t.getReg .x5=s.getReg .x10 /\
     t.getReg .x6=s.getReg .x10+s.getReg .x12 /\
     ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc bB rfl (SortBody.piece hc 2 2 (by dc)) s hpc (by trivial),?_,SymState.regsPreserved rfl s _⟩,
  (rfl),(rfl),SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [bB.res,E.eval];exact bv_reloc_off _ _ _ _ rfl
theorem sF (hc:SortBody image b) (s:MachineState) (hpc:s.pc=ad b 4) (h:Ok (s.getReg .x5)) :
    ∃ t,Stp image b 4 (if (s.getReg .x5+8#64).toNat < (s.getReg .x6).toNat then 4 else 8) [.x5,.x13] s t /\
     t.getReg .x5=s.getReg .x5+8#64 /\
     t.getReg .x13=s.getReg .x13+24#64 /\
     ∀ a,t.getMem a=if a=s.getReg .x5 then s.getReg .x13 else s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc bF rfl (SortBody.piece hc 4 4 (by dc)) s hpc (by simp only [Result.obligsSafe,bF.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BVZ];exact h),?_,SymState.regsPreserved rfl s _⟩,
  (rfl),(rfl),fun a => by simp only [SGM,bF.res,memEval,Addr.eval,E.eval,BVZ]⟩
 rw [SPC];dsimp only [bF.res,E.eval];exact pcT (by kg_sr_c) rfl rfl
theorem sG (hc:SortBody image b) (s:MachineState) (hpc:s.pc=ad b 8) :
    ∃ t,Stp image b 1 9 [.x14] s t /\
     t.getReg .x14=8#64 /\
     ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc bG rfl (SortBody.piece hc 8 1 (by dc)) s hpc (by trivial),?_,SymState.regsPreserved rfl s _⟩,
  (rfl),SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [bG.res,E.eval];exact bv_reloc_off _ _ _ _ rfl
theorem sP (hc:SortBody image b) (s:MachineState) (hpc:s.pc=ad b 9) :
    ∃ t,Stp image b 1 (if (s.getReg .x14).toNat < (s.getReg .x12).toNat then 10 else 48) [] s t /\
     ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc bP rfl (SortBody.piece hc 9 1 (by dc)) s hpc (by trivial),?_,SymState.regsPreserved rfl s _⟩,
  SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [bP.res,E.eval];exact pcF (by kg_sr_c) rfl rfl
theorem sP2 (hc:SortBody image b) (s:MachineState) (hpc:s.pc=ad b 10) :
    ∃ t,Stp image b 1 11 [.x5] s t /\
     t.getReg .x5=0#64 /\
     ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc bP2 rfl (SortBody.piece hc 10 1 (by dc)) s hpc (by trivial),?_,SymState.regsPreserved rfl s _⟩,
  (rfl),SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [bP2.res,E.eval];exact bv_reloc_off _ _ _ _ rfl
theorem sR1 (hc:SortBody image b) (s:MachineState) (hpc:s.pc=ad b 11) :
    ∃ t,Stp image b 2 (if (s.getReg .x5+s.getReg .x14).toNat < (s.getReg .x12).toNat then 14 else 13) [.x15] s t /\
     t.getReg .x15=s.getReg .x5+s.getReg .x14 /\
     ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc bR1 rfl (SortBody.piece hc 11 2 (by dc)) s hpc (by trivial),?_,SymState.regsPreserved rfl s _⟩,
  (rfl),SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [bR1.res,E.eval];exact pcT (by kg_sr_c) rfl rfl
theorem sR2 (hc:SortBody image b) (s:MachineState) (hpc:s.pc=ad b 13) :
    ∃ t,Stp image b 1 14 [.x15] s t /\
     t.getReg .x15=s.getReg .x12 /\
     ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc bR2 rfl (SortBody.piece hc 13 1 (by dc)) s hpc (by trivial),?_,SymState.regsPreserved rfl s _⟩,
  (rfl),SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [bR2.res,E.eval];exact bv_reloc_off _ _ _ _ rfl
theorem sR3 (hc:SortBody image b) (s:MachineState) (hpc:s.pc=ad b 14) :
    ∃ t,Stp image b 2 (if (s.getReg .x15+s.getReg .x14).toNat < (s.getReg .x12).toNat then 17 else 16) [.x16] s t /\
     t.getReg .x16=s.getReg .x15+s.getReg .x14 /\
     ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc bR3 rfl (SortBody.piece hc 14 2 (by dc)) s hpc (by trivial),?_,SymState.regsPreserved rfl s _⟩,
  (rfl),SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [bR3.res,E.eval];exact pcT (by kg_sr_c) rfl rfl
theorem sR4 (hc:SortBody image b) (s:MachineState) (hpc:s.pc=ad b 16) :
    ∃ t,Stp image b 1 17 [.x16] s t /\
     t.getReg .x16=s.getReg .x12 /\
     ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc bR4 rfl (SortBody.piece hc 16 1 (by dc)) s hpc (by trivial),?_,SymState.regsPreserved rfl s _⟩,
  (rfl),SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [bR4.res,E.eval];exact bv_reloc_off _ _ _ _ rfl
theorem sR5 (hc:SortBody image b) (s:MachineState) (hpc:s.pc=ad b 17) :
    ∃ t,Stp image b 7 24 [.x5,.x6,.x7,.x13,.x15,.x16,.x28] s t /\
     t.getReg .x5=s.getReg .x16 /\
     t.getReg .x6=s.getReg .x10+s.getReg .x5 /\
     t.getReg .x7=s.getReg .x10+s.getReg .x15 /\
     t.getReg .x13=s.getReg .x11+s.getReg .x16 /\
     t.getReg .x15=s.getReg .x10+s.getReg .x15 /\
     t.getReg .x16=s.getReg .x10+s.getReg .x16 /\
     t.getReg .x28=s.getReg .x11+s.getReg .x5 /\
     ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc bR5 rfl (SortBody.piece hc 17 7 (by dc)) s hpc (by trivial),?_,SymState.regsPreserved rfl s _⟩,
  (rfl),(rfl),(rfl),(rfl),(rfl),(rfl),(rfl),SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [bR5.res,E.eval];exact bv_reloc_off _ _ _ _ rfl
theorem sS1 (hc:SortBody image b) (s:MachineState) (hpc:s.pc=ad b 24) (h1:Ok (s.getReg .x6)) (h2:Ok (s.getReg .x7)) :
    ∃ t,Stp image b 3 (if (s.getReg .x6).toNat < (s.getReg .x15).toNat then 27 else 38) [.x29,.x30] s t /\
     t.getReg .x29=s.getMem (s.getReg .x6) /\
     t.getReg .x30=s.getMem (s.getReg .x7) /\
     ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc bS1 rfl (SortBody.piece hc 24 3 (by dc)) s hpc (by simp only [Result.obligsSafe,bS1.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BVZ];exact ⟨h2,h1⟩),?_,SymState.regsPreserved rfl s _⟩,
  (rfl),(rfl),SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [bS1.res,E.eval];exact pcF (by kg_sr_c) rfl rfl
theorem sS2 (hc:SortBody image b) (s:MachineState) (hpc:s.pc=ad b 27) :
    ∃ t,Stp image b 1 (if (s.getReg .x7).toNat < (s.getReg .x16).toNat then 28 else 35) [] s t /\
     ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc bS2 rfl (SortBody.piece hc 27 1 (by dc)) s hpc (by trivial),?_,SymState.regsPreserved rfl s _⟩,
  SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [bS2.res,E.eval];exact pcF (by kg_sr_c) rfl rfl
theorem sS3 (hc:SortBody image b) (s:MachineState) (hpc:s.pc=ad b 28) (h1:Ok (s.getReg .x29)) (h2:Ok (s.getReg .x30)) :
    ∃ t,Stp image b 3 (if (s.getMem (s.getReg .x29)).toNat < (s.getMem (s.getReg .x30)).toNat then 35 else 31) [.x17,.x31] s t /\
     t.getReg .x17=s.getMem (s.getReg .x29) /\
     t.getReg .x31=s.getMem (s.getReg .x30) /\
     ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc bS3 rfl (SortBody.piece hc 28 3 (by dc)) s hpc (by simp only [Result.obligsSafe,bS3.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BVZ];exact ⟨h2,h1⟩),?_,SymState.regsPreserved rfl s _⟩,
  (rfl),(rfl),SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [bS3.res,E.eval];exact pcT (by kg_sr_c) rfl rfl
theorem sS4 (hc:SortBody image b) (s:MachineState) (hpc:s.pc=ad b 31) :
    ∃ t,Stp image b 1 (if s.getReg .x17=s.getReg .x31 then 32 else 38) [] s t /\
     ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc bS4 rfl (SortBody.piece hc 31 1 (by dc)) s hpc (by trivial),?_,SymState.regsPreserved rfl s _⟩,
  SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [bS4.res,E.eval];exact pcF (by kg_sr_c) rfl rfl
theorem sS5 (hc:SortBody image b) (s:MachineState) (hpc:s.pc=ad b 32) (h1:Ok (s.getReg .x29+8#64)) (h2:Ok (s.getReg .x30+8#64)) :
    ∃ t,Stp image b 3 (if (s.getMem (s.getReg .x30+8#64)).toNat < (s.getMem (s.getReg .x29+8#64)).toNat then 38 else 35) [.x17,.x31] s t /\
     ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc bS5 rfl (SortBody.piece hc 32 3 (by dc)) s hpc (by simp only [Result.obligsSafe,bS5.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BVZ];exact ⟨h2,h1⟩),?_,SymState.regsPreserved rfl s _⟩,
  SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [bS5.res,E.eval];exact pcT (by kg_sr_c) rfl rfl
theorem sL (hc:SortBody image b) (s:MachineState) (hpc:s.pc=ad b 35) (h:Ok (s.getReg .x28)) :
    ∃ t,Stp image b 3 40 [.x6] s t /\
     t.getReg .x6=s.getReg .x6+8#64 /\
     ∀ a,t.getMem a=if a=s.getReg .x28 then s.getReg .x29 else s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc bL rfl (SortBody.piece hc 35 3 (by dc)) s hpc (by simp only [Result.obligsSafe,bL.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BVZ];exact h),?_,SymState.regsPreserved rfl s _⟩,
  (rfl),fun a => by simp only [SGM,bL.res,memEval,Addr.eval,E.eval,BVZ]⟩
 rw [SPC];dsimp only [bL.res,E.eval];exact bv_reloc_off _ _ _ _ rfl
theorem sRt (hc:SortBody image b) (s:MachineState) (hpc:s.pc=ad b 38) (h:Ok (s.getReg .x28)) :
    ∃ t,Stp image b 4 (if (s.getReg .x28+8#64).toNat < (s.getReg .x13).toNat then 24 else 42) [.x7,.x28] s t /\
     t.getReg .x7=s.getReg .x7+8#64 /\
     t.getReg .x28=s.getReg .x28+8#64 /\
     ∀ a,t.getMem a=if a=s.getReg .x28 then s.getReg .x30 else s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc bRt rfl (SortBody.piece hc 38 4 (by dc)) s hpc (by simp only [Result.obligsSafe,bRt.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BVZ];exact h),?_,SymState.regsPreserved rfl s _⟩,
  (rfl),(rfl),fun a => by simp only [SGM,bRt.res,memEval,Addr.eval,E.eval,BVZ]⟩
 rw [SPC];dsimp only [bRt.res,E.eval];exact pcT (by kg_sr_c) rfl rfl
theorem sQ (hc:SortBody image b) (s:MachineState) (hpc:s.pc=ad b 40) :
    ∃ t,Stp image b 2 (if (s.getReg .x28+8#64).toNat < (s.getReg .x13).toNat then 24 else 42) [.x28] s t /\
     t.getReg .x28=s.getReg .x28+8#64 /\ ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc bQ rfl (SortBody.piece hc 40 2 (by dc)) s hpc (by trivial),?_,SymState.regsPreserved rfl s _⟩,
  (rfl),SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [bQ.res,E.eval];exact pcT (by kg_sr_c) rfl rfl
theorem sE (hc:SortBody image b) (s:MachineState) (hpc:s.pc=ad b 42) :
    ∃ t,Stp image b 1 (if (s.getReg .x5).toNat < (s.getReg .x12).toNat then 11 else 43) [] s t /\
     ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc bE rfl (SortBody.piece hc 42 1 (by dc)) s hpc (by trivial),?_,SymState.regsPreserved rfl s _⟩,
  SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [bE.res,E.eval];exact pcT (by kg_sr_c) rfl rfl
theorem sW (hc:SortBody image b) (s:MachineState) (hpc:s.pc=ad b 43) :
    ∃ t,Stp image b 5 9 [.x5,.x10,.x11,.x14] s t /\
     t.getReg .x10=s.getReg .x11 /\
     t.getReg .x11=s.getReg .x10 /\
     t.getReg .x14=s.getReg .x14 <<< 1 /\
     ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc bW rfl (SortBody.piece hc 43 5 (by dc)) s hpc (by trivial),?_,SymState.regsPreserved rfl s _⟩,
  (rfl),(rfl),(rfl),SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [bW.res,E.eval];exact bv_reloc_off _ _ _ _ rfl
theorem sT0 (hc:CodeAt image b CODE_sort) (s:MachineState) (hpc:s.pc=ad b 48) :
    ∃ t,Stp image b 5 53 [.x12,.x17,.x31] s t /\
     t.getReg .x12=s.getReg .x10+s.getReg .x12+18446744073709551608#64 /\
     t.getReg .x17=0#64 /\
     t.getReg .x31=1#64 <<< 48 /\
     ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc bT0 rfl (CodeAt.sub hc 48 5 (by dc)) s hpc (by trivial),?_,SymState.regsPreserved rfl s _⟩,
  (rfl),(rfl),(rfl),SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [bT0.res,E.eval];exact bv_reloc_off _ _ _ _ rfl
theorem sT1 (hc:CodeAt image b CODE_sort) (s:MachineState) (hpc:s.pc=ad b 53) :
    ∃ t,Stp image b 1 (if (s.getReg .x10).toNat < (s.getReg .x12).toNat then 54 else 71) [] s t /\
     ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc bT1 rfl (CodeAt.sub hc 53 1 (by dc)) s hpc (by trivial),?_,SymState.regsPreserved rfl s _⟩,
  SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [bT1.res,E.eval];exact pcF (by kg_sr_c) rfl rfl
theorem sT2 (hc:CodeAt image b CODE_sort) (s:MachineState) (hpc:s.pc=ad b 54)
    (h1:Ok (s.getReg .x10)) (h2:Ok (s.getReg .x10+8#64)) (h3:Ok (s.getMem (s.getReg .x10))) (h4:Ok (s.getMem (s.getReg .x10+8#64))) :
    ∃ t,Stp image b 6 (if s.getMem (s.getMem (s.getReg .x10))=s.getMem (s.getMem (s.getReg .x10+8#64)) then 60 else 53) [.x5,.x6,.x10,.x29,.x30] s t /\
     t.getReg .x10=s.getReg .x10+8#64 /\
     t.getReg .x29=s.getMem (s.getReg .x10) /\
     t.getReg .x30=s.getMem (s.getReg .x10+8#64) /\
     ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc bT2 rfl (CodeAt.sub hc 54 6 (by dc)) s hpc (by simp only [Result.obligsSafe,bT2.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BVZ];exact ⟨h4,h3,h2,h1⟩),?_,SymState.regsPreserved rfl s _⟩,
  (rfl),(rfl),(rfl),SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [bT2.res,E.eval];exact pcF (by kg_sr_c) rfl rfl
theorem sT3 (hc:CodeAt image b CODE_sort) (s:MachineState) (hpc:s.pc=ad b 60) (h1:Ok (s.getReg .x29+8#64)) (h2:Ok (s.getReg .x30+8#64)) :
    ∃ t,Stp image b 3 (if s.getMem (s.getReg .x29+8#64)=s.getMem (s.getReg .x30+8#64) then 63 else 53) [.x5,.x6] s t /\
     ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc bT3 rfl (CodeAt.sub hc 60 3 (by dc)) s hpc (by simp only [Result.obligsSafe,bT3.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BVZ];exact ⟨h2,h1⟩),?_,SymState.regsPreserved rfl s _⟩,
  SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [bT3.res,E.eval];exact pcF (by kg_sr_c) rfl rfl
theorem sT4 (hc:CodeAt image b CODE_sort) (s:MachineState) (hpc:s.pc=ad b 63)
    (h1:Ok (s.getReg .x29+16#64)) (h2:Ok (s.getReg .x30+16#64)) (hn:s.getReg .x30+16#64 ≠ s.getReg .x29+16#64) :
    ∃ t,Stp image b 8 53 [.x5,.x17] s t /\
     t.getReg .x17=1#64 /\
     ∀ a,t.getMem a=if a=s.getReg .x30+16#64 then s.getMem (s.getReg .x30+16#64) ||| s.getReg .x31 else if a=s.getReg .x29+16#64 then s.getMem (s.getReg .x29+16#64) ||| s.getReg .x31 else s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc bT4 rfl (CodeAt.sub hc 63 8 (by dc)) s hpc (by simp only [Result.obligsSafe,bT4.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval];exact ⟨hn,h2,h1⟩),?_,SymState.regsPreserved rfl s _⟩,
  (rfl),fun a => by simp only [SGM,bT4.res,memEval,Addr.eval,E.eval,BinOp.eval];rfl⟩
 rw [SPC];dsimp only [bT4.res,E.eval];exact bv_reloc_off _ _ _ _ rfl
end ShrincsGolfCandidate.S2769.Machine.S54Kg.Tw
end S54KgSrSortBlk
section KgOptSrSortRun
namespace ShrincsGolfCandidate.S2769.Machine.S54Kg.Tw
open ShrincsGolfCandidate.S2769.Machine.Sr
 (Srt mrg mrg_nil_left mrg_nil_right mrg_cons mrg_perm mrg_length mrg_srt
  Runs runs_one tw tw_mem tw_iff Dup tw_iff_dup dup_iff_count exists_dup_iff
  CODE_sort ad Arr keyAt)
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
set_option maxRecDepth 8000
variable {image:Image} {b:Word}
theorem tn {x:Nat} (h:x ≤ MEMORY_BYTES):(W64 x).toNat=x:=BVN (by unfold MEMORY_BYTES at h;om)
theorem ok {x:Nat} (h8:x % 8=0) (h:x+8 ≤ MEMORY_BYTES)
    (hs:x < 0xf80000 \/ 0xfc0000 ≤ x:=by (try dsimp only [MEMORY_BYTES] at *);om):Ok (W64 x) :=
 safeAccessValid_of_align8 h8 h hs
private theorem leM {x:Nat} (h:x ≤ 0xf80000):x ≤ MEMORY_BYTES:=by unfold MEMORY_BYTES;om
theorem ad8 (x k:Nat):W64 x+W64 k=W64 (x+k):=bv_ofNat_add x k
theorem ne' {x y:Nat} (hx:x ≤ MEMORY_BYTES) (hy:y ≤ MEMORY_BYTES) (h:x ≠ y):W64 x ≠ W64 y:=fun e => h (by
 rw [← tn hx,← tn hy,e])
theorem Stp.trans {n m p q:Nat} {c₁ c₂:List Reg} {s t u:MachineState} (h₁:Stp image b n p c₁ s t) (h₂:Stp image b m q c₂ t u) (c:List Reg)
    (k₁:∀ r ∈ c₁,r ∈ c:=by decide) (k₂:∀ r ∈ c₂,r ∈ c:=by decide):Stp image b (n+m) q c s u :=
 ⟨h₁.run.trans h₂.run,h₂.pc,h₁.regs.trans h₂.regs k₁ k₂⟩
theorem Stp.keep {n p:Nat} {cl:List Reg} {s t:MachineState} (h:Stp image b n p cl s t) (r:Reg) (hr:r ∉ cl:=by decide):t.getReg r=s.getReg r:=h.regs r hr
theorem Arr.nil (s:MachineState) (a:Nat):Arr s a []:=fun i h => absurd h (Nat.not_lt_zero i)
theorem arr_cons {s:MachineState} {a x:Nat} {l:List Nat}:Arr s a (x :: l) <-> s.getMem (W64 a)=W64 x /\ Arr s (a+8) l:=by
 constructor
 · intro h
   refine ⟨h 0 (by simp),fun i hi => ?_⟩
   have:=h (i+1) (by simpa using hi)
   rw [show a+8+8*i=a+8*(i+1) by ring];exact this
 · rintro ⟨h0,h⟩ i hi
   cases i with
   | zero => exact h0
   | succ i => rw [show a+8*(i+1)=a+8+8*i by ring];exact h i (by simpa using hi)
theorem arr_append {s:MachineState}:∀ {l r:List Nat} {a:Nat},Arr s a (l ++ r) <-> Arr s a l /\ Arr s (a+8*l.length) r
 | [],r,a => by simp [Arr.nil]
 | x :: l,r,a => by
     rw [List.cons_append,arr_cons,arr_cons,arr_append,and_assoc,List.length_cons,show a+8+8*l.length=a+8*(l.length+1) by ring]
theorem Arr.same {s t:MachineState} {a:Nat} {l:List Nat} (h:Arr s a l) (hm:∀ a,t.getMem a=s.getMem a):Arr t a l:=fun i hi => (hm _).trans (h i hi)
theorem Arr.out {s t:MachineState} {a x y:Nat} {l:List Nat} (h:Arr s a l) (hm:MemEqOutside [(x,y)] s t) (hb:a+8*l.length ≤ MEMORY_BYTES)
    (hd:a+8*l.length ≤ x \/ y ≤ a):Arr t a l:=fun i hi => by
 rw [hm _ (fun r hr => by rw [List.mem_singleton.mp hr,tn (by om)];dsimp only;om)];exact h i hi
def Ks (s:MachineState) (eb n:Nat) (K:Nat -> Nat):Prop:=∀ j < n,keyAt s eb j=K j
theorem Ks.same {s t:MachineState} {eb n:Nat} {K:Nat -> Nat} (h:Ks s eb n K) (hm:∀ a,t.getMem a=s.getMem a):Ks t eb n K:=fun j hj => by
 rw [← h j hj];unfold keyAt;rw [hm,hm]
theorem Ks.out {s t:MachineState} {eb n x y:Nat} {K:Nat -> Nat} (h:Ks s eb n K) (hm:MemEqOutside [(x,y)] s t) (hb:eb+24*n ≤ MEMORY_BYTES)
    (hd:eb+24*n ≤ x \/ y ≤ eb):Ks t eb n K:=fun j hj => by
 rw [← h j hj];unfold keyAt
 rw [hm _ (fun r hr => by rw [List.mem_singleton.mp hr,tn (by om)];dsimp only;om),hm _ (fun r hr => by rw [List.mem_singleton.mp hr,tn (by om)];dsimp only;om)]
abbrev ptr (eb:Nat) (l:List Nat):List Nat:=l.map fun j => eb+24*j
theorem memOut {s t:MachineState} {r v:Nat} {w:Word} (hm:∀ a,t.getMem a=if a=W64 r then w else s.getMem a) (hr:r+8 ≤ MEMORY_BYTES) (hv:r+8 ≤ v) :
    MemEqOutside [(r,v)] s t:=fun a ha => by
 rw [hm,if_neg]
 rintro rfl
 have:=ha (r,v) (by simp)
 rw [tn (by om)] at this;dsimp only at this;om
theorem cmpS (hc:SortBody image b) {s:MachineState} (hpc:s.pc=ad b 27) {eb n x y q e₂:Nat} {K:Nat -> Nat} (hK:Ks s eb n K) (hx:x < n) (hy:y < n)
    (h8:eb % 8=0) (hb:eb+24*n ≤ 0xf80000) (r7:s.getReg .x7=W64 q) (r16:s.getReg .x16=W64 e₂) (hq:q < e₂) (he:e₂ ≤ MEMORY_BYTES)
    (r29:s.getReg .x29=W64 (eb+24*x)) (r30:s.getReg .x30=W64 (eb+24*y)) :
    ∃ t k,k ≤ 8 /\ Stp image b k (if K x ≤ K y then 35 else 38) [.x17,.x31] s t /\ ∀ a,t.getMem a=s.getMem a:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 obtain ⟨s1,h1,m1⟩:=sS2 hc s hpc
 rw [r7,r16,tn (by om),tn he,if_pos hq] at h1
 have k29:=(h1.keep .x29).trans r29
 have k30:=(h1.keep .x30).trans r30
 obtain ⟨s2,h2,a17,a31,m2⟩:=sS3 hc s1 h1.pc (by rw [k29];exact ok (by om) (by om)) (by rw [k30];exact ok (by om) (by om))
 have m12:∀ a,s2.getMem a=s.getMem a:=fun a => (m2 a).trans (m1 a)
 have kx:=hK x hx
 have ky:=hK y hy
 unfold keyAt at kx ky
 have bx:=(s.getMem (W64 (eb+24*x+8))).isLt
 have bY:=(s.getMem (W64 (eb+24*y+8))).isLt
 rw [k29,k30,m1,m1] at h2
 rw [k29,m1] at a17
 rw [k30,m1] at a31
 by_cases c1:(s.getMem (W64 (eb+24*x))).toNat < (s.getMem (W64 (eb+24*y))).toNat
 · rw [if_pos c1] at h2
   refine ⟨s2,4,by om,?_,m12⟩
   rw [if_pos (by om)]
   exact h1.trans h2 [.x17,.x31]
 rw [if_neg c1] at h2
 obtain ⟨s3,h3,m3⟩:=sS4 hc s2 h2.pc
 rw [a17,a31] at h3
 by_cases c2:s.getMem (W64 (eb+24*x))=s.getMem (W64 (eb+24*y))
 · rw [if_pos c2] at h3
   have c2':=congrArg BitVec.toNat c2
   have j29:=((h2.trans h3 [.x17,.x31]).keep .x29).trans k29
   have j30:=((h2.trans h3 [.x17,.x31]).keep .x30).trans k30
   obtain ⟨s4,h4,m4⟩:=sS5 hc s3 h3.pc (by rw [j29,ad8];exact ok (by om) (by om)) (by rw [j30,ad8];exact ok (by om) (by om))
   rw [j29,j30,ad8,ad8,m3,m12,m3,m12] at h4
   refine ⟨s4,8,by om,?_,fun a => (m4 a).trans ((m3 a).trans (m12 a))⟩
   have e:(if K x ≤ K y then 35 else 38)=if (s.getMem (W64 (eb+24*y+8))).toNat < (s.getMem (W64 (eb+24*x+8))).toNat then 38 else 35:=by
    split_ifs <;> om
   rw [e]
   exact ((h1.trans h2 [.x17,.x31]).trans h3 [.x17,.x31]).trans h4 [.x17,.x31]
 · rw [if_neg c2] at h3
   have c2':(s.getMem (W64 (eb+24*x))).toNat ≠ (s.getMem (W64 (eb+24*y))).toNat:=fun e => c2 (BVE e)
   refine ⟨s3,5,by om,?_,fun a => (m3 a).trans (m12 a)⟩
   rw [if_neg (by om)]
   exact (h1.trans h2 [.x17,.x31]).trans h3 [.x17,.x31]
abbrev clS:List Reg:=[.x6,.x7,.x17,.x28,.x29,.x30,.x31]
theorem putL (hc:SortBody image b) {s:MachineState} (hpc:s.pc=ad b 35) {p r z:Nat} (r6:s.getReg .x6=W64 p) (r28:s.getReg .x28=W64 r)
    (r13:s.getReg .x13=W64 z) (h8:r % 8=0) (hr:r+8 ≤ z) (hz:z ≤ 0xf80000) :
    ∃ t,Stp image b 5 (if r+8 < z then 24 else 42) [.x6,.x28] s t /\ t.getReg .x6=W64 (p+8) /\ t.getReg .x28=W64 (r+8) /\
     ∀ a,t.getMem a=if a=W64 r then s.getReg .x29 else s.getMem a:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 obtain ⟨s1,h1,a6,m1⟩:=sL hc s hpc (by rw [r28];exact ok h8 (by om))
 obtain ⟨s2,h2,a28,m2⟩:=sQ hc s1 h1.pc
 rw [h1.keep .x28,h1.keep .x13,r28,r13,ad8,tn (by om),tn (leM hz)] at h2
 exact ⟨s2,h1.trans h2 _,by rw [h2.keep .x6,a6,r6,ad8],by rw [a28,h1.keep .x28,r28,ad8],fun a => by rw [m2,m1,r28]⟩
theorem putR (hc:SortBody image b) {s:MachineState} (hpc:s.pc=ad b 38) {q r z:Nat} (r7:s.getReg .x7=W64 q) (r28:s.getReg .x28=W64 r)
    (r13:s.getReg .x13=W64 z) (h8:r % 8=0) (hr:r+8 ≤ z) (hz:z ≤ 0xf80000) :
    ∃ t,Stp image b 4 (if r+8 < z then 24 else 42) [.x7,.x28] s t /\ t.getReg .x7=W64 (q+8) /\ t.getReg .x28=W64 (r+8) /\
     ∀ a,t.getMem a=if a=W64 r then s.getReg .x30 else s.getMem a:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 obtain ⟨s1,h1,a7,a28,m1⟩:=sRt hc s hpc (by rw [r28];exact ok h8 (by om))
 rw [r28,r13,ad8,tn (by om),tn (leM hz)] at h1
 exact ⟨s1,h1,by rw [a7,r7,ad8],by rw [a28,r28,ad8],fun a => by rw [m1,r28]⟩
structure StI (s:MachineState) (eb n:Nat) (K:Nat -> Nat) (L R:List Nat) (p q r:Nat):Prop where
 r6:s.getReg .x6=W64 p
 r15:s.getReg .x15=W64 (p+8*L.length)
 r7:s.getReg .x7=W64 q
 r16:s.getReg .x16=W64 (q+8*R.length)
 r28:s.getReg .x28=W64 r
 r13:s.getReg .x13=W64 (r+8*(L.length+R.length))
 aL:Arr s p (ptr eb L)
 aR:Arr s q (ptr eb R)
 nL:∀ x ∈ L,x < n
 nR:∀ x ∈ R,x < n
 ks:Ks s eb n K
 p8:p % 8=0
 q8:q % 8=0
 r8:r % 8=0
 e8:eb % 8=0
 pb:p+8*L.length+8 ≤ 0xf80000
 qb:q+8*R.length+8 ≤ 0xf80000
 rb:r+8*(L.length+R.length) ≤ 0xf80000
 eB:eb+24*n ≤ 0xf80000
 dp:p+8*L.length ≤ r \/ r+8*(L.length+R.length) ≤ p
 dq:q+8*R.length ≤ r \/ r+8*(L.length+R.length) ≤ q
 de:eb+24*n ≤ r \/ r+8*(L.length+R.length) ≤ eb
theorem StI.left {s u t:MachineState} {eb n p q r x:Nat} {K:Nat -> Nat} {L R:List Nat} (h:StI s eb n K (x :: L) R p q r) {c₁ c₂:List Reg}
    (g₁:RegsPreserved c₁ s u) (g₂:RegsPreserved c₂ u t) (d₁:∀ r ∈ [Reg.x15,.x7,.x16,.x13],r ∉ c₁ /\ r ∉ c₂) (t6:t.getReg .x6=W64 (p+8))
    (t28:t.getReg .x28=W64 (r+8)) (hm:MemEqOutside [(r,r+8)] s t):StI t eb n K L R (p+8) q (r+8):=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have k:∀ r ∈ [Reg.x15,.x7,.x16,.x13],t.getReg r=s.getReg r:=fun r hr => (g₂ r (d₁ r hr).2).trans (g₁ r (d₁ r hr).1)
 have hl:(x :: L).length=L.length+1:=rfl
 obtain ⟨h6,h15,h7,h16,h28,h13,aL,aR,nL,nR,ks,p8,q8,r8,e8,pb,qb,rb,eB,dp,dq,de⟩:=h
 rw [hl] at h15 h13 pb rb dp dq de
 exact ⟨t6,by rw [k _ (by simp),h15];congr 1;om,by rw [k _ (by simp),h7],by rw [k _ (by simp),h16],t28,by rw [k _ (by simp),h13];congr 1;om,
  ((arr_cons.mp aL).2).out hm (by simp;om) (by simp;om),aR.out hm (by simp;om) (by simp;om),fun y hy => nL y (List.mem_cons_of_mem _ hy),nR,
  ks.out hm (leM eB) (by om),by om,q8,by om,e8,by om,qb,by om,eB,by om,by om,by omega⟩
theorem StI.right {s u t:MachineState} {eb n p q r y:Nat} {K:Nat -> Nat} {L R:List Nat} (h:StI s eb n K L (y :: R) p q r) {c₁ c₂:List Reg}
    (g₁:RegsPreserved c₁ s u) (g₂:RegsPreserved c₂ u t) (d₁:∀ r ∈ [Reg.x15,.x6,.x16,.x13],r ∉ c₁ /\ r ∉ c₂) (t7:t.getReg .x7=W64 (q+8))
    (t28:t.getReg .x28=W64 (r+8)) (hm:MemEqOutside [(r,r+8)] s t):StI t eb n K L R p (q+8) (r+8):=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have k:∀ r ∈ [Reg.x15,.x6,.x16,.x13],t.getReg r=s.getReg r:=fun r hr => (g₂ r (d₁ r hr).2).trans (g₁ r (d₁ r hr).1)
 have hl:(y :: R).length=R.length+1:=rfl
 obtain ⟨h6,h15,h7,h16,h28,h13,aL,aR,nL,nR,ks,p8,q8,r8,e8,pb,qb,rb,eB,dp,dq,de⟩:=h
 rw [hl] at h16 h13 qb rb dp dq de
 exact ⟨by rw [k _ (by simp),h6],by rw [k _ (by simp),h15],t7,by rw [k _ (by simp),h16];congr 1;om,t28,by rw [k _ (by simp),h13];congr 1;om,
  aL.out hm (by simp;om) (by simp;om),((arr_cons.mp aR).2).out hm (by simp;om) (by simp;om),nL,fun y hy => nR y (List.mem_cons_of_mem _ hy),
  ks.out hm (leM eB) (by om),p8,by om,by om,e8,pb,by om,by om,eB,by om,by om,by omega⟩
theorem stepS (hc:SortBody image b) {s:MachineState} {eb n p q r:Nat} {K:Nat -> Nat} {L R:List Nat} (hpc:s.pc=ad b 24) (h:StI s eb n K L R p q r)
    (hne:0 < L.length+R.length) :
    ∃ t k m L' R' p' q',k ≤ 16 /\ Stp image b k (if 0 < L'.length+R'.length then 24 else 42) clS s t /\ mrg K L R=m :: mrg K L' R' /\ L.length+R.length=L'.length+R'.length+1 /\
     StI t eb n K L' R' p' q' (r+8) /\ t.getMem (W64 r)=W64 (eb+24*m) /\ MemEqOutside [(r,r+8)] s t:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have h':=h
 obtain ⟨h6,h15,h7,h16,h28,h13,aL,aR,nL,nR,ks,p8,q8,r8,e8,pb,qb,rb,eB,dp,dq,de⟩:=h'
 obtain ⟨u,hu,a29,a30,mu⟩:=sS1 hc s hpc (by rw [h6];exact ok p8 (by om)) (by rw [h7];exact ok q8 (by om))
 rw [h6,h15,tn (by om),tn (by om)] at hu
 rw [h6] at a29
 rw [h7] at a30
 have goL:∀ x L₁ v k,L=x :: L₁ -> Stp image b k 35 [.x17,.x29,.x30,.x31] s v -> k ≤ 11 -> (∀ a,v.getMem a=s.getMem a) -> v.getReg .x29=W64 (eb+24*x) ->
     mrg K L R=x :: mrg K L₁ R -> ∃ t k m L' R' p' q',k ≤ 16 /\ Stp image b k (if 0 < L'.length+R'.length then 24 else 42) clS s t /\ mrg K L R=m :: mrg K L' R' /\
      L.length+R.length=L'.length+R'.length+1 /\ StI t eb n K L' R' p' q' (r+8) /\ t.getMem (W64 r)=W64 (eb+24*m) /\ MemEqOutside [(r,r+8)] s t:=by
  rintro x L₁ v k rfl hv hk mv v29 hmr
  have hl:(x :: L₁).length=L₁.length+1:=rfl
  obtain ⟨t,ht,t6,t28,mt⟩:=putL hc hv.pc ((hv.keep .x6).trans h6) ((hv.keep .x28).trans h28) ((hv.keep .x13).trans h13) r8 (by om) rb
  have hm:MemEqOutside [(r,r+8)] s t:=memOut (w:=v.getReg .x29) (fun a => by rw [mt,mv]) (by om) le_rfl
  refine ⟨t,k+5,x,L₁,R,p+8,q,by om,?_,hmr,by om,h.left hv.regs ht.regs (by dc) t6 t28 hm,by rw [mt,if_pos rfl,v29],hm⟩
  have e:(if 0 < L₁.length+R.length then 24 else 42)=if r+8 < r+8*((x :: L₁).length+R.length) then 24 else 42:=by split_ifs <;> om
  rw [e];exact hv.trans ht clS
 have goR:∀ y R₁ v k,R=y :: R₁ -> Stp image b k 38 [.x17,.x29,.x30,.x31] s v -> k ≤ 12 -> (∀ a,v.getMem a=s.getMem a) -> v.getReg .x30=W64 (eb+24*y) ->
     mrg K L R=y :: mrg K L R₁ -> ∃ t k m L' R' p' q',k ≤ 16 /\ Stp image b k (if 0 < L'.length+R'.length then 24 else 42) clS s t /\ mrg K L R=m :: mrg K L' R' /\
      L.length+R.length=L'.length+R'.length+1 /\ StI t eb n K L' R' p' q' (r+8) /\ t.getMem (W64 r)=W64 (eb+24*m) /\ MemEqOutside [(r,r+8)] s t:=by
  rintro y R₁ v k rfl hv hk mv v30 hmr
  have hl:(y :: R₁).length=R₁.length+1:=rfl
  obtain ⟨t,ht,t7,t28,mt⟩:=putR hc hv.pc ((hv.keep .x7).trans h7) ((hv.keep .x28).trans h28) ((hv.keep .x13).trans h13) r8 (by om) rb
  have hm:MemEqOutside [(r,r+8)] s t:=memOut (w:=v.getReg .x30) (fun a => by rw [mt,mv]) (by om) le_rfl
  refine ⟨t,k+4,y,L,R₁,p,q+8,by om,?_,hmr,by om,h.right hv.regs ht.regs (by dc) t7 t28 hm,by rw [mt,if_pos rfl,v30],hm⟩
  have e:(if 0 < L.length+R₁.length then 24 else 42)=if r+8 < r+8*(L.length+(y :: R₁).length) then 24 else 42:=by split_ifs <;> om
  rw [e];exact hv.trans ht clS
 rcases hL:L with _ | ⟨x,L₁⟩
 · rcases hR:R with _ | ⟨y,R₁⟩
   · subst hL hR;simp at hne
   · rw [← hL,← hR]
     rw [if_neg (by subst hL;simp)] at hu
     have a0:=(arr_cons.mp (by rw [hR] at aR;exact aR)).1
     exact goR y R₁ u 3 hR ⟨hu.run,hu.pc,hu.regs.mono (by dc)⟩ (by om) mu (a30.trans a0) (by rw [hL,hR,mrg_nil_left,mrg_nil_left])
 · have x0:=(arr_cons.mp (by rw [hL] at aL;exact aL)).1
   have hl:L.length=L₁.length+1:=by rw [hL];rfl
   rw [if_pos (by om)] at hu
   rcases hR:R with _ | ⟨y,R₁⟩
   · rw [← hL,← hR]
     obtain ⟨v,hv,mv⟩:=sS2 hc u hu.pc
     rw [hu.keep .x7,hu.keep .x16,h7,h16,tn (by om),tn (by om),if_neg (by rw [hR];simp)] at hv
     exact goL x L₁ v 4 hL (hu.trans hv _) (by om) (fun a => (mv a).trans (mu a)) ((hv.keep .x29).trans (a29.trans x0)) (by rw [hL,hR,mrg_nil_right,mrg_nil_right])
   · rw [← hL,← hR]
     have y0:=(arr_cons.mp (by rw [hR] at aR;exact aR)).1
     have hr:R.length=R₁.length+1:=by rw [hR];rfl
     obtain ⟨v,k,hk,hv,mv⟩:=cmpS hc hu.pc (ks.same mu) (nL x (by simp [hL])) (nR y (by simp [hR])) e8 eB ((hu.keep .x7).trans h7) ((hu.keep .x16).trans h16) (by om) (by om)
      (a29.trans x0) (a30.trans y0)
     have mv':∀ a,v.getMem a=s.getMem a:=fun a => (mv a).trans (mu a)
     have hmr:=mrg_cons K x y L₁ R₁
     rw [← hL,← hR] at hmr
     by_cases c:K x ≤ K y
     · rw [if_pos c] at hv hmr
       exact goL x L₁ v (3+k) hL (hu.trans hv _) (by om) mv' ((hv.keep .x29).trans (a29.trans x0)) hmr
     · rw [if_neg c] at hv hmr
       exact goR y R₁ v (3+k) hR (hu.trans hv _) (by om) mv' ((hv.keep .x30).trans (a30.trans y0)) hmr
theorem mergeS (hc:SortBody image b) {eb n:Nat} {K:Nat -> Nat}:∀ (N:Nat) {s:MachineState} {p q r:Nat} {L R:List Nat},L.length+R.length=N+1 -> s.pc=ad b 24 ->
    StI s eb n K L R p q r -> ∃ t k,k ≤ 16*(N+1) /\ Stp image b k 42 clS s t /\ Arr t r (ptr eb (mrg K L R)) /\ MemEqOutside [(r,r+8*(N+1))] s t:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 intro N
 induction N with
 | zero =>
  intro s p q r L R hN hpc h
  obtain ⟨t,k,m,L',R',p',q',hk,ht,hm,hl,-,hw,ho⟩:=stepS hc hpc h (by om)
  rw [if_neg (by om)] at ht
  have e:=List.eq_nil_of_length_eq_zero (l:=mrg K L' R') (by rw [mrg_length];om)
  refine ⟨t,k,by om,ht,?_,ho⟩
  rw [hm,e];exact arr_cons.mpr ⟨hw,Arr.nil _ _⟩
 | succ N ih =>
  intro s p q r L R hN hpc h
  obtain ⟨t,k,m,L',R',p',q',hk,ht,hm,hl,hi,hw,ho⟩:=stepS hc hpc h (by om)
  have rb:=h.rb
  rw [if_pos (by om)] at ht
  obtain ⟨u,k',hk',hu,ha,ho'⟩:=ih (by om) ht.pc hi
  refine ⟨u,k+k',by om,ht.trans hu clS,?_,fun a ha => ?_⟩
  · rw [hm]
    refine arr_cons.mpr ⟨?_,ha⟩
    rw [ho' _ (fun x hx => by rw [List.mem_singleton.mp hx,tn (by om)];dsimp only;om)];exact hw
  · have h0:=ha _ (List.mem_singleton.mpr rfl)
    dsimp only at h0
    rw [ho' a (fun x hx => by rw [List.mem_singleton.mp hx];dsimp only;om),ho a (fun x hx => by rw [List.mem_singleton.mp hx];dsimp only;om)]
end ShrincsGolfCandidate.S2769.Machine.S54Kg.Tw
end KgOptSrSortRun
section KgOptSrSortLoop
namespace ShrincsGolfCandidate.S2769.Machine.S54Kg.Tw
open ShrincsGolfCandidate.S2769.Machine.Sr
 (Srt mrg mrg_nil_left mrg_nil_right mrg_cons mrg_perm mrg_length mrg_srt
  Runs runs_one tw tw_mem tw_iff Dup tw_iff_dup dup_iff_count exists_dup_iff
  CODE_sort ad Arr keyAt)
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
set_option maxRecDepth 8000
variable {image:Image} {b:Word}
structure Geo (a c eb m:Nat):Prop where
 a8:a % 8=0
 c8:c % 8=0
 e8:eb % 8=0
 ab:a+8*m+8 ≤ 0xf80000
 cb:c+8*m+8 ≤ 0xf80000
 eB:eb+24*m ≤ 0xf80000
 ac:a+8*m ≤ c \/ c+8*m ≤ a
 ae:a+8*m ≤ eb \/ eb+24*m ≤ a
 ce:c+8*m ≤ eb \/ eb+24*m ≤ c
theorem Geo.swap {a c eb m:Nat} (h:Geo a c eb m):Geo c a eb m:=⟨h.c8,h.a8,h.e8,h.cb,h.ab,h.eB,h.ac.symm,h.ce,h.ae⟩
theorem outMono {s t:MachineState} {x y x' y':Nat} (h:MemEqOutside [(x,y)] s t) (h1:x' ≤ x) (h2:y ≤ y'):MemEqOutside [(x',y')] s t:=fun a ha =>
 h a fun r hr => by have:=ha _ (List.mem_singleton.mpr rfl);rw [List.mem_singleton.mp hr];dsimp only at this ⊢;om
theorem headS (hc:SortBody image b) {s:MachineState} {a c lo w m:Nat} (hpc:s.pc=ad b 11) (r5:s.getReg .x5=W64 (8*lo)) (r14:s.getReg .x14=W64 (8*w))
    (r12:s.getReg .x12=W64 (8*m)) (r10:s.getReg .x10=W64 a) (r11:s.getReg .x11=W64 c) (hw:w < m) (hlo:lo < m)
    (hm:32*m ≤ 4*MEMORY_BYTES) :
    ∃ t k,k ≤ 13 /\ Stp image b k 24 [.x5,.x6,.x7,.x13,.x15,.x16,.x28] s t /\ t.getReg .x5=W64 (8*min (lo+2*w) m) /\ t.getReg .x6=W64 (a+8*lo) /\
     t.getReg .x7=W64 (a+8*min (lo+w) m) /\ t.getReg .x13=W64 (c+8*min (lo+2*w) m) /\ t.getReg .x15=W64 (a+8*min (lo+w) m) /\
     t.getReg .x16=W64 (a+8*min (lo+2*w) m) /\ t.getReg .x28=W64 (c+8*lo) /\ ∀ x,t.getMem x=s.getMem x:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have tl:∀ x,x < 2 ^ 64 -> (W64 x).toNat=x:=fun x h => BVN h
 have p1:∃ t k,k ≤ 3 /\ Stp image b k 14 [.x15] s t /\ t.getReg .x15=W64 (8*min (lo+w) m) /\ ∀ x,t.getMem x=s.getMem x:=by
  obtain ⟨t,h,e,mt⟩:=sR1 hc s hpc
  rw [r5,r14,r12,ad8,tl _ (by om),tl _ (by om)] at h
  rw [r5,r14,ad8] at e
  by_cases g:8*lo+8*w < 8*m
  · rw [if_pos g] at h
    exact ⟨t,2,by om,h,by rw [e];congr 1;om,mt⟩
  · rw [if_neg g] at h
    obtain ⟨u,h',e',mu⟩:=sR2 hc t h.pc
    exact ⟨u,3,le_rfl,h.trans h' _,by rw [e',h.keep .x12,r12];congr 1;om,fun x => (mu x).trans (mt x)⟩
 obtain ⟨t,k,hk,ht,t15,mt⟩:=p1
 have p2:∃ u k,k ≤ 3 /\ Stp image b k 17 [.x16] t u /\ u.getReg .x16=W64 (8*min (lo+2*w) m) /\ ∀ x,u.getMem x=t.getMem x:=by
  obtain ⟨u,h,e,mu⟩:=sR3 hc t ht.pc
  rw [t15,ht.keep .x14,ht.keep .x12,r14,r12,ad8,tl _ (by om),tl _ (by om)] at h
  rw [t15,ht.keep .x14,r14,ad8] at e
  by_cases g:8*min (lo+w) m+8*w < 8*m
  · rw [if_pos g] at h
    exact ⟨u,2,by om,h,by rw [e];congr 1;om,mu⟩
  · rw [if_neg g] at h
    obtain ⟨v,h',e',mv⟩:=sR4 hc u h.pc
    exact ⟨v,3,le_rfl,h.trans h' _,by rw [e',h.keep .x12,ht.keep .x12,r12];congr 1;om,fun x => (mv x).trans (mu x)⟩
 obtain ⟨u,k',hk',hu,u16,mu⟩:=p2
 have j:=ht.trans hu [.x15,.x16]
 obtain ⟨v,hv,v5,v6,v7,v13,v15,v16,v28,mv⟩:=sR5 hc u hu.pc
 have u15:=(hu.keep .x15).trans t15
 have u10:=(j.keep .x10).trans r10
 have u11:=(j.keep .x11).trans r11
 have u5:=(j.keep .x5).trans r5
 exact ⟨v,k+k'+7,by om,j.trans hv _,by rw [v5,u16],by rw [v6,u10,u5,ad8],by rw [v7,u10,u15,ad8],by rw [v13,u11,u16,ad8],by rw [v15,u10,u15,ad8],
  by rw [v16,u10,u16,ad8],by rw [v28,u11,u5,ad8],fun x => (mv x).trans ((mu x).trans (mt x))⟩
abbrev clR:List Reg:=[.x5,.x6,.x7,.x13,.x15,.x16,.x17,.x28,.x29,.x30,.x31]
theorem runS (hc:SortBody image b) {a c eb m w:Nat} {K:Nat -> Nat} (g:Geo a c eb m) (hw:0 < w) (hwm:w < m):∀ (C:Nat) {s:MachineState} {lo:Nat} {l:List Nat},
    l.length ≤ 2*w*C -> 0 < l.length -> lo+l.length=m -> s.pc=ad b 11 -> s.getReg .x5=W64 (8*lo) -> s.getReg .x14=W64 (8*w) ->
    s.getReg .x12=W64 (8*m) -> s.getReg .x10=W64 a -> s.getReg .x11=W64 c -> Arr s (a+8*lo) (ptr eb l) -> (∀ x ∈ l,x < m) -> Ks s eb m K ->
    Runs K w l -> ∃ t k l',k ≤ 16*l.length+14*C /\ Stp image b k 43 clR s t /\ Arr t (c+8*lo) (ptr eb l') /\ l'.Perm l /\ Runs K (2*w) l' /\
     MemEqOutside [(c+8*lo,c+8*m)] s t:=by
 intro C
 induction C with
 | zero => intro s lo l h1 h2;rw [Nat.mul_zero] at h1;om
 | succ C ih =>
  intro s lo l h1 h2 h3 hpc r5 r14 r12 r10 r11 hA hl hK hR
  obtain ⟨a8,c8,e8,ab,cb,eB,ac,ae,ce⟩:=g
  have hM:MEMORY_BYTES=16777216:=rfl
  obtain ⟨s1,k1,hk1,t1,u5,u6,u7,u13,u15,u16,u28,m1⟩:=headS hc hpc r5 r14 r12 r10 r11 hwm (by om) (by om)
  generalize hLd:l.take w=L at *
  generalize hRd:(l.drop w).take w=R' at *
  generalize hTd:l.drop (2*w)=T at *
  have eL:L.length=min w l.length:=by rw [← hLd,List.length_take]
  have eR:R'.length=min w (l.length - w):=by rw [← hRd,List.length_take,List.length_drop]
  have eT:T.length=l.length - 2*w:=by rw [← hTd,List.length_drop]
  have e0:l=L ++ (R' ++ T):=by
   rw [← hLd,← hRd,← hTd,show 2*w=w+w by om,← List.drop_drop,List.take_append_drop,List.take_append_drop]
  have hA':=hA
  rw [e0,ptr,List.map_append,List.map_append,arr_append,arr_append] at hA'
  obtain ⟨aL,aR,aT⟩:=hA'
  simp only [List.length_map] at aR aT
  have st:StI s1 eb m K L R' (a+8*lo) (a+8*lo+8*L.length) (c+8*lo) :=
   ⟨u6,by rw [u15];congr 1;om,by rw [u7];congr 1;om,by rw [u16];congr 1;om,u28,by rw [u13];congr 1;om,aL.same m1,aR.same m1,
    fun x hx => hl x (by rw [e0];simp [hx]),fun x hx => hl x (by rw [e0];simp [hx]),hK.same m1,by om,by om,by om,e8,by om,by om,by om,eB,
    by om,by om,by omega⟩
  obtain ⟨N,hN⟩:∃ N,L.length+R'.length=N+1:=⟨L.length+R'.length - 1,by omega⟩
  obtain ⟨s2,k2,hk2,t2,a2,o2⟩:=mergeS hc N hN t1.pc st
  obtain ⟨s3,t3,m3⟩:=sE hc s2 t2.pc
  have j2:=t1.trans t2 clR
  have hM:MEMORY_BYTES=2 ^ 24:=rfl
  rw [t2.keep .x5,u5,j2.keep .x12,r12,tn (by om),tn (by om)] at t3
  have j3:=j2.trans t3 clR
  have o3:MemEqOutside [(c+8*lo,c+8*lo+8*(N+1))] s s3:=fun x hx => by rw [m3,o2 x hx,m1]
  have hMs:=mrg_srt hR.fst hR.snd
  rw [hLd,hRd] at hMs
  have hMl:=mrg_length K L R'
  by_cases c3:2*w < l.length
  · rw [if_pos (by om)] at t3 j3
    have q:∀ r ∈ [Reg.x14,.x12,.x10,.x11],s3.getReg r=s.getReg r:=fun r hr => j3.regs r (by revert r;dc)
    have hRT:=hR.rest
    rw [hTd] at hRT
    have eN:N+1=2*w:=by om
    obtain ⟨t,k,l',hk,ht,al,pl,rl,ol⟩:=ih (s:=s3) (lo:=lo+2*w) (l:=T) (by rw [eT];rw [Nat.mul_succ] at h1;om) (by om) (by om) t3.pc
     (by rw [t3.keep .x5,t2.keep .x5,u5];congr 1;om) (by rw [q _ (by simp),r14]) (by rw [q _ (by simp),r12]) (by rw [q _ (by simp),r10]) (by rw [q _ (by simp),r11])
     (by
      have:=aT.out o3 (by simp only [List.length_map];om) (by simp only [List.length_map];om)
      rwa [show a+8*lo+8*L.length+8*R'.length=a+8*(lo+2*w) by om] at this)
     (fun x hx => hl x (by rw [e0];simp [hx])) (hK.out o3 (leM eB) (by om)) hRT
    refine ⟨t,k1+k2+1+k,mrg K L R' ++ l',by om,j3.trans ht clR,?_,?_,Runs.cons hMs rl (Or.inl (by om)),fun x hx => ?_⟩
    · rw [ptr,List.map_append,arr_append]
      refine ⟨Arr.out (a2.same m3) ol (by simp only [List.length_map];om) (by simp only [List.length_map];om),?_⟩
      rw [List.length_map,show c+8*lo+8*(mrg K L R').length=c+8*(lo+2*w) by om];exact al
    · rw [e0,← List.append_assoc];exact (mrg_perm K L R').append pl
    · rw [outMono ol (by om) le_rfl x hx,outMono o3 le_rfl (by om) x hx]
  · rw [if_neg (by om)] at j3
    have T0:T=[]:=List.eq_nil_of_length_eq_zero (by om)
    refine ⟨s3,k1+k2+1,mrg K L R',by om,j3,a2.same m3,?_,?_,outMono o3 le_rfl (by om)⟩
    · rw [e0,T0,List.append_nil];exact mrg_perm K L R'
    · have:=Runs.cons (w:=2*w) (r:=[]) hMs (fun k => by simp [Srt]) (Or.inr ⟨by om,rfl⟩)
      rwa [List.append_nil] at this
abbrev clP:List Reg:=[.x5,.x6,.x7,.x10,.x11,.x13,.x14,.x15,.x16,.x17,.x28,.x29,.x30,.x31]
theorem passS (hc:SortBody image b) {eb m:Nat} {K:Nat -> Nat}:∀ (p:Nat) {s:MachineState} {a c w R:Nat} {l:List Nat},Geo a c eb m -> 0 < w -> w ≤ 2*m -> m ≤ w*2 ^ p ->
    m ≤ w*R -> l.length=m -> s.pc=ad b 9 -> s.getReg .x14=W64 (8*w) -> s.getReg .x12=W64 (8*m) -> s.getReg .x10=W64 a ->
    s.getReg .x11=W64 c -> Arr s a (ptr eb l) -> (∀ x ∈ l,x < m) -> Ks s eb m K -> Runs K w l ->
    ∃ t k l' a',k ≤ p*(16*m+21)+14*R+1 /\ Stp image b k 48 clP s t /\ (a'=a \/ a'=c) /\ t.getReg .x10=W64 a' /\ Arr t a' (ptr eb l') /\ l'.Perm l /\ Srt K l' /\
     Ks t eb m K /\ MemEqOutside [(a,a+8*m),(c,c+8*m)] s t:=by
 intro p
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 induction p with
 | zero =>
  intro s a c w R l g hw hw2 hp hR hl hpc r14 r12 r10 r11 hA hn hK hr
  have ab:=g.ab
  obtain ⟨t,ht,mt⟩:=sP hc s hpc
  rw [r14,r12,BVN (by om),BVN (by om),if_neg (by simp at hp;om)] at ht
  exact ⟨t,1,l,a,by om,⟨ht.run,ht.pc,ht.regs.mono (by dc)⟩,Or.inl rfl,(ht.keep .x10).trans r10,hA.same mt,List.Perm.refl _,hr.srt (by simp at hp;om),hK.same mt,
   fun x _ => mt x⟩
 | succ p ih =>
  intro s a c w R l g hw hw2 hp hR hl hpc r14 r12 r10 r11 hA hn hK hr
  have ab:=g.ab
  have cb:=g.cb
  obtain ⟨t,ht,mt⟩:=sP hc s hpc
  rw [r14,r12,BVN (by om),BVN (by om)] at ht
  by_cases c1:w < m
  · rw [if_pos (by om)] at ht
    obtain ⟨u,hu,u5,mu⟩:=sP2 hc t ht.pc
    have j1:=ht.trans hu clP
    have h1:m ≤ 2*w*((R+1) / 2):=by
     rcases Nat.even_or_odd' R with ⟨z,rfl | rfl⟩
     · rw [show (2*z+1) / 2=z by om];nlinarith
     · rw [show (2*z+1+1) / 2=z+1 by om];nlinarith
    have q1:∀ r ∈ [Reg.x14,.x12,.x10,.x11],u.getReg r=s.getReg r:=fun r hr => (hu.regs r (by revert r;dc)).trans (ht.regs r (by simp))
    obtain ⟨v,k,l',hk,hv,av,pv,rv,ov⟩:=runS hc g hw c1 ((R+1) / 2) (s:=u) (lo:=0) (l:=l) (by om) (by om) (by om) hu.pc u5 (by rw [q1 _ (by simp),r14])
     (by rw [q1 _ (by simp),r12]) (by rw [q1 _ (by simp),r10]) (by rw [q1 _ (by simp),r11]) ((hA.same mt).same mu) hn ((hK.same mt).same mu) hr
    obtain ⟨y,hy,y10,y11,y14,my⟩:=sW hc v hv.pc
    have q2:∀ r ∈ [Reg.x14,.x12,.x10,.x11],v.getReg r=s.getReg r:=fun r hr => (hv.regs r (by revert r;dc)).trans (q1 r hr)
    have oy:MemEqOutside [(c,c+8*m)] s y:=fun x hx => by rw [my,ov x hx,mu,mt]
    obtain ⟨z,k',l2,a',hk',hz,ha',z10,az,pz,sz,kz,oz⟩:=ih (s:=y) (a:=c) (c:=a) (w:=2*w) (R:=(R+1) / 2) (l:=l') g.swap (by om) (by om)
     (by rw [Nat.pow_succ] at hp;nlinarith) h1 (by rw [pv.length_eq,hl]) hy.pc
     (by rw [y14,q2 _ (by simp),r14,bv_shl_ofNat_eq _ 1 (by om) (by om)];congr 1;om)
     (by rw [hy.keep .x12,q2 _ (by simp),r12]) (by rw [y10,q2 _ (by simp),r11]) (by rw [y11,q2 _ (by simp),r10]) (av.same my) (fun x hx => hn x (pv.mem_iff.mp hx))
     (hK.out oy (leM g.eB) g.ce.symm) rv
    refine ⟨z,1+1+k+5+k',l2,a',?_,((j1.trans hv clP).trans hy clP).trans hz clP,ha'.symm,z10,az,pz.trans pv,sz,kz,fun x hx => ?_⟩
    · rw [hl] at hk;rw [Nat.succ_mul];om
    · rw [oz x (fun r hr => hx r (by simp at hr ⊢;tauto)),oy x (fun r hr => hx r (by simp at hr ⊢;tauto))]
  · rw [if_neg (by om)] at ht
    exact ⟨t,1,l,a,by om,⟨ht.run,ht.pc,ht.regs.mono (by dc)⟩,Or.inl rfl,(ht.keep .x10).trans r10,hA.same mt,List.Perm.refl _,hr.srt (by om),hK.same mt,
     fun x _ => mt x⟩
end ShrincsGolfCandidate.S2769.Machine.S54Kg.Tw
end KgOptSrSortLoop
section S54KgSrTwins
namespace ShrincsGolfCandidate.S2769.Machine.S54Kg.Tw
open ShrincsGolfCandidate.S2769.Machine.Sr
 (Srt mrg mrg_nil_left mrg_nil_right mrg_cons mrg_perm mrg_length mrg_srt
  Runs runs_one tw tw_mem tw_iff Dup tw_iff_dup dup_iff_count exists_dup_iff
  CODE_sort ad Arr keyAt)
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs
set_option maxRecDepth 8000
variable {image:Image} {b:Word}
abbrev tbit:Word:=1#64 <<< 48
open Classical in
def Mk (eb m:Nat) (P:Nat -> Prop) (s t:MachineState):Prop :=
 ∀ w:Word,t.getMem w=if ∃ j < m,P j /\ w=W64 (eb+24*j+16) then s.getMem w ||| tbit else s.getMem w
theorem Mk.refl {eb m:Nat} {P:Nat -> Prop} {s t:MachineState} (h:∀ a,t.getMem a=s.getMem a) (hP:∀ j,¬ P j):Mk eb m P s t:=fun w => by
 rw [if_neg (by rintro ⟨j,-,hj,-⟩;exact hP j hj),h]
theorem Mk.trans {eb m:Nat} {P Q O:Nat -> Prop} {s t u:MachineState} (h₁:Mk eb m P s t) (h₂:Mk eb m Q t u) (hO:∀ j,O j <-> P j \/ Q j):Mk eb m O s u:=fun w => by
 have e:(∃ j < m,O j /\ w=W64 (eb+24*j+16)) <->
     (∃ j < m,P j /\ w=W64 (eb+24*j+16)) \/ ∃ j < m,Q j /\ w=W64 (eb+24*j+16):=by
  constructor
  · rintro ⟨j,hj,ho,hw⟩
    rcases (hO j).mp ho with h | h
    · exact Or.inl ⟨j,hj,h,hw⟩
    · exact Or.inr ⟨j,hj,h,hw⟩
  · rintro (⟨j,hj,ho,hw⟩ | ⟨j,hj,ho,hw⟩)
    · exact ⟨j,hj,(hO j).mpr (Or.inl ho),hw⟩
    · exact ⟨j,hj,(hO j).mpr (Or.inr ho),hw⟩
 rw [h₂ w,h₁ w]
 by_cases p:∃ j < m,P j /\ w=W64 (eb+24*j+16)
 · by_cases q:∃ j < m,Q j /\ w=W64 (eb+24*j+16)
   · rw [if_pos q,if_pos p,if_pos (e.mpr (Or.inl p)),BitVec.or_assoc,BitVec.or_self]
   · rw [if_neg q,if_pos p,if_pos (e.mpr (Or.inl p))]
 · by_cases q:∃ j < m,Q j /\ w=W64 (eb+24*j+16)
   · rw [if_pos q,if_neg p,if_pos (e.mpr (Or.inr q))]
   · rw [if_neg q,if_neg p,if_neg (fun h => (e.mp h).elim p q)]
theorem Mk.other {eb m x:Nat} {P:Nat -> Prop} {s t:MachineState} (h:Mk eb m P s t) (hb:eb+24*m ≤ MEMORY_BYTES) (hx:x ≤ MEMORY_BYTES)
    (hn:∀ j < m,x ≠ eb+24*j+16):t.getMem (W64 x)=s.getMem (W64 x):=by
 rw [h,if_neg]
 rintro ⟨j,hj,-,e⟩
 exact ne' hx (by om) (hn j hj) e
open Classical in
theorem Mk.last {eb m j:Nat} {P:Nat -> Prop} {s t:MachineState} (h:Mk eb m P s t) (hb:eb+24*m ≤ MEMORY_BYTES) (hj:j < m) :
    t.getMem (W64 (eb+24*j+16))=s.getMem (W64 (eb+24*j+16)) ||| if P j then tbit else 0#64:=by
 rw [h]
 by_cases p:P j
 · rw [if_pos ⟨j,hj,p,rfl⟩,if_pos p]
 · rw [if_neg,if_neg p,BitVec.or_zero]
   rintro ⟨i,hi,hp,e⟩
   have:i=j:=by
    by_contra hne
    exact ne' (by om) (by om) (by om) e
   exact p (this ▸ hp)
theorem Mk.ks {eb m:Nat} {P:Nat -> Prop} {K:Nat -> Nat} {s t:MachineState} (h:Mk eb m P s t) (hb:eb+24*m ≤ MEMORY_BYTES) (hk:Ks s eb m K):Ks t eb m K:=fun j hj => by
 rw [← hk j hj];unfold keyAt
 rw [h.other hb (by om) (fun i hi => by om),h.other hb (by om) (fun i hi => by om)]
theorem Mk.arr {eb m a:Nat} {P:Nat -> Prop} {l:List Nat} {s t:MachineState} (h:Mk eb m P s t) (hb:eb+24*m ≤ MEMORY_BYTES) (ha:a+8*l.length ≤ MEMORY_BYTES)
    (hd:a+8*l.length ≤ eb \/ eb+24*m ≤ a) (hA:Arr s a l):Arr t a l:=fun i hi => by
 rw [h.other hb (by om) (fun j hj => by om)];exact hA i hi
abbrev clT:List Reg:=[.x5,.x6,.x10,.x17,.x29,.x30]
open Classical in
theorem twinS (hc:CodeAt image b CODE_sort) {eb m:Nat} {K:Nat -> Nat} (e8:eb % 8=0) (eB:eb+24*m ≤ 0xf80000):∀ (l:List Nat) {s:MachineState} {x a:Nat},
    s.pc=ad b 53 -> s.getReg .x10=W64 a -> s.getReg .x12=W64 (a+8*l.length) -> s.getReg .x31=tbit -> a % 8=0 -> a+8*l.length+8 ≤ 0xf80000 ->
    (a+8*l.length+8 ≤ eb \/ eb+24*m ≤ a) -> Arr s a (ptr eb (x :: l)) -> (∀ j ∈ x :: l,j < m) -> (x :: l).Nodup -> Ks s eb m K ->
    ∃ t k,k ≤ 18*l.length+1 /\ Stp image b k 71 clT s t /\ t.getReg .x17=(if ∃ j,tw K (x :: l) j then 1#64 else s.getReg .x17) /\ Mk eb m (tw K (x :: l)) s t:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 intro l
 induction l with
 | nil =>
  intro s x a hpc r10 r12 _ _ ab _ _ _ _ _
  obtain ⟨t,ht,mt⟩:=sT1 hc s hpc
  rw [r10,r12,if_neg (by simp)] at ht
  exact ⟨t,1,by simp,⟨ht.run,ht.pc,ht.regs.mono (by dc)⟩,by rw [if_neg (by simp [tw]),ht.keep .x17],Mk.refl mt (fun j => by simp [tw])⟩
 | cons y l ih =>
  intro s x a hpc r10 r12 r31 a8 ab ad hA hn hd hK
  have hl:(y :: l).length=l.length+1:=rfl
  rw [hl] at r12 ab ad
  obtain ⟨t,ht,mt⟩:=sT1 hc s hpc
  rw [r10,r12,tn (by om),tn (by om),if_pos (by om)] at ht
  obtain ⟨x0,hA1⟩:=arr_cons.mp hA
  obtain ⟨y0,-⟩:=arr_cons.mp hA1
  dsimp only at x0 y0
  have hx:x < m:=hn x (by simp)
  have hy:y < m:=hn y (by simp)
  have hxy:x ≠ y:=fun e => (List.nodup_cons.mp hd).1 (by simp [e])
  have t10:=(ht.keep .x10).trans r10
  obtain ⟨u,hu,u10,u29,u30,mu⟩:=sT2 hc t ht.pc (by rw [t10];exact ok a8 (by om)) (by rw [t10,ad8];exact ok (by om) (by om))
   (by rw [t10,mt,x0];exact ok (by om) (by om)) (by rw [t10,ad8,mt,y0];exact ok (by om) (by om))
  rw [t10,ad8,mt (W64 a),x0,mt (W64 (a+8)),y0,mt,mt] at hu
  rw [t10,ad8] at u10
  rw [t10,mt,x0] at u29
  rw [t10,ad8,mt,y0] at u30
  have mu':∀ a,u.getMem a=s.getMem a:=fun a => (mu a).trans (mt a)
  have kx:=hK x hx
  have ky:=hK y hy
  unfold keyAt at kx ky
  have bx:=(s.getMem (W64 (eb+24*x+8))).isLt
  have bY:=(s.getMem (W64 (eb+24*y+8))).isLt
  have goN:∀ v k,Stp image b k 53 clT s v -> k ≤ 10 -> K x ≠ K y -> v.getReg .x10=W64 (a+8) -> v.getReg .x17=s.getReg .x17 -> (∀ a,v.getMem a=s.getMem a) ->
      ∃ t k,k ≤ 18*(y :: l).length+1 /\ Stp image b k 71 clT s t /\ t.getReg .x17=(if ∃ j,tw K (x :: y :: l) j then 1#64 else s.getReg .x17) /\ Mk eb m (tw K (x :: y :: l)) s t:=by
   intro v k hv hk hne v10 v17 mv
   obtain ⟨z,k',hk',hz,z17,mz⟩:=ih (s:=v) (x:=y) (a:=a+8) hv.pc v10 (by rw [hv.keep .x12,r12];congr 1;om) ((hv.keep .x31).trans r31) (by om) (by om) (by om)
    (hA1.same mv) (fun j hj => hn j (List.mem_cons_of_mem _ hj)) (List.nodup_cons.mp hd).2 (hK.same mv)
   have e:∀ j,tw K (x :: y :: l) j <-> tw K (y :: l) j:=fun j => by simp [tw,hne]
   refine ⟨z,k+k',by om,hv.trans hz clT,?_,(Mk.refl (P:=fun _ => False) mv (fun _ => id)).trans mz (fun j => by rw [e];simp)⟩
   rw [z17,v17];simp only [e]
  have j1:=ht.trans hu clT
  by_cases c1:s.getMem (W64 (eb+24*x))=s.getMem (W64 (eb+24*y))
  · rw [if_pos c1] at hu j1
    obtain ⟨v,hv,mv⟩:=sT3 hc u hu.pc (by rw [u29,ad8];exact ok (by om) (by om)) (by rw [u30,ad8];exact ok (by om) (by om))
    rw [u29,u30,ad8,ad8,mu',mu'] at hv
    have mv':∀ a,v.getMem a=s.getMem a:=fun a => (mv a).trans (mu' a)
    have j2:=j1.trans hv clT
    have v10:=(hv.keep .x10).trans u10
    have v17:v.getReg .x17=s.getReg .x17:=by rw [hv.keep .x17,hu.keep .x17,ht.keep .x17]
    by_cases c2:s.getMem (W64 (eb+24*x+8))=s.getMem (W64 (eb+24*y+8))
    · rw [if_pos c2] at hv j2
      have hk:K x=K y:=by rw [← kx,← ky,c1,c2]
      have v29:=(hv.keep .x29).trans u29
      have v30:=(hv.keep .x30).trans u30
      obtain ⟨w,hw,w17,mw⟩:=sT4 hc v hv.pc (by rw [v29,ad8];exact ok (by om) (by om)) (by rw [v30,ad8];exact ok (by om) (by om))
       (by rw [v29,v30,ad8,ad8];exact ne' (by om) (by om) (by om))
      have j3:=j2.trans hw clT
      have mk1:Mk eb m (fun j => j=x \/ j=y) s w:=fun q => by
       rw [mw,v29,v30,ad8,ad8,j2.keep .x31,r31,mv',mv',mv']
       by_cases q1:q=W64 (eb+24*y+16)
       · rw [if_pos q1,if_pos ⟨y,hy,Or.inr rfl,q1⟩,q1]
       · by_cases q2:q=W64 (eb+24*x+16)
         · rw [if_neg q1,if_pos q2,if_pos ⟨x,hx,Or.inl rfl,q2⟩,q2]
         · rw [if_neg q1,if_neg q2,if_neg]
           rintro ⟨j,-,rfl | rfl,e⟩
           · exact q2 e
           · exact q1 e
      obtain ⟨z,k',hk',hz,z17,mz⟩:=ih (s:=w) (x:=y) (a:=a+8) hw.pc ((hw.keep .x10).trans v10) (by rw [j3.keep .x12,r12];congr 1;om) ((j3.keep .x31).trans r31) (by om)
       (by om) (by om) (mk1.arr (leM eB) (by simp only [List.length_map];om) (by simp only [List.length_map];om) hA1) (fun j hj => hn j (List.mem_cons_of_mem _ hj)) (List.nodup_cons.mp hd).2 (mk1.ks (leM eB) hK)
      refine ⟨z,1+6+3+8+k',by om,j3.trans hz clT,?_,mk1.trans mz (fun j => by simp [tw,hk])⟩
      rw [z17,w17,ite_self,if_pos ⟨x,Or.inl ⟨hk,Or.inl rfl⟩⟩]
    · rw [if_neg c2] at j2
      have c2':(s.getMem (W64 (eb+24*x+8))).toNat ≠ (s.getMem (W64 (eb+24*y+8))).toNat:=fun e => c2 (BVE e)
      have c1':=congrArg BitVec.toNat c1
      exact goN v _ j2 (by om) (by om) v10 v17 mv'
  · rw [if_neg c1] at j1
    have c1':(s.getMem (W64 (eb+24*x))).toNat ≠ (s.getMem (W64 (eb+24*y))).toNat:=fun e => c1 (BVE e)
    exact goN u _ j1 (by om) (by om) u10 (by rw [hu.keep .x17,ht.keep .x17]) mu'
theorem subL:∀ r ∈ Reg.x12 :: clP,r ∈ leafClob:=by dc
theorem fillS (hc:SortBody image b) {a eb m:Nat} (a8:a % 8=0) (ab:a+8*m+8 ≤ 0xf80000):∀ (N:Nat) {s:MachineState} {i:Nat},i+N+1=m -> s.pc=ad b 4 ->
    s.getReg .x5=W64 (a+8*i) -> s.getReg .x6=W64 (a+8*m) -> s.getReg .x13=W64 (eb+24*i) ->
    ∃ t,Stp image b (4*(N+1)) 8 [.x5,.x13] s t /\ Arr t (a+8*i) (ptr eb (List.range' i (N+1))) /\ MemEqOutside [(a+8*i,a+8*m)] s t:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 intro N
 induction N with
 | zero =>
  intro s i hi hpc r5 r6 r13
  obtain ⟨t,ht,-,-,mt⟩:=sF hc s hpc (by rw [r5];exact ok (by om) (by om))
  rw [r5,r6,ad8,tn (by om),tn (by om),if_neg (by om)] at ht
  rw [r5,r13] at mt
  exact ⟨t,ht,arr_cons.mpr ⟨by rw [mt,if_pos rfl],Arr.nil _ _⟩,memOut mt (by om) (by om)⟩
 | succ N ih =>
  intro s i hi hpc r5 r6 r13
  obtain ⟨t,ht,t5,t13,mt⟩:=sF hc s hpc (by rw [r5];exact ok (by om) (by om))
  rw [r5,r6,ad8,tn (by om),tn (by om),if_pos (by om)] at ht
  rw [r5,r13] at mt
  obtain ⟨u,hu,au,ou⟩:=ih (s:=t) (i:=i+1) (by om) ht.pc (by rw [t5,r5,ad8];congr 1) ((ht.keep .x6).trans r6) (by rw [t13,r13,ad8];congr 1)
  have j:=ht.trans hu [.x5,.x13]
  rw [show 4+4*(N+1)=4*(N+1+1) by om] at j
  refine ⟨u,j,?_,fun x hx => ?_⟩
  · rw [List.range'_succ]
    refine arr_cons.mpr ⟨?_,au⟩
    rw [ou _ (fun r hr => by rw [List.mem_singleton.mp hr,tn (by om)];dsimp only;om),mt,if_pos rfl]
  · rw [outMono ou (by om) le_rfl x hx,memOut mt (v:=a+8*m) (by om) (by om) x hx]
open Classical in
theorem sort_spec (hc:CodeAt image b CODE_sort) {s:MachineState} {a c eb m:Nat} (g:Geo a c eb m) (hpc:s.pc=b) (r25:s.getReg .x25=W64 m)
    (r10:s.getReg .x10=W64 a) (r11:s.getReg .x11=W64 c) (r13:s.getReg .x13=W64 eb) (r17:s.getReg .x17=0#64) :
    ∃ t k,k ≤ Nat.clog 2 m*(16*m+21)+36*m+3 /\ SafeSteps image s k k t /\
     t.getReg .x17=(if ∃ j < m,Dup (keyAt s eb) m j then 1#64 else 0#64) /\
     (∀ j < m,t.getMem (W64 (eb+24*j))=s.getMem (W64 (eb+24*j)) /\
      t.getMem (W64 (eb+24*j+8))=s.getMem (W64 (eb+24*j+8)) /\
      t.getMem (W64 (eb+24*j+16))=s.getMem (W64 (eb+24*j+16)) ||| if Dup (keyAt s eb) m j then tbit else 0#64) /\
     Ret s t leafClob [(a,a+8*m),(c,c+8*m),(eb,eb+24*m)]:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have ab:=g.ab
 have cb:=g.cb
 have eB:=g.eB
 obtain ⟨s1,h1,e12,m1⟩:=sA hc s (by rw [hpc];exact (BVZ b).symm)
 rw [r25,bv_shl_ofNat_eq _ 3 (by om) (by om)] at h1 e12
 have fin:∀ (t:MachineState) (k:Nat),Stp image b k 71 (.x12 :: clP) s t ->
     ∃ u,SafeSteps image s (k+1) (k+1) u /\ (∀ r,u.getReg r=t.getReg r) /\ (∀ w,u.getMem w=t.getMem w) /\ u.pc=s.getReg .x1 &&& ~~~1#64:=fun t k h =>
  ⟨_,h.run.trans (SafeSteps.of_ret hc 71 rfl t h.pc),fun r => MGR ..,fun w => MGM ..,by rw [← h.keep .x1];rfl⟩
 rcases Nat.eq_zero_or_pos m with rfl | hm
 · rw [if_pos (by simp)] at h1
   obtain ⟨u,su,ru,mu,pu⟩:=fin s1 2 ⟨h1.run,h1.pc,h1.regs.mono (by dc)⟩
   refine ⟨u,3,by om,su,by rw [ru,h1.keep .x17,r17,if_neg (by simp)],fun j hj => absurd hj (Nat.not_lt_zero j),pu,fun r hr => ?_,fun w _ => by rw [mu,m1]⟩
   rw [ru];exact h1.regs r (fun h => hr (subL r (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp h)))))
 have ne0:¬ W64 (m*2 ^ 3)=0#64:=fun e => by
  have:=congrArg BitVec.toNat e
  rw [BVN (by om)] at this
  simp at this;om
 rw [if_neg ne0] at h1
 obtain ⟨s2,h2,e5,e6,m2⟩:=sB (Or.inl hc) s1 h1.pc
 obtain ⟨N,hN⟩:∃ N,m=N+1:=⟨m - 1,by omega⟩
 obtain ⟨s3,h3,a3,o3⟩:=fillS (Or.inl hc) g.a8 ab N (s:=s2) (i:=0) (by om) h2.pc (by rw [e5,h1.keep .x10,r10];rfl) (by rw [e6,h1.keep .x10,r10,e12,ad8];congr 1;om)
  (by rw [h2.keep .x13,h1.keep .x13,r13];rfl)
 obtain ⟨s4,h4,e14,m4⟩:=sG (Or.inl hc) s3 h3.pc
 have j4:=((h1.trans h2 (.x12 :: clP)).trans h3 (.x12 :: clP)).trans h4 (.x12 :: clP)
 have k4:∀ r ∈ [Reg.x10,.x11],s4.getReg r=s.getReg r:=fun r hr =>
  (h4.regs r (by revert r;dc)).trans ((h3.regs r (by revert r;dc)).trans ((h2.regs r (by revert r;dc)).trans (h1.regs r (by revert r;dc))))
 have f12:s4.getReg .x12=W64 (8*m):=by rw [h4.keep .x12,h3.keep .x12,h2.keep .x12,e12];congr 1;om
 have o4:MemEqOutside [(a,a+8*m)] s s4:=fun w hw => by rw [m4,o3 w hw,m2,m1]
 have K0:Ks s eb m (keyAt s eb):=fun _ _ => rfl
 rw [← hN,← List.range_eq_range'] at a3
 obtain ⟨s5,k5,l,a',hk5,h5,ha',f10,a5,p5,t5,K5,o5⟩:=passS (Or.inl hc) (Nat.clog 2 m) (s:=s4) (w:=1) (R:=m) (l:=List.range m) g (by om) (by om)
  (by rw [Nat.one_mul];exact Nat.le_pow_clog (by om) m) (by om) List.length_range h4.pc e14 f12 (by rw [k4 _ (by simp),r10]) (by rw [k4 _ (by simp),r11]) (a3.same m4)
  (fun x hx => List.mem_range.mp hx) (K0.out o4 (leM eB) g.ae.symm) (runs_one _ _)
 obtain ⟨s6,h6,g12,g17,g31,m6⟩:=sT0 hc s5 h5.pc
 have hl:l.length=m:=by rw [p5.length_eq,List.length_range]
 obtain ⟨x,l,rfl⟩:∃ x l',l=x :: l':=by
  cases l with
  | nil => simp at hl;om
  | cons x l => exact ⟨x,l,rfl⟩
 rw [List.length_cons] at hl
 have ga:a' % 8=0 /\ a'+8*m+8 ≤ 0xf80000 /\ (a'+8*m ≤ eb \/ eb+24*m ≤ a'):=by
  rcases ha' with rfl | rfl
  · exact ⟨g.a8,ab,g.ae⟩
  · exact ⟨g.c8,cb,g.ce⟩
 obtain ⟨s7,k7,hk7,h7,g7,mk7⟩:=twinS hc g.e8 eB l (s:=s6) (x:=x) (a:=a') h6.pc ((h6.keep .x10).trans f10)
  (by
   rw [g12,f10,h5.keep .x12,f12,ad8]
   apply BVE
   rw [BVA,BVN (by om),BVN (by om)]
   simp only [BVO];om)
  g31 ga.1 (by om) (by om) (a5.same m6) (fun j hj => List.mem_range.mp (p5.mem_iff.mp hj)) (p5.nodup_iff.mpr List.nodup_range) (K5.same m6)
 have tw':=tw_iff_dup p5 t5
 have o6:MemEqOutside [(a,a+8*m),(c,c+8*m)] s s6:=fun w hw => by
  rw [m6,o5 w hw,o4 w (fun r hr => hw r (by simp at hr ⊢;tauto))]
 have hE:∀ y,eb ≤ y -> y < eb+24*m -> s6.getMem (W64 y)=s.getMem (W64 y):=fun y h1 h2 => o6 _ (fun r hr => by
  have ae:=g.ae
  have ce:=g.ce
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rw [tn (by om)]
  rcases hr with rfl | rfl <;> dsimp only <;> om)
 have j7:=((j4.trans h5 (.x12 :: clP)).trans h6 (.x12 :: clP)).trans h7 (.x12 :: clP)
 obtain ⟨u,su,ru,mu,pu⟩:=fin s7 _ j7
 refine ⟨u,_,?_,su,?_,fun j hj => ⟨?_,?_,?_⟩,pu,fun r hr => ?_,fun w hw => ?_⟩
 · om
 · rw [ru,g7,g17];simp only [tw']
 · rw [mu,mk7.other (leM eB) (by om) (fun i hi => by om),hE _ (by om) (by om)]
 · rw [mu,mk7.other (leM eB) (by om) (fun i hi => by om),hE _ (by om) (by om)]
 · rw [mu,mk7.last (leM eB) hj,hE _ (by om) (by om)];simp only [tw',hj,true_and]
 · rw [ru];exact j7.regs r (fun h => hr (subL r h))
 · rw [mu,mk7 w,if_neg,o6 w (fun r hr => hw r (by simp at hr ⊢;tauto))]
   rintro ⟨j,hj,-,rfl⟩
   have:=hw (eb,eb+24*m) (by simp)
   rw [tn (by om)] at this;dsimp only at this;om
end ShrincsGolfCandidate.S2769.Machine.S54Kg.Tw
end S54KgSrTwins
namespace ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
theorem codeAt_s54Kg_sort :
    CodeAt s54KgImage (S54_PC_ms_twins+24#64) ShrincsGolfCandidate.S2769.Machine.Sr.CODE_sort:=by
 have h:=CodeAt.sub codeAt_ms_twins 6 72 (by decide +kernel)
 have heq:(CODE_ms_twins.drop 6).take 72=ShrincsGolfCandidate.S2769.Machine.Sr.CODE_sort:=by
  decide +kernel
 rw [heq] at h
 exact h
end ShrincsGolfCandidate.S2769.Machine.S54Kg
end
