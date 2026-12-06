import ShrincsGolfCandidate.Caps2833.Forest.GateTable
import ShrincsGolfCandidate.Caps2833.WireQuotLane

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests OracleComp OracleSpec
set_option autoImplicit false

theorem dispatch (s : MachineState) (raw : Wire.Raw) (msg : Message)
    (pc : s.pc=0x29f0#64) (ra : s.getReg .x1=0x100c#64) (sp : s.getReg .x2=0xe00000#64)
    (ro : Wire.RV.constantsAt verifyImage s) (wire : Wire.RV.wireAt s raw) (msgIn : MsgAt s msg) :
    SimRun verifyImage s (qQuery (hmsgQuery (Wire.readSalt (Wire.readPlane raw)) msg)) 1101
      (fun t ans fee=>MemEqOutside prefixRanges s t ∧
        if (decode ans).isNone then
          verifyForestPostExact s raw (1100+ORACLE_QUERY_RISCV_CYCLES) t none fee
        else acceptEntry t ans raw msg ∧ fee.steps≤1086 ∧ fee.cycles≤1085+ORACLE_QUERY_RISCV_CYCLES ∧
          fee.blocks=1 ∧ fee.calls=1) :=
  dispatch_from_entry WireSaltEnd.read_salt_spec s raw msg pc ra sp ro wire msgIn
#print axioms dispatch
end ShrincsGolfCandidate.Caps2833.Forest.Physical
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

private theorem hmsg_dispatch_saved (s : MachineState) (pc : s.pc=0x2a3c#64) (sp : s.getReg .x2=forestSp)
    (salt : Nat) (msg : Message) (hs : SaltAt s salt) (hm : MsgAt s msg)
    (ro : Verify.Initial.ReadOnly s) (saved : s.getMem 0xdffff8#64=0x100c#64) :
    SimRun verifyImage s (qQuery (hmsgQuery salt msg)) 52 (fun t ans c =>
      MemEqOutside [(0xdfff18,0xdfff98)] s t ∧
      (if (decode ans).isNone then
        t.pc=0x100c#64 ∧ t.getReg .x1=0x100c#64 ∧ t.getReg .x2=0xe00000#64 ∧ t.getReg .x10=1#64 ∧
        c=⟨52,51+ORACLE_QUERY_RISCV_CYCLES,1,1⟩
      else t.getReg .x8=0x1080#64 ∧ t.pc=0x2ad0#64 ∧ t.getReg .x2=forestSp ∧
        (t.getMem 0xdfff18#64=ans.extractLsb' (64*0) 64 ∧ t.getMem 0xdfff20#64=ans.extractLsb' (64*1) 64 ∧
         t.getMem 0xdfff28#64=ans.extractLsb' (64*2) 64 ∧ t.getMem 0xdfff30#64=ans.extractLsb' (64*3) 64) ∧ c=⟨37,36+ORACLE_QUERY_RISCV_CYCLES,1,1⟩)) := by
  apply (hmsg_gate s pc sp salt msg hs hm (gate_data s ro)).then_steps_var (M:=15)
  rintro t ans c ⟨rpc,flag,mem,regs,rfl⟩ _
  have bound : MemEqOutside [(0xdfff18,0xdfff98)] s t :=
    fun a outside=>(mem a).trans (hmsg_frame s sp ans a outside)
  have tsp : t.getReg .x2=forestSp := by
    rw [regs .x2 (by decide),writeHash_getReg]
    exact sp
  by_cases reject : (decode ans).isNone=true
  · rw [if_pos reject] at rpc
    have link : t.getMem 0xdffff8#64=0x100c#64 :=
      (bound _ (by decide)).trans saved
    obtain ⟨steps,ret,ra,stack,rv,mem'⟩:=forest_return_steps t rpc tsp link
    refine ⟨15,15,_,le_rfl,steps,fun a outside=>(mem' a).trans (bound a outside),?_⟩
    rw [if_pos reject]
    exact ⟨ret,ra,stack,rv.trans flag,rfl⟩
  · rw [if_neg reject] at rpc
    refine ⟨0,0,t,by decide,Steps.refl _,bound,?_⟩
    rw [if_neg reject]
    have raw:=writeHash_getMem_words (hmsgReady s) ans
    rw [(hmsg_regs s sp).2.2.2.2] at raw
    obtain ⟨a,b,d,e⟩:=raw
    have claim : t.getReg .x8=0x1080#64 := by rw [regs .x8 (by decide),writeHash_getReg];rfl
    exact ⟨claim,rpc,tsp,⟨(mem _).trans a,(mem _).trans b,(mem _).trans d,(mem _).trans e⟩,rfl⟩
theorem dispatch_counted (s : MachineState) (raw : Wire.Raw) (msg : Message)
    (pc : s.pc=0x29f0#64) (ra : s.getReg .x1=0x100c#64) (sp : s.getReg .x2=0xe00000#64)
    (ro : Wire.RV.constantsAt verifyImage s) (wire : Wire.RV.wireAt s raw) (msgIn : MsgAt s msg) :
    SimRun verifyImage s (qQuery (hmsgQuery (Wire.readSalt (Wire.readPlane raw)) msg)) 1101
      (fun t ans fee=>MemEqOutside prefixRanges s t ∧
        if (decode ans).isNone then
          verifyForestPostExact s raw (1100+ORACLE_QUERY_RISCV_CYCLES) t none fee
        else acceptEntry t ans raw msg ∧ fee.steps≤1086 ∧ fee.cycles≤1085+ORACLE_QUERY_RISCV_CYCLES ∧
          fee.blocks=1 ∧ fee.calls=1 ∧ fee.steps≤fee.cycles ∧ t.getReg .x8=0x1080#64) := by
  obtain ⟨mid,k,c,work,kc,lim,p,stk,link,salt,hm,hw,roMid,fr⟩:=forest_prefix WireSaltEnd.read_salt_spec s raw msg pc ra sp ro wire msgIn
  have gate:=hmsg_dispatch_saved mid p stk _ msg salt hm roMid link
  apply (SimRun.steps_then work gate).conseq (by omega)
  rintro t ans fee ⟨sub,⟨fr',branch⟩,_,rfl⟩ _
  have small : MemEqOutside prefixRanges mid t := fr'.mono (by intro a out;simp [prefixRanges] at out ⊢;omega)
  have both:=fr.trans small
  refine ⟨both,?_⟩
  by_cases reject : (decode ans).isNone=true
  · rw [if_pos reject] at branch ⊢
    obtain ⟨done,ret,st,flag,rfl⟩:=branch
    refine ⟨⟨done,ret,st,both _ (by decide),both _ (by decide),(ro_iff t).mpr (ro_preserved small roMid),
      ?_,?_,rfl,?_,rfl⟩,fun _ e=>nomatch e⟩
    · change k+52≤c+(51+ORACLE_QUERY_RISCV_CYCLES)
      have := (by decide : 1≤ORACLE_QUERY_RISCV_CYCLES)
      omega
    · change c+(51+ORACLE_QUERY_RISCV_CYCLES)≤1100+ORACLE_QUERY_RISCV_CYCLES
      omega
    · rw [flag];decide
  · rw [if_neg reject] at branch ⊢
    obtain ⟨claim,pc',stack',dig,rfl⟩:=branch
    refine ⟨⟨pc',stack',(fr' _ (by decide)).trans link,dig,msg_preserved small hm,wire_preserved small hw,
      ro_preserved small roMid⟩,?_,?_,rfl,rfl,?_,claim⟩
    · change k+37≤1086;omega
    · change c+(36+ORACLE_QUERY_RISCV_CYCLES)≤1085+ORACLE_QUERY_RISCV_CYCLES;omega
    · change k+37≤c+166;omega
#print axioms dispatch_counted
end ShrincsGolfCandidate.Caps2833.Forest.Physical
end
