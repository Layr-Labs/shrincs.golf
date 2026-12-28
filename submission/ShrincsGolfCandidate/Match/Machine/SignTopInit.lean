import ShrincsGolfCandidate.Match.Machine.SgCache
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Begin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.RodInit (prf_lo prf_hi)
open ShrincsGolfCandidate.S2769.Scheme
open Starts (Parts)
open StrideRun
open ShrincsGolfCandidate.S54 (seedOf)
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
def packet : List (BitVec 32) := [
  0x00001b37#32,0x00200313#32,0x006b3023#32,0x00003303#32,0x006b3423#32,
  0x00803303#32,0x006b3823#32,0x03003303#32,0x006b3c23#32,0x03803303#32,
  0x026b3023#32,0x04003303#32,0x026b3423#32,0x04803303#32,0x026b3823#32,
  0x020b3c23#32,0x000b0513#32,0x04000593#32,0x040b0613#32,0x00000293#32]
def ask : List (BitVec 32) := [0x00000073#32,0x00060513#32]
def code := packet ++ (ask ++ samplerCode)
shrincs_block packetBlock := symRun { noAlias := true } packet 0x1000#64 20
shrincs_block pointer := symRun {} (ask.drop 1) 0x1000#64 1
variable {im : Image} {p : Parts} {pc : Word} {s : MachineState}
    {sk : SecretKey} {msg : Message} {top : Scheme.Top}
def privateFrame := [(0x1000,0x1060)]
structure Prepared (s : MachineState) (sk : SecretKey) (msg : Message) : Prop where
  x5 : s.getReg .x5 = 0
  x10 : s.getReg .x10 = 0x1000
  x11 : s.getReg .x11 = 64
  x12 : s.getReg .x12 = 0x1040
  x22 : s.getReg .x22 = 0x1000
  query : hashInput s = wirePrfMsg (skPrfOf sk) msg
  msgAt : Suffix s msg
theorem prepare (hc : CodeAt im pc packet) (hp : s.pc = pc) (inp : p.Inputs s sk msg) :
    ∃ t, Steps im s 20 20 t ∧ t.pc = pc+80 ∧ Prepared t sk msg ∧
      t.getReg .x2 = s.getReg .x2 ∧ MemEqOutside privateFrame s t := by
  let u := packetBlock.res.st.toState s (packetBlock.res.pc.eval s + (pc - 0x1000#64))
  have run : Steps im s 20 20 u := symRun_reloc packetBlock rfl hc s hp (by
    simp only [Result.obligs,packetBlock.res,Oblig.all])
  have tail : Suffix u msg := by
    refine ⟨?_,rfl⟩
    intro i hi
    interval_cases i
    exacts [inp.2.2.1 0 (by decide),inp.2.2.1 1 (by decide),inp.2.2.1 2 (by decide),inp.2.2.1 3 (by decide)]
  refine ⟨u,run,bv_reloc_pc0 pc 80,⟨rfl,rfl,rfl,rfl,rfl,?_,tail⟩,rfl,?_⟩
  · unfold wirePrfMsg
    apply hashInput_eq_mkQuery u 0x1000 1 le_rfl _ rfl rfl (by decide) (by decide)
    intro i hi
    have le : i < 8 := hi
    interval_cases i
    exacts [rfl,(inp.2.1 0 (by decide)).trans (prf_lo sk),(inp.2.1 1 (by decide)).trans (prf_hi sk),
      tail.1 0 (by decide),tail.1 1 (by decide),tail.1 2 (by decide),tail.1 3 (by decide),tail.2]
  · exact SymState.memEqOutside _ _ fun kv hkv a ha => by
      have out := ha _ (List.mem_singleton.2 rfl)
      simp only [packetBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rintro rfl <;> simp [Addr.eval] at out
theorem sample (hc : CodeAt im pc (ask ++ samplerCode)) (hp : s.pc = pc)
    (pre : Prepared s sk msg) :
    SimRun im s (hQuery (wirePrfMsg (skPrfOf sk) msg)) 47 fun t x c =>
      t.pc = pc+188 ∧ Holds t (seedOf x) 0 ∧ Suffix t msg ∧
      t.getReg .x22 = 0x1000 ∧ t.getReg .x2 = s.getReg .x2 ∧
      MemEqOutside privateFrame s t ∧ c = ⟨47,182,1,1⟩ := by
  obtain ⟨a,b⟩ := Fold91.split_code hc
  have hf : fetch im s = some (.base .ECALL) :=
    (CodeAt.fetch_at a 0 0x73#32 rfl s (hp.trans (BitVec.add_zero pc).symm)).trans decode_ecall
  have hv := hashArgumentsValid_of s _ _ 1 pre.x10 pre.x11 pre.x12 le_rfl
    (by decide) (by decide) (by decide) (by decide)
  refine (SimRun.of_hash hf pre.x5 hv pre.query).then_steps_var (M := 46) ?_
  rintro _ x _ ⟨rfl,rfl⟩ _
  have wr := writeHash_getMem_words s x
  rw [pre.x12] at wr
  have out : MemEqOutside [(0x1040,0x1060)] s (writeHash s x) := by
    intro q hq
    have off := hq _ (List.mem_singleton.2 rfl)
    apply writeHash_getMem_ne <;> rw [pre.x12] <;> rintro rfl <;> revert off <;> decide
  have pos : (writeHash s x).pc = pc+4 := by rw [writeHash_pc,hp]; rfl
  have step := symRun_reloc pointer rfl (CodeAt.sub a 1 1 (by decide)) _ pos trivial
  let u := pointer.res.st.toState (writeHash s x) (pointer.res.pc.eval (writeHash s x) + (pc+4 - 0x1000#64))
  have ans : Reply u x := ⟨⟨wr.1,wr.2.1,wr.2.2.1,wr.2.2.2⟩,(writeHash_getReg s x _).trans pre.x12⟩
  obtain ⟨t,run,last,salt,reg,mem⟩ := sampler_run b u
    ((bv_reloc_pc0 (pc+4) 4).trans (BitVec.add_assoc pc 4 4)) x ans
  refine ⟨46,52,_,le_rfl,step.trans run,last.trans (BitVec.add_assoc pc 8 180),salt,?_,
    (reg _ (by decide)).trans ((writeHash_getReg s x _).trans pre.x22),
    (reg _ (by decide)).trans (writeHash_getReg s x .x2),?_,rfl⟩
  · refine ⟨fun i hi => (mem _).trans ((out _ ?_).trans (pre.msgAt.1 i hi)),
      (mem _).trans ((out _ (by decide)).trans pre.msgAt.2)⟩
    interval_cases i <;> decide
  · intro q hq
    exact (mem _).trans (out _ (by simp [privateFrame] at hq ⊢; omega))
structure First (p : Parts) (s : MachineState) (sk : SecretKey) (msg : Message)
    (top : Scheme.Top) (x : BitVec 256) : Prop extends Release.Ready p s sk msg top where
  salt : Holds s (seedOf x) 0
  suffixAt : Suffix s msg
  base : s.getReg .x22 = 0x1000
section SignVmGuest
open SignVmSafe
theorem prepare_safe (hc : CodeAt im pc packet) (hp : s.pc = pc) (inp : p.Inputs s sk msg) :
    ∃ t, SafeSteps im s 20 20 t ∧ t.pc = pc+80 ∧ Prepared t sk msg ∧
      t.getReg .x2 = s.getReg .x2 ∧ MemEqOutside privateFrame s t := by
  have hsf := symRun_safe_reloc packetBlock rfl hc s hp
    (by simp only [obligsSafe,packetBlock.res,obligAllSafe,obligHoldsSafe,Addr.eval,E.eval])
  obtain ⟨t, hst, hpost⟩ := prepare hc hp inp
  exact ⟨_, Steps.det hsf.toSteps hst ▸ hsf, hpost⟩
theorem sampler_run_safe (code : CodeAt im pc samplerCode)
    (s : MachineState) (hp : s.pc = pc) (x : BitVec 256) (hx : Reply s x) :
    ∃ t, SafeSteps im s 45 51 t ∧ t.pc = pc + 180 ∧ Holds t (seedOf x) 0 ∧
      RegsPreserved [.x6,.x7,.x8,.x9,.x18,.x19] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have ho : obligsSafe samplerBlock.res s := by
    simp only [obligsSafe, samplerBlock.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, hx.ptr]
    decide
  have hsf := symRun_safe_reloc samplerBlock (by decide) code s hp ho
  obtain ⟨t, hst, hpost⟩ := sampler_run code s hp x hx
  exact ⟨_, Steps.det hsf.toSteps hst ▸ hsf, hpost⟩
theorem sample_vm {hostIm guestIm : Image} {retPC enterPC : Word}
    (E : VmEngine hostIm guestIm retPC enterPC)
    (hc : CodeAt guestIm pc (ask ++ samplerCode)) (hp : s.pc = pc)
    (pre : Prepared s sk msg) :
    VmRun E s (hQuery (wirePrfMsg (skPrfOf sk) msg)) (23 + 30 * 46) fun t x c =>
      t.pc = pc+188 ∧ Holds t (seedOf x) 0 ∧ Suffix t msg ∧
      t.getReg .x22 = 0x1000 ∧ t.getReg .x2 = s.getReg .x2 ∧
      MemEqOutside privateFrame s t ∧ c.steps ≤ 23 + 30 * 46 ∧
      c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * 1 + 23 + 30 * 46 ∧ c.blocks = 1 ∧ c.calls = 1 := by
  obtain ⟨a,b⟩ := Fold91.split_code hc
  have hf : fetch guestIm s = some (.base .ECALL) :=
    (CodeAt.fetch_at a 0 0x73#32 rfl s (hp.trans (BitVec.add_zero pc).symm)).trans decode_ecall
  have hv := hashArgumentsValid_of s _ _ 1 pre.x10 pre.x11 pre.x12 le_rfl
    (by decide) (by decide) (by decide) (by decide)
  have hsafe : SafeHash s := by unfold SafeHash; rw [pre.x10, pre.x11, pre.x12]; decide
  refine (VmRun.of_hash (E := E) hf pre.x5 hv hsafe pre.query).then_steps_var (M := 46) ?_
  rintro _ x c1 ⟨rfl, h1s, h1c, h1b, h1cl⟩ _
  have wr := writeHash_getMem_words s x
  rw [pre.x12] at wr
  have out : MemEqOutside [(0x1040,0x1060)] s (writeHash s x) := by
    intro q hq
    have off := hq _ (List.mem_singleton.2 rfl)
    apply writeHash_getMem_ne <;> rw [pre.x12] <;> rintro rfl <;> revert off <;> decide
  have pos : (writeHash s x).pc = pc+4 := by rw [writeHash_pc,hp]; rfl
  have step := symRun_safe_reloc pointer rfl (CodeAt.sub a 1 1 (by decide)) _ pos trivial
  let u := pointer.res.st.toState (writeHash s x) (pointer.res.pc.eval (writeHash s x) + (pc+4 - 0x1000#64))
  have ans : Reply u x := ⟨⟨wr.1,wr.2.1,wr.2.2.1,wr.2.2.2⟩,(writeHash_getReg s x _).trans pre.x12⟩
  obtain ⟨t,run,last,salt,reg,mem⟩ := sampler_run_safe b u
    ((bv_reloc_pc0 (pc+4) 4).trans (BitVec.add_assoc pc 4 4)) x ans
  refine ⟨46,52,t,le_rfl,step.trans run,?_⟩
  intro c_tail hts htc htb htcl
  refine ⟨last.trans (BitVec.add_assoc pc 8 180),salt,?_,
    (reg _ (by decide)).trans ((writeHash_getReg s x _).trans pre.x22),
    (reg _ (by decide)).trans (writeHash_getReg s x .x2),?_,?_,?_,?_,?_⟩
  · refine ⟨fun i hi => (mem _).trans ((out _ ?_).trans (pre.msgAt.1 i hi)),
      (mem _).trans ((out _ (by decide)).trans pre.msgAt.2)⟩
    interval_cases i <;> decide
  · intro q hq
    exact (mem _).trans (out _ (by simp [privateFrame] at hq ⊢; omega))
  · simp only [ExecCost.add]; omega
  · have hqb : (wirePrfMsg (skPrfOf sk) msg).blocks = 1 := rfl
    rw [hqb] at h1c; simp only [ExecCost.add]; omega
  · have hqb : (wirePrfMsg (skPrfOf sk) msg).blocks = 1 := rfl
    simp only [ExecCost.add, h1b, htb, hqb]
  · simp only [ExecCost.add, h1cl, htcl]
end SignVmGuest
end ShrincsGolfCandidate.S2769.Machine.Survive.Begin
