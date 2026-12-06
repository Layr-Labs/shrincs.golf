import ShrincsGolfCandidate.Caps2833.Forest.GuardProject
import ShrincsGolfCandidate.Caps2833.Forest.PairRequest
import ShrincsGolfCandidate.Caps2833.Forest.DecodedState
import ShrincsGolfCandidate.Caps2833.Signer.Code

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.OnPathLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests Verify.Projection
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false

theorem tail_frame (s : MachineState) (p : Nat) (env : Fixed s p) :
    RegsPreserved fixedRegs s (after s) ∧ Fixed (after s) p := by
  have regs : RegsPreserved fixedRegs s (after s) := SymState.regsPreserved (by decide) s _
  have mem := (counter s).2.2.2
  exact ⟨regs,(regs _ (by decide)).trans env.sp,(regs _ (by decide)).trans env.ptr,
    (mem _).trans env.loc,(regs _ (by decide)).trans env.div,(regs _ (by decide)).trans env.mul,
    (regs _ (by decide)).trans env.mask,(regs _ (by decide)).trans env.step⟩
#print axioms tail_frame
end ShrincsGolfCandidate.Caps2833.Forest.Physical.OnPathLoop
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.OnPathLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests Verify.Projection
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false

theorem tail_correct (s : MachineState) (pos tag rest : Nat) (ans : BitVec 256) (small : rest<16)
    (env : Fixed s pos) (pc : s.pc=0x2ea4#64) (remaining : s.getReg .x19=BitVec.ofNat 64 (rest+1))
    (tagged : s.getReg .x24=BitVec.ofNat 64 tag) (dig : digest s ans) :
    let t:=after s
    Steps verifyImage s 17 29 t ∧ t.pc=guardPC rest ∧ Fixed t pos ∧ represented t (project false ans) ∧
    t.getReg .x19=BitVec.ofNat 64 rest ∧ t.getReg .x24=BitVec.ofNat 64 (tag+2^28) ∧
    (∀ a,t.getMem a=s.getMem a) ∧ RegsPreserved fixedRegs s t := by
  obtain ⟨regs,ef⟩:=tail_frame s pos env
  obtain ⟨rpc,counter',tag'⟩:=tail_control s tag rest small remaining tagged env.step
  exact ⟨steps s pc env.sp,rpc,ef,node s ans env.sp env.div env.mul env.mask dig,counter',tag',(counter s).2.2.2,regs⟩
#print axioms tail_correct
end ShrincsGolfCandidate.Caps2833.Forest.Physical.OnPathLoop
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.OnPathLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests Verify.Projection
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false

theorem one (s : MachineState) (pos tag node rest : Nat) (small : rest<16)
    (env : Fixed s pos) (pc : s.pc=0x2e6c#64) (remaining : s.getReg .x19=BitVec.ofNat 64 (rest+1))
    (tagged : s.getReg .x24=BitVec.ofNat 64 tag) (limbs : represented s node) :
    SimRun verifyImage s (qQuery (nodeQuery pos tag node 0 false)) 31 (fun t ans fee=>
      t.pc=guardPC rest ∧ Fixed t pos ∧ represented t (project false ans) ∧
      t.getReg .x19=BitVec.ofNat 64 rest ∧ t.getReg .x24=BitVec.ofNat 64 (tag+2^28) ∧
      workFrame s t ∧ RegsPreserved fixedRegs s t ∧ fee=⟨31,42+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  obtain ⟨lx,ly,lq⟩:=limbs
  apply (OnPathRequest.run s pc env.sp env.ptr _ _ _ env.loc tagged lx ly lq).then_steps_var (M:=17)
  rintro mid ans c ⟨rfl,rfl⟩ _
  let t:=writeHash (OnPathRequest.ready s) ans
  have live : RegsPreserved [.x5,.x10,.x11,.x12] s t := by
    intro r hr
    rw [show t.getReg r=(OnPathRequest.ready s).getReg r from writeHash_getReg _ _ _]
    exact ready_preserves s r hr
  have f:=ready_frame s env.sp ans
  have tpc : t.pc=0x2ea4#64 := by rw [show t.pc=(OnPathRequest.ready s).pc+4#64 from writeHash_pc _ _,(OnPathRequest.regs s env.sp).1];rfl
  have tsp := (live .x2 (by decide)).trans env.sp
  have out := writeHash_getMem_words (OnPathRequest.ready s) ans
  rw [(OnPathRequest.regs s env.sp).2.2.2.2] at out
  have dig : digest t ans := out
  have et : Fixed t pos := ⟨tsp,(live _ (by decide)).trans env.ptr,(f _ (by decide)).trans env.loc,
    (live _ (by decide)).trans env.div,(live _ (by decide)).trans env.mul,(live _ (by decide)).trans env.mask,
    (live _ (by decide)).trans env.step⟩
  obtain ⟨seq,ret,env',result,cnt,tag',mem,regs⟩:=tail_correct t pos tag rest ans small et tpc
    ((live _ (by decide)).trans remaining) ((live _ (by decide)).trans tagged) dig
  refine ⟨17,29,after t,le_rfl,seq,ret,env',result,cnt,tag',fun a outside=>(mem a).trans (f a outside),?_,rfl⟩
  exact fun r hr=>(regs r hr).trans (live r (fun h=>hr (fixed_contains r h)))
#print axioms one
end ShrincsGolfCandidate.Caps2833.Forest.Physical.OnPathLoop
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.OnPathLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

def guardFee (n : Nat) : ExecCost := ⟨31*n,(42+ORACLE_QUERY_RISCV_CYCLES)*n,n,n⟩
def post (initial : MachineState) (pos n : Nat) (t : MachineState) (x : Nat) (c : ExecCost) : Prop :=
  t.pc=0x2ee8#64 ∧ Fixed t pos ∧ represented t x ∧ workFrame initial t ∧
  RegsPreserved fixedRegs initial t ∧ c=guardFee n

theorem chain (pos base : Nat) : ∀ (n start node : Nat) (s : MachineState), n≤16 →
    Fixed s pos → s.pc=guardPC n → s.getReg .x19=BitVec.ofNat 64 n →
    s.getReg .x24=BitVec.ofNat 64 (base+start*2^28) → represented s node →
    SimRun verifyImage s (chainM (m:=OracleComp HashSpec) (fun q=>HashSpec.query q)
      pos base 28 start node n) (31*n) (post s pos n) := by
  intro n
  induction n with
  | zero =>
    intro start node s _ env pc _ _ limbs
    apply (SimRun.of_steps_val node (Steps.refl (image:=verifyImage) s)).conseq (by decide)
    rintro t x c ⟨ht,hx,hc⟩ _
    subst t; subst x; subst c
    exact ⟨pc,env,limbs,MemEqOutside.refl _ s,fun _ _=>rfl,rfl⟩
  | succ n ih =>
    intro start node s small env pc cnt tag limbs
    have step:=one s pos (base+start*2^28) node n (by omega) env pc cnt tag limbs
    let finish := fun ans : BitVec 256 => chainM (m:=OracleComp HashSpec) (fun q=>HashSpec.query q)
      pos base 28 (start+1) (project false ans) n
    change SimRun verifyImage s (qQuery (nodeQuery pos (base+start*2^28) node 0 false) >>= finish) _ _
    refine (step.bind (ideal₂:=finish) (P₂:=fun parent _ _ t x c=>post parent pos n t x c) (m₂:=31*n) ?_).conseq (by omega) ?_
    · intro t ans c result _
      obtain ⟨pc',env',x',cnt',tag',_,_,_⟩:=result
      have tagNext : t.getReg .x24=BitVec.ofNat 64 (base+(start+1)*2^28) := by
        simpa [Nat.add_mul,Nat.add_assoc] using tag'
      exact ih (start+1) (project false ans) t (by omega) env' pc' cnt' tagNext x'
    · rintro u x c ⟨t,ans,a,b,⟨_,_,_,_,_,firstFrame,firstRegs,rfl⟩,_,tail,_,rfl⟩ _
      obtain ⟨done,ef,nf,endFrame,endRegs,rfl⟩:=tail
      exact ⟨done,ef,nf,firstFrame.trans endFrame,fun r h=>(endRegs r h).trans (firstRegs r h),
        by simp [guardFee,ExecCost.add,Nat.mul_succ,Nat.add_comm]⟩
#print axioms chain
end ShrincsGolfCandidate.Caps2833.Forest.Physical.OnPathLoop
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.PairProject
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests Verify.Projection
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def words : List (BitVec 32) := [0x05813503#32, 0x06013583#32, 0x03757533#32, 0x0375f5b3#32, 0x05013603#32, 0x02d585b3#32, 0x00a58533#32, 0x037577b3#32, 0x01167533#32, 0x03379593#32, 0x0025d593#32, 0x00b56733#32, 0x04813803#32, 0x00d7d793#32, 0x000b051b#32, 0xfffb0b13#32, 0x01bd0d33#32, 0xd4a050e3#32]
theorem code : CodeAt verifyImage 0x2e00#64 words :=
  Verify.Code.codeAt 1920 words (by decide) (by decide +kernel)
shrincs_block machine := symRun {} words 0x2e00#64 19
abbrev after (s : MachineState) := machine.res.toState s
theorem steps (s : MachineState) (pc : s.pc = 0x2e00#64) (sp : s.getReg .x2=forestSp) :
    Steps verifyImage s 18 machine.res.cycles (after s) := by
  apply symRun_sound machine code s pc
  simp [Result.obligs,machine.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp,forestSp] <;> decide

theorem node (s : MachineState) (raw : BitVec 256) (sp : s.getReg .x2=forestSp)
    (divisor : s.getReg .x23=36079#64) (mul : s.getReg .x13=22193#64)
    (mask : s.getReg .x17=0x1ffffffffffff#64)
    (h0 : s.getMem 0xdffed8#64=wordAt raw 0)
    (h1 : s.getMem 0xdffee0#64=wordAt raw 1)
    (h2 : s.getMem 0xdffee8#64=wordAt raw 2)
    (h3 : s.getMem 0xdffef0#64=wordAt raw 3)
    : (after s).getReg .x16=nodeLo (project false raw) ∧ (after s).getReg .x14=nodeMiddle (project false raw) false ∧
    (after s).getReg .x15=nodeHigh (project false raw) false := by
  simpa [after,Result.toState,SymState.toState_getReg,machine.res,RegFile.get,E.eval,BinOp.eval,
    Addr.eval,sp,forestSp,divisor,mul,mask,h0,h1,h2,h3,residue,BitVec.add_comm] using projected_chain raw

theorem mem (s : MachineState) (a : Word) : (after s).getMem a=s.getMem a := rfl

theorem following (s : MachineState) (level : Fin 4) (height : s.getReg .x22=.ofNat 64 level.val) :
    (after s).pc=(if level.val=0 then 0x2b84#64 else 0x2e48#64) := by
  fin_cases level <;> simp [after,Result.toState_pc,machine.res,E.eval,BinOp.eval,CmpOp.eval,height] <;> decide
theorem cost : machine.res.cycles≤34 := by decide
#print axioms node
#print axioms following
end ShrincsGolfCandidate.Caps2833.Forest.Physical.PairProject
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SiblingLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests Verify.Projection
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false

def words : List (BitVec 32) := [0x0b813503#32, 0x0c013583#32, 0x03757533#32, 0x0375f5b3#32, 0x02d585b3#32, 0x0b013603#32, 0x00a58533#32, 0x03757533#32, 0x0a813583#32, 0x01167633#32, 0x03351293#32, 0x0022d293#32, 0x00566633#32, 0x00d55513#32, 0xfffc0c1b#32, 0x019989b3#32, 0xf80c14e3#32]
theorem code : CodeAt verifyImage 0x2f60#64 words :=
  Verify.Code.codeAt 2008 words (by decide) (by decide +kernel)
shrincs_block machine := symRun {} words 0x2f60#64 18
abbrev after (s : MachineState) := machine.res.toState s

def digest (s : MachineState) (x : BitVec 256) : Prop :=
  s.getMem 0xdfff38#64=wordAt x 0 ∧ s.getMem 0xdfff40#64=wordAt x 1 ∧
  s.getMem 0xdfff48#64=wordAt x 2 ∧ s.getMem 0xdfff50#64=wordAt x 3

theorem steps (s : MachineState) (pc : s.pc=0x2f60#64) (sp : s.getReg .x2=forestSp) :
    Steps verifyImage s 17 29 (after s) := by
  apply symRun_sound machine code s pc
  simp [Result.obligs,machine.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp,forestSp] <;> decide

theorem node (s : MachineState) (raw : BitVec 256) (sp : s.getReg .x2=forestSp)
    (divisor : s.getReg .x23=36079#64) (mul : s.getReg .x13=22193#64)
    (mask : s.getReg .x17=0x1ffffffffffff#64) (d : digest s raw) :
    (after s).getReg .x11=nodeLo (project false raw) ∧
    (after s).getReg .x12=nodeMiddle (project false raw) false ∧
    (after s).getReg .x10=nodeHigh (project false raw) false := by
  obtain ⟨a,b,c,e⟩:=d
  simpa [after,Result.toState,SymState.toState_getReg,machine.res,RegFile.get,E.eval,BinOp.eval,
    Addr.eval,sp,forestSp,divisor,mul,mask,a,b,c,e,residue,BitVec.add_comm] using projected_chain raw

def dec32 (x : Word) : Word :=
  (wordResult .add (x.truncate 32) 0xffffffff#32).signExtend 64

theorem counter (s : MachineState) :
    (after s).pc=(if dec32 (s.getReg .x24)=0#64 then 0x2fa4#64 else 0x2f28#64) ∧
    (after s).getReg .x24=dec32 (s.getReg .x24) ∧
    (after s).getReg .x19=s.getReg .x19+s.getReg .x25 ∧ ∀ a,(after s).getMem a=s.getMem a := by
  simp [after,Result.toState,SymState.toState_pc,SymState.toState_getReg,SymState.toState_getMem,
    machine.res,RegFile.get,memEval,E.eval,BinOp.eval,CmpOp.eval,dec32,wordResult,BitVec.add_comm]
#print axioms node
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SiblingLoop
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SiblingLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests Verify.Projection
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false

structure Fixed (s : MachineState) (pos : Nat) : Prop where
  sp : s.getReg .x2=forestSp
  ptr : s.getReg .x9=0x1b00d8#64
  loc : s.getMem 0x1b00d8#64=BitVec.ofNat 64 pos
  div : s.getReg .x23=36079#64
  mul : s.getReg .x13=22193#64
  mask : s.getReg .x17=0x1ffffffffffff#64
  step : s.getReg .x25=0x10000000#64

def fixedRegs : List Reg := [.x5,.x10,.x11,.x12,.x24,.x19]
def workFrame (s t : MachineState) : Prop := MemEqOutside [(0xdfff38,0xdfff98)] s t
def represented (s : MachineState) (x : Nat) : Prop := s.getReg .x11=nodeLo x ∧
  s.getReg .x12=nodeMiddle x false ∧ s.getReg .x10=nodeHigh x false

theorem ready_preserves (s : MachineState) :
    RegsPreserved [.x5,.x10,.x11,.x12] s (SiblingRequest.ready s) :=
  SymState.regsPreserved (by decide) s _

theorem ready_frame (s : MachineState) (sp : s.getReg .x2=forestSp) (answer : BitVec 256) :
    workFrame s (writeHash (SiblingRequest.ready s) answer) := by
  let t:=SiblingRequest.ready s
  have before : workFrame s t := stack_frame s SiblingRequest.machine.res.st _ _ sp _ _ (by decide +kernel)
  have dst:=(SiblingRequest.regs s sp).2.2.2.2
  apply before.trans
  intro a ha
  have out := ha (0xdfff38,0xdfff98) (by simp)
  apply writeHash_getMem_ne
  all_goals rw [dst];intro e;rw [e] at out; norm_num at out

def guardPC (left : Nat) : Word := if left=0 then 0x2fa4#64 else 0x2f28#64

theorem fixed_contains (r : Reg) (inside : r∈[.x5,.x10,.x11,.x12]) : r∈fixedRegs := by
  simp only [fixedRegs,List.mem_cons,List.mem_nil_iff,or_false] at inside ⊢
  tauto

end ShrincsGolfCandidate.Caps2833.Forest.Physical.SiblingLoop
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SiblingLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests Verify.Projection
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false

theorem sub_small (rest : Nat) (small : rest<16) : dec32 (BitVec.ofNat 64 (rest+1))=BitVec.ofNat 64 rest := by
  exact GuardLoop.sub_small rest small

theorem pc_small (rest : Nat) (small : rest<16) :
    (if BitVec.ofNat 64 rest=0#64 then 0x2fa4#64 else 0x2f28#64)=guardPC rest := by
  by_cases zero : rest=0
  · subst rest;rfl
  · have ne : BitVec.ofNat 64 rest≠0#64 := by
      intro eq
      have n:=congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : rest<2^64)] at n
      exact zero n
    rw [if_neg ne,guardPC,if_neg zero]

theorem tag_add (tag : Nat) : BitVec.ofNat 64 tag+0x10000000#64=BitVec.ofNat 64 (tag+2^28) := by
  rw [BitVec.ofNat_add];rfl
#print axioms sub_small
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SiblingLoop
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SiblingLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests Verify.Projection
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false

theorem tail_control (s : MachineState) (tag rest : Nat) (small : rest<16)
    (remaining : s.getReg .x24=BitVec.ofNat 64 (rest+1)) (tagged : s.getReg .x19=BitVec.ofNat 64 tag)
    (step : s.getReg .x25=0x10000000#64) :
    (after s).pc=guardPC rest ∧ (after s).getReg .x24=BitVec.ofNat 64 rest ∧
    (after s).getReg .x19=BitVec.ofNat 64 (tag+2^28) := by
  have ctl:=counter s
  have n:dec32 (s.getReg .x24)=BitVec.ofNat 64 rest := (congrArg dec32 remaining).trans (sub_small rest small)
  have f:=congrArg (fun v : Word=>if v=0#64 then 0x2fa4#64 else 0x2f28#64) n
  exact ⟨(ctl.1.trans f).trans (pc_small rest small),ctl.2.1.trans n,
    ctl.2.2.1.trans ((congrArg₂ (·+·) tagged step).trans (tag_add tag))⟩
#print axioms tail_control
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SiblingLoop
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SiblingLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests Verify.Projection
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false

theorem tail_frame (s : MachineState) (p : Nat) (env : Fixed s p) :
    RegsPreserved fixedRegs s (after s) ∧ Fixed (after s) p := by
  have regs : RegsPreserved fixedRegs s (after s) := SymState.regsPreserved (by decide) s _
  have mem := (counter s).2.2.2
  exact ⟨regs,(regs _ (by decide)).trans env.sp,(regs _ (by decide)).trans env.ptr,
    (mem _).trans env.loc,(regs _ (by decide)).trans env.div,(regs _ (by decide)).trans env.mul,
    (regs _ (by decide)).trans env.mask,(regs _ (by decide)).trans env.step⟩
#print axioms tail_frame
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SiblingLoop
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SiblingLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests Verify.Projection
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false

theorem tail_correct (s : MachineState) (pos tag rest : Nat) (ans : BitVec 256) (small : rest<16)
    (env : Fixed s pos) (pc : s.pc=0x2f60#64) (remaining : s.getReg .x24=BitVec.ofNat 64 (rest+1))
    (tagged : s.getReg .x19=BitVec.ofNat 64 tag) (dig : digest s ans) :
    let t:=after s
    Steps verifyImage s 17 29 t ∧ t.pc=guardPC rest ∧ Fixed t pos ∧ represented t (project false ans) ∧
    t.getReg .x24=BitVec.ofNat 64 rest ∧ t.getReg .x19=BitVec.ofNat 64 (tag+2^28) ∧
    (∀ a,t.getMem a=s.getMem a) ∧ RegsPreserved fixedRegs s t := by
  obtain ⟨regs,ef⟩:=tail_frame s pos env
  obtain ⟨rpc,counter',tag'⟩:=tail_control s tag rest small remaining tagged env.step
  exact ⟨steps s pc env.sp,rpc,ef,node s ans env.sp env.div env.mul env.mask dig,counter',tag',(counter s).2.2.2,regs⟩
#print axioms tail_correct
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SiblingLoop
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SiblingLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests Verify.Projection
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false

theorem one (s : MachineState) (pos tag node rest : Nat) (small : rest<16)
    (env : Fixed s pos) (pc : s.pc=0x2f28#64) (remaining : s.getReg .x24=BitVec.ofNat 64 (rest+1))
    (tagged : s.getReg .x19=BitVec.ofNat 64 tag) (limbs : represented s node) :
    SimRun verifyImage s (qQuery (nodeQuery pos tag node 0 false)) 31 (fun t ans fee=>
      t.pc=guardPC rest ∧ Fixed t pos ∧ represented t (project false ans) ∧
      t.getReg .x24=BitVec.ofNat 64 rest ∧ t.getReg .x19=BitVec.ofNat 64 (tag+2^28) ∧
      workFrame s t ∧ RegsPreserved fixedRegs s t ∧ fee=⟨31,42+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  obtain ⟨lx,ly,lq⟩:=limbs
  apply (SiblingRequest.run s pc env.sp env.ptr _ _ _ env.loc tagged lx ly lq).then_steps_var (M:=17)
  rintro mid ans c ⟨rfl,rfl⟩ _
  let t:=writeHash (SiblingRequest.ready s) ans
  have live : RegsPreserved [.x5,.x10,.x11,.x12] s t := by
    intro r hr
    rw [show t.getReg r=(SiblingRequest.ready s).getReg r from writeHash_getReg _ _ _]
    exact ready_preserves s r hr
  have f:=ready_frame s env.sp ans
  have tpc : t.pc=0x2f60#64 := by rw [show t.pc=(SiblingRequest.ready s).pc+4#64 from writeHash_pc _ _,(SiblingRequest.regs s env.sp).1];rfl
  have tsp := (live .x2 (by decide)).trans env.sp
  have out := writeHash_getMem_words (SiblingRequest.ready s) ans
  rw [(SiblingRequest.regs s env.sp).2.2.2.2] at out
  have dig : digest t ans := out
  have et : Fixed t pos := ⟨tsp,(live _ (by decide)).trans env.ptr,(f _ (by decide)).trans env.loc,
    (live _ (by decide)).trans env.div,(live _ (by decide)).trans env.mul,(live _ (by decide)).trans env.mask,
    (live _ (by decide)).trans env.step⟩
  obtain ⟨seq,ret,env',result,cnt,tag',mem,regs⟩:=tail_correct t pos tag rest ans small et tpc
    ((live _ (by decide)).trans remaining) ((live _ (by decide)).trans tagged) dig
  refine ⟨17,29,after t,le_rfl,seq,ret,env',result,cnt,tag',fun a outside=>(mem a).trans (f a outside),?_,rfl⟩
  exact fun r hr=>(regs r hr).trans (live r (fun h=>hr (fixed_contains r h)))
#print axioms one
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SiblingLoop
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SiblingLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

def guardFee (n : Nat) : ExecCost := ⟨31*n,(42+ORACLE_QUERY_RISCV_CYCLES)*n,n,n⟩
def post (initial : MachineState) (pos n : Nat) (t : MachineState) (x : Nat) (c : ExecCost) : Prop :=
  t.pc=0x2fa4#64 ∧ Fixed t pos ∧ represented t x ∧ workFrame initial t ∧
  RegsPreserved fixedRegs initial t ∧ c=guardFee n

theorem chain (pos base : Nat) : ∀ (n start node : Nat) (s : MachineState), n≤16 →
    Fixed s pos → s.pc=guardPC n → s.getReg .x24=BitVec.ofNat 64 n →
    s.getReg .x19=BitVec.ofNat 64 (base+start*2^28) → represented s node →
    SimRun verifyImage s (chainM (m:=OracleComp HashSpec) (fun q=>HashSpec.query q)
      pos base 28 start node n) (31*n) (post s pos n) := by
  intro n
  induction n with
  | zero =>
    intro start node s _ env pc _ _ limbs
    apply (SimRun.of_steps_val node (Steps.refl (image:=verifyImage) s)).conseq (by decide)
    rintro t x c ⟨ht,hx,hc⟩ _
    subst t; subst x; subst c
    exact ⟨pc,env,limbs,MemEqOutside.refl _ s,fun _ _=>rfl,rfl⟩
  | succ n ih =>
    intro start node s small env pc cnt tag limbs
    have step:=one s pos (base+start*2^28) node n (by omega) env pc cnt tag limbs
    let finish := fun ans : BitVec 256 => chainM (m:=OracleComp HashSpec) (fun q=>HashSpec.query q)
      pos base 28 (start+1) (project false ans) n
    change SimRun verifyImage s (qQuery (nodeQuery pos (base+start*2^28) node 0 false) >>= finish) _ _
    refine (step.bind (ideal₂:=finish) (P₂:=fun parent _ _ t x c=>post parent pos n t x c) (m₂:=31*n) ?_).conseq (by omega) ?_
    · intro t ans c result _
      obtain ⟨pc',env',x',cnt',tag',_,_,_⟩:=result
      have tagNext : t.getReg .x19=BitVec.ofNat 64 (base+(start+1)*2^28) := by
        simpa [Nat.add_mul,Nat.add_assoc] using tag'
      exact ih (start+1) (project false ans) t (by omega) env' pc' cnt' tagNext x'
    · rintro u x c ⟨t,ans,a,b,⟨_,_,_,_,_,firstFrame,firstRegs,rfl⟩,_,tail,_,rfl⟩ _
      obtain ⟨done,ef,nf,endFrame,endRegs,rfl⟩:=tail
      exact ⟨done,ef,nf,firstFrame.trans endFrame,fun r h=>(endRegs r h).trans (firstRegs r h),
        by simp [guardFee,ExecCost.add,Nat.mul_succ,Nat.add_comm]⟩
#print axioms chain
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SiblingLoop
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeChain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
set_option autoImplicit false
abbrev natBase (n : Fin 5) := 0xdffea0-432*(n.val+1)
abbrev addr (n : Fin 5) (k : Nat) : Word := .ofNat 64 (natBase n+k)
abbrev base (n : Fin 5) := addr n 0
abbrev source (n : Fin 5) := addr n 264
abbrev target (n : Fin 5) (guard : Bool) := addr n (if guard then 152 else 232)
abbrev scratch (n : Fin 5) (guard : Bool) : List (Nat×Nat) :=
  [(natBase n+(if guard then 152 else 232),natBase n+(if guard then 184 else 264)),(natBase n+264,natBase n+328)]
def atRegs (s : MachineState) (x : Nat) (lo mid hi : Reg) : Prop :=
  s.getReg lo=nodeLo x ∧ s.getReg mid=nodeMiddle x false ∧ s.getReg hi=nodeHigh x false
theorem target_valid : ∀(n : Fin 5)(guard : Bool), (source n).toNat%8=0 ∧ (source n).toNat+64≤MEMORY_BYTES ∧
  (target n guard).toNat%8=0 ∧ (target n guard).toNat+32≤MEMORY_BYTES ∧ (source n).toNat+64<2^64 := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeChain
end
