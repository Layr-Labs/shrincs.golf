import ShrincsGolfCandidate.Caps2833.Verify.BootStable
import ShrincsGolfCandidate.Caps2833.Forest.Packing
import ShrincsGolfCandidate.Caps2833.Forest.GuardRequest
import ShrincsGolfCandidate.Caps2833.Forest.DecodedState

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base Verify.Projection
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option exponentiation.threshold 1024

private theorem masked (w : Word) (k : Nat) (bound : k≤63) :
    (w &&& BitVec.ofNat 64 (2^k-1)).toNat=w.toNat%2^k := by
  simp only [BitVec.toNat_and,BitVec.toNat_ofNat]
  have small : 2^k-1<2^64 := by
    have := Nat.pow_le_pow_right (n:=2) (by decide) bound
    omega
  rw [Nat.mod_eq_of_lt small,Nat.and_two_pow_sub_one_eq_mod]

private theorem packMiddle (y q : Word) :
    ((y &&& 0x1ffffffffffff#64) ||| ((q <<< 51) >>> 2)).toNat
      = y.toNat%2^49+(q.toNat%8192)*2^49 := by
  have low : (y &&& 0x1ffffffffffff#64).toNat=y.toNat%2^49 := masked y 49 (by decide)
  rw [BitVec.toNat_or,low,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  have high : (q.toNat*2^51%2^64)/2^2=(q.toNat%8192) <<< 49 := by
    rw [Nat.shiftLeft_eq]
    omega
  rw [high,nat_lor_eq_add_of_shift (Nat.mod_lt _ (by decide))]

theorem projected_chain (raw : BitVec 256) :
    let a:=wordAt raw 0; let b:=wordAt raw 1
    let q:=residue (wordAt raw 2) (wordAt raw 3)
    a=nodeLo (project false raw) ∧
    ((b &&& 0x1ffffffffffff#64) ||| ((q <<< 51) >>> 2))=nodeMiddle (project false raw) false ∧
    q>>>13=nodeHigh (project false raw) false := by
  dsimp only
  have residueEq : (residue (wordAt raw 2) (wordAt raw 3)).toNat=raw.toNat/2^128%36079 := by
    rw [residue_value,high_halves]
  constructor
  · apply BitVec.eq_of_toNat_eq
    simp only [nodeLo,project,Bool.false_eq_true,if_false,BitVec.toNat_ofNat,wordAt,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
    norm_num
    omega
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [packMiddle,residueEq]
    simp only [nodeMiddle,project,Bool.false_eq_true,if_false,BitVec.toNat_ofNat,wordAt,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
    norm_num
    omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight,residueEq,Nat.shiftRight_eq_div_pow,nodeHigh,project,Bool.false_eq_true,if_false,BitVec.toNat_ofNat]
    let v := raw.toNat/2^128%36079
    let l := raw.toNat%2^113
    have vl : v<36079 := Nat.mod_lt _ (by decide)
    have ll : l<2^113 := Nat.mod_lt _ (by decide)
    change v/8192=(l+2^113*v)/2^126%2^64
    have part : (l+2^113*v)/2^113=v := by omega
    rw [show 2^126=2^113*8192 by decide,← Nat.div_div_eq_div_mul,part,Nat.mod_eq_of_lt (by omega)]
#print axioms projected_chain
end ShrincsGolfCandidate.Caps2833.Forest.Physical
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.ChildProject
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests Verify.Projection
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def words : List (BitVec 32) := [0x07813503#32, 0x08013583#32, 0x0013b613#32, 0x01f66633#32, 0x03757533#32, 0x0375f5b3#32, 0x07013703#32, 0x02d585b3#32, 0x00a58533#32, 0x037577b3#32, 0x01177533#32, 0x03379593#32, 0x0025d593#32, 0x00b56733#32, 0xffff0f13#32, 0x06813803#32, 0x00d7d793#32, 0x010a0a13#32, 0x020f1513#32, 0x02055b13#32, 0x035605b3#32, 0x00b90933#32, 0x00c55513#32, 0x00ae0533#32, 0x01a50d33#32, 0x0a40006f#32]
theorem code : CodeAt verifyImage 0x2d40#64 words :=
  Verify.Code.codeAt 1872 words (by decide) (by decide +kernel)
shrincs_block machine := symRun {} words 0x2d40#64 27
abbrev after (s : MachineState) := machine.res.toState s
theorem steps (s : MachineState) (pc : s.pc = 0x2d40#64) (sp : s.getReg .x2=forestSp) :
    Steps verifyImage s 26 machine.res.cycles (after s) := by
  apply symRun_sound machine code s pc
  simp [Result.obligs,machine.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp,forestSp] <;> decide

theorem node (s : MachineState) (raw : BitVec 256) (sp : s.getReg .x2=forestSp)
    (divisor : s.getReg .x23=36079#64) (mul : s.getReg .x13=22193#64)
    (mask : s.getReg .x17=0x1ffffffffffff#64)
    (h0 : s.getMem 0xdffef8#64=wordAt raw 0)
    (h1 : s.getMem 0xdfff00#64=wordAt raw 1)
    (h2 : s.getMem 0xdfff08#64=wordAt raw 2)
    (h3 : s.getMem 0xdfff10#64=wordAt raw 3)
    : (after s).getReg .x16=nodeLo (project false raw) ∧ (after s).getReg .x14=nodeMiddle (project false raw) false ∧
    (after s).getReg .x15=nodeHigh (project false raw) false := by
  simpa [after,Result.toState,SymState.toState_getReg,machine.res,RegFile.get,E.eval,BinOp.eval,
    Addr.eval,sp,forestSp,divisor,mul,mask,h0,h1,h2,h3,residue,BitVec.add_comm] using projected_chain raw

theorem mem (s : MachineState) (a : Word) : (after s).getMem a=s.getMem a := rfl

theorem following (s : MachineState) : (after s).pc=0x2e48#64 := rfl
theorem cost : machine.res.cycles≤42 := by decide
#print axioms node
#print axioms following
end ShrincsGolfCandidate.Caps2833.Forest.Physical.ChildProject
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests Verify.Projection
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false

def words : List (BitVec 32) := [0x0b813503#32, 0x0c013583#32, 0x03757533#32, 0x0375f5b3#32, 0x02d585b3#32, 0x0b013603#32, 0x00a58533#32, 0x03757533#32, 0x0a813583#32, 0x01167633#32, 0x03351293#32, 0x0022d293#32, 0x00566633#32, 0x00d55513#32, 0xfff9899b#32, 0x007a0a33#32, 0xf80994e3#32]
theorem code : CodeAt verifyImage 0x2c9c#64 words :=
  Verify.Code.codeAt 1831 words (by decide) (by decide +kernel)
shrincs_block machine := symRun {} words 0x2c9c#64 18
abbrev after (s : MachineState) := machine.res.toState s

def digest (s : MachineState) (x : BitVec 256) : Prop :=
  s.getMem 0xdfff38#64=wordAt x 0 ∧ s.getMem 0xdfff40#64=wordAt x 1 ∧
  s.getMem 0xdfff48#64=wordAt x 2 ∧ s.getMem 0xdfff50#64=wordAt x 3

theorem steps (s : MachineState) (pc : s.pc=0x2c9c#64) (sp : s.getReg .x2=forestSp) :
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
    (after s).pc=(if dec32 (s.getReg .x19)=0#64 then 0x2ce0#64 else 0x2c64#64) ∧
    (after s).getReg .x19=dec32 (s.getReg .x19) ∧
    (after s).getReg .x20=s.getReg .x20+s.getReg .x7 ∧ ∀ a,(after s).getMem a=s.getMem a := by
  simp [after,Result.toState,SymState.toState_pc,SymState.toState_getReg,SymState.toState_getMem,
    machine.res,RegFile.get,memEval,E.eval,BinOp.eval,CmpOp.eval,dec32,wordResult,BitVec.add_comm]
#print axioms node
end ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardLoop
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardLoop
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
  step : s.getReg .x7=0x1000000#64

def fixedRegs : List Reg := [.x5,.x10,.x11,.x12,.x19,.x20]
def workFrame (s t : MachineState) : Prop := MemEqOutside [(0xdfff38,0xdfff98)] s t
def represented (s : MachineState) (x : Nat) : Prop := s.getReg .x11=nodeLo x ∧
  s.getReg .x12=nodeMiddle x false ∧ s.getReg .x10=nodeHigh x false

theorem ready_preserves (s : MachineState) :
    RegsPreserved [.x5,.x10,.x11,.x12] s (GuardRequest.ready s) :=
  SymState.regsPreserved (by decide) s _

theorem ready_frame (s : MachineState) (sp : s.getReg .x2=forestSp) (answer : BitVec 256) :
    workFrame s (writeHash (GuardRequest.ready s) answer) := by
  let t:=GuardRequest.ready s
  have before : workFrame s t := stack_frame s GuardRequest.machine.res.st _ _ sp _ _ (by decide +kernel)
  have dst:=(GuardRequest.regs s sp).2.2.2.2
  apply before.trans
  intro a ha
  have out := ha (0xdfff38,0xdfff98) (by simp)
  apply writeHash_getMem_ne
  all_goals rw [dst];intro e;rw [e] at out; norm_num at out

def guardPC (left : Nat) : Word := if left=0 then 0x2ce0#64 else 0x2c64#64

theorem fixed_contains (r : Reg) (inside : r∈[.x5,.x10,.x11,.x12]) : r∈fixedRegs := by
  simp only [fixedRegs,List.mem_cons,List.mem_nil_iff,or_false] at inside ⊢
  tauto

end ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardLoop
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests Verify.Projection
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false

theorem sub_small (rest : Nat) (small : rest<16) : dec32 (BitVec.ofNat 64 (rest+1))=BitVec.ofNat 64 rest := by
  have cert : ∀ i : Fin 16, dec32 (BitVec.ofNat 64 (i.val+1))=BitVec.ofNat 64 i.val := by
    intro i;fin_cases i <;> rfl
  exact cert ⟨rest,small⟩

theorem pc_small (rest : Nat) (small : rest<16) :
    (if BitVec.ofNat 64 rest=0#64 then 0x2ce0#64 else 0x2c64#64)=guardPC rest := by
  by_cases zero : rest=0
  · subst rest;rfl
  · have ne : BitVec.ofNat 64 rest≠0#64 := by
      intro eq
      have n:=congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : rest<2^64)] at n
      exact zero n
    rw [if_neg ne,guardPC,if_neg zero]

theorem tag_add (tag : Nat) : BitVec.ofNat 64 tag+0x1000000#64=BitVec.ofNat 64 (tag+2^24) := by
  rw [BitVec.ofNat_add];rfl
#print axioms sub_small
end ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardLoop
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests Verify.Projection
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false

theorem tail_control (s : MachineState) (tag rest : Nat) (small : rest<16)
    (remaining : s.getReg .x19=BitVec.ofNat 64 (rest+1)) (tagged : s.getReg .x20=BitVec.ofNat 64 tag)
    (step : s.getReg .x7=0x1000000#64) :
    (after s).pc=guardPC rest ∧ (after s).getReg .x19=BitVec.ofNat 64 rest ∧
    (after s).getReg .x20=BitVec.ofNat 64 (tag+2^24) := by
  have ctl:=counter s
  have n:dec32 (s.getReg .x19)=BitVec.ofNat 64 rest := (congrArg dec32 remaining).trans (sub_small rest small)
  have f:=congrArg (fun v : Word=>if v=0#64 then 0x2ce0#64 else 0x2c64#64) n
  exact ⟨(ctl.1.trans f).trans (pc_small rest small),ctl.2.1.trans n,
    ctl.2.2.1.trans ((congrArg₂ (·+·) tagged step).trans (tag_add tag))⟩
#print axioms tail_control
end ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardLoop
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardLoop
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
end ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardLoop
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests Verify.Projection
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false

theorem tail_correct (s : MachineState) (pos tag rest : Nat) (ans : BitVec 256) (small : rest<16)
    (env : Fixed s pos) (pc : s.pc=0x2c9c#64) (remaining : s.getReg .x19=BitVec.ofNat 64 (rest+1))
    (tagged : s.getReg .x20=BitVec.ofNat 64 tag) (dig : digest s ans) :
    let t:=after s
    Steps verifyImage s 17 29 t ∧ t.pc=guardPC rest ∧ Fixed t pos ∧ represented t (project false ans) ∧
    t.getReg .x19=BitVec.ofNat 64 rest ∧ t.getReg .x20=BitVec.ofNat 64 (tag+2^24) ∧
    (∀ a,t.getMem a=s.getMem a) ∧ RegsPreserved fixedRegs s t := by
  obtain ⟨regs,ef⟩:=tail_frame s pos env
  obtain ⟨rpc,counter',tag'⟩:=tail_control s tag rest small remaining tagged env.step
  exact ⟨steps s pc env.sp,rpc,ef,node s ans env.sp env.div env.mul env.mask dig,counter',tag',(counter s).2.2.2,regs⟩
#print axioms tail_correct
end ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardLoop
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests Verify.Projection
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false

theorem one (s : MachineState) (pos tag node rest : Nat) (small : rest<16)
    (env : Fixed s pos) (pc : s.pc=0x2c64#64) (remaining : s.getReg .x19=BitVec.ofNat 64 (rest+1))
    (tagged : s.getReg .x20=BitVec.ofNat 64 tag) (limbs : represented s node) :
    SimRun verifyImage s (qQuery (nodeQuery pos tag node 0 false)) 31 (fun t ans fee=>
      t.pc=guardPC rest ∧ Fixed t pos ∧ represented t (project false ans) ∧
      t.getReg .x19=BitVec.ofNat 64 rest ∧ t.getReg .x20=BitVec.ofNat 64 (tag+2^24) ∧
      workFrame s t ∧ RegsPreserved fixedRegs s t ∧ fee=⟨31,42+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  obtain ⟨lx,ly,lq⟩:=limbs
  apply (GuardRequest.run s pc env.sp env.ptr _ _ _ env.loc tagged lx ly lq).then_steps_var (M:=17)
  rintro mid ans c ⟨rfl,rfl⟩ _
  let t:=writeHash (GuardRequest.ready s) ans
  have live : RegsPreserved [.x5,.x10,.x11,.x12] s t := by
    intro r hr
    rw [show t.getReg r=(GuardRequest.ready s).getReg r from writeHash_getReg _ _ _]
    exact ready_preserves s r hr
  have f:=ready_frame s env.sp ans
  have tpc : t.pc=0x2c9c#64 := by rw [show t.pc=(GuardRequest.ready s).pc+4#64 from writeHash_pc _ _,(GuardRequest.regs s env.sp).1];rfl
  have tsp := (live .x2 (by decide)).trans env.sp
  have out := writeHash_getMem_words (GuardRequest.ready s) ans
  rw [(GuardRequest.regs s env.sp).2.2.2.2] at out
  have dig : digest t ans := out
  have et : Fixed t pos := ⟨tsp,(live _ (by decide)).trans env.ptr,(f _ (by decide)).trans env.loc,
    (live _ (by decide)).trans env.div,(live _ (by decide)).trans env.mul,(live _ (by decide)).trans env.mask,
    (live _ (by decide)).trans env.step⟩
  obtain ⟨seq,ret,env',result,cnt,tag',mem,regs⟩:=tail_correct t pos tag rest ans small et tpc
    ((live _ (by decide)).trans remaining) ((live _ (by decide)).trans tagged) dig
  refine ⟨17,29,after t,le_rfl,seq,ret,env',result,cnt,tag',fun a outside=>(mem a).trans (f a outside),?_,rfl⟩
  exact fun r hr=>(regs r hr).trans (live r (fun h=>hr (fixed_contains r h)))
#print axioms one
end ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardLoop
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

def guardFee (n : Nat) : ExecCost := ⟨31*n,(42+ORACLE_QUERY_RISCV_CYCLES)*n,n,n⟩
def post (initial : MachineState) (pos n : Nat) (t : MachineState) (x : Nat) (c : ExecCost) : Prop :=
  t.pc=0x2ce0#64 ∧ Fixed t pos ∧ represented t x ∧ workFrame initial t ∧
  RegsPreserved fixedRegs initial t ∧ c=guardFee n

theorem chain (pos base : Nat) : ∀ (n start node : Nat) (s : MachineState), n≤16 →
    Fixed s pos → s.pc=guardPC n → s.getReg .x19=BitVec.ofNat 64 n →
    s.getReg .x20=BitVec.ofNat 64 (base+start*2^24) → represented s node →
    SimRun verifyImage s (chainM (m:=OracleComp HashSpec) (fun q=>HashSpec.query q)
      pos base 24 start node n) (31*n) (post s pos n) := by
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
    have step:=one s pos (base+start*2^24) node n (by omega) env pc cnt tag limbs
    let finish := fun ans : BitVec 256 => chainM (m:=OracleComp HashSpec) (fun q=>HashSpec.query q)
      pos base 24 (start+1) (project false ans) n
    change SimRun verifyImage s (qQuery (nodeQuery pos (base+start*2^24) node 0 false) >>= finish) _ _
    refine (step.bind (ideal₂:=finish) (P₂:=fun parent _ _ t x c=>post parent pos n t x c) (m₂:=31*n) ?_).conseq (by omega) ?_
    · intro t ans c result _
      obtain ⟨pc',env',x',cnt',tag',_,_,_⟩:=result
      have tagNext : t.getReg .x20=BitVec.ofNat 64 (base+(start+1)*2^24) := by
        simpa [Nat.add_mul,Nat.add_assoc] using tag'
      exact ih (start+1) (project false ans) t (by omega) env' pc' cnt' tagNext x'
    · rintro u x c ⟨t,ans,a,b,⟨_,_,_,_,_,firstFrame,firstRegs,rfl⟩,_,tail,_,rfl⟩ _
      obtain ⟨done,ef,nf,endFrame,endRegs,rfl⟩:=tail
      exact ⟨done,ef,nf,firstFrame.trans endFrame,fun r h=>(endRegs r h).trans (firstRegs r h),
        by simp [guardFee,ExecCost.add,Nat.mul_succ,Nat.add_comm]⟩
#print axioms chain
end ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardLoop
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

def words : List (BitVec 32) := [0x0b813503#32, 0x0c013583#32, 0x03757533#32, 0x0375f5b3#32, 0x02d585b3#32, 0x0b013603#32, 0x00a58533#32, 0x037577b3#32, 0x0a813803#32, 0x01167533#32, 0x03379593#32, 0x0025d593#32, 0x00b56733#32, 0x00d7d793#32, 0xfff98993#32, 0x019c0c33#32, 0xf80994e3#32]
theorem code : CodeAt verifyImage 0x2ea4#64 words :=
  Verify.Code.codeAt 1961 words (by decide) (by decide +kernel)
shrincs_block machine := symRun {} words 0x2ea4#64 18
abbrev after (s : MachineState) := machine.res.toState s

def digest (s : MachineState) (x : BitVec 256) : Prop :=
  s.getMem 0xdfff38#64=wordAt x 0 ∧ s.getMem 0xdfff40#64=wordAt x 1 ∧
  s.getMem 0xdfff48#64=wordAt x 2 ∧ s.getMem 0xdfff50#64=wordAt x 3

theorem steps (s : MachineState) (pc : s.pc=0x2ea4#64) (sp : s.getReg .x2=forestSp) :
    Steps verifyImage s 17 29 (after s) := by
  apply symRun_sound machine code s pc
  simp [Result.obligs,machine.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp,forestSp] <;> decide

theorem node (s : MachineState) (raw : BitVec 256) (sp : s.getReg .x2=forestSp)
    (divisor : s.getReg .x23=36079#64) (mul : s.getReg .x13=22193#64)
    (mask : s.getReg .x17=0x1ffffffffffff#64) (d : digest s raw) :
    (after s).getReg .x16=nodeLo (project false raw) ∧
    (after s).getReg .x14=nodeMiddle (project false raw) false ∧
    (after s).getReg .x15=nodeHigh (project false raw) false := by
  obtain ⟨a,b,c,e⟩:=d
  simpa [after,Result.toState,SymState.toState_getReg,machine.res,RegFile.get,E.eval,BinOp.eval,
    Addr.eval,sp,forestSp,divisor,mul,mask,a,b,c,e,residue,BitVec.add_comm] using projected_chain raw

def dec32 (x : Word) : Word :=
  x+0xffffffffffffffff#64

theorem counter (s : MachineState) :
    (after s).pc=(if dec32 (s.getReg .x19)=0#64 then 0x2ee8#64 else 0x2e6c#64) ∧
    (after s).getReg .x19=dec32 (s.getReg .x19) ∧
    (after s).getReg .x24=s.getReg .x24+s.getReg .x25 ∧ ∀ a,(after s).getMem a=s.getMem a := by
  simp [after,Result.toState,SymState.toState_pc,SymState.toState_getReg,SymState.toState_getMem,
    machine.res,RegFile.get,memEval,E.eval,BinOp.eval,CmpOp.eval,dec32,wordResult,BitVec.add_comm]
#print axioms node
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

structure Fixed (s : MachineState) (pos : Nat) : Prop where
  sp : s.getReg .x2=forestSp
  ptr : s.getReg .x9=0x1b00d8#64
  loc : s.getMem 0x1b00d8#64=BitVec.ofNat 64 pos
  div : s.getReg .x23=36079#64
  mul : s.getReg .x13=22193#64
  mask : s.getReg .x17=0x1ffffffffffff#64
  step : s.getReg .x25=0x10000000#64

def fixedRegs : List Reg := [.x5,.x10,.x11,.x12,.x14,.x15,.x16,.x19,.x24]
def workFrame (s t : MachineState) : Prop := MemEqOutside [(0xdfff38,0xdfff98)] s t
def represented (s : MachineState) (x : Nat) : Prop := s.getReg .x16=nodeLo x ∧
  s.getReg .x14=nodeMiddle x false ∧ s.getReg .x15=nodeHigh x false

theorem ready_preserves (s : MachineState) :
    RegsPreserved [.x5,.x10,.x11,.x12] s (OnPathRequest.ready s) :=
  SymState.regsPreserved (by decide) s _

theorem ready_frame (s : MachineState) (sp : s.getReg .x2=forestSp) (answer : BitVec 256) :
    workFrame s (writeHash (OnPathRequest.ready s) answer) := by
  let t:=OnPathRequest.ready s
  have before : workFrame s t := stack_frame s OnPathRequest.machine.res.st _ _ sp _ _ (by decide +kernel)
  have dst:=(OnPathRequest.regs s sp).2.2.2.2
  apply before.trans
  intro a ha
  have out := ha (0xdfff38,0xdfff98) (by simp)
  apply writeHash_getMem_ne
  all_goals rw [dst];intro e;rw [e] at out; norm_num at out

def guardPC (left : Nat) : Word := if left=0 then 0x2ee8#64 else 0x2e6c#64

theorem fixed_contains (r : Reg) (inside : r∈[.x5,.x10,.x11,.x12]) : r∈fixedRegs := by
  simp only [fixedRegs,List.mem_cons,List.mem_nil_iff,or_false] at inside ⊢
  tauto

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

theorem sub_small (rest : Nat) (small : rest<16) : dec32 (BitVec.ofNat 64 (rest+1))=BitVec.ofNat 64 rest := by
  change BitVec.ofNat 64 (rest+1)+0xffffffffffffffff#64=BitVec.ofNat 64 rest
  rw [←show -(1#64)=0xffffffffffffffff#64 from rfl,←BitVec.sub_eq_add_neg]
  exact (bv_ofNat_sub (by omega : 1≤rest+1) (by omega : rest+1<2^64)).trans
    (congrArg (BitVec.ofNat 64) (Nat.add_sub_cancel rest 1))

theorem pc_small (rest : Nat) (small : rest<16) :
    (if BitVec.ofNat 64 rest=0#64 then 0x2ee8#64 else 0x2e6c#64)=guardPC rest := by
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

theorem tail_control (s : MachineState) (tag rest : Nat) (small : rest<16)
    (remaining : s.getReg .x19=BitVec.ofNat 64 (rest+1)) (tagged : s.getReg .x24=BitVec.ofNat 64 tag)
    (step : s.getReg .x25=0x10000000#64) :
    (after s).pc=guardPC rest ∧ (after s).getReg .x19=BitVec.ofNat 64 rest ∧
    (after s).getReg .x24=BitVec.ofNat 64 (tag+2^28) := by
  have ctl:=counter s
  have n:dec32 (s.getReg .x19)=BitVec.ofNat 64 rest := (congrArg dec32 remaining).trans (sub_small rest small)
  have f:=congrArg (fun v : Word=>if v=0#64 then 0x2ee8#64 else 0x2e6c#64) n
  exact ⟨(ctl.1.trans f).trans (pc_small rest small),ctl.2.1.trans n,
    ctl.2.2.1.trans ((congrArg₂ (·+·) tagged step).trans (tag_add tag))⟩
#print axioms tail_control
end ShrincsGolfCandidate.Caps2833.Forest.Physical.OnPathLoop
end
