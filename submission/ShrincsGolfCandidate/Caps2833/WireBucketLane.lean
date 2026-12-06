import ShrincsGolfCandidate.Caps2833.Verify.Code
import ShrincsGolfCandidate.F5_2871.Machine.CommonHelpers
import ShrincsGolfCandidate.Caps2833.WireEntryArithmetic
import ShrincsGolfCandidate.Caps2833.WirePackPushEdges2
import ShrincsGolfCandidate.Caps2833.WirePackSimplexSegments

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WireDivide
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Machine.CommonSub
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
private def bucketLoadWords : List (BitVec 32) := [0x0003ee03#32]
private theorem bucketLoadAt : CodeAt verifyImage 0x257c#64 bucketLoadWords := Verify.Code.codeAt 1375 bucketLoadWords (by decide) (by decide +kernel)
private def bucketDivideWords : List (BitVec 32) := [0x02051513#32, 0x01c56533#32, 0x03055e33#32]
private theorem bucketDivideAt : CodeAt verifyImage 0x2580#64 bucketDivideWords := Verify.Code.codeAt 1376 bucketDivideWords (by decide) (by decide +kernel)
shrincs_block bucketDivide := symRun {} bucketDivideWords 0x2580#64 3
private def bucketStoreWords : List (BitVec 32) := [0x01c3a023#32]
private theorem bucketStoreAt : CodeAt verifyImage 0x258c#64 bucketStoreWords := Verify.Code.codeAt 1379 bucketStoreWords (by decide) (by decide +kernel)
private def bucketUpdateWords : List (BitVec 32) := [0x030e0e33#32, 0xffc38393#32, 0x41c50533#32, 0xfec390e3#32]
private theorem bucketUpdateAt : CodeAt verifyImage 0x2590#64 bucketUpdateWords := Verify.Code.codeAt 1380 bucketUpdateWords (by decide) (by decide +kernel)
shrincs_block bucketUpdate := symRun {} bucketUpdateWords 0x2590#64 4

private theorem bucketRead (s : MachineState) (p : s.pc = 0x257c#64) (ok : accessValid (s.getReg .x7) 4 = true) :
    Steps verifyImage s 1 1 ((s.setReg .x28 ((s.getWord32 (s.getReg .x7)).zeroExtend 64)).setPC 0x2580#64) := by
  have hf : fetch verifyImage s=some (.base (.LWU .x28 .x7 0)) := CodeAt.fetch_at bucketLoadAt 0 0x0003ee03#32 rfl s p
  apply Steps.step hf _ (Steps.refl _)
  simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,signExtend12,p,ok]

private theorem bucketWrite (s : MachineState) (p : s.pc = 0x258c#64) (ok : accessValid (s.getReg .x7) 4 = true) :
    Steps verifyImage s 1 1 ((s.setWord32 (s.getReg .x7) ((s.getReg .x28).truncate 32)).setPC 0x2590#64) := by
  have hf : fetch verifyImage s=some (.base (.SW .x7 .x28 0)) := CodeAt.fetch_at bucketStoreAt 0 0x01c3a023#32 rfl s p
  apply Steps.step hf _ (Steps.refl _)
  simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,signExtend12,p,ok]

theorem bucketStep (s : MachineState) (p : s.pc=0x257c#64) (ok : accessValid (s.getReg .x7) 4=true) :
    let a := s.getReg .x7
    let d := s.getReg .x16
    let v := (s.getReg .x10 <<< 32) ||| (s.getWord32 a).zeroExtend 64
    let quotient := rv64_divu v d
    ∃ t,Steps verifyImage s 9 15 t ∧
      t.pc=(if a-4=s.getReg .x12 then 0x25a0#64 else 0x257c#64) ∧
      t.getReg .x7=a-4 ∧ t.getReg .x10=v-quotient*d ∧
      RegsPreserved [.x7,.x10,.x28] s t ∧ (∀ b,t.getMem b=(s.setWord32 a (quotient.truncate 32)).getMem b) := by
  intro a d v quotient
  let u := (s.setReg .x28 ((s.getWord32 a).zeroExtend 64)).setPC 0x2580#64
  let w := bucketDivide.res.toState u
  let x := (w.setWord32 (w.getReg .x7) ((w.getReg .x28).truncate 32)).setPC 0x2590#64
  let t := bucketUpdate.res.toState x
  have ld : Steps verifyImage s 1 1 u := bucketRead s p ok
  have dv : Steps verifyImage u 3 6 w := symRun_sound bucketDivide bucketDivideAt u rfl (by trivial)
  have sw : Steps verifyImage w 1 1 x := bucketWrite w rfl ok
  have update : Steps verifyImage x 4 7 t := symRun_sound bucketUpdate bucketUpdateAt x rfl (by trivial)
  have minusFour : a+0xfffffffffffffffc#64 = a-4 := by rw [BitVec.sub_eq_add_neg];rfl
  refine ⟨t,((ld.trans dv).trans sw).trans update,?_,?_,?_,?_,?_⟩
  · have xp : x.getReg .x7=a := rfl
    have xstop : x.getReg .x12=s.getReg .x12 := rfl
    have branch (y : MachineState) : (bucketUpdate.res.toState y).pc =
        (if y.getReg .x7 - 4 = y.getReg .x12 then 0x25a0#64 else 0x257c#64) := by
      rw [Result.toState_pc]
      have add4 : y.getReg .x7 + 0xfffffffffffffffc#64 = y.getReg .x7 - 4 := by
        rw [BitVec.sub_eq_add_neg];rfl
      simp only [bucketUpdate.res,E.eval,CmpOp.eval,BinOp.eval,add4]
      by_cases eq : y.getReg .x7-4=y.getReg .x12 <;> simp [bne,eq]
    exact (branch x).trans (by rw [xp,xstop])
  · change a+0xfffffffffffffffc#64=_
    exact minusFour
  · rfl
  · have su : RegsPreserved [.x7,.x10,.x28] s u := setReg_regsPreserved (rd:=.x28) (by decide) s _
    have uw : RegsPreserved [.x7,.x10,.x28] u w := SymState.regsPreserved (by decide) u _
    have xt : RegsPreserved [.x7,.x10,.x28] x t := SymState.regsPreserved (by decide) x _
    intro r hr
    exact (xt r hr).trans ((show x.getReg r=w.getReg r from rfl).trans ((uw r hr).trans (su r hr)))
  · intro b;rfl

#print axioms bucketStep
end ShrincsGolfCandidate.Caps2833.WireDivide
end

section
namespace ShrincsGolfCandidate.Caps2833.WireChoose
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Machine.CommonSub
set_option autoImplicit false
set_option maxHeartbeats 450000

abbrev w (n : Nat) := BitVec.ofNat 64 n

theorem truncate_counter (t : Nat) (ht : t<2^32) : ((w t <<< 32) >>>32)=w t := by
  apply BitVec.eq_of_toNat_eq
  simp only [w,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  omega

theorem choose_bound (n j : Nat) (hn : n≤192) (hj : j<4) : n.choose j≤8388608 := by
  have m : n.choose j≤(192:Nat).choose j := Nat.choose_le_choose j hn
  apply m.trans
  interval_cases j <;> rw [Nat.choose_eq_descFactorial_div_factorial] <;> decide

theorem next (n j : Nat) (hn : n≤192) (hj : j<4) :
    rv64_divu (w (n.choose j)*((w (n-j) <<< 32) >>> 32)) (w (j+1))=w (n.choose (j+1)) := by
  have val := choose_bound n j hn hj
  have product : n.choose j*(n-j)<2^64 := (Nat.mul_le_mul val (show n-j≤192 by omega)).trans_lt (by decide)
  rw [truncate_counter (n-j) (by omega),←BitVec.ofNat_mul,
    rv64_divu_ofNat (n.choose j*(n-j)) (j+1) product (by omega) (by omega)]
  congr 1
  rw [←Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (Nat.succ_pos _)]

theorem decrement (n j : Nat) (hj : j<n) : w (n-j)+0xffffffffffffffff#64=w (n-(j+1)) := by
  have split : n-j=(n-(j+1))+1 := by omega
  change BitVec.ofNat 64 (n-j)+0xffffffffffffffff#64=BitVec.ofNat 64 (n-(j+1))
  rw [split,BitVec.ofNat_add,BitVec.add_assoc]
  exact BitVec.add_zero _

theorem continue_test (k j : Nat) (hk : k≤4) (hj : j<k) :
    (-w k+(w (j+1)+1#64)=1#64) ↔ j+1=k := by
  interval_cases k <;> interval_cases j <;> decide
#print axioms next
end ShrincsGolfCandidate.Caps2833.WireChoose
end

section
namespace ShrincsGolfCandidate.Caps2833.WireChoose
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Machine.CommonSub
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
inductive Lane where | probe | residual
def Lane.pc : Lane → Word
  | .probe => 0x2698#64
  | .residual => 0x26fc#64
def Lane.left : Lane → Reg
  | .probe => .x30
  | .residual => .x7
def Lane.temp : Lane → Reg
  | .probe => .x31
  | .residual => .x28
def Lane.acc : Lane → Reg
  | .probe => .x28
  | .residual => .x10
def Lane.divisor : Lane → Reg
  | .probe => .x29
  | .residual => .x6
def Lane.modified (lane : Lane) := [lane.left,lane.temp,lane.acc,lane.divisor]
structure State (lane : Lane) (s : MachineState) (n k j : Nat) : Prop where
  factor : s.getReg lane.left=w (n-j)
  aggregate : s.getReg lane.acc=w (n.choose j)
  divBy : s.getReg lane.divisor=w (j+1)
  minusK : s.getReg .x14= -w k
  one : s.getReg .x15=1#64
private def probeWords : List (BitVec 32) := [0x020f1f93#32, 0x020fdf93#32, 0x03fe0e33#32, 0x03de5e33#32, 0x001e8e93#32, 0x01d70fb3#32, 0xffff0f13#32, 0xfeff92e3#32]
private theorem probeAt : CodeAt verifyImage 0x2698#64 probeWords := Verify.Code.codeAt 1446 probeWords (by decide) (by decide +kernel)
shrincs_block probeBlock := symRun {noAlias:=true} probeWords 0x2698#64 8
private theorem probeStep (s : MachineState) (n k j : Nat) (hn : n≤192) (hk : k≤4) (valid : k≤n) (hj : j<k)
    (pc : s.pc=Lane.probe.pc) (v : State .probe s n k j) :
    ∃ t,Steps verifyImage s 8 14 t ∧ t.pc=(if j+1=k then Lane.probe.pc+32 else Lane.probe.pc) ∧
      State .probe t n k (j+1) ∧ RegsPreserved Lane.probe.modified s t ∧ ∀ a,t.getMem a=s.getMem a := by
  let t:=probeBlock.res.toState s
  have st:=symRun_sound probeBlock probeAt s pc (by trivial)
  have f : s.getReg .x30=_ := v.factor
  have a : s.getReg .x28=_ := v.aggregate
  have d : s.getReg .x29=_ := v.divBy
  refine ⟨t,st,?_,?_,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
  · simp only [t,Result.toState_pc,probeBlock.res,E.eval,CmpOp.eval,BinOp.eval,Lane.pc]
    change (if (s.getReg .x14 + s.getReg .x29 + 1#64 != s.getReg .x15) = true then 0x2698#64 else 0x26b8#64) = _
    rw [v.minusK,v.one,d,BitVec.add_assoc]
    by_cases h : j+1=k
    · have eq:=(continue_test k j hk hj).2 h;simp [bne,eq,h]
    · have ne := mt (continue_test k j hk hj).1 h;simp [bne,ne,h]
  · refine ⟨?_,?_,?_,v.minusK,v.one⟩
    · change s.getReg .x30+0xffffffffffffffff#64=_
      rw [f,decrement n j (by omega)]
    · change rv64_divu (s.getReg .x28 * ((s.getReg .x30 <<< 32) >>> 32)) (s.getReg .x29)=_
      rw [a,f,d,next n j hn (by omega)]
    · change s.getReg .x29+1#64=_
      rw [d];exact (BitVec.ofNat_add (n:=64) (x:=j+1) (y:=1)).symm
private def residualWords : List (BitVec 32) := [0x02039e13#32, 0x020e5e13#32, 0x03c50533#32, 0x02655533#32, 0x00130313#32, 0x00670e33#32, 0xfff38393#32, 0xfefe12e3#32]
private theorem residualAt : CodeAt verifyImage 0x26fc#64 residualWords := Verify.Code.codeAt 1471 residualWords (by decide) (by decide +kernel)
shrincs_block residualBlock := symRun {noAlias:=true} residualWords 0x26fc#64 8
private theorem residualStep (s : MachineState) (n k j : Nat) (hn : n≤192) (hk : k≤4) (valid : k≤n) (hj : j<k)
    (pc : s.pc=Lane.residual.pc) (v : State .residual s n k j) :
    ∃ t,Steps verifyImage s 8 14 t ∧ t.pc=(if j+1=k then Lane.residual.pc+32 else Lane.residual.pc) ∧
      State .residual t n k (j+1) ∧ RegsPreserved Lane.residual.modified s t ∧ ∀ a,t.getMem a=s.getMem a := by
  let t:=residualBlock.res.toState s
  have st:=symRun_sound residualBlock residualAt s pc (by trivial)
  have f : s.getReg .x7=_ := v.factor
  have a : s.getReg .x10=_ := v.aggregate
  have d : s.getReg .x6=_ := v.divBy
  refine ⟨t,st,?_,?_,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
  · simp only [t,Result.toState_pc,residualBlock.res,E.eval,CmpOp.eval,BinOp.eval,Lane.pc]
    change (if (s.getReg .x14 + s.getReg .x6 + 1#64 != s.getReg .x15) = true then 0x26fc#64 else 0x271c#64) = _
    rw [v.minusK,v.one,d,BitVec.add_assoc]
    by_cases h : j+1=k
    · have eq:=(continue_test k j hk hj).2 h;simp [bne,eq,h]
    · have ne := mt (continue_test k j hk hj).1 h;simp [bne,ne,h]
  · refine ⟨?_,?_,?_,v.minusK,v.one⟩
    · change s.getReg .x7+0xffffffffffffffff#64=_
      rw [f,decrement n j (by omega)]
    · change rv64_divu (s.getReg .x10 * ((s.getReg .x7 <<< 32) >>> 32)) (s.getReg .x6)=_
      rw [a,f,d,next n j hn (by omega)]
    · change s.getReg .x6+1#64=_
      rw [d];exact (BitVec.ofNat_add (n:=64) (x:=j+1) (y:=1)).symm
theorem step (lane : Lane) (s : MachineState) (n k j : Nat) (hn : n≤192) (hk : k≤4) (valid : k≤n)
    (hj : j<k) (pc : s.pc=lane.pc) (state : State lane s n k j) :
    ∃ t,Steps verifyImage s 8 14 t ∧ t.pc=(if j+1=k then lane.pc+32 else lane.pc) ∧
      State lane t n k (j+1) ∧ RegsPreserved lane.modified s t ∧ ∀ a,t.getMem a=s.getMem a := by
  cases lane
  · exact probeStep s n k j hn hk valid hj pc state
  · exact residualStep s n k j hn hk valid hj pc state

theorem loop (lane : Lane) (n k : Nat) (hn : n≤192) (hk : k≤4) (valid : k≤n) :
    ∀ todo j,0<todo → j+todo=k → ∀ s, s.pc=lane.pc → State lane s n k j →
    ∃ t,Steps verifyImage s (8*todo) (14*todo) t ∧ t.pc=lane.pc+32 ∧ t.getReg lane.acc=w (n.choose k) ∧
      RegsPreserved lane.modified s t ∧ ∀ a,t.getMem a=s.getMem a := by
  intro todo
  induction todo with
  | zero => intro j h;omega
  | succ todo ih =>
    intro j _ add s pc state
    obtain ⟨u,first,whereTo,now,keep,mem⟩:=step lane s n k j hn hk valid (by omega) pc state
    cases todo with
    | zero =>
      have done : j+1=k := by omega
      rw [if_pos done] at whereTo
      exact ⟨u,first,whereTo,by simpa only [done] using now.aggregate,keep,mem⟩
    | succ left =>
      rw [if_neg (by omega : j+1≠k)] at whereTo
      obtain ⟨v,other,ret,result,rest,frame⟩:=ih (j+1) (by omega) (by omega) u whereTo now
      exact ⟨v,(first.trans other).of_eq (by omega) (by omega),ret,result,
        fun r h=>(rest r h).trans (keep r h),fun a=>(frame a).trans (mem a)⟩
#print axioms loop
end ShrincsGolfCandidate.Caps2833.WireChoose
end

section
namespace ShrincsGolfCandidate.Caps2833.WireChoose
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Machine.CommonSub
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 8192

private def probeInitWords : List (BitVec 32) := [0x00100e93#32, 0x00050f13#32, 0x00100e13#32]
private theorem probeInitAt : CodeAt verifyImage 0x268c#64 probeInitWords := Verify.Code.codeAt 1443 probeInitWords (by decide) (by decide +kernel)
shrincs_block probeInitSym := symRun {} probeInitWords 0x268c 3
private def residualInitWords : List (BitVec 32) := [0x00100313#32, 0x00028393#32, 0x00100513#32]
private theorem residualInitAt : CodeAt verifyImage 0x26f0#64 residualInitWords := Verify.Code.codeAt 1468 residualInitWords (by decide) (by decide +kernel)
shrincs_block residualInitSym := symRun {} residualInitWords 0x26f0 3
def Lane.initPC : Lane → Word | .probe => 0x268c | .residual => 0x26f0
def Lane.input : Lane → Reg | .probe => .x10 | .residual => .x5

theorem prepare_lane (lane : Lane) (n k : Nat) (s : MachineState) (p : s.pc=lane.initPC)
    (arg : s.getReg lane.input=w n) (neg : s.getReg .x14= -w k) (one : s.getReg .x15=1) :
    ∃ t,Steps verifyImage s 3 3 t ∧ t.pc=lane.pc ∧ State lane t n k 0 ∧ RegsPreserved lane.modified s t ∧
      ∀ a,t.getMem a=s.getMem a := by
  cases lane
  · have st:=symRun_sound probeInitSym probeInitAt s p (by trivial)
    exact ⟨_,st,rfl,⟨arg,by simp only [Nat.choose_zero_right];rfl,rfl,neg,one⟩,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
  · have st:=symRun_sound residualInitSym residualInitAt s p (by trivial)
    exact ⟨_,st,rfl,⟨arg,by simp only [Nat.choose_zero_right];rfl,rfl,neg,one⟩,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩

/-- Both inlined RV64IM binomial evaluations from the entry through their actual loop exits. -/
theorem calculate (lane : Lane) (n k : Nat) (hn : n≤192) (hk : k≤4) (pos : 0<k) (valid : k≤n)
    (s : MachineState) (p : s.pc=lane.initPC) (arg : s.getReg lane.input=w n)
    (neg : s.getReg .x14= -w k) (one : s.getReg .x15=1) :
    ∃ t,Steps verifyImage s (3+8*k) (3+14*k) t ∧ t.pc=lane.pc+32 ∧
      t.getReg lane.acc=w (n.choose k) ∧ RegsPreserved lane.modified s t ∧ ∀ a,t.getMem a=s.getMem a := by
  obtain ⟨u,su,pu,inut,reg,mem⟩:=prepare_lane lane n k s p arg neg one
  obtain ⟨t,run,ep,result,saved,frame⟩:=loop lane n k hn hk valid k 0 pos (by omega) u pu inut
  exact ⟨t,su.trans run,ep,result,fun r h=>(saved r h).trans (reg r h),fun a=>(frame a).trans (mem a)⟩
#print axioms calculate
end ShrincsGolfCandidate.Caps2833.WireChoose
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDivide.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Machine.CommonSub
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192

private def addressWords : List (BitVec 32) := [0x01060cb3#32]
private theorem addressCode : CodeAt verifyImage 0x2108#64 addressWords := Verify.Code.codeAt 1090 addressWords (by decide) (by decide +kernel)
shrincs_block addressBlock := symRun {} addressWords 0x2108#64 1

private def loadWords : List (BitVec 32) := [0x000ce083#32]
private theorem loadCode : CodeAt verifyImage 0x210c#64 loadWords := Verify.Code.codeAt 1091 loadWords (by decide) (by decide +kernel)

private def divideWords : List (BitVec 32) := [0x020e1e13#32, 0x001e6e33#32, 0x02ae50b3#32]
private theorem divideCode : CodeAt verifyImage 0x2110#64 divideWords := Verify.Code.codeAt 1092 divideWords (by decide) (by decide +kernel)
shrincs_block divideBlock := symRun {} divideWords 0x2110#64 3

private def storeWords : List (BitVec 32) := [0x001ca023#32]
private theorem storeCode : CodeAt verifyImage 0x211c#64 storeWords := Verify.Code.codeAt 1095 storeWords (by decide) (by decide +kernel)

private def advanceWords : List (BitVec 32) := [0x02a08cb3#32, 0xffc80813#32, 0x419e0e33#32, 0xfc081ee3#32]
private theorem advanceCode : CodeAt verifyImage 0x2120#64 advanceWords := Verify.Code.codeAt 1096 advanceWords (by decide) (by decide +kernel)
shrincs_block advanceBlock := symRun {} advanceWords 0x2120#64 4

private theorem read (s : MachineState) (p : s.pc=0x210c#64) (ok : accessValid (s.getReg .x25) 4=true) :
    Steps verifyImage s 1 1 ((s.setReg .x1 ((s.getWord32 (s.getReg .x25)).zeroExtend 64)).setPC 0x2110#64) := by
  have hf : fetch verifyImage s=some (.base (.LWU .x1 .x25 0)) := CodeAt.fetch_at loadCode 0 0x000ce083#32 rfl s p
  apply Steps.step hf _ (Steps.refl _)
  simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,signExtend12,p,ok]

private theorem write (s : MachineState) (p : s.pc=0x211c#64) (ok : accessValid (s.getReg .x25) 4=true) :
    Steps verifyImage s 1 1 ((s.setWord32 (s.getReg .x25) ((s.getReg .x1).truncate 32)).setPC 0x2120#64) := by
  have hf : fetch verifyImage s=some (.base (.SW .x25 .x1 0)) := CodeAt.fetch_at storeCode 0 0x001ca023#32 rfl s p
  apply Steps.step hf _ (Steps.refl _)
  simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,signExtend12,p,ok]

def changing : List Reg := [.x25,.x16,.x28,.x1]

theorem step (s : MachineState) (hp : s.pc=0x2108#64) (ok : accessValid (s.getReg .x12+s.getReg .x16) 4=true) :
    let a:=s.getReg .x12+s.getReg .x16
    let next:=s.getReg .x16-4
    let v:=(s.getReg .x28 <<< 32) ||| (s.getWord32 a).zeroExtend 64
    let d:=s.getReg .x10
    let q:=rv64_divu v d
    ∃ t,Steps verifyImage s 10 16 t ∧ t.pc=(if next=0 then 0x2130#64 else 0x2108#64) ∧
      t.getReg .x16=next ∧ t.getReg .x28=v-q*d ∧ RegsPreserved changing s t ∧
      ∀ a',t.getMem a'=(s.setWord32 a (q.truncate 32)).getMem a' := by
  intro a next v d q
  let u:=addressBlock.res.toState s
  let z:=(u.setReg .x1 ((u.getWord32 (u.getReg .x25)).zeroExtend 64)).setPC 0x2110#64
  let w:=divideBlock.res.toState z
  let x:=(w.setWord32 (w.getReg .x25) ((w.getReg .x1).truncate 32)).setPC 0x2120#64
  let t:=advanceBlock.res.toState x
  have ad : Steps verifyImage s 1 1 u := symRun_sound addressBlock addressCode s hp (by trivial)
  have ld : Steps verifyImage u 1 1 z := read u rfl ok
  have dv : Steps verifyImage z 3 6 w := symRun_sound divideBlock divideCode z rfl (by trivial)
  have sw : Steps verifyImage w 1 1 x := write w rfl ok
  have up : Steps verifyImage x 4 7 t := symRun_sound advanceBlock advanceCode x rfl (by trivial)
  have sub : s.getReg .x16+0xfffffffffffffffc#64=next := by unfold next;rw [BitVec.sub_eq_add_neg];rfl
  refine ⟨t,(((ad.trans ld).trans dv).trans sw).trans up,?_,sub,rfl,?_,fun _=>rfl⟩
  · have xcount : x.getReg .x16=s.getReg .x16 := rfl
    have pc_result (init : MachineState) : (advanceBlock.res.toState init).pc=
      (if (init.getReg .x16+0xfffffffffffffffc#64 != 0#64)=true then 0x2108#64 else 0x2130#64) := by
      by_cases zero : init.getReg .x16+0xfffffffffffffffc#64=0#64
      · simp [Result.toState_pc,advanceBlock.res,E.eval,CmpOp.eval,BinOp.eval,zero]
      · simp [Result.toState_pc,advanceBlock.res,E.eval,CmpOp.eval,BinOp.eval,zero,bne]
    rw [pc_result,xcount,sub]
    by_cases h : next=0 <;> simp [h,bne]
  · intro j hj
    cases j <;> first | exact (hj (by decide)).elim | rfl
#print axioms step
end ShrincsGolfCandidate.Caps2833.WireDivide.Group
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.SimplexRank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv F5Caps2833.Wire.Simplex
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

abbrev w (n : Nat) := BitVec.ofNat 64 n

def guard (n sentinel : Word) : Word :=
  BinOp.eval .sltu (BinOp.eval (.w .add) n 0xffffffffffffffff#64) sentinel

def masked (flag value : Word) :=
  BinOp.eval (.w .sub) 0 flag &&& value

def choose2 (v : Word) :=
  rv64_mulhu ((v+1#64) <<< 32) (v <<< 32) >>> 1

def reciprocal : Word := 0xaaaaaaaaaaaaaaab#64

def choose3 (v : Word) :=
  let ab := rv64_mulhu ((v+2#64) <<< 32) ((v+1#64) <<< 32) >>> 1
  rv64_mulhu (ab*((v <<< 32) >>> 32)) reciprocal >>> 1

def choose4 (v : Word) :=
  let ab := rv64_mulhu ((v+3#64) <<< 32) ((v+2#64) <<< 32) >>> 1
  let abc := rv64_mulhu (ab*(((v+1#64) <<< 32) >>> 32)) reciprocal >>> 1
  (abc*((v <<< 32) >>> 32)) >>> 2

def component (k : Fin 3) (v : Word) :=
  match k.val with
  | 0 => masked (guard v 0xfffffffffffffffe#64) (choose2 v)
  | 1 => masked (guard v 0xfffffffffffffffd#64) (choose3 v)
  | _ => masked (guard v 0xfffffffffffffffc#64) (choose4 v)

private theorem component_table : ∀ (k : Fin 3) (v : Fin 183),
    component k (w v.val) = w ((v.val+k.val+1).descFactorial (k.val+2)/(k.val+2).factorial) := by
  decide +kernel

theorem component_choose (k : Fin 3) (v : Nat) (hv : v≤182) :
    component k (w v)=w ((v+k.val+1).choose (k.val+2)) := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  exact component_table k ⟨v,by omega⟩

theorem assemble (a b c d : Nat) (bound : a+b+c+d≤182) :
    BinOp.eval (.w .add) (component 2 (w (a+b+c+d)))
      (component 1 (w (a+b+c))+(component 0 (w (a+b))+w a)) =
        w (encode4 (a,b,c,d)) := by
  rw [component_choose 2 _ bound,component_choose 1 _ (by omega),component_choose 0 _ (by omega)]
  let n:=encode4 (a,b,c,d)
  have formula : n = (a+b+c+d+3).choose 4+((a+b+c+2).choose 3+((a+b+1).choose 2+a)) := by simp [n,encode4,rank,bars,Nat.add_assoc]
  have small : n<48277230 := counter_rank_bound a b c d bound
  change BinOp.eval (.w .add) (w ((a+b+c+d+2+1).choose 4))
    (w ((a+b+c+1+1).choose 3)+(w ((a+b+0+1).choose 2)+w a))=w n
  rw [←BitVec.ofNat_add,←BitVec.ofNat_add]
  change ((wordResult .add ((BitVec.ofNat 64 _).truncate 32) ((BitVec.ofNat 64 _).truncate 32)).signExtend 64)=w n
  simp only [Push.truncated,wordResult,←BitVec.ofNat_add]
  rw [←formula]
  have low : (BitVec.ofNat 32 n).msb=false := by
    rw [BitVec.msb_eq_decide,decide_eq_false_iff_not,BitVec.toNat_ofNat];omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false low]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat,w];omega
#print axioms component_choose
#print axioms assemble
end ShrincsGolfCandidate.Caps2833.WirePackProof.SimplexRank
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.SimplexRank
open Block ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem run2a48 (s : MachineState) (pc : s.pc=0x2a48#64) :
    ∃ t,Steps signImage s 5 5 t ∧ t.pc=0x2a5c#64 ∧
      t.getReg .x7=(BinOp.eval .sltu (BinOp.eval (.w .add) (BinOp.eval .add (s.getReg .x16) (s.getReg .x6)) 18446744073709551615#64) 18446744073709551614#64) ∧
      t.getReg .x14=(BinOp.eval .add (BinOp.eval .add (s.getReg .x16) (s.getReg .x6)) 1#64) ∧
      t.getReg .x15=(BinOp.eval .sll (BinOp.eval .add (s.getReg .x16) (s.getReg .x6)) 32#64) ∧
      t.getReg .x16=(BinOp.eval .add (s.getReg .x16) (s.getReg .x6)) ∧
          RegsPreserved [.x7,.x14,.x15,.x16] s t ∧ ∀q,t.getMem q=s.getMem q := by
  refine ⟨b2a48 s,b2a48_steps s pc (by trivial),rfl,b2a48_x7 s,b2a48_x14 s,b2a48_x15 s,b2a48_x16 s,?_,fun _=>rfl⟩
  intro k h;cases k <;> first | exact False.elim (h (by decide)) | rfl

theorem run2a5c (s : MachineState) (pc : s.pc=0x2a5c#64) (room : accessValid (s.getReg .x2+140#64) 4=true) :
    ∃ t,Steps signImage s 1 1 t ∧ t.pc=0x2a60#64 ∧
      t.getReg .x17=(s.getWord32 (s.getReg .x2+140#64)).signExtend 64 ∧
          RegsPreserved [.x17] s t ∧ ∀q,t.getMem q=s.getMem q := by
  refine ⟨b2a5c s,b2a5c_steps s pc room,by change s.pc+4=_;rw [pc];decide,rfl,?_,fun _=>rfl⟩
  intro k h;cases k <;> first | exact False.elim (h (by decide)) | rfl

theorem run2a60 (s : MachineState) (pc : s.pc=0x2a60#64) :
    ∃ t,Steps signImage s 3 6 t ∧ t.pc=0x2a6c#64 ∧
      t.getReg .x28=(BinOp.eval .srl (BinOp.eval .mulhu (BinOp.eval .sll (s.getReg .x14) 32#64) (s.getReg .x15)) 1#64) ∧
          RegsPreserved [.x14,.x28] s t ∧ ∀q,t.getMem q=s.getMem q := by
  refine ⟨p2a60 s,p2a60_steps s pc,rfl,p2a60_x28 s,?_,fun _=>rfl⟩
  intro k h;cases k <;> first | exact False.elim (h (by decide)) | rfl
end ShrincsGolfCandidate.Caps2833.WirePackProof.SimplexRank
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.SimplexRank
open Block ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem run2a6c (s : MachineState) (pc : s.pc=0x2a6c#64) :
    ∃ t,Steps signImage s 15 21 t ∧ t.pc=0x2aa8#64 ∧
      t.getReg .x14=(BinOp.eval .mul (BinOp.eval .srl (BinOp.eval .mulhu (BinOp.eval .sll (BinOp.eval .add (BinOp.eval .add (s.getReg .x17) (s.getReg .x16)) 2#64) 32#64) (BinOp.eval .sll (BinOp.eval .add (BinOp.eval .add (s.getReg .x17) (s.getReg .x16)) 1#64) 32#64)) 1#64) (BinOp.eval .srl (BinOp.eval .sll (BinOp.eval .add (s.getReg .x17) (s.getReg .x16)) 32#64) 32#64)) ∧
      t.getReg .x15=18446744072277895851#64 ∧
      t.getReg .x16=(BinOp.eval .add (s.getReg .x17) (s.getReg .x16)) ∧
      t.getReg .x17=12297829383904690176#64 ∧
      t.getReg .x29=(BinOp.eval .sltu (BinOp.eval (.w .add) (BinOp.eval .add (s.getReg .x17) (s.getReg .x16)) 18446744073709551615#64) 18446744073709551613#64) ∧
          RegsPreserved [.x14,.x15,.x16,.x17,.x29] s t ∧ ∀q,t.getMem q=s.getMem q := by
  refine ⟨p2a6c s,p2a6c_steps s pc,rfl,p2a6c_x14 s,p2a6c_x15 s,p2a6c_x16 s,p2a6c_x17 s,p2a6c_x29 s,?_,fun _=>rfl⟩
  intro k h;cases k <;> first | exact False.elim (h (by decide)) | rfl

theorem run2aa8 (s : MachineState) (pc : s.pc=0x2aa8#64) (room : accessValid (s.getReg .x2+144#64) 4=true) :
    ∃ t,Steps signImage s 1 1 t ∧ t.pc=0x2aac#64 ∧
      t.getReg .x30=(s.getWord32 (s.getReg .x2+144#64)).signExtend 64 ∧
          RegsPreserved [.x30] s t ∧ ∀q,t.getMem q=s.getMem q := by
  refine ⟨b2aa8 s,b2aa8_steps s pc room,by change s.pc+4=_;rw [pc];decide,rfl,?_,fun _=>rfl⟩
  intro k h;cases k <;> first | exact False.elim (h (by decide)) | rfl

theorem run2aac (s : MachineState) (pc : s.pc=0x2aac#64) :
    ∃ t,Steps signImage s 3 6 t ∧ t.pc=0x2ab8#64 ∧
      t.getReg .x15=(BinOp.eval .add (s.getReg .x15) (s.getReg .x17)) ∧
      t.getReg .x31=(BinOp.eval .srl (BinOp.eval .mulhu (s.getReg .x14) (BinOp.eval .add (s.getReg .x15) (s.getReg .x17))) 1#64) ∧
          RegsPreserved [.x14,.x15,.x31] s t ∧ ∀q,t.getMem q=s.getMem q := by
  refine ⟨p2aac s,p2aac_steps s pc,rfl,p2aac_x15 s,p2aac_x31 s,?_,fun _=>rfl⟩
  intro k h;cases k <;> first | exact False.elim (h (by decide)) | rfl
end ShrincsGolfCandidate.Caps2833.WirePackProof.SimplexRank
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.SimplexRank
open Block ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem run2b04 (s : MachineState) (pc : s.pc=0x2b04#64) (room : accessValid (s.getReg .x2+128#64) 4=true) :
    ∃ t,Steps signImage s 1 1 t ∧ t.pc=0x2b08#64 ∧
      t.getReg .x14=(s.getWord32 (s.getReg .x2+128#64)).zeroExtend 64 ∧
          RegsPreserved [.x14] s t ∧ ∀q,t.getMem q=s.getMem q := by
  refine ⟨b2b04 s,b2b04_steps s pc room,by change s.pc+4=_;rw [pc];decide,rfl,?_,fun _=>rfl⟩
  intro k h;cases k <;> first | exact False.elim (h (by decide)) | rfl

theorem run2b08 (s : MachineState) (pc : s.pc=0x2b08#64) (room : accessValid (s.getReg .x2+124#64) 4=true) :
    ∃ t,Steps signImage s 1 1 t ∧ t.pc=0x2b0c#64 ∧
      t.getReg .x15=(s.getWord32 (s.getReg .x2+124#64)).zeroExtend 64 ∧
          RegsPreserved [.x15] s t ∧ ∀q,t.getMem q=s.getMem q := by
  refine ⟨b2b08 s,b2b08_steps s pc room,by change s.pc+4=_;rw [pc];decide,rfl,?_,fun _=>rfl⟩
  intro k h;cases k <;> first | exact False.elim (h (by decide)) | rfl

theorem run2b0c (s : MachineState) (pc : s.pc=0x2b0c#64) (room : accessValid (s.getReg .x2+120#64) 4=true) :
    ∃ t,Steps signImage s 1 1 t ∧ t.pc=0x2b10#64 ∧
      t.getReg .x16=(s.getWord32 (s.getReg .x2+120#64)).zeroExtend 64 ∧
          RegsPreserved [.x16] s t ∧ ∀q,t.getMem q=s.getMem q := by
  refine ⟨b2b0c s,b2b0c_steps s pc room,by change s.pc+4=_;rw [pc];decide,rfl,?_,fun _=>rfl⟩
  intro k h;cases k <;> first | exact False.elim (h (by decide)) | rfl

theorem run2b10 (s : MachineState) (pc : s.pc=0x2b10#64) (room : accessValid (s.getReg .x2+116#64) 4=true) :
    ∃ t,Steps signImage s 1 1 t ∧ t.pc=0x2b14#64 ∧
      t.getReg .x17=(s.getWord32 (s.getReg .x2+116#64)).zeroExtend 64 ∧
          RegsPreserved [.x17] s t ∧ ∀q,t.getMem q=s.getMem q := by
  refine ⟨b2b10 s,b2b10_steps s pc room,by change s.pc+4=_;rw [pc];decide,rfl,?_,fun _=>rfl⟩
  intro k h;cases k <;> first | exact False.elim (h (by decide)) | rfl

theorem run2b14 (s : MachineState) (pc : s.pc=0x2b14#64) :
    ∃ t,Steps signImage s 12 12 t ∧ t.pc=0x2b44#64 ∧
      t.getReg .x5=(BinOp.eval .add (s.getReg .x5) 16762100#64) ∧
      t.getReg .x6=(BinOp.eval (.w .add) (BinOp.eval .and (BinOp.eval (.w .sub) 0#64 (s.getReg .x30)) (s.getReg .x8)) (BinOp.eval .add (BinOp.eval .and (BinOp.eval (.w .sub) 0#64 (s.getReg .x29)) (s.getReg .x31)) (BinOp.eval .add (BinOp.eval .and (BinOp.eval (.w .sub) 0#64 (s.getReg .x7)) (s.getReg .x28)) (s.getReg .x6)))) ∧
          RegsPreserved [.x5,.x6,.x7,.x9] s t ∧ ∀q,t.getMem q=s.getMem q := by
  refine ⟨b2b14 s,b2b14_steps s pc (by trivial),rfl,b2b14_x5 s,b2b14_x6 s,?_,fun _=>rfl⟩
  intro k h;cases k <;> first | exact False.elim (h (by decide)) | rfl

theorem run2b44 (s : MachineState) (pc : s.pc=0x2b44#64) :
    ∃ t,Steps signImage s 8 8 t ∧ t.pc=0x2b70#64 ∧
      t.getReg .x7=4#64 ∧
      t.getReg .x18=8#64 ∧
      t.getReg .x19=18446744073709551615#64 ∧
      t.getReg .x20=36079#64 ∧
      t.getReg .x28=(BinOp.eval .add (s.getReg .x2) 36#64) ∧
      t.getReg .x31=(BinOp.eval .add (s.getReg .x2) 148#64) ∧
          RegsPreserved [.x7,.x18,.x19,.x20,.x28,.x29,.x31] s t ∧ ∀q,t.getMem q=s.getMem q := by
  refine ⟨b2b44 s,b2b44_steps s pc (by trivial),rfl,b2b44_x7 s,b2b44_x18 s,b2b44_x19 s,b2b44_x20 s,b2b44_x28 s,b2b44_x31 s,?_,fun _=>rfl⟩
  intro k h;cases k <;> first | exact False.elim (h (by decide)) | rfl
end ShrincsGolfCandidate.Caps2833.WirePackProof.SimplexRank
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.SimplexRank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

def setupChanges : List Reg := [.x5,.x6,.x7,.x9,.x14,.x15,.x16,.x17,.x18,.x19,.x20,.x28,.x29,.x31]
def readRem (s : MachineState) (offs : Nat) : Word :=
   (s.getWord32 (s.getReg .x2+w offs)).zeroExtend 64

theorem setup (s : MachineState) (pc : s.pc=0x2b04#64)
    (room : ∀j : Fin 4,accessValid (s.getReg .x2+w (116+4*j.val)) 4=true) :
    let rank:=BinOp.eval (.w .add) (masked (s.getReg .x30) (s.getReg .x8))
      (masked (s.getReg .x29) (s.getReg .x31)+(masked (s.getReg .x7) (s.getReg .x28)+s.getReg .x6))
    ∃ t,Steps signImage s 24 24 t ∧ t.pc=0x2b70#64 ∧ t.getReg .x6=rank ∧
      t.getReg .x5=s.getReg .x5+0xffc4f4#64 ∧ t.getReg .x7=4#64 ∧
      t.getReg .x14=readRem s 128 ∧ t.getReg .x15=readRem s 124 ∧
      t.getReg .x16=readRem s 120 ∧ t.getReg .x17=readRem s 116 ∧
      t.getReg .x28=s.getReg .x2+36#64 ∧ t.getReg .x31=s.getReg .x2+148#64 ∧
      t.getReg .x18=8#64 ∧ t.getReg .x19=0xffffffffffffffff#64 ∧ t.getReg .x20=36079#64 ∧
      RegsPreserved setupChanges s t ∧ ∀q,t.getMem q=s.getMem q := by
  obtain ⟨a,A,pa,e14,ra,ma⟩:=run2b04 s pc (room 3)
  obtain ⟨b,B,pb,e15,rb,mb⟩:=run2b08 a pa (by rw [ra .x2 (by decide)];exact room 2)
  obtain ⟨c,C,pc',e16,rc,mc⟩:=run2b0c b pb (by rw [rb .x2 (by decide),ra .x2 (by decide)];exact room 1)
  obtain ⟨d,D,pd,e17,rd,md⟩:=run2b10 c pc' (by rw [rc .x2 (by decide),rb .x2 (by decide),ra .x2 (by decide)];exact room 0)
  obtain ⟨e,E,pe,v5,v6,re,me⟩:=run2b14 d pd
  obtain ⟨t,F,pt,v7,v18,v19,v20,v28,v31,rf,mf⟩:=run2b44 e pe
  have ab : RegsPreserved [.x14,.x15] s b:=ra.trans rb (by decide) (by decide)
  have abc : RegsPreserved [.x14,.x15,.x16] s c:=ab.trans rc (by decide) (by decide)
  have abcd : RegsPreserved [.x14,.x15,.x16,.x17] s d:=abc.trans rd (by decide) (by decide)
  have abcde : RegsPreserved [.x5,.x6,.x7,.x9,.x14,.x15,.x16,.x17] s e:=abcd.trans re (by decide) (by decide)
  have cont : RegsPreserved [.x5,.x6,.x7,.x9,.x18,.x19,.x20,.x28,.x29,.x31] d t:=re.trans rf (by decide) (by decide)
  have mab : ∀q,b.getMem q=s.getMem q:=fun q=>(mb q).trans (ma q)
  have mabc : ∀q,c.getMem q=s.getMem q:=fun q=>(mc q).trans (mab q)
  have mre (x y : MachineState) (stk : x.getReg .x2=y.getReg .x2) (mem : ∀q,x.getMem q=y.getMem q) (j : Nat) :
      readRem x j=readRem y j := by unfold readRem;rw [stk,F5Caps2833.Wire.RV.getWord32_congr _ _ mem]
  refine ⟨t,((((A.trans B).trans C).trans D).trans E).trans F,pt,?_,?_,v7,?_,?_,?_,?_,?_,?_,v18,v19,v20,
    abcde.trans rf (by decide) (by decide),fun q=>(mf q).trans ((me q).trans ((md q).trans (mabc q)))⟩
  · rw [rf .x6 (by decide),v6,abcd .x30 (by decide),abcd .x8 (by decide),abcd .x29 (by decide),
      abcd .x31 (by decide),abcd .x7 (by decide),abcd .x28 (by decide),abcd .x6 (by decide)];rfl
  · rw [rf .x5 (by decide),v5,abcd .x5 (by decide)];rfl
  · rw [cont .x14 (by decide),rd .x14 (by decide),rc .x14 (by decide),rb .x14 (by decide)];exact e14
  · rw [cont .x15 (by decide),rd .x15 (by decide),rc .x15 (by decide)];exact e15.trans (mre a s (ra _ (by decide)) ma 124)
  · rw [cont .x16 (by decide),rd .x16 (by decide)];exact e16.trans (mre b s (ab _ (by decide)) mab 120)
  · rw [cont .x17 (by decide)];exact e17.trans (mre c s (abc _ (by decide)) mabc 116)
  · rw [v28,abcde .x2 (by decide)];rfl
  · rw [v31,abcde .x2 (by decide)];rfl
#print axioms setup
end ShrincsGolfCandidate.Caps2833.WirePackProof.SimplexRank
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.SimplexRank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block F5Caps2833.Wire.RV
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

def firstChanges : List Reg := [.x7,.x14,.x15,.x16,.x17,.x28]

theorem first (s : MachineState) (pc : s.pc=0x2a48#64)
    (room : accessValid (s.getReg .x2+140#64) 4=true) :
    let v:=s.getReg .x16+s.getReg .x6
    ∃ t,Steps signImage s 9 12 t ∧ t.pc=0x2a6c#64 ∧ t.getReg .x16=v ∧
      t.getReg .x7=guard v 0xfffffffffffffffe#64 ∧ t.getReg .x28=choose2 v ∧
      t.getReg .x17=(s.getWord32 (s.getReg .x2+140#64)).signExtend 64 ∧
      RegsPreserved firstChanges s t ∧ ∀q,t.getMem q=s.getMem q := by
  obtain ⟨a,A,pa,g7,e14,e15,e16,ra,ma⟩:=run2a48 s pc
  obtain ⟨b,B,pb,e17,rb,mb⟩:=run2a5c a pa (by rw [ra .x2 (by decide)];exact room)
  obtain ⟨t,C,pt,x28,rc,mc⟩:=run2a60 b pb
  refine ⟨t,(A.trans B).trans C,pt,?_,?_,?_,?_,?_,fun q=>(mc q).trans ((mb q).trans (ma q))⟩
  · rw [rc .x16 (by decide),rb .x16 (by decide),e16];rfl
  · rw [rc .x7 (by decide),rb .x7 (by decide),g7];rfl
  · rw [x28,rb .x14 (by decide),rb .x15 (by decide),e14,e15];rfl
  · rw [rc .x17 (by decide),e17,ra .x2 (by decide),getWord32_congr _ _ ma]
  · exact (ra.trans (c := [Reg.x7,.x14,.x15,.x16,.x17]) rb (by decide) (by decide)).trans rc
      (by decide : ∀j,j∈[Reg.x7,.x14,.x15,.x16,.x17] → j∈firstChanges) (by decide)

#print axioms first
end ShrincsGolfCandidate.Caps2833.WirePackProof.SimplexRank
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.SimplexRank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block F5Caps2833.Wire.RV
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

def secondChanges : List Reg := [.x14,.x15,.x16,.x17,.x29,.x30,.x31]

theorem second (s : MachineState) (pc : s.pc=0x2a6c#64)
    (room : accessValid (s.getReg .x2+144#64) 4=true) :
    let v:=s.getReg .x17+s.getReg .x16
    ∃ t,Steps signImage s 19 28 t ∧ t.pc=0x2ab8#64 ∧ t.getReg .x16=v ∧
      t.getReg .x29=guard v 0xfffffffffffffffd#64 ∧ t.getReg .x31=choose3 v ∧
      t.getReg .x30=(s.getWord32 (s.getReg .x2+144#64)).signExtend 64 ∧
      t.getReg .x15=reciprocal ∧ RegsPreserved secondChanges s t ∧ ∀q,t.getMem q=s.getMem q := by
  obtain ⟨a,A,pa,e14,e15,e16,e17,g29,ra,ma⟩:=run2a6c s pc
  obtain ⟨b,B,pb,e30,rb,mb⟩:=run2aa8 a pa (by rw [ra .x2 (by decide)];exact room)
  obtain ⟨t,C,pt,x15,x31,rc,mc⟩:=run2aac b pb
  have K : BinOp.eval .add (b.getReg .x15) (b.getReg .x17)=reciprocal := by
    rw [rb .x15 (by decide),rb .x17 (by decide),e15,e17];decide
  refine ⟨t,(A.trans B).trans C,pt,?_,?_,?_,?_,?_,?_,fun q=>(mc q).trans ((mb q).trans (ma q))⟩
  · rw [rc .x16 (by decide),rb .x16 (by decide),e16];rfl
  · rw [rc .x29 (by decide),rb .x29 (by decide),g29];rfl
  · rw [x31,K,rb .x14 (by decide),e14];rfl
  · rw [rc .x30 (by decide),e30,ra .x2 (by decide),getWord32_congr _ _ ma]
  · exact x15.trans K
  · exact (ra.trans (c := [Reg.x14,.x15,.x16,.x17,.x29,.x30]) rb (by decide) (by decide)).trans rc
      (by decide : ∀j,j∈[Reg.x14,.x15,.x16,.x17,.x29,.x30] → j∈secondChanges) (by decide)

#print axioms second
end ShrincsGolfCandidate.Caps2833.WirePackProof.SimplexRank
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.SimplexRank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

def thirdChanges : List Reg := [.x8,.x14,.x15,.x16,.x17,.x30]

theorem third (s : MachineState) (pc : s.pc=0x2ab8#64) (recip : s.getReg .x15=reciprocal) :
    let v:=s.getReg .x30+s.getReg .x16
    let t:=p2ab8 s
    Steps signImage s 19 31 t ∧ t.pc=0x2b04#64 ∧
      t.getReg .x30=guard v 0xfffffffffffffffc#64 ∧ t.getReg .x8=choose4 v ∧
      RegsPreserved thirdChanges s t ∧ ∀q,t.getMem q=s.getMem q := by
  refine ⟨p2ab8_steps s pc,rfl,?_,?_,?_,fun _=>rfl⟩
  · rw [p2ab8_x30]
    unfold guard
    rfl
  · rw [p2ab8_x8]
    let v:=s.getReg .x30+s.getReg .x16
    change ((rv64_mulhu (((rv64_mulhu ((v+3#64) <<< 32) ((v+2#64) <<< 32)) >>> 1)*
        (((v+1#64) <<< 32) >>> 32)) (s.getReg .x15) >>> 1)*((v <<< 32) >>> 32)) >>> 2=choose4 v
    rw [recip]
    rfl
  · intro reg h
    cases reg <;> first | exact False.elim (h (by decide)) | rfl
#print axioms third
end ShrincsGolfCandidate.Caps2833.WirePackProof.SimplexRank
end

section

end
