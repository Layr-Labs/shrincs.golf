import ShrincsGolfCandidate.Caps2833.Forest.OnPathTailFrame
import ShrincsGolfCandidate.Caps2833.Signer.Code
import ShrincsGolfCandidate.Caps2833.Forest.GuardProject
import ShrincsGolfCandidate.Caps2833.Forest.DecodedState

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeChildRequest
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 TreeChain
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
def readyWords : List (BitVec 32) := [0x11013423#32, 0x000b3283#32, 0x10513823#32, 0x10b13c23#32, 0x12c13023#32, 0x12013423#32, 0x12013823#32, 0x12a13c23#32, 0x14013023#32, 0x10810513#32, 0x04000593#32, 0x0e810613#32, 0x00000293#32]
theorem readyAt : CodeAt signImage 0x3940#64 readyWords :=
  Signer.Code.codeAt 2640 readyWords (by decide) (by decide +kernel)
shrincs_block readySym := symRun {noAlias:=true} readyWords 0x3940#64 14
abbrev ready (s : MachineState) := readySym.res.toState s

theorem run (n : Fin 5) (s : MachineState) (pos tag node : Nat) (pc : s.pc=0x3940#64)
    (sp : s.getReg .x2=base n) (ptr : s.getReg .x22=0x1b00d8#64)
    (loc : s.getMem 0x1b00d8#64=.ofNat 64 pos) (tg : s.getReg .x16=.ofNat 64 tag)
    (input : atRegs s node .x11 .x12 .x10) :
    SimRun signImage s (qQuery (nodeQuery pos tag node 0 false)) 14 (fun t ans c=> t=writeHash (ready s) ans ∧ c=⟨14,143,1,1⟩) := by
  obtain ⟨lo,mid,high⟩:=input
  have pre : Steps signImage s 13 13 (ready s):=by
    apply symRun_sound readySym readyAt s pc
    simp [Result.obligs,readySym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr,sp] <;> clear sp <;> revert n <;> decide +kernel
  have R : (ready s).pc=0x3974#64 ∧ (ready s).getReg .x5=0#64 ∧ (ready s).getReg .x10=source n ∧
      (ready s).getReg .x11=64#64 ∧ (ready s).getReg .x12=target n false := by
    refine ⟨rfl,rfl,?_,rfl,?_⟩ <;> change s.getReg .x2+_= _ <;> rw [sp] <;> try simp only [E.eval] <;> clear sp <;> revert n <;> decide +kernel
  obtain ⟨rpc,zero,src,len,out⟩:=R
  have fetchH : fetch signImage (ready s)=some (.base .ECALL) :=
    (CodeAt.fetch (Signer.Code.codeAt 2653 [0x73#32] (by decide) (by decide +kernel)) _ rpc).trans rfl
  obtain ⟨sa,sr,da,dr,above⟩:=target_valid n false
  have valid:=hashArgumentsValid_of (ready s) _ _ 1 src len out (by decide) sa sr da dr
  apply node_query_run pre fetchH zero valid pos tag node 0 false src len sa above
  constructor <;> simp only [ready,Result.toState,SymState.toState_getMem,readySym.res,memEval,Addr.eval,E.eval,BinOp.eval,sp,ptr,loc,tg,lo,mid,high]
  all_goals fin_cases n <;> rfl
#print axioms run
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeChildRequest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeChildProject
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 TreeChain
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests OracleComp OracleSpec Verify.Projection
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
def afterWords : List (BitVec 32) := [0x0f813503#32, 0x10013583#32, 0x03a57533#32, 0x03a5f5b3#32, 0x037585b3#32, 0x0f013603#32, 0x00a58533#32, 0x03a57533#32, 0x0e813583#32, 0x01567633#32, 0x03351293#32, 0x0022d293#32, 0x00566633#32, 0x00d55513#32, 0xfff78793#32, 0x01380833#32, 0x03178063#32]
theorem afterAt : CodeAt signImage 0x3978#64 afterWords :=
  Signer.Code.codeAt 2654 afterWords (by decide) (by decide +kernel)
shrincs_block afterSym := symRun {noAlias:=true} afterWords 0x3978#64 18
abbrev after (s : MachineState) := afterSym.res.toState s

abbrev delta := 28
abbrev clobs : List Reg := [.x5,.x10,.x11,.x12,.x15,.x16,.x11,.x12,.x10]
theorem steps (n : Fin 5) (s : MachineState) (pc : s.pc=0x3978#64) (sp : s.getReg .x2=base n) :
    Steps signImage s 17 29 (after s) :=
  symRun_sound afterSym afterAt s pc (stackValid_sound s _ sp _ ((by decide +kernel : ∀u : Fin 5, afterSym.res.st.obl.all (stackValid (base u))=true) n))
theorem output (n : Fin 5) (s : MachineState) (raw : BitVec 256) (sp : s.getReg .x2=base n)
    (divisor : s.getReg .x26=36079#64) (mul : s.getReg .x23=22193#64) (mask : s.getReg .x21=0x1ffffffffffff#64)
    (d0 : s.getMem (base n+232#64)=wordAt raw 0) (d1 : s.getMem (base n+240#64)=wordAt raw 1)
    (d2 : s.getMem (base n+248#64)=wordAt raw 2) (d3 : s.getMem (base n+256#64)=wordAt raw 3) :
    atRegs (after s) (project false raw) .x11 .x12 .x10 := by
  simp only [BitVec.add_comm] at d0 d1 d2 d3
  simpa [atRegs,after,Result.toState,SymState.toState_getReg,afterSym.res,RegFile.get,E.eval,BinOp.eval,
    Addr.eval,sp,divisor,mul,mask,d0,d1,d2,d3,residue,BitVec.add_comm] using projected_chain raw

theorem control (s : MachineState) :
    (after s).pc=(if s.getReg .x15+0xffffffffffffffff#64=s.getReg .x17 then 0x39d8#64 else 0x39bc#64) ∧
    (after s).getReg .x15=s.getReg .x15+0xffffffffffffffff#64 ∧
    (after s).getReg .x16=s.getReg .x16+s.getReg .x19 ∧ (∀q,(after s).getMem q=s.getMem q) ∧ RegsPreserved clobs s (after s) := by
  refine ⟨?_,?_,?_,fun _=>rfl,SymState.regsPreserved (by decide) s _⟩ <;>
    simp [after,Result.toState,SymState.toState_pc,SymState.toState_getReg,afterSym.res,RegFile.get,E.eval,BinOp.eval,CmpOp.eval,BitVec.add_comm]

theorem request_frame (n : Fin 5) (s : MachineState) (sp : s.getReg .x2=base n) (raw : BitVec 256) :
    MemEqOutside (scratch n false) s (writeHash (TreeChildRequest.ready s) raw) := by
  have f : MemEqOutside [(natBase n+264,natBase n+328)] s (TreeChildRequest.ready s):=
    stack_frame s TreeChildRequest.readySym.res.st _ _ sp _ _ ((by decide +kernel : ∀v : Fin 5, TreeChildRequest.readySym.res.st.mem.all (inStackRange (base v) (natBase v+264) (natBase v+328))=true) n)
  have dst : (TreeChildRequest.ready s).getReg .x12=base n+232#64 :=by change s.getReg .x2+232#64=_;rw [sp]
  intro q hq
  have out:=hq (natBase n+232,natBase n+264) (by simp [scratch])
  have oth:=hq (natBase n+264,natBase n+328) (by simp [scratch])
  refine (writeHash_getMem_ne _ _ _ ?_ ?_ ?_ ?_).trans (f _ (by simpa using oth))
  all_goals rw [dst];intro eq;rw [eq] at out;fin_cases n <;> contradiction
#print axioms output
#print axioms request_frame
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeChildProject
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeChildHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 TreeChain
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests OracleComp OracleSpec Verify.Projection
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
theorem one (n : Fin 5) (s : MachineState) (pos tag node : Nat) (pc : s.pc=0x3940#64)
    (sp : s.getReg .x2=base n) (ptr : s.getReg .x22=0x1b00d8#64)
    (loc : s.getMem 0x1b00d8#64=.ofNat 64 pos) (tg : s.getReg .x16=.ofNat 64 tag)
    (input : atRegs s node .x11 .x12 .x10) (divisor : s.getReg .x26=36079#64)
    (mul : s.getReg .x23=22193#64) (mask : s.getReg .x21=0x1ffffffffffff#64) :
    SimRun signImage s (qQuery (nodeQuery pos tag node 0 false)) 31 (fun t ans c=>
      atRegs t (project false ans) .x11 .x12 .x10 ∧
      t.pc=(if s.getReg .x15+0xffffffffffffffff#64=s.getReg .x17 then 0x39d8#64 else 0x39bc#64) ∧
      t.getReg .x15=s.getReg .x15+0xffffffffffffffff#64 ∧ t.getReg .x16=s.getReg .x16+s.getReg .x19 ∧
      RegsPreserved TreeChildProject.clobs s t ∧ MemEqOutside (scratch n false) s t ∧ c=⟨31,172,1,1⟩) := by
  apply (TreeChildRequest.run n s pos tag node pc sp ptr loc tg input).then_steps_var (M:=17)
  rintro a ans fee ⟨rfl,rfl⟩ _
  let a:=writeHash (TreeChildRequest.ready s) ans
  have keep : RegsPreserved [.x5,.x10,.x11,.x12] s a := fun z hz=>
    (writeHash_getReg _ _ _).trans ((SymState.regsPreserved (st:=TreeChildRequest.readySym.res.st) (by decide) s _ ) z hz)
  have ap : a.pc=0x3978#64 := (writeHash_pc _ _).trans rfl
  have asp := (keep .x2 (by decide)).trans sp
  have dst : (TreeChildRequest.ready s).getReg .x12=base n+232#64 :=by change s.getReg .x2+232#64=_;rw [sp]
  obtain ⟨d0,d1,d2,d3⟩:=writeHash_getMem_words (TreeChildRequest.ready s) ans
  rw [dst] at d0 d1 d2 d3
  have D0 : a.getMem (base n+232#64)=wordAt ans 0:=d0
  have D1 : a.getMem (base n+240#64)=wordAt ans 1:=by simpa [a,wordAt,BitVec.add_assoc] using d1
  have D2 : a.getMem (base n+248#64)=wordAt ans 2:=by simpa [a,wordAt,BitVec.add_assoc] using d2
  have D3 : a.getMem (base n+256#64)=wordAt ans 3:=by simpa [a,wordAt,BitVec.add_assoc] using d3
  have out:=TreeChildProject.output n a ans asp ((keep _ (by decide)).trans divisor) ((keep _ (by decide)).trans mul)
       ((keep _ (by decide)).trans mask) D0 D1 D2 D3
  obtain ⟨dest,count,tag',mem,regs⟩:=TreeChildProject.control a
  have k1:=keep .x15 (by decide)
  have k2:=keep .x17 (by decide)
  have k3:=keep .x16 (by decide)
  have k4:=keep .x19 (by decide)
  rw [k1,k2] at dest
  rw [k1] at count
  rw [k3,k4] at tag'
  refine ⟨17,29,TreeChildProject.after a,le_rfl,TreeChildProject.steps n a ap asp,out,dest,count,tag',?_,?_,rfl⟩
  · exact keep.trans regs (by decide) (by decide)
  · intro q hq;exact (mem q).trans (TreeChildProject.request_frame n s sp ans q hq)
#print axioms one
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeChildHash
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeGuardRequest
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 TreeChain
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
def readyWords : List (BitVec 32) := [0x11f13423#32, 0x000b3503#32, 0x10a13823#32, 0x11c13c23#32, 0x13d13023#32, 0x12013423#32, 0x12013823#32, 0x12713c23#32, 0x14013023#32, 0x10810513#32, 0x04000593#32, 0x09810613#32, 0x00000293#32]
theorem readyAt : CodeAt signImage 0x3bc8#64 readyWords :=
  Signer.Code.codeAt 2802 readyWords (by decide) (by decide +kernel)
shrincs_block readySym := symRun {noAlias:=true} readyWords 0x3bc8#64 14
abbrev ready (s : MachineState) := readySym.res.toState s

theorem run (n : Fin 5) (s : MachineState) (pos tag node : Nat) (pc : s.pc=0x3bc8#64)
    (sp : s.getReg .x2=base n) (ptr : s.getReg .x22=0x1b00d8#64)
    (loc : s.getMem 0x1b00d8#64=.ofNat 64 pos) (tg : s.getReg .x31=.ofNat 64 tag)
    (input : atRegs s node .x28 .x29 .x7) :
    SimRun signImage s (qQuery (nodeQuery pos tag node 0 false)) 14 (fun t ans c=> t=writeHash (ready s) ans ∧ c=⟨14,143,1,1⟩) := by
  obtain ⟨lo,mid,high⟩:=input
  have pre : Steps signImage s 13 13 (ready s):=by
    apply symRun_sound readySym readyAt s pc
    simp [Result.obligs,readySym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr,sp] <;> clear sp <;> revert n <;> decide +kernel
  have R : (ready s).pc=0x3bfc#64 ∧ (ready s).getReg .x5=0#64 ∧ (ready s).getReg .x10=source n ∧
      (ready s).getReg .x11=64#64 ∧ (ready s).getReg .x12=target n true := by
    refine ⟨rfl,rfl,?_,rfl,?_⟩ <;> change s.getReg .x2+_= _ <;> rw [sp] <;> try simp only [E.eval] <;> clear sp <;> revert n <;> decide +kernel
  obtain ⟨rpc,zero,src,len,out⟩:=R
  have fetchH : fetch signImage (ready s)=some (.base .ECALL) :=
    (CodeAt.fetch (Signer.Code.codeAt 2815 [0x73#32] (by decide) (by decide +kernel)) _ rpc).trans rfl
  obtain ⟨sa,sr,da,dr,above⟩:=target_valid n true
  have valid:=hashArgumentsValid_of (ready s) _ _ 1 src len out (by decide) sa sr da dr
  apply node_query_run pre fetchH zero valid pos tag node 0 false src len sa above
  constructor <;> simp only [ready,Result.toState,SymState.toState_getMem,readySym.res,memEval,Addr.eval,E.eval,BinOp.eval,sp,ptr,loc,tg,lo,mid,high]
  all_goals fin_cases n <;> rfl
#print axioms run
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeGuardRequest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeGuardProject
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 TreeChain
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests OracleComp OracleSpec Verify.Projection
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
def afterWords : List (BitVec 32) := [0x0a813503#32, 0x0b013583#32, 0x02957533#32, 0x0295f5b3#32, 0x037585b3#32, 0x0a013603#32, 0x00a58533#32, 0x02957533#32, 0x09813e03#32, 0x015675b3#32, 0x03351613#32, 0x00265613#32, 0x00c5eeb3#32, 0x00d55393#32, 0xffff0f13#32, 0x012f8fb3#32, 0x008f0e63#32]
theorem afterAt : CodeAt signImage 0x3c00#64 afterWords :=
  Signer.Code.codeAt 2816 afterWords (by decide) (by decide +kernel)
shrincs_block afterSym := symRun {noAlias:=true} afterWords 0x3c00#64 18
abbrev after (s : MachineState) := afterSym.res.toState s

abbrev delta := 24
abbrev clobs : List Reg := [.x5,.x10,.x11,.x12,.x30,.x31,.x28,.x29,.x7]
theorem steps (n : Fin 5) (s : MachineState) (pc : s.pc=0x3c00#64) (sp : s.getReg .x2=base n) :
    Steps signImage s 17 29 (after s) :=
  symRun_sound afterSym afterAt s pc (stackValid_sound s _ sp _ ((by decide +kernel : ∀u : Fin 5, afterSym.res.st.obl.all (stackValid (base u))=true) n))
theorem output (n : Fin 5) (s : MachineState) (raw : BitVec 256) (sp : s.getReg .x2=base n)
    (divisor : s.getReg .x9=36079#64) (mul : s.getReg .x23=22193#64) (mask : s.getReg .x21=0x1ffffffffffff#64)
    (d0 : s.getMem (base n+152#64)=wordAt raw 0) (d1 : s.getMem (base n+160#64)=wordAt raw 1)
    (d2 : s.getMem (base n+168#64)=wordAt raw 2) (d3 : s.getMem (base n+176#64)=wordAt raw 3) :
    atRegs (after s) (project false raw) .x28 .x29 .x7 := by
  simp only [BitVec.add_comm] at d0 d1 d2 d3
  simpa [atRegs,after,Result.toState,SymState.toState_getReg,afterSym.res,RegFile.get,E.eval,BinOp.eval,
    Addr.eval,sp,divisor,mul,mask,d0,d1,d2,d3,residue,BitVec.add_comm] using projected_chain raw

theorem control (s : MachineState) :
    (after s).pc=(if s.getReg .x30+0xffffffffffffffff#64=s.getReg .x8 then 0x3c5c#64 else 0x3c44#64) ∧
    (after s).getReg .x30=s.getReg .x30+0xffffffffffffffff#64 ∧
    (after s).getReg .x31=s.getReg .x31+s.getReg .x18 ∧ (∀q,(after s).getMem q=s.getMem q) ∧ RegsPreserved clobs s (after s) := by
  refine ⟨?_,?_,?_,fun _=>rfl,SymState.regsPreserved (by decide) s _⟩ <;>
    simp [after,Result.toState,SymState.toState_pc,SymState.toState_getReg,afterSym.res,RegFile.get,E.eval,BinOp.eval,CmpOp.eval,BitVec.add_comm]

theorem request_frame (n : Fin 5) (s : MachineState) (sp : s.getReg .x2=base n) (raw : BitVec 256) :
    MemEqOutside (scratch n true) s (writeHash (TreeGuardRequest.ready s) raw) := by
  have f : MemEqOutside [(natBase n+264,natBase n+328)] s (TreeGuardRequest.ready s):=
    stack_frame s TreeGuardRequest.readySym.res.st _ _ sp _ _ ((by decide +kernel : ∀v : Fin 5, TreeGuardRequest.readySym.res.st.mem.all (inStackRange (base v) (natBase v+264) (natBase v+328))=true) n)
  have dst : (TreeGuardRequest.ready s).getReg .x12=base n+152#64 :=by change s.getReg .x2+152#64=_;rw [sp]
  intro q hq
  have out:=hq (natBase n+152,natBase n+184) (by simp [scratch])
  have oth:=hq (natBase n+264,natBase n+328) (by simp [scratch])
  refine (writeHash_getMem_ne _ _ _ ?_ ?_ ?_ ?_).trans (f _ (by simpa using oth))
  all_goals rw [dst];intro eq;rw [eq] at out;fin_cases n <;> contradiction
#print axioms output
#print axioms request_frame
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeGuardProject
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeGuardHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 TreeChain
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests OracleComp OracleSpec Verify.Projection
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
theorem one (n : Fin 5) (s : MachineState) (pos tag node : Nat) (pc : s.pc=0x3bc8#64)
    (sp : s.getReg .x2=base n) (ptr : s.getReg .x22=0x1b00d8#64)
    (loc : s.getMem 0x1b00d8#64=.ofNat 64 pos) (tg : s.getReg .x31=.ofNat 64 tag)
    (input : atRegs s node .x28 .x29 .x7) (divisor : s.getReg .x9=36079#64)
    (mul : s.getReg .x23=22193#64) (mask : s.getReg .x21=0x1ffffffffffff#64) :
    SimRun signImage s (qQuery (nodeQuery pos tag node 0 false)) 31 (fun t ans c=>
      atRegs t (project false ans) .x28 .x29 .x7 ∧
      t.pc=(if s.getReg .x30+0xffffffffffffffff#64=s.getReg .x8 then 0x3c5c#64 else 0x3c44#64) ∧
      t.getReg .x30=s.getReg .x30+0xffffffffffffffff#64 ∧ t.getReg .x31=s.getReg .x31+s.getReg .x18 ∧
      RegsPreserved TreeGuardProject.clobs s t ∧ MemEqOutside (scratch n true) s t ∧ c=⟨31,172,1,1⟩) := by
  apply (TreeGuardRequest.run n s pos tag node pc sp ptr loc tg input).then_steps_var (M:=17)
  rintro a ans fee ⟨rfl,rfl⟩ _
  let a:=writeHash (TreeGuardRequest.ready s) ans
  have keep : RegsPreserved [.x5,.x10,.x11,.x12] s a := fun z hz=>
    (writeHash_getReg _ _ _).trans ((SymState.regsPreserved (st:=TreeGuardRequest.readySym.res.st) (by decide) s _ ) z hz)
  have ap : a.pc=0x3c00#64 := (writeHash_pc _ _).trans rfl
  have asp := (keep .x2 (by decide)).trans sp
  have dst : (TreeGuardRequest.ready s).getReg .x12=base n+152#64 :=by change s.getReg .x2+152#64=_;rw [sp]
  obtain ⟨d0,d1,d2,d3⟩:=writeHash_getMem_words (TreeGuardRequest.ready s) ans
  rw [dst] at d0 d1 d2 d3
  have D0 : a.getMem (base n+152#64)=wordAt ans 0:=d0
  have D1 : a.getMem (base n+160#64)=wordAt ans 1:=by simpa [a,wordAt,BitVec.add_assoc] using d1
  have D2 : a.getMem (base n+168#64)=wordAt ans 2:=by simpa [a,wordAt,BitVec.add_assoc] using d2
  have D3 : a.getMem (base n+176#64)=wordAt ans 3:=by simpa [a,wordAt,BitVec.add_assoc] using d3
  have out:=TreeGuardProject.output n a ans asp ((keep _ (by decide)).trans divisor) ((keep _ (by decide)).trans mul)
       ((keep _ (by decide)).trans mask) D0 D1 D2 D3
  obtain ⟨dest,count,tag',mem,regs⟩:=TreeGuardProject.control a
  have k1:=keep .x30 (by decide)
  have k2:=keep .x8 (by decide)
  have k3:=keep .x31 (by decide)
  have k4:=keep .x18 (by decide)
  rw [k1,k2] at dest
  rw [k1] at count
  rw [k3,k4] at tag'
  refine ⟨17,29,TreeGuardProject.after a,le_rfl,TreeGuardProject.steps n a ap asp,out,dest,count,tag',?_,?_,rfl⟩
  · exact keep.trans regs (by decide) (by decide)
  · intro q hq;exact (mem q).trans (TreeGuardProject.request_frame n s sp ans q hq)
#print axioms one
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeGuardHash
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests Verify.Projection
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

def leafReqWords : List (BitVec 32) := [0x01480833#32,0x00880813#32,0x11013423#32,0x000b3503#32,0x10a13823#32,0x11c13c23#32,0x13d13023#32,0x12f13423#32,0x13813823#32,0x12713c23#32,0x14d13023#32,0x10810513#32,0x04000593#32,0x0c810613#32,0x00000293#32]
theorem leafReqAt : CodeAt signImage 0x3c88#64 leafReqWords :=
 Signer.Code.codeAt 2850 leafReqWords (by decide) (by decide +kernel)
shrincs_block leafReqSym := symRun {noAlias:=true} leafReqWords 0x3c88#64 16
abbrev leafReq (s:MachineState) := leafReqSym.res.toState s
theorem leafReq_steps (s:MachineState) (p:s.pc=0x3c88#64) (v:leafReqSym.res.obligs s) :
 Steps signImage s 15 15 (leafReq s) := symRun_sound leafReqSym leafReqAt s p v

def internalReqWords : List (BitVec 32) := [0x01813503#32,0x00813583#32,0x00a58533#32,0x01013583#32,0x02059593#32,0x0095d593#32,0x00b50533#32,0x01050513#32,0x09813583#32,0x0a013603#32,0x0a813683#32,0x10a13423#32,0x000b3503#32,0x0b013703#32,0x0b813783#32,0x0c013803#32,0x10a13823#32,0x10b13c23#32,0x12c13023#32,0x12e13423#32,0x12f13823#32,0x12d13c23#32,0x15013023#32,0x10810513#32,0x04000593#32,0x06010613#32,0x00000293#32]
theorem internalReqAt : CodeAt signImage 0x39f0#64 internalReqWords :=
 Signer.Code.codeAt 2684 internalReqWords (by decide) (by decide +kernel)
shrincs_block internalReqSym := symRun {noAlias:=true} internalReqWords 0x39f0#64 28
abbrev internalReq (s:MachineState) := internalReqSym.res.toState s
theorem internalReq_steps (s:MachineState) (p:s.pc=0x39f0#64) (v:internalReqSym.res.obligs s) :
 Steps signImage s 27 27 (internalReq s) := symRun_sound internalReqSym internalReqAt s p v

def leafProjWords : List (BitVec 32) := [0x0d813503#32,0x0e013583#32,0x00009637#32,0xcef6061b#32,0x02c57533#32,0x02c5f5b3#32,0x037585b3#32,0x0c813683#32,0x0d013703#32,0x00a58533#32,0x02c57533#32]
theorem leafProjAt : CodeAt signImage 0x3cc8#64 leafProjWords :=
 Signer.Code.codeAt 2866 leafProjWords (by decide) (by decide +kernel)
shrincs_block leafProjSym := symRun {noAlias:=true} leafProjWords 0x3cc8#64 12
abbrev leafProj (s:MachineState) := leafProjSym.res.toState s
theorem leafProj_steps (s:MachineState) (p:s.pc=0x3cc8#64) (v:leafProjSym.res.obligs s) :
 Steps signImage s 11 23 (leafProj s) := symRun_sound leafProjSym leafProjAt s p v

def internalProjWords : List (BitVec 32) := [0x07013503#32,0x07813583#32,0x00009637#32,0xcef6061b#32,0x02c57533#32,0x02c5f5b3#32,0x037585b3#32,0x06013683#32,0x06813703#32,0x00a58533#32,0x02c57533#32,0x02013783#32]
theorem internalProjAt : CodeAt signImage 0x3a60#64 internalProjWords :=
 Signer.Code.codeAt 2712 internalProjWords (by decide) (by decide +kernel)
shrincs_block internalProjSym := symRun {noAlias:=true} internalProjWords 0x3a60#64 13
abbrev internalProj (s:MachineState) := internalProjSym.res.toState s
theorem internalProj_steps (s:MachineState) (p:s.pc=0x3a60#64) (v:internalProjSym.res.obligs s) :
 Steps signImage s 12 24 (internalProj s) := symRun_sound internalProjSym internalProjAt s p v

def leafOutWords : List (BitVec 32) := [0x00d9b023#32,0x015775b3#32,0x03351613#32,0x00265613#32,0x00c5e5b3#32,0x00b9b423#32,0x00d55513#32,0x00a9b823#32]
theorem leafOutAt : CodeAt signImage 0x3cf4#64 leafOutWords :=
 Signer.Code.codeAt 2877 leafOutWords (by decide) (by decide +kernel)
shrincs_block leafOutSym := symRun {noAlias:=true} leafOutWords 0x3cf4#64 9
abbrev leafOut (s:MachineState) := leafOutSym.res.toState s
theorem leafOut_steps (s:MachineState) (p:s.pc=0x3cf4#64) (v:leafOutSym.res.obligs s) :
 Steps signImage s 8 8 (leafOut s) := symRun_sound leafOutSym leafOutAt s p v

def internalOutWords : List (BitVec 32) := [0x00d7b023#32,0x015775b3#32,0x03351613#32,0x00265613#32,0x00c5e5b3#32,0x00b7b423#32,0x00d55513#32,0x00a7b823#32,0x2640006f#32]
theorem internalOutAt : CodeAt signImage 0x3a90#64 internalOutWords :=
 Signer.Code.codeAt 2724 internalOutWords (by decide) (by decide +kernel)
shrincs_block internalOutSym := symRun {noAlias:=true} internalOutWords 0x3a90#64 10
abbrev internalOut (s:MachineState) := internalOutSym.res.toState s
theorem internalOut_steps (s:MachineState) (p:s.pc=0x3a90#64) (v:internalOutSym.res.obligs s) :
 Steps signImage s 9 9 (internalOut s) := symRun_sound internalOutSym internalOutAt s p v
abbrev w (x:Nat):Word:=.ofNat 64 x
def entry (n:Fin 5):Nat:=0xdffea0-432*n.val
def stack (n:Fin 5):Nat:=entry n-432
def dest (n:Fin 5):Nat:=if n=0 then 0xdfff58 else entry n+128
abbrev scratch (n:Fin 5):Word:=w (stack n)
abbrev addr (n:Fin 5) (k:Nat):Word:=scratch n+w k
abbrev Header (s:MachineState) (n:Fin 5) := s.getReg .x2=scratch n ∧ s.getReg .x22=0x1b00d8#64
structure Constants (s:MachineState) : Prop where
 mask:s.getReg .x21=0x1ffffffffffff#64
 factor:s.getReg .x23=22193#64
def NodeAt (s:MachineState) (a:Word) (x:Nat) := s.getMem a=nodeLo x ∧ s.getMem (a+8)=nodeMiddle x false ∧ s.getMem (a+16)=nodeHigh x false
def reqFrame (n:Fin 5):List (Nat×Nat):=[(stack n+264,stack n+328)]
def resultFrame (n:Fin 5) (dst:Nat):List (Nat×Nat):=[(stack n+dst,stack n+dst+32)]
def outFrame (n:Fin 5):List (Nat×Nat):=[(dest n,dest n+24)]
def changed : List Reg := [.x5,.x10,.x11,.x12,.x13,.x14,.x15,.x16]
#print axioms internalReq_steps
#print axioms leafOut_steps
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeHash
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests Verify.Projection
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
def prior (n:Fin 5) (d:Nat) := reqFrame n ++ resultFrame n d
def frame (n:Fin 5) (d:Nat) := prior n d ++ outFrame n

theorem hash_frame (s:MachineState) (x:BitVec 256) (n:Fin 5) (d:Nat) (hd:d=96∨d=200)
  (out:s.getReg .x12=addr n d): MemEqOutside (resultFrame n d) s (writeHash s x) := by
 intro a far
 have outside:=far (stack n+d,stack n+d+32) (by simp [resultFrame])
 have sep (i:Fin 4):a≠addr n d+w (8*i.val) := by
  intro eq
  have inside:∀(j:Fin 5)(z:Fin 4),stack j+d≤(addr j d+w (8*z.val)).toNat ∧
   (addr j d+w (8*z.val)).toNat<stack j+d+32:=by rcases hd with rfl|rfl <;>decide
  rw [eq] at outside
  have :=inside n i
  omega
 apply writeHash_getMem_ne <;> rw [out]
 · simpa only [BitVec.add_zero] using (show a≠addr n d+0#64 from sep 0)
 · exact sep 1
 · exact sep 2
 · exact sep 3

theorem before_frame {n:Fin 5} {d:Nat} {s t u:MachineState}
 (a:MemEqOutside (reqFrame n) s t) (b:MemEqOutside (resultFrame n d) t u):MemEqOutside (prior n d) s u :=
 fun q far=>(b q (fun k hk=>far k (List.mem_append_right _ hk))).trans (a q (fun k hk=>far k (List.mem_append_left _ hk)))

theorem full_frame {n:Fin 5} {d:Nat} {s t u:MachineState}
 (a:MemEqOutside (prior n d) s t) (b:MemEqOutside (outFrame n) t u):MemEqOutside (frame n d) s u :=
 fun q far=>(b q (fun k hk=>far k (List.mem_append_right _ hk))).trans (a q (fun k hk=>far k (List.mem_append_left _ hk)))

theorem spill_safe (n:Fin 5):∀range∈prior n 96,(addr n 32).toNat<range.1∨range.2≤(addr n 32).toNat:=by
 have cert:∀j:Fin 5,(prior j 96).all (fun (rng:Nat×Nat)=>decide ((addr j 32).toNat<rng.1∨rng.2≤(addr j 32).toNat))=true:=by decide +kernel
 intro r hr
 exact of_decide_eq_true (List.all_eq_true.mp (cert n) r hr)
#print axioms hash_frame
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeHash
end
