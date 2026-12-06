import ShrincsGolfCandidate.Caps2833.Verify.Code
import ShrincsGolfCandidate.F5_2871.Machine.CommonHelpers
import ShrincsGolfCandidate.Caps2833.WireLimb
import ShrincsGolfCandidate.Caps2833.Verify.ForestOuterFrame
import ShrincsGolfCandidate.Caps2833.WireLowTight15
import ShrincsGolfCandidate.Caps2833.WireRouteRow10
import ShrincsGolfCandidate.Caps2833.WirePackStartNodes
import ShrincsGolfCandidate.Caps2833.WirePass
import ShrincsGolfCandidate.Caps2833.WireAppend
import ShrincsGolfCandidate.Caps2833.WireReadFinish

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WireDivide.Quot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Machine.CommonSub
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192

private def addressWords : List (BitVec 32) := [0x014607b3#32]
private theorem addressCode : CodeAt verifyImage 0x246c#64 addressWords := Verify.Code.codeAt 1307 addressWords (by decide) (by decide +kernel)
shrincs_block addressBlock := symRun {} addressWords 0x246c#64 1

private def loadWords : List (BitVec 32) := [0x0007eb03#32]
private theorem loadCode : CodeAt verifyImage 0x2470#64 loadWords := Verify.Code.codeAt 1308 loadWords (by decide) (by decide +kernel)

private def divideWords : List (BitVec 32) := [0x02051513#32, 0x01656533#32, 0x03055b33#32]
private theorem divideCode : CodeAt verifyImage 0x2474#64 divideWords := Verify.Code.codeAt 1309 divideWords (by decide) (by decide +kernel)
shrincs_block divideBlock := symRun {} divideWords 0x2474#64 3

private def storeWords : List (BitVec 32) := [0x0167a023#32]
private theorem storeCode : CodeAt verifyImage 0x2480#64 storeWords := Verify.Code.codeAt 1312 storeWords (by decide) (by decide +kernel)

private def advanceWords : List (BitVec 32) := [0x030b07b3#32, 0xffca0a13#32, 0x40f50533#32, 0xfc0a1ee3#32]
private theorem advanceCode : CodeAt verifyImage 0x2484#64 advanceWords := Verify.Code.codeAt 1313 advanceWords (by decide) (by decide +kernel)
shrincs_block advanceBlock := symRun {} advanceWords 0x2484#64 4

private theorem read (s : MachineState) (p : s.pc=0x2470#64) (ok : accessValid (s.getReg .x15) 4=true) :
    Steps verifyImage s 1 1 ((s.setReg .x22 ((s.getWord32 (s.getReg .x15)).zeroExtend 64)).setPC 0x2474#64) := by
  have hf : fetch verifyImage s=some (.base (.LWU .x22 .x15 0)) := CodeAt.fetch_at loadCode 0 0x0007eb03#32 rfl s p
  apply Steps.step hf _ (Steps.refl _)
  simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,signExtend12,p,ok]

private theorem write (s : MachineState) (p : s.pc=0x2480#64) (ok : accessValid (s.getReg .x15) 4=true) :
    Steps verifyImage s 1 1 ((s.setWord32 (s.getReg .x15) ((s.getReg .x22).truncate 32)).setPC 0x2484#64) := by
  have hf : fetch verifyImage s=some (.base (.SW .x15 .x22 0)) := CodeAt.fetch_at storeCode 0 0x0167a023#32 rfl s p
  apply Steps.step hf _ (Steps.refl _)
  simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,signExtend12,p,ok]

def changing : List Reg := [.x15,.x20,.x10,.x22]

theorem step (s : MachineState) (hp : s.pc=0x246c#64) (ok : accessValid (s.getReg .x12+s.getReg .x20) 4=true) :
    let a:=s.getReg .x12+s.getReg .x20
    let next:=s.getReg .x20-4
    let v:=(s.getReg .x10 <<< 32) ||| (s.getWord32 a).zeroExtend 64
    let d:=s.getReg .x16
    let q:=rv64_divu v d
    ∃ t,Steps verifyImage s 10 16 t ∧ t.pc=(if next=0 then 0x2494#64 else 0x246c#64) ∧
      t.getReg .x20=next ∧ t.getReg .x10=v-q*d ∧ RegsPreserved changing s t ∧
      ∀ a',t.getMem a'=(s.setWord32 a (q.truncate 32)).getMem a' := by
  intro a next v d q
  let u:=addressBlock.res.toState s
  let z:=(u.setReg .x22 ((u.getWord32 (u.getReg .x15)).zeroExtend 64)).setPC 0x2474#64
  let w:=divideBlock.res.toState z
  let x:=(w.setWord32 (w.getReg .x15) ((w.getReg .x22).truncate 32)).setPC 0x2484#64
  let t:=advanceBlock.res.toState x
  have ad : Steps verifyImage s 1 1 u := symRun_sound addressBlock addressCode s hp (by trivial)
  have ld : Steps verifyImage u 1 1 z := read u rfl ok
  have dv : Steps verifyImage z 3 6 w := symRun_sound divideBlock divideCode z rfl (by trivial)
  have sw : Steps verifyImage w 1 1 x := write w rfl ok
  have up : Steps verifyImage x 4 7 t := symRun_sound advanceBlock advanceCode x rfl (by trivial)
  have sub : s.getReg .x20+0xfffffffffffffffc#64=next := by unfold next;rw [BitVec.sub_eq_add_neg];rfl
  refine ⟨t,(((ad.trans ld).trans dv).trans sw).trans up,?_,sub,rfl,?_,fun _=>rfl⟩
  · have xcount : x.getReg .x20=s.getReg .x20 := rfl
    have pc_result (init : MachineState) : (advanceBlock.res.toState init).pc=
      (if (init.getReg .x20+0xfffffffffffffffc#64 != 0#64)=true then 0x246c#64 else 0x2494#64) := by
      by_cases zero : init.getReg .x20+0xfffffffffffffffc#64=0#64
      · simp [Result.toState_pc,advanceBlock.res,E.eval,CmpOp.eval,BinOp.eval,zero]
      · simp [Result.toState_pc,advanceBlock.res,E.eval,CmpOp.eval,BinOp.eval,zero,bne]
    rw [pc_result,xcount,sub]
    by_cases h : next=0 <;> simp [h,bne]
  · intro j hj
    cases j <;> first | exact (hj (by decide)).elim | rfl
#print axioms step
end ShrincsGolfCandidate.Caps2833.WireDivide.Quot
end

section
namespace F5Caps2833.Wire.RV
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.Caps2833
open Verify.Parameters
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
def magic : Nat := 0xe881b4dbb4d0cebd
theorem physical_magic {s : MachineState} (ro : constantsAt verifyImage s) :
    s.getMem 0xffc688#64=BitVec.ofNat 64 magic := by
  have equal : Verify.Initial.ReadOnly s := by
    intro i hi
    have H : i<verifyData.length := by simpa only [verifyData_length] using hi
    have T := ro i H
    change s.getByte (.ofNat 64 (dataBase verifyImage)+BitVec.ofNat 64 i)=verifyData.getD i 0 at T
    rw [verify_dataBase] at T
    exact T
  have h := get64 (s:=s) equal 425288 (by decide) (by decide)
  have e : rom 425288 64 = magic := by decide +kernel
  apply BitVec.eq_of_toNat_eq
  exact h.trans e
#print axioms physical_magic
end F5Caps2833.Wire.RV
end

section
namespace ShrincsGolfCandidate.Caps2833.WireSaltStart
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV WireFill
set_option autoImplicit false
set_option maxHeartbeats 130000
set_option maxRecDepth 8192

def divStart (s : MachineState) := setupState (restartState s)
theorem div_start_run (s : MachineState) (p : s.pc=0x1e48#64) (n : s.getReg .x5=18) :
    Steps verifyImage s 8 8 (divStart s) := by
  have st:=restart_steps s p
  have pc : (restartState s).pc=0x1e50#64 := by
    change (if (s.getReg .x5==0#64) then 0x1ec8#64 else 0x1e50#64)=_
    rw [n];rfl
  exact st.trans (setup_closed _ pc)

theorem div_start_regs (s : MachineState) (n : s.getReg .x5=18) :
    (divStart s).pc=0x1e68 ∧ (divStart s).getReg .x11=0 ∧ (divStart s).getReg .x12=72 ∧
    (divStart s).getReg .x13=s.getMem 0xffc688#64 ∧ (divStart s).getReg .x14=s.getReg .x2-4 ∧
    (divStart s).getReg .x15=0xffffffffffff7311#64 ∧
    RegsPreserved [.x11,.x12,.x13,.x14,.x15] s (divStart s) ∧ (∀ a,(divStart s).getMem a=s.getMem a) := by
  refine ⟨rfl,rfl,?_,rfl,?_,rfl,?_,fun _=>rfl⟩
  · change (s.getReg .x5 <<< 2)=72#64;rw [n];rfl
  · change s.getReg .x2+0xfffffffffffffffc#64=_;bv_omega
  · intro r hr;cases r <;> first | exact (hr (by decide)).elim | rfl

theorem safe_magic {s u : MachineState} {b : Nat} (bound : b<0xf00000) (ro : constantsAt verifyImage s)
    (frame : MemEqOutside [(b,b+80)] s u) : u.getMem 0xffc688#64=BitVec.ofNat 64 magic := by
  rw [frame];exact physical_magic ro
  intro q h;rcases List.mem_singleton.mp h with rfl;right;change b+80≤0xffc688;omega

theorem header_untouched {s u : MachineState} {b : Nat} (al : b%8=0) (bound : b<0xf00000)
    (frame : MemEqOutside [(b,b+72)] s u) : u.getWord32 (.ofNat 64 (b+4*19))=s.getWord32 (.ofNat 64 (b+4*19)) := by
  unfold MachineState.getWord32
  rw [frame]
  intro q h;rcases List.mem_singleton.mp h with rfl;right
  rw [alignToDword_toNat,scratchWord b 19 bound (by decide)];simp only;omega
end ShrincsGolfCandidate.Caps2833.WireSaltStart
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePass
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV F5Caps2833.Wire.Pass WireSaltStart
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
set_option exponentiation.threshold 24000

theorem fold_salt (r : Raw) : fold (fun i=>saltGroup r/B^i%B) 18 0=saltCarry r := by
  rw [zero_fold,slice_value]
  have cap : saltGroup r<B^18 := lt_trans (Nat.mod_lt _ (Nat.two_pow_pos 545)) (by decide)
  rw [Nat.mod_eq_of_lt cap];rfl

theorem full_pass (b : Nat) (al : b%8=0) (lo : 0x3000≤b) (bound : b<0xf00000) (r : Raw) (s : MachineState)
    (pc : s.pc=0x1e48#64) (n : s.getReg .x5=18) (sp : s.getReg .x2=.ofNat 64 b)
    (m : s.getMem 0xffc688#64=.ofNat 64 PacketModel.magic) (head : s.getWord32 (.ofNat 64 (b+4*19))=18)
    (digits : ∀ i<18,(s.getWord32 (addr b i)).toNat=saltGroup r/B^i%B) :
    ∃ t,Steps verifyImage s 206 314 t ∧ t.pc=0x1e94#64 ∧ (t.getReg .x11).toNat=saltCarry r ∧
      RegsPreserved [.x11,.x12,.x13,.x14,.x15,.x16,.x17] s t ∧ MemEqOutside [(b,b+80)] s t ∧
      t.getWord32 (.ofNat 64 (b+4*19))=18 := by
  let u:=divStart s
  have st:=div_start_run s pc n
  obtain ⟨up,zero,count,mag,ptr,neg,rr,mm⟩:=div_start_regs s n
  have oldptr : u.getReg .x14=.ofNat 64 (b-4) := by rw [ptr,sp];bv_omega
  obtain ⟨t,run,tp,carry,regs,fr⟩:=pass b al (by omega) bound (fun i=>saltGroup r/B^i%B) 18 (by decide) u 0
    (by decide) up zero count (mag.trans m) oldptr neg (by intro i hi;rw [getWord32_congr _ _ mm,digits _ hi])
  refine ⟨t,st.trans run,tp,carry.trans (fold_salt r),?_,?_,?_⟩
  · intro j jj
    exact (regs j (by cases j <;> first | decide | exact (jj (by decide)).elim)).trans (rr j (by cases j <;> first | decide | exact (jj (by decide)).elim))
  · intro a ha
    rw [fr,mm]
    intro q hq;rcases List.mem_singleton.mp hq with rfl
    have H:=ha (b,b+80) (by simp);simp only at *;omega
  · rw [header_untouched al bound fr,getWord32_congr _ _ mm,head]
end ShrincsGolfCandidate.Caps2833.WirePass
end

section
namespace ShrincsGolfCandidate.Caps2833.WireSaltEnd
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV WireFill WireSaltStart WireTrim
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 8192

theorem read_body : BodySpec := by
  intro s raw pc stack ro wire
  let b:=(s.getReg .x2).toNat-80
  have ⟨al,lo,hi,even⟩:=stack
  obtain ⟨spcal,alg,blo,room⟩:=sp_math _ al lo hi
  obtain ⟨u,n,su,nub,inv,a10,sur,suf⟩:=full_fill s raw pc stack wire
  obtain ⟨up,usp,_,_,_,_,_,_,_,h18,digits,uraw,sz⟩:=inv
  have magic := safe_magic room ro suf
  obtain ⟨v,uv,vp,carry,uvr,uvf,vhead⟩:=WirePass.full_pass b alg blo room raw u up (sz rfl) usp magic h18 digits
  have vsp: v.getReg .x2=.ofNat 64 b := (uvr _ (by decide)).trans usp
  have vi:=trim_enter b alg room v vp vsp vhead
  let z:=entered v
  obtain ⟨zp,idx,base,neg,zr,zm⟩:=entered_facts v
  have zsp:z.getReg .x2=.ofNat 64 b := (zr _ (by decide)).trans vsp
  obtain ⟨t,k,zt,kt,tp,tr,tf⟩:=real_trim b alg room (by unfold b;omega) z zp idx zsp (base.trans vsp) neg
  have postframe : MemEqOutside [(b,b+80)] s t := ((suf.trans uvf).trans (fun a _=>zm a)).trans tf
  have times := ((su.trans uv).trans vi).trans zt
  refine ⟨t,n+206+5+k,n+314+5+k,times,by omega,by omega,tp,?_,?_,raw_of_scratch blo wire postframe,?_,?_,?_⟩
  · exact (tr _ (by decide)).trans ((zr _ (by decide)).trans ((uvr _ (by decide)).trans a10))
  · rw [tr _ (by decide),zr _ (by decide)];exact carry
  · rw [tr _ (by decide),zsp,←spcal];bv_omega
  · intro j hj
    exact (tr j (by cases j <;> first | decide | exact (hj (by decide)).elim)).trans
      ((zr j (by cases j <;> first | decide | exact (hj (by decide)).elim)).trans
        ((uvr j (by cases j <;> first | decide | exact (hj (by decide)).elim)).trans (sur j hj)))
  · have endb : b+80=(s.getReg .x2).toNat := by unfold b;omega
    simpa only [endb] using postframe

theorem read_salt_spec : ReadSaltSpec := read_salt_of_body read_body
#print axioms read_salt_spec
end ShrincsGolfCandidate.Caps2833.WireSaltEnd
end
