import ShrincsGolfCandidate.Caps2833.WireBucketPass
import ShrincsGolfCandidate.Caps2833.WirePackStartNodes
import ShrincsGolfCandidate.Caps2833.WireHighSecond
import ShrincsGolfCandidate.Caps2833.WireLowRow
import ShrincsGolfCandidate.Caps2833.WireDigitStep
import ShrincsGolfCandidate.Caps2833.WireBucketLane
import ShrincsGolfCandidate.Caps2833.WireQuotLane
import ShrincsGolfCandidate.Caps2833.WirePackGroupsInvoke

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WireHigh.SecondBit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV F5Caps2833.Wire.Radix
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
private def readStackWords : List (BitVec 32) := [0x2013783]
private theorem readStackCode : CodeAt verifyImage 0x224c#64 readStackWords := Verify.Code.codeAt 1171 _ (by decide) (by decide +kernel)
private def positionWords : List (BitVec 32) := [0x19787b3,0x1f078793,0x67d39b,0x339393]
private theorem positionCode : CodeAt verifyImage 0x2250#64 positionWords := Verify.Code.codeAt 1172 _ (by decide) (by decide +kernel)
shrincs_block positionSym := symRun {} positionWords 0x2250 4

theorem stack (s : MachineState) (pc : s.pc=0x224c#64) (valid : accessValid (s.getReg .x2+32) 8=true)
    (value : s.getMem (s.getReg .x2+32)=19264) :
    ∃ t,Steps verifyImage s 1 1 t ∧ t.pc=0x2250#64 ∧ t.getReg .x15=19264 ∧ RegsPreserved [.x15] s t ∧ ∀ a,t.getMem a=s.getMem a := by
  let t:=(s.setReg .x15 (s.getMem (s.getReg .x2+32))).setPC 0x2250
  have f : fetch verifyImage s=some (.base (.LD .x15 .x2 32)) := (readStackCode.fetch s pc).trans rfl
  have one : Steps verifyImage s 1 1 t := (Steps.step f (ld s _ _ _ _ _ rfl (congrArg (·+4#64) pc) valid) (Steps.refl _)).of_eq rfl (by decide)
  refine ⟨_,one,rfl,value,?_,fun a=>rfl⟩
  intro j hj;cases j <;> first | exact (hj (by decide)).elim | rfl

theorem address (s : MachineState) (i : Fin 136) (pc : s.pc=0x2250#64) (word : s.getReg .x15=19264)
    (ix : s.getReg .x25=BitVec.ofNat 64 i.val) :
    ∃ t,Steps verifyImage s 4 4 t ∧ t.pc=0x2260#64 ∧ t.getReg .x15=BitVec.ofNat 64 (extraPos i) ∧
       t.getReg .x7=BitVec.ofNat 64 (8*(extraPos i/64)) ∧ RegsPreserved [.x7,.x15] s t ∧ ∀ a,t.getMem a=s.getMem a := by
  refine ⟨_,symRun_sound positionSym positionCode s pc (by trivial),rfl,?_,?_,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
  · change s.getReg .x15+s.getReg .x25+496#64=_
    rw [word,ix]; exact offset_second i
  · simp only [Result.toState_getReg,positionSym.res,RegFile.get,E.eval,BinOp.eval,word,ix]
    change (wordResult .srl ((19264#64+BitVec.ofNat 64 i.val+496#64).truncate 32) 6#32).signExtend 64 <<< 3=_
    rw [offset_second,word_offset]
#print axioms stack
#print axioms address
end ShrincsGolfCandidate.Caps2833.WireHigh.SecondBit
end

section
namespace ShrincsGolfCandidate.Caps2833.WireHigh.SecondBit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV F5Caps2833.Wire.Radix
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
private def readRawWords : List (BitVec 32) := [0x503b383]
private theorem readRawCode : CodeAt verifyImage 0x2260#64 readRawWords := Verify.Code.codeAt 1176 _ (by decide) (by decide +kernel)
private def mergedWords : List (BitVec 32) := [0x151513,0x3e7f793,0xf3d7b3,0x17f793,0xa7e533,0xe59ff06f]
private theorem mergedCode : CodeAt verifyImage 0x2264#64 mergedWords := Verify.Code.codeAt 1177 _ (by decide) (by decide +kernel)
shrincs_block mergedSym := symRun {} mergedWords 0x2264 6

theorem load (s : MachineState) (i : Fin 136) (pc : s.pc=0x2260#64)
    (ix : s.getReg .x7=BitVec.ofNat 64 (8*(extraPos i/64))) :
    ∃ t,Steps verifyImage s 1 1 t ∧ t.pc=0x2264#64 ∧ t.getReg .x7=s.getMem (80#64+BitVec.ofNat 64 (8*(extraPos i/64))) ∧
        RegsPreserved [.x7] s t ∧ ∀ a,t.getMem a=s.getMem a := by
  let t:=(s.setReg .x7 (s.getMem (s.getReg .x7+80))).setPC 0x2264
  have f : fetch verifyImage s=some (.base (.LD .x7 .x7 80)) := (readRawCode.fetch s pc).trans rfl
  have valid : accessValid (s.getReg .x7+80) 8=true := by
    rw [ix]
    have cap : extraPos i/64<354 := by unfold extraPos;have :=i.isLt;omega
    have eq : BitVec.ofNat 64 (8*(extraPos i/64))+80#64=BitVec.ofNat 64 (8*(extraPos i/64)+80) := (BitVec.ofNat_add _ 80).symm
    change accessValid (BitVec.ofNat 64 (8*(extraPos i/64))+80#64) 8=true
    rw [eq];simp [accessValid,rangeValid,MEMORY_BYTES,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 8*(extraPos i/64)+80<18446744073709551616)];omega
  have one : Steps verifyImage s 1 1 t := (Steps.step f (ld s _ _ _ _ _ rfl (congrArg (·+4#64) pc) valid) (Steps.refl _)).of_eq rfl (by decide)
  refine ⟨_,one,rfl,?_,?_,fun _=>rfl⟩
  · change s.getMem (s.getReg .x7+80)=_;rw [ix,BitVec.add_comm];rfl
  · intro j hj;cases j <;> first | exact (hj (by decide)).elim | rfl

theorem merge (s : MachineState) (i : Fin 136) (even : i.val%2=0) (raw : Raw) (hi : Nat) (room : hi<36079)
    (pc : s.pc=0x2264#64) (bytes : wireAt s raw) (word : s.getReg .x7=s.getMem (80#64+BitVec.ofNat 64 (8*(extraPos i/64))))
    (atPos : s.getReg .x15=BitVec.ofNat 64 (extraPos i)) (high : s.getReg .x10=BitVec.ofNat 64 hi) :
    ∃ t,Steps verifyImage s 6 6 t ∧ t.pc=0x20d0#64 ∧ t.getReg .x10=BitVec.ofNat 64 (digit (fun _=>2) (readPlane raw 3) i.val+2*hi) ∧
        RegsPreserved [.x15,.x10] s t ∧ ∀ a,t.getMem a=s.getMem a := by
  refine ⟨_,symRun_sound mergedSym mergedCode s pc (by trivial),rfl,?_,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
  simp only [Result.toState_getReg,mergedSym.res,RegFile.get,E.eval,BinOp.eval,word,atPos,high]
  change ((s.getMem _ >>> ((BitVec.ofNat 64 (extraPos i) &&& 0x3e#64).toNat%64) &&& 1#64) ||| (BitVec.ofNat 64 hi <<< 1))=_
  rw [even_shift i even,Nat.mod_mod]
  exact more_bit bytes i hi room
#print axioms load
#print axioms merge
end ShrincsGolfCandidate.Caps2833.WireHigh.SecondBit
end

section
namespace ShrincsGolfCandidate.Caps2833.WireHigh
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV F5Caps2833.Wire.Radix
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

theorem first_extra (s : MachineState) (raw : Raw) (i : Fin 136) 
    (hi : Nat) (room : hi<36079) (pc : s.pc=0x21b4#64) (bytes : wireAt s raw)
    (valid : accessValid (s.getReg .x2+32) 8=true) (offset : s.getMem (s.getReg .x2+32)=19264)
    (idx : s.getReg .x25=BitVec.ofNat 64 (i.val+1)) (high : s.getReg .x28=BitVec.ofNat 64 hi) :
    ∃ t,Steps verifyImage s 10 10 t ∧ t.pc=0x21dc#64 ∧
        t.getReg .x28=BitVec.ofNat 64 (digit (fun _=>2) (readPlane raw 3) i.val+2*hi) ∧
        RegsPreserved [.x7,.x15,.x28] s t ∧ ∀ a,t.getMem a=s.getMem a := by
  obtain ⟨u,su,pu,off,ur,um⟩:=FirstBit.stack s pc valid offset
  obtain ⟨x,ux,px,xp,xa,xr,xm⟩:=FirstBit.address u i pu off ((ur _ (by decide)).trans idx)
  obtain ⟨y,xy,py,word,yr,ym⟩:=FirstBit.load x i px xa
  have memory (a) : y.getMem a=s.getMem a := (ym a).trans ((xm a).trans (um a))
  have rawY : wireAt y raw := raw_of_scratch (b:=0x3000) (by decide) bytes (fun a _=>memory a)
  obtain ⟨t,yt,ep,result,tr,tm⟩:=FirstBit.merge y i  raw hi room py rawY (word.trans (ym _).symm)
    ((yr _ (by decide)).trans xp) ((yr _ (by decide)).trans ((xr _ (by decide)).trans ((ur _ (by decide)).trans high)))
  refine ⟨t,((su.trans ux).trans xy).trans yt,ep,result,?_,fun a=>(tm a).trans (memory a)⟩
  intro r hr
  have S (h : r∈[Reg.x15]) := hr (by rcases List.mem_singleton.mp h with e;subst r;decide)
  have X (h : r∈[Reg.x7,.x15]) := hr (by rcases List.mem_cons.mp h with e|z;subst r;decide;rcases List.mem_singleton.mp z with e;subst r;decide)
  have Y (h : r∈[Reg.x7]) := hr (by rcases List.mem_singleton.mp h with e;subst r;decide)
  have T (h : r∈[Reg.x15,.x28]) := hr (by rcases List.mem_cons.mp h with e|z;subst r;decide;rcases List.mem_singleton.mp z with e;subst r;decide)
  exact (tr r T).trans ((yr r Y).trans ((xr r X).trans (ur r S)))
#print axioms first_extra

theorem second_extra (s : MachineState) (raw : Raw) (i : Fin 136) (even : i.val%2=0)
    (hi : Nat) (room : hi<36079) (pc : s.pc=0x224c#64) (bytes : wireAt s raw)
    (valid : accessValid (s.getReg .x2+32) 8=true) (offset : s.getMem (s.getReg .x2+32)=19264)
    (idx : s.getReg .x25=BitVec.ofNat 64 i.val) (high : s.getReg .x10=BitVec.ofNat 64 hi) :
    ∃ t,Steps verifyImage s 12 12 t ∧ t.pc=0x20d0#64 ∧
        t.getReg .x10=BitVec.ofNat 64 (digit (fun _=>2) (readPlane raw 3) i.val+2*hi) ∧
        RegsPreserved [.x7,.x15,.x10] s t ∧ ∀ a,t.getMem a=s.getMem a := by
  obtain ⟨u,su,pu,off,ur,um⟩:=SecondBit.stack s pc valid offset
  obtain ⟨x,ux,px,xp,xa,xr,xm⟩:=SecondBit.address u i pu off ((ur _ (by decide)).trans idx)
  obtain ⟨y,xy,py,word,yr,ym⟩:=SecondBit.load x i px xa
  have memory (a) : y.getMem a=s.getMem a := (ym a).trans ((xm a).trans (um a))
  have rawY : wireAt y raw := raw_of_scratch (b:=0x3000) (by decide) bytes (fun a _=>memory a)
  obtain ⟨t,yt,ep,result,tr,tm⟩:=SecondBit.merge y i even raw hi room py rawY (word.trans (ym _).symm)
    ((yr _ (by decide)).trans xp) ((yr _ (by decide)).trans ((xr _ (by decide)).trans ((ur _ (by decide)).trans high)))
  refine ⟨t,((su.trans ux).trans xy).trans yt,ep,result,?_,fun a=>(tm a).trans (memory a)⟩
  intro r hr
  have S (h : r∈[Reg.x15]) := hr (by rcases List.mem_singleton.mp h with e;subst r;decide)
  have X (h : r∈[Reg.x7,.x15]) := hr (by rcases List.mem_cons.mp h with e|z;subst r;decide;rcases List.mem_singleton.mp z with e;subst r;decide)
  have Y (h : r∈[Reg.x7]) := hr (by rcases List.mem_singleton.mp h with e;subst r;decide)
  have T (h : r∈[Reg.x15,.x10]) := hr (by rcases List.mem_cons.mp h with e|z;subst r;decide;rcases List.mem_singleton.mp z with e;subst r;decide)
  exact (tr r T).trans ((yr r Y).trans ((xr r X).trans (ur r S)))
#print axioms second_extra
end ShrincsGolfCandidate.Caps2833.WireHigh
end

section
namespace ShrincsGolfCandidate.Caps2833.WireHigh
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WireLow
open F5Caps2833.Wire F5Caps2833.Wire.RV F5Caps2833.Wire.Radix
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
def highWord (r : Bool) (raw : Raw) (i : Fin 172) := (assemble r (readPlane raw)).nodes i/nodeBase

theorem digits_bound (r : Bool) (raw : Raw) (i : Fin 172) : getHigh r (readPlane raw) (i.val+1)<radix := by
  let g : Fin 5:=⟨(i.val+1)/36,by have :=i.isLt;omega⟩
  let j:=(i.val+1)%36
  have E : 36*g.val+j=i.val+1 := by dsimp [g,j];omega
  have J : j<(if g.val=4 then 29 else 36) := by dsimp [g,j];have:=i.isLt;split <;> omega
  rw [←E,global_digit r raw g j J]
  exact digit_lt _ _ _ (by decide)

theorem word_bound (r : Bool) (raw : Raw) (i : Fin 172) : highWord r raw i<2^32 := by
  unfold highWord;rw [node_high]
  have h:=digits_bound r raw i
  have b:=digit_lt (fun _=>2) (readPlane raw 3) i.val (by decide)
  change getHigh r (readPlane raw) (i.val+1)<36079 at h
  split <;> omega

theorem address_facts (i : Fin 172) :
    let a:=BitVec.ofNat 64 (WireLow.base i+16)
    alignToDword a=a ∧ byteOffset a=0 ∧ a.toNat=WireLow.base i+16 := by
  fin_cases i <;> decide +kernel

theorem stored {s t : MachineState} (i : Fin 172) (v n : Nat) (hv : n=v/nodeBase) (bound : n<2^32)
    (memory : ∀ a,t.getMem a=(s.setWord32 (.ofNat 64 (WireLow.base i+16)) ((BitVec.ofNat 64 n).truncate 32)).getMem a) :
    topAt t i v ∧ MemEqOutside [(WireLow.base i,WireLow.base i+24)] s t := by
  let a:=BitVec.ofNat 64 (WireLow.base i+16)
  obtain ⟨align,off,ad⟩:=address_facts i
  change alignToDword a=a at align
  change byteOffset a=0 at off
  change a.toNat=WireLow.base i+16 at ad
  have written : t.getWord32 a=(BitVec.ofNat 64 n).truncate 32 :=
    (getWord32_congr _ _ memory _).trans (read_after_store32 _ _ _)
  constructor
  · have eq:=congrArg BitVec.toNat written
    unfold MachineState.getWord32 at eq
    rw [align,off] at eq
    change ((t.getMem a).truncate 32).toNat=(BitVec.ofNat 64 n).toNat%2^32 at eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n<2^64),Nat.mod_eq_of_lt bound] at eq
    change (t.getMem a).toNat%2^32=v/nodeBase
    exact eq.trans hv
  · intro p outside
    rw [memory];unfold MachineState.setWord32
    apply MachineState.getMem_setMem_ne
    intro eq
    change p=alignToDword a at eq
    rw [align] at eq
    have H:=outside (WireLow.base i,WireLow.base i+24) (by simp)
    rw [eq,ad] at H
    simp only at H;omega
#print axioms stored
#print axioms word_bound
end ShrincsGolfCandidate.Caps2833.WireHigh
end

section
namespace ShrincsGolfCandidate.Caps2833.WireHighSalt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WireSaltEnd
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
private def words2 : List (BitVec 32) := [0x0005b783,0x01813383,0x04f3e863]
private theorem xc : CodeAt verifyImage 0x2234#64 words2 := Verify.Code.codeAt 1165 _ (by decide) (by decide +kernel)

theorem cmp (s : MachineState) (p : s.pc=0x2234#64) (dest : s.getReg .x11=0x1c1068#64)
    (legal : accessValid (s.getReg .x2+24) 8=true) (cap : s.getMem (s.getReg .x2+24)=0x19ddffffffffffff#64)
    (small : (s.getMem 0x1c1068#64).toNat<1863927295777964032) :
    ∃ t,Steps verifyImage s 3 3 t ∧ t.pc=0x2240#64 ∧ RegsPreserved [.x7,.x15] s t ∧ ∀ a,t.getMem a=s.getMem a := by
  let u:=(s.setReg .x15 (s.getMem (s.getReg .x11+0))).setPC 0x2238
  let v:=(u.setReg .x7 (u.getMem (u.getReg .x2+24))).setPC 0x223c
  have f : fetch verifyImage s=some (.base (.LD .x15 .x11 0)) := (xc.fetch s p).trans rfl
  have ok : accessValid (s.getReg .x11+0) 8=true := by rw [dest];decide
  have a : Steps verifyImage s 1 1 u := (Steps.step f (WireHigh.ld s _ _ _ _ 0x2238 rfl (congrArg (·+4#64) p) ok) (Steps.refl _)).of_eq rfl (by decide)
  have f1 : fetch verifyImage u=some (.base (.LD .x7 .x2 24)) := (CodeAt.fetch_at xc 1 _ rfl u rfl).trans rfl
  have b : Steps verifyImage u 1 1 v := (Steps.step f1 (WireHigh.ld u _ _ _ _ 0x223c rfl rfl legal) (Steps.refl _)).of_eq rfl (by decide)
  have f2 : fetch verifyImage v=some (.base (.BLTU .x7 .x15 80)) := (CodeAt.fetch_at xc 2 _ rfl v rfl).trans rfl
  have no : BitVec.ult (v.getReg .x7) (v.getReg .x15)=false := by
    change BitVec.ult (s.getMem (s.getReg .x2+24)) (s.getMem (s.getReg .x11+0))=false
    rw [cap,dest];change decide (1863927295777964031<(s.getMem 0x1c1068#64).toNat)=false
    exact decide_eq_false (by omega)
  have c : Steps verifyImage v 1 1 (v.setPC 0x2240) := (Steps.step f2
    (by rw [classify_sound (show classify (.base (.BLTU .x7 .x15 80))=some (.branch .ltu .x7 .x15 80) from rfl)]
        simp only [Micro.exec,CmpOp.eval,no,Bool.false_eq_true,if_false];rfl)
    (Steps.refl _)).of_eq rfl (by decide)
  refine ⟨_,(a.trans b).trans c,rfl,?_,fun _=>rfl⟩
  intro j hj;cases j <;> first | exact (hj (by decide)).elim | rfl

theorem salt (s : MachineState) (r : Raw) (p : s.pc=0x21f4#64) (dest : s.getReg .x11=0x1c1068)
    (bytes : s.getReg .x14=0xb60) (mask : s.getReg .x17=0xffffffffffff) (wire : wireAt s r)
    (carry : (s.getReg .x28).toNat=saltCarry r) (legal : accessValid (s.getReg .x2+24) 8=true)
    (safe : (s.getReg .x2+24#64).toNat≥0x1c1078) (limit : s.getMem (s.getReg .x2+24)=0x19ddffffffffffff#64) :
    ∃ (t : MachineState) (c : Nat), Steps verifyImage s c c t ∧ c≤19 ∧ t.pc=0x2240#64 ∧
        RegsPreserved [.x7,.x9,.x15,.x28] s t ∧ MemEqOutside [(0x1c1060,0x1c1078)] s t := by
  have a:=run s p dest bytes mask
  have regs:=clean_regs s dest bytes mask
  have fr:=clean_frame s
  have whereNow:=branch s
  by_cases z : rawHigh (s.getReg .x28)=0
  · rw [if_pos z] at whereNow
    exact ⟨_,16,a,by decide,whereNow,regs,fr⟩
  · rw [if_neg z] at whereNow
    have sp : (out s).getReg .x2=s.getReg .x2 := regs _ (by decide)
    have cap : (out s).getMem ((out s).getReg .x2+24)=0x19ddffffffffffff#64 := by
      rw [sp,fr];exact limit
      intro q hq;rcases List.mem_singleton.mp hq with rfl;right;exact safe
    obtain ⟨u,st,ep,rr,mm⟩:=cmp (out s) whereNow ((regs _ (by decide)).trans dest) (by rw [sp];exact legal) cap (test_upper s r wire carry z)
    refine ⟨_,19,a.trans st,by decide,ep,?_,fun x hx=>(mm x).trans (fr x hx)⟩
    intro reg hr;exact (rr reg (by cases reg <;> first | decide | exact (hr (by decide)).elim)).trans (regs reg hr)
#print axioms salt
end ShrincsGolfCandidate.Caps2833.WireHighSalt
end

section
namespace ShrincsGolfCandidate.Caps2833.WireHigh
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WirePath
open F5Caps2833.Wire F5Caps2833.Wire.RV WireDecodeReads
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

def setupA : Block := ⟨0x20ac,[0x02400513,0x01d00c13,0x00400793,0x00f28463]⟩
def setupB : Block := ⟨0x20bc,[0x02400c13]⟩
def setupC : Block := ⟨0x20c0,[0x00000d93,0x02a28d33,0x00080093,0x0180006f]⟩
theorem ca : CodeAt verifyImage setupA.pc setupA.code := Verify.Code.codeAt 1067 _ (by decide) (by decide +kernel)
theorem cb : CodeAt verifyImage setupB.pc setupB.code := Verify.Code.codeAt 1071 _ (by decide) (by decide +kernel)
theorem cc : CodeAt verifyImage setupC.pc setupC.code := Verify.Code.codeAt 1072 _ (by decide) (by decide +kernel)
def setup (g : Nat) : List Block := if g=4 then [setupA,setupC] else [setupA,setupB,setupC]
def length (g : Nat) : Nat := if g=4 then 29 else 36
private def seed (g : Nat) : SymState := {SymState.init with regs:={RegFile.init with r5:=.c (.ofNat 64 g),r16:=.c (.ofNat 64 (count g))}}
private def runSetup (g : Nat) : Option Result := do
  let c ← walk {} 0x20e4 (setup g) (seed g)
  if c.guards.all WireRows.guardOK then some ⟨c.st,.c 0x20e4,.endOfCode,c.steps,c.cycles⟩ else none
private theorem prepare {g : Nat} {s : MachineState} {t : Result} (calcOk : runSetup g=some t) (pc : s.pc=0x20ac#64)
    (group : s.getReg .x5=.ofNat 64 g) (width : s.getReg .x16=.ofNat 64 (count g)) (empty : t.st.obl=[]) :
    Steps verifyImage s t.steps t.cycles (t.toState s) := by
  have eq : (seed g).toState s 0x20ac#64=s := by
    apply MachineState.ext' (a:=(seed g).toState s 0x20ac#64) (b:=s) ?_ rfl rfl pc.symm rfl rfl rfl rfl
    funext j;cases j <;> first | exact group.symm | exact width.symm | rfl
  unfold runSetup at calcOk
  cases h : walk {} 0x20e4 (setup g) (seed g) with
  | none => rw [h] at calcOk;cases calcOk
  | some z =>
    rw [h] at calcOk
    change (if z.guards.all WireRows.guardOK then some ⟨z.st,.c 0x20e4,.endOfCode,z.steps,z.cycles⟩ else none)=some t at calcOk
    by_cases ok : z.guards.all WireRows.guardOK=true
    · simp only [ok,if_true,Option.some.injEq] at calcOk;subst t
      have valid (blk : Block) (inPath : blk∈setup g) : CodeAt verifyImage blk.pc blk.code := by
        by_cases last : g=4 <;> simp [setup,last] at inPath
        · rcases inPath with rfl|rfl;exact ca;exact cc
        · rcases inPath with rfl|rfl|rfl;exact ca;exact cb;exact cc
      have initial : next 0x20e4 (setup g)=0x20ac#64 := by by_cases last : g=4 <;> simp [setup,last,next,setupA]
      change z.st.obl=[] at empty
      have run := (sound {} verifyImage s 0x20e4 _ _ _ h valid (by intro o ho;rw [empty] at ho;cases ho)
        (fun a ha=>WireRows.guard_sound (List.all_eq_true.mp ok a ha) s)).1
      rwa [initial,eq] at run
    · rw [if_neg ok] at calcOk;cases calcOk
def Enter (g : Nat) : Prop := ∀ s : MachineState,s.pc=0x20ac#64 → s.getReg .x5=.ofNat 64 g → s.getReg .x16=.ofNat 64 (count g) →
  ∃ (t : MachineState) (k c : Nat), Steps verifyImage s k c t ∧ k≤9 ∧ c≤12 ∧ t.pc=0x20e4#64 ∧
    t.getReg .x1=.ofNat 64 (count g) ∧ t.getReg .x24=.ofNat 64 (length g) ∧ t.getReg .x26=.ofNat 64 (36*g) ∧ t.getReg .x27=0 ∧
    RegsPreserved [.x1,.x10,.x15,.x24,.x26,.x27] s t ∧ ∀ a,t.getMem a=s.getMem a
shrincs_block setup0 := runSetup 0
private theorem enter0 : Enter 0 := by
  intro s pc group width
  have steps:=prepare setup0 pc group width rfl
  refine ⟨_,_,_,steps,by decide,by decide,rfl,rfl,rfl,rfl,rfl,?_,fun _=>rfl⟩
  intro j hj
  cases j <;> first | exact (hj (by decide)).elim | exact group.symm | exact width.symm | rfl
shrincs_block setup1 := runSetup 1
private theorem enter1 : Enter 1 := by
  intro s pc group width
  have steps:=prepare setup1 pc group width rfl
  refine ⟨_,_,_,steps,by decide,by decide,rfl,rfl,rfl,rfl,rfl,?_,fun _=>rfl⟩
  intro j hj
  cases j <;> first | exact (hj (by decide)).elim | exact group.symm | exact width.symm | rfl
shrincs_block setup2 := runSetup 2
private theorem enter2 : Enter 2 := by
  intro s pc group width
  have steps:=prepare setup2 pc group width rfl
  refine ⟨_,_,_,steps,by decide,by decide,rfl,rfl,rfl,rfl,rfl,?_,fun _=>rfl⟩
  intro j hj
  cases j <;> first | exact (hj (by decide)).elim | exact group.symm | exact width.symm | rfl
shrincs_block setup3 := runSetup 3
private theorem enter3 : Enter 3 := by
  intro s pc group width
  have steps:=prepare setup3 pc group width rfl
  refine ⟨_,_,_,steps,by decide,by decide,rfl,rfl,rfl,rfl,rfl,?_,fun _=>rfl⟩
  intro j hj
  cases j <;> first | exact (hj (by decide)).elim | exact group.symm | exact width.symm | rfl
shrincs_block setup4 := runSetup 4
private theorem enter4 : Enter 4 := by
  intro s pc group width
  have steps:=prepare setup4 pc group width rfl
  refine ⟨_,_,_,steps,by decide,by decide,rfl,rfl,rfl,rfl,rfl,?_,fun _=>rfl⟩
  intro j hj
  cases j <;> first | exact (hj (by decide)).elim | exact group.symm | exact width.symm | rfl
theorem enter (g : Fin 5) : Enter g := by
  fin_cases g <;> first | exact enter0 | exact enter1 | exact enter2 | exact enter3 | exact enter4
#print axioms enter
end ShrincsGolfCandidate.Caps2833.WireHigh
end

section
namespace ShrincsGolfCandidate.Caps2833.WireGroupSetup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV WireDecodeReads WireGroupFill
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

theorem load_group_full (raw : Raw) (g : Fin 5) (p : Nat) (al : p%8=0) (lo : 0x3000≤p) (hi : p+120<0xf00000)
    (s : MachineState) (pc : s.pc=0x1ffc#64) (stk : s.getReg .x2=BitVec.ofNat 64 p)
    (grp : s.getReg .x5=BitVec.ofNat 64 g.val) (start : s.getReg .x21=.ofNat 64 (bitOffset g 0))
    (r14 : s.getReg .x14=0xb60) (r29 : s.getReg .x29=354) (r30 : s.getReg .x30=65)
    (ones : s.getReg .x6=0xffffffffffffffff#64) (bytes : wireAt s raw) :
    ∃ (t : MachineState) (steps cost : Nat), Steps verifyImage s steps cost t ∧ cost≤30*count g+23 ∧
        t.pc=0x20e4#64 ∧ t.getReg .x1=.ofNat 64 (count g) ∧ t.getReg .x24=.ofNat 64 (WireHigh.length g) ∧
        t.getReg .x26=.ofNat 64 (36*g.val) ∧ t.getReg .x27=0 ∧ t.getReg .x16=.ofNat 64 (count g) ∧
        WireBank.BankAt t (p+40) (count g) (groupNat raw g) ∧ t.getWord32 (dest (p+40) 19)=.ofNat 32 (count g) ∧
        t.getMem (.ofNat 64 (p+16))=.ofNat 64 (bitOffset g 0) ∧
        RegsPreserved [.x1,.x10,.x15,.x16,.x21,.x24,.x25,.x26,.x27,.x28] s t ∧
        MemEqOutside (scratchArea p) s t := by
  obtain ⟨u,n,su,hn,up,uz,uw,uc,rsu,msu⟩:=enter g s pc grp
  have wu : wireAt u raw := by
    unfold wireAt at bytes ⊢
    rw [←bytes]
    apply BitVec.eq_of_getLsbD_eq;intro i roomI
    rw [readBuffer_getLsbD _ _ _ _ roomI,readBuffer_getLsbD _ _ _ _ roomI]
    unfold MachineState.getByte;rw [msu]
  have pre:=seeded raw g p al lo hi u up ((rsu _ (by decide)).trans stk) uz uw uc
    ((rsu _ (by decide)).trans start) ((rsu _ (by decide)).trans r14) ((rsu _ (by decide)).trans r29)
    ((rsu _ (by decide)).trans r30) ((rsu _ (by decide)).trans ones) wu
  obtain ⟨initRun,initInv,initRegs,initMem,mark⟩:=pre
  obtain ⟨v,m,rows,hm,inv,rr,fr⟩:=fill raw g (p+40) (by omega) (by omega) (by omega) _ initInv (count g) le_rfl
  obtain ⟨vp,sp,_,_,_,_,_,_,_,_,hd,bank,_,width⟩:=inv
  rw [if_pos rfl] at vp
  have vg : v.getReg .x5=BitVec.ofNat 64 g.val :=
    (rr _ (by decide)).trans ((initRegs _ (by decide)).trans ((rsu _ (by decide)).trans grp))
  obtain ⟨t,a,c,vt,_,hc,ep,ra,l,base,k,rt,mem⟩:=WireHigh.enter g v vp vg (width rfl)
  have read (z : Word) : t.getWord32 z=v.getWord32 z := getWord32_congr _ _ mem z
  have markV : v.getMem (.ofNat 64 (p+16))=(fillState u).getMem (.ofNat 64 (p+16)) := by
    apply fr;intro z hz;obtain rfl:=List.mem_singleton.mp hz;left
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega
  refine ⟨t,_,_,((su.trans initRun).trans rows).trans vt,by omega,ep,ra,l,base,k,(rt _ (by decide)).trans (width rfl),?_,(read _).trans hd,
    (mem _).trans (markV.trans mark),?_,?_⟩
  · intro j hj;exact (read _).trans (bank j hj)
  · intro reg hr
    have a1 : reg∉[Reg.x1,.x10,.x15,.x24,.x26,.x27] := by cases reg <;> first | decide | exact (hr (by decide)).elim
    have a2 : reg∉changing := by cases reg <;> first | decide | exact (hr (by decide)).elim
    have a3 : reg∉[Reg.x28] := by cases reg <;> first | decide | exact (hr (by decide)).elim
    have a4 : reg∉[Reg.x10,.x16,.x24] := by cases reg <;> first | decide | exact (hr (by decide)).elim
    exact (rt _ a1).trans ((rr _ a2).trans ((initRegs _ a3).trans (rsu _ a4)))
  · intro addr ha
    have far:=ha (p+16,p+120) (by simp [scratchArea])
    have mid : v.getMem addr=(fillState u).getMem addr := by
      apply fr;intro z hz;obtain rfl:=List.mem_singleton.mp hz;dsimp only at *;omega
    exact (mem addr).trans (mid.trans ((initMem addr ha).trans (msu addr)))
#print axioms load_group_full
end ShrincsGolfCandidate.Caps2833.WireGroupSetup
end

section
namespace ShrincsGolfCandidate.Caps2833.WireHigh
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
private def ws : List (BitVec 32) := [0x0000851b,0x001d8a93,0x08050a63]
private theorem cfg : CodeAt verifyImage 0x20e4#64 ws := Verify.Code.codeAt 1081 ws (by decide) (by decide +kernel)
shrincs_block pairEntry := symRun {} ws 0x20e4 3
private theorem small (k : Fin 20) :
  (((wordResult .add ((BitVec.ofNat 64 k.val).truncate 32) 0#32).signExtend 64)==0#64)=decide (k.val=0) := by
  fin_cases k <;> decide +kernel

theorem begin_pair (s : MachineState) (k : Fin 20) (j : Nat) (pc : s.pc=0x20e4#64)
    (cnt : s.getReg .x1=.ofNat 64 k.val) (pos : s.getReg .x27=.ofNat 64 j) :
    ∃ t,Steps verifyImage s 3 3 t ∧ t.pc=(if k.val=0 then 0x2180#64 else 0x20f0#64) ∧
        t.getReg .x21=.ofNat 64 (j+1) ∧ RegsPreserved [.x10,.x21] s t ∧ ∀ a,t.getMem a=s.getMem a := by
  let t:=pairEntry.res.toState s
  have st:=symRun_sound pairEntry cfg s pc (by trivial)
  refine ⟨t,st,?_,?_,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
  · simp only [t,Result.toState_pc,pairEntry.res,E.eval,BinOp.eval,CmpOp.eval,cnt]
    change (if (((wordResult .add ((BitVec.ofNat 64 k.val).truncate 32) 0#32).signExtend 64)==0#64) then 0x2180#64 else 0x20f0#64)=_
    rw [small];simp
  · change s.getReg .x27+1#64=_
    rw [pos];exact (BitVec.ofNat_add j 1).symm

private def zs : List (BitVec 32) := [0x00000093,0x00000e13,0x00c0006f]
private theorem zc : CodeAt verifyImage 0x2180#64 zs := Verify.Code.codeAt 1120 zs (by decide) (by decide +kernel)
shrincs_block zeroPair := symRun {} zs 0x2180 3
theorem empty_pair (s : MachineState) (pc : s.pc=0x2180#64) :
    ∃ t,Steps verifyImage s 3 3 t ∧ t.pc=0x2194#64 ∧ t.getReg .x1=0 ∧ t.getReg .x28=0 ∧
      RegsPreserved [.x1,.x28] s t ∧ ∀ a,t.getMem a=s.getMem a := by
  exact ⟨_,symRun_sound zeroPair zc s pc (by trivial),rfl,rfl,rfl,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
#print axioms begin_pair
#print axioms empty_pair
end ShrincsGolfCandidate.Caps2833.WireHigh
end

section
namespace ShrincsGolfCandidate.Caps2833.WireGroupSetup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WireHigh WireBank
open F5Caps2833.Wire F5Caps2833.Wire.RV WireDecodeReads WireGroupFill
set_option autoImplicit false
set_option maxHeartbeats 130000
set_option maxRecDepth 8192

theorem commit_avoids (p : Nat) (al : p%8=0) (hi : p+120<0xf00000) (s : MachineState) (stk : s.getReg .x2=BitVec.ofNat 64 p)
    (a : Word) (ne : a.toNat≠p+16) (far : a.toNat<p+40 ∨ p+120≤a.toNat) : (fillState s).getMem a=s.getMem a := by
  have H (j : Nat) : s.getReg .x2+BitVec.ofNat 64 j=BitVec.ofNat 64 (p+j) := by rw [stk];exact (BitVec.ofNat_add p j).symm
  have hdr : s.getReg .x2+116=dest (p+40) 19 := H 116
  have save : s.getReg .x2+16=BitVec.ofNat 64 (p+16) := H 16
  rw [commit_memory,hdr,save,MachineState.getMem_setMem_ne]
  · apply scratch_store (p+40) 19 (by omega) (by omega) (by decide)
    intro z hz;rcases List.mem_singleton.mp hz with rfl;exact far
  · intro eq;apply ne
    have e:=congrArg BitVec.toNat eq
    rwa [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at e
#print axioms commit_avoids
end ShrincsGolfCandidate.Caps2833.WireGroupSetup
end

section
namespace ShrincsGolfCandidate.Caps2833.WireGroupSetup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV WireDecodeReads WireGroupFill
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

theorem load_group_exact (raw : Raw) (g : Fin 5) (p : Nat) (al : p%8=0) (lo : 0x3000≤p) (hi : p+120<0xf00000)
    (s : MachineState) (pc : s.pc=0x1ffc#64) (stk : s.getReg .x2=BitVec.ofNat 64 p)
    (grp : s.getReg .x5=BitVec.ofNat 64 g.val) (start : s.getReg .x21=.ofNat 64 (bitOffset g 0))
    (r14 : s.getReg .x14=0xb60) (r29 : s.getReg .x29=354) (r30 : s.getReg .x30=65)
    (ones : s.getReg .x6=0xffffffffffffffff#64) (bytes : wireAt s raw) :
    ∃ (t : MachineState) (steps cost : Nat), Steps verifyImage s steps cost t ∧ cost≤30*count g+23 ∧
        t.pc=0x20e4#64 ∧ t.getReg .x1=.ofNat 64 (count g) ∧ t.getReg .x24=.ofNat 64 (WireHigh.length g) ∧
        t.getReg .x26=.ofNat 64 (36*g.val) ∧ t.getReg .x27=0 ∧ t.getReg .x16=.ofNat 64 (count g) ∧
        WireBank.BankAt t (p+40) (count g) (groupNat raw g) ∧ t.getWord32 (dest (p+40) 19)=.ofNat 32 (count g) ∧
        t.getMem (.ofNat 64 (p+16))=.ofNat 64 (bitOffset g 0) ∧
        RegsPreserved [.x1,.x10,.x15,.x16,.x21,.x24,.x25,.x26,.x27,.x28] s t ∧
        MemEqOutside (scratchArea p) s t ∧ (∀ a : Word,a.toNat≠p+16 → (a.toNat<p+40 ∨ p+120≤a.toNat) → t.getMem a=s.getMem a) := by
  obtain ⟨u,n,su,hn,up,uz,uw,uc,rsu,msu⟩:=enter g s pc grp
  have wu : wireAt u raw := by
    unfold wireAt at bytes ⊢
    rw [←bytes]
    apply BitVec.eq_of_getLsbD_eq;intro i roomI
    rw [readBuffer_getLsbD _ _ _ _ roomI,readBuffer_getLsbD _ _ _ _ roomI]
    unfold MachineState.getByte;rw [msu]
  have pre:=seeded raw g p al lo hi u up ((rsu _ (by decide)).trans stk) uz uw uc
    ((rsu _ (by decide)).trans start) ((rsu _ (by decide)).trans r14) ((rsu _ (by decide)).trans r29)
    ((rsu _ (by decide)).trans r30) ((rsu _ (by decide)).trans ones) wu
  obtain ⟨initRun,initInv,initRegs,initMem,mark⟩:=pre
  obtain ⟨v,m,rows,hm,inv,rr,fr⟩:=fill raw g (p+40) (by omega) (by omega) (by omega) _ initInv (count g) le_rfl
  obtain ⟨vp,sp,_,_,_,_,_,_,_,_,hd,bank,_,width⟩:=inv
  rw [if_pos rfl] at vp
  have vg : v.getReg .x5=BitVec.ofNat 64 g.val :=
    (rr _ (by decide)).trans ((initRegs _ (by decide)).trans ((rsu _ (by decide)).trans grp))
  obtain ⟨t,a,c,vt,_,hc,ep,ra,l,base,k,rt,mem⟩:=WireHigh.enter g v vp vg (width rfl)
  have read (z : Word) : t.getWord32 z=v.getWord32 z := getWord32_congr _ _ mem z
  have markV : v.getMem (.ofNat 64 (p+16))=(fillState u).getMem (.ofNat 64 (p+16)) := by
    apply fr;intro z hz;obtain rfl:=List.mem_singleton.mp hz;left
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega
  refine ⟨t,_,_,((su.trans initRun).trans rows).trans vt,by omega,ep,ra,l,base,k,(rt _ (by decide)).trans (width rfl),?_,(read _).trans hd,
    (mem _).trans (markV.trans mark),?_,?_,?_⟩
  · intro j hj;exact (read _).trans (bank j hj)
  · intro reg hr
    have a1 : reg∉[Reg.x1,.x10,.x15,.x24,.x26,.x27] := by cases reg <;> first | decide | exact (hr (by decide)).elim
    have a2 : reg∉changing := by cases reg <;> first | decide | exact (hr (by decide)).elim
    have a3 : reg∉[Reg.x28] := by cases reg <;> first | decide | exact (hr (by decide)).elim
    have a4 : reg∉[Reg.x10,.x16,.x24] := by cases reg <;> first | decide | exact (hr (by decide)).elim
    exact (rt _ a1).trans ((rr _ a2).trans ((initRegs _ a3).trans (rsu _ a4)))
  · intro addr ha
    have far:=ha (p+16,p+120) (by simp [scratchArea])
    have mid : v.getMem addr=(fillState u).getMem addr := by
      apply fr;intro z hz;obtain rfl:=List.mem_singleton.mp hz;dsimp only at *;omega
    exact (mem addr).trans (mid.trans ((initMem addr ha).trans (msu addr)))
  · intro a ne far
    have notBank : ∀ z∈[(p+40,p+40+80)],a.toNat<z.1 ∨ z.2≤a.toNat := by
      intro z hz;rcases List.mem_singleton.mp hz with rfl;exact far
    exact (mem a).trans ((fr a notBank).trans ((commit_avoids p al hi u ((rsu _ (by decide)).trans stk) a ne far).trans (msu a)))
#print axioms load_group_exact
end ShrincsGolfCandidate.Caps2833.WireGroupSetup
end

section

namespace ShrincsGolfCandidate.Caps2833.WireBank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5Caps2833.Wire.RV

inductive Lane where | group | quot

def Lane.pc : Lane → Word | .group => 0x2108 | .quot => 0x246c
def Lane.exit : Lane → Word | .group => 0x2130 | .quot => 0x2494
def Lane.pointer : Lane → Reg | .group => .x16 | .quot => .x20
def Lane.carry : Lane → Reg | .group => .x28 | .quot => .x10
def Lane.divisor : Lane → Reg | .group => .x10 | .quot => .x16
def Lane.changes : Lane → List Reg
  | .group => WireDivide.Group.changing
  | .quot => WireDivide.Quot.changing

theorem Lane.base_preserved (lane : Lane) : Reg.x12 ∉ lane.changes := by cases lane <;> decide
theorem Lane.divisor_preserved (lane : Lane) : lane.divisor ∉ lane.changes := by cases lane <;> decide

theorem Lane.step (lane : Lane) (s : MachineState) (p : s.pc=lane.pc)
    (ok : accessValid (s.getReg .x12+s.getReg lane.pointer) 4=true) :
    let a:=s.getReg .x12+s.getReg lane.pointer
    let pn:=s.getReg lane.pointer-4
    let v:=(s.getReg lane.carry <<< 32) ||| (s.getWord32 a).zeroExtend 64
    let d:=s.getReg lane.divisor
    let q:=rv64_divu v d
    ∃ t,Steps verifyImage s 10 16 t ∧ t.pc=(if pn=0 then lane.exit else lane.pc) ∧
      t.getReg lane.pointer=pn ∧ t.getReg lane.carry=v-q*d ∧ RegsPreserved lane.changes s t ∧
      ∀ a',t.getMem a'=(s.setWord32 a (q.truncate 32)).getMem a' := by
  cases lane
  · exact WireDivide.Group.step s p ok
  · exact WireDivide.Quot.step s p ok

end ShrincsGolfCandidate.Caps2833.WireBank
end

section

namespace ShrincsGolfCandidate.Caps2833.WireBank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

theorem pointer_ne {n : Nat} (hs : 0<n) (max : n≤19) : BitVec.ofNat 64 (4*n)≠0 := by
  intro e
  have eq:=congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 4*n<2^64)] at eq
  change 4*n=0 at eq
  omega

/-- Descending long division for either physical loop, including a non-normalized initial bank. -/
theorem lane_pass (lane : Lane) (b cap n d : Nat) (al : b%8=0) (lo : 4≤b) (bound : b<0xf00000)
    (max : cap≤19) (pos : 0<d) (short : d<2^32) :
    ∀ j≤cap, ∀ s : MachineState, s.pc=(if j=0 then lane.exit else lane.pc) →
      s.getReg .x12=BitVec.ofNat 64 (b-4) → s.getReg lane.pointer=BitVec.ofNat 64 (4*j) →
      s.getReg lane.carry=BitVec.ofNat 64 (remAbove n d j) → s.getReg lane.divisor=BitVec.ofNat 64 d →
      mixed s b cap n d j →
      ∃ t,Steps verifyImage s (10*j) (16*j) t ∧ t.pc=lane.exit ∧
        t.getReg lane.carry=BitVec.ofNat 64 (n%d) ∧ BankAt t b cap (n/d) ∧
        RegsPreserved lane.changes s t ∧ MemEqOutside [(b,b+80)] s t := by
  intro j
  induction j with
  | zero =>
    intro _ s p _ _ c _ bank
    refine ⟨s,Steps.refl _,by simpa using p,by simpa [remAbove] using c,?_,
       RegsPreserved.refl _ _,MemEqOutside.refl _ _⟩
    intro i hi
    simpa only [Nat.not_lt_zero,if_false] using bank i hi
  | succ j ih =>
    intro fits s p base ptr carry denom bank
    rw [if_neg (Nat.succ_ne_zero _)] at p
    have ad : s.getReg .x12+s.getReg lane.pointer=slot b j := by
      rw [base,ptr];exact WirePass.add_pointer b j lo
    have ok : accessValid (s.getReg .x12+s.getReg lane.pointer) 4=true := by
      rw [ad];exact scratch_valid b j al bound (by omega)
    obtain ⟨u,st,up,uc,ud,preserved,written⟩:=lane.step s p ok
    have shift : s.getReg lane.pointer-4=BitVec.ofNat 64 (4*j) := by
      rw [ptr];exact WirePass.previous_count j
    rw [shift] at up uc
    have jump : u.pc=(if j=0 then lane.exit else lane.pc) := by
      by_cases last : j=0
      · subst j;exact up
      · simpa only [if_neg last,if_neg (pointer_ne (n:=j) (by omega) (by omega))] using up
    have item : s.getWord32 (slot b j)=BitVec.ofNat 32 (limb n j) := by
      simpa only [if_pos (Nat.lt_succ_self _)] using bank j (by omega)
    rw [carry,ad,item,denom] at ud written
    obtain ⟨newcarry,quot⟩:=word_division n d j pos short
    rw [quot] at written
    have ⟨newbank,frame⟩:=after_store s u b cap n d j al bound max (by omega) bank written
    obtain ⟨t,run,ep,rem,full,regs,outside⟩:=ih (by omega) u jump
      ((preserved _ lane.base_preserved).trans base) uc (ud.trans newcarry)
      ((preserved _ lane.divisor_preserved).trans denom) newbank
    exact ⟨t,(st.trans run).of_eq (by omega) (by omega),ep,rem,full,
      fun r hr=>(regs r hr).trans (preserved r hr),frame.trans outside⟩
#print axioms lane_pass
end ShrincsGolfCandidate.Caps2833.WireBank
end

section
namespace ShrincsGolfCandidate.Caps2833.WireHigh
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WireBank
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
def divisor (g j : Nat) := if j+1<length g then radix*radix else radix
private def aWords : List (BitVec 32) := [0x000b0513,0x018ae463]
private theorem ac : CodeAt verifyImage 0x20f0#64 aWords := Verify.Code.codeAt 1084 aWords (by decide) (by decide +kernel)
shrincs_block pick := symRun {} aWords 0x20f0 2
private def bWords : List (BitVec 32) := [0x00040513]
private theorem bc : CodeAt verifyImage 0x20f8#64 bWords := Verify.Code.codeAt 1086 bWords (by decide) (by decide +kernel)
shrincs_block single := symRun {} bWords 0x20f8 1
theorem choose_divisor (s : MachineState) (g : Fin 5) (j : Nat) (cap : j<length g) (pc : s.pc=0x20f0#64)
    (len : s.getReg .x24=.ofNat 64 (length g)) (idx : s.getReg .x21=.ofNat 64 (j+1))
    (many : s.getReg .x22=.ofNat 64 (radix*radix)) (one : s.getReg .x8=.ofNat 64 radix) :
    ∃ (t : MachineState) (c : Nat), Steps verifyImage s c c t ∧ c≤3 ∧ t.pc=0x20fc#64 ∧
       t.getReg .x10=.ofNat 64 (divisor g j) ∧ RegsPreserved [.x10] s t ∧ ∀ a,t.getMem a=s.getMem a := by
  let u:=pick.res.toState s
  have st : Steps verifyImage s 2 2 u := symRun_sound pick ac s pc (by trivial)
  have L : length g≤36 := by unfold length;split <;> decide
  have branch : u.pc=(if j+1<length g then 0x20fc#64 else 0x20f8#64) := by
    simp only [u,Result.toState_pc,pick.res,E.eval,CmpOp.eval,idx,len]
    simp [BitVec.ult,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j+1<18446744073709551616),Nat.mod_eq_of_lt (by omega : length g<18446744073709551616)]
  by_cases pair : j+1<length g
  · rw [if_pos pair] at branch
    exact ⟨_,2,st,by decide,branch,by rw [divisor,if_pos pair];exact many,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
  · rw [if_neg pair] at branch
    have sb:=symRun_sound single bc u branch (by trivial)
    refine ⟨_,3,st.trans sb,by decide,rfl,?_,?_,fun _=>rfl⟩
    · rw [divisor,if_neg pair];exact one
    · intro reg hr;cases reg <;> first | exact (hr (by decide)).elim | rfl

private def cWords : List (BitVec 32) := [0x00000e13,0x02009093,0x01e0d813]
private theorem divisorInitCode : CodeAt verifyImage 0x20fc#64 cWords := Verify.Code.codeAt 1087 cWords (by decide) (by decide +kernel)
shrincs_block divideInit := symRun {} cWords 0x20fc 3
theorem divide_init (s : MachineState) (k : Fin 20) (pc : s.pc=0x20fc#64) (cnt : s.getReg .x1=BitVec.ofNat 64 k.val) :
    ∃ t,Steps verifyImage s 3 3 t ∧ t.pc=0x2108#64 ∧ t.getReg .x16=.ofNat 64 (4*k.val) ∧
       t.getReg .x28=0 ∧ RegsPreserved [.x1,.x16,.x28] s t ∧ ∀ a,t.getMem a=s.getMem a := by
  refine ⟨_,symRun_sound divideInit divisorInitCode s pc (by trivial),rfl,?_,rfl,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
  change ((s.getReg .x1 <<< 32) >>> 30)=_
  rw [cnt];fin_cases k <;> decide +kernel
#print axioms choose_divisor
#print axioms divide_init
end ShrincsGolfCandidate.Caps2833.WireHigh
end

section
namespace ShrincsGolfCandidate.Caps2833.WireBank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

theorem lane_pass_header (lane : Lane) (b cap n d : Nat) (al : b%8=0) (lo : 4≤b) (bound : b<0xf00000)
    (max : cap≤19) (pos : 0<d) (short : d<2^32) :
    ∀ j≤cap, ∀ s : MachineState, s.pc=(if j=0 then lane.exit else lane.pc) →
      s.getReg .x12=BitVec.ofNat 64 (b-4) → s.getReg lane.pointer=BitVec.ofNat 64 (4*j) →
      s.getReg lane.carry=BitVec.ofNat 64 (remAbove n d j) → s.getReg lane.divisor=BitVec.ofNat 64 d →
      mixed s b cap n d j →
      ∃ t,Steps verifyImage s (10*j) (16*j) t ∧ t.pc=lane.exit ∧
        t.getReg lane.carry=BitVec.ofNat 64 (n%d) ∧ BankAt t b cap (n/d) ∧
        t.getWord32 (slot b 19)=s.getWord32 (slot b 19) ∧ RegsPreserved lane.changes s t ∧ MemEqOutside [(b,b+80)] s t := by
  intro j
  induction j with
  | zero =>
    intro _ s p _ _ c _ bank
    refine ⟨s,Steps.refl _,by simpa using p,by simpa [remAbove] using c,?_,
       rfl,RegsPreserved.refl _ _,MemEqOutside.refl _ _⟩
    intro i hi
    simpa only [Nat.not_lt_zero,if_false] using bank i hi
  | succ j ih =>
    intro fits s p base ptr carry denom bank
    rw [if_neg (Nat.succ_ne_zero _)] at p
    have ad : s.getReg .x12+s.getReg lane.pointer=slot b j := by
      rw [base,ptr];exact WirePass.add_pointer b j lo
    have ok : accessValid (s.getReg .x12+s.getReg lane.pointer) 4=true := by
      rw [ad];exact scratch_valid b j al bound (by omega)
    obtain ⟨u,st,up,uc,ud,preserved,written⟩:=lane.step s p ok
    have shift : s.getReg lane.pointer-4=BitVec.ofNat 64 (4*j) := by
      rw [ptr];exact WirePass.previous_count j
    rw [shift] at up uc
    have jump : u.pc=(if j=0 then lane.exit else lane.pc) := by
      by_cases last : j=0
      · subst j;exact up
      · simpa only [if_neg last,if_neg (pointer_ne (n:=j) (by omega) (by omega))] using up
    have item : s.getWord32 (slot b j)=BitVec.ofNat 32 (limb n j) := by
      simpa only [if_pos (Nat.lt_succ_self _)] using bank j (by omega)
    rw [carry,ad,item,denom] at ud written
    obtain ⟨newcarry,quot⟩:=word_division n d j pos short
    rw [quot] at written
    have ⟨newbank,frame⟩:=after_store s u b cap n d j al bound max (by omega) bank written
    have header : u.getWord32 (slot b 19)=s.getWord32 (slot b 19) := by
      rw [getWord32_congr _ _ written]
      exact scratch_other b j 19 al bound (by omega) (by decide) (by omega) s _
    obtain ⟨t,run,ep,rem,full,headEq,regs,outside⟩:=ih (by omega) u jump
      ((preserved _ lane.base_preserved).trans base) uc (ud.trans newcarry)
      ((preserved _ lane.divisor_preserved).trans denom) newbank
    exact ⟨t,(st.trans run).of_eq (by omega) (by omega),ep,rem,full,headEq.trans header,
      fun r hr=>(regs r hr).trans (preserved r hr),frame.trans outside⟩
#print axioms lane_pass_header
end ShrincsGolfCandidate.Caps2833.WireBank
end
