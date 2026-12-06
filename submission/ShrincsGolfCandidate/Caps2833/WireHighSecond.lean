import ShrincsGolfCandidate.Caps2833.WirePackStartNodes
import ShrincsGolfCandidate.Caps2833.WireLowRow
import ShrincsGolfCandidate.Caps2833.WireDecodeFrame
import ShrincsGolfCandidate.Caps2833.WireLowRows10
import ShrincsGolfCandidate.Caps2833.WireLowTight15
import ShrincsGolfCandidate.Caps2833.WirePackCarry
import ShrincsGolfCandidate.Caps2833.WireLimb

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WireHigh
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 130000
set_option maxRecDepth 8192
private def ws : List (BitVec 32) := [0x033c87b3,0x014787b3]
private theorem ca : CodeAt verifyImage 0x20d0#64 ws := Verify.Code.codeAt 1076 _ (by decide) (by decide +kernel)
shrincs_block secondPtr := symRun {} ws 0x20d0 2
private theorem putCode : CodeAt verifyImage 0x20d8#64 [0x00a7a823] := Verify.Code.codeAt 1078 _ (by decide) (by decide +kernel)

theorem store_second (s : MachineState) (i : Fin 172) (pc : s.pc=0x20d0#64) (idx : s.getReg .x25=.ofNat 64 i.val)
    (stride : s.getReg .x19=24) (area : s.getReg .x20=0x1c0000) :
    ∃ t,Steps verifyImage s 3 6 t ∧ t.pc=0x20dc#64 ∧ RegsPreserved [.x15] s t ∧
     ∀ a,t.getMem a=(s.setWord32 (.ofNat 64 (WireLow.base i+16)) ((s.getReg .x10).truncate 32)).getMem a := by
  let u:=secondPtr.res.toState s
  have st : Steps verifyImage s 2 5 u := symRun_sound secondPtr ca s pc (by trivial)
  have addr : u.getReg .x15=BitVec.ofNat 64 (WireLow.base i) := by
    simp only [u,Result.toState_getReg,secondPtr.res,RegFile.get,E.eval,BinOp.eval,idx,stride,area]
    change BitVec.ofNat 64 i.val*BitVec.ofNat 64 24+BitVec.ofNat 64 0x1c0000=BitVec.ofNat 64 (0x1c0000+24*i.val)
    rw [←BitVec.ofNat_mul,←BitVec.ofNat_add];congr 1;omega
  have target : u.getReg .x15+16=BitVec.ofNat 64 (WireLow.base i+16) := by rw [addr,BitVec.ofNat_add];rfl
  have ok : accessValid (u.getReg .x15+16) 4=true := by
    rw [target];have h:=i.isLt
    exact scratch_valid (WireLow.base i) 4 (by unfold WireLow.base;omega) (by unfold WireLow.base;omega) (by decide)
  let t:=(u.setWord32 (u.getReg .x15+16) ((u.getReg .x10).truncate 32)).setPC 0x20dc
  have f : fetch verifyImage u=some (.base (.SW .x15 .x10 16)) := (putCode.fetch u rfl).trans rfl
  have ut : Steps verifyImage u 1 1 t := (Steps.step f
    (WireOps.sw u _ _ _ 16 0x20dc rfl rfl ok) (Steps.refl _)).of_eq rfl (by decide)
  refine ⟨_,st.trans ut,rfl,?_,?_⟩
  · intro j hj;cases j <;> first | exact (hj (by decide)).elim | rfl
  · intro a
    change (u.setWord32 (u.getReg .x15+16) _).getMem a=_
    rw [target];rfl
#print axioms store_second
end ShrincsGolfCandidate.Caps2833.WireHigh
end

section
namespace ShrincsGolfCandidate.Caps2833.WireLow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

def topAt (s : MachineState) (i : Fin 172) (v : Nat) := retained32 s (base i.val+16)=v/nodeBase

theorem others {s t : MachineState} {i j : Fin 172} (diff : i≠j) (fr : MemEqOutside [(base i,base i+24)] s t) :
    ∀ o<24,t.getMem (.ofNat 64 (base j+o))=s.getMem (.ofNat 64 (base j+o)) := by
  intro o off;apply fr;intro z hz
  obtain rfl:=List.mem_singleton.mp hz
  have I:=i.isLt;have J:=j.isLt
  have ne : i.val ≠ j.val := fun h=>diff (Fin.ext h)
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold base;omega : base j+o<2^64)]
  simp only [base]
  omega

theorem preserve_field {s t : MachineState} {i j : Fin 172} {v : Nat} (diff : i≠j)
    (fr : MemEqOutside [(base i,base i+24)] s t) (h : fieldAt s j v) : fieldAt t j v := by
  have m:=others diff fr
  have a:=m 0 (by decide)
  have b:=m 8 (by decide)
  have c:=m 16 (by decide)
  simp only [base,Nat.add_zero] at a b c
  simpa only [fieldAt,atWord,a,b,c] using h

theorem preserve_top {s t : MachineState} {i j : Fin 172} {v : Nat} (diff : i≠j)
    (fr : MemEqOutside [(base i,base i+24)] s t) (h : topAt s j v) : topAt t j v := by
  simpa only [topAt,retained32,others diff fr 16 (by decide)] using h

theorem completed {s t : MachineState} (raw : Raw) (r : Bool) (i : Fin 172) (wire : wireAt s raw)
    (h : WordPost i s t) (top : topAt s i ((assemble r (readPlane raw)).nodes i)) :
    fieldAt t i ((assemble r (readPlane raw)).nodes i) := by
  let v := (assemble r (readPlane raw)).nodes i
  have ⟨low,mid⟩:=words wire r i
  have ⟨a,b,c⟩:=h
  have L : merged s (112*i.val) 64=BitVec.ofNat 64 v := by
    apply BitVec.eq_of_toNat_eq;exact low
  have M : ((merged s (112*i.val+64) 48).truncate 48).zeroExtend 64=BitVec.ofNat 64 (v/2^64%2^48) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_ofNat,mid,v]
  exact ⟨a.trans L,b.trans M,c.trans (congrArg (BitVec.ofNat 64) top)⟩

theorem retain_wire {s t : MachineState} {i : Fin 172} {raw : Raw} (old : wireAt s raw)
    (fr : MemEqOutside [(base i,base i+24)] s t) : wireAt t raw := by
  apply raw_of_scratch (b:=base i) (by unfold base;omega) old
  intro a ha;apply fr a;intro z hz;obtain rfl:=List.mem_singleton.mp hz
  have h:=ha (base i,base i+80) (by simp);simp only at *;omega
#print axioms completed
end ShrincsGolfCandidate.Caps2833.WireLow
end

section
namespace ShrincsGolfCandidate.Caps2833.WireLow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 8192

def InLow (s : MachineState) (raw : Raw) (r : Bool) (k : Nat) :=
  s.pc=(if k=172 then 0x2388#64 else 0x231c#64) ∧
  s.getReg .x5=.ofNat 64 (112*k) ∧ s.getReg .x6=.ofNat 64 (112*k+64) ∧ s.getReg .x7=17 ∧
  s.getReg .x10=.ofNat 64 (base k) ∧ s.getReg .x14=0xb60 ∧ s.getReg .x17=0xffffffffffff ∧
  s.getReg .x28=354 ∧ s.getReg .x29=0x1c1020 ∧ wireAt s raw ∧
  (∀ i : Fin 172,k ≤ i.val → topAt s i ((assemble r (readPlane raw)).nodes i)) ∧
  (∀ i : Fin 172,i.val<k → fieldAt s i ((assemble r (readPlane raw)).nodes i))

theorem write_frame {s t : MachineState} (i : Fin 172) (small : MemEqOutside [(base i,base i+24)] s t) :
    MemEqOutside [(0x1c0000,0x1c0000+4128)] s t := by
  intro a ha;apply small a;intro z hz
  obtain rfl:=List.mem_singleton.mp hz
  have far:=ha (0x1c0000,0x1c0000+4128) (by simp)
  have hi:=i.isLt
  simp only [base] at *;omega

theorem row_low {s : MachineState} {raw : Raw} {r : Bool} (i : Fin 172) (read : Row i.val)
    (inv : InLow s raw r i.val) : ∃ (t : MachineState) (c : Nat), Steps verifyImage s c c t ∧
      c≤36 ∧ InLow t raw r (i.val+1) ∧ RegsPreserved clobbered s t ∧ MemEqOutside [(0x1c0000,0x1c0000+4128)] s t := by
  obtain ⟨pc,a,b,d,e,f,g,j,k,rawS,top,dataS⟩:=inv
  rw [if_neg i.isLt.ne] at pc
  obtain ⟨t,c,st,limit,endPc,nextA,nextB,nextE,W,regs,fr⟩:=read s ⟨pc,a,b,d,e,f,g,j,k⟩
  refine ⟨_,_,st,limit,?_,regs,write_frame i fr⟩
  refine ⟨endPc,nextA,nextB,(regs _ (by decide)).trans d,nextE,(regs _ (by decide)).trans f,
    (regs _ (by decide)).trans g,(regs _ (by decide)).trans j,(regs _ (by decide)).trans k,retain_wire rawS fr,?_,?_⟩
  · intro l high
    have ne : i≠l := by intro eq;subst l;omega
    exact preserve_top ne fr (top l (by omega))
  · intro l low
    by_cases eq : i=l
    · subst l;exact completed raw r i rawS W (top i le_rfl)
    · have h : i.val ≠ l.val := fun same=>eq (Fin.ext same)
      exact preserve_field eq fr (dataS l (by omega))

theorem loop (raw : Raw) (r : Bool) (s : MachineState) (ini : InLow s raw r 0) (rows : ∀ i : Fin 172,Row i.val) :
    ∀ j≤172,∃ (t : MachineState) (c : Nat), Steps verifyImage s c c t ∧
      c≤36*j ∧ InLow t raw r j ∧ RegsPreserved clobbered s t ∧ MemEqOutside [(0x1c0000,0x1c0000+4128)] s t := by
  intro j
  induction j with
  | zero => intro _;exact ⟨s,0,Steps.refl _,by decide,ini,RegsPreserved.refl _ _,MemEqOutside.refl _ _⟩
  | succ j ih =>
    intro h
    obtain ⟨u,n,su,bn,state,ru,fu⟩:=ih (by omega)
    obtain ⟨t,a,ut,ba,final,rt,ft⟩:=row_low ⟨j,h⟩ (rows _) state
    exact ⟨t,n+a,su.trans ut,by omega,final,fun reg k=>(rt reg k).trans (ru reg k),fu.trans ft⟩
#print axioms loop
end ShrincsGolfCandidate.Caps2833.WireLow
end

section
namespace ShrincsGolfCandidate.Caps2833.WireLow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
private def ws : List (BitVec 32) :=
  [0x00000293,0x001c0537,0x04000313,0x01100393,0x16200e13,0x001c1eb7,0x020e8e9b,0x0340006f]
private theorem ca : CodeAt verifyImage 0x22cc#64 ws := Verify.Code.codeAt 1203 ws (by decide) (by decide +kernel)
shrincs_block lowEntry := symRun {} ws 0x22cc 8

def changed : List Reg := [.x5,.x6,.x7,.x8,.x9,.x10,.x15,.x28,.x29,.x30,.x31]

theorem low_prefix (s : MachineState) (raw : Raw) (r : Bool) (pc : s.pc=0x22cc#64) (rawS : wireAt s raw)
    (a4 : s.getReg .x14=0xb60) (a7 : s.getReg .x17=0xffffffffffff)
    (upper : ∀ i : Fin 172,topAt s i ((assemble r (readPlane raw)).nodes i)) :
    ∃ t,Steps verifyImage s 8 8 t ∧ InLow t raw r 0 ∧ RegsPreserved changed s t ∧ ∀ a,t.getMem a=s.getMem a := by
  have st:=symRun_sound lowEntry ca s pc (by trivial)
  refine ⟨_,st,?_,?_,fun a=>rfl⟩
  · exact ⟨rfl,rfl,rfl,rfl,rfl,a4,a7,rfl,rfl,rawS,fun i _=>upper i,fun i hi=>by omega⟩
  · intro j hj;cases j <;> first | exact (hj (by decide)).elim | rfl

theorem low_run (s : MachineState) (raw : Raw) (r : Bool) (pc : s.pc=0x22cc#64) (rawS : wireAt s raw)
    (a4 : s.getReg .x14=0xb60) (a7 : s.getReg .x17=0xffffffffffff)
    (upper : ∀ i : Fin 172,topAt s i ((assemble r (readPlane raw)).nodes i))
    (rows : ∀ i : Fin 172,Row i.val) :
    ∃ (t : MachineState) (c : Nat),Steps verifyImage s c c t ∧ c≤6200 ∧ t.pc=0x2388#64 ∧
      (∀ i : Fin 172,fieldAt t i ((assemble r (readPlane raw)).nodes i)) ∧ wireAt t raw ∧
      RegsPreserved changed s t ∧ MemEqOutside [(0x1c0000,0x1c0000+4128)] s t := by
  obtain ⟨u,su,ini,regs,memory⟩:=low_prefix s raw r pc rawS a4 a7 upper
  obtain ⟨v,n,uv,cost,endS,rv,fv⟩:=loop raw r u ini rows 172 le_rfl
  obtain ⟨endPc,_,_,_,_,_,_,_,_,bytes,_,fields⟩:=endS
  refine ⟨v,8+n,su.trans uv,by omega,endPc,fun i=>fields i i.isLt,bytes,?_,?_⟩
  · intro i hi
    have H : i∉clobbered := by cases i <;> first | decide | exact (hi (by decide)).elim
    exact (rv _ H).trans (regs _ hi)
  · intro a ha;exact (fv a ha).trans (memory a)
#print axioms low_run
end ShrincsGolfCandidate.Caps2833.WireLow
end

section
namespace ShrincsGolfCandidate.Caps2833.WireLow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
/-- The mask-and-merge loop loads the 112-bit plane, preserves the previously
    decoded high digits, and materializes all 172 exact nodes. -/
theorem low_material (s : MachineState) (raw : Raw) (r : Bool) (pc : s.pc=0x22cc#64) (rawS : wireAt s raw)
    (a4 : s.getReg .x14=0xb60) (a7 : s.getReg .x17=0xffffffffffff)
    (upper : ∀ i : Fin 172,topAt s i ((assemble r (readPlane raw)).nodes i)) :
    ∃ (t : MachineState) (c : Nat),Steps verifyImage s c c t ∧ c≤6200 ∧ t.pc=0x2388#64 ∧
      (∀ i : Fin 172,fieldAt t i ((assemble r (readPlane raw)).nodes i)) ∧ wireAt t raw ∧
      RegsPreserved changed s t ∧ MemEqOutside [(0x1c0000,0x1c0000+4128)] s t :=
  low_run s raw r pc rawS a4 a7 upper all_rows
#print axioms low_material
end ShrincsGolfCandidate.Caps2833.WireLow
end

section
namespace ShrincsGolfCandidate.Caps2833.WireLow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 8192

theorem tight_one {s : MachineState} {raw : Raw} {r : Bool} (i : Fin 172) (read : TightRow i.val)
    (inv : InLow s raw r i.val) : ∃ (t : MachineState) (c : Nat), Steps verifyImage s c c t ∧
      c≤rowFee i.val ∧ InLow t raw r (i.val+1) ∧ RegsPreserved clobbered s t ∧ MemEqOutside [(0x1c0000,0x1c0000+4128)] s t := by
  obtain ⟨pc,a,b,d,e,f,g,j,k,rawS,top,dataS⟩:=inv
  rw [if_neg i.isLt.ne] at pc
  obtain ⟨t,c,st,limit,endPc,nextA,nextB,nextE,W,regs,fr⟩:=read s ⟨pc,a,b,d,e,f,g,j,k⟩
  refine ⟨_,_,st,limit,?_,regs,write_frame i fr⟩
  refine ⟨endPc,nextA,nextB,(regs _ (by decide)).trans d,nextE,(regs _ (by decide)).trans f,
    (regs _ (by decide)).trans g,(regs _ (by decide)).trans j,(regs _ (by decide)).trans k,retain_wire rawS fr,?_,?_⟩
  · intro l high
    have ne : i≠l := by intro eq;subst l;omega
    exact preserve_top ne fr (top l (by omega))
  · intro l low
    by_cases eq : i=l
    · subst l;exact completed raw r i rawS W (top i le_rfl)
    · have h : i.val ≠ l.val := fun same=>eq (Fin.ext same)
      exact preserve_field eq fr (dataS l (by omega))

theorem tight_loop (raw : Raw) (r : Bool) (s : MachineState) (ini : InLow s raw r 0) (rows : ∀ i : Fin 172,TightRow i.val) :
    ∀ j≤172,∃ (t : MachineState) (c : Nat), Steps verifyImage s c c t ∧
      c≤lowFee j ∧ InLow t raw r j ∧ RegsPreserved clobbered s t ∧ MemEqOutside [(0x1c0000,0x1c0000+4128)] s t := by
  intro j
  induction j with
  | zero => intro _;exact ⟨s,0,Steps.refl _,by decide,ini,RegsPreserved.refl _ _,MemEqOutside.refl _ _⟩
  | succ j ih =>
    intro h
    obtain ⟨u,n,su,bn,state,ru,fu⟩:=ih (by omega)
    obtain ⟨t,a,ut,ba,final,rt,ft⟩:=tight_one ⟨j,h⟩ (rows _) state
    change a≤rowFee j at ba
    exact ⟨t,n+a,su.trans ut,by change n+a≤lowFee j+rowFee j;omega,final,fun reg k=>(rt reg k).trans (ru reg k),fu.trans ft⟩
#print axioms tight_loop
end ShrincsGolfCandidate.Caps2833.WireLow
end

section
namespace ShrincsGolfCandidate.Caps2833.WireLow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
theorem tight_material (s : MachineState) (raw : Raw) (r : Bool) (pc : s.pc=0x22cc#64) (rawS : wireAt s raw)
    (a4 : s.getReg .x14=0xb60) (a7 : s.getReg .x17=0xffffffffffff)
    (upper : ∀ i : Fin 172,topAt s i ((assemble r (readPlane raw)).nodes i))
    :
    ∃ (t : MachineState) (c : Nat),Steps verifyImage s c c t ∧ c≤5125 ∧ t.pc=0x2388#64 ∧
      (∀ i : Fin 172,fieldAt t i ((assemble r (readPlane raw)).nodes i)) ∧ wireAt t raw ∧
      RegsPreserved changed s t ∧ MemEqOutside [(0x1c0000,0x1c0000+4128)] s t := by
  obtain ⟨u,su,ini,regs,memory⟩:=low_prefix s raw r pc rawS a4 a7 upper
  obtain ⟨v,n,uv,cost,endS,rv,fv⟩:=tight_loop raw r u ini all_tight_rows 172 le_rfl
  obtain ⟨endPc,_,_,_,_,_,_,_,_,bytes,_,fields⟩:=endS
  refine ⟨v,8+n,su.trans uv,by change n≤5117 at cost;omega,endPc,fun i=>fields i i.isLt,bytes,?_,?_⟩
  · intro i hi
    have H : i∉clobbered := by cases i <;> first | decide | exact (hi (by decide)).elim
    exact (rv _ H).trans (regs _ hi)
  · intro a ha;exact (fv a ha).trans (memory a)
#print axioms tight_material
end ShrincsGolfCandidate.Caps2833.WireLow
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV F5Caps2833.Wire.Limbs
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

/-- The bigint begins in the upper half of the first word of the 80-byte aligned
    stack scratch region. Its length is a separate 32-bit value at offset 80. -/
def cell (b j : Nat) : Word := .ofNat 64 (b+4*(j+1))
def topCell (b : Nat) : Word := .ofNat 64 (b+80)

def mixedBank (s : MachineState) (b top n r d i : Nat) := ∀ j<top,
  s.getWord32 (cell b j) = BitVec.ofNat 32 (lane (if j < i then n*r+d else n) j)

theorem cell_inc (b i : Nat) : cell b i+4=cell b (i+1) := by
  unfold cell
  rw [show b+4*(i+1+1)=(b+4*(i+1))+4 by omega]
  exact (BitVec.ofNat_add ..).symm

theorem top_valid (b : Nat) (al : b%8=0) (room : b<0xf00000) :
    accessValid (topCell b) 4=true := by
  simp [topCell,accessValid,rangeValid,MEMORY_BYTES];omega

theorem cell_valid (b j : Nat) (al : b%8=0) (room : b<0xf00000) (hj : j<19) :
    accessValid (cell b j) 4=true := scratch_valid b (j+1) al room (by omega)

theorem new_header (s : MachineState) (b i : Nat) (word : BitVec 32)
    (al : b%8=0) (room : b<0xf00000) (hi : i<19) :
    (s.setWord32 (cell b i) word).getWord32 (topCell b)=s.getWord32 (topCell b) := by
  apply read32_after_distinct
  · simp only [cell,BitVec.toNat_ofNat];omega
  · simp only [topCell,BitVec.toNat_ofNat];omega
  · intro E
    have H:=congrArg BitVec.toNat E
    simp only [cell,topCell,BitVec.toNat_ofNat] at H
    omega

theorem bank_advance (s t : MachineState) (b top n r d i : Nat)
    (al : b%8=0) (room : b<0xf00000) (cap : top≤19) (hi : i<top) (old : mixedBank s b top n r d i)
    (write : ∀q,t.getMem q=(s.setWord32 (cell b i) (.ofNat 32 (lane (n*r+d) i))).getMem q) :
    mixedBank t b top n r d (i+1) ∧ MemEqOutside [(b,b+80)] s t ∧
    t.getWord32 (topCell b)=s.getWord32 (topCell b) := by
  refine ⟨?_,?_,?_⟩
  · intro j hj
    rw [getWord32_congr _ _ write]
    by_cases same : j=i
    · subst j;rw [read_after_store32,if_pos (Nat.lt_succ_self _)]
    · have stay:=scratch_other b (i+1) (j+1) al room (by omega) (by omega) (by omega) s (.ofNat 32 (lane (n*r+d) i))
      rw [show (if j < i+1 then n*r+d else n)=(if j < i then n*r+d else n) by split_ifs <;> omega]
      exact stay.trans (old j hj)
  · intro q outside
    rw [write]
    exact scratch_store b (i+1) al room (by omega) s _ q outside
  · rw [getWord32_congr _ _ write]
    apply new_header _ _ _ _ al room (by omega)
#print axioms bank_advance
end ShrincsGolfCandidate.Caps2833.WirePackProof
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV F5Caps2833.Wire.Limbs
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

structure Cursor (v : Lane) (b top n r d i : Nat) (s : MachineState) : Prop where
  pc : s.pc = (if i < top then v.pc else v.pc+36)
  sp : s.getReg .x2 = BitVec.ofNat 64 (b-32)
  ptr : s.getReg v.pointer = cell b i
  index : s.getReg v.counter = BitVec.ofNat 64 i
  radix : s.getReg v.radixReg = BitVec.ofNat 64 r
  cin : s.getReg v.carryReg = BitVec.ofNat 64 (carry n r d i)
  length : s.getWord32 (topCell b) = BitVec.ofNat 32 top
  bank : mixedBank s b top n r d i

private theorem top_address (b : Nat) (lo : 32≤b) :
    BitVec.ofNat 64 (b-32)+112#64 = topCell b := by
  unfold topCell
  have E : b+80=(b-32)+112 := by omega
  rw [E]
  exact (BitVec.ofNat_add ..).symm

private theorem extend (n : Nat) (bound : n<2^32) :
    (BitVec.ofNat 32 n).zeroExtend 64=BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  omega

theorem advance (id : Fin 9) (b top n r d i : Nat) (s : MachineState)
    (lo : 32≤b) (room : b<0xf00000) (al : b%8=0) (cap : top≤19)
    (rad : r≤B) (small : d<r) (hi : i<top) (cur : Cursor (signature id) b top n r d i s) :
    let v := signature id
    Steps signImage s 9 12 (v.step s) ∧ Cursor v b top n r d (i+1) (v.step s) ∧
    RegsPreserved v.changes s (v.step s) ∧ MemEqOutside [(b,b+80)] s (v.step s) := by
  let v:=signature id
  let t:=v.step s
  have hdr : s.getReg .x2+112#64=topCell b := cur.sp ▸ top_address b lo
  have run := lane_run id s (by simpa only [if_pos hi] using cur.pc)
    (by rw [cur.ptr];exact cell_valid _ _ al room (by omega)) (by rw [hdr];exact top_valid _ al room)
  obtain ⟨c,p,idx,sz,mem,jump⟩:=lane_effect id s
  have regs:=lane_regs id s
  have ⟨staysp,stayr⟩:=legal_regs id
  have old := cur.bank i hi
  rw [if_neg (Nat.lt_irrefl _)] at old
  have LW : lane n i<B := Nat.mod_lt _ (by decide)
  have LW' : lane n i<2^32 := LW
  have CV:=carry_lt n r d i small
  have val : v.value s=BitVec.ofNat 64 (lane n i*r+carry n r d i) := by
    unfold Lane.value
    rw [cur.ptr,old,extend _ LW',cur.radix,cur.cin,←BitVec.ofNat_mul,←BitVec.ofNat_add]
  have room64:=(append_room rad LW CV).1
  have ⟨low,high⟩:=carry_step n r d i
  have VL : (v.value s).truncate 32=BitVec.ofNat 32 (lane (n*r+d) i) := by
    apply BitVec.eq_of_toNat_eq
    rw [val,BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt room64,BitVec.toNat_ofNat]
    exact low.trans (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0<B))).symm
  have VH : v.value s >>> 32=BitVec.ofNat 64 (carry n r d (i+1)) := by
    have H:=carry_lt n r d (i+1) small
    apply BitVec.eq_of_toNat_eq
    rw [val,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt room64,Nat.shiftRight_eq_div_pow,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by change carry n r d (i+1)<2^64;change r≤2^32 at rad;omega)]
    exact high
  have W : ∀q,t.getMem q=(s.setWord32 (cell b i) (BitVec.ofNat 32 (lane (n*r+d) i))).getMem q := by
    intro q;rw [show t.getMem q=(v.written s).getMem q from mem q]
    unfold Lane.written;rw [cur.ptr,VL]
  have ⟨bank,frame,length⟩:=bank_advance s t b top n r d i al room cap hi cur.bank W
  have afterTop : v.top s=BitVec.ofNat 64 top := by
    change ((v.written s).getWord32 (s.getReg .x2+112#64)).zeroExtend 64=_
    rw [hdr]
    have M := getWord32_congr (v.written s) t mem (topCell b)
    rw [←M,length,cur.length]
    exact extend top (by omega)
  have inc : s.getReg v.counter+1=BitVec.ofNat 64 (i+1) := by
    rw [cur.index];exact (BitVec.ofNat_add ..).symm
  have cmp : ((BitVec.ofNat 64 (i+1)).ult (BitVec.ofNat 64 top)=true) ↔ i+1<top := by
    change decide ((BitVec.ofNat 64 (i+1)).toNat<(BitVec.ofNat 64 top).toNat)=true ↔ _
    simp only [decide_eq_true_eq,BitVec.toNat_ofNat];omega
  refine ⟨run,⟨?_,(regs _ staysp).trans cur.sp,?_,idx.trans inc,(regs _ stayr).trans cur.radix,c.trans VH,
    length.trans cur.length,bank⟩,regs,frame⟩
  · change t.pc = _
    change t.pc = (if (s.getReg v.counter+1).ult (v.top s) then v.pc else v.pc+36) at jump
    rw [jump,inc,afterTop]
    simp only [cmp];rfl
  · exact p.trans ((congrArg (fun x : Word=>x+4) cur.ptr).trans (cell_inc b i))

theorem pass (id : Fin 9) (b top n r d : Nat) (lo : 32≤b) (room : b<0xf00000)
    (al : b%8=0) (cap : top≤19) (rad : r≤B) (small : d<r) (remaining i : Nat)
    (last : i+remaining=top) (s : MachineState) (cur : Cursor (signature id) b top n r d i s) :
    ∃ t,Steps signImage s (9*remaining) (12*remaining) t ∧ Cursor (signature id) b top n r d top t ∧
    RegsPreserved (signature id).changes s t ∧ MemEqOutside [(b,b+80)] s t := by
  induction remaining generalizing i s with
  | zero =>
    have E : i=top := by omega
    subst i
    exact ⟨s,Steps.refl _,cur,RegsPreserved.refl _ _,MemEqOutside.refl _ _⟩
  | succ k ih =>
    obtain ⟨a,next,regs,frame⟩:=advance id b top n r d i s lo room al cap rad small (by omega) cur
    obtain ⟨t,z,done,regs',frame'⟩:=ih (i+1) (by omega) _ next
    exact ⟨t,(a.trans z).of_eq (by omega) (by omega),done,fun reg h=>(regs' reg h).trans (regs reg h),frame.trans frame'⟩
#print axioms pass
end ShrincsGolfCandidate.Caps2833.WirePackProof
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV F5Caps2833.Wire.Limbs
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option exponentiation.threshold 4096

def limbsAt (s : MachineState) (b top n : Nat) := ∀ j<top,
  s.getWord32 (cell b j) = BitVec.ofNat 32 (lane n j)

def nextTop (n r d top : Nat) := if carry n r d top=0 then top else top+1

theorem carry_end (n r d top : Nat) (bounded : n<B^top) (rad : r≤B) (small : d<r) :
    carry n r d top=(n*r+d)/B^top ∧ carry n r d top=lane (n*r+d) top := by
  have E : carry n r d top=(n*r+d)/B^top := by simp [carry,Nat.mod_eq_of_lt bounded]
  exact ⟨E,by change _=(n*r+d)/B^top%B;rw [←E,Nat.mod_eq_of_lt ((carry_lt n r d top small).trans_le rad)]⟩

theorem length_after (n r d top : Nat) (fits : n<B^top) (previous : top≤19)
    (rad : r≤B) (small : d<r) (overall : n*r+d<2^587) :
    nextTop n r d top ≤ 19 ∧ (n*r+d)<B^(nextTop n r d top) := by
  have ⟨E,_⟩:=carry_end n r d top fits rad small
  have pos : 0<B^top := Nat.pow_pos (by decide : 0<B)
  have lt:=carry_lt n r d top small
  unfold nextTop
  split
  next q =>
    have zero := q.symm.trans E
    exact ⟨previous,(Nat.div_eq_zero_iff_lt pos).1 zero.symm⟩
  next nz =>
    constructor
    · by_contra! h
      have count : top=19 := by omega
      have P : 2^587≤B^top := by rw [count];decide +kernel
      exact nz (E.trans (Nat.div_eq_of_lt (overall.trans_le P)))
    · rw [pow_succ,Nat.mul_comm (B^top) B]
      rw [E] at lt
      exact (Nat.div_lt_iff_lt_mul pos).1 (lt.trans_le rad)

theorem group_pass_complete (s : MachineState) (b top n r d : Nat)
    (endbank : mixedBank s b top n r d top) : limbsAt s b top (n*r+d) := by
  intro j hj
  simpa only [if_pos hj] using endbank j hj

theorem push_word (s : MachineState) (b top n r d : Nat) (room : b<0xf00000) (al : b%8=0)
    (space : top<19) (old : limbsAt s b top (n*r+d)) (fits : n<B^top) (rad : r≤B) (small : d<r) :
    let a:=s.setWord32 (topCell b) (.ofNat 32 (top+1))
    let t:=a.setWord32 (cell b top) (.ofNat 32 (carry n r d top))
    limbsAt t b (top+1) (n*r+d) ∧ t.getWord32 (topCell b)=.ofNat 32 (top+1) := by
  dsimp only
  constructor
  · intro j hj
    by_cases same : j=top
    · subst j;rw [read_after_store32,(carry_end n r d top fits rad small).2]
    · have lt : j<top := by omega
      unfold cell
      rw [scratch_other b (top+1) (j+1) al room (by omega) (by omega) (by omega)]
      rw [read32_after_distinct]
      · exact old j lt
      · simp only [topCell,BitVec.toNat_ofNat];omega
      · simp only [cell,BitVec.toNat_ofNat];omega
      · intro e;have H:=congrArg BitVec.toNat e;simp only [cell,topCell,BitVec.toNat_ofNat] at H;omega
  · rw [new_header _ b top _ al room space,read_after_store32]
#print axioms length_after
#print axioms push_word
end ShrincsGolfCandidate.Caps2833.WirePackProof
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Push
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV F5Caps2833.Wire.Limbs
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

theorem header_at (b : Nat) (lo : 32≤b) : BitVec.ofNat 64 (b-32)+112#64 = topCell b := by
  unfold topCell
  have E : b+80=(b-32)+112 := by omega
  rw [E]
  exact (BitVec.ofNat_add ..).symm

theorem extend32 (n : Nat) (h : n<2^32) :
    (BitVec.ofNat 32 n).zeroExtend 64=BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  omega

/-- The exit register is the just-reloaded bank length on every executed multiply iteration. -/
theorem advanced_size (id : Fin 9) (b top n r d i : Nat) (s : MachineState) (lo : 32≤b) (cap : top≤19)
    (cur : Cursor (signature id) b top n r d i s)
    (done : Cursor (signature id) b top n r d (i+1) ((signature id).step s)) :
    ((signature id).step s).getReg (signature id).sizeReg=.ofNat 64 top := by
  let v:=signature id
  obtain ⟨_,_,_,sz,mem,_⟩:=lane_effect id s
  rw [sz]
  change ((v.written s).getWord32 (s.getReg .x2+112#64)).zeroExtend 64=_
  rw [cur.sp,header_at b lo,←getWord32_congr _ _ mem (topCell b),done.length]
  exact extend32 top (by omega)

/-- Full multiply pass with the exit-size contract needed by the two emitted carries stores.
An empty iteration range retains its caller's zero-length/existing-length register. -/
theorem pass (id : Fin 9) (b top n r d : Nat) (lo : 32≤b) (room : b<0xf00000) (al : b%8=0)
    (cap : top≤19) (rad : r≤B) (small : d<r) (remaining i : Nat) (last : i+remaining=top)
    (s : MachineState) (cur : Cursor (signature id) b top n r d i s)
    (empty : i=top → s.getReg (signature id).sizeReg=.ofNat 64 top) :
    ∃ t,Steps signImage s (9*remaining) (12*remaining) t ∧ Cursor (signature id) b top n r d top t ∧
      t.getReg (signature id).sizeReg=.ofNat 64 top ∧ RegsPreserved (signature id).changes s t ∧
      MemEqOutside [(b,b+80)] s t := by
  induction remaining generalizing i s with
  | zero =>
    have E:i=top:=by omega
    subst i
    exact ⟨_,Steps.refl _,cur,empty rfl,RegsPreserved.refl _ _,MemEqOutside.refl _ _⟩
  | succ k ih =>
    obtain ⟨step,next,regs,frame⟩:=advance id b top n r d i s lo room al cap rad small (by omega) cur
    have size:=advanced_size id b top n r d i s lo cap cur next
    obtain ⟨t,run,done,terminal,regs',frame'⟩:=ih (i+1) (by omega) _ next (fun _=>size)
    exact ⟨t,(step.trans run).of_eq (by omega) (by omega),done,terminal,
      fun reg h=>(regs' reg h).trans (regs reg h),frame.trans frame'⟩

#print axioms pass
end ShrincsGolfCandidate.Caps2833.WirePackProof.Push
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Push
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV F5Caps2833.Wire.Limbs
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
def writePC : Fin 9 → Word
  | 0 => 0x2bc4#64
  | 1 => 0x2c1c#64
  | 2 => 0x2c74#64
  | 3 => 0x2ccc#64
  | 4 => 0x2d24#64
  | 5 => 0x2d7c#64
  | 6 => 0x2dd4#64
  | 7 => 0x2e30#64
  | _ => 0x2ebc#64
def writeWords : Fin 9 → List (BitVec 32)
  | 0 => [0x001b0e93#32, 0x07d12823#32, 0x002b1b13#32, 0x016e0b33#32, 0x015b2023#32]
  | 1 => [0x001b0e93#32, 0x07d12823#32, 0x002b1b13#32, 0x016e0b33#32, 0x017b2023#32]
  | 2 => [0x001b0e93#32, 0x07d12823#32, 0x002b1b13#32, 0x016e0b33#32, 0x017b2023#32]
  | 3 => [0x001b0e93#32, 0x07d12823#32, 0x002b1b13#32, 0x016e0b33#32, 0x017b2023#32]
  | 4 => [0x001b8e93#32, 0x07d12823#32, 0x002b9b93#32, 0x017e0bb3#32, 0x015ba023#32]
  | 5 => [0x001b8e93#32, 0x07d12823#32, 0x002b9b93#32, 0x017e0bb3#32, 0x015ba023#32]
  | 6 => [0x001b8e93#32, 0x07d12823#32, 0x002b9b93#32, 0x017e0bb3#32, 0x015ba023#32]
  | 7 => [0x001c8e93#32, 0x07d12823#32, 0x002c9c93#32, 0x019e0cb3#32, 0x016ca023#32]
  | _ => [0x001d8e93#32, 0x07d12823#32, 0x002d9d93#32, 0x01be0db3#32, 0x018da023#32]
theorem write_code (id : Fin 9) : CodeAt signImage (writePC id) (writeWords id) := by
  fin_cases id
  · exact ShrincsGolfCandidate.Caps2833.Signer.Code.codeAt 1777 (writeWords 0) (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.Signer.Code.codeAt 1799 (writeWords 1) (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.Signer.Code.codeAt 1821 (writeWords 2) (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.Signer.Code.codeAt 1843 (writeWords 3) (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.Signer.Code.codeAt 1865 (writeWords 4) (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.Signer.Code.codeAt 1887 (writeWords 5) (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.Signer.Code.codeAt 1909 (writeWords 6) (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.Signer.Code.codeAt 1932 (writeWords 7) (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.Signer.Code.codeAt 1967 (writeWords 8) (by decide) (by decide +kernel)

def headerAddr (s : MachineState) := s.getReg .x2+112#64
def sizeValue (id : Fin 9) (s : MachineState) := s.getReg (signature id).sizeReg
def carryValue (id : Fin 9) (s : MachineState) := s.getReg (signature id).carryReg
def extraAddr (id : Fin 9) (s : MachineState) := s.getReg .x28+(sizeValue id s <<< (2 : Nat))
def headerStore (id : Fin 9) (s : MachineState) := s.setWord32 (headerAddr s) ((sizeValue id s+1#64).truncate 32)
def bothStores (id : Fin 9) (s : MachineState) := (headerStore id s).setWord32 (extraAddr id s) ((carryValue id s).truncate 32)

def w0 (_ : Fin 9) (s : MachineState) := s
def w1 (id : Fin 9) (s : MachineState) := (s.setReg .x29 (sizeValue id s+1#64)).setPC (s.pc+4)
def w2 (id : Fin 9) (s : MachineState) := ((w1 id s).setWord32 (headerAddr s) ((sizeValue id s+1#64).truncate 32)).setPC ((w1 id s).pc+4)
def w3 (id : Fin 9) (s : MachineState) := ((w2 id s).setReg (signature id).sizeReg (sizeValue id s <<< (2 : Nat))).setPC ((w2 id s).pc+4)
def w4 (id : Fin 9) (s : MachineState) := ((w3 id s).setReg (signature id).sizeReg (extraAddr id s)).setPC ((w3 id s).pc+4)
def w5 (id : Fin 9) (s : MachineState) := ((w4 id s).setWord32 (extraAddr id s) ((carryValue id s).truncate 32)).setPC ((w4 id s).pc+4)
def word0 (id : Fin 9) := ((writeWords id)[0]?).getD 0
theorem fetch0 (id : Fin 9) (s : MachineState) (p : s.pc = writePC id+.ofNat 64 0) :
    fetch signImage s=some (.base (.ADDI .x29 (signature id).sizeReg 1)) := by
  have h:=CodeAt.fetch_at (write_code id) 0 (word0 id) (by fin_cases id <;>rfl) s p
  exact h.trans (by fin_cases id <;>rfl)
theorem inner0 (id : Fin 9) (s : MachineState) (pc:s.pc=writePC id) :
    Steps signImage (w0 id s) 1 1 (w1 id s) := by
  have pos : (w0 id s).pc=writePC id+.ofNat 64 0 := by
    simpa only [w0,BitVec.add_zero] using pc
  refine Steps.step (fetch0 id _ pos) ?_ (Steps.refl _)
  rw [classify_sound (m:=(.alu .x29 .add (.reg (signature id).sizeReg) (.imm 1))) rfl]
  fin_cases id <;>rfl
def word1 (id : Fin 9) := ((writeWords id)[1]?).getD 0
theorem fetch1 (id : Fin 9) (s : MachineState) (p : s.pc = writePC id+.ofNat 64 4) :
    fetch signImage s=some (.base (.SW .x2 .x29 112)) := by
  have h:=CodeAt.fetch_at (write_code id) 1 (word1 id) (by fin_cases id <;>rfl) s p
  exact h.trans (by fin_cases id <;>rfl)
theorem inner1 (id : Fin 9) (s : MachineState) (pc:s.pc=writePC id) (valid : accessValid (headerAddr s) 4=true) :
    Steps signImage (w1 id s) 1 1 (w2 id s) := by
  have pos : (w1 id s).pc=writePC id+.ofNat 64 4 := by
    change (s.pc+4#64)=_
    rw [pc] <;>fin_cases id <;>rfl
  refine Steps.step (fetch1 id _ pos) ?_ (Steps.refl _)
  rw [classify_sound (m:=(.store .w .x2 .x29 112)) rfl]
  change (if accessValid (headerAddr s) 4 then some _ else none) = some _
  rw [valid] <;>rfl
def word2 (id : Fin 9) := ((writeWords id)[2]?).getD 0
theorem fetch2 (id : Fin 9) (s : MachineState) (p : s.pc = writePC id+.ofNat 64 8) :
    fetch signImage s=some (.base (.SLLI (signature id).sizeReg (signature id).sizeReg 2)) := by
  have h:=CodeAt.fetch_at (write_code id) 2 (word2 id) (by fin_cases id <;>rfl) s p
  exact h.trans (by fin_cases id <;>rfl)
theorem inner2 (id : Fin 9) (s : MachineState) (pc:s.pc=writePC id) :
    Steps signImage (w2 id s) 1 1 (w3 id s) := by
  have pos : (w2 id s).pc=writePC id+.ofNat 64 8 := by
    change ((s.pc+4#64)+4#64)=_
    rw [pc] <;>fin_cases id <;>rfl
  refine Steps.step (fetch2 id _ pos) ?_ (Steps.refl _)
  rw [classify_sound (m:=(.alu (signature id).sizeReg .sll (.reg (signature id).sizeReg) (.imm 2))) rfl]
  fin_cases id <;>rfl
def word3 (id : Fin 9) := ((writeWords id)[3]?).getD 0
theorem fetch3 (id : Fin 9) (s : MachineState) (p : s.pc = writePC id+.ofNat 64 12) :
    fetch signImage s=some (.base (.ADD (signature id).sizeReg .x28 (signature id).sizeReg)) := by
  have h:=CodeAt.fetch_at (write_code id) 3 (word3 id) (by fin_cases id <;>rfl) s p
  exact h.trans (by fin_cases id <;>rfl)
theorem inner3 (id : Fin 9) (s : MachineState) (pc:s.pc=writePC id) :
    Steps signImage (w3 id s) 1 1 (w4 id s) := by
  have pos : (w3 id s).pc=writePC id+.ofNat 64 12 := by
    change (((s.pc+4#64)+4#64)+4#64)=_
    rw [pc] <;>fin_cases id <;>rfl
  refine Steps.step (fetch3 id _ pos) ?_ (Steps.refl _)
  rw [classify_sound (m:=(.alu (signature id).sizeReg .add (.reg .x28) (.reg (signature id).sizeReg))) rfl]
  fin_cases id <;>rfl
def word4 (id : Fin 9) := ((writeWords id)[4]?).getD 0
theorem fetch4 (id : Fin 9) (s : MachineState) (p : s.pc = writePC id+.ofNat 64 16) :
    fetch signImage s=some (.base (.SW (signature id).sizeReg (signature id).carryReg 0)) := by
  have h:=CodeAt.fetch_at (write_code id) 4 (word4 id) (by fin_cases id <;>rfl) s p
  exact h.trans (by fin_cases id <;>rfl)
theorem inner4 (id : Fin 9) (s : MachineState) (pc:s.pc=writePC id) (valid : accessValid (extraAddr id s) 4=true) :
    Steps signImage (w4 id s) 1 1 (w5 id s) := by
  have pos : (w4 id s).pc=writePC id+.ofNat 64 16 := by
    change ((((s.pc+4#64)+4#64)+4#64)+4#64)=_
    rw [pc] <;>fin_cases id <;>rfl
  refine Steps.step (fetch4 id _ pos) ?_ (Steps.refl _)
  rw [classify_sound (m:=(.store .w (signature id).sizeReg (signature id).carryReg 0)) rfl]
  have address : (w4 id s).getReg (signature id).sizeReg=extraAddr id s := by
    fin_cases id <;>rfl
  have carry : (w4 id s).getReg (signature id).carryReg=carryValue id s := by
    fin_cases id <;>rfl
  simp only [Micro.exec,StoreKind.width,address,carry,StoreKind.write]
  rw [show extraAddr id s+(0 : Word)=extraAddr id s from BitVec.add_zero _,valid]
  rfl
theorem write (id : Fin 9) (s : MachineState) (pc:s.pc=writePC id)
    (header:accessValid (headerAddr s) 4=true) (cell:accessValid (extraAddr id s) 4=true) :
    Steps signImage s 5 5 (w5 id s) :=
  ((((inner0 id s pc).trans (inner1 id s pc header)).trans (inner2 id s pc)).trans (inner3 id s pc)).trans (inner4 id s pc cell)

theorem write_memory (id : Fin 9) (s : MachineState) : ∀a,(w5 id s).getMem a=(bothStores id s).getMem a := by
  intro a;fin_cases id <;>rfl

theorem write_frame (id : Fin 9) (s : MachineState) : RegsPreserved [.x29,(signature id).sizeReg] s (w5 id s) := by
  intro r h;fin_cases id <;> cases r <;>first | rfl | exact False.elim (h (by decide))

#print axioms write
#print axioms write_memory
end ShrincsGolfCandidate.Caps2833.WirePackProof.Push
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Push
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV F5Caps2833.Wire.Limbs
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
private theorem code_2bc0 : CodeAt signImage 0x2bc0#64 [0x000a8e63#32] :=
  Signer.Code.codeAt 1776 _ (by decide) (by decide +kernel)
theorem edge2bc0Zero (s : MachineState) (p:s.pc=0x2bc0#64) (guard:s.getReg .x21=0#64) :
    Steps signImage s 1 1 (s.setPC 0x2bdc#64) := by
  have hit:=CodeAt.fetch_at code_2bc0 0 0x000a8e63#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.branch .eq .x21 .x0 28#64)) rfl]
  have bare : (s.getReg .x21==0#64)=true := by rw [guard] <;>rfl
  change some (s.setPC (if (s.getReg .x21==0#64) then s.pc+28#64 else s.pc+4#64))=_
  rw [bare,p] <;>rfl
theorem edge2bc0Pos (s : MachineState) (p:s.pc=0x2bc0#64) (guard:s.getReg .x21≠0#64) :
    Steps signImage s 1 1 (s.setPC 0x2bc4#64) := by
  have hit:=CodeAt.fetch_at code_2bc0 0 0x000a8e63#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.branch .eq .x21 .x0 28#64)) rfl]
  have bare : (s.getReg .x21==0#64)=false := beq_eq_false_iff_ne.mpr guard
  change some (s.setPC (if (s.getReg .x21==0#64) then s.pc+28#64 else s.pc+4#64))=_
  rw [bare,p] <;>rfl
private theorem code_2bd8 : CodeAt signImage 0x2bd8#64 [0x07012b03#32] :=
  Signer.Code.codeAt 1782 _ (by decide) (by decide +kernel)
theorem edge2bd8 (s : MachineState) (p:s.pc=0x2bd8#64) (valid : accessValid (s.getReg .x2+112#64) 4=true) :
    Steps signImage s 1 1 ((s.setReg .x22 ((s.getWord32 (s.getReg .x2+112#64)).signExtend 64)).setPC 0x2bdc#64) := by
  have hit:=CodeAt.fetch_at code_2bd8 0 0x07012b03#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.load .w .x22 .x2 112#64)) rfl]
  change (if accessValid (s.getReg .x2+112#64) 4 then some _ else none)=some _
  rw [valid] <;>simp only [Bool.true_eq,if_true] <;>rw [p] <;>rfl
private theorem code_2c18 : CodeAt signImage 0x2c18#64 [0x000b8e63#32] :=
  Signer.Code.codeAt 1798 _ (by decide) (by decide +kernel)
theorem edge2c18Zero (s : MachineState) (p:s.pc=0x2c18#64) (guard:s.getReg .x23=0#64) :
    Steps signImage s 1 1 (s.setPC 0x2c34#64) := by
  have hit:=CodeAt.fetch_at code_2c18 0 0x000b8e63#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.branch .eq .x23 .x0 28#64)) rfl]
  have bare : (s.getReg .x23==0#64)=true := by rw [guard] <;>rfl
  change some (s.setPC (if (s.getReg .x23==0#64) then s.pc+28#64 else s.pc+4#64))=_
  rw [bare,p] <;>rfl
theorem edge2c18Pos (s : MachineState) (p:s.pc=0x2c18#64) (guard:s.getReg .x23≠0#64) :
    Steps signImage s 1 1 (s.setPC 0x2c1c#64) := by
  have hit:=CodeAt.fetch_at code_2c18 0 0x000b8e63#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.branch .eq .x23 .x0 28#64)) rfl]
  have bare : (s.getReg .x23==0#64)=false := beq_eq_false_iff_ne.mpr guard
  change some (s.setPC (if (s.getReg .x23==0#64) then s.pc+28#64 else s.pc+4#64))=_
  rw [bare,p] <;>rfl
private theorem code_2c30 : CodeAt signImage 0x2c30#64 [0x07012b03#32] :=
  Signer.Code.codeAt 1804 _ (by decide) (by decide +kernel)
theorem edge2c30 (s : MachineState) (p:s.pc=0x2c30#64) (valid : accessValid (s.getReg .x2+112#64) 4=true) :
    Steps signImage s 1 1 ((s.setReg .x22 ((s.getWord32 (s.getReg .x2+112#64)).signExtend 64)).setPC 0x2c34#64) := by
  have hit:=CodeAt.fetch_at code_2c30 0 0x07012b03#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.load .w .x22 .x2 112#64)) rfl]
  change (if accessValid (s.getReg .x2+112#64) 4 then some _ else none)=some _
  rw [valid] <;>simp only [Bool.true_eq,if_true] <;>rw [p] <;>rfl
private theorem code_2c70 : CodeAt signImage 0x2c70#64 [0x000b8e63#32] :=
  Signer.Code.codeAt 1820 _ (by decide) (by decide +kernel)
theorem edge2c70Zero (s : MachineState) (p:s.pc=0x2c70#64) (guard:s.getReg .x23=0#64) :
    Steps signImage s 1 1 (s.setPC 0x2c8c#64) := by
  have hit:=CodeAt.fetch_at code_2c70 0 0x000b8e63#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.branch .eq .x23 .x0 28#64)) rfl]
  have bare : (s.getReg .x23==0#64)=true := by rw [guard] <;>rfl
  change some (s.setPC (if (s.getReg .x23==0#64) then s.pc+28#64 else s.pc+4#64))=_
  rw [bare,p] <;>rfl
theorem edge2c70Pos (s : MachineState) (p:s.pc=0x2c70#64) (guard:s.getReg .x23≠0#64) :
    Steps signImage s 1 1 (s.setPC 0x2c74#64) := by
  have hit:=CodeAt.fetch_at code_2c70 0 0x000b8e63#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.branch .eq .x23 .x0 28#64)) rfl]
  have bare : (s.getReg .x23==0#64)=false := beq_eq_false_iff_ne.mpr guard
  change some (s.setPC (if (s.getReg .x23==0#64) then s.pc+28#64 else s.pc+4#64))=_
  rw [bare,p] <;>rfl
private theorem code_2c88 : CodeAt signImage 0x2c88#64 [0x07012b03#32] :=
  Signer.Code.codeAt 1826 _ (by decide) (by decide +kernel)
theorem edge2c88 (s : MachineState) (p:s.pc=0x2c88#64) (valid : accessValid (s.getReg .x2+112#64) 4=true) :
    Steps signImage s 1 1 ((s.setReg .x22 ((s.getWord32 (s.getReg .x2+112#64)).signExtend 64)).setPC 0x2c8c#64) := by
  have hit:=CodeAt.fetch_at code_2c88 0 0x07012b03#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.load .w .x22 .x2 112#64)) rfl]
  change (if accessValid (s.getReg .x2+112#64) 4 then some _ else none)=some _
  rw [valid] <;>simp only [Bool.true_eq,if_true] <;>rw [p] <;>rfl
private theorem code_2cc8 : CodeAt signImage 0x2cc8#64 [0x000b8e63#32] :=
  Signer.Code.codeAt 1842 _ (by decide) (by decide +kernel)
theorem edge2cc8Zero (s : MachineState) (p:s.pc=0x2cc8#64) (guard:s.getReg .x23=0#64) :
    Steps signImage s 1 1 (s.setPC 0x2ce4#64) := by
  have hit:=CodeAt.fetch_at code_2cc8 0 0x000b8e63#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.branch .eq .x23 .x0 28#64)) rfl]
  have bare : (s.getReg .x23==0#64)=true := by rw [guard] <;>rfl
  change some (s.setPC (if (s.getReg .x23==0#64) then s.pc+28#64 else s.pc+4#64))=_
  rw [bare,p] <;>rfl
theorem edge2cc8Pos (s : MachineState) (p:s.pc=0x2cc8#64) (guard:s.getReg .x23≠0#64) :
    Steps signImage s 1 1 (s.setPC 0x2ccc#64) := by
  have hit:=CodeAt.fetch_at code_2cc8 0 0x000b8e63#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.branch .eq .x23 .x0 28#64)) rfl]
  have bare : (s.getReg .x23==0#64)=false := beq_eq_false_iff_ne.mpr guard
  change some (s.setPC (if (s.getReg .x23==0#64) then s.pc+28#64 else s.pc+4#64))=_
  rw [bare,p] <;>rfl
private theorem code_2ce0 : CodeAt signImage 0x2ce0#64 [0x07012b03#32] :=
  Signer.Code.codeAt 1848 _ (by decide) (by decide +kernel)
theorem edge2ce0 (s : MachineState) (p:s.pc=0x2ce0#64) (valid : accessValid (s.getReg .x2+112#64) 4=true) :
    Steps signImage s 1 1 ((s.setReg .x22 ((s.getWord32 (s.getReg .x2+112#64)).signExtend 64)).setPC 0x2ce4#64) := by
  have hit:=CodeAt.fetch_at code_2ce0 0 0x07012b03#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.load .w .x22 .x2 112#64)) rfl]
  change (if accessValid (s.getReg .x2+112#64) 4 then some _ else none)=some _
  rw [valid] <;>simp only [Bool.true_eq,if_true] <;>rw [p] <;>rfl
private theorem code_2d20 : CodeAt signImage 0x2d20#64 [0x000a8e63#32] :=
  Signer.Code.codeAt 1864 _ (by decide) (by decide +kernel)
theorem edge2d20Zero (s : MachineState) (p:s.pc=0x2d20#64) (guard:s.getReg .x21=0#64) :
    Steps signImage s 1 1 (s.setPC 0x2d3c#64) := by
  have hit:=CodeAt.fetch_at code_2d20 0 0x000a8e63#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.branch .eq .x21 .x0 28#64)) rfl]
  have bare : (s.getReg .x21==0#64)=true := by rw [guard] <;>rfl
  change some (s.setPC (if (s.getReg .x21==0#64) then s.pc+28#64 else s.pc+4#64))=_
  rw [bare,p] <;>rfl
theorem edge2d20Pos (s : MachineState) (p:s.pc=0x2d20#64) (guard:s.getReg .x21≠0#64) :
    Steps signImage s 1 1 (s.setPC 0x2d24#64) := by
  have hit:=CodeAt.fetch_at code_2d20 0 0x000a8e63#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.branch .eq .x21 .x0 28#64)) rfl]
  have bare : (s.getReg .x21==0#64)=false := beq_eq_false_iff_ne.mpr guard
  change some (s.setPC (if (s.getReg .x21==0#64) then s.pc+28#64 else s.pc+4#64))=_
  rw [bare,p] <;>rfl
private theorem code_2d38 : CodeAt signImage 0x2d38#64 [0x07012b83#32] :=
  Signer.Code.codeAt 1870 _ (by decide) (by decide +kernel)
theorem edge2d38 (s : MachineState) (p:s.pc=0x2d38#64) (valid : accessValid (s.getReg .x2+112#64) 4=true) :
    Steps signImage s 1 1 ((s.setReg .x23 ((s.getWord32 (s.getReg .x2+112#64)).signExtend 64)).setPC 0x2d3c#64) := by
  have hit:=CodeAt.fetch_at code_2d38 0 0x07012b83#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.load .w .x23 .x2 112#64)) rfl]
  change (if accessValid (s.getReg .x2+112#64) 4 then some _ else none)=some _
  rw [valid] <;>simp only [Bool.true_eq,if_true] <;>rw [p] <;>rfl
private theorem code_2d78 : CodeAt signImage 0x2d78#64 [0x000a8e63#32] :=
  Signer.Code.codeAt 1886 _ (by decide) (by decide +kernel)
theorem edge2d78Zero (s : MachineState) (p:s.pc=0x2d78#64) (guard:s.getReg .x21=0#64) :
    Steps signImage s 1 1 (s.setPC 0x2d94#64) := by
  have hit:=CodeAt.fetch_at code_2d78 0 0x000a8e63#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.branch .eq .x21 .x0 28#64)) rfl]
  have bare : (s.getReg .x21==0#64)=true := by rw [guard] <;>rfl
  change some (s.setPC (if (s.getReg .x21==0#64) then s.pc+28#64 else s.pc+4#64))=_
  rw [bare,p] <;>rfl
theorem edge2d78Pos (s : MachineState) (p:s.pc=0x2d78#64) (guard:s.getReg .x21≠0#64) :
    Steps signImage s 1 1 (s.setPC 0x2d7c#64) := by
  have hit:=CodeAt.fetch_at code_2d78 0 0x000a8e63#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.branch .eq .x21 .x0 28#64)) rfl]
  have bare : (s.getReg .x21==0#64)=false := beq_eq_false_iff_ne.mpr guard
  change some (s.setPC (if (s.getReg .x21==0#64) then s.pc+28#64 else s.pc+4#64))=_
  rw [bare,p] <;>rfl
end ShrincsGolfCandidate.Caps2833.WirePackProof.Push
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Push
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV F5Caps2833.Wire.Limbs
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
private theorem code_2d90 : CodeAt signImage 0x2d90#64 [0x07012b83#32] :=
  Signer.Code.codeAt 1892 _ (by decide) (by decide +kernel)
theorem edge2d90 (s : MachineState) (p:s.pc=0x2d90#64) (valid : accessValid (s.getReg .x2+112#64) 4=true) :
    Steps signImage s 1 1 ((s.setReg .x23 ((s.getWord32 (s.getReg .x2+112#64)).signExtend 64)).setPC 0x2d94#64) := by
  have hit:=CodeAt.fetch_at code_2d90 0 0x07012b83#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.load .w .x23 .x2 112#64)) rfl]
  change (if accessValid (s.getReg .x2+112#64) 4 then some _ else none)=some _
  rw [valid] <;>simp only [Bool.true_eq,if_true] <;>rw [p] <;>rfl
private theorem code_2dd0 : CodeAt signImage 0x2dd0#64 [0x000a8e63#32] :=
  Signer.Code.codeAt 1908 _ (by decide) (by decide +kernel)
theorem edge2dd0Zero (s : MachineState) (p:s.pc=0x2dd0#64) (guard:s.getReg .x21=0#64) :
    Steps signImage s 1 1 (s.setPC 0x2dec#64) := by
  have hit:=CodeAt.fetch_at code_2dd0 0 0x000a8e63#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.branch .eq .x21 .x0 28#64)) rfl]
  have bare : (s.getReg .x21==0#64)=true := by rw [guard] <;>rfl
  change some (s.setPC (if (s.getReg .x21==0#64) then s.pc+28#64 else s.pc+4#64))=_
  rw [bare,p] <;>rfl
theorem edge2dd0Pos (s : MachineState) (p:s.pc=0x2dd0#64) (guard:s.getReg .x21≠0#64) :
    Steps signImage s 1 1 (s.setPC 0x2dd4#64) := by
  have hit:=CodeAt.fetch_at code_2dd0 0 0x000a8e63#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.branch .eq .x21 .x0 28#64)) rfl]
  have bare : (s.getReg .x21==0#64)=false := beq_eq_false_iff_ne.mpr guard
  change some (s.setPC (if (s.getReg .x21==0#64) then s.pc+28#64 else s.pc+4#64))=_
  rw [bare,p] <;>rfl
private theorem code_2de8 : CodeAt signImage 0x2de8#64 [0x07012b83#32] :=
  Signer.Code.codeAt 1914 _ (by decide) (by decide +kernel)
theorem edge2de8 (s : MachineState) (p:s.pc=0x2de8#64) (valid : accessValid (s.getReg .x2+112#64) 4=true) :
    Steps signImage s 1 1 ((s.setReg .x23 ((s.getWord32 (s.getReg .x2+112#64)).signExtend 64)).setPC 0x2dec#64) := by
  have hit:=CodeAt.fetch_at code_2de8 0 0x07012b83#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.load .w .x23 .x2 112#64)) rfl]
  change (if accessValid (s.getReg .x2+112#64) 4 then some _ else none)=some _
  rw [valid] <;>simp only [Bool.true_eq,if_true] <;>rw [p] <;>rfl
private theorem code_2e28 : CodeAt signImage 0x2e28#64 [0x01d00a93#32] :=
  Signer.Code.codeAt 1930 _ (by decide) (by decide +kernel)
theorem edge2e28 (s : MachineState) (p:s.pc=0x2e28#64) :
    Steps signImage s 1 1 ((s.setReg .x21 (29#64)).setPC 0x2e2c#64) := by
  have hit:=CodeAt.fetch_at code_2e28 0 0x01d00a93#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.alu .x21 .add (.reg .x0) (.imm 29#64))) rfl]
  change some ((s.setReg .x21 (s.getReg .x0+29#64)).setPC (s.pc+4#64))=_
  rw [p] <;>rfl
private theorem code_2e2c : CodeAt signImage 0x2e2c#64 [0x000b0c63#32] :=
  Signer.Code.codeAt 1931 _ (by decide) (by decide +kernel)
theorem edge2e2cZero (s : MachineState) (p:s.pc=0x2e2c#64) (guard:s.getReg .x22=0#64) :
    Steps signImage s 1 1 (s.setPC 0x2e44#64) := by
  have hit:=CodeAt.fetch_at code_2e2c 0 0x000b0c63#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.branch .eq .x22 .x0 24#64)) rfl]
  have bare : (s.getReg .x22==0#64)=true := by rw [guard] <;>rfl
  change some (s.setPC (if (s.getReg .x22==0#64) then s.pc+24#64 else s.pc+4#64))=_
  rw [bare,p] <;>rfl
theorem edge2e2cPos (s : MachineState) (p:s.pc=0x2e2c#64) (guard:s.getReg .x22≠0#64) :
    Steps signImage s 1 1 (s.setPC 0x2e30#64) := by
  have hit:=CodeAt.fetch_at code_2e2c 0 0x000b0c63#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.branch .eq .x22 .x0 24#64)) rfl]
  have bare : (s.getReg .x22==0#64)=false := beq_eq_false_iff_ne.mpr guard
  change some (s.setPC (if (s.getReg .x22==0#64) then s.pc+24#64 else s.pc+4#64))=_
  rw [bare,p] <;>rfl
private theorem code_2eac : CodeAt signImage 0x2eac#64 [0x000c1863#32] :=
  Signer.Code.codeAt 1963 _ (by decide) (by decide +kernel)
theorem edge2eacZero (s : MachineState) (p:s.pc=0x2eac#64) (guard:s.getReg .x24=0#64) :
    Steps signImage s 1 1 (s.setPC 0x2eb0#64) := by
  have hit:=CodeAt.fetch_at code_2eac 0 0x000c1863#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.branch .ne .x24 .x0 16#64)) rfl]
  have bare : (s.getReg .x24==0#64)=true := by rw [guard] <;>rfl
  change some (s.setPC (if !(s.getReg .x24==0#64) then s.pc+16#64 else s.pc+4#64))=_
  rw [bare,p] <;>rfl
theorem edge2eacPos (s : MachineState) (p:s.pc=0x2eac#64) (guard:s.getReg .x24≠0#64) :
    Steps signImage s 1 1 (s.setPC 0x2ebc#64) := by
  have hit:=CodeAt.fetch_at code_2eac 0 0x000c1863#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.branch .ne .x24 .x0 16#64)) rfl]
  have bare : (s.getReg .x24==0#64)=false := beq_eq_false_iff_ne.mpr guard
  change some (s.setPC (if !(s.getReg .x24==0#64) then s.pc+16#64 else s.pc+4#64))=_
  rw [bare,p] <;>rfl
private theorem code_2eb0 : CodeAt signImage 0x2eb0#64 [0xfa9ff06f#32] :=
  Signer.Code.codeAt 1964 _ (by decide) (by decide +kernel)
theorem edge2eb0 (s : MachineState) (p:s.pc=0x2eb0#64) :
    Steps signImage s 1 1 (s.setPC 0x2e58#64) := by
  have hit:=CodeAt.fetch_at code_2eb0 0 0xfa9ff06f#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.jal .x0 18446744073709551528#64)) rfl]
  change some ((s.setReg .x0 (s.pc+4#64)).setPC (s.pc+18446744073709551528#64))=_
  rw [p] <;>rfl
private theorem code_2eb4 : CodeAt signImage 0x2eb4#64 [0x00000d93#32] :=
  Signer.Code.codeAt 1965 _ (by decide) (by decide +kernel)
theorem edge2eb4 (s : MachineState) (p:s.pc=0x2eb4#64) :
    Steps signImage s 1 1 ((s.setReg .x27 (0#64)).setPC 0x2eb8#64) := by
  have hit:=CodeAt.fetch_at code_2eb4 0 0x00000d93#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.alu .x27 .add (.reg .x0) (.imm 0#64))) rfl]
  change some ((s.setReg .x27 (s.getReg .x0+0#64)).setPC (s.pc+4#64))=_
  rw [p] <;>rfl
private theorem code_2eb8 : CodeAt signImage 0x2eb8#64 [0xfa0c00e3#32] :=
  Signer.Code.codeAt 1966 _ (by decide) (by decide +kernel)
theorem edge2eb8Zero (s : MachineState) (p:s.pc=0x2eb8#64) (guard:s.getReg .x24=0#64) :
    Steps signImage s 1 1 (s.setPC 0x2e58#64) := by
  have hit:=CodeAt.fetch_at code_2eb8 0 0xfa0c00e3#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.branch .eq .x24 .x0 18446744073709551520#64)) rfl]
  have bare : (s.getReg .x24==0#64)=true := by rw [guard] <;>rfl
  change some (s.setPC (if (s.getReg .x24==0#64) then s.pc+18446744073709551520#64 else s.pc+4#64))=_
  rw [bare,p] <;>rfl
theorem edge2eb8Pos (s : MachineState) (p:s.pc=0x2eb8#64) (guard:s.getReg .x24≠0#64) :
    Steps signImage s 1 1 (s.setPC 0x2ebc#64) := by
  have hit:=CodeAt.fetch_at code_2eb8 0 0xfa0c00e3#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.branch .eq .x24 .x0 18446744073709551520#64)) rfl]
  have bare : (s.getReg .x24==0#64)=false := beq_eq_false_iff_ne.mpr guard
  change some (s.setPC (if (s.getReg .x24==0#64) then s.pc+18446744073709551520#64 else s.pc+4#64))=_
  rw [bare,p] <;>rfl
private theorem code_2ed0 : CodeAt signImage 0x2ed0#64 [0xf89ff06f#32] :=
  Signer.Code.codeAt 1972 _ (by decide) (by decide +kernel)
theorem edge2ed0 (s : MachineState) (p:s.pc=0x2ed0#64) :
    Steps signImage s 1 1 (s.setPC 0x2e58#64) := by
  have hit:=CodeAt.fetch_at code_2ed0 0 0xf89ff06f#32 rfl s (by simpa using p)
  refine Steps.step hit ?_ (Steps.refl _)
  rw [classify_sound (m:=(.jal .x0 18446744073709551496#64)) rfl]
  change some ((s.setReg .x0 (s.pc+4#64)).setPC (s.pc+18446744073709551496#64))=_
  rw [p] <;>rfl
end ShrincsGolfCandidate.Caps2833.WirePackProof.Push
end
