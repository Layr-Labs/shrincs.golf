import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Arithmetic
import ShrincsGolfCandidate.Caps2833.Verify.ForestOuterCode
import ShrincsGolfCandidate.Caps2833.Verify.ForestOuterFrame
import ShrincsGolfCandidate.Caps2833.Verify.CarryMath
import ShrincsGolfCandidate.Caps2833.Verify.CarryControl

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Verify.Carry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open WotsRank.Machine Logical Parameters
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
abbrev htSP:Word:=0xdffe70#64
def countAt (r:Bool) (l:Fin 4):=address (layerCount_offset+16*layer r l)
def ddAt (r:Bool) (l:Fin 4):=address (DD_offset+4*layer r l)
structure TableInputs (s:MachineState) (r:Bool) (l:Fin 4) : Prop where
 stack : s.getReg .x2=htSP
 countTable:s.getMem (htSP+24#64)=0xffc578#64
 countIndex:s.getReg .x14=.ofNat 64 (16*layer r l)
 routeOffset:s.getMem (htSP+104#64)=if r then 16#64 else 0#64
 digitOffset:s.getReg .x6=.ofNat 64 (4*l.val)
 readonly:Initial.ReadOnly s

theorem offsets (r:Bool) (l:Fin 4) :
  0xffc578#64+BitVec.ofNat 64 (16*layer r l)=countAt r l ∧
  countAt r l+8#64=address (layerCount_offset+16*layer r l+8) ∧
  (0xffc554#64+(if r then 16#64 else 0#64))+.ofNat 64 (4*l.val)=ddAt r l ∧
  accessValid (countAt r l) 8=true ∧ accessValid (countAt r l+8#64) 8=true ∧ accessValid (ddAt r l) 4=true ∧
  16337216≤(countAt r l).toNat ∧ 16337216≤(alignToDword (ddAt r l)).toNat := by
  cases r <;>fin_cases l <;> decide +kernel

theorem counts (s:MachineState) (r:Bool) (l:Fin 4) (rom:Initial.ReadOnly s) :
  pairNat (s.getMem (countAt r l)) (s.getMem (countAt r l+8#64))=(params r l.val).words :=by
  have actual:=(layout_loaded rom r l).2.2.2.1
  rw [(offsets r l).2.1]
  simpa only [pairNat,countAt,Nat.add_comm,Nat.mul_comm] using actual

theorem count_loads (s:MachineState) (p:s.pc=0x16c4#64) (r:Bool) (l:Fin 4) (a:TableInputs s r l):
  Steps verifyImage s 12 12 (b16c4 s) ∧ (b16c4 s).pc=0x16f4#64 ∧
  pairNat ((b16c4 s).getReg .x15) ((b16c4 s).getReg .x16)=(params r l.val).words ∧
  (b16c4 s).getReg .x14=ddAt r l :=by
  have adr:s.getMem (s.getReg .x2+24#64)+s.getReg .x14=countAt r l:=by rw [a.stack,a.countTable,a.countIndex,(offsets r l).1]
  have t:=b16c4_steps s p (by
    simp only [Result.obligs,b16c4Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,a.stack,a.countTable,a.countIndex]
    cases r <;>fin_cases l <;>decide +kernel)
  have low:(b16c4 s).getReg .x15=s.getMem (countAt r l):=by
    simp only [b16c4,Result.toState_getReg,b16c4Sym.res,E.eval,BinOp.eval,RegFile.get,adr]
  have up:(b16c4 s).getReg .x16=s.getMem (countAt r l+8#64):=by
    simp only [b16c4,Result.toState_getReg,b16c4Sym.res,E.eval,BinOp.eval,RegFile.get,adr]
  have dv:(b16c4 s).getReg .x14=ddAt r l:=by
    simp only [b16c4,Result.toState_getReg,b16c4Sym.res,E.eval,BinOp.eval,RegFile.get,a.stack,a.routeOffset,a.digitOffset]
    cases r <;>fin_cases l <;>rfl
  exact ⟨t,rfl,by rw [low,up,counts _ _ _ a.readonly],dv⟩

#print axioms count_loads
end ShrincsGolfCandidate.Caps2833.Verify.Carry
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.Carry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open WotsRank.Machine Logical Parameters
set_option autoImplicit false
set_option maxHeartbeats 650000

private theorem inc0 (p : Word) : p+signExtend12 0#12=p := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,show (signExtend12 0#12).toNat=0 from rfl,Nat.add_zero,Nat.mod_eq_of_lt p.isLt]

theorem radix_load (s : MachineState) (p:s.pc=0x16f4#64) (r:Bool) (l:Fin 4)
    (addr:s.getReg .x14=ddAt r l) (rom:Initial.ReadOnly s) :
    Steps verifyImage s 1 1 (b16f4 s) ∧ (b16f4 s).pc=0x16f8#64 ∧
    (b16f4 s).getReg .x14=.ofNat 64 (params r l.val).divisor ∧
    (∀ a,(b16f4 s).getMem a=s.getMem a) :=by
  obtain ⟨_,_,_,_,_,ok,_,_⟩:=offsets r l
  obtain ⟨_,_,actual,_⟩:=layout_loaded rom r l
  have above:0<(params r l.val).divisor ∧ (params r l.val).divisor≤2^16:=
    ⟨(CarryMath.layer_bounds r l).2.1,(CarryMath.layer_bounds r l).2.2.1⟩
  have val:s.getWord32 (ddAt r l)=.ofNat 32 (params r l.val).divisor:=by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact actual
  have signed : (BitVec.ofNat 32 (params r l.val).divisor).signExtend 64=.ofNat 64 (params r l.val).divisor :=by
    cases r <;>fin_cases l <;>rfl
  refine ⟨b16f4_steps s p (by rw [inc0,addr];exact ok),?_,?_,fun _=>rfl⟩
  · change s.pc+4#64=_;rw [p];rfl
  · change (s.getWord32 (s.getReg .x14+signExtend12 0#12)).signExtend 64=_
    rw [inc0,addr,val,signed]

theorem prepare (s:MachineState) (p:s.pc=0x16f4#64) (r:Bool) (l:Fin 4)
    (addr:s.getReg .x14=ddAt r l) (rom:Initial.ReadOnly s)
    (positive:0<pairNat (s.getReg .x11) (s.getReg .x12)) :
    let t:=b16f8 (b16f4 s)
    Steps verifyImage s 8 8 t ∧ t.pc=0x1748#64 ∧ t.getReg .x17=15#64 ∧
    t.getReg .x14=.ofNat 64 (params r l.val).divisor ∧
    pairNat (t.getReg .x11) (t.getReg .x12)=pairNat (s.getReg .x11) (s.getReg .x12)-1 ∧
    (∀ a,t.getMem a=s.getMem a) :=by
  obtain ⟨step,branch,radix,kept⟩:=radix_load s p r l addr rom
  have D:((b16f4 s).getReg .x14).toNat≤65536:=by
    rw [radix,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
    · exact (CarryMath.layer_bounds r l).2.2.1
    · have h:=(CarryMath.layer_bounds r l).2.2.1;omega
  obtain ⟨last,reached,iter,rest,frame⟩:=last_steps (b16f4 s) branch D positive
  exact ⟨step.trans last,reached,iter,radix,rest,fun a=>(frame a).trans (kept a)⟩

#print axioms prepare
end ShrincsGolfCandidate.Caps2833.Verify.Carry
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.Carry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open WotsRank.Machine
set_option autoImplicit false
set_option maxHeartbeats 650000

abbrev countState (s:MachineState):=b16c4 s
abbrev scanStart (s:MachineState):=b16f8 (b16f4 (countState s))
def prepareWrites:List Reg:=[.x5,.x6,.x7,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x28,.x29]
def stores (s:MachineState) (a:Word) := if a=htSP+96#64 then s.getReg .x6 else
  if a=htSP+64#64 then s.getReg .x16 else if a=htSP+56#64 then s.getReg .x17 else s.getMem a

theorem count_frame (s:MachineState) (ss:s.getReg .x2=htSP) (a:Word) :
  (countState s).getMem a=stores s a:=by
  simp only [countState,b16c4,Result.toState_getMem,b16c4Sym.res,memEval,Addr.eval,E.eval,BinOp.eval,ss,stores]

theorem prepare_regs (s:MachineState) : RegsPreserved prepareWrites s (scanStart s) :=by
  have a (v:MachineState):RegsPreserved prepareWrites v (b16c4 v):=by intro k hk;cases k <;>first | exact False.elim (hk (by decide)) | rfl
  have b (v:MachineState):RegsPreserved prepareWrites v (b16f4 v):=by intro k hk;cases k <;>first | exact False.elim (hk (by decide)) | rfl
  have c (v:MachineState):RegsPreserved prepareWrites v (b16f8 v):=by intro k hk;cases k <;>first | exact False.elim (hk (by decide)) | rfl
  exact fun k hk=>(c _ k hk).trans ((b _ k hk).trans (a s k hk))

theorem accepted_run (s:MachineState) (pc:s.pc=0x16c4#64) (r:Bool) (l:Fin 4)
    (env:TableInputs s r l) (one:s.getReg .x8=1#64) (endWord:s.getReg .x22=minusOne)
    (zero:s.getReg .x13=0#64) (val:Nat)
    (before:rest s=val) (positive:0<val) (upper:val≤(params r l.val).words*(params r l.val).divisor) :
  ∃ (n:Nat) (t:MachineState) (carry rank:Nat), n≤452 ∧ Steps verifyImage s n n t ∧
    t.pc=0x178c#64 ∧ readRank (params r l.val) val=some (carry,rank) ∧
    carry<(params r l.val).divisor ∧ rank<(params r l.val).words ∧
    t.getReg .x13=.ofNat 64 carry ∧ rest t=rank ∧ t.getReg .x14=.ofNat 64 (params r l.val).divisor ∧
    RegsPreserved prepareWrites s t ∧ (∀a,t.getMem a=stores s a) :=by
  let a:=countState s
  let u:=scanStart s
  let z:=params r l.val
  obtain ⟨step,branch,words,dd⟩:=count_loads s pc r l env
  have ro:Initial.ReadOnly a:=env.readonly.preserve (fun q high=>by
    rw [count_frame s env.stack]
    have no (o:Word) (h:(htSP+o).toNat<16337216):q≠htSP+o:=by intro e;rw [e] at high;omega
    unfold stores;rw [if_neg (no _ (by decide)),if_neg (no _ (by decide)),if_neg (no _ (by decide))])
  have va:pairNat (a.getReg .x11) (a.getReg .x12)=val:=before
  obtain ⟨prep,start,iter,rad,rem,frame⟩:=prepare a branch r l dd ro (va ▸ positive)
  have w:pairNat (u.getReg .x15) (u.getReg .x16)=z.words:=words
  have st:Environment u (u.getReg .x15) (u.getReg .x16):=⟨rfl,rfl,one,endWord⟩
  have safe:pairNat (u.getReg .x15) (u.getReg .x16)*2^15<2^128:=by rw [w];exact (CarryMath.layer_bounds r l).2.2.2
  have init:u.getReg .x13=BitVec.ofNat 64 (0*2^16):=zero
  have rest0:rest u=val-1:=rem.trans (congrArg (fun x=>x-1) va)
  obtain ⟨fee,t,_,bound,loop,exit,_,regs,mem,q,rr⟩:=scan_run 16 u _ _ 0 (val-1) st (by decide) safe
    (by decide) start iter init rest0
  rw [w,show 0*2^16=0 from rfl] at q rr
  obtain ⟨read,carry,rank⟩:=CarryMath.accepted r l val positive upper
  let result:=CarryMath.scan z.words 16 (val-1) 0
  have allmem (p:Word):t.getMem p=stores s p:=(mem p).trans ((frame p).trans (count_frame s env.stack p))
  refine ⟨20+fee,t,result.1,result.2,by omega,(step.trans prep).trans loop,exit,read,carry,rank,q,rr,
    (regs _ (by decide)).trans rad,?_,allmem⟩
  intro k hk
  have subset:k∉writes:=by cases k <;>simp [prepareWrites,writes] at *
  exact (regs k subset).trans (prepare_regs s k hk)
#print axioms accepted_run
end ShrincsGolfCandidate.Caps2833.Verify.Carry
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.DigestGuard
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open WotsRank.Machine Parameters Logical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
abbrev sp : Word := 0xdffe70#64
def limitAddr (r : Bool) (l : Fin 4) := address (layerLimit_offset+16*layer r l)
private theorem locate : ∀r l,
  let lay := BitVec.ofNat 64 l.val ||| (if r then 4#64 else 0#64)
  0xffc5f8#64+(lay <<< 4)=limitAddr r l ∧
  accessValid (limitAddr r l) 8=true ∧ accessValid (limitAddr r l+8#64) 8=true ∧
  limitAddr r l+8#64=address (layerLimit_offset+16*layer r l+8) := by
  intro r l;cases r <;> fin_cases l <;> decide +kernel

theorem limit_value (s : MachineState) (ro : Initial.ReadOnly s) (r : Bool) (l : Fin 4) :
    pairNat (s.getMem (limitAddr r l)) (s.getMem (limitAddr r l+8#64)) =
      (params r l.val).words*(params r l.val).divisor := by
  have p :=(layout_loaded ro r l).2.2.2.2.1
  unfold pairNat
  rw [(locate r l).2.2.2]
  simpa only [limitAddr,Nat.add_comm,Nat.mul_comm] using p

private theorem or_zero (a b : Word) :
    (a|||b==0#64)=decide (pairNat a b=0) := by
  have az:a=0#64 ↔ a.toNat=0 := ⟨congrArg BitVec.toNat,fun x=>BitVec.eq_of_toNat_eq x⟩
  have bz:b=0#64 ↔ b.toNat=0 := ⟨congrArg BitVec.toNat,fun x=>BitVec.eq_of_toNat_eq x⟩
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq]
  rw [BitVec.or_eq_zero_iff,az,bz]
  unfold pairNat;omega

theorem check0 (s : MachineState) (pc:s.pc=0x1684#64) :
    Steps verifyImage s 2 2 (b1684 s) ∧ (b1684 s).pc=
      (if pairNat (s.getReg .x11) (s.getReg .x12)=0 then 0x1a2c#64 else 0x168c#64) := by
  refine ⟨b1684_steps s pc (by trivial),?_⟩
  change (if (s.getReg .x11|||s.getReg .x12)==0#64 then _ else _)=_
  rw [or_zero]
  simp only [decide_eq_true_eq,E.eval]

structure Layout (s : MachineState) (r : Bool) (l : Fin 4) : Prop where
  stack : s.getReg .x2=sp
  row : s.getReg .x30=.ofNat 64 l.val
  route : s.getMem (sp+32#64)=(if r then 4#64 else 0#64)
  readonly : Initial.ReadOnly s

theorem compare (s : MachineState) (pc:s.pc=0x168c#64) {r : Bool} {l : Fin 4}
    (i : Layout s r l) :
    ∃ (n : Nat) (t : MachineState), n≤11 ∧ Steps verifyImage s n n t ∧
      t.pc=(if pairNat (s.getReg .x11) (s.getReg .x12)≤(params r l.val).words*(params r l.val).divisor
        then 0x16c4#64 else 0x1a2c#64) ∧ (∀a,t.getMem a=s.getMem a) := by
  let addr:=limitAddr r l
  let u:=b168c s
  obtain ⟨equalAddr,v0,v1,_⟩:=locate r l
  have access:0xffc5f8#64+((s.getReg .x30|||s.getMem (s.getReg .x2+32#64)) <<< 4)=addr:=by
    rw [i.stack,i.route,i.row,equalAddr]
  have spWord:s.getMem (s.getReg .x2+32#64)=(if r then 4#64 else 0#64):=by rw [i.stack,i.route]
  have first:=b168c_steps s pc (by
    simp only [Result.obligs,b168cSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      i.row,spWord,i.stack,i.route]
    fin_cases l <;> cases r <;> decide +kernel)
  have read:u.getReg .x15=s.getMem (addr+8#64):=by
    simp only [u,b168c,Result.toState_getReg,b168cSym.res,RegFile.get,E.eval,BinOp.eval,
      i.row,spWord,i.stack,i.route]
    apply congrArg s.getMem
    fin_cases l <;> cases r <;>rfl
  have ptr:u.getReg .x13=addr:=by
    simp only [u,b168c,Result.toState_getReg,b168cSym.res,RegFile.get,E.eval,BinOp.eval,
      i.row,spWord,i.stack,i.route]
    fin_cases l <;> cases r <;>rfl
  have whereAt:u.pc=(if s.getReg .x12==s.getMem (addr+8#64) then 0x16b8#64 else 0x16ac#64):=by
    change (if s.getReg .x12==u.getReg .x15 then _ else _)=_
    rw [read];rfl
  have target:=limit_value s i.readonly r l
  rw [←target]
  have gt:=pair_lt (s.getMem addr) (s.getMem (addr+8#64)) (s.getReg .x11) (s.getReg .x12)
  by_cases eq:s.getReg .x12=s.getMem (addr+8#64)
  · have go:u.pc=0x16b8#64:=by simpa [eq] using whereAt
    have va:accessValid addr 8=true:=v0
    have q:=b16b8_steps u go (by simp [Result.obligs,b16b8Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr,va])
    refine ⟨11,b16b8 u,by decide,first.trans q,?_,fun _=>rfl⟩
    change (if !((if BitVec.ult (s.getMem (u.getReg .x13)) (s.getReg .x11) then 1#64 else 0#64)==0#64)
      then 0x1a2c#64 else 0x16c4#64)=_
    rw [ptr]
    by_cases too:(s.getMem addr).toNat<(s.getReg .x11).toNat
    · have h:=gt.mpr (Or.inr ⟨eq.symm,too⟩)
      simp [BitVec.ult,too,addr,Nat.not_le.mpr h]
    · have h:=Nat.le_of_not_gt (fun larger=>by have g:=gt.mp larger;rw [eq] at g;simpa [too] using g)
      simp [BitVec.ult,too,addr,h]
  · have go:u.pc=0x16ac#64:=by simpa [eq] using whereAt
    have q:=b16ac_steps u go (by trivial)
    have cond:(b16ac u).pc=(if (if BitVec.ult (u.getReg .x15) (s.getReg .x12) then 1#64 else 0#64)==0#64
      then 0x16c4#64 else 0x16b4#64):=rfl
    rw [read] at cond
    by_cases too:(s.getMem (addr+8#64)).toNat<(s.getReg .x12).toNat
    · have reject:(b16ac u).pc=0x16b4#64:=by simpa [BitVec.ult,too] using cond
      have gt':=gt.mpr (Or.inl too)
      have done:=b16b4_steps _ reject (by trivial)
      refine ⟨11,_,by decide,(first.trans q).trans done,?_,fun _=>rfl⟩
      rw [if_neg (Nat.not_le.mpr gt')];rfl
    · have h:=Nat.le_of_not_gt (fun larger=>by have g:=gt.mp larger;exact g.elim too (fun both=>eq both.1.symm))
      refine ⟨10,b16ac u,by decide,first.trans q,?_,fun _=>rfl⟩
      rw [if_pos h];simpa [BitVec.ult,too] using cond

#print axioms check0
#print axioms compare
end ShrincsGolfCandidate.Caps2833.Verify.DigestGuard
end
