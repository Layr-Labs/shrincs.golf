import ShrincsGolfCandidate.Caps2833.WireTrimDrop
import ShrincsGolfCandidate.Caps2833.WireExtraSecondAddress
import ShrincsGolfCandidate.Caps2833.WireLimb
import ShrincsGolfCandidate.Caps2833.WireBucketPass
import ShrincsGolfCandidate.Caps2833.WireRouteRow10

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WireDrop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV WireBank
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192

private theorem wzero (n i : Nat) : BitVec.ofNat 32 (limb n i)=0#32 ↔ limb n i=0 := by
  constructor
  · intro h
    have H:=congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by exact Nat.mod_lt _ (by decide) : limb n i<2^32)] at H
  · intro h;rw [h]

theorem header_update (v : Variant) (s : MachineState) (k b limit n : Nat)
    (al : b%8=0) (room : b<0xf00000) (small : limit≤19) (atHeader : header s=slot b 19)
    (bank : BankAt s b limit n) :
    let t:=(update s k).setPC (if k=0 then v.done else v.test)
    t.getWord32 (slot b 19)=.ofNat 32 k ∧ BankAt t b limit n ∧
    MemEqOutside [(b,b+80)] s t := by
  dsimp only
  constructor
  · change (s.setWord32 (header s) _).getWord32 (slot b 19)=_
    rw [atHeader];exact read_after_store32 _ _ _
  constructor
  · intro j hj
    change (s.setWord32 (header s) _).getWord32 (slot b j)=_
    rw [atHeader];exact (scratch_other b 19 j al room (by decide) (by omega) (by omega) s _).trans (bank j hj)
  · intro a ha
    change (s.setWord32 (header s) _).getMem a=_
    rw [atHeader];exact scratch_store b 19 al room (by decide) s _ a ha

theorem trim_le (n : Nat) (k : Nat) : trim n k≤k := by
  induction k with
  | zero=>exact le_rfl
  | succ k ih=>unfold trim;split <;> omega

/-- Descending normalization from one known zero at the current upper endpoint.
    Only the length word is written by these three physical scans. -/
theorem scan (v : Variant) (b limit n : Nat) (al : b%8=0) (room : b<0xf00000) (small : limit≤19) :
    ∀ (k : Nat),k≤limit → ∀ (s : MachineState),s.pc=v.pc → s.getReg v.idx=.ofNat 64 k →
    s.getReg v.base=.ofNat 64 b → header s=slot b 19 → BankAt s b limit n →
    ∃ (t : MachineState) (c : Nat), Steps verifyImage s c c t ∧ c≤8*(k-trim n k)+8 ∧
      t.pc=(if trim n k=0 then v.done else v.found) ∧ t.getReg v.idx=.ofNat 64 (trim n k-1) ∧
      t.getWord32 (slot b 19)=.ofNat 32 (trim n k) ∧ BankAt t b limit n ∧
      RegsPreserved [v.idx,v.tmp] s t ∧ MemEqOutside [(b,b+80)] s t := by
  intro k
  induction k with
  | zero =>
    intro bound s pc idx sb sh bk
    have run:=drop v s 0 (by decide) pc idx (by rw [sh];exact scratch_valid b 19 al room (by decide))
    obtain ⟨len,bank,frame⟩:=header_update v s 0 b limit n al room small sh bk
    exact ⟨_,2,run,by change 2≤8;decide,rfl,idx,len,bank,fun _ _=>rfl,frame⟩
  | succ k ih =>
    intro bound s pc idx sb sh bk
    let u:=(update s (k+1)).setPC (if k+1=0 then v.done else v.test)
    have run : Steps verifyImage s 2 2 u := drop v s (k+1) (by omega) pc idx
      (by rw [sh];exact scratch_valid b 19 al room (by decide))
    obtain ⟨len,bank,frame⟩:=header_update v s (k+1) b limit n al room small sh bk
    change u.getWord32 _=_ at len
    change BankAt u _ _ _ at bank
    change MemEqOutside _ s u at frame
    have up : u.pc=v.test := by simp [u,MachineState.setPC]
    obtain ⟨x,ux,xp,xi,xr,xm⟩:=probe v ⟨k,by omega⟩ b al room u up idx sb
    have ru : RegsPreserved [v.idx,v.tmp] s x := fun a ha=>xr a ha
    have xu (a) : x.getWord32 a=u.getWord32 a := getWord32_congr _ _ xm a
    have bx : BankAt x b limit n := fun i hi=>(xu _).trans (bank i hi)
    have fx : MemEqOutside [(b,b+80)] s x := fun a ha=>(xm a).trans (frame a ha)
    have key : u.getWord32 (slot b k)=0#32 ↔ limb n k=0 := by rw [bank k (by omega)];exact wzero n k
    change x.pc=(if u.getWord32 (slot b k)=0#32 then v.pc else v.found) at xp
    by_cases zero : limb n k=0
    · rw [if_pos (key.mpr zero)] at xp
      have baseReg : x.getReg v.base=.ofNat 64 b := (ru _ (by cases v <;> decide)).trans sb
      have head : header x=slot b 19 := (congrArg (·+116#64) (ru .x2 (by cases v <;> decide))).trans sh
      obtain ⟨t,c,xt,cost,ep,ei,el,eb,rr,ff⟩:=ih (by omega) x xp xi baseReg head bx
      rw [trim,if_pos zero]
      have TK:=trim_le n k
      exact ⟨t,8+c,(run.trans ux).trans xt,by omega,ep,ei,el,eb,fun a ha=>(rr a ha).trans (ru a ha),fx.trans ff⟩
    · rw [if_neg (mt key.mp zero)] at xp
      rw [trim,if_neg zero,if_neg (Nat.succ_ne_zero k),Nat.add_sub_cancel]
      exact ⟨x,8,run.trans ux,by omega,xp,xi,(xu _).trans len,bx,ru,fx⟩
#print axioms scan
end ShrincsGolfCandidate.Caps2833.WireDrop
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDrop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV WireBank
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 8192
theorem first_probe (v : Variant) : InitProbe v := by
  cases v
  · exact group_first
  · exact quot_first
  · exact bucket_first

def Variant.changed (v : Variant) := [.x16,v.lengthReg,v.idx,v.tmp]++v.firstChanges
private theorem fi₁ {v : Variant} {reg : Reg} (h : reg∉v.changed) : reg∉v.firstChanges :=
  fun x=>h (List.mem_append_right _ x)
private theorem fi₂ {v : Variant} {reg : Reg} (h : reg∉v.changed) : reg∉[v.idx,v.tmp] :=
  fun x=>h (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ x)))
private theorem fi₃ {v : Variant} {reg : Reg} (h : reg∉v.changed) : reg∉[.x16,v.lengthReg] := by
  intro x;rcases List.mem_cons.mp x with e|z
  · exact h (List.mem_append_left _ (List.mem_cons.mpr (.inl e)))
  · rcases List.mem_singleton.mp z with rfl
    exact h (List.mem_append_left _ (by simp))
private theorem fi₄ {v : Variant} {reg : Reg} (h : reg∉v.changed) : reg∉[v.lengthReg] :=
  fun x=>fi₃ h (List.mem_cons_of_mem _ x)

theorem normalized (v : Variant) (b limit value : Nat) (al : b%8=0) (room : b<0xf00000) (small : limit≤19)
    (k : Nat) (cap : k≤limit) (s : MachineState) (pc : s.pc=v.begin) (base : s.getReg v.base=.ofNat 64 b)
    (hs : header s=slot b 19) (hlen : s.getWord32 (slot b 19)=.ofNat 32 k) (bank : BankAt s b limit value) :
    let q:=trim value k
    ∃ (t : MachineState) (c : Nat), Steps verifyImage s c c t ∧ c≤8*(k-q)+20 ∧ t.pc=v.after (decide (q=0)) ∧
      t.getReg v.lengthReg=.ofNat 64 q ∧ t.getReg .x16=.ofNat 64 q ∧ t.getWord32 (slot b 19)=.ofNat 32 q ∧
      BankAt t b limit value ∧ RegsPreserved v.changed s t ∧ MemEqOutside [(b,b+80)] s t := by
  dsimp only
  let x:=(s.setReg .x16 (.ofNat 64 k)).setPC (if k=0 then v.emptyExit else v.first)
  have st : Steps verifyImage s 2 2 x := start v s ⟨k,by omega⟩ pc
    (by rw [hs];exact scratch_valid b 19 al room (by decide)) (by rw [hs,hlen])
  have xr : x.getReg .x16=.ofNat 64 k := rfl
  have preserve (reg : Reg) (n : reg≠.x16) : x.getReg reg=s.getReg reg := by
    cases reg <;> first | exact (n rfl).elim | rfl
  cases k with
  | zero =>
    have xp : x.pc=v.emptyExit := rfl
    obtain ⟨t,c,xt,cost,endPc,ler,a6,rt,mem⟩:=direct v x 0 (by simpa using xp) xr (fun nz=>False.elim (nz rfl))
    exact ⟨t,2+c,st.trans xt,by dsimp [trim];omega,endPc,ler,a6,(getWord32_congr _ _ mem _).trans hlen,
      fun i hi=>(getWord32_congr _ _ mem _).trans (bank i hi),
      fun reg hr=>(rt reg (fi₄ hr)).trans (preserve reg (fun eq=>fi₃ hr (by rw [eq];simp))),
      fun a _=>mem a⟩
  | succ k =>
    have xp : x.pc=v.first := by simp [x,MachineState.setPC]
    have xb : x.getReg v.base=.ofNat 64 b := (preserve _ (by cases v <;> decide)).trans base
    obtain ⟨u,n,xu,nc,up,ui,ul,ru,um⟩:=first_probe v ⟨k,by omega⟩ b al room x xp xr xb
    have p16 : u.getReg .x16=.ofNat 64 (k+1) := (ru _ (by cases v <;> decide)).trans xr
    have eqw (a) : u.getWord32 a=s.getWord32 a := getWord32_congr _ _ um a
    have key : x.getWord32 (slot b k)=0#32 ↔ limb value k=0 := by
      change s.getWord32 _=0#32 ↔ _
      rw [bank k (by omega)]
      constructor
      · intro e;have w:=congrArg BitVec.toNat e
        rwa [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by exact Nat.mod_lt _ (by decide) : limb value k<2^32)] at w
      · intro e;rw [e]
    have ur (reg : Reg) (hr : reg∉v.changed) : u.getReg reg=s.getReg reg :=
      (ru reg (fi₁ hr)).trans (preserve reg (fun e=>fi₃ hr (by rw [e];simp)))
    change u.pc=(if x.getWord32 (slot b k)=0#32 then v.pc else v.firstFound) at up
    by_cases zero : limb value k=0
    · rw [if_pos (key.mpr zero)] at up
      have hb : u.getReg v.base=.ofNat 64 b := (ur _ (by cases v <;> decide)).trans base
      have hh : header u=slot b 19 := (congrArg (·+116#64) (ur .x2 (by cases v <;> decide))).trans hs
      have ub : BankAt u b limit value := fun i hi=>(eqw _).trans (bank i hi)
      obtain ⟨y,a,uy,ca,yp,yi,yh,yb,rr,ff⟩:=scan v b limit value al room small k (by omega) u up ui hb hh ub
      let q:=trim value k
      have qcap : q≤19 := (trim_le _ _).trans (by omega)
      obtain ⟨t,c,yt,cc,ep,tr,reg,er,em⟩:=finish v (decide (q=0)) y q qcap (by simp)
        (by simpa [q] using yp) yi
      rw [trim,if_pos zero]
      refine ⟨t,2+n+a+c,((st.trans xu).trans uy).trans yt,by have lt:=trim_le value k;omega,ep,tr,reg,
        (getWord32_congr _ _ em _).trans yh,fun i hi=>(getWord32_congr _ _ em _).trans (yb i hi),?_,?_⟩
      · intro reg hr;exact (er reg (fi₃ hr)).trans ((rr reg (fi₂ hr)).trans (ur reg hr))
      · intro addr ha;exact (em addr).trans ((ff addr ha).trans (um addr))
    · rw [if_neg (mt key.mp zero)] at up
      obtain ⟨t,c,ut,cc,ep,tr,reg,er,em⟩:=direct v u (k+1) (by simpa using up) p16 (fun _=>ul)
      rw [trim,if_neg zero]
      refine ⟨t,2+n+c,(st.trans xu).trans ut,by omega,ep,tr,reg,
        (getWord32_congr _ _ em _).trans ((eqw _).trans hlen),
        fun i hi=>(getWord32_congr _ _ em _).trans ((eqw _).trans (bank i hi)),
        fun reg hr=>(er reg (fi₄ hr)).trans (ur reg hr),fun a _=>(em a).trans (um a)⟩
#print axioms normalized
end ShrincsGolfCandidate.Caps2833.WireDrop
end

section
namespace ShrincsGolfCandidate.Caps2833.WireHigh
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV WireBank
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
def popRegs : List Reg := [.x1,.x9,.x10,.x15,.x16,.x25,.x28]

theorem positive_pass (s : MachineState) (g : Fin 5) (j limit k value b : Nat)
    (jroom : j<length g) (ks : 0<k) (kl : k≤limit) (limitMax : limit≤19)
    (al : b%8=0) (lo : 4≤b) (bound : b<0xf00000) (fit : value<2^(32*k)) (pc : s.pc=0x20f0#64)
    (len : s.getReg .x24=.ofNat 64 (length g)) (idx : s.getReg .x21=.ofNat 64 (j+1))
    (many : s.getReg .x22=.ofNat 64 (radix*radix)) (one : s.getReg .x8=.ofNat 64 radix)
    (cnt : s.getReg .x1=.ofNat 64 k) (addr : s.getReg .x12=.ofNat 64 (b-4)) (base : s.getReg .x23=.ofNat 64 b)
    (hdr : WireDrop.header s=slot b 19) (hlen : s.getWord32 (slot b 19)=.ofNat 32 k) (bank : BankAt s b limit value) :
    let d:=divisor g j
    let nk:=trim (value/d) k
    ∃ (t : MachineState) (steps cost : Nat), Steps verifyImage s steps cost t ∧ cost≤16*k+8*(k-nk)+26 ∧
       t.pc=0x2194#64 ∧ t.getReg .x1=.ofNat 64 nk ∧ t.getReg .x16=.ofNat 64 nk ∧
       t.getReg .x28=.ofNat 64 (value%d) ∧ t.getWord32 (slot b 19)=.ofNat 32 nk ∧ BankAt t b limit (value/d) ∧
       RegsPreserved popRegs s t ∧ MemEqOutside [(b,b+80)] s t := by
  intro d nk
  obtain ⟨u,n,su,hn,up,ud,ur,um⟩:=choose_divisor s g j jroom pc len idx many one
  obtain ⟨x,ux,xp,xptr,xcarry,xr,xm⟩:=divide_init u ⟨k,by omega⟩ up ((ur _ (by decide)).trans cnt)
  have carry : remAbove value d k=0 := by unfold remAbove;rw [Nat.div_eq_of_lt fit,Nat.zero_mod]
  have dp : 0<d := by dsimp [d,divisor];split <;> decide
  have ds : d<2^32 := by dsimp [d,divisor];split <;> decide
  have rx (r : Reg) (h : r∉[Reg.x1,.x10,.x16,.x28]) : x.getReg r=s.getReg r := by
    exact (xr r (by cases r <;> first | decide | exact (h (by decide)).elim)).trans
      (ur r (by cases r <;> first | decide | exact (h (by decide)).elim))
  have memX (a) : x.getMem a=s.getMem a := (xm a).trans (um a)
  have B : BankAt x b limit value := fun i hi=>(getWord32_congr _ _ memX _).trans (bank i hi)
  have den : x.getReg Lane.group.divisor=.ofNat 64 d := (xr _ (by decide)).trans ud
  obtain ⟨y,xy,yp,rem,byq,carryLen,ry,fy⟩:=lane_pass_header .group b limit value d al lo bound limitMax dp ds k kl x
    (by rw [if_neg (Nat.ne_of_gt ks)];exact xp) ((rx _ (by decide)).trans addr) xptr
    (by change x.getReg .x28=BitVec.ofNat 64 (remAbove value d k);rw [carry];exact xcarry) den (mixed_start x b limit k value d fit B)
  have H (r : Reg) (h : r∉popRegs) : y.getReg r=s.getReg r := by
    exact (ry r (by cases r <;> first | decide | exact (h (by decide)).elim)).trans
      (rx r (by cases r <;> first | decide | exact (h (by decide)).elim))
  have yh : WireDrop.header y=slot b 19 := (congrArg (·+116#64) (H .x2 (by decide))).trans hdr
  have yl : y.getWord32 (slot b 19)=.ofNat 32 k := carryLen.trans ((getWord32_congr _ _ memX _).trans hlen)
  obtain ⟨t,c,yt,budget,ep,r1,r16,th,tb,rt,ft⟩:=WireDrop.normalized .group b limit (value/d) al bound limitMax k kl y yp
    ((H .x23 (by decide)).trans base) yh yl byq
  have last : t.pc=0x2194#64 := by simpa [WireDrop.Variant.after] using ep
  refine ⟨t,_,_,((su.trans ux).trans xy).trans yt,by dsimp only [nk];omega,last,r1,r16,
    (rt _ (by decide)).trans rem,th,tb,?_,?_⟩
  · intro r hr
    exact (rt r (by cases r <;> first | decide | exact (hr (by decide)).elim)).trans (H r hr)
  · intro a ha;exact (ft a ha).trans ((fy a ha).trans (memX a))
#print axioms positive_pass
end ShrincsGolfCandidate.Caps2833.WireHigh
end

section
namespace ShrincsGolfCandidate.Caps2833.WireHigh
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV WireBank
set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 8192

theorem pop_pair (s : MachineState) (g : Fin 5) (j limit k value b : Nat)
    (jroom : j<length g) (kl : k≤limit) (limitMax : limit≤19)
    (al : b%8=0) (lo : 4≤b) (bound : b<0xf00000) (fit : value<2^(32*k)) (pc : s.pc=0x20e4#64)
    (len : s.getReg .x24=.ofNat 64 (length g)) (idx : s.getReg .x27=.ofNat 64 j)
    (many : s.getReg .x22=.ofNat 64 (radix*radix)) (one : s.getReg .x8=.ofNat 64 radix)
    (cnt : s.getReg .x1=.ofNat 64 k) (wd : s.getReg .x16=.ofNat 64 k)
    (addr : s.getReg .x12=.ofNat 64 (b-4)) (base : s.getReg .x23=.ofNat 64 b)
    (hdr : WireDrop.header s=slot b 19) (hlen : s.getWord32 (slot b 19)=.ofNat 32 k) (bank : BankAt s b limit value) :
    let d:=divisor g j
    let nk:=trim (value/d) k
    ∃ (t : MachineState) (steps cost : Nat), Steps verifyImage s steps cost t ∧ cost≤16*k+8*(k-nk)+29 ∧
       t.pc=0x2194#64 ∧ t.getReg .x1=.ofNat 64 nk ∧ t.getReg .x16=.ofNat 64 nk ∧
       t.getReg .x28=.ofNat 64 (value%d) ∧ t.getReg .x21=.ofNat 64 (j+1) ∧
       t.getWord32 (slot b 19)=.ofNat 32 nk ∧ BankAt t b limit (value/d) ∧
       RegsPreserved (.x21::popRegs) s t ∧ MemEqOutside [(b,b+80)] s t := by
  dsimp only
  obtain ⟨x,sx,xp,xj,xr,xm⟩:=begin_pair s ⟨k,by omega⟩ j pc cnt idx
  have bx : BankAt x b limit value := fun i hi=>(getWord32_congr _ _ xm _).trans (bank i hi)
  have xh : x.getWord32 (slot b 19)=.ofNat 32 k := (getWord32_congr _ _ xm _).trans hlen
  change x.pc=(if k=0 then 0x2180#64 else 0x20f0#64) at xp
  by_cases z : k=0
  · subst k
    have zv : value=0 := by simpa using (Nat.le_of_lt_succ (by simpa using fit) : value≤0)
    subst value
    rw [if_pos rfl] at xp
    obtain ⟨t,xt,ep,r1,r28,rt,mt⟩:=empty_pair x xp
    simp only [Nat.zero_div,Nat.zero_mod,trim]
    refine ⟨t,6,6,sx.trans xt,by decide,ep,r1,(rt _ (by decide)).trans ((xr _ (by decide)).trans wd),r28,
      (rt _ (by decide)).trans xj,(getWord32_congr _ _ mt _).trans xh,fun i hi=>(getWord32_congr _ _ mt _).trans (bx i hi),
      ?_,fun a _=>(mt a).trans (xm a)⟩
    intro r hr
    exact (rt r (by cases r <;> first | decide | exact (hr (by decide)).elim)).trans
      (xr r (by cases r <;> first | decide | exact (hr (by decide)).elim))
  · rw [if_neg z] at xp
    have th : WireDrop.header x=slot b 19 := (congrArg (·+116#64) (xr .x2 (by decide))).trans hdr
    obtain ⟨t,n,c,xt,cost,ep,r1,r16,r28,hh,tb,tr,tf⟩:=positive_pass x g j limit k value b jroom (by omega) kl limitMax
      al lo bound fit xp ((xr _ (by decide)).trans len) xj ((xr _ (by decide)).trans many) ((xr _ (by decide)).trans one)
      ((xr _ (by decide)).trans cnt) ((xr _ (by decide)).trans addr) ((xr _ (by decide)).trans base) th xh bx
    refine ⟨t,3+n,3+c,sx.trans xt,by omega,ep,r1,r16,r28,(tr _ (by decide)).trans xj,hh,tb,?_,
       fun a ha=>(tf a ha).trans (xm a)⟩
    intro r hr
    exact (tr r (fun h=>hr (List.mem_cons_of_mem _ h))).trans (xr r (by cases r <;> first | decide | exact (hr (by decide)).elim))
#print axioms pop_pair
end ShrincsGolfCandidate.Caps2833.WireHigh
end

section
namespace ShrincsGolfCandidate.Caps2833.WireHighCtx
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WireLow WireHigh WireBank
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
def fields : Nat×Nat := (0x1c0000,0x1c0000+4248)
def writes (p : Nat) := [(p+40,p+120),fields]
def changes : List Reg := [.x1,.x7,.x9,.x10,.x15,.x16,.x21,.x25,.x27,.x28]
structure Base (p : Nat) (raw : Raw) (g : Fin 5) (s : MachineState) : Prop where
  lower : 0xb00000≤p
  upper : p≤0xe00000
  align : p%8=0
  sp : s.getReg .x2=BitVec.ofNat 64 p
  group : s.getReg .x5=BitVec.ofNat 64 g.val
  one : s.getReg .x8=36079
  dest : s.getReg .x11=0x1c1068
  before : s.getReg .x12=BitVec.ofNat 64 (p+36)
  mask : s.getReg .x13=0xffffffff
  input : s.getReg .x14=0xb60
  wide : s.getReg .x17=0xffffffffffff
  lengthC : s.getReg .x18=136
  stride : s.getReg .x19=24
  area : s.getReg .x20=0x1c0000
  two : s.getReg .x22=36079^2
  bank : s.getReg .x23=BitVec.ofNat 64 (p+40)
  length : s.getReg .x24=BitVec.ofNat 64 (WireHigh.length g)
  first : s.getReg .x26=BitVec.ofNat 64 (36*g.val)
  magic : s.getReg .x31=0x3a206d3700000000
  bytes : wireAt s raw
  limit : s.getMem (.ofNat 64 (p+24))=0x19ddffffffffffff#64
  offset : s.getMem (.ofNat 64 (p+32))=19264

theorem wordAddress (p k : Nat) : BitVec.ofNat 64 p+BitVec.ofNat 64 k=BitVec.ofNat 64 (p+k) := (BitVec.ofNat_add _ _).symm

theorem stack_valid {p : Nat} {raw : Raw} {g : Fin 5} {s : MachineState} (ctx : Base p raw g s) (k : Nat)
    (bound : k≤116) (mul : k%8=0) : accessValid (s.getReg .x2+BitVec.ofNat 64 k) 8=true := by
  rw [ctx.sp,wordAddress]
  have hi:=ctx.upper;have al:=ctx.align
  simp [accessValid,rangeValid,BitVec.toNat_ofNat,MEMORY_BYTES,Nat.mod_eq_of_lt (by omega : p+k<18446744073709551616)];omega

theorem stack_read {p : Nat} {a : Word} (h : a.toNat<p+40) (hg : 0x1c0000+4248≤a.toNat) :
    ∀ z∈writes p,a.toNat<z.1 ∨ z.2≤a.toNat := by
  intro z hz;simp only [writes,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl;exact Or.inl h;exact Or.inr hg

theorem raw_kept {p : Nat} {s t : MachineState} {raw : Raw} (lo : 0xb00000≤p) (bytes : wireAt s raw)
    (frame : MemEqOutside (writes p) s t) : wireAt t raw := by
  unfold wireAt at bytes ⊢
  rw [←bytes]
  apply BitVec.eq_of_getLsbD_eq;intro i room
  have ir : i<8*2833 := room
  rw [readBuffer_getLsbD _ _ _ _ ir,readBuffer_getLsbD _ _ _ _ ir]
  unfold MachineState.getByte;rw [frame]
  intro z hz
  simp only [writes,List.mem_cons,List.not_mem_nil,or_false] at hz
  rw [alignToDword_toNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rcases hz with rfl|rfl <;> left <;> simp only [fields] <;> omega

theorem Base.keep {p : Nat} {raw : Raw} {g : Fin 5} {s t : MachineState} (ctx : Base p raw g s)
    (reg : RegsPreserved changes s t) (frame : MemEqOutside (writes p) s t) : Base p raw g t := by
  have same (k : Nat) (hk:k<40) : t.getMem (.ofNat 64 (p+k))=s.getMem (.ofNat 64 (p+k)) := by
    apply frame;apply stack_read <;> rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have:=ctx.upper;omega)]
    · omega
    · have:=ctx.lower;omega
  exact ⟨ctx.lower,ctx.upper,ctx.align,(reg _ (by decide)).trans ctx.sp,(reg _ (by decide)).trans ctx.group,
    (reg _ (by decide)).trans ctx.one,(reg _ (by decide)).trans ctx.dest,(reg _ (by decide)).trans ctx.before,
    (reg _ (by decide)).trans ctx.mask,(reg _ (by decide)).trans ctx.input,(reg _ (by decide)).trans ctx.wide,
    (reg _ (by decide)).trans ctx.lengthC,(reg _ (by decide)).trans ctx.stride,(reg _ (by decide)).trans ctx.area,
    (reg _ (by decide)).trans ctx.two,(reg _ (by decide)).trans ctx.bank,(reg _ (by decide)).trans ctx.length,
    (reg _ (by decide)).trans ctx.first,(reg _ (by decide)).trans ctx.magic,raw_kept ctx.lower ctx.bytes frame,
    (same 24 (by decide)).trans ctx.limit,(same 32 (by decide)).trans ctx.offset⟩

theorem bank_frame {p : Nat} {s t : MachineState} (f : MemEqOutside [(p+40,p+40+80)] s t) :
    MemEqOutside (writes p) s t := by
  intro a ha;apply f a;intro z hz;rcases List.mem_singleton.mp hz with rfl
  exact ha (p+40,p+120) (by simp [writes])
theorem field_frame {p lo hi : Nat} {s t : MachineState} (small : 0x1c0000≤lo) (cap : hi≤0x1c0000+4248)
    (f : MemEqOutside [(lo,hi)] s t) : MemEqOutside (writes p) s t := by
  intro a ha;apply f a;intro z hz;rcases List.mem_singleton.mp hz with rfl
  have h:=ha fields (by simp [writes]);simp only [fields] at h;omega
theorem field_disjoint {p lo hi : Nat} {s t : MachineState} (limit : hi≤p) (f : MemEqOutside [(lo,hi)] s t)
    (i : Nat) (cap : i≤19) (ub : p≤0xe00000) :
    t.getWord32 (WireBank.slot (p+40) i)=s.getWord32 (WireBank.slot (p+40) i) := by
  unfold MachineState.getWord32;rw [f]
  intro z hz;rcases List.mem_singleton.mp hz with rfl;right
  rw [alignToDword_toNat];change hi≤(BitVec.ofNat 64 (p+40+4*i)).toNat-(BitVec.ofNat 64 (p+40+4*i)).toNat%8
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega

def Prefix (r : Bool) (raw : Raw) (s : MachineState) (n : Nat) := ∀ i : Fin 172,i.val+1<n → topAt s i ((assemble r (readPlane raw)).nodes i)

theorem prefix_bank {p : Nat} {s t : MachineState} (lb : 0xb00000≤p)
    (f : MemEqOutside [(p+40,p+120)] s t) {r : Bool} {raw : Raw} {n : Nat} (pref : Prefix r raw s n) : Prefix r raw t n := by
  intro i hi;have h:=pref i hi
  unfold topAt retained32 at h ⊢
  rw [f];exact h
  intro z hz;rcases List.mem_singleton.mp hz with rfl;left
  have I:=i.isLt
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold WireLow.base;omega)]
  unfold WireLow.base;omega
#print axioms Base.keep
#print axioms prefix_bank
end ShrincsGolfCandidate.Caps2833.WireHighCtx
end

section
namespace ShrincsGolfCandidate.Caps2833.WireHighControl
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WireHigh
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
private def indexWords : List (BitVec 32) := [0x1ad8cb3]
private theorem indexCode : CodeAt verifyImage 0x2194#64 indexWords := Verify.Code.codeAt 1125 _ (by decide) (by decide +kernel)
shrincs_block indexS := symRun {} indexWords 0x2194 1

theorem index (s : MachineState) (g : Fin 5) (j : Nat) (p : s.pc=0x2194#64) (group : s.getReg .x26=.ofNat 64 (36*g.val))
    (ix : s.getReg .x27=.ofNat 64 j) :
    ∃ t,Steps verifyImage s 1 1 t ∧ t.pc=0x2198#64 ∧ t.getReg .x25=.ofNat 64 (36*g.val+j) ∧
        RegsPreserved [.x25] s t ∧ ∀ a,t.getMem a=s.getMem a := by
  refine ⟨_,symRun_sound indexS indexCode s p (by trivial),rfl,?_,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
  change s.getReg .x27+s.getReg .x26=_
  rw [group,ix,←BitVec.ofNat_add,Nat.add_comm]
private def isSaltWords : List (BitVec 32) := [0x40c8463]
private theorem isSaltCode : CodeAt verifyImage 0x21ac#64 isSaltWords := Verify.Code.codeAt 1131 _ (by decide) (by decide +kernel)
shrincs_block isSaltS := symRun {} isSaltWords 0x21ac 1

theorem salt_branch (s : MachineState) (n : Nat) (small : n<173) (p : s.pc=0x21ac#64) (index : s.getReg .x25=.ofNat 64 n) :
    ∃ t,Steps verifyImage s 1 1 t ∧ t.pc=(if n=0 then 0x21f4#64 else 0x21b0#64) ∧
      (∀ j,t.getReg j=s.getReg j) ∧ ∀ a,t.getMem a=s.getMem a := by
  refine ⟨_,symRun_sound isSaltS isSaltCode s p (by trivial),?_,(by intro reg;cases reg <;> rfl),fun _=>rfl⟩
  change (if (s.getReg .x25==0#64) then 0x21f4#64 else 0x21b0#64)=_
  rw [index];by_cases z:n=0
  · subst n;rfl
  · have N : BitVec.ofNat 64 n≠0#64 := by intro e;have q:=congrArg BitVec.toNat e;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at q;apply z;exact q
    simp [z,N]
private def firstCWords : List (BitVec 32) := [0x3996663]
private theorem firstCCode : CodeAt verifyImage 0x21b0#64 firstCWords := Verify.Code.codeAt 1132 _ (by decide) (by decide +kernel)
shrincs_block firstCS := symRun {} firstCWords 0x21b0 1

theorem first_branch (s : MachineState) (i : Fin 172) (p : s.pc=0x21b0#64) (idx : s.getReg .x25=.ofNat 64 (i.val+1))
    (length : s.getReg .x18=136#64) : ∃ t,Steps verifyImage s 1 1 t ∧ t.pc=(if i.val<136 then 0x21b4#64 else 0x21dc#64) ∧
      (∀ j,t.getReg j=s.getReg j) ∧ ∀ a,t.getMem a=s.getMem a := by
  refine ⟨_,symRun_sound firstCS firstCCode s p (by trivial),?_,(by intro reg;cases reg <;> rfl),fun _=>rfl⟩
  change (if BitVec.ult (s.getReg .x18) (s.getReg .x25) then 0x21dc#64 else 0x21b4#64)=_
  rw [length,idx]
  have eq (k : Fin 172) : (if BitVec.ult 136#64 (BitVec.ofNat 64 (k.val+1)) then 0x21dc#64 else 0x21b4#64) = (if k.val<136 then 0x21b4#64 else 0x21dc#64) := by fin_cases k <;> decide +kernel
  exact eq i
private def canSecondWords : List (BitVec 32) := [0xe98afee3]
private theorem canSecondCode : CodeAt verifyImage 0x2240#64 canSecondWords := Verify.Code.codeAt 1168 _ (by decide) (by decide +kernel)
shrincs_block canSecondS := symRun {} canSecondWords 0x2240 1

theorem has_second (s : MachineState) (g : Fin 5) (j : Nat) (small : j<length g) (p : s.pc=0x2240#64)
    (len : s.getReg .x24=.ofNat 64 (length g)) (idx : s.getReg .x21=.ofNat 64 (j+1)) :
    ∃ t,Steps verifyImage s 1 1 t ∧ t.pc=(if j+1<length g then 0x2244#64 else 0x20dc#64) ∧
      (∀ k,t.getReg k=s.getReg k) ∧ ∀ a,t.getMem a=s.getMem a := by
  refine ⟨_,symRun_sound canSecondS canSecondCode s p (by trivial),?_,(by intro reg;cases reg <;> rfl),fun _=>rfl⟩
  have max : length g≤36 := by unfold length;split <;> decide
  change (if !(BitVec.ult (s.getReg .x21) (s.getReg .x24)) then 0x20dc#64 else 0x2244#64)=_
  rw [idx,len];unfold BitVec.ult
  rw [show (BitVec.ofNat 64 (j+1)).toNat=j+1 from Nat.mod_eq_of_lt (by omega),
    show (BitVec.ofNat 64 (length g)).toNat=length g from Nat.mod_eq_of_lt (by omega)]
  by_cases a:j+1<length g <;> simp [a]
private def nextCWords : List (BitVec 32) := [0x1c8793,0xe8f964e3]
private theorem nextCCode : CodeAt verifyImage 0x2244#64 nextCWords := Verify.Code.codeAt 1169 _ (by decide) (by decide +kernel)
shrincs_block nextCS := symRun {} nextCWords 0x2244 2

theorem second_branch (s : MachineState) (i : Fin 172) (p : s.pc=0x2244#64) (idx : s.getReg .x25=.ofNat 64 i.val)
    (len : s.getReg .x18=136#64) : ∃ t,Steps verifyImage s 2 2 t ∧ t.pc=(if i.val<136 then 0x224c#64 else 0x20d0#64) ∧
      RegsPreserved [.x15] s t ∧ ∀ a,t.getMem a=s.getMem a := by
  refine ⟨_,symRun_sound nextCS nextCCode s p (by trivial),?_,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
  change (if BitVec.ult (s.getReg .x18) (s.getReg .x25+1#64) then 0x20d0#64 else 0x224c#64)=_
  rw [len,idx,show BitVec.ofNat 64 i.val+1#64=BitVec.ofNat 64 (i.val+1) by exact (BitVec.ofNat_add _ 1).symm]
  have eq (k : Fin 172) : (if BitVec.ult 136#64 (BitVec.ofNat 64 (k.val+1)) then 0x20d0#64 else 0x224c#64) = (if k.val<136 then 0x224c#64 else 0x20d0#64) := by fin_cases k <;> decide +kernel
  exact eq i
private def nextPairWords : List (BitVec 32) := [0x2d8d93,0x198dfe63]
private theorem nextPairCode : CodeAt verifyImage 0x20dc#64 nextPairWords := Verify.Code.codeAt 1079 _ (by decide) (by decide +kernel)
shrincs_block nextPairS := symRun {} nextPairWords 0x20dc 2

theorem next_pair (s : MachineState) (g : Fin 5) (j : Nat) (small : j<length g) (p : s.pc=0x20dc#64)
    (len : s.getReg .x24=.ofNat 64 (length g)) (idx : s.getReg .x27=.ofNat 64 j) :
    ∃ t,Steps verifyImage s 2 2 t ∧ t.pc=(if j+2<length g then 0x20e4#64 else 0x227c#64) ∧
      t.getReg .x27=.ofNat 64 (j+2) ∧ RegsPreserved [.x27] s t ∧ ∀ a,t.getMem a=s.getMem a := by
  refine ⟨_,symRun_sound nextPairS nextPairCode s p (by trivial),?_,?_,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
  · have max : length g≤36 := by unfold length;split <;> decide
    change (if !(BitVec.ult (s.getReg .x27+2#64) (s.getReg .x24)) then 0x227c#64 else 0x20e4#64)=_
    rw [idx,len,show BitVec.ofNat 64 j+2#64=BitVec.ofNat 64 (j+2) by exact (BitVec.ofNat_add _ 2).symm]
    unfold BitVec.ult
    rw [show (BitVec.ofNat 64 (j+2)).toNat=j+2 from Nat.mod_eq_of_lt (by omega),
      show (BitVec.ofNat 64 (length g)).toNat=length g from Nat.mod_eq_of_lt (by omega)]
    by_cases a:j+2<length g <;> simp [a]
  · change s.getReg .x27+2#64=_
    rw [idx];exact (BitVec.ofNat_add _ 2).symm
#print axioms index
#print axioms salt_branch
#print axioms first_branch
#print axioms has_second
#print axioms second_branch
#print axioms next_pair
end ShrincsGolfCandidate.Caps2833.WireHighControl
end

section
namespace ShrincsGolfCandidate.Caps2833.WireHighNode
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WireLow WireHigh
open F5Caps2833.Wire F5Caps2833.Wire.RV F5Caps2833.Wire.Radix
set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 8192

theorem first_prepare (s : MachineState) (r : Bool) (raw : Raw) (i : Fin 172) 
    (pc : s.pc=0x21b0#64) (bytes : wireAt s raw) (idx : s.getReg .x25=.ofNat 64 (i.val+1)) (len : s.getReg .x18=136#64)
    (legal : accessValid (s.getReg .x2+32) 8=true) (offset : s.getMem (s.getReg .x2+32)=19264)
    (hi : s.getReg .x28=BitVec.ofNat 64 (getHigh r (readPlane raw) (i.val+1))) :
    ∃ (t : MachineState) (c : Nat),Steps verifyImage s c c t ∧ c≤11 ∧ t.pc=0x21dc#64 ∧
       t.getReg .x28=BitVec.ofNat 64 (highWord r raw i) ∧ RegsPreserved [.x7,.x15,.x28] s t ∧ ∀ a,t.getMem a=s.getMem a := by
  obtain ⟨u,su,pu,ur0,um⟩:=WireHighControl.first_branch s i pc idx len
  have ur : RegsPreserved [.x15] s u := fun k _=>ur0 k
  have P := node_high r raw i
  change highWord r raw i=_ at P
  by_cases small : i.val<136
  · rw [if_pos small] at pu P
    let j : Fin 136:=⟨i.val,small⟩
    have rb : wireAt u raw := raw_of_scratch (b:=0x3000) (by decide) bytes (fun a _=>um a)
    have sp : u.getReg .x2=s.getReg .x2 := ur _ (by decide)
    obtain ⟨t,ut,pt,word,rt,mt⟩:=first_extra u raw j  _ (digits_bound r raw i) pu rb
      (by rw [sp];exact legal) (by rw [sp,um];exact offset) ((ur _ (by decide)).trans idx) ((ur _ (by decide)).trans hi)
    refine ⟨_,_,su.trans ut,by decide,pt,?_,?_,fun a=>(mt a).trans (um a)⟩
    · rw [P];exact word
    · intro k hk;exact (rt k hk).trans (ur k (by cases k <;> first | decide | exact (hk (by decide)).elim))
  · rw [if_neg small] at pu P
    exact ⟨u,1,su,by decide,pu,(ur _ (by decide)).trans (hi.trans (congrArg (BitVec.ofNat 64) P.symm)),
      fun k hk=>ur k (by cases k <;> first | decide | exact (hk (by decide)).elim),um⟩

theorem first (s : MachineState) (r : Bool) (raw : Raw) (i : Fin 172) 
    (pc : s.pc=0x21b0#64) (bytes : wireAt s raw) (idx : s.getReg .x25=.ofNat 64 (i.val+1)) (len : s.getReg .x18=136#64)
    (legal : accessValid (s.getReg .x2+32) 8=true) (offset : s.getMem (s.getReg .x2+32)=19264)
    (hi : s.getReg .x28=BitVec.ofNat 64 (getHigh r (readPlane raw) (i.val+1))) (msk : s.getReg .x13=0xffffffff)
    (stride : s.getReg .x19=24) (area : s.getReg .x20=0x1c0000) :
    ∃ (t : MachineState) (n c : Nat),Steps verifyImage s n c t ∧ c≤20 ∧ t.pc=0x2240#64 ∧
      topAt t i ((assemble r (readPlane raw)).nodes i) ∧ RegsPreserved [.x7,.x15,.x28] s t ∧
      MemEqOutside [(WireLow.base i,WireLow.base i+24)] s t := by
  obtain ⟨u,a,su,ca,pu,word,ur,um⟩:=first_prepare s r raw i  pc bytes idx len legal offset hi
  obtain ⟨t,ut,pt,tr,tm⟩:=store_low u i pu ((ur _ (by decide)).trans idx)
    ((ur _ (by decide)).trans msk) ((ur _ (by decide)).trans stride) ((ur _ (by decide)).trans area)
  rw [word] at tm
  obtain ⟨top,frame⟩:=stored i _ (highWord r raw i) rfl (word_bound r raw i) tm
  refine ⟨_,_,_,su.trans ut,by omega,pt,top,?_,fun a ha=>(frame a ha).trans (um a)⟩
  intro k hk;exact (tr k (by cases k <;> first | decide | exact (hk (by decide)).elim)).trans (ur k hk)
#print axioms first

theorem second_prepare (s : MachineState) (r : Bool) (raw : Raw) (i : Fin 172) (even : i.val%2=0)
    (pc : s.pc=0x2244#64) (bytes : wireAt s raw) (idx : s.getReg .x25=.ofNat 64 i.val) (len : s.getReg .x18=136#64)
    (legal : accessValid (s.getReg .x2+32) 8=true) (offset : s.getMem (s.getReg .x2+32)=19264)
    (hi : s.getReg .x10=BitVec.ofNat 64 (getHigh r (readPlane raw) (i.val+1))) :
    ∃ (t : MachineState) (c : Nat),Steps verifyImage s c c t ∧ c≤14 ∧ t.pc=0x20d0#64 ∧
       t.getReg .x10=BitVec.ofNat 64 (highWord r raw i) ∧ RegsPreserved [.x7,.x15,.x10] s t ∧ ∀ a,t.getMem a=s.getMem a := by
  obtain ⟨u,su,pu,ur0,um⟩:=WireHighControl.second_branch s i pc idx len
  have ur : RegsPreserved [.x15] s u := ur0
  have P := node_high r raw i
  change highWord r raw i=_ at P
  by_cases small : i.val<136
  · rw [if_pos small] at pu P
    let j : Fin 136:=⟨i.val,small⟩
    have rb : wireAt u raw := raw_of_scratch (b:=0x3000) (by decide) bytes (fun a _=>um a)
    have sp : u.getReg .x2=s.getReg .x2 := ur _ (by decide)
    obtain ⟨t,ut,pt,word,rt,mt⟩:=second_extra u raw j (by exact even) _ (digits_bound r raw i) pu rb
      (by rw [sp];exact legal) (by rw [sp,um];exact offset) ((ur _ (by decide)).trans idx) ((ur _ (by decide)).trans hi)
    refine ⟨_,_,su.trans ut,by decide,pt,?_,?_,fun a=>(mt a).trans (um a)⟩
    · rw [P];exact word
    · intro k hk;exact (rt k hk).trans (ur k (by cases k <;> first | decide | exact (hk (by decide)).elim))
  · rw [if_neg small] at pu P
    exact ⟨u,2,su,by decide,pu,(ur _ (by decide)).trans (hi.trans (congrArg (BitVec.ofNat 64) P.symm)),
      fun k hk=>ur k (by cases k <;> first | decide | exact (hk (by decide)).elim),um⟩

theorem second (s : MachineState) (r : Bool) (raw : Raw) (i : Fin 172) (even : i.val%2=0)
    (pc : s.pc=0x2244#64) (bytes : wireAt s raw) (idx : s.getReg .x25=.ofNat 64 i.val) (len : s.getReg .x18=136#64)
    (legal : accessValid (s.getReg .x2+32) 8=true) (offset : s.getMem (s.getReg .x2+32)=19264)
    (hi : s.getReg .x10=BitVec.ofNat 64 (getHigh r (readPlane raw) (i.val+1))) 
    (stride : s.getReg .x19=24) (area : s.getReg .x20=0x1c0000) :
    ∃ (t : MachineState) (n c : Nat),Steps verifyImage s n c t ∧ c≤20 ∧ t.pc=0x20dc#64 ∧
      topAt t i ((assemble r (readPlane raw)).nodes i) ∧ RegsPreserved [.x7,.x15,.x10] s t ∧
      MemEqOutside [(WireLow.base i,WireLow.base i+24)] s t := by
  obtain ⟨u,a,su,ca,pu,word,ur,um⟩:=second_prepare s r raw i even pc bytes idx len legal offset hi
  obtain ⟨t,ut,pt,tr,tm⟩:=store_second u i pu ((ur _ (by decide)).trans idx)
     ((ur _ (by decide)).trans stride) ((ur _ (by decide)).trans area)
  rw [word] at tm
  obtain ⟨top,frame⟩:=stored i _ (highWord r raw i) rfl (word_bound r raw i) tm
  refine ⟨_,_,_,su.trans ut,by omega,pt,top,?_,fun a ha=>(frame a ha).trans (um a)⟩
  intro k hk;exact (tr k (by cases k <;> first | decide | exact (hk (by decide)).elim)).trans (ur k hk)
#print axioms second
end ShrincsGolfCandidate.Caps2833.WireHighNode
end

section
namespace ShrincsGolfCandidate.Caps2833.WireHigh
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV F5Caps2833.Wire.Radix WireDecodeReads
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
set_option exponentiation.threshold 24000

def leftover (raw : Raw) (g j : Nat) := groupNat raw g/radix^j

theorem divisor_pos (g j : Nat) : 0<divisor g j := by unfold divisor;split <;> decide
theorem divisor_cap (g j : Nat) : divisor g j≤36079*36079 := by unfold divisor;split <;> decide
theorem residue_first (r : Bool) (raw : Raw) (g : Fin 5) (j : Nat) (fit : j<length g) :
    (leftover raw g j%divisor g j)%radix=getHigh r (readPlane raw) (36*g.val+j) := by
  rw [global_digit r raw g j fit,digit_formula,volume_const]
  exact Nat.mod_mod_of_dvd _ (by unfold divisor;split;exact dvd_mul_right _ _;exact dvd_refl _)

theorem residue_second (r : Bool) (raw : Raw) (g : Fin 5) (j : Nat) (fit : j+1<length g) :
    (leftover raw g j%divisor g j)/radix=getHigh r (readPlane raw) (36*g.val+(j+1)) := by
  rw [global_digit r raw g (j+1) fit,digit_formula,volume_const,divisor,if_pos fit,Nat.mod_mul_right_div_self]
  unfold leftover;rw [Nat.div_div_eq_div_mul,pow_succ]

theorem next_value (raw : Raw) (g : Fin 5) (j : Nat) (fit : j<length g) :
    leftover raw g j/divisor g j=leftover raw g (min (j+2) (length g)) := by
  unfold leftover divisor
  by_cases dbl:j+1<length g
  · rw [if_pos dbl,Nat.min_eq_left (by omega),Nat.div_div_eq_div_mul,pow_add,pow_two]
  · rw [if_neg dbl,Nat.min_eq_right (by omega),show length g=j+1 by omega,Nat.div_div_eq_div_mul,pow_succ]

theorem salt_digit (r : Bool) (raw : Raw) : getHigh r (readPlane raw) 0=saltCarry raw := by
  have E:=global_digit r raw (0 : Fin 5) 0 (by decide)
  exact E

theorem lane_values (s : MachineState) (r : Bool) (raw : Raw) (g : Fin 5) (j : Nat)
    (fit : j<length g) (p : s.pc=0x2194#64) (group : s.getReg .x26=.ofNat 64 (36*g.val)) (ix : s.getReg .x27=.ofNat 64 j)
    (rem : s.getReg .x28=.ofNat 64 (leftover raw g j%divisor g j))
    (magic : s.getReg .x31=0x3a206d3700000000#64) (rad : s.getReg .x8=36079) :
    ∃ t,Steps verifyImage s 6 12 t ∧ t.pc=0x21ac#64 ∧ t.getReg .x25=BitVec.ofNat 64 (36*g.val+j) ∧
      t.getReg .x28=.ofNat 64 (getHigh r (readPlane raw) (36*g.val+j)) ∧
      (j+1<length g → t.getReg .x10=.ofNat 64 (getHigh r (readPlane raw) (36*g.val+(j+1)))) ∧
      RegsPreserved [.x9,.x10,.x25,.x28] s t ∧ ∀ a,t.getMem a=s.getMem a := by
  obtain ⟨u,su,pu,ui,ur,um⟩:=WireHighControl.index s g j p group ix
  let v:=leftover raw g j%divisor g j
  have cap : v<36079*36079 := (Nat.mod_lt _ (divisor_pos _ _)).trans_le (divisor_cap _ _)
  have remU : (u.getReg .x28).toNat=v := by
    rw [ur _ (by decide),rem,BitVec.toNat_ofNat];exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨ut,pt,hi,lo,rt,mt⟩:=separate u pu (remU ▸ cap) ((ur _ (by decide)).trans magic) ((ur _ (by decide)).trans rad)
  rw [remU] at lo hi
  refine ⟨_,su.trans ut,pt,(rt _ (by decide)).trans ui,?_,?_,?_,fun a=>(mt a).trans (um a)⟩
  · rw [←residue_first r raw g j fit]
    change (out u).getReg .x28=BitVec.ofNat 64 (v%36079)
    rw [←lo,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  · intro sec
    rw [←residue_second r raw g j sec]
    change (out u).getReg .x10=BitVec.ofNat 64 (v/36079)
    rw [←hi,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  · intro reg hr
    exact (rt reg (by cases reg <;> first | decide | exact (hr (by decide)).elim)).trans
      (ur reg (by cases reg <;> first | decide | exact (hr (by decide)).elim))
#print axioms lane_values
#print axioms next_value
#print axioms salt_digit
end ShrincsGolfCandidate.Caps2833.WireHigh
end

section
namespace ShrincsGolfCandidate.Caps2833.WireHighCtx
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WireLow WireHigh
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 8192

theorem prefix_same {s t : MachineState} {r : Bool} {raw : Raw} {n : Nat}
    (mem : ∀ a,t.getMem a=s.getMem a) (pref : Prefix r raw s n) : Prefix r raw t n := by
  intro i hi;have h:=pref i hi;simpa only [topAt,retained32,mem] using h

theorem append_field {s t : MachineState} {r : Bool} {raw : Raw} (i : Fin 172)
    (fr : MemEqOutside [(WireLow.base i,WireLow.base i+24)] s t) (pref : Prefix r raw s (i.val+1))
    (top : topAt t i ((assemble r (readPlane raw)).nodes i)) : Prefix r raw t (i.val+2) := by
  intro j hj
  by_cases eq:i=j
  · subst j;exact top
  · have ne : i.val≠j.val := fun h=>eq (Fin.ext h)
    exact preserve_top eq fr (pref j (by omega))

theorem field_only {s t : MachineState} {lo hi : Nat} (small : 0x1c0000≤lo) (cap : hi≤0x1c0000+4248)
    (f : MemEqOutside [(lo,hi)] s t) : MemEqOutside [fields] s t := by
  intro a ha;apply f a;intro z hz;rcases List.mem_singleton.mp hz with rfl
  have H:=ha fields (by simp);simp only [fields] at H;omega

def firstChanges : List Reg := [.x7,.x9,.x15,.x28]
theorem first_part (s : MachineState) (p : Nat) (r : Bool) (raw : Raw) (g : Fin 5) (n : Nat) (small : n<173)
    (ctx : Base p raw g s) (pc : s.pc=0x21ac#64) (idx : s.getReg .x25=BitVec.ofNat 64 n)
    (hi : s.getReg .x28=.ofNat 64 (getHigh r (readPlane raw) n)) (pref : Prefix r raw s n) :
    ∃ (t : MachineState) (steps cost : Nat), Steps verifyImage s steps cost t ∧ cost≤21 ∧ t.pc=0x2240#64 ∧
       Prefix r raw t (n+1) ∧ RegsPreserved firstChanges s t ∧ MemEqOutside [fields] s t := by
  obtain ⟨u,su,pu,ur,um⟩:=WireHighControl.salt_branch s n small pc idx
  have ctxU : Base p raw g u := ctx.keep (fun j _=>ur j) (fun a _=>um a)
  have presU := prefix_same um pref
  by_cases z:n=0
  · subst n
    rw [if_pos rfl] at pu
    have hu : (u.getReg .x28).toNat=saltCarry raw := by
      rw [ur,hi,salt_digit,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have b:=(salt_lanes_bounds raw).2.2.2;omega)]
    have sp : u.getReg .x2+24=BitVec.ofNat 64 (p+24) := by rw [ctxU.sp];exact wordAddress _ _
    have offset : u.getMem (u.getReg .x2+24)=0x19ddffffffffffff#64 := by rw [sp];exact ctxU.limit
    have safe : (u.getReg .x2+24#64).toNat≥0x1c1078 := by
      change (u.getReg .x2+24).toNat≥0x1c1078
      rw [sp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have:=ctx.upper;omega)]
      have:=ctx.lower;omega
    obtain ⟨t,c,ut,cc,pt,rt,ft⟩:=WireHighSalt.salt u raw pu ctxU.dest ctxU.input ctxU.wide ctxU.bytes hu
      (stack_valid ctxU 24 (by decide) (by decide)) safe offset
    exact ⟨_,_,_,su.trans ut,by omega,pt,fun i h=>by omega,fun j h=>(rt j h).trans (ur j),
      fun a ha=>(field_only (by decide) (by decide) ft a ha).trans (um a)⟩
  · rw [if_neg z] at pu
    let i : Fin 172:=⟨n-1,by omega⟩
    have I : i.val+1=n := by dsimp [i];omega
    have off : u.getMem (u.getReg .x2+32)=19264 := by rw [ctxU.sp,show BitVec.ofNat 64 p+32=BitVec.ofNat 64 (p+32) from wordAddress p 32];exact ctxU.offset
    obtain ⟨t,k,c,ut,cc,pt,top,rt,ft⟩:=WireHighNode.first u r raw i pu ctxU.bytes (by rw [I];exact (ur _).trans idx)
      ctxU.lengthC (stack_valid ctxU 32 (by decide) (by decide)) off (by rw [I];exact (ur _).trans hi)
      ctxU.mask ctxU.stride ctxU.area
    have P := append_field i ft (by rw [I];exact presU) top
    have Fr := field_only (lo:=WireLow.base i) (hi:=WireLow.base i+24) (by unfold WireLow.base;omega)
      (by have := i.isLt;unfold WireLow.base;omega) ft
    refine ⟨_,_,_,su.trans ut,by omega,pt,?_,?_,fun a ha=>(Fr a ha).trans (um a)⟩
    · simpa only [show i.val+2=n+1 by omega] using P
    · intro reg hr;exact (rt reg (by cases reg <;> first | decide | exact (hr (by decide)).elim)).trans (ur reg)

#print axioms first_part
end ShrincsGolfCandidate.Caps2833.WireHighCtx
end

section
namespace ShrincsGolfCandidate.Caps2833.WireHighCtx
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WireLow WireHigh
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 8192

def nextCount (g : Fin 5) (j : Nat) := min (j+2) (WireHigh.length g)
def secondChanges : List Reg := [.x7,.x15,.x10]
theorem second_part (s : MachineState) (p : Nat) (r : Bool) (raw : Raw) (g : Fin 5) (j : Nat) (fit : j<WireHigh.length g)
    (even : j%2=0) (ctx : Base p raw g s) (pc : s.pc=0x2240#64)
    (idx : s.getReg .x25=BitVec.ofNat 64 (36*g.val+j)) (next : s.getReg .x21=.ofNat 64 (j+1))
    (hi : j+1<WireHigh.length g → s.getReg .x10=.ofNat 64 (getHigh r (readPlane raw) (36*g.val+(j+1))))
    (pref : Prefix r raw s (36*g.val+j+1)) :
    ∃ (t : MachineState) (steps cost : Nat), Steps verifyImage s steps cost t ∧ cost≤21 ∧ t.pc=0x20dc#64 ∧
       Prefix r raw t (36*g.val+nextCount g j) ∧ RegsPreserved secondChanges s t ∧ MemEqOutside [fields] s t := by
  obtain ⟨u,su,pu,ur,um⟩:=WireHighControl.has_second s g j fit pc ctx.length next
  have ctxU : Base p raw g u := ctx.keep (fun k _=>ur k) (fun a _=>um a)
  have presU := prefix_same um pref
  by_cases dbl:j+1<WireHigh.length g
  · rw [if_pos dbl] at pu
    have room : 36*g.val+j<172 := by
      have :=g.isLt;unfold WireHigh.length at dbl;split at dbl <;> omega
    let i : Fin 172:=⟨36*g.val+j,room⟩
    have ieven : i.val%2=0 := by dsimp [i];omega
    have off : u.getMem (u.getReg .x2+32)=19264 := by rw [ctxU.sp,show BitVec.ofNat 64 p+32=BitVec.ofNat 64 (p+32) from wordAddress p 32];exact ctxU.offset
    obtain ⟨t,k,c,ut,cc,pt,top,rt,ft⟩:=WireHighNode.second u r raw i ieven pu ctxU.bytes ((ur _).trans idx)
      ctxU.lengthC (stack_valid ctxU 32 (by decide) (by decide)) off
      (by change u.getReg .x10=BitVec.ofNat 64 (getHigh r (readPlane raw) ((36*g.val+j)+1));rw [Nat.add_assoc];exact (ur _).trans (hi dbl))
      ctxU.stride ctxU.area
    have P := append_field i ft presU top
    have Fr := field_only (lo:=WireLow.base i) (hi:=WireLow.base i+24) (by unfold WireLow.base;omega)
      (by have := i.isLt;unfold WireLow.base;omega) ft
    refine ⟨_,_,_,su.trans ut,by omega,pt,?_,fun a ha=>(rt a ha).trans (ur a),fun a ha=>(Fr a ha).trans (um a)⟩
    simpa only [nextCount,Nat.min_eq_left (by omega : j+2≤WireHigh.length g),i,Nat.add_assoc] using P
  · rw [if_neg dbl] at pu
    have left : 36*g.val+nextCount g j=36*g.val+j+1 := by unfold nextCount;omega
    exact ⟨_,1,1,su,by decide,pu,by rw [left];exact presU,fun j _=>ur j,fun a _=>um a⟩
#print axioms second_part
end ShrincsGolfCandidate.Caps2833.WireHighCtx
end

section
namespace ShrincsGolfCandidate.Caps2833.WireHighCtx
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WireLow WireHigh WireBank
open F5Caps2833.Wire F5Caps2833.Wire.RV WireDecodeReads
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192
def value (raw : Raw) (g : Fin 5) (j : Nat) := leftover raw g (min j (WireHigh.length g))
structure Cursor (p : Nat) (r : Bool) (raw : Raw) (g : Fin 5) (j k : Nat) (s : MachineState) : Prop where
  ctx : Base p raw g s
  pc : s.pc=(if j<WireHigh.length g then 0x20e4#64 else 0x227c#64)
  ra : s.getReg .x1=BitVec.ofNat 64 k
  width : s.getReg .x16=BitVec.ofNat 64 k
  ix : s.getReg .x27=BitVec.ofNat 64 j
  header : s.getWord32 (WireBank.slot (p+40) 19)=BitVec.ofNat 32 k
  bank : BankAt s (p+40) (count g) (value raw g j)
  fit : value raw g j<2^(32*k)
  cap : k≤count g
  fields : Prefix r raw s (36*g.val+min j (WireHigh.length g))

theorem count_max (g : Fin 5) : count g≤19 := by unfold count;split <;> decide
theorem field_regs {s t : MachineState} {p : Nat} (f : MemEqOutside [fields] s t) : MemEqOutside (writes p) s t := by
  intro a ha;apply f a;intro z hz;rcases List.mem_singleton.mp hz with rfl;exact ha fields (by simp [writes])
theorem field_bank {p : Nat} {s t : MachineState} {raw : Raw} {g : Fin 5} (ctx : Base p raw g s) (f : MemEqOutside [fields] s t)
    (i : Nat) (cap : i≤19) : t.getWord32 (WireBank.slot (p+40) i)=s.getWord32 (WireBank.slot (p+40) i) :=
  field_disjoint (lo:=0x1c0000) (hi:=0x1c0000+4248) (by have :=ctx.lower;omega) f i cap ctx.upper

def advanced (raw : Raw) (g : Fin 5) (j k : Nat) := trim (value raw g (j+2)) k

theorem popped (p : Nat) (r : Bool) (raw : Raw) (g : Fin 5) (j k : Nat) (s : MachineState) (old : Cursor p r raw g j k s)
    (live : j<WireHigh.length g) :
    let nk:=advanced raw g j k
    ∃ (t : MachineState) (n c : Nat), Steps verifyImage s n c t ∧ c≤16*k+8*(k-nk)+29 ∧ t.pc=0x2194#64 ∧
       t.getReg .x1=.ofNat 64 nk ∧ t.getReg .x16=.ofNat 64 nk ∧ t.getReg .x28=.ofNat 64 (leftover raw g j%WireHigh.divisor g j) ∧
       t.getReg .x21=.ofNat 64 (j+1) ∧ t.getWord32 (WireBank.slot (p+40) 19)=.ofNat 32 nk ∧ BankAt t (p+40) (count g) (value raw g (j+2)) ∧
       Base p raw g t ∧ Prefix r raw t (36*g.val+j) ∧ RegsPreserved (.x21::popRegs) s t ∧ MemEqOutside (writes p) s t := by
  dsimp only
  let ctx:=old.ctx
  have E : value raw g j=leftover raw g j := by unfold value;rw [Nat.min_eq_left live.le]
  have F : leftover raw g j/WireHigh.divisor g j=value raw g (j+2) := next_value raw g j live
  have reglo : s.getReg .x12=.ofNat 64 (p+40-4) := ctx.before
  have hd : WireDrop.header s=WireBank.slot (p+40) 19 := by
    unfold WireDrop.header;rw [ctx.sp];exact wordAddress p 116
  obtain ⟨t,n,c,st,cc,pt,ra,wd,rem,nx,h,b,rr,fr⟩:=pop_pair s g j (count g) k (leftover raw g j) (p+40) live old.cap (count_max g)
    (by have:=ctx.align;omega) (by omega) (by have:=ctx.upper;omega) (E ▸ old.fit) (old.pc.trans (if_pos live))
    ctx.length old.ix ctx.two ctx.one old.ra old.width reglo ctx.bank hd old.header (E ▸ old.bank)
  rw [F] at cc ra wd h b
  have allR : RegsPreserved changes s t := fun k hk=>rr k (by cases k <;> first | decide | exact (hk (by decide)).elim)
  have wf := bank_frame fr
  have P:=old.fields
  rw [Nat.min_eq_left live.le] at P
  exact ⟨_,_,_,st,cc,pt,ra,wd,rem,nx,h,b,ctx.keep allR wf,prefix_bank ctx.lower fr P,rr,wf⟩
#print axioms popped
end ShrincsGolfCandidate.Caps2833.WireHighCtx
end

section
namespace ShrincsGolfCandidate.Caps2833.WireHighCtx
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WireLow WireHigh WireBank
open F5Caps2833.Wire F5Caps2833.Wire.RV WireDecodeReads
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192
def outputChanges : List Reg := [.x7,.x9,.x10,.x15,.x25,.x27,.x28]

theorem both (p : Nat) (r : Bool) (raw : Raw) (g : Fin 5) (j : Nat) (s : MachineState) (ctx : Base p raw g s)
    (live : j<WireHigh.length g) (even : j%2=0) (pc : s.pc=0x2194#64) (ix : s.getReg .x27=.ofNat 64 j)
    (rem : s.getReg .x28=.ofNat 64 (leftover raw g j%WireHigh.divisor g j)) (next : s.getReg .x21=.ofNat 64 (j+1))
    (pref : Prefix r raw s (36*g.val+j)) :
    ∃ (t : MachineState) (n c : Nat), Steps verifyImage s n c t ∧ c≤56 ∧
       t.pc=(if j+2<WireHigh.length g then 0x20e4#64 else 0x227c#64) ∧ t.getReg .x27=.ofNat 64 (j+2) ∧
       Prefix r raw t (36*g.val+min (j+2) (WireHigh.length g)) ∧ RegsPreserved outputChanges s t ∧ MemEqOutside [fields] s t := by
  obtain ⟨x,sx,px,xi,lo,hi,xr,xm⟩:=lane_values s r raw g j live pc ctx.first ix rem ctx.magic ctx.one
  have ctxX : Base p raw g x := ctx.keep (fun k hk=>xr k (by cases k <;> first | decide | exact (hk (by decide)).elim)) (fun a _=>xm a)
  have room : 36*g.val+j<173 := by have:=g.isLt;unfold WireHigh.length at live;split at live <;> omega
  obtain ⟨u,n,c,xu,cu,pu,P,ur,um⟩:=first_part x p r raw g _ room ctxX px xi lo (prefix_same xm pref)
  have ctxU : Base p raw g u := ctxX.keep (fun k hk=>ur k (by cases k <;> first | decide | exact (hk (by decide)).elim)) (field_regs um)
  obtain ⟨v,m,e,uv,cv,pv,R,vr,vm⟩:=second_part u p r raw g j live even ctxU pu ((ur _ (by decide)).trans xi)
    ((ur _ (by decide)).trans ((xr _ (by decide)).trans next)) (fun h=>(ur _ (by decide)).trans (hi h)) P
  have prs : RegsPreserved [.x7,.x9,.x10,.x15,.x25,.x28] s v := by
    intro k hk
    exact (vr k (by cases k <;> first | decide | exact (hk (by decide)).elim)).trans
      ((ur k (by cases k <;> first | decide | exact (hk (by decide)).elim)).trans
       (xr k (by cases k <;> first | decide | exact (hk (by decide)).elim)))
  obtain ⟨t,vt,pt,idx,treg,tm⟩:=WireHighControl.next_pair v g j live pv ((prs _ (by decide)).trans ctx.length) ((prs _ (by decide)).trans ix)
  refine ⟨_,_,_,((sx.trans xu).trans uv).trans vt,by omega,pt,idx,prefix_same tm R,?_,?_⟩
  · intro k hk
    exact (treg k (by cases k <;> first | decide | exact (hk (by decide)).elim)).trans
      (prs k (by cases k <;> first | decide | exact (hk (by decide)).elim))
  · intro a ha;exact (tm a).trans ((vm a ha).trans ((um a ha).trans (xm a)))
#print axioms both
end ShrincsGolfCandidate.Caps2833.WireHighCtx
end

section
namespace ShrincsGolfCandidate.Caps2833.WireHighCtx
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WireLow WireHigh WireBank
open F5Caps2833.Wire F5Caps2833.Wire.RV WireDecodeReads
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 8192

theorem advance (p : Nat) (r : Bool) (raw : Raw) (g : Fin 5) (j k : Nat) (s : MachineState)
    (old : Cursor p r raw g j k s) (live : j<WireHigh.length g) (even : j%2=0) :
    let nk:=advanced raw g j k
    ∃ (t : MachineState) (n c : Nat), Steps verifyImage s n c t ∧ c≤16*k+8*(k-nk)+85 ∧
      Cursor p r raw g (j+2) nk t ∧ RegsPreserved changes s t ∧ MemEqOutside (writes p) s t := by
  dsimp only
  obtain ⟨u,np,cp,su,cb,pu,ra,wd,rem,nx,h,b,x,P,ur,uf⟩:=popped p r raw g j k s old live
  obtain ⟨t,n,c,ut,cc,pt,ix,T,rt,ft⟩:=both p r raw g j u x live even pu ((ur _ (by decide)).trans old.ix) rem nx P
  have Treg : RegsPreserved changes u t := fun k hk=>rt k (by cases k <;> first | decide | exact (hk (by decide)).elim)
  have Ureg : RegsPreserved changes s u := fun k hk=>ur k (by cases k <;> first | decide | exact (hk (by decide)).elim)
  have TF := field_regs (p:=p) ft
  have kmax: k≤19:=old.cap.trans (count_max g)
  have V : value raw g (j+2)<2^(32*k) := by
    have oldcap:=old.fit
    have E : value raw g j=leftover raw g j := by unfold value;rw [Nat.min_eq_left live.le]
    rw [E] at oldcap
    exact (next_value raw g j live ▸ (Nat.div_le_self (leftover raw g j) (WireHigh.divisor g j))).trans_lt oldcap
  have fit : value raw g (j+2)<2^(32*advanced raw g j k) := (trim_value _ k V).2
  have kc : advanced raw g j k≤count g := (WireDrop.trim_le _ _).trans old.cap
  refine ⟨_,_,_,su.trans ut,by omega,?_,fun a ha=>(Treg a ha).trans (Ureg a ha),uf.trans TF⟩
  exact ⟨x.keep Treg TF,pt,(rt _ (by decide)).trans ra,(rt _ (by decide)).trans wd,ix,
    (field_bank x ft _ (by decide)).trans h,fun i hi=>(field_bank x ft i (hi.le.trans (count_max g))).trans (b i hi),fit,kc,T⟩
#print axioms advance
end ShrincsGolfCandidate.Caps2833.WireHighCtx
end

section
namespace ShrincsGolfCandidate.Caps2833.WireHighCtx
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WireLow WireHigh WireBank
open F5Caps2833.Wire F5Caps2833.Wire.RV WireDecodeReads F5Caps2833.Wire.Cost
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
private def ws1 : List (BitVec 32) := [0x00400513,0xd6a284e3]
private theorem cfg1 : CodeAt verifyImage 0x227c#64 ws1 := Verify.Code.codeAt 1183 _ (by decide) (by decide +kernel)
shrincs_block finalGroup := symRun {} ws1 0x227c 2
private def ws2 : List (BitVec 32) := [0x0008051b,0xd60500e3]
private theorem cfg2 : CodeAt verifyImage 0x2284#64 ws2 := Verify.Code.codeAt 1185 _ (by decide) (by decide +kernel)
shrincs_block emptyGroup := symRun {} ws2 0x2284 2

abbrev accepts (g : Fin 5) (k : Nat) := g.val=4 ∨ k=0

theorem dispatch (s : MachineState) (g : Fin 5) (k : Fin 20) (pc : s.pc=0x227c#64)
    (group : s.getReg .x5=BitVec.ofNat 64 g.val) (width : s.getReg .x16=BitVec.ofNat 64 k.val) :
    ∃ (t : MachineState) (c : Nat), Steps verifyImage s c c t ∧ c≤4 ∧
        t.pc=(if accepts g k then 0x1fe8#64 else 0x228c#64) ∧ RegsPreserved [.x10] s t ∧ ∀ a,t.getMem a=s.getMem a := by
  let u:=finalGroup.res.toState s
  have st : Steps verifyImage s 2 2 u := symRun_sound finalGroup cfg1 s pc (by trivial)
  have f : u.pc=(if g.val=4 then 0x1fe8#64 else 0x2284#64) := by
    change (if (s.getReg .x5==4#64) then 0x1fe8#64 else 0x2284#64)=_
    rw [group];fin_cases g <;> rfl
  by_cases tail:g.val=4
  · rw [if_pos tail] at f
    exact ⟨_,2,st,by decide,by rw [if_pos (show accepts g k from Or.inl tail)];exact f,
      SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
  · rw [if_neg tail] at f
    have H:=symRun_sound emptyGroup cfg2 u f (by trivial)
    refine ⟨_,4,st.trans H,by decide,?_,?_,fun _=>rfl⟩
    · change (if ((wordResult .add ((s.getReg .x16).truncate 32) 0#32).signExtend 64==0#64)
        then 0x1fe8#64 else 0x228c#64)=_
      rw [width];simp only [accepts,tail,false_or]
      fin_cases k <;> rfl
    · intro a ha;cases a <;> first | exact (ha (by decide)).elim | rfl

theorem limbs_zero (v : Nat) : limbs v=0 ↔ v=0 := by
  constructor
  · intro h
    by_contra! pos
    have ge:=limbsAux_mono (Nat.one_le_iff_ne_zero.mpr pos) 19
    change 1≤limbs v at ge
    omega
  · rintro rfl;decide
theorem acceptance_value (raw : Raw) (g : Fin 5) (k : Nat) (width : k=limbs (leftover raw g (WireHigh.length g))) :
    accepts g k ↔ g.val=4 ∨ groupNat raw g<radix^36 := by
  unfold accepts
  by_cases tail:g.val=4
  · simp [tail]
  · simp only [tail,false_or,width,limbs_zero,leftover,WireHigh.length,if_neg tail]
    rw [Nat.div_eq_zero_iff];simp

#print axioms dispatch
#print axioms acceptance_value
end ShrincsGolfCandidate.Caps2833.WireHighCtx
end
