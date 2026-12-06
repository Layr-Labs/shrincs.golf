import ShrincsGolfCandidate.Caps2833.WireNormalize
import ShrincsGolfCandidate.Caps2833.WirePaddedCost
import ShrincsGolfCandidate.Caps2833.WireExtraSecondAddress

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WireHighCtx
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WireLow WireHigh WireBank
open F5Caps2833.Wire F5Caps2833.Wire.RV F5Caps2833.Wire.Cost WireDecodeReads
set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 8192
def factors (g : Fin 5) (j : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => WireHigh.divisor g j::factors g (j+2) n
def pairs (g : Fin 5) := if g.val=4 then 15 else 18

theorem schedule (g : Fin 5) : factors g 0 (pairs g)=(if g.val=4 then tail else groups) ∧
   (∀ i<pairs g,2*i<WireHigh.length g) ∧ WireHigh.length g≤2*pairs g := by
  fin_cases g <;> refine ⟨by decide +kernel,?_,by decide⟩ <;> intro i hi <;>
    first | (change i<15 at hi;change 2*i<29;omega) | (change i<18 at hi;change 2*i<36;omega)
private theorem normal_charge (v : Nat) (ds : List Nat) : loadedCharge (limbs v) v ds=charge v ds := by cases ds <;> rfl
private theorem normalized_width (p : Nat) (r : Bool) (raw : Raw) (g : Fin 5) (s : MachineState) (j k : Nat)
    (old : Cursor p r raw g j k s) (live : j<WireHigh.length g) :
    advanced raw g j k=limbs (value raw g (j+2)) ∧ advanced raw g j k≤k := by
  have E : value raw g j=leftover raw g j := by unfold value;rw [Nat.min_eq_left live.le]
  have F : value raw g j/WireHigh.divisor g j=value raw g (j+2) := E ▸ next_value raw g j live
  have J := old.fit
  have incoming : value raw g (j+2)<2^(32*k) := F ▸ (Nat.div_le_self _ _).trans_lt J
  exact ⟨(trimmed_count _ _ (old.cap.trans (count_max g)) incoming).1,WireDrop.trim_le _ _⟩

theorem visit (p : Nat) (r : Bool) (raw : Raw) (g : Fin 5) (n : Nat) :
    ∀ (j k : Nat) (s : MachineState), Cursor p r raw g j k s → j%2=0 →
    (∀ i<n,j+2*i<WireHigh.length g) →
    ∃ (t : MachineState) (f m c : Nat), Steps verifyImage s m c t ∧
      c≤16*loadedCharge k (value raw g j) (factors g j n)+8*(k-f)+85*n ∧ f≤k ∧ (n=0 → f=k) ∧
      (0<n → f=limbs (value raw g (j+2*n))) ∧ Cursor p r raw g (j+2*n) f t ∧
      RegsPreserved changes s t ∧ MemEqOutside (writes p) s t := by
  induction n with
  | zero =>
    intro j k s old _ _
    exact ⟨s,k,0,0,Steps.refl _,by simp [factors,loadedCharge],le_rfl,fun _=>rfl,by omega,by simpa using old,
        RegsPreserved.refl _ _,MemEqOutside.refl _ _⟩
  | succ n ih =>
    intro j k s old even alive
    have live : j<WireHigh.length g := by simpa using alive 0 (by omega)
    have E : value raw g j=leftover raw g j := by unfold value;rw [Nat.min_eq_left live.le]
    have F : value raw g j/WireHigh.divisor g j=value raw g (j+2) := E ▸ next_value raw g j live
    let nk:=advanced raw g j k
    obtain ⟨width,wle⟩:=normalized_width p r raw g s j k old live
    obtain ⟨u,n₁,c₁,su,cb,here,r₁,f₁⟩:=advance p r raw g j k s old live even
    obtain ⟨t,f,n₂,c₂,ut,cc,le,empty,finished,out,r₂,f₂⟩:=ih (j+2) nk u here (by omega)
      (by intro i hi;have h:=alive (i+1) (by omega);omega)
    have step : j+2+2*n=j+2*(n+1) := by omega
    rw [step] at out finished
    change nk=limbs (value raw g (j+2)) at width
    change c₁≤16*k+8*(k-nk)+85 at cb
    rw [width,normal_charge] at cc
    change nk≤k at wle
    refine ⟨t,f,n₁+n₂,c₁+c₂,su.trans ut,?_,le.trans wle,by omega,?_,out,fun a ha=>(r₂ a ha).trans (r₁ a ha),f₁.trans f₂⟩
    · rw [factors,loadedCharge,F];omega
    · intro _
      cases n with
      | zero => simpa only [Nat.succ_eq_add_one,Nat.zero_add,Nat.mul_one] using (empty rfl).trans width
      | succ n => exact finished (by omega)
#print axioms visit
end ShrincsGolfCandidate.Caps2833.WireHighCtx
end

section
namespace ShrincsGolfCandidate.Caps2833.WireHighCtx
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WireLow WireHigh WireBank
open F5Caps2833.Wire F5Caps2833.Wire.RV WireDecodeReads
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
private def ws : List (BitVec 32) := [0x00128293,0x01013a83,0x221a8a93,0x00500513,0x2ca28a63]
private theorem cfg : CodeAt verifyImage 0x1fe8#64 ws := Verify.Code.codeAt 1018 _ (by decide) (by decide +kernel)
shrincs_block nextS := symRun {} ws 0x1fe8 5
theorem next_group (s : MachineState) (p : Nat) (raw : Raw) (g : Fin 5) (ctx : Base p raw g s)
    (pc : s.pc=0x1fe8#64) (mark : s.getMem (.ofNat 64 (p+16))=BitVec.ofNat 64 (bitOffset g 0)) :
    ∃ t,Steps verifyImage s 5 5 t ∧ t.pc=(if g.val=4 then 0x22cc#64 else 0x1ffc#64) ∧
        t.getReg .x5=BitVec.ofNat 64 (g.val+1) ∧ t.getReg .x21=BitVec.ofNat 64 (bitOffset (g.val+1) 0) ∧
        RegsPreserved [.x5,.x10,.x21] s t ∧ ∀ a,t.getMem a=s.getMem a := by
  have al : (s.getReg .x2).toNat%8=0 := by rw [ctx.sp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have:=ctx.upper;omega : p<2^64)];exact ctx.align
  have legal : accessValid (s.getReg .x2+16) 8=true := stack_valid ctx 16 (by decide) (by decide)
  have st : Steps verifyImage s 5 5 (nextS.res.toState s) := by
    apply symRun_sound nextS cfg s pc
    simp [Result.obligs,nextS.res,Oblig.all,Oblig.holds,Addr.eval,E.eval] <;> first | exact legal | exact al
  let t:=nextS.res.toState s
  refine ⟨_,st,?_,?_,?_,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
  · change (if (s.getReg .x5+1#64==5#64) then 0x22cc#64 else 0x1ffc#64)=_
    rw [ctx.group];fin_cases g <;> rfl
  · change s.getReg .x5+1#64=_
    rw [ctx.group];exact (BitVec.ofNat_add _ 1).symm
  · change s.getMem (s.getReg .x2+16#64)+545#64=_
    rw [ctx.sp,show BitVec.ofNat 64 p+16#64=BitVec.ofNat 64 (p+16) from wordAddress _ _,mark]
    fin_cases g <;> rfl
#print axioms next_group
end ShrincsGolfCandidate.Caps2833.WireHighCtx
end

section
namespace ShrincsGolfCandidate.Caps2833.WireHighCtx
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WireLow WireHigh WireBank
open F5Caps2833.Wire F5Caps2833.Wire.RV WireDecodeReads
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
def outerChanges : List Reg := [.x1,.x5,.x7,.x9,.x10,.x15,.x16,.x21,.x24,.x25,.x26,.x27,.x28]
def outerWrites (p : Nat) := [(p+16,p+120),fields]
structure Panel (p : Nat) (raw : Raw) (s : MachineState) : Prop where
  lower : 0xb00000≤p
  upper : p≤0xe00000
  align : p%8=0
  sp : s.getReg .x2=BitVec.ofNat 64 p
  ones : s.getReg .x6=0xffffffffffffffff#64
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
  words : s.getReg .x29=354
  wordlen : s.getReg .x30=65
  magic : s.getReg .x31=0x3a206d3700000000
  bytes : wireAt s raw
  limit : s.getMem (.ofNat 64 (p+24))=0x19ddffffffffffff#64
  offset : s.getMem (.ofNat 64 (p+32))=19264

theorem Panel.keep {p : Nat} {raw : Raw} {s t : MachineState} (ctx : Panel p raw s) (reg : RegsPreserved outerChanges s t)
    (fr : MemEqOutside (outerWrites p) s t) (slots : ∀ k∈[24,32],t.getMem (.ofNat 64 (p+k))=s.getMem (.ofNat 64 (p+k))) :
    Panel p raw t := by
  have B : wireAt t raw := by
    have H:=ctx.bytes
    unfold wireAt at H ⊢;rw [←H]
    apply BitVec.eq_of_getLsbD_eq;intro i room;have ir : i<8*2833:=room
    rw [readBuffer_getLsbD _ _ _ _ ir,readBuffer_getLsbD _ _ _ _ ir]
    unfold MachineState.getByte;rw [fr]
    intro z hz;simp only [outerWrites,List.mem_cons,List.not_mem_nil,or_false] at hz
    rw [alignToDword_toNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    have:=ctx.lower;rcases hz with rfl|rfl <;> left <;> simp only [fields] <;> omega
  exact ⟨ctx.lower,ctx.upper,ctx.align,(reg _ (by decide)).trans ctx.sp,(reg _ (by decide)).trans ctx.ones,
    (reg _ (by decide)).trans ctx.one,(reg _ (by decide)).trans ctx.dest,(reg _ (by decide)).trans ctx.before,
    (reg _ (by decide)).trans ctx.mask,(reg _ (by decide)).trans ctx.input,(reg _ (by decide)).trans ctx.wide,
    (reg _ (by decide)).trans ctx.lengthC,(reg _ (by decide)).trans ctx.stride,(reg _ (by decide)).trans ctx.area,
    (reg _ (by decide)).trans ctx.two,(reg _ (by decide)).trans ctx.bank,(reg _ (by decide)).trans ctx.words,
    (reg _ (by decide)).trans ctx.wordlen,(reg _ (by decide)).trans ctx.magic,B,(slots 24 (by decide)).trans ctx.limit,
    (slots 32 (by decide)).trans ctx.offset⟩

theorem narrow {p : Nat} {s t : MachineState} (fr : MemEqOutside (writes p) s t) : MemEqOutside (outerWrites p) s t := by
  intro a ha;apply fr a;intro z hz
  simp only [writes,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · have H:=ha (p+16,p+120) (by simp [outerWrites]);simp only at *;omega
  · exact ha fields (by simp [outerWrites])
theorem narrow_regs {s t : MachineState} (r : RegsPreserved changes s t) : RegsPreserved outerChanges s t :=
  fun i hi=>r i (by cases i <;> first | decide | exact (hi (by decide)).elim)
theorem aux_read {p : Nat} {raw : Raw} {s t : MachineState} (ctx : Panel p raw s) (fr : MemEqOutside (writes p) s t)
    (k : Nat) (h:k<40) : t.getMem (.ofNat 64 (p+k))=s.getMem (.ofNat 64 (p+k)) := by
  apply fr;apply stack_read <;> rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have:=ctx.upper;omega)]
  · omega
  · have:=ctx.lower;omega

theorem Panel.band {p : Nat} {raw : Raw} {s : MachineState} (h : Panel p raw s) (g : Fin 5)
    (grp : s.getReg .x5=BitVec.ofNat 64 g.val) (len : s.getReg .x24=.ofNat 64 (WireHigh.length g)) (idx : s.getReg .x26=.ofNat 64 (36*g.val)) :
    Base p raw g s := ⟨h.lower,h.upper,h.align,h.sp,grp,h.one,h.dest,h.before,h.mask,h.input,h.wide,h.lengthC,h.stride,
      h.area,h.two,h.bank,len,idx,h.magic,h.bytes,h.limit,h.offset⟩

theorem loaded (p : Nat) (r : Bool) (raw : Raw) (g : Fin 5) (s : MachineState) (pnl : Panel p raw s)
    (pc : s.pc=0x1ffc#64) (group : s.getReg .x5=BitVec.ofNat 64 g.val) (bit : s.getReg .x21=.ofNat 64 (bitOffset g 0))
    (pref : Prefix r raw s (36*g.val)) :
    ∃ (t : MachineState) (n c : Nat), Steps verifyImage s n c t ∧ c≤30*count g+23 ∧ Cursor p r raw g 0 (count g) t ∧
        Panel p raw t ∧ t.getMem (.ofNat 64 (p+16))=.ofNat 64 (bitOffset g 0) ∧ RegsPreserved outerChanges s t ∧
        MemEqOutside (outerWrites p) s t := by
  have lo:=pnl.lower;have hi:=pnl.upper
  obtain ⟨t,n,c,st,cc,pt,ra,len,start,idx,wd,bank,hdr,mark,rr,fr,strong⟩:=WireGroupSetup.load_group_exact raw g p pnl.align
    (by omega) (by omega) s pc pnl.sp group bit pnl.input pnl.words pnl.wordlen pnl.ones pnl.bytes
  have reg : RegsPreserved outerChanges s t := fun k hk=>rr k (by cases k <;> first | decide | exact (hk (by decide)).elim)
  have frame : MemEqOutside (outerWrites p) s t := by
    intro a ha;apply fr a;intro z hz;rcases List.mem_singleton.mp hz with rfl;exact ha (p+16,p+120) (by simp [outerWrites])
  have pnlT : Panel p raw t := pnl.keep reg frame (by
    intro k hk;simp only [List.mem_cons,List.not_mem_nil,or_false] at hk;apply strong <;>
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : p+k<2^64)] <;> omega)
  have savedPrefix : Prefix r raw t (36*g.val) := by
    intro i ij;have H:=pref i ij;unfold topAt retained32 at H ⊢;rw [fr];exact H
    intro z hz;rcases List.mem_singleton.mp hz with rfl;left;have I:=i.isLt
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold WireLow.base;omega)];unfold WireLow.base;omega
  have V : value raw g 0=groupNat raw g := by simp [value,leftover]
  have fit : groupNat raw g<2^(32*count g) := by
    have H : groupNat raw g<2^(bits g) := Nat.mod_lt _ (Nat.two_pow_pos _)
    exact H.trans_le (Nat.pow_le_pow_right (by decide) (by unfold bits count;split <;> decide))
  have pos : 0<WireHigh.length g := by unfold WireHigh.length;split <;> decide
  refine ⟨_,_,_,st,cc,?_,pnlT,mark,reg,frame⟩
  exact ⟨pnlT.band g ((rr _ (by decide)).trans group) len start,by rw [if_pos pos];exact pt,ra,wd,idx,hdr,
    by rw [V];exact bank,by rw [V];exact fit,le_rfl,by simpa using savedPrefix⟩
#print axioms loaded
end ShrincsGolfCandidate.Caps2833.WireHighCtx
end
