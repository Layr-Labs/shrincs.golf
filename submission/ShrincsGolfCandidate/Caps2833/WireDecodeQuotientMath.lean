import ShrincsGolfCandidate.Caps2833.WireDecodeQuotaSimplexABI
import ShrincsGolfCandidate.Caps2833.WireDecodeQuotientsABI
import ShrincsGolfCandidate.Caps2833.WireDecodeQuotaStart
import ShrincsGolfCandidate.Caps2833.WireDecodeQuotaProof.Body00
import ShrincsGolfCandidate.Caps2833.WireHighSweep
import ShrincsGolfCandidate.Caps2833.WireQuotaABI
import ShrincsGolfCandidate.Caps2833.WirePass
import ShrincsGolfCandidate.Caps2833.WireNormalize
import ShrincsGolfCandidate.Caps2833.WireExtraSecondAddress
import ShrincsGolfCandidate.Caps2833.WireHighSecond

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WireDecodeQuotients
open F5Caps2833.Wire F5Caps2833.Wire.RV F5Caps2833.Wire.Cost WireBank
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option exponentiation.threshold 24000

def vAt (r : Bool) (raw : Raw) (j : Nat) := WireQuota.tail raw / Radix.volume (qHigh r) j
theorem initial_value (r : Bool) (raw : Raw) : vAt r raw 0=WireQuota.tail raw := by simp [vAt,Radix.volume]
theorem next_value (r : Bool) (raw : Raw) (i : Fin 4) :
    vAt r raw i.val/qHigh r i.val=vAt r raw (i.val+1) := by
  unfold vAt;rw [Nat.div_div_eq_div_mul]
  congr 1;cases r <;> fin_cases i <;> decide +kernel
theorem digit_value (r : Bool) (raw : Raw) (i : Fin 4) :
    vAt r raw i.val%qHigh r i.val=Radix.digit (tailRad r) (readPlane raw 9) (29+i.val) := by
  rw [vAt,WireQuota.tail_raw,Nat.div_div_eq_div_mul,digit_formula]
  have E : Radix.volume (tailRad r) (29+i.val)=radix^29*Radix.volume (qHigh r) i.val ∧
       tailRad r (29+i.val)=qHigh r i.val := by cases r <;> fin_cases i <;> decide +kernel
  rw [E.1,E.2]
theorem final_value (r : Bool) (raw : Raw) : vAt r raw 4=WireDecodeBuckets.baseValue raw r := by
  have E : Radix.volume (qHigh r) 4=(qs r).prod := by cases r <;> decide +kernel
  exact (congrArg (fun d=>WireQuota.tail raw/d) E).trans (WireDecodeBuckets.after_quotient _ _).symm
theorem small_value (r : Bool) (raw : Raw) (j : Nat) : vAt r raw j<2^(32*5) := by
  have H : readPlane raw 9 < 2^587 := Radix.digit_lt widths _ 9 (by decide)
  have D : (2^587-1)/radix^29<2^(32*5) := by decide +kernel
  apply (Nat.div_le_self _ _).trans_lt
  rw [WireQuota.tail_raw];exact (Nat.div_le_div_right (show readPlane raw 9≤2^587-1 by omega)).trans_lt D
theorem bounds (r : Bool) (raw : Raw) (j : Nat) : let v:=vAt r raw j
    limbs v≤5 ∧ v<2^(32*limbs v) := by
  intro v
  have room:=small_value r raw j
  have H:=trimmed_count v 5 (by decide) room
  have L:=limbsAux_mono (show v≤2^(32*5)-1 by omega) 19
  exact ⟨L.trans (by decide +kernel),H.1 ▸ H.2⟩
#print axioms digit_value
#print axioms bounds
end ShrincsGolfCandidate.Caps2833.WireDecodeQuotients
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDecodeQuotients
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WireDecodeQuotaProof.Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
abbrev pairAddr (i : Fin 4) := BitVec.ofNat 64 (0x1c1020+16*i.val)
def pairAt (s : MachineState) (i : Fin 4) (q : Nat) := s.getMem (pairAddr i)=.ofNat 64 q ∧
  s.getMem (pairAddr i+8)=.ofNat 64 (q/2^64)

theorem write_pair (s : MachineState) (i : Fin 4) (q : Nat)
    (pc : s.pc=0x23e0#64) (idx : s.getReg .x5=.ofNat 64 i.val) (stride : s.getReg .x19=.ofNat 64 (16*i.val))
    (base : s.getReg .x29=0x1c1020#64) (four : s.getReg .x30=4#64)
    (hi : (s.getReg .x10).toNat=q/2^64) (lo : (s.getReg .x18).toNat=q%2^64) :
    let t:=b23e0 s
    Steps verifyImage s 5 5 t ∧ t.pc=(if i.val+1=4 then 0x251c#64 else 0x23f4#64) ∧
    t.getReg .x5=.ofNat 64 (i.val+1) ∧ pairAt t i q ∧ RegsPreserved [.x5,.x19] s t ∧
    (∀j,j≠pairAddr i → j≠pairAddr i+8 → t.getMem j=s.getMem j) ∧
    MemEqOutside [(0x1c1020,0x1c1060)] s t := by
  intro t
  have addr : s.getReg .x19+s.getReg .x29=pairAddr i := by
    rw [stride,base];fin_cases i <;> decide
  have OK : accessValid (pairAddr i) 8=true ∧ accessValid (pairAddr i+8) 8=true ∧ pairAddr i≠pairAddr i+8 := by
    fin_cases i <;> decide
  have A:=b23e0_steps s pc (by
    simp only [Result.obligs,b23e0Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,addr,BitVec.add_zero]
    exact ⟨OK.2.1,OK.1⟩)
  have outline (j : Word) : t.getMem j =
      (if j=pairAddr i+8 then s.getReg .x10 else if j=pairAddr i then s.getReg .x18 else s.getMem j) := by
    change (if j=(s.getReg .x19+s.getReg .x29)+8#64 then _ else if j=(s.getReg .x19+s.getReg .x29)+0#64 then _ else _) = _
    rw [addr,BitVec.add_zero]
    rfl
  have same (j : Word) (one : j≠pairAddr i) (two : j≠pairAddr i+8) : t.getMem j=s.getMem j := by
    rw [outline,if_neg two,if_neg one]
  refine ⟨A,?_,?_,?_,SymState.regsPreserved (by decide) s _,same,?_⟩
  · simp only [t,Result.toState_pc,b23e0Sym.res,E.eval,CmpOp.eval,BinOp.eval,idx,four]
    fin_cases i <;> decide
  · change s.getReg .x5+1#64=_
    rw [idx];exact (BitVec.ofNat_add ..).symm
  · constructor
    · rw [outline,if_neg OK.2.2,if_pos rfl];exact BitVec.eq_of_toNat_eq lo
    · rw [outline,if_pos rfl];rw [←hi,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  · intro j outside;apply same
    all_goals
      intro e;subst j
      have z:=outside (0x1c1020,0x1c1060) (by simp)
      fin_cases i <;> exact (by decide : ¬ _) z
#print axioms write_pair
end ShrincsGolfCandidate.Caps2833.WireDecodeQuotients
end

section
namespace ShrincsGolfCandidate.Caps2833.WireFront
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WireLow WireHigh WireBank WireHighCtx WireDecodeFrame
open F5Caps2833.Wire F5Caps2833.Wire.RV WireDecodeReads
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
def writes (p : Nat) : List (Nat×Nat) := [(p+16,p+152),WireHighCtx.fields]
def spBase (s : MachineState) := (s.getReg .x2).toNat-256
abbrev Sys (s t : MachineState) := ∀ j∈[Reg.x2,.x3,.x4],t.getReg j=s.getReg j

theorem toFront {p : Nat} {s t : MachineState} (bb : MachineState) (high : 256≤(bb.getReg .x2).toNat) (p0 : p=spBase bb) (f : MemEqOutside (writes p) s t) :
    MemEqOutside (WireDecodeTail.frontWrites bb) s t := by
  intro a ha;apply f a;intro z hz
  simp only [writes,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · have H:=ha (spBase bb,(bb.getReg .x2).toNat) (by simp [WireDecodeTail.frontWrites,spBase])
    dsimp only at *;subst p;unfold spBase at *;omega
  · exact ha fields (by simp [WireDecodeTail.frontWrites,fields])

theorem fromHigh {p : Nat} {s t : MachineState} (f : MemEqOutside (outerWrites p) s t) : MemEqOutside (writes p) s t := by
  intro a ha;apply f a;intro z hz;simp only [outerWrites,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · have H:=ha (p+16,p+152) (by simp [writes]);simp only at *;omega
  · exact ha fields (by simp [writes])
theorem fromLow {p : Nat} {s t : MachineState} (f : MemEqOutside [(0x1c0000,0x1c0000+4128)] s t) : MemEqOutside (writes p) s t := by
  intro a ha;apply f a;intro z hz;rcases List.mem_singleton.mp hz with rfl
  have H:=ha fields (by simp [writes]);simp only [fields] at H;omega
theorem fromQuota {p : Nat} {s t : MachineState} (f : MemEqOutside (WireQuota.writes p) s t) : MemEqOutside (writes p) s t := by
  intro a ha;apply f a;intro z hz;simp only [WireQuota.writes,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · have H:=ha (p+16,p+152) (by simp [writes]);simp only at *;omega
  · have H:=ha fields (by simp [writes]);simp only [fields] at H;omega

theorem intact_keep {bb s t : MachineState} {p : Nat} (lo : 0xb00000≤p) (hi : p≤0xe00000)
    (inv : intact bb s) (sp : s.getReg .x2=BitVec.ofNat 64 p) (sys : Sys s t) (f : MemEqOutside (writes p) s t) : intact bb t := by
  obtain ⟨R,G,T,F⟩:=inv
  refine ⟨(sys _ (by decide)).trans R,(sys _ (by decide)).trans G,(sys _ (by decide)).trans T,?_⟩
  intro i
  rw [sys .x2 (by decide),f];exact F i
  intro z hz;simp only [writes,List.mem_cons,List.not_mem_nil,or_false] at hz
  have I:=i.isLt
  rw [sp,wordAddress,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : p+(248-8*i.val)<2^64)]
  rcases hz with rfl|rfl <;> right <;> simp only [fields] <;> omega

theorem route_keep {p : Nat} {s t : MachineState} (lo : 0xb00000≤p) (hi : p≤0xe00000) (f : MemEqOutside (writes p) s t) :
    t.getMem (.ofNat 64 (p+8))=s.getMem (.ofNat 64 (p+8)) := by
  apply f;intro z hz;simp only [writes,List.mem_cons,List.not_mem_nil,or_false] at hz
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rcases hz with rfl|rfl
  · left;omega
  · right;simp only [fields];omega

theorem raw_keep {s t : MachineState} {raw : Raw} (bytes : wireAt s raw)
    (below : ∀ a : Word,a.toNat<0x3000 → t.getMem a=s.getMem a) : wireAt t raw := by
  unfold wireAt at bytes ⊢;rw [←bytes]
  apply BitVec.eq_of_getLsbD_eq;intro i room;have ir : i<8*2833:=room
  rw [readBuffer_getLsbD _ _ _ _ ir,readBuffer_getLsbD _ _ _ _ ir]
  unfold MachineState.getByte;rw [below]
  rw [alignToDword_toNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega

theorem rom_keep {s t : MachineState} (rom : constantsAt verifyImage s)
    (above : ∀ a : Word,0xf00000≤a.toNat → t.getMem a=s.getMem a) : constantsAt verifyImage t := by
  intro i hi;have H:=rom i hi
  unfold MachineState.getByte at H ⊢;rw [above];exact H
  have bound : i<440000 := by change i<verifyData.length at hi;simpa only [verifyData_length] using hi
  rw [verify_dataBase,wordAddress,alignToDword_toNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega
#print axioms rom_keep
#print axioms intact_keep
end ShrincsGolfCandidate.Caps2833.WireFront
end

section
namespace ShrincsGolfCandidate.Caps2833.WireQuota.Div
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WireDecodeQuotaProof.Block WireBank
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option exponentiation.threshold 4000
set_option maxRecDepth 8192
def changed : List Reg := [.x10,.x15,.x16,.x20,.x22]

theorem pass (s : MachineState) (p v k : Nat) (r : Bool) (i : Fin 4)
    (floor : 0xb00000≤p) (ceil : p≤0xe00000) (al : p%8=0) (short : k≤19) (fit : v<2^(32*k))
    (pc : s.pc=0x244c#64) (base : Fixed p r s) (idx : s.getReg .x5=.ofNat 64 i.val)
    (len : s.getReg .x20=.ofNat 64 k) (sz : s.getReg .x16=.ofNat 64 k) (rom : constantsAt verifyImage s)
    (hlen : s.getWord32 (WireBank.slot (p+40) 19)=.ofNat 32 k) (bank : BankAt s (p+40) 19 v) :
    let d:=qHigh r i.val
    let nk:=Cost.limbs (v/d)
    ∃ (t : MachineState) (n c : Nat), Steps verifyImage s n c t ∧ c≤16*k+8*(k-nk)+28 ∧ t.pc=0x24e4#64 ∧
       t.getReg .x20=.ofNat 64 nk ∧ t.getReg .x16=.ofNat 64 nk ∧ t.getReg .x10=.ofNat 64 (v%d) ∧
       t.getWord32 (WireBank.slot (p+40) 19)=.ofNat 32 nk ∧ BankAt t (p+40) 19 (v/d) ∧
       RegsPreserved changed s t ∧ MemEqOutside [(p+40,p+120)] s t := by
  intro d nk
  let a:=b244c s
  obtain ⟨A,ap,ac,ra,ma⟩:=test s ⟨k,by omega⟩ pc len
  change a.pc=(if k=0 then 0x24e0#64 else 0x2454#64) at ap
  by_cases zero : k=0
  · subst k
    have zv : v=0 := by simpa using Nat.eq_zero_of_le_zero (show v≤0 by simpa using fit)
    subst v
    rw [if_pos rfl] at ap
    have E:=b24e0_steps a ap (by trivial)
    have N : nk=0 := by dsimp [nk];rw [Nat.zero_div];decide
    rw [N]
    refine ⟨_,_,_,A.trans E,by omega,rfl,rfl,sz,?_,hlen,?_,?_,fun _ _=>rfl⟩
    · rw [Nat.zero_mod];exact ac
    · rw [Nat.zero_div];exact bank
    · intro j h;cases j <;> first | exact (h (by decide)).elim | rfl
  · rw [if_neg zero] at ap
    obtain ⟨x,ax,xp,xptr,xcarry,xden,rx,mx⟩:=prep a i r ⟨k,by omega⟩ ap ((ra _ (by decide)).trans idx)
      ((ra _ (by decide)).trans base.divisorBase) ((ra _ (by decide)).trans len)
      (WireFront.rom_keep rom (fun q _=>ma q))
    have R (j) (h : j∉[Reg.x10,.x16,.x20]) : x.getReg j=s.getReg j :=
      (rx j h).trans (ra j (by cases j <;> first | decide | exact (h (by decide)).elim))
    have M (q) : x.getMem q=s.getMem q := (mx q).trans (ma q)
    have B : BankAt x (p+40) 19 v := fun j hj=>(getWord32_congr _ _ M _).trans (bank j hj)
    have carry : remAbove v d k=0 := by unfold remAbove;rw [Nat.div_eq_of_lt fit,Nat.zero_mod]
    have addr : x.getReg .x12=.ofNat 64 (p+40-4) := by
      rw [R _ (by decide),base.bankBefore,show p+40-4=p+36 by omega]
    obtain ⟨y,xy,yp,rem,byq,head,ry,fy⟩:=lane_pass_header .quot (p+40) 19 v d (by omega) (by omega) (by omega)
      (by decide) (qbounded r i).1 (qbounded r i).2.1 k short x (by rw [if_neg zero];exact xp) addr
      xptr (by change x.getReg .x10=BitVec.ofNat 64 (remAbove v d k);rw [carry];exact xcarry) xden
      (mixed_start x (p+40) 19 k v d fit B)
    have H (j) (h : j∉changed) : y.getReg j=s.getReg j := by
      exact (ry j (by cases j <;> first | decide | exact (h (by decide)).elim)).trans
        (R j (by cases j <;> first | decide | exact (h (by decide)).elim))
    have yh : WireDrop.header y=WireBank.slot (p+40) 19 := by
      change y.getReg .x2+116#64=.ofNat 64 (p+40+4*19)
      rw [H _ (by decide),base.stack];exact (BitVec.ofNat_add ..).symm
    have yl:=head.trans ((getWord32_congr _ _ M _).trans hlen)
    obtain ⟨t,c,yt,yc,ep,r20,r16,th,tb,rt,ft⟩:=WireDrop.normalized .quot (p+40) 19 (v/d) (by omega) (by omega) (by decide)
      k short y yp ((H _ (by decide)).trans base.bank) yh yl byq
    have trimEq : trim (v/d) k=nk := (trimmed_count _ _ short ((Nat.div_le_self _ _).trans_lt fit)).1
    rw [trimEq] at yc r20 r16 th
    refine ⟨t,_,_,((A.trans ax).trans xy).trans yt,by omega,ep,r20,r16,(rt _ (by decide)).trans rem,th,tb,?_,?_⟩
    · intro j h;exact (rt j (by cases j <;> first | decide | exact (h (by decide)).elim)).trans (H j h)
    · intro q h;exact (ft q h).trans ((fy q h).trans (M q))
#print axioms pass
end ShrincsGolfCandidate.Caps2833.WireQuota.Div
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDecodeQuotients
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WireQuota
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
def changed : List Reg := [.x5,.x10,.x15,.x16,.x18,.x19,.x20,.x21,.x22]
theorem keep_fixed {p : Nat} {r : Bool} {s t : MachineState} (ctx : Fixed p r s)
    (R : RegsPreserved changed s t) : Fixed p r t := by
  constructor <;> first | exact (R _ (by decide)).trans ctx.stack | exact (R _ (by decide)).trans ctx.out |
    exact (R _ (by decide)).trans ctx.bankBefore | exact (R _ (by decide)).trans ctx.lowMask |
    exact (R _ (by decide)).trans ctx.fallback | exact (R _ (by decide)).trans ctx.stride |
    exact (R _ (by decide)).trans ctx.bitBase | exact (R _ (by decide)).trans ctx.capBase |
    exact (R _ (by decide)).trans ctx.fields | exact (R _ (by decide)).trans ctx.count |
    exact (R _ (by decide)).trans ctx.tableRow | exact (R _ (by decide)).trans ctx.divisorBase |
    exact (R _ (by decide)).trans ctx.bank | exact (R _ (by decide)).trans ctx.lastWord

private theorem each {p : Nat} {a : Word} (h : a.toNat<p+40 ∨ p+120≤a.toNat)
    (g : a.toNat<0x1c1020 ∨ 0x1c1060≤a.toNat) :
    ∀ x∈WireDecodeQuotients.writes p,a.toNat<x.1 ∨ x.2≤a.toNat := by
  intro x hx;simp only [WireDecodeQuotients.writes,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl <;> assumption

theorem keep_ro {p : Nat} {s t : MachineState} (upper : p≤0xe00000)
    (f : MemEqOutside (WireDecodeQuotients.writes p) s t) (ro : constantsAt verifyImage s) : constantsAt verifyImage t :=
  WireFront.rom_keep ro (fun a h=>f a (each (by omega) (by omega)))
theorem keep_wire {p : Nat} {s t : MachineState} {raw : Raw} (lower : 0xb00000≤p)
    (f : MemEqOutside (WireDecodeQuotients.writes p) s t) (wire : wireAt s raw) : wireAt t raw :=
  WireFront.raw_keep wire (fun a h=>f a (each (by omega) (by omega)))
theorem keep_offset {p : Nat} {s t : MachineState} (lower : 0xb00000≤p) (upper : p≤0xe00000)
    (f : MemEqOutside (WireDecodeQuotients.writes p) s t) :
    t.getMem (.ofNat 64 (p+32))=s.getMem (.ofNat 64 (p+32)) := by
  apply f;apply each <;> rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] <;> omega
theorem incl_bank {p : Nat} {s t : MachineState} (f : MemEqOutside [(p+40,p+120)] s t) :
    MemEqOutside (WireDecodeQuotients.writes p) s t := by
  intro a ha;apply f a;intro x hx;rcases List.mem_singleton.mp hx with rfl
  exact ha (p+40,p+120) (by simp [WireDecodeQuotients.writes])
theorem incl_pairs {p : Nat} {s t : MachineState} (f : MemEqOutside [(0x1c1020,0x1c1060)] s t) :
    MemEqOutside (WireDecodeQuotients.writes p) s t := by
  intro a ha;apply f a;intro x hx;rcases List.mem_singleton.mp hx with rfl
  exact ha (0x1c1020,0x1c1060) (by simp [WireDecodeQuotients.writes])

theorem before_bank {p : Nat} {s t : MachineState} (lower : 0xb00000≤p) (f : MemEqOutside [(p+40,p+120)] s t)
    (i : Fin 4) (q : Nat) (old : pairAt s i q) : pairAt t i q := by
  have P : (pairAddr i).toNat<0x1c1060 ∧ (pairAddr i+8).toNat<0x1c1060 := by fin_cases i <;> decide
  have mem (a : Word) (h : a.toNat<0x1c1060) := f a (by
    intro x hx;rcases List.mem_singleton.mp hx with rfl;left;exact (show a.toNat<p+40 by omega))
  exact ⟨(mem _ P.1).trans old.1,(mem _ P.2).trans old.2⟩
theorem later_store {s t : MachineState} (i j : Fin 4) (ne : j.val < i.val)
    (same : ∀a,a≠pairAddr i → a≠pairAddr i+8 → t.getMem a=s.getMem a)
    (q : Nat) (old : pairAt s j q) : pairAt t j q := by
  have dis : pairAddr j≠pairAddr i ∧ pairAddr j≠pairAddr i+8 ∧ pairAddr j+8≠pairAddr i ∧ pairAddr j+8≠pairAddr i+8 := by
    fin_cases i <;> fin_cases j <;> first | decide | exact False.elim ((by decide : ¬ _) ne)
  exact ⟨(same _ dis.1 dis.2.1).trans old.1,(same _ dis.2.2.1 dis.2.2.2).trans old.2⟩
#print axioms keep_fixed
end ShrincsGolfCandidate.Caps2833.WireDecodeQuotients
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDecodeQuotients
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WireQuota WireBank
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
abbrev Q (r : Bool) (raw : Raw) (i : Fin 4) := (assemble r (readPlane raw)).quotients i
structure State (p : Nat) (r : Bool) (raw : Raw) (j : Nat) (s : MachineState) : Prop where
  lower : 0xb00000≤p
  upper : p≤0xe00000
  align : p%8=0
  pc : s.pc = if j=4 then 0x251c#64 else 0x23f4#64
  base : Fixed p r s
  index : s.getReg .x5=.ofNat 64 j
  size : s.getReg .x16=.ofNat 64 (Cost.limbs (vAt r raw j))
  length : s.getReg .x20=.ofNat 64 (Cost.limbs (vAt r raw j))
  header : s.getWord32 (WireBank.slot (p+40) 19)=.ofNat 32 (Cost.limbs (vAt r raw j))
  bank : BankAt s (p+40) 19 (vAt r raw j)
  offset : s.getMem (.ofNat 64 (p+32))=19264
  table : constantsAt verifyImage s
  wire : wireAt s raw
  passed : ∀ i : Fin 4,i.val<j → Q r raw i<qCap r i
  stored : ∀ i : Fin 4,i.val<j → pairAt s i (Q r raw i)
def retained : List Reg := [.x10,.x15,.x16,.x18,.x19,.x20,.x21,.x22]
theorem assess (p : Nat) (r : Bool) (raw : Raw) (i : Fin 4) (s : MachineState) (ctx : State p r raw i.val s) :
    let q:=Q r raw i
    let v:=vAt r raw (i.val+1)
    ∃ (t : MachineState) (n c : Nat), Steps verifyImage s n c t ∧ c≤183 ∧
       t.pc=(if q<qCap r i then 0x23e0#64 else 0x228c#64) ∧ (t.getReg .x10).toNat=q/2^64 ∧
       t.getReg .x19=.ofNat 64 (16*i.val) ∧ (t.getReg .x18).toNat=q%2^64 ∧
       t.getReg .x16=.ofNat 64 (Cost.limbs v) ∧ t.getReg .x20=.ofNat 64 (Cost.limbs v) ∧
       t.getWord32 (WireBank.slot (p+40) 19)=.ofNat 32 (Cost.limbs v) ∧ BankAt t (p+40) 19 v ∧
       RegsPreserved retained s t ∧ MemEqOutside [(p+40,p+120)] s t := by
  intro q v
  obtain ⟨x,n,c,A,ac,ap,lo,mid,rx,mx⟩:=Read.field s p i r raw ctx.wire
    (by rw [ctx.pc,if_neg (Nat.ne_of_lt i.isLt)]) ctx.base ctx.index ctx.offset ctx.upper ctx.align
  have bx : Fixed p r x := keep_fixed ctx.base (fun j hj=>rx j (by cases j <;> first | decide | exact (hj (by decide)).elim))
  have ⟨kc,fit⟩:=bounds r raw i.val
  let v0:=vAt r raw i.val
  change Cost.limbs v0≤5 at kc
  let d:=qHigh r i.val
  have sz:=ctx.size
  obtain ⟨y,nn,cc,B,bc,bp,len,size,carry,hdr,bank,ry,fy⟩:=Div.pass x p v0 (Cost.limbs v0) r i ctx.lower ctx.upper
    ctx.align (by omega) fit ap bx ((rx _ (by decide)).trans ctx.index) ((rx _ (by decide)).trans ctx.length)
    ((rx _ (by decide)).trans sz) (WireFront.rom_keep ctx.table (fun a _=>mx a))
    ((getWord32_congr _ _ mx _).trans ctx.header) (fun j h=>(getWord32_congr _ _ mx _).trans (ctx.bank j h))
  have byFixed : Fixed p r y := keep_fixed bx (fun j hj=>ry j (by cases j <;> first | decide | exact (hj (by decide)).elim))
  have yframe : MemEqOutside [(p+40,p+120)] s y := fun a ha=>(fy a ha).trans (mx a)
  have ylo : (y.getReg .x18).toNat=q%2^64 := (congrArg BitVec.toNat (ry _ (by decide))).trans lo
  have ids : v0%d=Radix.digit (tailRad r) (readPlane raw 9) (29+i.val) := digit_value r raw i
  have ymid : ((Cmp.midWord y).truncate 32).toNat + 2^32*(v0%d)=q/2^64 := by
    unfold Cmp.midWord;rw [ry .x21 (by decide),ry .x19 (by decide),ids];exact mid
  have yidx := (ry .x5 (by decide)).trans ((rx _ (by decide)).trans ctx.index)
  obtain ⟨t,c3,C,c3c,tp,high,addr,rt,mt⟩:=Cmp.compare y p r i q (v0%d) bp yidx byFixed carry
    ((Nat.mod_lt _ (qbounded r i).1).trans (qbounded r i).2.1) ylo ymid (keep_ro ctx.upper (incl_bank yframe) ctx.table)
  have nv : v0/d=v := next_value r raw i
  have ylen : y.getReg .x20=.ofNat 64 (Cost.limbs v) := nv ▸ len
  have ysz : y.getReg .x16=.ofNat 64 (Cost.limbs v) := nv ▸ size
  have hlen : y.getWord32 (WireBank.slot (p+40) 19)=.ofNat 32 (Cost.limbs v) := nv ▸ hdr
  have Bv : BankAt y (p+40) 19 v := nv ▸ bank
  refine ⟨_,_,_,(A.trans B).trans C,by omega,tp,high,addr,(congrArg BitVec.toNat (rt _ (by decide))).trans ylo,
    (rt _ (by decide)).trans ysz,(rt _ (by decide)).trans ylen,(getWord32_congr _ _ mt _).trans hlen,
    fun j hj=>(getWord32_congr _ _ mt _).trans (Bv j hj),?_,fun a ha=>(mt a).trans (yframe a ha)⟩
  intro j hj
  exact (rt j (by cases j <;> first | decide | exact (hj (by decide)).elim)).trans
    ((ry j (by cases j <;> first | decide | exact (hj (by decide)).elim)).trans
       (rx j (by cases j <;> first | decide | exact (hj (by decide)).elim)))
#print axioms assess
end ShrincsGolfCandidate.Caps2833.WireDecodeQuotients
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDecodeQuotients
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WireQuota WireBank
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
abbrev sys (s t : MachineState) := ∀ j∈[Reg.x2,.x3,.x4],t.getReg j=s.getReg j

theorem single (p : Nat) (r : Bool) (raw : Raw) (i : Fin 4) (s : MachineState) (ctx : State p r raw i.val s) :
    ∃ (t : MachineState) (n c : Nat), Steps verifyImage s n c t ∧ c≤188 ∧ sys s t ∧
       MemEqOutside (WireDecodeQuotients.writes p) s t ∧
       (if Q r raw i<qCap r i then State p r raw (i.val+1) t else t.pc=0x228c#64) := by
  obtain ⟨a,n,c,A,ac,ap,hi,stride,lo,ws,wl,hdr,bk,ra,fr⟩:=assess p r raw i s ctx
  have ra' : RegsPreserved changed s a := fun j h=>ra j (by cases j <;> first | decide | exact (h (by decide)).elim)
  have f:=incl_bank fr
  by_cases valid : Q r raw i<qCap r i
  · simp only [if_pos valid] at ap ⊢
    let t:=WireDecodeQuotaProof.Block.b23e0 a
    obtain ⟨B,bp,idx,pair,rt,other,g⟩:=write_pair a i (Q r raw i) ap ((ra _ (by decide)).trans ctx.index)
      stride ((ra _ (by decide)).trans ctx.base.fields) ((ra _ (by decide)).trans ctx.base.count) hi lo
    have R : RegsPreserved changed s t := fun j h=>
      (rt j (by cases j <;> first | decide | exact (h (by decide)).elim)).trans (ra' j h)
    have G:=f.trans (incl_pairs g)
    have Bmem (j : Nat) (hj : j≤19) := WireHighCtx.field_disjoint (p:=p) (by have H:=ctx.lower;omega : 0x1c1060≤p) g j hj ctx.upper
    refine ⟨_,_,_,A.trans B,by omega,?_,G,ctx.lower,ctx.upper,ctx.align,bp,keep_fixed ctx.base R,idx,
      (rt _ (by decide)).trans ws,(rt _ (by decide)).trans wl,(Bmem 19 (by decide)).trans hdr,
      fun j hj=>(Bmem j (by omega)).trans (bk j hj),(keep_offset ctx.lower ctx.upper G).trans ctx.offset,
      keep_ro ctx.upper G ctx.table,keep_wire ctx.lower G ctx.wire,?_,?_⟩
    · intro j h;exact R j (by cases j <;> first | decide | exact (False.elim ((by decide : ¬ _) h)))
    · intro j hj
      by_cases last : j=i
      · subst j;exact valid
      · have diff : j.val≠i.val := fun h=>last (Fin.ext h)
        exact ctx.passed j (by omega)
    · intro j hj
      by_cases last : j=i
      · subst j;exact pair
      · have diff : j.val≠i.val := fun h=>last (Fin.ext h)
        have before : j.val < i.val := by omega
        exact later_store i j before other _ (before_bank ctx.lower fr j _ (ctx.stored j before))
  · simp only [if_neg valid] at ap ⊢
    refine ⟨_,_,_,A,by omega,?_,f,ap⟩
    intro j h;exact ra' j (by cases j <;> first | decide | exact (False.elim ((by decide : ¬ _) h)))
#print axioms single
end ShrincsGolfCandidate.Caps2833.WireDecodeQuotients
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDecodeQuotients
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WireQuota WireBank
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
def ResultAt (p : Nat) (r : Bool) (raw : Raw) (t : MachineState) := if under r raw then
  WireDecodeBuckets.Input p (WireDecodeBuckets.baseValue raw r) r t ∧ pairs t (assemble r (readPlane raw)) else t.pc=0x228c#64

theorem done (p : Nat) (r : Bool) (raw : Raw) (s : MachineState) (ctx : State p r raw 4 s) : ResultAt p r raw s := by
  have good : under r raw := fun i=>ctx.passed i i.isLt
  rw [ResultAt,if_pos good]
  have V:=final_value r raw
  have S:=ctx.size;have H:=ctx.header;have B:=ctx.bank
  rw [V] at S H B
  refine ⟨⟨ctx.lower,ctx.upper,ctx.align,by simpa using ctx.pc,ctx.base.stack,ctx.base.out,
     ctx.base.bankBefore,S,ctx.base.tableRow,H,B,WireDecodeBuckets.small_input raw r,WireDecodeBuckets.table_rom ctx.table r⟩,?_⟩
  intro i
  have P:=ctx.stored i i.isLt
  refine ⟨P.1,?_⟩
  have addr : BitVec.ofNat 64 (0x1c0000+4136+16*i.val)=pairAddr i+8 := by fin_cases i <;> decide
  unfold atWord;rw [addr];exact P.2

theorem loop (p : Nat) (r : Bool) (raw : Raw) (k : Nat) : ∀ (j : Nat),j+k=4 → ∀ (s : MachineState),State p r raw j s →
    ∃ (t : MachineState) (n c : Nat),Steps verifyImage s n c t ∧ c≤188*k ∧ sys s t ∧
        MemEqOutside (WireDecodeQuotients.writes p) s t ∧ ResultAt p r raw t := by
  induction k with
  | zero =>
    intro j size s ctx
    have e : j=4 := by omega
    subst j;exact ⟨s,0,0,Steps.refl _,by omega,fun _ _=>rfl,MemEqOutside.refl _ _,done p r raw s ctx⟩
  | succ k ih =>
    intro j size s ctx
    let i : Fin 4 := ⟨j,by omega⟩
    obtain ⟨a,n,c,A,ac,ra,fr,post⟩:=single p r raw i s ctx
    by_cases valid : Q r raw i<qCap r i
    · rw [if_pos valid] at post
      obtain ⟨t,m,d,B,bc,rt,ft,last⟩:=ih (j+1) (by omega) a post
      exact ⟨t,_,_,A.trans B,by omega,fun z hz=>(rt z hz).trans (ra z hz),fr.trans ft,last⟩
    · rw [if_neg valid] at post
      have fail : ¬under r raw := fun e=>valid (e i)
      exact ⟨a,n,c,A,by omega,ra,fr,by rw [ResultAt,if_neg fail];exact post⟩

theorem run : WireDecodeQuotients.Run 774 := by
  intro p r raw s atS
  have ⟨A,ap,ai,an,aw,ab,ag,ah,am⟩:=WireQuota.startup p r raw s atS
  let a:=WireQuota.startState s
  have initVal : vAt r raw 0=WireQuota.tail raw := initial_value r raw
  have initial : State p r raw 0 a := by
    refine ⟨atS.lower,atS.upper,atS.align,ap,ab,ai,?_,?_,?_,?_,(am _).trans atS.offset,
      WireFront.rom_keep atS.table (fun b _=>am b),raw_of_scratch (b:=0x3000) (by decide) atS.bytes (fun b _=>am b),
      fun i hi=>False.elim (Nat.not_lt_zero _ hi),fun i hi=>False.elim (Nat.not_lt_zero _ hi)⟩
    · rw [initVal];exact aw
    · rw [initVal];exact an
    · rw [initVal];exact (getWord32_congr _ _ am _).trans atS.header
    · rw [initVal];exact fun i hi=>(getWord32_congr _ _ am _).trans (atS.bank i hi)
  obtain ⟨t,n,c,T,tc,rt,ft,result⟩:=loop p r raw 4 0 rfl a initial
  have sysA : sys s a := by
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl
    · exact ab.stack.trans atS.sp.symm
    · exact ag
    · exact ah
  exact ⟨t,_,_,A.trans T,by omega,fun j hj=>(rt j hj).trans (sysA j hj),fun b h=>(ft b h).trans (am b),result⟩
#print axioms run
end ShrincsGolfCandidate.Caps2833.WireDecodeQuotients
end

section
namespace ShrincsGolfCandidate.Caps2833.WireFront
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WireLow WireHigh WireBank WireHighCtx WireDecodeFrame
open F5Caps2833.Wire F5Caps2833.Wire.RV WireDecodeReads
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
theorem retains_rom {s t : MachineState} {p : Nat} (ub : p≤0xe00000) (ro : constantsAt verifyImage s)
    (fr : MemEqOutside (writes p) s t) : constantsAt verifyImage t := rom_keep ro (by
  intro a hi;apply fr a;intro z hz;simp only [writes,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl <;> right <;> simp only [fields] <;> omega)
theorem low_to_quota (p : Nat) (r : Bool) (raw : Raw) (s : MachineState) (pnl : Panel p raw s)
    (high : Accepted p r raw 4 s) (route : s.getMem (.ofNat 64 (p+8))=.ofNat 64 (routeN r))
    (ro : constantsAt verifyImage s) :
    ∃ (t : MachineState) (c : Nat), Steps verifyImage s c c t ∧ c≤5125 ∧ WireQuota.Input p r raw t ∧
        Sys s t ∧ MemEqOutside (writes p) s t := by
  have P (i : Fin 172) : topAt s i ((assemble r (readPlane raw)).nodes i) :=
    high.nodes i (by change i.val+1<173;have:=i.isLt;omega)
  have st:=tight_material s raw r high.pc pnl.bytes pnl.input pnl.wide P
  obtain ⟨t,c,st,cb,pt,vals,rawT,reg,fr⟩:=st
  have keepW (i : Nat) (cap : i≤19) : t.getWord32 (WireBank.slot (p+40) i)=s.getWord32 (WireBank.slot (p+40) i) :=
    field_disjoint (lo:=0x1c0000) (hi:=0x1c0000+4128) (by have:=pnl.lower;omega) fr i cap pnl.upper
  have keep (i : Nat) (cap : i≤32) : t.getMem (.ofNat 64 (p+i))=s.getMem (.ofNat 64 (p+i)) := by
    apply fr;intro z hz;rcases List.mem_singleton.mp hz with rfl;right
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have:=pnl.upper;omega)]
    have:=pnl.lower;omega
  have full:=fromLow (p:=p) fr
  refine ⟨_,_,st,cb,?_,?_,full⟩
  · exact ⟨pnl.lower,pnl.upper,pnl.align,pt,(reg _ (by decide)).trans pnl.sp,(reg _ (by decide)).trans pnl.dest,
      (reg _ (by decide)).trans pnl.before,(reg _ (by decide)).trans pnl.mask,(reg _ (by decide)).trans pnl.input,
      (reg _ (by decide)).trans high.width,(reg _ (by decide)).trans pnl.wide,(reg _ (by decide)).trans pnl.lengthC,
      (reg _ (by decide)).trans pnl.stride,(reg _ (by decide)).trans pnl.area,(reg _ (by decide)).trans pnl.bank,
      (keepW 19 (by decide)).trans high.header,fun i hi=>(keepW i hi.le).trans (high.bank i hi),
      (keep 8 (by decide)).trans route,(keep 32 (by decide)).trans pnl.offset,retains_rom pnl.upper ro full,rawT,vals⟩
  · intro j hj;simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl <;> exact reg _ (by decide)
#print axioms low_to_quota
end ShrincsGolfCandidate.Caps2833.WireFront
end

section
namespace ShrincsGolfCandidate.Caps2833.WireFront
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WireLow WireHigh WireBank WireHighCtx WireDecodeFrame
open F5Caps2833.Wire F5Caps2833.Wire.RV WireDecodeReads
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

theorem starting (s : MachineState) (r : Bool) (raw : Raw) (pc : s.pc=0x1f30#64) (stk : stackOK s)
    (bytes : wireAt s raw) (ro : constantsAt verifyImage s) (route : s.getReg .x10=.ofNat 64 (routeN r)) :
    let p:=spBase s
    ∃ t,Steps verifyImage s 46 46 t ∧ intact s t ∧ MemEqOutside (WireDecodeTail.frontWrites s) s t ∧
       Panel p raw t ∧ Entry t r raw 0 ∧ constantsAt verifyImage t ∧ t.getMem (.ofNat 64 (p+8))=.ofNat 64 (routeN r) := by
  intro p
  let u:=saveState s
  let t:=WireSetup.init u
  obtain ⟨st,inv,fr⟩:=WireSetup.startup s pc stk
  obtain ⟨al,lo,hi,even⟩:=stk
  change _≤(s.getReg .x2).toNat at lo
  change (s.getReg .x2).toNat≤_ at hi
  change (s.getReg .x2).toNat%16=0 at al
  have lower : 0xb00000≤p := by dsimp [p,spBase];omega
  have upper : p≤0xe00000 := by dsimp [p,spBase];omega
  have align : p%8=0 := by dsimp [p,spBase];omega
  have rsp : s.getReg .x2-256=BitVec.ofNat 64 p := by dsimp [p,spBase];bv_omega
  have esp : t.getReg .x2=.ofNat 64 p := inv.1.trans rsp
  have usp : u.getReg .x2=.ofNat 64 p := (WireDecodeFrame.saved s).1.trans rsp
  have addr (k : Nat) : u.getReg .x2+BitVec.ofNat 64 k=BitVec.ofNat 64 (p+k) := by rw [usp,wordAddress]
  obtain ⟨here,_,grp,ones,rad,baseOut,before,mask,inp,wide,nC,stride,area,offset,two,bank,words,wordlen,magic⟩:=WireSetup.initial_constants u
  obtain ⟨rte,limit,start⟩:=WireSetup.startup_slots u
  have keepLow (a : Word) (h:a.toNat<0x3000) : t.getMem a=s.getMem a := by
    apply fr a;intro z hz;rcases List.mem_singleton.mp hz with rfl;left;change a.toNat<p;omega
  have keepHigh (a : Word) (h:0xf00000≤a.toNat) : t.getMem a=s.getMem a := by
    apply fr a;intro z hz;rcases List.mem_singleton.mp hz with rfl;right;change (s.getReg .x2).toNat≤a.toNat;omega
  have allfr : MemEqOutside (WireDecodeTail.frontWrites s) s t := by
    intro a ha;apply fr a;intro w hw;rcases List.mem_singleton.mp hw with rfl;exact ha _ (List.mem_cons_self ..)
  have L : t.getMem (.ofNat 64 (p+24))=0x19ddffffffffffff#64 := (congrArg t.getMem (addr 24).symm).trans limit
  have O : t.getMem (.ofNat 64 (p+32))=19264 := (congrArg t.getMem (addr 32).symm).trans start
  have ctx : Panel p raw t := ⟨lower,upper,align,esp,ones,rad,baseOut,before.trans (addr 36),mask,inp,wide,nC,
    stride,area,two,bank.trans (addr 40),words,wordlen,magic,raw_keep bytes keepLow,L,O⟩
  have RA : t.getMem (.ofNat 64 (p+8))=.ofNat 64 (routeN r) := (congrArg t.getMem (addr 8).symm).trans (rte.trans route)
  exact ⟨t,st,inv,allfr,ctx,⟨here,grp,offset,fun _ h=>by omega⟩,rom_keep ro keepHigh,RA⟩
#print axioms starting
end ShrincsGolfCandidate.Caps2833.WireFront
end

section
namespace ShrincsGolfCandidate.Caps2833.WireFront
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WireLow WireHigh WireBank WireHighCtx WireDecodeFrame
open F5Caps2833.Wire F5Caps2833.Wire.RV WireDecodeReads
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
theorem body (s : MachineState) (r : Bool) (raw : Raw) (pc : s.pc=0x1f30#64) (stk : stackOK s)
    (rom : constantsAt verifyImage s) (bytes : wireAt s raw) (route : s.getReg .x10=.ofNat 64 (routeN r)) :
    let p:=spBase s
    ∃ (t : MachineState) (n c : Nat),Steps verifyImage s n c t ∧ intact s t ∧ MemEqOutside (WireDecodeTail.frontWrites s) s t ∧
      (if good raw 4 then c≤30040 ∧ WireQuota.Input p r raw t else c≤24915 ∧ t.pc=0x228c#64) := by
  intro p
  obtain ⟨u,su,inv,fr,pu,E,ro,rt⟩:=starting s r raw pc stk bytes rom route
  obtain ⟨v,n,c,uv,cb,pv,regs,frame,S⟩:=all_groups p r raw u pu E
  have f:=fromHigh frame
  have sys : Sys u v := by intro j h;simp only [List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl <;> exact regs _ (by decide)
  have iv:=intact_keep pu.lower pu.upper inv pu.sp sys f
  have upper : 256≤(s.getReg .x2).toNat := by have H:=stk.2.1;omega
  have uf:=toFront s upper rfl f
  by_cases G : good raw 4
  · rw [if_pos G] at S
    obtain ⟨t,k,vt,cap,input,tr,tf⟩:=low_to_quota p r raw v pv S ((route_keep pu.lower pu.upper f).trans rt) (retains_rom pu.upper ro f)
    simp only [if_pos G]
    exact ⟨_,_,_,(su.trans uv).trans vt,intact_keep pv.lower pv.upper iv pv.sp tr tf,
      (fr.trans uf).trans (toFront s upper rfl tf),by omega,input⟩
  · rw [if_neg G] at S;simp only [if_neg G]
    exact ⟨_,_,_,su.trans uv,iv,fr.trans uf,by omega,S⟩
#print axioms body
end ShrincsGolfCandidate.Caps2833.WireFront
end

section
namespace ShrincsGolfCandidate.Caps2833.WireFront
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WireLow WireHigh WireBank WireHighCtx WireDecodeFrame
open F5Caps2833.Wire F5Caps2833.Wire.RV WireDecodeReads
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
theorem checks {raw : Raw} {r : Bool} (prior : good raw 4) : physicalChecks r raw ↔ WireQuota.valid r raw := by
  constructor
  · intro h;exact h.2
  · intro h;refine ⟨?_,h⟩
    intro k hk
    have H:=prior (⟨k,hk⟩ : Fin 4)
    have E:=group_plane raw (⟨k,by omega⟩ : Fin 5)
    exact E ▸ H

set_option linter.constructorNameAsVariable false in
theorem front_of_quota (fee : Nat) (budget : fee≤3663) (quota : WireQuota.Run fee) : WireDecodeTail.Front := by
  intro s r raw pc stk rom bytes route
  obtain ⟨u,n,c,su,iv,fr,G⟩:=body s r raw pc stk rom bytes route
  by_cases prior:good raw 4
  · rw [if_pos prior] at G
    obtain ⟨ce,enter⟩:=G
    let p:=spBase s
    obtain ⟨t,m,w,ut,cb,sys,ft,atT⟩:=quota p r raw u enter
    have tiny:=fromQuota ft
    have high : 256≤(s.getReg .x2).toNat := by have H:=stk.2.1;omega
    refine ⟨_,_,_,su.trans ut,intact_keep enter.lower enter.upper iv enter.sp sys tiny,fr.trans (toFront s high rfl tiny),?_⟩
    by_cases valid:WireQuota.valid r raw
    · rw [if_pos valid] at atT
      rw [decode_of_physicalChecks r raw ((checks prior).mpr valid)]
      exact ⟨by omega,atT⟩
    · rw [if_neg valid] at atT
      have fail : decode r raw=none := by
        by_contra! h
        exact valid ((checks prior).mp ((decode_iff_physicalChecks r raw).mp (Option.isSome_iff_ne_none.mpr h)))
      rw [fail];exact ⟨by omega,atT⟩
  · rw [if_neg prior] at G
    refine ⟨_,_,_,su,iv,fr,?_⟩
    rw [rejected prior];exact ⟨by omega,G.2⟩

theorem decode_spec_of_quota (fee : Nat) (budget : fee≤3663) (quota : WireQuota.Run fee) : DecodeSpec :=
  WireDecodeTail.compose (front_of_quota fee budget quota)
#print axioms front_of_quota
#print axioms decode_spec_of_quota
end ShrincsGolfCandidate.Caps2833.WireFront
end

section
namespace ShrincsGolfCandidate.Caps2833.WireQuotaJoin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

theorem frame_quotient {p : Nat} {s t : MachineState} (f : MemEqOutside (WireDecodeQuotients.writes p) s t) :
    MemEqOutside (WireQuota.writes p) s t := by
  intro a ha;apply f a;intro z hz
  have B:=ha (p+40,p+152) (by simp [WireQuota.writes])
  have D:=ha (0x1c1020,0x1c1098) (by simp [WireQuota.writes])
  simp only [WireDecodeQuotients.writes,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl <;> simp only at * <;> omega
theorem frame_buckets {p : Nat} {s t : MachineState} (f : MemEqOutside (WireDecodeBuckets.writes p) s t) :
    MemEqOutside (WireQuota.writes p) s t := by
  intro a ha;apply f a;intro z hz
  have B:=ha (p+40,p+152) (by simp [WireQuota.writes])
  simp only [WireDecodeBuckets.writes,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl <;> simp only at * <;> omega
theorem frame_simplex {p : Nat} {s t : MachineState} (f : MemEqOutside (WireQuotaSimplex.writes p) s t) :
    MemEqOutside (WireQuota.writes p) s t := by
  intro a ha;apply f a;intro z hz
  have B:=ha (p+40,p+152) (by simp [WireQuota.writes])
  have D:=ha (0x1c1020,0x1c1098) (by simp [WireQuota.writes])
  simp only [WireQuotaSimplex.writes,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl <;> simp only at * <;> omega

theorem preserve_pairs {p : Nat} {s u t : MachineState} (lo : 0xb00000≤p)
    (buck : MemEqOutside (WireDecodeBuckets.writes p) s u) (simplex : MemEqOutside (WireQuotaSimplex.writes p) u t)
    {m : Material} (h : WireDecodeQuotients.pairs s m) : WireDecodeQuotients.pairs t m := by
  have keep (a : Nat) (low : 0x1c1020≤a) (high : a<0x1c1060) :
       t.getMem (.ofNat 64 a)=s.getMem (.ofNat 64 a) := by
    have U : (.ofNat 64 a : Word).toNat=a := Nat.mod_eq_of_lt (by omega)
    rw [simplex,buck] <;> intro z hz <;>
      simp only [WireDecodeBuckets.writes,WireQuotaSimplex.writes,List.mem_cons,List.not_mem_nil,or_false] at hz <;>
      rw [U] <;> rcases hz with rfl|rfl <;> left <;> simp only <;> omega
  intro i
  have H:=i.isLt
  simpa only [atWord,keep _ (by omega : 0x1c1020≤0x1c0000+4128+16*i.val) (by omega),
    keep _ (by omega : 0x1c1020≤0x1c0000+4136+16*i.val) (by omega)] using h i

theorem preserve_nodes {p : Nat} {s t : MachineState} (lo : 0xb00000≤p)
    (f : MemEqOutside (WireQuota.writes p) s t) {m : Material} (h : ∀ i : Fin 172,fieldAt s i (m.nodes i)) :
    ∀ i : Fin 172,fieldAt t i (m.nodes i) := by
  have keep (a : Nat) (low : 0x1c0000≤a) (high : a<0x1c1020) :
       t.getMem (.ofNat 64 a)=s.getMem (.ofNat 64 a) := by
    apply f;intro z hz
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    simp only [WireQuota.writes,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl <;> left <;> simp only <;> omega
  intro i;have I:=i.isLt
  simpa only [fieldAt,atWord,keep (0x1c0000+24*i.val) (by omega) (by omega),
     keep (0x1c0000+24*i.val+8) (by omega) (by omega),keep (0x1c0000+24*i.val+16) (by omega) (by omega)] using h i

#print axioms preserve_pairs
#print axioms preserve_nodes
end ShrincsGolfCandidate.Caps2833.WireQuotaJoin
end
