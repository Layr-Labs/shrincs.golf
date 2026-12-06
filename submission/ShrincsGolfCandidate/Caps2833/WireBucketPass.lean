import ShrincsGolfCandidate.Caps2833.WireDigitStep
import ShrincsGolfCandidate.Caps2833.WireBucketLane
import ShrincsGolfCandidate.Caps2833.WirePackGroupsInvoke
import ShrincsGolfCandidate.Caps2833.WirePaddedCost
import ShrincsGolfCandidate.Caps2833.WireReadFinish
import ShrincsGolfCandidate.Caps2833.WireDivisionBank
import ShrincsGolfCandidate.Caps2833.WireRouteRow10
import ShrincsGolfCandidate.Caps2833.WireLowTight15
import ShrincsGolfCandidate.Caps2833.WirePackStartNodes
import ShrincsGolfCandidate.Caps2833.WireLimb
import ShrincsGolfCandidate.Caps2833.WirePairDigits
import ShrincsGolfCandidate.Caps2833.WireRecoverNode

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WireBank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 230000

def cursor (b j : Nat) : Word := .ofNat 64 (b-4+4*j)

theorem at_slot (b j : Nat) (lo : 4≤b) : cursor b (j+1)=slot b j := by
  unfold cursor slot;congr 1;omega
theorem prev (b j : Nat) : cursor b (j+1)-4=cursor b j := by
  unfold cursor
  rw [show b-4+4*(j+1)=(b-4+4*j)+4 by omega,BitVec.ofNat_add];simp
theorem stop_iff (b j : Nat) (room : b<0xf00000) (hj : j≤19) : cursor b j=.ofNat 64 (b-4) ↔ j=0 := by
  constructor
  · intro e;have k:=congrArg BitVec.toNat e
    unfold cursor at k
    rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : b-4+4*j<2^64),
      Nat.mod_eq_of_lt (by omega : b-4<2^64)] at k;omega
  · rintro rfl;simp [cursor]

theorem bucket_pass (b cap n d : Nat) (al : b%8=0) (lo : 4≤b) (bound : b<0xf00000)
    (max : cap≤19) (pos : 0<d) (short : d<2^32) :
    ∀ j≤cap, ∀ s : MachineState, s.pc=(if j=0 then 0x25a0#64 else 0x257c#64) →
      s.getReg .x12=BitVec.ofNat 64 (b-4) → s.getReg .x7=cursor b j →
      s.getReg .x10=BitVec.ofNat 64 (remAbove n d j) → s.getReg .x16=BitVec.ofNat 64 d →
      mixed s b cap n d j →
      ∃ t,Steps verifyImage s (9*j) (15*j) t ∧ t.pc=0x25a0#64 ∧
        t.getReg .x10=BitVec.ofNat 64 (n%d) ∧ BankAt t b cap (n/d) ∧
        RegsPreserved [.x7,.x10,.x28] s t ∧ MemEqOutside [(b,b+80)] s t := by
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
    have ad : s.getReg .x7=slot b j := ptr.trans (at_slot b j lo)
    have ok : accessValid (s.getReg .x7) 4=true := by
      rw [ad];exact scratch_valid b j al bound (by omega)
    obtain ⟨u,st,up,uc,ud,preserved,written⟩:=WireDivide.bucketStep s p ok
    have shift : s.getReg .x7-4=cursor b j := (congrArg (·-4#64) ptr).trans (prev b j)
    rw [shift,base] at up
    rw [shift] at uc
    have jump : u.pc=(if j=0 then 0x25a0#64 else 0x257c#64) := by
      simpa only [stop_iff b j bound (by omega)] using up
    have item : s.getWord32 (slot b j)=BitVec.ofNat 32 (limb n j) := by
      simpa only [if_pos (Nat.lt_succ_self _)] using bank j (by omega)
    rw [carry,ad,item,denom] at ud written
    obtain ⟨newcarry,quot⟩:=word_division n d j pos short
    rw [quot] at written
    have ⟨newbank,frame⟩:=after_store s u b cap n d j al bound max (by omega) bank written
    obtain ⟨t,run,ep,rem,full,regs,outside⟩:=ih (by omega) u jump
      ((preserved _ (by decide)).trans base) uc (ud.trans newcarry)
      ((preserved _ (by decide)).trans denom) newbank
    exact ⟨t,(st.trans run).of_eq (by omega) (by omega),ep,rem,full,
      fun r hr=>(regs r hr).trans (preserved r hr),frame.trans outside⟩
#print axioms bucket_pass
end ShrincsGolfCandidate.Caps2833.WireBank
end

section
namespace ShrincsGolfCandidate.Caps2833.WireBank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 230000

theorem bucket_pass_header (b cap n d : Nat) (al : b%8=0) (lo : 4≤b) (bound : b<0xf00000)
    (max : cap≤19) (pos : 0<d) (short : d<2^32) :
    ∀ j≤cap, ∀ s : MachineState, s.pc=(if j=0 then 0x25a0#64 else 0x257c#64) →
      s.getReg .x12=BitVec.ofNat 64 (b-4) → s.getReg .x7=cursor b j →
      s.getReg .x10=BitVec.ofNat 64 (remAbove n d j) → s.getReg .x16=BitVec.ofNat 64 d →
      mixed s b cap n d j →
      ∃ t,Steps verifyImage s (9*j) (15*j) t ∧ t.pc=0x25a0#64 ∧
        t.getReg .x10=BitVec.ofNat 64 (n%d) ∧ BankAt t b cap (n/d) ∧
        t.getWord32 (slot b 19)=s.getWord32 (slot b 19) ∧ RegsPreserved [.x7,.x10,.x28] s t ∧ MemEqOutside [(b,b+80)] s t := by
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
    have ad : s.getReg .x7=slot b j := ptr.trans (at_slot b j lo)
    have ok : accessValid (s.getReg .x7) 4=true := by
      rw [ad];exact scratch_valid b j al bound (by omega)
    obtain ⟨u,st,up,uc,ud,preserved,written⟩:=WireDivide.bucketStep s p ok
    have shift : s.getReg .x7-4=cursor b j := (congrArg (·-4#64) ptr).trans (prev b j)
    rw [shift,base] at up
    rw [shift] at uc
    have jump : u.pc=(if j=0 then 0x25a0#64 else 0x257c#64) := by
      simpa only [stop_iff b j bound (by omega)] using up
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
      ((preserved _ (by decide)).trans base) uc (ud.trans newcarry)
      ((preserved _ (by decide)).trans denom) newbank
    exact ⟨t,(st.trans run).of_eq (by omega) (by omega),ep,rem,full,headEq.trans header,
      fun r hr=>(regs r hr).trans (preserved r hr),frame.trans outside⟩
#print axioms bucket_pass_header
end ShrincsGolfCandidate.Caps2833.WireBank
end

section
namespace ShrincsGolfCandidate.Caps2833.WireBank
open F5Caps2833.Wire.Cost
set_option autoImplicit false
set_option maxHeartbeats 150000

def trim (v : Nat) : Nat → Nat
 | 0 => 0
 | i+1 => if limb v i=0 then trim v i else i+1

theorem zero_top (v i : Nat) (hv : v<2^(32*(i+1))) : limb v i=0 ↔ v<2^(32*i) := by
  have E : 2^(32*(i+1))=2^32*2^(32*i) := by rw [←pow_add];congr 1;omega
  have small : v/2^(32*i)<2^32 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (E ▸ hv)
  unfold limb
  rw [Nat.mod_eq_of_lt small,Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)]

theorem all_lanes (v i : Nat) (lo : 2^(32*i)≤v) : limbsAux v i=i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have mono : 2^(32*i)≤2^(32*(i+1)) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [limbsAux,if_pos (mono.trans lo),ih (mono.trans lo)]

theorem trim_value (v i : Nat) (fit : v<2^(32*i)) :
    trim v i=limbsAux v i ∧ v<2^(32*trim v i) := by
  induction i with
  | zero => exact ⟨rfl,fit⟩
  | succ i ih =>
    by_cases zero : limb v i=0
    · have lt := (zero_top v i fit).mp zero
      have ⟨count,room⟩:=ih lt
      rw [trim,if_pos zero,limbsAux,if_neg (Nat.not_le_of_lt lt),Nat.add_zero]
      exact ⟨count,room⟩
    · have lo : 2^(32*i)≤v := by
        by_contra! h
        exact zero ((zero_top v i fit).mpr h)
      rw [trim,if_neg zero,limbsAux,if_pos lo,all_lanes v i lo]
      exact ⟨rfl,fit⟩

theorem unchanged_above (v k : Nat) (fit : v<2^(32*k)) :
    ∀ j,k≤j → limbsAux v j=limbsAux v k := by
  intro j hj
  obtain ⟨a,rfl⟩:=Nat.exists_eq_add_of_le hj
  induction a with
  | zero => simp
  | succ a ih =>
    have far : v<2^(32*(k+a)) := fit.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    change limbsAux v (k+a)+(if 2^(32*(k+a))≤v then 1 else 0)=limbsAux v k
    rw [if_neg (Nat.not_le_of_lt far),Nat.add_zero]
    exact ih (by omega)

theorem trimmed_count (v k : Nat) (cap : k≤19) (fit : v<2^(32*k)) :
    trim v k=limbs v ∧ v<2^(32*trim v k) := by
  have ⟨m,s⟩:=trim_value v k fit
  exact ⟨m.trans (unchanged_above v k fit 19 cap).symm,s⟩
#print axioms trimmed_count
end ShrincsGolfCandidate.Caps2833.WireBank
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDecodeReads
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv WireBank
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192
set_option exponentiation.threshold 24000

def groupNat (r : Raw) (g : Nat) := (r.toNat / 2^(19897+545*g)) % 2^(bits g)

private theorem crop (x n i : Nat) (room : 32*i≤n) :
    (x%2^n / 2^(32*i))%2^32=(x/2^(32*i))%2^(min 32 (n-32*i)) := by
  have P : 2^n=2^(32*i)*2^(n-32*i) := by rw [←pow_add];congr 1;omega
  rw [P,Nat.mod_mul_right_div_self]
  by_cases small : n-32*i≤32
  · rw [Nat.min_eq_right small,Nat.mod_eq_of_lt ((Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le
      (Nat.pow_le_pow_right (by decide) small))]
  · rw [Nat.min_eq_left (by omega),Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega))]

theorem limb_bits (raw : Raw) (g : Fin 5) (i : Fin (count g)) :
    limb (groupNat raw g) i=(raw.extractLsb' (bitOffset g i) (pieceWidth g i)).toNat := by
  have cap : 32*i.val≤bits g := by
    have H:=i.isLt
    by_cases last : g.val=4 <;> simp [bits,count,last] at * <;> omega
  unfold limb groupNat bitOffset pieceWidth
  rw [crop _ _ _ cap,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,←pow_add]

theorem widths (g : Fin 5) (i : Fin (count g)) : pieceWidth g i=32 ∨ pieceWidth g i=1 ∨ pieceWidth g i=11 := by
  have h:=i.isLt
  unfold pieceWidth bits count at *
  by_cases last : g.val=4 <;> simp only [last,if_true,if_false] at * <;> omega

theorem packed_slice (v : Word) (n : Nat) (hw : n=32 ∨ n=1 ∨ n=11) :
    (WireRows.masked v n)=((v.truncate n).zeroExtend 32) := by
  obtain rfl|rfl|rfl:=hw
  · rw [WireRows.masked32];rfl
  · unfold WireRows.masked
    apply BitVec.eq_of_getLsbD_eq;intro i hi
    interval_cases i <;> simp [BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_and,
      BitVec.getLsbD_not,BitVec.getElem_setWidth]
  · unfold WireRows.masked
    apply BitVec.eq_of_getLsbD_eq;intro i hi
    interval_cases i <;> simp [BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_and,
      BitVec.getLsbD_not,BitVec.getElem_setWidth]

theorem input_digit (s : MachineState) (raw : Raw) (wire : wireAt s raw) (g : Fin 5) (i : Fin (count g)) :
    WireRows.masked (merged s g i) (pieceWidth g i)=BitVec.ofNat 32 (limb (groupNat raw g) i) := by
  rw [packed_slice _ _ (widths g i),observed s raw wire g i,limb_bits,BitVec.ofNat_toNat]
#print axioms input_digit
end ShrincsGolfCandidate.Caps2833.WireDecodeReads
end

section
namespace ShrincsGolfCandidate.Caps2833.WireGroupFill
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV WireDecodeReads
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192
abbrev changing : List Reg := [.x1,.x10,.x16,.x21,.x24,.x25,.x26,.x27,.x28]
abbrev dest (b i : Nat) : Word := .ofNat 64 (b+4*i)
def committed (s : MachineState) :=
  let t:=maskState s
  let u:=(t.setWord32 (t.getReg .x28) ((t.getReg .x16).truncate 32)).setPC 0x204c
  let v:=(u.setReg .x16 ((u.getWord32 (u.getReg .x2+116)).zeroExtend 64)).setPC 0x2050
  advanceState v

theorem commit_steps (s : MachineState) (p : s.pc=0x203c#64)
    (ok : accessValid (s.getReg .x28) 4=true) (header : accessValid (s.getReg .x2+116) 4=true) :
    Steps verifyImage s 10 10 (committed s) := by
  let t:=maskState s
  let u:=(t.setWord32 (t.getReg .x28) ((t.getReg .x16).truncate 32)).setPC 0x204c
  let v:=(u.setReg .x16 ((u.getWord32 (u.getReg .x2+116)).zeroExtend 64)).setPC 0x2050
  exact (((mask_steps s p).trans (commit_word t rfl ok)).trans (load_count u rfl header)).trans (advance_steps v rfl)

theorem masked_digit (g : Fin 5) (i : Fin (count g)) (s : MachineState) (d : Word)
    (valD : s.getReg .x25=d) (size : s.getReg .x16=.ofNat 64 (pieceWidth g i)) (ones : s.getReg .x6=0xffffffffffffffff#64) :
    ((maskState s).getReg .x16).truncate 32=WireRows.masked d (pieceWidth g i) := by
  simp only [maskState,Result.toState_getReg,maskSym.res,RegFile.get,E.eval,BinOp.eval,valD,size,ones]
  obtain hw|hw|hw:=widths g i <;> rw [hw] <;> rfl

theorem commit_mem (s : MachineState) (a : Word) : (committed s).getMem a=
    (s.setWord32 (s.getReg .x28) (((maskState s).getReg .x16).truncate 32)).getMem a := rfl
theorem commit_regs (s : MachineState) : RegsPreserved changing s (committed s) := by
  intro r hr
  cases r <;> first | exact (hr (by decide)).elim | rfl
theorem commit_cursors (s : MachineState) : (committed s).getReg .x10=s.getReg .x10+1 ∧
    (committed s).getReg .x28=s.getReg .x28+4 ∧ (committed s).getReg .x21=s.getReg .x21+32 := ⟨rfl,rfl,rfl⟩

theorem remaining_width (g : Fin 5) (i : Nat) (next : i+1<count g) (s : MachineState)
    (cur : s.getReg .x24=.ofNat 64 (bits g-32*i)) :
    (committed s).getReg .x24=.ofNat 64 (bits g-32*(i+1)) := by
  simp only [committed,advanceState,Result.toState_getReg,advanceSym.res,RegFile.get,E.eval,BinOp.eval]
  change (wordResult .add ((s.getReg .x24).truncate 32) 0xffffffe0#32).signExtend 64=_
  rw [cur]
  by_cases tail : g.val=4
  · have h : i≤17 := by simp [count,tail] at next;omega
    simp only [bits,tail,if_true]
    interval_cases i <;> rfl
  · have h : i≤16 := by simp [count,tail] at next;omega
    simp only [bits,tail,if_false]
    interval_cases i <;> rfl
#print axioms commit_steps
#print axioms remaining_width
end ShrincsGolfCandidate.Caps2833.WireGroupFill
end

section
namespace ShrincsGolfCandidate.Caps2833.WireGroupFill
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV WireDecodeReads
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

def InGroup (r : Raw) (g : Fin 5) (b j : Nat) (s : MachineState) : Prop :=
  s.pc=(if j=count g then 0x20ac#64 else 0x2064#64) ∧
  s.getReg .x2+116=dest b 19 ∧ s.getReg .x10=.ofNat 64 j ∧ s.getReg .x28=dest b j ∧
  (j<count g → s.getReg .x24=.ofNat 64 (bits g-32*j)) ∧ s.getReg .x21=.ofNat 64 (bitOffset g j) ∧
  s.getReg .x14=0xb60 ∧ s.getReg .x29=354 ∧ s.getReg .x30=65 ∧ s.getReg .x6=0xffffffffffffffff#64 ∧
  s.getWord32 (dest b 19)=.ofNat 32 (count g) ∧
  (∀ i<j,s.getWord32 (dest b i)=.ofNat 32 (WireBank.limb (groupNat r g) i)) ∧ wireAt s r ∧
  (j=count g → s.getReg .x16=.ofNat 64 (count g))

theorem count_le (g : Fin 5) : count g≤19 := by unfold count;split <;> decide

theorem row (r : Raw) (g : Fin 5) (b : Nat) (align : b%8=0) (lo : 0x3000≤b) (bound : b<0xf00000)
    (i : Fin (count g)) (s : MachineState) (inv : InGroup r g b i s) :
    ∃ (t : MachineState) (n : Nat), Steps verifyImage s n n t ∧ n≤30 ∧ InGroup r g b (i.val+1) t ∧
      RegsPreserved changing s t ∧ MemEqOutside [(b,b+80)] s t := by
  have cap:=count_le g
  have hi:=i.isLt
  obtain ⟨pc,sp,idx,ptr,wid,off,k14,k29,k30,ones,header,words,raw,_⟩:=inv
  rw [if_neg hi.ne] at pc
  obtain ⟨u,n,st,nn,up,dg,wid',regs,mem⟩:=all_rows g i s ⟨pc,k14,off,wid hi,k29,k30⟩
  have rsp: u.getReg .x2+116=dest b 19 := (congrArg (·+116#64) (regs _ (by decide))).trans sp
  have rptr: u.getReg .x28=dest b i := (regs _ (by decide)).trans ptr
  have ridx: u.getReg .x10=.ofNat 64 i.val := (regs _ (by decide)).trans idx
  have roff: u.getReg .x21=.ofNat 64 (bitOffset g i) := (regs _ (by decide)).trans off
  have h1:=commit_steps u up (by rw [rptr];exact scratch_valid b i align bound (by omega))
    (by rw [rsp];exact scratch_valid b 19 align bound (by decide))
  have wd:=masked_digit g i u _ dg wid' ((regs _ (by decide)).trans ones)
  let d := WireRows.masked (merged s g i) (pieceWidth g i)
  have m (a : Word) : (committed u).getMem a=(u.setWord32 (dest b i) d).getMem a := by rw [commit_mem,rptr,wd]
  have rq (j : Nat): u.getWord32 (dest b j)=s.getWord32 (dest b j) := getWord32_congr _ _ mem _
  have stable (j : Nat) (hj : j<20) (ne : i.val≠j) : (committed u).getWord32 (dest b j)=s.getWord32 (dest b j) := by
    rw [getWord32_congr _ _ m,scratch_other b i j align bound (by omega) hj ne,rq]
  have hd : (committed u).getWord32 (dest b 19)=.ofNat 32 (count g) := (stable 19 (by decide) (by omega)).trans header
  have natCount : ((BitVec.ofNat 32 (count g)).zeroExtend 64)=BitVec.ofNat 64 (count g) := by
    by_cases last : g.val=4 <;> simp [count,last]
  have atNext : (committed u).pc=(if i.val+1=count g then 0x20ac#64 else 0x2064#64) := by
    unfold committed
    apply next_pc _ _ _ hi cap
    · exact ridx
    · change ((committed u).getWord32 (u.getReg .x2+116)).zeroExtend 64=_
      rw [rsp,hd,natCount]
  have preserved : RegsPreserved changing s (committed u) := by
    intro j hj
    exact (commit_regs u _ hj).trans (regs _ (by cases j <;> first | decide | exact (hj (by decide)).elim))
  have frame : MemEqOutside [(b,b+80)] s (committed u) := by
    intro a ha;rw [m,scratch_store b i align bound (by omega) u d a ha,mem]
  obtain ⟨j1,pt1,of1⟩:=commit_cursors u
  refine ⟨_,n+10,st.trans h1,by omega,?_,preserved,frame⟩
  refine ⟨atNext,(congrArg (·+116#64) (preserved _ (by decide))).trans sp,?_,?_,?_,?_,(preserved _ (by decide)).trans k14,
    (preserved _ (by decide)).trans k29,(preserved _ (by decide)).trans k30,(preserved _ (by decide)).trans ones,hd,?_,raw_of_scratch lo raw frame,?_⟩
  · rw [j1,ridx];bv_omega
  · rw [pt1,rptr];unfold dest;bv_omega
  · intro hn;exact remaining_width g i hn u ((regs _ (by decide)).trans (wid hi))
  · rw [of1,roff];unfold bitOffset;bv_omega
  · intro j hj
    by_cases e : j=i.val
    · subst j;rw [getWord32_congr _ _ m,read_after_store32];exact input_digit s r raw g i
    · rw [stable j (by omega) (Ne.symm e)];exact words j (by omega)
  · intro _
    change ((committed u).getWord32 (u.getReg .x2+116)).zeroExtend 64=_
    rw [rsp,hd,natCount]

theorem fill (r : Raw) (g : Fin 5) (b : Nat) (align : b%8=0) (lo : 0x3000≤b) (bound : b<0xf00000)
    (s : MachineState) (ini : InGroup r g b 0 s) :
    ∀ j≤count g,∃ (t : MachineState) (n : Nat), Steps verifyImage s n n t ∧ n≤30*j ∧ InGroup r g b j t ∧
      RegsPreserved changing s t ∧ MemEqOutside [(b,b+80)] s t := by
  intro j
  induction j with
  | zero => intro _;exact ⟨s,0,Steps.refl _,by decide,ini,RegsPreserved.refl _ _,MemEqOutside.refl _ _⟩
  | succ j ih =>
    intro hj
    obtain ⟨u,k,hk,bk,U,ku,mu⟩:=ih (by omega)
    obtain ⟨t,c,hc,bc,T,ct,mt⟩:=row r g b align lo bound ⟨j,by omega⟩ u U
    exact ⟨t,k+c,hk.trans hc,by omega,T,(fun a h=>(ct a h).trans (ku a h)),mu.trans mt⟩
#print axioms fill
end ShrincsGolfCandidate.Caps2833.WireGroupFill
end

section
namespace ShrincsGolfCandidate.Caps2833.WireGroupSetup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WirePath
open F5Caps2833.Wire F5Caps2833.Wire.RV WireDecodeReads
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

def setupA : Block := ⟨0x1ffc,[0x24b00c13,0x00400513,0x00a28463]⟩
def setupB : Block := ⟨0x2008,[0x22100c13]⟩
def setupC : Block := ⟨0x200c,[0x00000513,0x01fc0813,0x00585813]⟩
theorem ca : CodeAt verifyImage setupA.pc setupA.code := Verify.Code.codeAt 1023 _ (by decide) (by decide +kernel)
theorem cb : CodeAt verifyImage setupB.pc setupB.code := Verify.Code.codeAt 1026 _ (by decide) (by decide +kernel)
theorem cc : CodeAt verifyImage setupC.pc setupC.code := Verify.Code.codeAt 1027 _ (by decide) (by decide +kernel)
def setup (g : Nat) : List Block := if g=4 then [setupA,setupC] else [setupA,setupB,setupC]
def length (g : Nat) : Nat := if g=4 then 29 else 36
private def seed (g : Nat) : SymState := {SymState.init with regs:={RegFile.init with r5:=.c (.ofNat 64 g)}}
private def runSetup (g : Nat) : Option Result := do
  let c ← walk {} 0x2018 (setup g) (seed g)
  if c.guards.all WireRows.guardOK then some ⟨c.st,.c 0x2018,.endOfCode,c.steps,c.cycles⟩ else none
private theorem prepare {g : Nat} {s : MachineState} {t : Result} (calcOk : runSetup g=some t) (pc : s.pc=0x1ffc#64)
    (group : s.getReg .x5=.ofNat 64 g) (empty : t.st.obl=[]) :
    Steps verifyImage s t.steps t.cycles (t.toState s) := by
  have eq : (seed g).toState s 0x1ffc#64=s := by
    apply MachineState.ext' (a:=(seed g).toState s 0x1ffc#64) (b:=s) ?_ rfl rfl pc.symm rfl rfl rfl rfl
    funext j;cases j <;> first | exact group.symm | rfl
  unfold runSetup at calcOk
  cases h : walk {} 0x2018 (setup g) (seed g) with
  | none => rw [h] at calcOk;cases calcOk
  | some z =>
    rw [h] at calcOk
    change (if z.guards.all WireRows.guardOK then some ⟨z.st,.c 0x2018,.endOfCode,z.steps,z.cycles⟩ else none)=some t at calcOk
    by_cases ok : z.guards.all WireRows.guardOK=true
    · simp only [ok,if_true,Option.some.injEq] at calcOk;subst t
      have valid (blk : Block) (inPath : blk∈setup g) : CodeAt verifyImage blk.pc blk.code := by
        by_cases last : g=4 <;> simp [setup,last] at inPath
        · rcases inPath with rfl|rfl;exact ca;exact cc
        · rcases inPath with rfl|rfl|rfl;exact ca;exact cb;exact cc
      have initial : next 0x2018 (setup g)=0x1ffc#64 := by by_cases last : g=4 <;> simp [setup,last,next,setupA]
      change z.st.obl=[] at empty
      have run := (sound {} verifyImage s 0x2018 _ _ _ h valid (by intro o ho;rw [empty] at ho;cases ho)
        (fun a ha=>WireRows.guard_sound (List.all_eq_true.mp ok a ha) s)).1
      rwa [initial,eq] at run
    · rw [if_neg ok] at calcOk;cases calcOk
def Enter (g : Nat) : Prop := ∀ s : MachineState,s.pc=0x1ffc#64 → s.getReg .x5=.ofNat 64 g →
  ∃ (t : MachineState) (k : Nat), Steps verifyImage s k k t ∧ k≤7 ∧ t.pc=0x2018#64 ∧
    t.getReg .x10=0 ∧ t.getReg .x24=.ofNat 64 (bits g) ∧ t.getReg .x16=.ofNat 64 (count g) ∧
    RegsPreserved [.x10,.x16,.x24] s t ∧ ∀ a,t.getMem a=s.getMem a
shrincs_block setup0 := runSetup 0
private theorem enter0 : Enter 0 := by
  intro s pc group
  have steps:=prepare setup0 pc group rfl
  refine ⟨_,_,steps,by decide,rfl,rfl,rfl,rfl,?_,fun _=>rfl⟩
  intro j hj
  cases j <;> first | exact (hj (by decide)).elim | exact group.symm | rfl
shrincs_block setup1 := runSetup 1
private theorem enter1 : Enter 1 := by
  intro s pc group
  have steps:=prepare setup1 pc group rfl
  refine ⟨_,_,steps,by decide,rfl,rfl,rfl,rfl,?_,fun _=>rfl⟩
  intro j hj
  cases j <;> first | exact (hj (by decide)).elim | exact group.symm | rfl
shrincs_block setup2 := runSetup 2
private theorem enter2 : Enter 2 := by
  intro s pc group
  have steps:=prepare setup2 pc group rfl
  refine ⟨_,_,steps,by decide,rfl,rfl,rfl,rfl,?_,fun _=>rfl⟩
  intro j hj
  cases j <;> first | exact (hj (by decide)).elim | exact group.symm | rfl
shrincs_block setup3 := runSetup 3
private theorem enter3 : Enter 3 := by
  intro s pc group
  have steps:=prepare setup3 pc group rfl
  refine ⟨_,_,steps,by decide,rfl,rfl,rfl,rfl,?_,fun _=>rfl⟩
  intro j hj
  cases j <;> first | exact (hj (by decide)).elim | exact group.symm | rfl
shrincs_block setup4 := runSetup 4
private theorem enter4 : Enter 4 := by
  intro s pc group
  have steps:=prepare setup4 pc group rfl
  refine ⟨_,_,steps,by decide,rfl,rfl,rfl,rfl,?_,fun _=>rfl⟩
  intro j hj
  cases j <;> first | exact (hj (by decide)).elim | exact group.symm | rfl
theorem enter (g : Fin 5) : Enter g := by
  fin_cases g <;> first | exact enter0 | exact enter1 | exact enter2 | exact enter3 | exact enter4
#print axioms enter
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
private def ws : List (BitVec 32) := [0x07012a23,0x02810e13,0x01513823,0x0400006f]
private theorem cfg : CodeAt verifyImage 0x2018#64 ws := Verify.Code.codeAt 1030 ws (by decide) (by decide +kernel)

def headState (s : MachineState) := (s.setWord32 (s.getReg .x2+116) ((s.getReg .x16).truncate 32)).setPC 0x201c
def ptrState (s : MachineState) := (s.setReg .x28 (s.getReg .x2+40)).setPC 0x2020
def fillState (s : MachineState) := ((ptrState (headState s)).setMem (s.getReg .x2+16) (s.getReg .x21)).setPC 0x2064

theorem commit (s : MachineState) (p : s.pc=0x2018#64)
    (header : accessValid (s.getReg .x2+116) 4=true) (save : accessValid (s.getReg .x2+16) 8=true) :
    Steps verifyImage s 4 4 (fillState s) := by
  let t:=headState s
  let u:=ptrState t
  let x:=(u.setMem (s.getReg .x2+16) (s.getReg .x21)).setPC 0x2024
  have f0 : fetch verifyImage s=some (.base (.SW .x2 .x16 116)) := (cfg.fetch s p).trans rfl
  have a : Steps verifyImage s 1 1 t := (Steps.step f0 (WireOps.sw s _ _ _ _ _ rfl
    (congrArg (·+4#64) p) header) (Steps.refl _)).of_eq rfl (by decide)
  have f1 : fetch verifyImage t=some (.base (.ADDI .x28 .x2 40)) := (CodeAt.fetch_at cfg 1 _ rfl t rfl).trans rfl
  have b : Steps verifyImage t 1 1 u := (Steps.step f1
    (by rw [classify_sound (show classify (.base (.ADDI .x28 .x2 40))=some (.alu .x28 .add (.reg .x2) (.imm 40)) from rfl)];rfl)
    (Steps.refl _)).of_eq rfl (by decide)
  have f2 : fetch verifyImage u=some (.base (.SD .x2 .x21 16)) := (CodeAt.fetch_at cfg 2 _ rfl u rfl).trans rfl
  have good : accessValid (u.getReg .x2+16) 8=true := save
  have c : Steps verifyImage u 1 1 x := (Steps.step f2
    (by rw [classify_sound (show classify (.base (.SD .x2 .x21 16))=some (.store .d .x2 .x21 16) from rfl)]
        simp only [Micro.exec,StoreKind.width,good,if_true,StoreKind.write];rfl)
    (Steps.refl _)).of_eq rfl (by decide)
  have f3 : fetch verifyImage x=some (.base (.JAL .x0 64)) := (CodeAt.fetch_at cfg 3 _ rfl x rfl).trans rfl
  have e : Steps verifyImage x 1 1 (fillState s) := (Steps.step f3
    (by rw [classify_sound (show classify (.base (.JAL .x0 64))=some (.jal .x0 64) from rfl)];rfl)
    (Steps.refl _)).of_eq rfl (by decide)
  exact ((a.trans b).trans c).trans e

theorem commit_memory (s : MachineState) (a : Word) :
    (fillState s).getMem a=((s.setWord32 (s.getReg .x2+116) ((s.getReg .x16).truncate 32)).setMem
          (s.getReg .x2+16) (s.getReg .x21)).getMem a := rfl
theorem commit_reg (s : MachineState) : RegsPreserved [.x28] s (fillState s) := by
  intro j hj;cases j <;> first | exact (hj (by decide)).elim | rfl
#print axioms commit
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
private theorem dword {p : Nat} (al : p%8=0) (room : p<0xf00000) :
    accessValid (.ofNat 64 (p+16)) 8=true := by
  simp [accessValid,rangeValid,BitVec.toNat_ofNat,MEMORY_BYTES];omega

def scratchArea (p : Nat) := [(p+16,p+120)]
theorem seeded (raw : Raw) (g : Fin 5) (p : Nat) (al : p%8=0) (lo : 0x3000≤p) (hi : p+120<0xf00000)
    (s : MachineState) (pc : s.pc=0x2018#64) (stk : s.getReg .x2=BitVec.ofNat 64 p)
    (zero : s.getReg .x10=0) (wid : s.getReg .x24=.ofNat 64 (bits g)) (cnt : s.getReg .x16=.ofNat 64 (count g))
    (start : s.getReg .x21=.ofNat 64 (bitOffset g 0)) (r14 : s.getReg .x14=0xb60) (r29 : s.getReg .x29=354)
    (r30 : s.getReg .x30=65) (ones : s.getReg .x6=0xffffffffffffffff#64) (bytes : wireAt s raw) :
    let t:=fillState s
    Steps verifyImage s 4 4 t ∧ InGroup raw g (p+40) 0 t ∧
    RegsPreserved [.x28] s t ∧ MemEqOutside (scratchArea p) s t ∧
    t.getMem (.ofNat 64 (p+16))=.ofNat 64 (bitOffset g 0) := by
  have H (j : Nat) : s.getReg .x2+BitVec.ofNat 64 j=BitVec.ofNat 64 (p+j) := by rw [stk];exact (BitVec.ofNat_add p j).symm
  have hdr : s.getReg .x2+116=dest (p+40) 19 := by change s.getReg .x2+116#64=BitVec.ofNat 64 (p+40+4*19);rw [H]
  have save : s.getReg .x2+16=BitVec.ofNat 64 (p+16) := H 16
  have ptr : (fillState s).getReg .x28=dest (p+40) 0 := by change s.getReg .x2+40#64=_;exact H 40
  have ha : (p+40)%8=0 := by omega
  have width:=count_le g
  have good : accessValid (s.getReg .x2+116) 4=true := by rw [hdr];exact scratch_valid (p+40) 19 ha (by omega) (by decide)
  have st:=commit s pc good (by rw [save];exact dword al (by omega))
  let v:= (s.getReg .x16).truncate 32
  have place : v=BitVec.ofNat 32 (count g) := by dsimp [v];rw [cnt];by_cases last : g.val=4 <;> simp [count,last]
  have mm (a) : (fillState s).getMem a=((s.setWord32 (dest (p+40) 19) v).setMem
       (.ofNat 64 (p+16)) (s.getReg .x21)).getMem a := by rw [commit_memory,hdr,save]
  have bank : (fillState s).getWord32 (dest (p+40) 19)=BitVec.ofNat 32 (count g) := by
    have ne : alignToDword (dest (p+40) 19)≠BitVec.ofNat 64 (p+16) := by
      intro eq;have e:=congrArg BitVec.toNat eq
      rw [alignToDword_toNat,scratchWord (p+40) 19 (by omega) (by decide),BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at e;omega
    change extractWord32 ((fillState s).getMem _) _=_
    rw [mm,MachineState.getMem_setMem_ne ne]
    exact (read_after_store32 s (dest (p+40) 19) v).trans place
  have frame : MemEqOutside (scratchArea p) s (fillState s) := by
    intro a far
    have h:=far (p+16,p+120) (by simp [scratchArea])
    have ne : a≠BitVec.ofNat 64 (p+16) := by intro e;rw [e,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at h;omega
    rw [mm,MachineState.getMem_setMem_ne ne]
    apply scratch_store (p+40) 19 ha (by omega) (by decide) s v
    intro z hz;obtain rfl:=List.mem_singleton.mp hz;dsimp only at *;omega
  have raw' : wireAt (fillState s) raw := by
    unfold wireAt at bytes ⊢
    rw [←bytes]
    apply BitVec.eq_of_getLsbD_eq;intro i roomI
    rw [readBuffer_getLsbD _ _ _ _ roomI,readBuffer_getLsbD _ _ _ _ roomI]
    unfold MachineState.getByte;rw [frame]
    intro z hz;obtain rfl:=List.mem_singleton.mp hz;left
    rw [alignToDword_toNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega
  have countPos : 0<count g := by unfold count;split <;> decide
  refine ⟨st,?_,commit_reg s,frame,?_⟩
  · exact ⟨by simp [Nat.ne_of_lt countPos,fillState,MachineState.setPC],hdr,zero,ptr,
      fun _=>wid,start,r14,r29,r30,ones,bank,fun i hi=>by omega,raw',fun h=>by omega⟩
  · rw [mm,MachineState.getMem_setMem_eq,start]
#print axioms seeded
end ShrincsGolfCandidate.Caps2833.WireGroupSetup
end

section
namespace ShrincsGolfCandidate.Caps2833.WireHigh
open F5Caps2833.Wire F5Caps2833.Wire.Radix WireDecodeReads
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option exponentiation.threshold 24000

theorem group_plane (raw : Raw) (g : Fin 5) : groupNat raw g=readPlane raw (5+g.val) := by
  rw [field_offset]
  have V : volume widths (5+g.val)=2^(19897+545*g.val) := by fin_cases g <;> decide +kernel
  have W : widths (5+g.val)=2^(bits g.val) := by fin_cases g <;> decide +kernel
  rw [V,W];rfl

theorem digit_agree (a b : Nat→Nat) (n v : Nat) (eq : ∀j≤n,a j=b j) : digit a v n=digit b v n := by
  induction n generalizing a b v with
  | zero=>simp only [digit,eq 0 le_rfl]
  | succ n ih=>
    change digit (fun i=>a (i+1)) (v/a 0) n=digit (fun i=>b (i+1)) (v/b 0) n
    rw [eq 0 (by omega)]
    exact ih _ _ _ (fun j hj=>eq (j+1) (by omega))

theorem global_digit (r : Bool) (raw : Raw) (g : Fin 5) (k : Nat) (fit : k<(if g.val=4 then 29 else 36)) :
    getHigh r (readPlane raw) (36*g.val+k)=digit (fun _=>radix) (groupNat raw g) k := by
  rw [group_plane];unfold getHigh
  have cap:=g.isLt
  by_cases tail : g.val=4
  · rw [if_pos tail] at fit
    rw [if_neg (by omega : ¬36*g.val+k<144)]
    rw [show 36*g.val+k-144=k by omega,show 5+g.val=9 by omega]
    exact digit_agree _ _ _ _ (by intro j hj;exact if_pos (by omega : j<29))
  · rw [if_neg tail] at fit
    rw [if_pos (by omega : 36*g.val+k<144),show (36*g.val+k)/36=g.val by omega,
      show (36*g.val+k)%36=k by omega]

theorem node_high (r : Bool) (raw : Raw) (i : Fin 172) :
    (assemble r (readPlane raw)).nodes i/nodeBase =
      (if i.val<136 then digit (fun _=>2) (readPlane raw 3) i.val+2*getHigh r (readPlane raw) (i.val+1)
       else getHigh r (readPlane raw) (i.val+1)) := by
  apply join_div _ _ _ (digit_lt (fun _=>nodeBase) _ _ (by decide))

theorem extra_source (raw : Raw) (i : Nat) (small : i<136) : digit (fun _=>2) (readPlane raw 3) i =
    raw.toNat/2^(19760+i)%2 := by
  rw [field_offset,digit_formula,volume_const]
  have off : volume widths 3=2^19760 := by decide +kernel
  have w : F5Caps2833.Wire.widths 3=2^136 := rfl
  rw [off,w]
  have split : 2^136=2^i*(2*2^(135-i)) := by rw [←pow_succ',←pow_add];congr 1;omega
  rw [split,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]
  rw [Nat.div_div_eq_div_mul,←pow_add]

#print axioms extra_source
#print axioms group_plane
#print axioms global_digit
#print axioms node_high
end ShrincsGolfCandidate.Caps2833.WireHigh
end

section
namespace ShrincsGolfCandidate.Caps2833.WireHigh
open RiscvZkvm.Rv64
open F5Caps2833.Wire F5Caps2833.Wire.RV F5Caps2833.Wire.Radix
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option exponentiation.threshold 24000

theorem bit_of_word (x : Word) (p : Nat) :
    (x >>> p &&& 1#64).toNat=(x.toNat/2^p)%2 := by
  rw [BitVec.toNat_and,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  change ((x.toNat/2^p) &&& (2^1-1))=_
  rw [Nat.and_two_pow_sub_one_eq_mod]

theorem extra_load {s : MachineState} {raw : Raw} (bytes : wireAt s raw) (i : Nat) (room : i<136) :
    let p:=19760+i
    let x:=s.getMem (80#64+BitVec.ofNat 64 (8*(p/64)))
    (x >>> (p%64) &&& 1#64).toNat=digit (fun _=>2) (readPlane raw 3) i := by
  intro p x
  have cap : p/64<354 := by dsimp [p];omega
  have hx : x=raw.extractLsb' (64*(p/64)) 64 := raw_word bytes _ cap
  rw [hx,bit_of_word,extra_source raw i room,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
  have sep : 2^64=2^(p%64)*(2*2^(63-p%64)) := by rw [←pow_succ',←pow_add];congr 1;omega
  rw [sep,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),Nat.div_div_eq_div_mul,←pow_add]
  rw [show 64*(p/64)+p%64=19760+i by dsimp [p];omega]

theorem even_shift (i : Fin 136) (even : i.val%2=0) :
    (BitVec.ofNat 64 (19760+i.val) &&& 0x3e#64).toNat=(19760+i.val)%64 := by
  revert even
  fin_cases i <;> decide +kernel

#print axioms even_shift
#print axioms extra_load
end ShrincsGolfCandidate.Caps2833.WireHigh
end

section
namespace ShrincsGolfCandidate.Caps2833.WireHigh
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV F5Caps2833.Wire.Radix
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
abbrev extraPos (i : Nat) := 19760+i
theorem offset_first (i : Fin 136) : 19264#64+BitVec.ofNat 64 (i.val+1)+495#64=BitVec.ofNat 64 (extraPos i) := by unfold extraPos; bv_omega
theorem offset_second (i : Fin 136) : 19264#64+BitVec.ofNat 64 i.val+496#64=BitVec.ofNat 64 (extraPos i) := by unfold extraPos; bv_omega

theorem word_offset (i : Fin 136) :
    (wordResult .srl ((BitVec.ofNat 64 (extraPos i)).truncate 32) 6#32).signExtend 64 <<< 3 =
       BitVec.ofNat 64 (8*(extraPos i/64)) := by
  fin_cases i <;> decide +kernel

theorem more_bit {s : MachineState} {raw : Raw} (bytes : wireAt s raw) (i : Fin 136) (hi : Nat) (room : hi<36079) :
    let p:=extraPos i
    let x:=s.getMem (80#64+BitVec.ofNat 64 (8*(p/64)))
    ((x >>> (p%64) &&& 1#64) ||| (BitVec.ofNat 64 hi <<< 1))=
      BitVec.ofNat 64 (digit (fun _=>2) (readPlane raw 3) i.val+2*hi) := by
  intro p x
  have E := extra_load bytes i i.isLt
  have ei : x >>> (p%64) &&& 1#64=BitVec.ofNat 64 (digit (fun _=>2) (readPlane raw 3) i.val) := by rw [←E,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have b:=digit_lt (fun _=>2) (readPlane raw 3) i.val (by decide)
  rw [ei,bv_or_shift_eq_add (k:=1) b (by decide) (by omega)]
  congr 1;omega

theorem ld (s : MachineState) (i : Instruction) (rd rs : Reg) (off pc : Word)
    (hc : classify i=some (.load .d rd rs off)) (hp : s.pc+4=pc)
    (hv : accessValid (s.getReg rs+off) 8=true) : ordinaryStep s i=
    some ((s.setReg rd (s.getMem (s.getReg rs+off))).setPC pc) := by
  rw [classify_sound hc];simp only [Micro.exec,hp,LoadKind.read,LoadKind.width,hv] <;> rfl
#print axioms more_bit
#print axioms word_offset
end ShrincsGolfCandidate.Caps2833.WireHigh
end

section
namespace ShrincsGolfCandidate.Caps2833.WireHigh.FirstBit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV F5Caps2833.Wire.Radix
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
private def readStackWords : List (BitVec 32) := [0x2013783]
private theorem readStackCode : CodeAt verifyImage 0x21b4#64 readStackWords := Verify.Code.codeAt 1133 _ (by decide) (by decide +kernel)
private def positionWords : List (BitVec 32) := [0x19787b3,0x1ef78793,0x67d39b,0x339393]
private theorem positionCode : CodeAt verifyImage 0x21b8#64 positionWords := Verify.Code.codeAt 1134 _ (by decide) (by decide +kernel)
shrincs_block positionSym := symRun {} positionWords 0x21b8 4

theorem stack (s : MachineState) (pc : s.pc=0x21b4#64) (valid : accessValid (s.getReg .x2+32) 8=true)
    (value : s.getMem (s.getReg .x2+32)=19264) :
    ∃ t,Steps verifyImage s 1 1 t ∧ t.pc=0x21b8#64 ∧ t.getReg .x15=19264 ∧ RegsPreserved [.x15] s t ∧ ∀ a,t.getMem a=s.getMem a := by
  let t:=(s.setReg .x15 (s.getMem (s.getReg .x2+32))).setPC 0x21b8
  have f : fetch verifyImage s=some (.base (.LD .x15 .x2 32)) := (readStackCode.fetch s pc).trans rfl
  have one : Steps verifyImage s 1 1 t := (Steps.step f (ld s _ _ _ _ _ rfl (congrArg (·+4#64) pc) valid) (Steps.refl _)).of_eq rfl (by decide)
  refine ⟨_,one,rfl,value,?_,fun a=>rfl⟩
  intro j hj;cases j <;> first | exact (hj (by decide)).elim | rfl

theorem address (s : MachineState) (i : Fin 136) (pc : s.pc=0x21b8#64) (word : s.getReg .x15=19264)
    (ix : s.getReg .x25=BitVec.ofNat 64 (i.val+1)) :
    ∃ t,Steps verifyImage s 4 4 t ∧ t.pc=0x21c8#64 ∧ t.getReg .x15=BitVec.ofNat 64 (extraPos i) ∧
       t.getReg .x7=BitVec.ofNat 64 (8*(extraPos i/64)) ∧ RegsPreserved [.x7,.x15] s t ∧ ∀ a,t.getMem a=s.getMem a := by
  refine ⟨_,symRun_sound positionSym positionCode s pc (by trivial),rfl,?_,?_,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
  · change s.getReg .x15+s.getReg .x25+495#64=_
    rw [word,ix]; exact offset_first i
  · simp only [Result.toState_getReg,positionSym.res,RegFile.get,E.eval,BinOp.eval,word,ix]
    change (wordResult .srl ((19264#64+BitVec.ofNat 64 (i.val+1)+495#64).truncate 32) 6#32).signExtend 64 <<< 3=_
    rw [offset_first,word_offset]
#print axioms stack
#print axioms address
end ShrincsGolfCandidate.Caps2833.WireHigh.FirstBit
end

section
namespace ShrincsGolfCandidate.Caps2833.WireHigh.FirstBit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV F5Caps2833.Wire.Radix
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
private def readRawWords : List (BitVec 32) := [0x503b383]
private theorem readRawCode : CodeAt verifyImage 0x21c8#64 readRawWords := Verify.Code.codeAt 1138 _ (by decide) (by decide +kernel)
private def mergedWords : List (BitVec 32) := [0x1e1e13,0xf3d7b3,0x17f793,0x1c7ee33]
private theorem mergedCode : CodeAt verifyImage 0x21cc#64 mergedWords := Verify.Code.codeAt 1139 _ (by decide) (by decide +kernel)
shrincs_block mergedSym := symRun {} mergedWords 0x21cc 4

theorem load (s : MachineState) (i : Fin 136) (pc : s.pc=0x21c8#64)
    (ix : s.getReg .x7=BitVec.ofNat 64 (8*(extraPos i/64))) :
    ∃ t,Steps verifyImage s 1 1 t ∧ t.pc=0x21cc#64 ∧ t.getReg .x7=s.getMem (80#64+BitVec.ofNat 64 (8*(extraPos i/64))) ∧
        RegsPreserved [.x7] s t ∧ ∀ a,t.getMem a=s.getMem a := by
  let t:=(s.setReg .x7 (s.getMem (s.getReg .x7+80))).setPC 0x21cc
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

theorem merge (s : MachineState) (i : Fin 136) (raw : Raw) (hi : Nat) (room : hi<36079)
    (pc : s.pc=0x21cc#64) (bytes : wireAt s raw) (word : s.getReg .x7=s.getMem (80#64+BitVec.ofNat 64 (8*(extraPos i/64))))
    (atPos : s.getReg .x15=BitVec.ofNat 64 (extraPos i)) (high : s.getReg .x28=BitVec.ofNat 64 hi) :
    ∃ t,Steps verifyImage s 4 4 t ∧ t.pc=0x21dc#64 ∧ t.getReg .x28=BitVec.ofNat 64 (digit (fun _=>2) (readPlane raw 3) i.val+2*hi) ∧
        RegsPreserved [.x15,.x28] s t ∧ ∀ a,t.getMem a=s.getMem a := by
  refine ⟨_,symRun_sound mergedSym mergedCode s pc (by trivial),rfl,?_,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
  simp only [Result.toState_getReg,mergedSym.res,RegFile.get,E.eval,BinOp.eval,word,atPos,high]
  change ((s.getMem _ >>> ((BitVec.ofNat 64 (extraPos i)).toNat%64) &&& 1#64) ||| (BitVec.ofNat 64 hi <<< 1))=_
  have cap : extraPos i<2^64 := by unfold extraPos;have := i.isLt;omega
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt cap]
  exact more_bit bytes i hi room
#print axioms load
#print axioms merge
end ShrincsGolfCandidate.Caps2833.WireHigh.FirstBit
end
