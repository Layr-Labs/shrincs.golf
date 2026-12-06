import ShrincsGolfCandidate.Caps2833.Verify.ForestOuterCode
import ShrincsGolfCandidate.F5_2871.Machine.Base
import ShrincsGolfCandidate.Caps2833.Verify.CarryDecrement
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Arithmetic
import ShrincsGolfCandidate.Caps2833.Verify.CarryMath
import ShrincsGolfCandidate.Caps2833.Verify.Code
import ShrincsGolfCandidate.F5_2871.Machine.RvTactic
import ShrincsGolfCandidate.Caps2833.Logical.Count
import ShrincsGolfCandidate.Caps2833.Verify.Geometry

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Verify.Carry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev minusOne : Word := 0xffffffffffffffff#64
def firstPc (i : Word) : Word :=
  if BitVec.slt (((i <<< 32) >>> 32)+0xffffffffffffffc0#64) 0#64 then 0x1760#64 else 0x1758#64
def dec (i : Word) : Word := BinOp.eval (.w .add) i minusOne
private theorem small : ∀j : Fin 16,
    firstPc (.ofNat 64 j.val)=0x1760#64 ∧
    dec (.ofNat 64 j.val)=(if j.val=0 then minusOne else .ofNat 64 (j.val-1)) ∧
    ((dec (.ofNat 64 j.val)==minusOne)=decide (j.val=0)) := by decide +kernel

abbrev shifted (s : MachineState) := b1760 (b1748 s)
abbrev compared (s : MachineState) := b1774 (shifted s)
def equalHigh (s : MachineState) : Bool := (shifted s).getReg .x12==(shifted s).getReg .x5
def pick (s : MachineState) := if equalHigh s then b1784 (compared s) else b1714 (compared s)
def advance (s : MachineState) := b1718 (pick s)
def time (s : MachineState) := if equalHigh s then 27 else 26

theorem steps (s : MachineState) (p : s.pc=0x1748#64) (j : Fin 16) (sj : s.getReg .x17=.ofNat 64 j.val) :
    Steps verifyImage s (time s) (time s) (advance s) := by
  have first:(b1748 s).pc=0x1760#64:=by
    simp only [b1748,Result.toState_pc,b1748Sym.res,E.eval,BinOp.eval,CmpOp.eval,sj]
    fin_cases j <;> decide +kernel
  have stem:=((b1748_steps s p (by trivial)).trans (b1760_steps _ first (by trivial))).trans (b1774_steps _ rfl (by trivial))
  have which:(compared s).pc=if !(equalHigh s) then 0x1714#64 else 0x1784#64:=rfl
  by_cases e : equalHigh s=true
  · rw [e] at which
    have result:=(stem.trans (b1784_steps (compared s) which (by trivial))).trans (b1718_steps _ rfl (by trivial))
    simpa only [time,advance,pick,e,if_true] using result
  · have eq:equalHigh s=false:=Bool.eq_false_iff.mpr e
    rw [eq] at which
    have result:=(stem.trans (b1714_steps (compared s) which (by trivial))).trans (b1718_steps _ rfl (by trivial))
    simpa [time,advance,pick,eq] using result

theorem state (s : MachineState) (j : Fin 16) (sj : s.getReg .x17=.ofNat 64 j.val) (sentinel:s.getReg .x22=minusOne) :
    (advance s).getReg .x17=(if j.val=0 then minusOne else .ofNat 64 (j.val-1)) ∧
    (advance s).getReg .x22=minusOne ∧
    (advance s).pc=(if j.val=0 then 0x178c#64 else 0x1748#64) ∧
    (∀a,(advance s).getMem a=s.getMem a) := by
  have base (v : MachineState) :
    (b1718 v).getReg .x17=dec (v.getReg .x17) ∧
    (b1718 v).getReg .x22=v.getReg .x22 ∧
    (b1718 v).pc=(if dec (v.getReg .x17)==v.getReg .x22 then 0x178c#64 else 0x1748#64) ∧
    (∀a,(b1718 v).getMem a=v.getMem a):=by
    refine ⟨?_,rfl,?_,fun _=>rfl⟩
    all_goals simp only [b1718,Result.toState_pc,Result.toState_getReg,b1718Sym.res,E.eval,
      RegFile.get,CmpOp.eval,dec,BinOp.eval,minusOne]
    all_goals try rfl
  have stable:(pick s).getReg .x17=s.getReg .x17 ∧ (pick s).getReg .x22=s.getReg .x22 ∧
      (∀a,(pick s).getMem a=s.getMem a):=by unfold pick;split <;>exact ⟨rfl,rfl,fun _=>rfl⟩
  rcases base (pick s) with ⟨next,keep,pc,frame⟩
  rw [stable.1,sj,(small j).2.1] at next
  rw [stable.2.1,sentinel] at keep
  rw [stable.1,sj,stable.2.1,sentinel,(small j).2.2] at pc
  exact ⟨next,keep,by change (b1718 (pick s)).pc=_;simpa only [decide_eq_true_eq] using pc,fun a=>(frame a).trans (stable.2.2 a)⟩

theorem loop (n : Nat) (s : MachineState) (nsmall : n≤16)
    (pc : s.pc=if n=0 then 0x178c#64 else 0x1748#64)
    (counter : s.getReg .x17=if n=0 then minusOne else .ofNat 64 (n-1))
    (sentinel : s.getReg .x22=minusOne) :
    ∃ (cost : Nat) (t : MachineState), 26*n≤cost ∧ cost≤27*n ∧
      Steps verifyImage s cost cost t ∧ t.pc=0x178c#64 ∧
      t.getReg .x17=minusOne ∧ (∀a,t.getMem a=s.getMem a) := by
  induction n generalizing s with
  | zero=>exact ⟨0,s,by decide,by decide,Steps.refl _,pc,counter,fun _=>rfl⟩
  | succ n ih=>
    let j : Fin 16:=⟨n,by omega⟩
    have sj:s.getReg .x17=.ofNat 64 j.val:=by simpa [j] using counter
    have path:=steps s (by simpa using pc) j sj
    obtain ⟨next,sent,whereAt,frame⟩:=state s j sj sentinel
    obtain ⟨cost,t,lo,hi,rest,fin,last,stable⟩:=ih (advance s) (by omega) whereAt next sent
    have bound:26≤time s ∧ time s≤27:=by unfold time;split <;> decide
    exact ⟨time s+cost,t,by omega,by omega,path.trans rest,fin,last,fun a=>(stable a).trans (frame a)⟩

#print axioms loop
end ShrincsGolfCandidate.Caps2833.Verify.Carry
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.Carry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 50000

private theorem bitWord : ∀j : Fin 16,
   BinOp.eval (.w .sll) 1#64 (.ofNat 64 j.val) = .ofNat 64 (2^j.val) := by decide +kernel

theorem bit_or (n prefixValue : Nat) (hn:n<64) (room : prefixValue*2^(n+1)<2^64) :
  (BitVec.ofNat 64 (2^n) ||| BitVec.ofNat 64 (prefixValue*2^(n+1)))=
    BitVec.ofNat 64 (prefixValue*2^(n+1)+2^n) := by
  have small : 2^n<2^(n+1):=by
    rw [pow_succ]
    have pos:0<2^n:=Nat.two_pow_pos _
    omega
  have canonical : BitVec.ofNat 64 prefixValue <<< (n+1)=BitVec.ofNat 64 (prefixValue*2^(n+1)):=by
    apply BitVec.eq_of_toNat_eq
    have hv:prefixValue<2^64:=lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) room
    simp only [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hv,Nat.shiftLeft_eq]
  rw [←canonical,bv_or_shift_eq_add small (by omega) room,Nat.add_comm]

theorem selected_bit (v : MachineState) (j : Fin 16) (sj:v.getReg .x17=.ofNat 64 j.val) (one:v.getReg .x8=1#64)
    (skipped : Bool) (sv:v.getReg .x7=if skipped then 1#64 else 0#64)
    (k : Nat) (prev:v.getReg .x13=.ofNat 64 (k*2^(j.val+1))) (room:k*2^(j.val+1)<2^64) :
    (b1718 v).getReg .x13 = BitVec.ofNat 64 (k*2^(j.val+1)+(if skipped then 0 else 2^j.val)) := by
  have formula : (b1718 v).getReg .x13=
    (((v.getReg .x7+minusOne) &&& BinOp.eval (.w .sll) (v.getReg .x8) (v.getReg .x17)) ||| v.getReg .x13):=rfl
  rw [formula,sv,one,sj,bitWord,prev]
  cases skipped
  · simp only [Bool.false_eq_true,if_false,show 0#64+minusOne=BitVec.allOnes 64 from rfl,BitVec.allOnes_and]
    exact bit_or _ _ (by have := j.isLt; omega) room
  · simp only [if_true,show 1#64+minusOne=0#64 from rfl,BitVec.zero_and,BitVec.zero_or,Nat.add_zero]

#print axioms selected_bit
end ShrincsGolfCandidate.Caps2833.Verify.Carry
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.Carry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open WotsRank.Machine
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem last_steps (s : MachineState) (p:s.pc=0x16f8#64)
    (bounded:(s.getReg .x14).toNat≤65536) (positive:0<pairNat (s.getReg .x11) (s.getReg .x12)) :
    Steps verifyImage s 7 7 (b16f8 s) ∧ (b16f8 s).pc=0x1748#64 ∧
    (b16f8 s).getReg .x17=15#64 ∧
    pairNat ((b16f8 s).getReg .x11) ((b16f8 s).getReg .x12)=pairNat (s.getReg .x11) (s.getReg .x12)-1 ∧
    (∀ a,(b16f8 s).getMem a=s.getMem a) := by
  refine ⟨b16f8_steps s p (by trivial),rfl,?_,?_,fun _=>rfl⟩
  · change (if BitVec.ult 65536#64 (s.getReg .x14) then 1#64 else 0#64)+15#64=15#64
    have le:¬(65536#64).toNat<(s.getReg .x14).toNat:=by change ¬65536<_ ;omega
    simp only [BitVec.ult,decide_eq_true_eq,if_neg le];rfl
  · have eqzero (v : Word) : (if BitVec.ult v 1#64 then 1#64 else 0#64)=(if v==0#64 then 1#64 else 0#64):=by
      have z:v=0#64↔v.toNat=0:=⟨congrArg BitVec.toNat,fun e=>BitVec.eq_of_toNat_eq e⟩
      simp only [BitVec.ult,decide_eq_true_eq,beq_iff_eq,z,show (1#64).toNat=1 from rfl,Nat.lt_one_iff]
    change pairNat ((s.getReg .x11)+minusOne) ((s.getReg .x12)-(if BitVec.ult (s.getReg .x11) 1#64 then 1#64 else 0#64))=_
    rw [eqzero];exact sub_one _ _ positive

#print axioms last_steps
end ShrincsGolfCandidate.Caps2833.Verify.Carry
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.Carry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000

def writes : List Reg := [.x5,.x6,.x7,.x11,.x12,.x13,.x17,.x28,.x29]
private theorem keep_b1748 (s:MachineState):RegsPreserved writes s (b1748 s) :=by
  intro k hk;cases k <;>first | exact False.elim (hk (by decide)) | rfl
private theorem keep_b1760 (s:MachineState):RegsPreserved writes s (b1760 s) :=by
  intro k hk;cases k <;>first | exact False.elim (hk (by decide)) | rfl
private theorem keep_b1774 (s:MachineState):RegsPreserved writes s (b1774 s) :=by
  intro k hk;cases k <;>first | exact False.elim (hk (by decide)) | rfl
private theorem keep_b1784 (s:MachineState):RegsPreserved writes s (b1784 s) :=by
  intro k hk;cases k <;>first | exact False.elim (hk (by decide)) | rfl
private theorem keep_b1714 (s:MachineState):RegsPreserved writes s (b1714 s) :=by
  intro k hk;cases k <;>first | exact False.elim (hk (by decide)) | rfl
private theorem keep_b1718 (s:MachineState):RegsPreserved writes s (b1718 s) :=by
  intro k hk;cases k <;>first | exact False.elim (hk (by decide)) | rfl
theorem preserves (s:MachineState) : RegsPreserved writes s (advance s):=by
  intro k hk
  have straight:(compared s).getReg k=s.getReg k:=
    (keep_b1774 (shifted s) k hk).trans ((keep_b1760 (b1748 s) k hk).trans (keep_b1748 s k hk))
  have select:(pick s).getReg k=(compared s).getReg k:=by
    unfold pick;split
    · exact keep_b1784 _ _ hk
    · exact keep_b1714 _ _ hk
  exact (keep_b1718 (pick s) k hk).trans (select.trans straight)
#print axioms preserves
end ShrincsGolfCandidate.Caps2833.Verify.Carry
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.Carry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open WotsRank.Machine
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def lowAt (a : Word) (j : Fin 16) := a <<< j.val
def hiAt (a b : Word) (j : Fin 16) := (b <<< j.val) ||| ((a >>> 1) >>> (63-j.val))

private theorem shiftFacts : ∀j : Fin 16, ∀a b : Nat, a<2^64 → (b*2^64+a)*2^j.val<2^128 →
   b*2^j.val<2^64 ∧ a/2/2^(63-j.val)<2^j.val ∧
   (a/2/2^(63-j.val)+b*2^j.val)*2^64+(a*2^j.val)%2^64=(b*2^64+a)*2^j.val := by
 intro j;fin_cases j <;> norm_num <;> omega

theorem shiftValue (a b : Word) (j : Fin 16) (room : pairNat a b * 2^j.val<2^128) :
    pairNat (lowAt a j) (hiAt a b j)=pairNat a b*2^j.val := by
  obtain ⟨hb,ha,result⟩:=shiftFacts j a.toNat b.toNat a.isLt room
  unfold pairNat lowAt hiAt
  rw [BitVec.or_comm,BitVec.toNat_or]
  simp only [BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt hb]
  rw [← Nat.shiftLeft_eq b.toNat j.val,nat_lor_eq_add_of_shift ha]
  exact result

def leading (s : MachineState) := b1760 (b1748 s)
def prepared (s : MachineState) := b1774 (leading s)

private theorem jFacts : ∀ j : Fin 16,
  let i:=BitVec.ofNat 64 j.val
  let k:=(i <<< 32) >>> 32
  i.toNat%64=j.val ∧ (~~~k).toNat%64=63-j.val ∧
  BitVec.sshiftRight (k+0xffffffffffffffc0#64) 63=0xffffffffffffffff#64 := by decide +kernel

theorem prepared_words (s : MachineState) (j : Fin 16) (counter:s.getReg .x17=.ofNat 64 j.val) :
    (prepared s).getReg .x5=hiAt (s.getReg .x15) (s.getReg .x16) j ∧
    (prepared s).getReg .x6=lowAt (s.getReg .x15) j := by
  obtain ⟨mask,complement,signed⟩:=jFacts j
  have candidate : (prepared s).getReg .x5 =
    (s.getReg .x16 <<< ((s.getReg .x17).toNat%64)) |||
    ((s.getReg .x15 >>> 1) >>> ((~~~((s.getReg .x17 <<< 32) >>> 32)).toNat%64)) := by
    simp only [prepared,leading,b1774,b1760,b1748,Result.toState_getReg,b1774Sym.res,
      b1760Sym.res,b1748Sym.res,RegFile.get,E.eval,BinOp.eval]
    simp only [show (18446744073709551615#64)=BitVec.allOnes 64 from rfl,BitVec.xor_allOnes,BitVec.allOnes_xor]
    rfl
  have small : (prepared s).getReg .x6 =
    BitVec.sshiftRight ((((s.getReg .x17 <<< 32) >>> 32)+0xffffffffffffffc0#64)) 63 &&&
    (s.getReg .x15 <<< ((s.getReg .x17).toNat%64)) := by rfl
  rw [counter,mask,complement] at candidate
  rw [counter,mask,signed] at small
  exact ⟨candidate,by simpa only [lowAt,show (18446744073709551615#64)=BitVec.allOnes 64 from rfl,BitVec.allOnes_and] using small⟩

#print axioms shiftValue
#print axioms prepared_words
end ShrincsGolfCandidate.Caps2833.Verify.Carry
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.Carry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open WotsRank.Machine
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192

def rest (s : MachineState) := pairNat (s.getReg .x11) (s.getReg .x12)
def threshold (s : MachineState) := pairNat ((compared s).getReg .x6) ((compared s).getReg .x5)

theorem threshold_value (s : MachineState) (j : Fin 16) (sj:s.getReg .x17=.ofNat 64 j.val)
    (room:pairNat (s.getReg .x15) (s.getReg .x16)*2^j.val<2^128) :
    threshold s=pairNat (s.getReg .x15) (s.getReg .x16)*2^j.val := by
  obtain ⟨hi,lo⟩:=prepared_words s j sj
  change pairNat ((prepared s).getReg .x6) ((prepared s).getReg .x5)=_
  rw [lo,hi,shiftValue _ _ _ room]

private theorem ltWord (a b : Word) :
    (if BitVec.ult a b then 1#64 else 0#64)=(if a.toNat<b.toNat then 1#64 else 0#64) := by
  change (if decide (a.toNat<b.toNat) then _ else _)=_
  simp only [decide_eq_true_eq]

private theorem picked_word (s : MachineState) :
    let same:=s.getReg .x12==s.getReg .x5
    ((if same then b1784 s else b1714 s):MachineState).getReg .x7=
       (if pairNat (s.getReg .x11) (s.getReg .x12)<pairNat (s.getReg .x6) (s.getReg .x5) then 1#64 else 0#64) :=by
  dsimp only
  simp only [pair_lt]
  by_cases e:s.getReg .x12=s.getReg .x5
  · have cmp:(s.getReg .x12==s.getReg .x5)=true:=by simp only [e,beq_self_eq_true]
    rw [if_pos cmp]
    change (if BitVec.ult (s.getReg .x11) (s.getReg .x6) then 1#64 else 0#64)=_
    simp only [ltWord,e,lt_self_iff_false,or_false,false_or,true_and]
  · have cmp:(s.getReg .x12==s.getReg .x5)≠true:=by intro h;exact e (eq_of_beq h)
    rw [if_neg cmp]
    change (if BitVec.ult (s.getReg .x12) (s.getReg .x5) then 1#64 else 0#64)=_
    simp only [ltWord,e,false_and,or_false]

private theorem sameA (s:MachineState) :
    (b1748 s).getReg .x11=s.getReg .x11 ∧ (b1748 s).getReg .x12=s.getReg .x12:=⟨rfl,rfl⟩
private theorem sameB (s:MachineState) :
    (b1760 s).getReg .x11=s.getReg .x11 ∧ (b1760 s).getReg .x12=s.getReg .x12:=⟨rfl,rfl⟩
private theorem sameC (s:MachineState) :
    (b1774 s).getReg .x11=s.getReg .x11 ∧ (b1774 s).getReg .x12=s.getReg .x12 ∧
    (b1774 s).getReg .x5=s.getReg .x5:=⟨rfl,rfl,rfl⟩
private theorem register_values (s:MachineState) :
    (compared s).getReg .x11=s.getReg .x11 ∧ (compared s).getReg .x12=s.getReg .x12 ∧
    equalHigh s=((compared s).getReg .x12==(compared s).getReg .x5) :=by
  obtain ⟨a,b⟩:=sameA s
  obtain ⟨c,d⟩:=sameB (b1748 s)
  obtain ⟨e,f,g⟩:=sameC (shifted s)
  refine ⟨e.trans (c.trans a),f.trans (d.trans b),?_⟩
  exact (congrArg₂ (fun (x y:Word)=>x==y) f g).symm

theorem selected (s : MachineState) :
    (pick s).getReg .x7=(if rest s<threshold s then 1#64 else 0#64) := by
  obtain ⟨lo,hi,pred⟩:=register_values s
  unfold pick
  rw [pred,picked_word,lo,hi]
  rfl

#print axioms selected
end ShrincsGolfCandidate.Caps2833.Verify.Carry
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.Carry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open WotsRank.Machine
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192

private theorem calcStep (v : MachineState) :
    let mask:=v.getReg .x7+minusOne
    let lo:=mask &&& v.getReg .x6
    let hi:=mask &&& v.getReg .x5
    ((b1718 v).getReg .x11,(b1718 v).getReg .x12)=
       (v.getReg .x11-lo,v.getReg .x12-hi-borrow (v.getReg .x11) lo) := by
  change ((_,_-(if BitVec.ult (v.getReg .x11) ((v.getReg .x7+minusOne) &&& v.getReg .x6) then 1#64 else 0#64)))=_
  unfold borrow BitVec.ult
  simp only [decide_eq_true_eq]
  split <;>rfl

private theorem picked (s:MachineState):
    (pick s).getReg .x11=s.getReg .x11 ∧ (pick s).getReg .x12=s.getReg .x12 ∧
    (pick s).getReg .x6=(compared s).getReg .x6 ∧ (pick s).getReg .x5=(compared s).getReg .x5 :=by
  have common:(compared s).getReg .x11=s.getReg .x11 ∧ (compared s).getReg .x12=s.getReg .x12:=⟨rfl,rfl⟩
  have yes (v:MachineState):(b1784 v).getReg .x11=v.getReg .x11 ∧ (b1784 v).getReg .x12=v.getReg .x12 ∧
      (b1784 v).getReg .x6=v.getReg .x6 ∧ (b1784 v).getReg .x5=v.getReg .x5:=⟨rfl,rfl,rfl,rfl⟩
  have no (v:MachineState):(b1714 v).getReg .x11=v.getReg .x11 ∧ (b1714 v).getReg .x12=v.getReg .x12 ∧
      (b1714 v).getReg .x6=v.getReg .x6 ∧ (b1714 v).getReg .x5=v.getReg .x5:=⟨rfl,rfl,rfl,rfl⟩
  unfold pick
  split
  · obtain ⟨a,b,c,d⟩:=yes (compared s)
    exact ⟨a.trans common.1,b.trans common.2,c,d⟩
  · obtain ⟨a,b,c,d⟩:=no (compared s)
    exact ⟨a.trans common.1,b.trans common.2,c,d⟩

private theorem numeric (a b c d t : Word)
    (test:t=(if pairNat a b<pairNat c d then 1#64 else 0#64)) :
    let lo:=(t+minusOne) &&& c
    let hi:=(t+minusOne) &&& d
    pairNat (a-lo) (b-hi-borrow a lo) = if pairNat c d≤pairNat a b then pairNat a b-pairNat c d else pairNat a b :=by
  dsimp only
  rw [test]
  by_cases enough:pairNat c d≤pairNat a b
  · simp only [if_pos enough,if_neg (Nat.not_lt.mpr enough),show 0#64+minusOne=BitVec.allOnes 64 from rfl,BitVec.allOnes_and]
    exact pair_sub _ _ _ _ enough
  · have bo:borrow a 0#64=0#64:=by simp [borrow]
    simp only [if_neg enough,if_pos (Nat.lt_of_not_ge enough),show 1#64+minusOne=0#64 from rfl,BitVec.zero_and,BitVec.sub_zero,bo]

private theorem observed (a b c d:Word) (h:(a,b)=(c,d)):pairNat a b=pairNat c d:=by
  obtain ⟨eq0,eq1⟩:=Prod.mk.inj h
  rw [eq0,eq1]

private theorem pairResult (v:MachineState) :
    let m:=v.getReg .x7+minusOne
    let lo:=m &&& v.getReg .x6
    let hi:=m &&& v.getReg .x5
    rest (b1718 v)=pairNat (v.getReg .x11-lo) (v.getReg .x12-hi-borrow (v.getReg .x11) lo) :=by
  dsimp only
  unfold rest
  apply observed
  exact calcStep v

theorem subtract (s : MachineState) :
    rest (advance s)=(if threshold s≤rest s then rest s-threshold s else rest s) := by
  obtain ⟨oldLo,oldHi,cmpLo,cmpHi⟩:=picked s
  change rest (b1718 (pick s))=_
  rw [pairResult,oldLo,oldHi,cmpLo,cmpHi]
  exact numeric _ _ _ _ _ (selected s)

#print axioms subtract
end ShrincsGolfCandidate.Caps2833.Verify.Carry
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.Carry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open WotsRank.Machine
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem digit (s : MachineState) (j : Fin 16) (sj:s.getReg .x17=.ofNat 64 j.val)
    (one:s.getReg .x8=1#64) (k : Nat) (prev:s.getReg .x13=.ofNat 64 (k*2^(j.val+1)))
    (room:k*2^(j.val+1)<2^64) :
    (advance s).getReg .x13=.ofNat 64 (k*2^(j.val+1)+(if threshold s≤rest s then 2^j.val else 0)) := by
  have same:(pick s).getReg .x17=s.getReg .x17 ∧ (pick s).getReg .x8=s.getReg .x8 ∧
    (pick s).getReg .x13=s.getReg .x13 := by unfold pick;split <;>exact ⟨rfl,rfl,rfl⟩
  let skipped:=decide (rest s<threshold s)
  have chosen:(pick s).getReg .x7=if skipped then 1#64 else 0#64:=by
    simpa only [skipped,decide_eq_true_eq] using selected s
  have value:=selected_bit (pick s) j (same.1.trans sj) (same.2.1.trans one) skipped chosen k (same.2.2.trans prev) room
  change (b1718 (pick s)).getReg .x13=_
  by_cases b:threshold s≤rest s
  · simpa [b,skipped,Nat.not_lt.mpr b] using value
  · simpa [b,skipped,Nat.lt_of_not_ge b] using value

structure Environment (s : MachineState) (a b : Word) : Prop where
  low : s.getReg .x15=a
  hi : s.getReg .x16=b
  one : s.getReg .x8=1#64
  sentinel : s.getReg .x22=minusOne

theorem Environment.next {s : MachineState} {a b : Word} (h:Environment s a b) : Environment (advance s) a b := by
  unfold advance pick
  split <;>exact ⟨h.low,h.hi,h.one,h.sentinel⟩

theorem scan_run (n : Nat) (s : MachineState) (a b : Word) (k rem : Nat) (env:Environment s a b)
    (small:n≤16) (safe:pairNat a b*2^15<2^128)
    (room:(k+1)*2^n≤2^16)
    (pc:s.pc=if n=0 then 0x178c#64 else 0x1748#64)
    (counter:s.getReg .x17=if n=0 then minusOne else .ofNat 64 (n-1))
    (acc:s.getReg .x13=.ofNat 64 (k*2^n)) (before:rest s=rem) :
    ∃ (cost : Nat) (t : MachineState), 26*n≤cost ∧ cost≤27*n ∧
      Steps verifyImage s cost cost t ∧ t.pc=0x178c#64 ∧ Environment t a b ∧ RegsPreserved writes s t ∧
      (∀address,t.getMem address=s.getMem address) ∧
      t.getReg .x13=.ofNat 64 (CarryMath.scan (pairNat a b) n rem (k*2^n)).1 ∧
      rest t=(CarryMath.scan (pairNat a b) n rem (k*2^n)).2 := by
  induction n generalizing s k rem with
  | zero=>exact ⟨0,s,by decide,by decide,Steps.refl _,pc,env,fun _ _=>rfl,fun _=>rfl,acc,before⟩
  | succ n ih=>
    let j : Fin 16:=⟨n,by omega⟩
    have sj:s.getReg .x17=.ofNat 64 j.val:=by simpa [j] using counter
    have enoughRoom:pairNat a b*2^j.val<2^128:=lt_of_le_of_lt (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide : 0<2) (by change n≤15;omega))) safe
    have price:threshold s=pairNat a b*2^n:=by
      have q:=threshold_value s j sj (by rw [env.low,env.hi];exact enoughRoom)
      rwa [env.low,env.hi] at q
    let w:=pairNat a b
    have stamp:=digit s j sj env.one k acc (by change k*2^(n+1)<2^64;exact lt_of_le_of_lt (le_trans (Nat.mul_le_mul_right (2^(n+1)) (Nat.le_succ k)) room) (by decide : 2^16<2^64))
    have remainder:=subtract s
    rw [price,before] at stamp remainder
    obtain ⟨dec,_,dest,frame⟩:=state s j sj env.sentinel
    have single:=steps s (by simpa using pc) j sj
    have timeBounds:26≤time s ∧ time s≤27:=by unfold time;split <;> decide
    have recCall (k' rem' : Nat) (ok:(k'+1)*2^n≤2^16)
      (acc':(advance s).getReg .x13=.ofNat 64 (k'*2^n)) (remains:rest (advance s)=rem') :=
      ih (advance s) k' rem' env.next (by omega) ok dest dec acc' remains
    by_cases large:w*2^n≤rem
    · have eq:(2*k+1)*2^n=k*2^(n+1)+2^n:=by rw [pow_succ];ring
      obtain ⟨count,t,lc,hc,restSteps,last,held,regs,mem,tail,d⟩:=recCall (2*k+1) (rem-w*2^n)
        (by rw [pow_succ] at room;calc
              (2*k+1+1)*2^n=(k+1)*(2^n*2):=by ring
              _≤_:=room)
        (by rw [eq];simpa only [w,large,if_pos,Fin.val_mk,j] using stamp)
        (by simpa only [w,large,if_pos] using remainder)
      rw [CarryMath.scan,if_pos large,←eq]
      exact ⟨time s+count,t,by omega,by omega,single.trans restSteps,last,held,fun x hx=>(regs x hx).trans (preserves s x hx),fun x=>(mem x).trans (frame x),tail,d⟩
    · have eq:(2*k)*2^n=k*2^(n+1):=by rw [pow_succ];ring
      obtain ⟨count,t,lc,hc,restSteps,last,held,regs,mem,tail,d⟩:=recCall (2*k) rem
        (by rw [pow_succ] at room;calc
              (2*k+1)*2^n≤(2*k+2)*2^n:=by gcongr <;>omega
              _=(k+1)*(2^n*2):=by ring
              _≤_:=room)
        (by rw [eq];simpa only [w,large,if_false,Nat.add_zero,Fin.val_mk,j] using stamp)
        (by simpa only [w,large,if_false] using remainder)
      rw [CarryMath.scan,if_neg large,←eq]
      exact ⟨time s+count,t,by omega,by omega,single.trans restSteps,last,held,fun x hx=>(regs x hx).trans (preserves s x hx),fun x=>(mem x).trans (frame x),tail,d⟩

#print axioms scan_run
end ShrincsGolfCandidate.Caps2833.Verify.Carry
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.Entry
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000

def bootWords : List (BitVec 32) := [0x00e00137#32,0x00002097#32,0x9ec080e7#32]
theorem bootCode : CodeAt verifyImage 0x1000#64 bootWords :=
  Code.codeAt 0 bootWords (by decide) (by decide +kernel)
shrincs_block bootSym := symRun {} bootWords 0x1000#64 4
abbrev boot (s : MachineState) := bootSym.res.toState s
theorem boot_steps (s : MachineState) (p : s.pc=0x1000#64) :
    Steps verifyImage s 3 3 (boot s) := symRun_sound bootSym bootCode s p (by trivial)
theorem boot_memory (s : MachineState) (a : Word) : (boot s).getMem a=s.getMem a := rfl

def branchWords : List (BitVec 32) := [0x00051663#32]
theorem branchCode : CodeAt verifyImage 0x100c#64 branchWords :=
  Code.codeAt 3 branchWords (by decide) (by decide +kernel)
shrincs_block branchSym := symRun {} branchWords 0x100c#64 2
abbrev branch (s : MachineState) := branchSym.res.toState s
theorem branch_steps (s : MachineState) (p : s.pc=0x100c#64) :
    Steps verifyImage s 1 1 (branch s) := symRun_sound branchSym branchCode s p (by trivial)
theorem branch_memory (s : MachineState) (a : Word) : (branch s).getMem a=s.getMem a := rfl

def callHtWords : List (BitVec 32) := [0x00000097#32,0x454080e7#32]
theorem callHtCode : CodeAt verifyImage 0x1010#64 callHtWords :=
  Code.codeAt 4 callHtWords (by decide) (by decide +kernel)
shrincs_block callHtSym := symRun {} callHtWords 0x1010#64 3
abbrev callHt (s : MachineState) := callHtSym.res.toState s
theorem callHt_steps (s : MachineState) (p : s.pc=0x1010#64) :
    Steps verifyImage s 2 2 (callHt s) := symRun_sound callHtSym callHtCode s p (by trivial)
theorem callHt_memory (s : MachineState) (a : Word) : (callHt s).getMem a=s.getMem a := rfl

def haltWords : List (BitVec 32) := [0x00100293#32]
theorem haltCode : CodeAt verifyImage 0x1018#64 haltWords :=
  Code.codeAt 6 haltWords (by decide) (by decide +kernel)
shrincs_block haltSym := symRun {} haltWords 0x1018#64 2
abbrev halt (s : MachineState) := haltSym.res.toState s
theorem halt_steps (s : MachineState) (p : s.pc=0x1018#64) :
    Steps verifyImage s 1 1 (halt s) := symRun_sound haltSym haltCode s p (by trivial)
theorem halt_memory (s : MachineState) (a : Word) : (halt s).getMem a=s.getMem a := rfl

theorem boot_state (s : MachineState) : (boot s).pc=0x29f0#64 ∧
    (boot s).getReg .x1=0x100c#64 ∧ (boot s).getReg .x2=0xe00000#64 := ⟨rfl,rfl,rfl⟩

theorem branch_zero (s : MachineState) (h : s.getReg .x10=0) :
    (branch s).pc=0x1010#64 := by
  change (if !((s.getReg .x10)==0#64) then 0x1018#64 else 0x1010#64)=_
  simp [h]
theorem branch_nonzero (s : MachineState) (h : s.getReg .x10≠0#64) :
    (branch s).pc=0x1018#64 := by
  change (if !((s.getReg .x10)==0#64) then 0x1018#64 else 0x1010#64)=_
  simp [h]
theorem branch_regs (s : MachineState) (r : Reg) : (branch s).getReg r=s.getReg r := by
  cases r <;> rfl
theorem callHt_state (s : MachineState) :
    (callHt s).pc=0x1464#64 ∧ (callHt s).getReg .x1=0x1018#64 := ⟨rfl,rfl⟩
theorem callHt_regs (s : MachineState) (r : Reg) (other : r≠.x1) :
    (callHt s).getReg r=s.getReg r := by cases r <;> first | rfl | contradiction

theorem exit_fetch (s : MachineState) (h : s.pc=0x101c#64) :
    fetch verifyImage s=some (.base .ECALL) :=
  (CodeAt.fetch (Code.codeAt 7 [0x73#32] (by decide) (by decide +kernel)) s h).trans rfl

theorem from_halt (s : MachineState) (h : s.pc=0x1018#64) (fuel : Nat) :
    Riscv.execute verifyImage (fuel+2) s=pure
      { exit:=if s.getReg .x10=0 then .success else .failure,
        state:=halt s, cycles:=2, compressions:=0 } := by
  rw [show fuel+2=(fuel+1)+1 by omega,(halt_steps s h).execute]
  rw [execute_halt fuel (exit_fetch _ rfl) rfl]
  simp [Execution.charge]
  rfl

#print axioms boot_steps
#print axioms from_halt
end ShrincsGolfCandidate.Caps2833.Verify.Entry
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.Entry
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000

theorem forest_reject (s : MachineState) (p : s.pc=0x100c#64) (bad : s.getReg .x10≠0) (fuel : Nat) :
    Riscv.execute verifyImage (fuel+3) s=pure
      {exit:=.failure,state:=halt (branch s),cycles:=3,compressions:=0} := by
  rw [show fuel+3=(fuel+2)+1 by omega,(branch_steps s p).execute,
    from_halt _ (branch_nonzero s bad),branch_regs,if_neg bad]
  simp [Execution.charge] <;>rfl

theorem forest_pass (s : MachineState) (p : s.pc=0x100c#64) (ok : s.getReg .x10=0) :
    Steps verifyImage s 3 3 (callHt (branch s)) ∧ (callHt (branch s)).pc=0x1464#64 ∧
    (callHt (branch s)).getReg .x1=0x1018#64 ∧
    (∀ a,(callHt (branch s)).getMem a=s.getMem a) ∧
    (∀ r,r≠.x1 → (callHt (branch s)).getReg r=s.getReg r) := by
  have goto:=(branch_steps s p).trans (callHt_steps _ (branch_zero s ok))
  exact ⟨goto,(callHt_state _).1,(callHt_state _).2,fun _=>rfl,
    fun r other=>(callHt_regs _ r other).trans (branch_regs _ r)⟩

#print axioms forest_reject
#print axioms forest_pass
end ShrincsGolfCandidate.Caps2833.Verify.Entry
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.HashFrame
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Base
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem packed_nat (k : Nat) (f : Fin k → Nat) :
    (∑ i : Fin k, (f i % 2^64) * 2^(64*i.val)) = Logical.packWords (List.ofFn f) := by
  induction k with
  | zero => simp [Logical.packWords]
  | succ k ih =>
    rw [Fin.sum_univ_succ,List.ofFn_succ]
    simp only [Fin.val_zero,Nat.mul_zero,pow_zero,Nat.mul_one,Logical.packWords,Fin.val_succ]
    have sh (i : Fin k) : 2^(64*(i.val+1))=(2^(64*i.val))*(2^64) := by
      rw [← pow_add];congr 1
    simp_rw [sh,← Nat.mul_assoc]
    rw [← Finset.sum_mul,ih]
    omega

def wordsAt (s : MachineState) (src : Word) (k : Nat) (f : Fin k → Nat) :=
  ∀ i : Fin k, s.getMem (src+BitVec.ofNat 64 (8*i.val))=BitVec.ofNat 64 (f i)

theorem buffer_nat (s : MachineState) (src : Word) (k : Nat) (f : Fin k → Nat)
    (alignment : src.toNat%8=0) (bounds : src.toNat+8*k<2^64) (h : wordsAt s src k f) :
    readBuffer s src.toNat (8*k)=BitVec.ofNat (8*(8*k)) (Logical.packWords (List.ofFn f)) := by
  rw [readBuffer_eq_packWords s src k alignment bounds]
  unfold ShrincsGolfCandidate.F5_2871.Requests.packWords
  change BitVec.ofNat _ (∑ i : Fin k, (s.getMem (src+BitVec.ofNat 64 (8*i.val))).toNat * 2^(64*i.val)) = _
  rw [← packed_nat k f]
  apply congrArg (BitVec.ofNat _)
  apply Finset.sum_congr rfl
  intro i _
  rw [h i]
  rfl

theorem query1 (s : MachineState) (src : Word) (f : Fin 8 → Nat)
    (source : s.getReg .x10=src) (length : s.getReg .x11=64#64)
    (alignment : src.toNat%8=0) (bounds : src.toNat+64<2^64) (h : wordsAt s src 8 f) :
    hashInput s=Logical.oneBlock (List.ofFn f) := by
  unfold hashInput Logical.oneBlock
  have hn : (s.getReg .x11).toNat/64-1=0:=by rw [length];decide
  dsimp only
  rw [source];generalize (s.getReg .x11).toNat/64-1=N at hn ⊢
  subst N
  exact Sigma.ext rfl (heq_of_eq (buffer_nat s src 8 f alignment bounds h))

theorem query6 (s : MachineState) (src : Word) (f : Fin 48 → Nat)
    (source : s.getReg .x10=src) (length : s.getReg .x11=384#64)
    (alignment : src.toNat%8=0) (bounds : src.toNat+384<2^64) (h : wordsAt s src 48 f) :
    hashInput s=⟨5,BitVec.ofNat 3072 (Logical.packWords (List.ofFn f))⟩ := by
  unfold hashInput
  have hn : (s.getReg .x11).toNat/64-1=5:=by rw [length];decide
  dsimp only
  rw [source];generalize (s.getReg .x11).toNat/64-1=N at hn ⊢
  subst N
  exact Sigma.ext rfl (heq_of_eq (buffer_nat s src 48 f alignment bounds h))

#print axioms query1
#print axioms query6
end ShrincsGolfCandidate.Caps2833.Verify.HashFrame
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.HtStart
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
abbrev caller:Word:=0xe00000#64
abbrev sp:Word:=0xdffe70#64
abbrev frame (s:MachineState):=b1464 s
abbrev copied (s:MachineState):=b1494 (frame s)
abbrev routed (s:MachineState):=b14c4 (copied s)
abbrev pointers (s:MachineState):=b14f4 (routed s)
abbrev table (s:MachineState):=b1524 (pointers s)
abbrev start (s:MachineState):=b1554 (table s)

theorem steps (s:MachineState) (p:s.pc=0x1464#64) (ss:s.getReg .x2=caller) :
  Steps verifyImage s 66 66 (start s) ∧ (start s).pc=0x158c#64 ∧ (start s).getReg .x2=sp := by
  have ss1:(frame s).getReg .x2=sp:=by
    change s.getReg .x2+0xfffffffffffffe70#64=sp
    rw [ss];rfl
  have ss2:(copied s).getReg .x2=sp:=ss1
  have ss3:(routed s).getReg .x2=sp:=ss1
  have ss4:(pointers s).getReg .x2=sp:=ss1
  have ss5:(table s).getReg .x2=sp:=ss1
  have arg:(copied s).getReg .x10=0x1080#64:=rfl
  have a:=b1464_steps s p (by simp [Result.obligs,b1464Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ss,caller] <;> decide)
  have b:=b1494_steps (frame s) rfl (by simp [Result.obligs,b1494Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ss1,sp,BinOp.eval] <;> decide)
  have c:=b14c4_steps (copied s) rfl (by simp [Result.obligs,b14c4Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ss2,sp,arg,BinOp.eval] <;> decide)
  have d:=b14f4_steps (routed s) rfl (by simp [Result.obligs,b14f4Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ss3,sp] <;> decide)
  have e:=b1524_steps (pointers s) rfl (by simp [Result.obligs,b1524Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ss4,sp] <;> decide)
  have f:=b1554_steps (table s) rfl (by simp [Result.obligs,b1554Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ss5,sp] <;> decide)
  exact ⟨(((((a.trans b).trans c).trans d).trans e).trans f),rfl,ss1⟩

#print axioms steps
end ShrincsGolfCandidate.Caps2833.Verify.HtStart
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.HtStart
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
theorem memory1464 (s:MachineState) (stack:s.getReg .x2=caller) (q:Word) :
    (b1464 s).getMem q=
       if q=sp+312#64 then s.getReg .x25 else
       if q=sp+320#64 then s.getReg .x24 else
       if q=sp+328#64 then s.getReg .x23 else
       if q=sp+336#64 then s.getReg .x22 else
       if q=sp+344#64 then s.getReg .x21 else
       if q=sp+352#64 then s.getReg .x20 else
       if q=sp+360#64 then s.getReg .x19 else
       if q=sp+368#64 then s.getReg .x18 else
       if q=sp+376#64 then s.getReg .x9 else
       if q=sp+384#64 then s.getReg .x8 else
       if q=sp+392#64 then s.getReg .x1 else
       s.getMem q:=by
  simp only [b1464,b1464Sym.res,Result.toState_getMem,memEval,Addr.eval,E.eval,BinOp.eval,stack]
  <;>rfl
theorem memory1494 (s:MachineState) (stack:s.getReg .x2=sp) (q:Word) :
    (b1494 s).getMem q=
       if q=sp+176#64 then s.getMem 0x1090#64 else
       if q=sp+184#64 then s.getMem 0x1088#64 else
       if q=sp+192#64 then s.getMem 0x1080#64 else
       if q=sp+296#64 then s.getReg .x27 else
       if q=sp+304#64 then s.getReg .x26 else
       s.getMem q:=by
  simp only [b1494,b1494Sym.res,Result.toState_getMem,memEval,Addr.eval,E.eval,BinOp.eval,stack]
  <;>rfl
theorem memory14c4 (s:MachineState) (stack:s.getReg .x2=sp) (q:Word) :
    (b14c4 s).getMem q=
       if q=sp+168#64 then s.getReg .x11 else
       s.getMem q:=by
  simp only [b14c4,b14c4Sym.res,Result.toState_getMem,memEval,Addr.eval,E.eval,BinOp.eval,stack]
  <;>rfl
theorem memory14f4 (s:MachineState) (stack:s.getReg .x2=sp) (q:Word) :
    (b14f4 s).getMem q=
       if q=sp+104#64 then s.getReg .x14<<<4 else
       if q=sp+8#64 then s.getReg .x14 else
       if q=sp+48#64 then (s.getReg .x11 ^^^ 0xffffffffffffffff#64) else
       if q=sp+32#64 then s.getReg .x14<<<2 else
       s.getMem q:=by
  simp only [b14f4,b14f4Sym.res,Result.toState_getMem,memEval,Addr.eval,E.eval,BinOp.eval,stack]
  <;>rfl
theorem memory1524 (s:MachineState) (stack:s.getReg .x2=sp) (q:Word) :
    (b1524 s).getMem q=
       if q=sp+24#64 then 0xffc578#64 else
       if q=sp+40#64 then s.getReg .x10+s.getReg .x14 else
       s.getMem q:=by
  simp only [b1524,b1524Sym.res,Result.toState_getMem,memEval,Addr.eval,E.eval,BinOp.eval,stack]
  <;>rfl
theorem memory1554 (s:MachineState) (stack:s.getReg .x2=sp) (q:Word) :
    (b1554 s).getMem q=
       if q=sp+112#64 then 0x1800000000#64 else
       if q=sp+16#64 then s.getReg .x10 else
       s.getMem q:=by
  simp only [b1554,b1554Sym.res,Result.toState_getMem,memEval,Addr.eval,E.eval,BinOp.eval,stack]
  <;>rfl
theorem copy_regs (s:MachineState): (b1494 s).getReg .x10=0x1080#64 ∧
    (b1494 s).getReg .x11=s.getMem 0x1098#64:=by exact ⟨rfl,rfl⟩
#print axioms memory1494
#print axioms memory14f4
end ShrincsGolfCandidate.Caps2833.Verify.HtStart
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.HtStart
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
abbrev nword (n:Nat):Word:=BitVec.ofNat 64 n
def deepWord (p:Position):Word:=if route p then 0#64 else 1#64
def flagWord (p:Position):Word:=if route p then 1#64 else 0#64

theorem predicate (p:Position) :
    (if BitVec.ult (nword (Address.flat p)>>>31) 31#64 then 1#64 else 0#64)=deepWord p:=by
  obtain ⟨pred,_⟩:=Geometry.threshold p
  have a:=p.1.isLt;have b:=p.2.isLt
  have sm:Address.flat p<2^64:=by unfold Address.flat;omega
  have word:(nword (Address.flat p)>>>31).toNat=(Address.flat p)/2^31:=by
    simp only [nword,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt sm,Nat.shiftRight_eq_div_pow]
  by_cases h:31≤Address.flat p/2^31
  · have truth:route p=true:=pred.symm.trans (decide_eq_true h)
    have no:BitVec.ult (nword (Address.flat p)>>>31) 31#64=false:=by
      apply decide_eq_false;change ¬(nword (Address.flat p)>>>31).toNat<31;rw [word];omega
    simp [deepWord,truth,no]
  · have truth:route p=false:=pred.symm.trans (decide_eq_false h)
    have yes:BitVec.ult (nword (Address.flat p)>>>31) 31#64=true:=by
      apply decide_eq_true;change (nword (Address.flat p)>>>31).toNat<31;rw [word];omega
    simp [deepWord,truth,yes]

private theorem offset_math (n:Nat):
    nword (n+33285996544)+0xfffffff840000000#64=nword n:=by
  rw [show nword (n+33285996544)=nword n+nword 33285996544 from (bv_ofNat_add n 33285996544).symm,BitVec.add_assoc]
  exact BitVec.add_zero _

theorem location (p:Position) :
    nword (Address.flat p)+((deepWord p+0xffffffffffffffff#64) &&& 0xfffffff840000000#64)=nword (Geometry.word p 0) :=by
  have zero:Geometry.word p 0=Address.loc p:=by simp [Geometry.word,Geometry.consumed]
  rw [zero];unfold deepWord
  by_cases short:route p=true
  · have less:¬Address.deep p:=by change decide (124≤p.1.val)=true at short;have h:=of_decide_eq_true short;change ¬p.1.val<124;omega
    rw [if_pos short,(Address.local_short p less).1]
    exact offset_math _
  · have low:Address.deep p:=by change ¬decide (124≤p.1.val)=true at short;by_cases yes:124≤p.1.val;exact False.elim (short (decide_eq_true yes));exact Nat.lt_of_not_ge yes
    rw [if_neg short,(Address.local_deep p low).1]
    change nword (Address.flat p)+0=nword (Address.flat p)
    exact BitVec.add_zero _
theorem registers (c:MachineState) (p:Position) (ptr:c.getReg .x10=0x1080#64)
    (position:c.getMem 0x1100#64=nword (Address.flat p)) :
    let a:=b14c4 c
    let b:=b14f4 a
    a.getReg .x10=nword (Address.flat p) ∧ a.getReg .x11=deepWord p ∧ a.getReg .x14=flagWord p ∧
    b.getReg .x23=nword (Geometry.word p 0) ∧ b.getReg .x1=nword (Geometry.rest p 0) ∧
    b.getReg .x20=0xffffffffffff#64 ∧ b.getReg .x21=22193#64:=by
  let a:=b14c4 c
  have x:a.getReg .x10=nword (Address.flat p):=by change c.getMem (c.getReg .x10+128#64)=_;rw [ptr];exact position
  have d:a.getReg .x11=deepWord p:=by change (if BitVec.ult (a.getReg .x10>>>31) 31#64 then 1#64 else 0#64)=_;rw [x,predicate]
  have f:a.getReg .x14=flagWord p:=by change a.getReg .x11 ^^^ 1#64=_;rw [d];unfold deepWord flagWord;split <;>rfl
  have m:a.getReg .x12=deepWord p+0xffffffffffffffff#64:=by change a.getReg .x11+0xffffffffffffffff#64= _;rw [d]
  have bias:a.getReg .x13=0xffffffffffffffe1#64:=rfl
  have observed (v:MachineState):(b14f4 v).getReg .x23=v.getReg .x10+(v.getReg .x12 &&& (v.getReg .x13<<<30)):=rfl
  have l:(b14f4 a).getReg .x23=nword (Geometry.word p 0):=by
    rw [observed,x,m,bias]
    exact location p
  have rest:(b14f4 a).getReg .x1=nword (Geometry.rest p 0):=by
    change a.getReg .x11+37#64=_
    rw [d];simp only [Geometry.rest,Geometry.consumed];unfold deepWord;split <;>rfl
  exact ⟨x,d,f,l,rest,rfl,rfl⟩
#print axioms registers
end ShrincsGolfCandidate.Caps2833.Verify.HtStart
end
