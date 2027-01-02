-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.DirectMeter
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.EntryScan
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.LocalRows
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.RingLayer
import ShrincsGolfCandidate.CamusA156.Scheme.Security.ControlSuccs
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000
section
namespace A156.Clock.Local.Unrank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter
open A156.Clock.Ratio ShrincsGolfCandidate.M167_2832.Machine.Rv
variable {b d : Bool} {s t : MachineState} {l n k j : Nat} {q r : Tag}
theorem seed_row (read : (contract b d).require .seed l s)
   (act : ((plan b).rule .seed).holds s t r) :
   r = .dec∧Row b l t (roots b l):=by
 have pair:=read rfl
 cases b
 · simp only [plan,rule,Rule.holds,Bool.false_eq_true,if_false] at act
   obtain ⟨dst,up⟩:=act
   refine ⟨dst,?_,?_⟩
   · change t.getReg .x22=_
     rw [up,if_pos rfl]
     change s.getReg .x18 + 0=_
     rw [add_zero]; exact pair.1
   change t.getReg .x28=_
   rw [up,if_neg (by decide : Reg.x22 ≠ Reg.x28)]
   exact pair.2
 simp only [plan,rule,Rule.holds,if_true,List.mem_cons,List.not_mem_nil,or_false] at act
 obtain ⟨dst,up⟩:=act
 exact ⟨dst,(up _ (.inl rfl)).trans pair.1,(up _ (.inr rfl)).trans pair.2⟩
theorem next (h : inv b d q l s k) (read : (contract b d).require q l s)
   (act : ((plan b).rule q).holds s t r) :
   ∃ k', inv b d r ((contract b d).move q l s) t k' ∧
     (contract b d).debit q l + k' ≤ k + (contract b d).refill q l := by
 cases q
 case seed =>
   obtain ⟨dst,row⟩:=seed_row read act
   subst r
   obtain ⟨m,hm,he⟩:=lengths b l
   rw [he] at row
   change k=base d l (roots b l) at h
   rw [he] at h
   exact ⟨k,⟨m,hm,row,h⟩,by simp [contract,Slice.policy,slab]⟩
 all_goals simp only [plan,rule,Rule.holds,List.mem_cons,List.not_mem_nil,or_false] at act
 case outside =>
   rcases act.1 with rfl|rfl <;> exact ⟨0,rfl,by simp [contract,Slice.policy,slab]⟩
 case enter =>
   obtain ⟨rfl,_⟩:=act
   exact ⟨fee b d l,rfl,by simp [contract,Slice.policy,slab]⟩
 case front =>
   change k=fee b d l at h
   rcases act.1 with rfl|rfl|rfl
   · exact ⟨k,h,by simp [contract,Slice.policy,slab]⟩
   · exact ⟨k,h,by simp [contract,Slice.policy,slab]⟩
   exact ⟨0,rfl,by simp [contract,Slice.policy,slab]⟩
 case dec =>
   obtain ⟨m,hm,row,hk⟩:=h
   obtain ⟨rfl,up⟩:=act
   refine ⟨k,⟨m,hm,⟨?_,?_⟩,hk⟩,by simp [contract,Slice.policy,slab]⟩
   · rw [up,if_pos rfl,Src.eval,row.1]
     exact (arith ⟨m,by omega⟩).2.2.1
   rw [up,if_neg (rw_ne b)]
   exact row.2
 case start =>
   obtain ⟨m,hm,row,hk⟩:=h
   obtain ⟨dst,up⟩:=act
   have row' := row.retain (up _ (.inl rfl)) (up _ (.inr rfl))
   rcases dst with rfl|rfl
   · exact ⟨k,⟨m,hm,row',hk⟩,by simp [contract,Slice.policy,slab]⟩
   refine ⟨finalCost d l m,⟨m,hm,row',rfl⟩,?_⟩
   simpa [contract,Slice.policy,slab,hk,launch] using slack d l m 0
 case zeroD =>
   obtain ⟨m,hm,row,hk⟩:=h
   obtain ⟨rfl,up⟩:=act
   have hw:=(widths l).1
   refine ⟨k,⟨m,0,hm,show 0 < width l by omega,row.retain ?_ ?_,?_,hk.trans (launch d l m).symm⟩,
     by simp [contract,Slice.policy,slab]⟩
   · rw [up,if_neg (dr_ne b)]
   · rw [up,if_neg (dw_ne b)]
   rw [Digit,up,if_pos rfl]
   rfl
 case walk =>
   obtain ⟨m,i,hm,hi,row,dig,hk⟩:=h
   obtain ⟨dst,up⟩:=act
   have row' := row.retain (up _ (.inl rfl)) (up _ (.inr (.inl rfl)))
   have dig' : Digit b t i := (up _ (.inr (.inr rfl))).trans dig
   rcases dst with rfl|rfl|rfl
   · exact ⟨k,⟨m,i,hm,hi,row',dig',hk⟩,by simp [contract,Slice.policy,slab]⟩
   · exact ⟨k,⟨m,i,hm,hi,row',dig',hk⟩,by simp [contract,Slice.policy,slab]⟩
   exact ⟨finalCost d l m,⟨m,hm,row',rfl⟩,by simp [contract,Slice.policy,slab,hk,slack]⟩
 case inc =>
   obtain ⟨m,i,hm,hi,row,dig,hk⟩:=h
   obtain ⟨rfl,up⟩:=act
   refine ⟨k,⟨m,i,hm,hi,row.retain ?_ ?_,?_,hk⟩,by simp [contract,Slice.policy,slab]⟩
   · rw [up,if_neg (dr_ne b)]
   · rw [up,if_neg (dw_ne b)]
   unfold Digit at dig ⊢
   rw [up,if_pos rfl,Src.eval,dig]
   have wh:=(widths l).2
   exact (arith ⟨i,by omega⟩).2.1
 case probe =>
   obtain ⟨m,i,hm,hi,row,dig,hk⟩:=h
   obtain ⟨rfl,up⟩:=act
   exact ⟨k,⟨m,i,hm,hi,row.retain (up _ (.inl rfl)) (up _ (.inr (.inl rfl))),
     (up _ (.inr (.inr rfl))).trans dig,hk⟩,by simp [contract,Slice.policy,slab]⟩
 case cmp =>
   obtain ⟨m,i,hm,hi,row,dig,hk⟩:=h
   obtain ⟨dst,up⟩:=act
   have row' := row.retain (up _) (up _)
   have dig' : Digit b t (i+1) := (up _).trans dig
   unfold Digit at dig
   rw [dig,row.2,cmp hi] at dst
   by_cases endDigit : width l ≤ i+1
   · simp only [endDigit,decide_true,if_true] at dst
     subst r
     exact ⟨finalCost d l m,⟨m,hm,row',rfl⟩,by simp [contract,Slice.policy,slab,hk,slack]⟩
   simp only [endDigit,decide_false] at dst
   subst r
   exact ⟨k,⟨m,i,hm,show i+1 < width l by omega,row',dig',hk⟩,by simp [contract,Slice.policy,slab]⟩
 case pass =>
   obtain ⟨m,i,hm,hi,row,dig,hk⟩:=h
   obtain ⟨rfl,up⟩:=act
   exact ⟨k,⟨m,i,hm,hi,row.retain (up _ (.inl rfl)) (up _ (.inr (.inl rfl))),
     (up _ (.inr (.inr rfl))).trans dig,hk⟩,by simp [contract,Slice.policy,slab]⟩
 case inner =>
   obtain ⟨m,i,hm,hi,row,dig,hk⟩:=h
   obtain ⟨dst,up⟩:=act
   have row' := row.retain (up _ (.inl rfl)) (up _ (.inr (.inl rfl)))
   have dig' : Digit b t (i+1) := (up _ (.inr (.inr rfl))).trans dig
   have eq:=tight d m hi
   rcases dst with rfl|rfl
   · exact ⟨left d l m (i+1),⟨m,i+1,hm,hi,row',dig',rfl⟩,
       by simp [contract,Slice.policy,slab,hk,eq]⟩
   have enough:=Nat.add_le_add_left (slack d l m (i+1)) (hit (target d) .inner)
   exact ⟨finalCost d l m,⟨m,hm,row',rfl⟩,by
     simp [contract,Slice.policy,slab,hk]
     exact enough.trans eq.le⟩
 case tail =>
   obtain ⟨m,hm,row,hk⟩:=h
   obtain ⟨dst,up⟩:=act
   have row' := row.retain (up _ (.inl rfl)) (up _ (.inr rfl))
   rcases dst with rfl|rfl|rfl
   · exact ⟨k,⟨m,hm,row',hk⟩,by simp [contract,Slice.policy,slab]⟩
   · exact ⟨k,⟨m,hm,row',hk⟩,by simp [contract,Slice.policy,slab]⟩
   exact ⟨0,rfl,by simp [contract,Slice.policy,slab]⟩
 case outer =>
   obtain ⟨m,hm,row,hk⟩:=h
   obtain ⟨dst,up⟩:=act
   have row' := row.retain (up _) (up _)
   have hc : CmpOp.ne.eval (word m) 0=decide (m ≠ 0) :=
     (arith ⟨m,by omega⟩).2.2.2
   rw [row.1,show s.getReg Reg.x0=0 from rfl,hc] at dst
   cases m with
   | zero =>
     change r = .outside at dst
     subst r
     exact ⟨0,rfl,by simp [contract,Slice.policy,slab,hk,finalCost,base]⟩
   | succ m =>
     change r = .dec at dst
     subst r
     exact ⟨base d l (m+1),⟨m,by omega,row',rfl⟩,by
       simp [contract,Slice.policy,slab,hk,finalCost,Nat.add_comm]⟩
def balance (b d : Bool) : Balance (contract b d):=⟨inv b d,paid,next⟩
theorem bound (b d : Bool) {im : Image} (code : im.code=verifyImage.code)
    (h : Hash) (n : Nat) (s : MachineState) (pc : s.pc=4096) (obs : Disciplined h im s) :
    (seen h im n s).count (location b d) ≤ fee b d 0 + (fee b d 1 + (fee b d 2 + fee b d 3)):=by
  refine (slab b).bound (target d) (fee b d) _ ?_ (checked b) (balance b d) code h n s pc obs ?_
  · cases b <;> cases d <;> decide +kernel
  cases b <;> rfl
end A156.Clock.Local.Unrank
end
section
namespace A156.Clock.Local.Fold
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter
open A156.Clock.Ratio ShrincsGolfCandidate.M167_2832.Machine.Rv
inductive Lane | guard | plain | tail
deriving DecidableEq,Repr
inductive Tag | outside | enter | front | seed | carry | init | body | inc | rest | test
deriving DecidableEq,Repr
def initAt : Lane→ Nat
| .guard=>0x2b44
| .plain=>0x2b90
| .tail=>0x2cac
def incAt : Lane→ Nat
| .guard=>0x2b54
| .plain=>0x2bac
| .tail=>0x2cd8
def testAt : Lane→ Nat
| .guard=>0x2b58
| .plain=>0x2bb4
| .tail=>0x2ce4
def stopAt : Lane→ Nat
| .guard=>0x2b5c
| .plain=>0x2ca8
| .tail=>0x2e24
def counter : Lane→ Reg
| .guard => .x11
| _ => .x22
def boundReg : Lane→ Reg
| .plain => .x6
| _ => .x24
def source : Lane→ Reg
| .plain => .x0
| _ => .x6
def begin (a : Lane) (l : Nat):=if a = .plain then 0 else basic l
def stop (a : Lane) (l : Nat):=if a = .plain then basic l else digits l
def fee (a : Lane) (l : Nat):=if a = .plain then basic l else 7
def mark (a : Lane) (p : Word) : Tag :=
 let n:=p.toNat
 if p=0x2748 then .enter
 else if p=0x2b44 then .seed
 else if 0x2748 < n∧n < 0x2b44 then .front
 else if 0x2b44 < n∧n < initAt a then .carry
 else if n=initAt a then .init
 else if n=incAt a then .inc
 else if incAt a < n∧n < testAt a then .rest
 else if n=testAt a then .test
 else if initAt a < n∧n < stopAt a then .body
 else if a ≠ .guard ∧ 0x3bc8 ≤ n ∧ n < 0x3c58 then .carry
 else if a = .tail ∧ 0x3b0c ≤ n ∧ n < 0x3b5c then .body
 else .outside
def move (a : Lane) : Rule Tag :=
 .alu (counter a) .add (.reg (source a)) (.imm 0) .body
def rule (a : Lane) : Tag→ Rule Tag
| .outside => .pass [] [.outside,.enter]
| .enter => .pass [] [.front]
| .front => .pass [] [.front,.seed,.outside]
| .seed=>if a = .guard then move a else .pass [.x24,.x6] [.carry]
| .carry => .pass [.x24,.x6] [.carry,.init,.outside]
| .init=>move a
| .body => .pass [counter a,boundReg a] [.body,.inc,.outside]
| .inc => .alu (counter a) .add (.reg (counter a)) (.imm 1)
  (if a = .guard then .test else .rest)
| .rest => .pass [counter a,boundReg a] [.rest,.test]
| .test => match a with
  | .guard => .branch .ltu .x11 .x24 .body .outside
  | .plain => .branch .eq .x22 .x6 .outside .body
  | .tail => .branch .geu .x22 .x24 .outside .body
def plan (a : Lane) : Plan Tag:=⟨mark a,rule a⟩
end A156.Clock.Local.Fold
end
section
namespace A156.Clock.Local.Fold
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter
open A156.Clock.Ratio ShrincsGolfCandidate.M167_2832.Machine.Rv
def Frame (l : Nat) (s : MachineState) :=
 s.getReg .x24=word (digits l)∧s.getReg .x6=word (basic l)
def slab (a : Lane) : Slice (plan a) where
 outside := .outside
 enter := .enter
 need q l s:=q = .seed→ Frame l s
 at_entry pc:=by simp [plan,mark,ite_eq_iff]
 at_branch:=by cases a <;> decide +kernel
 reads s l obs:=by
  intro he
  simp [plan,mark,ite_eq_iff] at he
  exact obs.fold he.2
def pol (a : Lane):=(slab a).policy .test (fee a)
theorem lim (a : Lane) (l : Nat) :
  begin a l + fee a l=stop a l∧begin a l < stop a l∧stop a l ≤ 22:=by
 unfold begin fee stop basic digits
 split_ifs <;> decide
def decision (a : Lane) (x y : Word) : Tag :=
 match a with
 | .guard=>if CmpOp.ltu.eval x y then .body else .outside
 | .plain=>if CmpOp.eq.eval x y then .outside else .body
 | .tail=>if CmpOp.geu.eval x y then .outside else .body
theorem choose (a : Lane) : ∀ i j : Fin 23,i.val ≤ j.val→
  decision a (word i.val) (word j.val) =
   (if i.val < j.val then Tag.body else .outside):=by
 cases a <;> decide +kernel
theorem inc (n : Fin 23) : word n.val + 1=word (n.val+1):=by
 revert n
 decide +kernel
def State (a : Lane) (l : Nat) (s : MachineState) (j : Nat) :=
 s.getReg (counter a)=word j∧s.getReg (boundReg a)=word (stop a l)
def inv (a : Lane) (q : Tag) (l : Nat) (s : MachineState) (k : Nat) :=
 match q with
 | .outside | .enter=>k=0
 | .front | .seed=>k=fee a l
 | .carry | .init=>k=fee a l∧Frame l s
 | .body | .inc => ∃ j,j < stop a l∧State a l s j∧k + j=stop a l
 | .rest | .test => ∃ j,j < stop a l∧State a l s (j+1)∧k + j=stop a l
variable {a : Lane} {s t : MachineState} {l n k j : Nat} {q r : Tag}
theorem Frame.keep (x : Frame l s)
  (up : ∀ z,z=Reg.x24∨z=Reg.x6→ t.getReg z=s.getReg z) : Frame l t :=
 ⟨(up _ (.inl rfl)).trans x.1,(up _ (.inr rfl)).trans x.2⟩
theorem State.keep (x : State a l s j)
  (up : ∀ z,z=counter a∨z=boundReg a→ t.getReg z=s.getReg z) : State a l t j :=
 ⟨(up _ (.inl rfl)).trans x.1,(up _ (.inr rfl)).trans x.2⟩
theorem sep (a) : counter a ≠ boundReg a:=by cases a <;> decide
theorem seeded (regs : Frame l s) (act : (move a).holds s t r) :
   r = .body∧State a l t (begin a l):=by
 simp only [move,Rule.holds] at act
 obtain ⟨rfl,up⟩:=act
 refine ⟨rfl,?_,?_⟩
 · rw [up,if_pos rfl]
   change s.getReg (source a) + 0=_
   rw [add_zero]
   cases a with
   | guard | tail=>exact regs.2
   | plain=>rfl
 rw [up,if_neg (sep a)]
 cases a with
 | guard | tail=>exact regs.1
 | plain=>exact regs.2
theorem branch (act : (rule a .test).holds s t r) :
  r=decision a (s.getReg (counter a)) (s.getReg (boundReg a)) ∧
  ∀ z,t.getReg z=s.getReg z:=by
 cases a <;> exact act
theorem paid (h : inv a q l s k) (_ : (pol a).require q l s) :
   (pol a).debit q l ≤ k + (pol a).refill q l:=by
 apply Nat.le_add_right_of_le
 change hit .test q ≤ k
 by_cases he : q = .test
 · subst q
   obtain ⟨i,hi,_,hk⟩:=h
   change 1 ≤ k
   omega
 simp [hit,he]
end A156.Clock.Local.Fold
end
section
namespace A156.Clock.Local.Fold
open A156.Clock.Ratio A156.Images
theorem guard_scan : Scale.scan (plan .guard) 4096 verifyImage.code=true:=by decide +kernel
end A156.Clock.Local.Fold
end
section
namespace A156.Clock.Local.Fold
open A156.Clock.Ratio A156.Images
theorem plain_scan : Scale.scan (plan .plain) 4096 verifyImage.code=true:=by decide +kernel
end A156.Clock.Local.Fold
end
section
namespace A156.Clock.Local.Fold
open A156.Clock.Ratio A156.Images
theorem tail_scan : Scale.scan (plan .tail) 4096 verifyImage.code=true:=by decide +kernel
end A156.Clock.Local.Fold
end
section
namespace A156.Clock.Local.Fold
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter
open A156.Clock.Ratio ShrincsGolfCandidate.M167_2832.Machine.Rv
theorem checked (a : Lane) : Scale.scan (plan a) 4096 verifyImage.code=true:=by
 cases a with
 | guard=>exact guard_scan
 | plain=>exact plain_scan
 | tail=>exact tail_scan
variable {a : Lane} {s t : MachineState} {l n k j : Nat} {q r : Tag}
theorem launch (regs : Frame l s) (act : (move a).holds s t r) :
  inv a r l t (fee a l):=by
 obtain ⟨rfl,st⟩:=seeded regs act
 obtain ⟨size,lo,_⟩:=lim a l
 exact ⟨begin a l,lo,st,(Nat.add_comm _ _).trans size⟩
theorem next (h : inv a q l s k) (read : (pol a).require q l s)
   (act : ((plan a).rule q).holds s t r) :
   ∃ k', inv a r ((pol a).move q l s) t k' ∧
     (pol a).debit q l + k' ≤ k + (pol a).refill q l := by
 cases q
 case seed =>
   change k=fee a l at h
   have regs : Frame l s:=read rfl
   simp only [plan,rule] at act
   split at act
   · exact ⟨k,h.symm ▸ launch regs act,by simp [pol,Slice.policy,slab,hit]⟩
   simp only [Rule.holds,List.mem_cons,List.not_mem_nil,or_false] at act
   obtain ⟨rfl,up⟩:=act
   exact ⟨k,⟨h,regs.keep up⟩,by simp [pol,Slice.policy,slab,hit]⟩
 case init =>
   obtain ⟨hk,regs⟩:=h
   subst k
   exact ⟨_,launch regs act,by simp [pol,Slice.policy,slab,hit]⟩
 case test =>
   obtain ⟨i,hi,st,hk⟩:=h
   obtain ⟨dst,up⟩:=branch act
   have bound:=(lim a l).2.2
   have cond : decision a (word (i+1)) (word (stop a l)) =
       (if i+1 < stop a l then Tag.body else .outside) :=
     choose a ⟨i+1,by omega⟩ ⟨stop a l,by omega⟩ hi
   rw [st.1,st.2,cond] at dst
   split at dst
   next more =>
     subst r
     exact ⟨k-1,⟨i+1,more,st.keep (fun z _ => up z),show k-1+(i+1) = stop a l by omega⟩,
       by change 1+(k-1) ≤ k+0; omega⟩
   subst r
   exact ⟨0,rfl,by change 1+0 ≤ k+0; omega⟩
 all_goals simp only [plan,rule,Rule.holds,List.mem_cons,List.not_mem_nil,or_false] at act
 case outside =>
   rcases act.1 with rfl|rfl <;> exact ⟨0,rfl,by simp [pol,Slice.policy,slab,hit]⟩
 case enter =>
   obtain ⟨rfl,_⟩:=act
   exact ⟨fee a l,rfl,by simp [pol,Slice.policy,slab,hit]⟩
 case front =>
   change k=fee a l at h
   rcases act.1 with rfl|rfl|rfl
   · exact ⟨k,h,by simp [pol,Slice.policy,slab,hit]⟩
   · exact ⟨k,h,by simp [pol,Slice.policy,slab,hit]⟩
   exact ⟨0,rfl,by simp [pol,Slice.policy,slab,hit]⟩
 case carry =>
   obtain ⟨hk,regs⟩:=h
   obtain ⟨dst,up⟩:=act
   rcases dst with rfl|rfl|rfl
   · exact ⟨k,⟨hk,regs.keep up⟩,by simp [pol,Slice.policy,slab,hit]⟩
   · exact ⟨k,⟨hk,regs.keep up⟩,by simp [pol,Slice.policy,slab,hit]⟩
   exact ⟨0,rfl,by simp [pol,Slice.policy,slab,hit]⟩
 case body =>
   obtain ⟨m,hm,st,hk⟩:=h
   obtain ⟨dst,up⟩:=act
   rcases dst with rfl|rfl|rfl
   · exact ⟨k,⟨m,hm,st.keep up,hk⟩,by simp [pol,Slice.policy,slab,hit]⟩
   · exact ⟨k,⟨m,hm,st.keep up,hk⟩,by simp [pol,Slice.policy,slab,hit]⟩
   exact ⟨0,rfl,by simp [pol,Slice.policy,slab,hit]⟩
 case inc =>
   obtain ⟨m,hm,st,hk⟩:=h
   obtain ⟨rfl,up⟩:=act
   have hi:=(lim a l).2.2
   have st' : State a l t (m+1) := by
     constructor
     · rw [up,if_pos rfl,Src.eval,st.1]
       exact inc ⟨m,by omega⟩
     rw [up,if_neg (sep a)]
     exact st.2
   split <;> exact ⟨k,⟨m,hm,st',hk⟩,by simp [pol,Slice.policy,slab,hit]⟩
 case rest =>
   obtain ⟨m,hm,st,hk⟩:=h
   obtain ⟨dst,up⟩:=act
   rcases dst with rfl|rfl <;>
     exact ⟨k,⟨m,hm,st.keep up,hk⟩,by simp [pol,Slice.policy,slab,hit]⟩
def balance (a : Lane) : Balance (pol a):=⟨inv a,paid,next⟩
theorem bound (a : Lane) {im : Image} (code : im.code=verifyImage.code)
    (h : Hash) (n : Nat) (s : MachineState) (pc : s.pc=4096) (obs : Disciplined h im s) :
    (seen h im n s).count (testAt a) ≤ fee a 0 + (fee a 1 + (fee a 2 + fee a 3)):=by
  refine (slab a).bound .test (fee a) _ ?_ (checked a) (balance a) code h n s pc obs ?_
  · cases a <;> decide +kernel
  cases a <;> rfl
end A156.Clock.Local.Fold
end
section
namespace A156.Clock.Local
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp A156.Images A156.DirectMeter
theorem constant_entry : entry (fun _=>1)=observe 0x2748:=by
 funext s l
 unfold entry observe
 by_cases he : s.pc=0x2748
 · rw [he]
   rfl
 have neq : s.pc.toNat ≠ 0x2748:=fun h=>he (BitVec.eq_of_toNat_eq h)
 simp only [if_neg he,beq_iff_eq,if_neg neq]
theorem layers {im : Image} (code : im.code=verifyImage.code)
    (h : Hash) (n : Nat) (s : MachineState) (pc : s.pc=4096) (obs : Disciplined h im s) :
    (seen h im n s).count 0x2748 ≤ 4:=by
  have grant:=Order.all_layers code h n s pc obs (fun _=>1)
  rw [constant_entry,counted] at grant
  exact grant
theorem twelve {im : Image} (code : im.code=verifyImage.code)
    (h : Hash) (n : Nat) (s : MachineState) (pc : s.pc=4096) (obs : Disciplined h im s) :
    Twelve (seen h im n s):=by
  intro addr cap inside
  simp only [pending,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at inside
  rcases inside with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Owner.bound code h n s pc obs
  · exact layers code h n s pc obs
  · exact Split.bound false code h n s pc obs
  · exact Split.bound true code h n s pc obs
  · exact Nat.le_trans (Unrank.bound false true code h n s pc obs) (by decide)
  · exact Unrank.bound false false code h n s pc obs
  · exact Nat.le_trans (Unrank.bound true true code h n s pc obs) (by decide)
  · exact Unrank.bound true false code h n s pc obs
  · exact Fold.bound .guard code h n s pc obs
  · exact Fold.bound .plain code h n s pc obs
  · exact Fold.bound .tail code h n s pc obs
  · exact Tree.bound code h n s pc obs
theorem all_rows {im : Image} (code : im.code=verifyImage.code)
    (h : Hash) (n : Nat) (s : MachineState) (pc : s.pc=4096) (obs : Disciplined h im s) :
    Bounded rows (seen h im n s) :=
  complete code h n s pc (sixteen_from_twelve code h n s pc (twelve code h n s pc obs))
theorem local_price {im : Image} (code : im.code=verifyImage.code)
    (h : Hash) (n : Nat) (s : MachineState) (pc : s.pc=4096) (obs : Disciplined h im s) :
    let r:=evalWithAnswerFn h (execute im n s)
    r.cycles ≤ 91856 + 203*r.compressions :=
  prefix_price im code h n s pc (all_rows code h n s pc obs)
def ReadContract (sub : Submission) :=
 ∀ h x,Disciplined h (sub.image .verify) (initialState sub .verify x)
theorem verify_limit (sub : Submission)
  (code : (sub.image .verify).code=verifyImage.code)
  (obs : ReadContract sub)
  (blocks : ∀ h x,(evalWithAnswerFn h (sub.run .verify x)).compressions ≤ 2247) :
  sub.VerificationCycles 548000:=by
 refine verification12 sub code ?_ blocks
 intro h x
 exact twelve code h CYCLE_LIMIT _ (entry_pc sub x) (obs h x)
end A156.Clock.Local
end
section
namespace A156.Clock.Local.Flow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Clock.Ratio A156.DirectMeter
inductive Tag | g0 | m25e4 | g1 | m25f4 | m25f8 | m25fc | g2 | g3 | m2728 | g4 | m27c8 | g5 | m27e0 | g6 | m28f0 | m28f4 | g7 | m295c | m2960 | g8 | m29a4 | m29a8 | g9 | m2a04 | g10 | g11 | m2a9c | g12 | g13 | g14 | m2b30 | g15 | m2b38 | m2b3c | g16 | g17 | m2fc4 | m2fe8 | g18 | m3098 | g19 | m30b0 | m30b4 | m30b8 | m30bc | m30c0 | m30c4 | g20 | g21 | m31f4 | m3274 | g22 | m32ec | m3364
deriving DecidableEq,Repr
def packed : Nat:=(0x80808080808080808080808080808080808080808080808080808082c00080808080808080808080808080808080808080808080808080808082c00080808080808080808080808080808080808080808080808080808080808082b<<<17384)+(0x808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808082a29282726252423222222222200212121212121212121212121212121212121212121212121212121212121212121212121212121212121212008080808080808081f<<<16264)+(0x1e1d1c1b1a19181818181818181818181818181818181818181818181818181818181818181818181716001010101010101010101010101010101010101010101010101010101010101010101010151400131313131313131313131313131313131313131313131211101010101010101010101010101010100f<<<12992)+(0xe0d0c0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0a09090909090008080808080808080808080808080808080808080808080808080808080808080808080808080807<<<11856)+(0x6050505040302010101<<<11216)
def standard : Nat→ Tag
| 0 => .g0
| 1 => .g1
| 2 => .m25f4
| 3 => .m25f8
| 4 => .m25fc
| 5 => .g2
| 6 => .g3
| 7 => .m2728
| 8 => .g4
| 9 => .g5
| 10 => .m27e0
| 11 => .g6
| 12 => .m28f0
| 13 => .m28f4
| 14 => .g7
| 15 => .m2960
| 16 => .g8
| 17 => .m29a4
| 18 => .m29a8
| 19 => .g9
| 20 => .g10
| 21 => .g11
| 22 => .g12
| 23 => .g13
| 24 => .g14
| 25 => .m2b30
| 26 => .g15
| 27 => .m2b38
| 28 => .m2b3c
| 29 => .g16
| 30 => .g17
| 31 => .m2fc4
| 32 => .m2fe8
| 33 => .g18
| 34 => .g19
| 35 => .m30b0
| 36 => .m30b4
| 37 => .m30b8
| 38 => .m30bc
| 39 => .m30c0
| 40 => .m30c4
| 41 => .g20
| 42 => .g21
| 43 => .m31f4
| 44 => .g22
| _ => .g0
def mark (pc : Word) : Tag :=
 if pc=0x25e4 then .m25e4 else
 if pc=0x27c8 then .m27c8 else
 if pc=0x295c then .m295c else
 if pc=0x2a04 then .m2a04 else
 if pc=0x2a9c then .m2a9c else
 if pc=0x3098 then .m3098 else
 if pc=0x3274 then .m3274 else
 if pc=0x32ec then .m32ec else
 if pc=0x3364 then .m3364 else
 standard ((packed >>> (8*((pc.toNat-4096)/4))) % 256)
def source : Tag→ Option Word
| .m25e4=>some 0x25e4
| .m27c8=>some 0x27c8
| .m295c=>some 0x295c
| .m2a04=>some 0x2a04
| .m2a9c=>some 0x2a9c
| .m3098=>some 0x3098
| .m3274=>some 0x3274
| .m32ec=>some 0x32ec
| .m3364=>some 0x3364
| _=>none
theorem standard_other (n : Nat) : source (standard n)=none:=by
 unfold standard
 split <;> rfl
theorem orig (pc : Word) : (source (mark pc)).getD pc=pc:=by
 unfold mark
 split_ifs <;> first | subst pc; rfl | rw [standard_other]; rfl
def rule : Tag→ Rule Tag
| .g0 => .pass [] [.g0,.m25e4,.m2728,.m295c,.m2fc4,.m31f4]
| .m25e4 => .pass [] [.g1]
| .g1 => .pass [.x15] [.g1,.m25f4]
| .m25f4 => .alu .x15 .add (.reg .x15) (.imm 0xffffffffffffffff) .m25f8
| .m25f8 => .alu .x15 .sll (.reg .x15) (.imm 32) .m25fc
| .m25fc => .alu .x15 .srl (.reg .x15) (.imm 32) .g2
| .g2 => .pass [.x15] [.g2,.g3]
| .g3 => .pass [] [.g0]
| .m2728 => .alu .x31 .add (.reg .x0) (.imm 1) .g4
| .g4 => .pass [.x31] [.g0,.g4,.m27c8,.m2fe8,.m3274,.m32ec,.m3364]
| .m27c8 => .pass [.x31] [.g5]
| .g5 => .pass [.x11,.x31] [.g5,.m27e0]
| .m27e0 => .alu .x10 (.w .add) (.reg .x11) (.imm 1) .g6
| .g6 => .pass [.x10,.x31] [.g0,.g6,.m28f0]
| .m28f0 => .alu .x17 .add (.reg .x0) (.imm 0) .m28f4
| .m28f4 => .alu .x15 .add (.reg .x10) (.imm 0) .g7
| .g7 => .pass [] [.g0]
| .m295c => .pass [] [.m2960]
| .m2960 => .alu .x17 .srl (.reg .x24) (.imm 1) .g8
| .g8 => .pass [.x17,.x24] [.g0,.g8,.m29a4,.m2a9c]
| .m29a4 => .alu .x11 (.w .add) (.reg .x24) (.imm 1) .m29a8
| .m29a8 => .alu .x18 (.w .srl) (.reg .x11) (.imm 1) .g9
| .g9 => .pass [.x17,.x18,.x24] [.g8,.g9,.m2a04]
| .m2a04 => .pass [.x17,.x18,.x24] [.g10]
| .g10 => .pass [.x17,.x18,.x24,.x28] [.g11]
| .g11 => .pass [.x17,.x24] [.g8]
| .m2a9c => .pass [.x17,.x24] [.g12]
| .g12 => .pass [.x1,.x17,.x24] [.g13]
| .g13 => .pass [.x24] [.g14]
| .g14 => .pass [.x24] [.g0,.g14,.m2b30]
| .m2b30 => .alu .x10 (.w .add) (.reg .x24) (.imm 0xfffffffffffffff9) .g15
| .g15 => .pass [.x10,.x24] [.m2b38]
| .m2b38 => .alu .x12 .sll (.reg .x10) (.imm 32) .m2b3c
| .m2b3c => .alu .x6 .srl (.reg .x12) (.imm 32) .g16
| .g16 => .pass [.x6,.x24] [.g17]
| .g17 => .pass [] [.g0]
| .m2fc4 => .alu .x31 .add (.reg .x0) (.imm 1) .g4
| .m2fe8 => .alu .x6 .sltu (.reg .x11) (.reg .x12) .g18
| .g18 => .pass [.x6,.x31] [.g18,.m3098]
| .m3098 => .pass [.x6,.x31] [.g19]
| .g19 => .pass [.x6,.x10,.x31] [.g19,.g4,.m30b0]
| .m30b0 => .alu .x15 .add (.reg .x0) (.imm 2) .m30b4
| .m30b4 => .alu .x6 .sub (.reg .x15) (.reg .x6) .m30b8
| .m30b8 => .alu .x10 .sll (.reg .x10) (.imm 32) .m30bc
| .m30bc => .alu .x10 .srl (.reg .x10) (.imm 32) .m30c0
| .m30c0 => .alu .x9 .xor (.reg .x6) (.imm 0xffffffffffffffff) .m30c4
| .m30c4 => .alu .x9 .add (.reg .x9) (.reg .x10) .g20
| .g20 => .pass [.x9,.x31] [.g21]
| .g21 => .pass [.x31] [.g4]
| .m31f4 => .alu .x31 .add (.reg .x0) (.imm 1) .g4
| .m3274 => .pass [.x31] [.g22]
| .g22 => .pass [.x31] [.g4]
| .m32ec => .pass [.x31] [.g22]
| .m3364 => .pass [.x31] [.g0,.g4]
def plan : Plan Tag:=⟨mark,rule⟩
def move (q : Tag) (l : Nat) (s : MachineState) :=
 if q = .m3364 then (s.getReg .x28).toNat else l
theorem motion (l : Nat) (s : MachineState) : move (mark s.pc) l s=follow l s:=by
 unfold move follow
 by_cases h : s.pc=0x3364
 · rw [h]; rfl
 have hn : mark s.pc ≠ .m3364:=by
   intro bad
   have e:=orig s.pc
   rw [bad] at e
   exact h e.symm
 rw [if_neg h,if_neg hn]
end A156.Clock.Local.Flow
end
section
namespace A156.Clock.Local.Flow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Clock.Ratio A156.DirectMeter
structure Observed (s : MachineState) (l : Nat) : Prop where
 m25e4 : s.pc=0x25e4→ (∃ j : Fin 3,LoadKind.read s (s.getReg .x2 + 220) .w=word (4+j.val))
 m27c8 : s.pc=0x27c8→ LoadKind.read s (s.getReg .x22 + 8) .w=word (Data.cost l)
 m295c : s.pc=0x295c→ LoadKind.read s (s.getReg .x30 + 4) .wu=word (digits l)
 m2a04 : s.pc=0x2a04→ LoadKind.read s (s.getReg .x30 + 0) .wu=word (width l)
 m2a9c : s.pc=0x2a9c→ LoadKind.read s (s.getReg .x30 + 0) .wu=word (width l)
 m3098 : s.pc=0x3098→ LoadKind.read s (s.getReg .x10 + 20) .w=word (height l)
 m3274 : s.pc=0x3274→ LoadKind.read s (s.getReg .x2 + 56) .d=word (l+1)
 m32ec : s.pc=0x32ec→ LoadKind.read s (s.getReg .x2 + 56) .d=word (l+1)
def Stable (h : Hash) (im : Image) (start : MachineState) : Prop :=
 ∀ s l,Reach h im start s l→ Observed s l
def hold (q : Tag) (l : Nat) (s : MachineState) : Prop :=
 match q with
 | .g0=>True
 | .m25e4=>True
 | .g1=>(∃ j : Fin 3,s.getReg .x15=word (4+j.val))
 | .m25f4=>(∃ j : Fin 3,s.getReg .x15=word (4+j.val))
 | .m25f8=>(∃ j : Fin 3,s.getReg .x15=word (3+j.val))
 | .m25fc=>(∃ j : Fin 3,s.getReg .x15=word ((3+j.val)*2^32))
 | .g2=>(∃ j : Fin 3,s.getReg .x15=word (3+j.val))
 | .g3=>(∃ j : Fin 3,s.getReg .x15=word (3+j.val))
 | .m2728=>True
 | .g4=>s.getReg .x31=word (1)
 | .m27c8=>s.getReg .x31=word (1)
 | .g5=>s.getReg .x11=word (Data.cost l) ∧
   s.getReg .x31=word (1)
 | .m27e0=>s.getReg .x11=word (Data.cost l) ∧
   s.getReg .x31=word (1)
 | .g6=>s.getReg .x10=word (Data.cost l + 1) ∧
   s.getReg .x31=word (1)
 | .m28f0=>s.getReg .x10=word (Data.cost l + 1) ∧
   s.getReg .x31=word (1)
 | .m28f4=>s.getReg .x10=word (Data.cost l + 1) ∧
   s.getReg .x17=word (0) ∧
   s.getReg .x31=word (1)
 | .g7=>s.getReg .x15=word (Data.cost l + 1) ∧
   s.getReg .x17=word (0) ∧
   s.getReg .x31=word (1)
 | .m295c=>True
 | .m2960=>s.getReg .x24=word (digits l)
 | .g8=>s.getReg .x17=word (right l) ∧
   s.getReg .x24=word (digits l)
 | .m29a4=>s.getReg .x17=word (right l) ∧
   s.getReg .x24=word (digits l)
 | .m29a8=>s.getReg .x11=word (digits l + 1) ∧
   s.getReg .x17=word (right l) ∧
   s.getReg .x24=word (digits l)
 | .g9=>s.getReg .x17=word (right l) ∧
   s.getReg .x18=word (11) ∧
   s.getReg .x24=word (digits l)
 | .m2a04=>s.getReg .x17=word (right l) ∧
   s.getReg .x18=word (11) ∧
   s.getReg .x24=word (digits l)
 | .g10=>s.getReg .x17=word (right l) ∧
   s.getReg .x18=word (11) ∧
   s.getReg .x24=word (digits l) ∧
   s.getReg .x28=word (width l)
 | .g11=>s.getReg .x17=word (right l) ∧
   s.getReg .x18=word (11) ∧
   s.getReg .x24=word (digits l) ∧
   s.getReg .x28=word (width l)
 | .m2a9c=>s.getReg .x17=word (right l) ∧
   s.getReg .x24=word (digits l)
 | .g12=>s.getReg .x1=word (width l) ∧
   s.getReg .x17=word (right l) ∧
   s.getReg .x24=word (digits l)
 | .g13=>s.getReg .x1=word (width l) ∧
   s.getReg .x17=word (right l) ∧
   s.getReg .x24=word (digits l)
 | .g14=>s.getReg .x24=word (digits l)
 | .m2b30=>s.getReg .x24=word (digits l)
 | .g15=>s.getReg .x10=word (basic l) ∧
   s.getReg .x24=word (digits l)
 | .m2b38=>s.getReg .x10=word (basic l) ∧
   s.getReg .x24=word (digits l)
 | .m2b3c=>s.getReg .x12=word (basic l * 2^32) ∧
   s.getReg .x24=word (digits l)
 | .g16=>s.getReg .x6=word (basic l) ∧
   s.getReg .x24=word (digits l)
 | .g17=>s.getReg .x6=word (basic l) ∧
   s.getReg .x24=word (digits l)
 | .m2fc4=>True
 | .m2fe8=>s.getReg .x31=word (1)
 | .g18=>(∃ j : Fin 2,s.getReg .x6=word (j.val)) ∧
   s.getReg .x31=word (1)
 | .m3098=>(∃ j : Fin 2,s.getReg .x6=word (j.val)) ∧
   s.getReg .x31=word (1)
 | .g19=>(∃ j : Fin 2,s.getReg .x6=word (j.val)) ∧
   s.getReg .x10=word (height l) ∧
   s.getReg .x31=word (1)
 | .m30b0=>(∃ j : Fin 2,s.getReg .x6=word (j.val)) ∧
   s.getReg .x10=word (height l) ∧
   s.getReg .x31=word (1)
 | .m30b4=>(∃ j : Fin 2,s.getReg .x6=word (j.val)) ∧
   s.getReg .x10=word (height l) ∧
   s.getReg .x15=word (2) ∧
   s.getReg .x31=word (1)
 | .m30b8=>(∃ j : Fin 2,s.getReg .x6=word (2-j.val)) ∧
   s.getReg .x10=word (height l) ∧
   s.getReg .x31=word (1)
 | .m30bc=>(∃ j : Fin 2,s.getReg .x6=word (2-j.val)) ∧
   s.getReg .x10=word (height l * 2^32) ∧
   s.getReg .x31=word (1)
 | .m30c0=>(∃ j : Fin 2,s.getReg .x6=word (2-j.val)) ∧
   s.getReg .x10=word (height l) ∧
   s.getReg .x31=word (1)
 | .m30c4=>(∃ j : Fin 2,s.getReg .x9=word (2^64-3+j.val)) ∧
   s.getReg .x10=word (height l) ∧
   s.getReg .x31=word (1)
 | .g20=>(∃ j : Fin 2,s.getReg .x9=word (height l - 3 + j.val)) ∧
   s.getReg .x31=word (1)
 | .g21=>(∃ j : Fin 2,s.getReg .x9=word (height l - 3 + j.val)) ∧
   s.getReg .x31=word (1)
 | .m31f4=>True
 | .m3274=>s.getReg .x31=word (1)
 | .g22=>s.getReg .x28=word (l+1) ∧
   s.getReg .x31=word (1)
 | .m32ec=>s.getReg .x31=word (1)
 | .m3364=>s.getReg .x31=word (1)
def read (q : Tag) (l : Nat) (s : MachineState) : Prop :=
 match q with
 | .m25e4=>(∃ j : Fin 3,s.getReg .x15=word (4+j.val))
 | .m27c8=>s.getReg .x11=word (Data.cost l)
 | .m295c=>s.getReg .x24=word (digits l)
 | .m2a04=>s.getReg .x28=word (width l)
 | .m2a9c=>s.getReg .x1=word (width l)
 | .m3098=>s.getReg .x10=word (height l)
 | .m3274=>s.getReg .x28=word (l+1)
 | .m32ec=>s.getReg .x28=word (l+1)
 | _=>True
def Edge (q : Tag) : Prop :=
 ∀ {l : Nat} {s t : MachineState} {r : Tag},hold q l s→ read q l t→
   (rule q).holds s t r→ hold r (move q l s) t
end A156.Clock.Local.Flow
end
section
namespace A156.Clock.Local.Flow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Clock.Ratio A156.DirectMeter
theorem calc25f4 (s : MachineState)
  (h15 : (∃ j : Fin 3,s.getReg .x15=word (4+j.val))) :
  (∃ j : Fin 3,BinOp.eval .add (s.getReg .x15) 0xffffffffffffffff=word (3+j.val)):=by
 obtain ⟨j,h15⟩:=h15
 refine ⟨j,?_⟩
 rw [h15]
 clear h15
 revert j
 decide +kernel
theorem calc25f8 (s : MachineState)
  (h15 : (∃ j : Fin 3,s.getReg .x15=word (3+j.val))) :
  (∃ j : Fin 3,BinOp.eval .sll (s.getReg .x15) 32=word ((3+j.val)*2^32)):=by
 obtain ⟨j,h15⟩:=h15
 refine ⟨j,?_⟩
 rw [h15]
 clear h15
 revert j
 decide +kernel
theorem calc25fc (s : MachineState)
  (h15 : (∃ j : Fin 3,s.getReg .x15=word ((3+j.val)*2^32))) :
  (∃ j : Fin 3,BinOp.eval .srl (s.getReg .x15) 32=word (3+j.val)):=by
 obtain ⟨j,h15⟩:=h15
 refine ⟨j,?_⟩
 rw [h15]
 clear h15
 revert j
 decide +kernel
theorem calc2728 :
  BinOp.eval .add 0 1=word (1):=by
 decide +kernel
theorem calc27e0 (l : Nat) (s : MachineState)
  (h11 : s.getReg .x11=word (Data.cost l)) :
  BinOp.eval (.w .add) (s.getReg .x11) 1=word (Data.cost l + 1):=by
 rw [h11]
 unfold Data.cost
 split_ifs <;> decide +kernel
theorem calc28f0 :
  BinOp.eval .add 0 0=word (0):=by
 decide +kernel
theorem calc28f4 (l : Nat) (s : MachineState)
  (h10 : s.getReg .x10=word (Data.cost l + 1)) :
  BinOp.eval .add (s.getReg .x10) 0=word (Data.cost l + 1):=by
 rw [h10]
 unfold Data.cost
 split_ifs <;> decide +kernel
theorem calc2960 (l : Nat) (s : MachineState)
  (h24 : s.getReg .x24=word (digits l)) :
  BinOp.eval .srl (s.getReg .x24) 1=word (right l):=by
 rw [h24]
 unfold right digits
 split_ifs <;> decide +kernel
theorem calc29a4 (l : Nat) (s : MachineState)
  (h24 : s.getReg .x24=word (digits l)) :
  BinOp.eval (.w .add) (s.getReg .x24) 1=word (digits l + 1):=by
 rw [h24]
 unfold digits
 split_ifs <;> decide +kernel
theorem calc29a8 (l : Nat) (s : MachineState)
  (h11 : s.getReg .x11=word (digits l + 1)) :
  BinOp.eval (.w .srl) (s.getReg .x11) 1=word (11):=by
 rw [h11]
 unfold digits
 split_ifs <;> decide +kernel
theorem calc2b30 (l : Nat) (s : MachineState)
  (h24 : s.getReg .x24=word (digits l)) :
  BinOp.eval (.w .add) (s.getReg .x24) 0xfffffffffffffff9=word (basic l):=by
 rw [h24]
 unfold basic digits
 split_ifs <;> decide +kernel
theorem calc2b38 (l : Nat) (s : MachineState)
  (h10 : s.getReg .x10=word (basic l)) :
  BinOp.eval .sll (s.getReg .x10) 32=word (basic l * 2^32):=by
 rw [h10]
 unfold basic digits
 split_ifs <;> decide +kernel
theorem calc2b3c (l : Nat) (s : MachineState)
  (h12 : s.getReg .x12=word (basic l * 2^32)) :
  BinOp.eval .srl (s.getReg .x12) 32=word (basic l):=by
 rw [h12]
 unfold basic digits
 split_ifs <;> decide +kernel
theorem calc2fc4 :
  BinOp.eval .add 0 1=word (1):=by
 decide +kernel
theorem calc2fe8 (s : MachineState) :
   (∃ j : Fin 2,BinOp.eval .sltu (s.getReg .x11) (s.getReg .x12)=word (j.val)):=by
 rw [BinOp.eval]
 split
 · exact ⟨1,rfl⟩
 exact ⟨0,rfl⟩
theorem calc30b0 :
  BinOp.eval .add 0 2=word (2):=by
 decide +kernel
theorem calc30b4 (s : MachineState)
  (h15 : s.getReg .x15=word (2)) (h6 : (∃ j : Fin 2,s.getReg .x6=word (j.val))) :
  (∃ j : Fin 2,BinOp.eval .sub (s.getReg .x15) (s.getReg .x6)=word (2-j.val)):=by
 obtain ⟨j,h6⟩:=h6
 refine ⟨j,?_⟩
 rw [h15,h6]
 clear h15 h6
 revert j
 decide +kernel
theorem calc30b8 (l : Nat) (s : MachineState)
  (h10 : s.getReg .x10=word (height l)) :
  BinOp.eval .sll (s.getReg .x10) 32=word (height l * 2^32):=by
 rw [h10]
 unfold height
 split_ifs <;> decide +kernel
theorem calc30bc (l : Nat) (s : MachineState)
  (h10 : s.getReg .x10=word (height l * 2^32)) :
  BinOp.eval .srl (s.getReg .x10) 32=word (height l):=by
 rw [h10]
 unfold height
 split_ifs <;> decide +kernel
theorem calc30c0 (s : MachineState)
  (h6 : (∃ j : Fin 2,s.getReg .x6=word (2-j.val))) :
  (∃ j : Fin 2,BinOp.eval .xor (s.getReg .x6) 0xffffffffffffffff=word (2^64-3+j.val)):=by
 obtain ⟨j,h6⟩:=h6
 refine ⟨j,?_⟩
 rw [h6]
 clear h6
 revert j
 decide +kernel
theorem calc30c4 (l : Nat) (s : MachineState)
  (h9 : (∃ j : Fin 2,s.getReg .x9=word (2^64-3+j.val))) (h10 : s.getReg .x10=word (height l)) :
  (∃ j : Fin 2,BinOp.eval .add (s.getReg .x9) (s.getReg .x10)=word (height l - 3 + j.val)):=by
 obtain ⟨j,h9⟩:=h9
 refine ⟨j,?_⟩
 rw [h9,h10]
 clear h9 h10
 revert j
 unfold height
 split_ifs <;> decide +kernel
theorem calc31f4 :
  BinOp.eval .add 0 1=word (1):=by
 decide +kernel
end A156.Clock.Local.Flow
end
section
namespace A156.Clock.Local.Flow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Clock.Ratio A156.DirectMeter
theorem edge_g0 : Edge .g0:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl|rfl|rfl|rfl|rfl|rfl
 · rw [hold]
   trivial
 · rw [hold]
   trivial
 · rw [hold]
   trivial
 · rw [hold]
   trivial
 · rw [hold]
   trivial
 · rw [hold]
   trivial
theorem edge_m25e4 : Edge .m25e4:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 rw [read] at fresh
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl
 · rw [hold]
   exact fresh
theorem edge_g1 : Edge .g1:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl|rfl
 · rw [hold]
   rw [kept .x15 (by decide)]
   exact h
 · rw [hold]
   rw [kept .x15 (by decide)]
   exact h
theorem edge_m25f4 : Edge .m25f4:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 rcases dest with rfl
 · rw [hold]
   rw [kept .x15]
   exact calc25f4 s h
theorem edge_m25f8 : Edge .m25f8:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 rcases dest with rfl
 · rw [hold]
   rw [kept .x15]
   exact calc25f8 s h
theorem edge_m25fc : Edge .m25fc:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 rcases dest with rfl
 · rw [hold]
   rw [kept .x15]
   exact calc25fc s h
theorem edge_g2 : Edge .g2:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl|rfl
 · rw [hold]
   rw [kept .x15 (by decide)]
   exact h
 · rw [hold]
   rw [kept .x15 (by decide)]
   exact h
theorem edge_g3 : Edge .g3:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl
 · rw [hold]
   trivial
theorem edge_m2728 : Edge .m2728:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 rcases dest with rfl
 · rw [hold]
   rw [kept .x31]
   exact calc2728
theorem edge_g4 : Edge .g4:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · rw [hold]
   trivial
 · rw [hold]
   rw [kept .x31 (by decide)]
   exact h
 · rw [hold]
   rw [kept .x31 (by decide)]
   exact h
 · rw [hold]
   rw [kept .x31 (by decide)]
   exact h
 · rw [hold]
   rw [kept .x31 (by decide)]
   exact h
 · rw [hold]
   rw [kept .x31 (by decide)]
   exact h
 · rw [hold]
   rw [kept .x31 (by decide)]
   exact h
theorem edge_m27c8 : Edge .m27c8:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 rw [read] at fresh
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl
 · rw [hold]
   refine ⟨?_ ,?_ ⟩
   · exact fresh
   · rw [kept .x31 (by decide)]
     exact h
theorem edge_g5 : Edge .g5:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl|rfl
 · rw [hold]
   refine ⟨?_ ,?_ ⟩
   · rw [kept .x11 (by decide)]
     exact h.1
   · rw [kept .x31 (by decide)]
     exact h.2
 · rw [hold]
   refine ⟨?_ ,?_ ⟩
   · rw [kept .x11 (by decide)]
     exact h.1
   · rw [kept .x31 (by decide)]
     exact h.2
theorem edge_m27e0 : Edge .m27e0:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 rcases dest with rfl
 · rw [hold]
   refine ⟨?_ ,?_ ⟩
   · rw [kept .x10]
     exact calc27e0 l s h.1
   · rw [kept .x31]
     exact h.2
theorem edge_g6 : Edge .g6:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl|rfl|rfl
 · rw [hold]
   trivial
 · rw [hold]
   refine ⟨?_ ,?_ ⟩
   · rw [kept .x10 (by decide)]
     exact h.1
   · rw [kept .x31 (by decide)]
     exact h.2
 · rw [hold]
   refine ⟨?_ ,?_ ⟩
   · rw [kept .x10 (by decide)]
     exact h.1
   · rw [kept .x31 (by decide)]
     exact h.2
theorem edge_m28f0 : Edge .m28f0:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 rcases dest with rfl
 · rw [hold]
   refine ⟨?_ ,?_ ,?_ ⟩
   · rw [kept .x10]
     exact h.1
   · rw [kept .x17]
     exact calc28f0
   · rw [kept .x31]
     exact h.2
theorem edge_m28f4 : Edge .m28f4:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 rcases dest with rfl
 · rw [hold]
   refine ⟨?_ ,?_ ,?_ ⟩
   · rw [kept .x15]
     exact calc28f4 l s h.1
   · rw [kept .x17]
     exact h.2.1
   · rw [kept .x31]
     exact h.2.2
theorem edge_g7 : Edge .g7:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl
 · rw [hold]
   trivial
theorem edge_m295c : Edge .m295c:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 rw [read] at fresh
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl
 · rw [hold]
   exact fresh
theorem edge_m2960 : Edge .m2960:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 rcases dest with rfl
 · rw [hold]
   refine ⟨?_ ,?_ ⟩
   · rw [kept .x17]
     exact calc2960 l s h
   · rw [kept .x24]
     exact h
theorem edge_g8 : Edge .g8:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl|rfl|rfl|rfl
 · rw [hold]
   trivial
 · rw [hold]
   refine ⟨?_ ,?_ ⟩
   · rw [kept .x17 (by decide)]
     exact h.1
   · rw [kept .x24 (by decide)]
     exact h.2
 · rw [hold]
   refine ⟨?_ ,?_ ⟩
   · rw [kept .x17 (by decide)]
     exact h.1
   · rw [kept .x24 (by decide)]
     exact h.2
 · rw [hold]
   refine ⟨?_ ,?_ ⟩
   · rw [kept .x17 (by decide)]
     exact h.1
   · rw [kept .x24 (by decide)]
     exact h.2
theorem edge_m29a4 : Edge .m29a4:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 rcases dest with rfl
 · rw [hold]
   refine ⟨?_ ,?_ ,?_ ⟩
   · rw [kept .x11]
     exact calc29a4 l s h.2
   · rw [kept .x17]
     exact h.1
   · rw [kept .x24]
     exact h.2
theorem edge_m29a8 : Edge .m29a8:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 rcases dest with rfl
 · rw [hold]
   refine ⟨?_ ,?_ ,?_ ⟩
   · rw [kept .x17]
     exact h.2.1
   · rw [kept .x18]
     exact calc29a8 l s h.1
   · rw [kept .x24]
     exact h.2.2
theorem edge_g9 : Edge .g9:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl|rfl|rfl
 · rw [hold]
   refine ⟨?_ ,?_ ⟩
   · rw [kept .x17 (by decide)]
     exact h.1
   · rw [kept .x24 (by decide)]
     exact h.2.2
 · rw [hold]
   refine ⟨?_ ,?_ ,?_ ⟩
   · rw [kept .x17 (by decide)]
     exact h.1
   · rw [kept .x18 (by decide)]
     exact h.2.1
   · rw [kept .x24 (by decide)]
     exact h.2.2
 · rw [hold]
   refine ⟨?_ ,?_ ,?_ ⟩
   · rw [kept .x17 (by decide)]
     exact h.1
   · rw [kept .x18 (by decide)]
     exact h.2.1
   · rw [kept .x24 (by decide)]
     exact h.2.2
theorem edge_m2a04 : Edge .m2a04:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 rw [read] at fresh
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl
 · rw [hold]
   refine ⟨?_ ,?_ ,?_ ,?_ ⟩
   · rw [kept .x17 (by decide)]
     exact h.1
   · rw [kept .x18 (by decide)]
     exact h.2.1
   · rw [kept .x24 (by decide)]
     exact h.2.2
   · exact fresh
theorem edge_g10 : Edge .g10:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl
 · rw [hold]
   refine ⟨?_ ,?_ ,?_ ,?_ ⟩
   · rw [kept .x17 (by decide)]
     exact h.1
   · rw [kept .x18 (by decide)]
     exact h.2.1
   · rw [kept .x24 (by decide)]
     exact h.2.2.1
   · rw [kept .x28 (by decide)]
     exact h.2.2.2
theorem edge_g11 : Edge .g11:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl
 · rw [hold]
   refine ⟨?_ ,?_ ⟩
   · rw [kept .x17 (by decide)]
     exact h.1
   · rw [kept .x24 (by decide)]
     exact h.2.2.1
theorem edge_m2a9c : Edge .m2a9c:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 rw [read] at fresh
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl
 · rw [hold]
   refine ⟨?_ ,?_ ,?_ ⟩
   · exact fresh
   · rw [kept .x17 (by decide)]
     exact h.1
   · rw [kept .x24 (by decide)]
     exact h.2
theorem edge_g12 : Edge .g12:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl
 · rw [hold]
   refine ⟨?_ ,?_ ,?_ ⟩
   · rw [kept .x1 (by decide)]
     exact h.1
   · rw [kept .x17 (by decide)]
     exact h.2.1
   · rw [kept .x24 (by decide)]
     exact h.2.2
theorem edge_g13 : Edge .g13:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl
 · rw [hold]
   rw [kept .x24 (by decide)]
   exact h.2.2
theorem edge_g14 : Edge .g14:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl|rfl|rfl
 · rw [hold]
   trivial
 · rw [hold]
   rw [kept .x24 (by decide)]
   exact h
 · rw [hold]
   rw [kept .x24 (by decide)]
   exact h
theorem edge_m2b30 : Edge .m2b30:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 rcases dest with rfl
 · rw [hold]
   refine ⟨?_ ,?_ ⟩
   · rw [kept .x10]
     exact calc2b30 l s h
   · rw [kept .x24]
     exact h
theorem edge_g15 : Edge .g15:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl
 · rw [hold]
   refine ⟨?_ ,?_ ⟩
   · rw [kept .x10 (by decide)]
     exact h.1
   · rw [kept .x24 (by decide)]
     exact h.2
theorem edge_m2b38 : Edge .m2b38:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 rcases dest with rfl
 · rw [hold]
   refine ⟨?_ ,?_ ⟩
   · rw [kept .x12]
     exact calc2b38 l s h.1
   · rw [kept .x24]
     exact h.2
theorem edge_m2b3c : Edge .m2b3c:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 rcases dest with rfl
 · rw [hold]
   refine ⟨?_ ,?_ ⟩
   · rw [kept .x6]
     exact calc2b3c l s h.1
   · rw [kept .x24]
     exact h.2
theorem edge_g16 : Edge .g16:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl
 · rw [hold]
   refine ⟨?_ ,?_ ⟩
   · rw [kept .x6 (by decide)]
     exact h.1
   · rw [kept .x24 (by decide)]
     exact h.2
theorem edge_g17 : Edge .g17:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl
 · rw [hold]
   trivial
theorem edge_m2fc4 : Edge .m2fc4:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 rcases dest with rfl
 · rw [hold]
   rw [kept .x31]
   exact calc2fc4
theorem edge_m2fe8 : Edge .m2fe8:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 rcases dest with rfl
 · rw [hold]
   refine ⟨?_ ,?_ ⟩
   · rw [kept .x6]
     exact calc2fe8 s
   · rw [kept .x31]
     exact h
theorem edge_g18 : Edge .g18:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl|rfl
 · rw [hold]
   refine ⟨?_ ,?_ ⟩
   · rw [kept .x6 (by decide)]
     exact h.1
   · rw [kept .x31 (by decide)]
     exact h.2
 · rw [hold]
   refine ⟨?_ ,?_ ⟩
   · rw [kept .x6 (by decide)]
     exact h.1
   · rw [kept .x31 (by decide)]
     exact h.2
theorem edge_m3098 : Edge .m3098:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 rw [read] at fresh
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl
 · rw [hold]
   refine ⟨?_ ,?_ ,?_ ⟩
   · rw [kept .x6 (by decide)]
     exact h.1
   · exact fresh
   · rw [kept .x31 (by decide)]
     exact h.2
theorem edge_g19 : Edge .g19:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl|rfl|rfl
 · rw [hold]
   refine ⟨?_ ,?_ ,?_ ⟩
   · rw [kept .x6 (by decide)]
     exact h.1
   · rw [kept .x10 (by decide)]
     exact h.2.1
   · rw [kept .x31 (by decide)]
     exact h.2.2
 · rw [hold]
   rw [kept .x31 (by decide)]
   exact h.2.2
 · rw [hold]
   refine ⟨?_ ,?_ ,?_ ⟩
   · rw [kept .x6 (by decide)]
     exact h.1
   · rw [kept .x10 (by decide)]
     exact h.2.1
   · rw [kept .x31 (by decide)]
     exact h.2.2
theorem edge_m30b0 : Edge .m30b0:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 rcases dest with rfl
 · rw [hold]
   refine ⟨?_ ,?_ ,?_ ,?_ ⟩
   · rw [kept .x6]
     exact h.1
   · rw [kept .x10]
     exact h.2.1
   · rw [kept .x15]
     exact calc30b0
   · rw [kept .x31]
     exact h.2.2
theorem edge_m30b4 : Edge .m30b4:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 rcases dest with rfl
 · rw [hold]
   refine ⟨?_ ,?_ ,?_ ⟩
   · rw [kept .x6]
     exact calc30b4 s h.2.2.1 h.1
   · rw [kept .x10]
     exact h.2.1
   · rw [kept .x31]
     exact h.2.2.2
theorem edge_m30b8 : Edge .m30b8:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 rcases dest with rfl
 · rw [hold]
   refine ⟨?_ ,?_ ,?_ ⟩
   · rw [kept .x6]
     exact h.1
   · rw [kept .x10]
     exact calc30b8 l s h.2.1
   · rw [kept .x31]
     exact h.2.2
theorem edge_m30bc : Edge .m30bc:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 rcases dest with rfl
 · rw [hold]
   refine ⟨?_ ,?_ ,?_ ⟩
   · rw [kept .x6]
     exact h.1
   · rw [kept .x10]
     exact calc30bc l s h.2.1
   · rw [kept .x31]
     exact h.2.2
theorem edge_m30c0 : Edge .m30c0:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 rcases dest with rfl
 · rw [hold]
   refine ⟨?_ ,?_ ,?_ ⟩
   · rw [kept .x9]
     exact calc30c0 s h.1
   · rw [kept .x10]
     exact h.2.1
   · rw [kept .x31]
     exact h.2.2
theorem edge_m30c4 : Edge .m30c4:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 rcases dest with rfl
 · rw [hold]
   refine ⟨?_ ,?_ ⟩
   · rw [kept .x9]
     exact calc30c4 l s h.1 h.2.1
   · rw [kept .x31]
     exact h.2.2
theorem edge_g20 : Edge .g20:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl
 · rw [hold]
   refine ⟨?_ ,?_ ⟩
   · rw [kept .x9 (by decide)]
     exact h.1
   · rw [kept .x31 (by decide)]
     exact h.2
theorem edge_g21 : Edge .g21:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl
 · rw [hold]
   rw [kept .x31 (by decide)]
   exact h.2
theorem edge_m31f4 : Edge .m31f4:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 rcases dest with rfl
 · rw [hold]
   rw [kept .x31]
   exact calc31f4
theorem edge_m3274 : Edge .m3274:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 rw [read] at fresh
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl
 · rw [hold]
   refine ⟨?_ ,?_ ⟩
   · exact fresh
   · rw [kept .x31 (by decide)]
     exact h
theorem edge_g22 : Edge .g22:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl
 · rw [hold]
   rw [kept .x31 (by decide)]
   exact h.2
theorem edge_m32ec : Edge .m32ec:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 rw [read] at fresh
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl
 · rw [hold]
   refine ⟨?_ ,?_ ⟩
   · exact fresh
   · rw [kept .x31 (by decide)]
     exact h
theorem edge_m3364 : Edge .m3364:=by
 intro l s t next h fresh eff
 rw [hold] at h
 rw [rule,Rule.holds] at eff
 obtain ⟨dest,kept⟩:=eff
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl|rfl
 · rw [hold]
   trivial
 · rw [hold]
   rw [kept .x31 (by decide)]
   exact h
theorem step (q : Tag) : Edge q:=by
 cases q
 · exact edge_g0
 · exact edge_m25e4
 · exact edge_g1
 · exact edge_m25f4
 · exact edge_m25f8
 · exact edge_m25fc
 · exact edge_g2
 · exact edge_g3
 · exact edge_m2728
 · exact edge_g4
 · exact edge_m27c8
 · exact edge_g5
 · exact edge_m27e0
 · exact edge_g6
 · exact edge_m28f0
 · exact edge_m28f4
 · exact edge_g7
 · exact edge_m295c
 · exact edge_m2960
 · exact edge_g8
 · exact edge_m29a4
 · exact edge_m29a8
 · exact edge_g9
 · exact edge_m2a04
 · exact edge_g10
 · exact edge_g11
 · exact edge_m2a9c
 · exact edge_g12
 · exact edge_g13
 · exact edge_g14
 · exact edge_m2b30
 · exact edge_g15
 · exact edge_m2b38
 · exact edge_m2b3c
 · exact edge_g16
 · exact edge_g17
 · exact edge_m2fc4
 · exact edge_m2fe8
 · exact edge_g18
 · exact edge_m3098
 · exact edge_g19
 · exact edge_m30b0
 · exact edge_m30b4
 · exact edge_m30b8
 · exact edge_m30bc
 · exact edge_m30c0
 · exact edge_m30c4
 · exact edge_g20
 · exact edge_g21
 · exact edge_m31f4
 · exact edge_m3274
 · exact edge_g22
 · exact edge_m32ec
 · exact edge_m3364
end A156.Clock.Local.Flow
end
section
namespace A156.Clock.Local.Flow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Clock.Ratio A156.DirectMeter
def decoded (pc : Word) : Option Micro :=
 (fetch verifyImage (initialMachine.setPC pc)).bind classify
theorem fetched_at {im : Image} (code : im.code=verifyImage.code)
    {s : MachineState} {i : Instruction} (hf : fetch im s=some i) :
    decoded s.pc=classify i:=by
  have same : fetch verifyImage (initialMachine.setPC s.pc)=fetch im s:=by
    unfold fetch
    rw [code]
    rfl
  rw [decoded,same,hf]
  rfl
theorem load_result {im : Image} (code : im.code=verifyImage.code)
    {s t : MachineState} {i : Instruction} (hf : fetch im s=some i)
    (ho : i = .base .ECALL∨ordinaryStep s i=some t)
    {addr : Word} (pc : s.pc=addr)
    {k : LoadKind} {rd rs : Reg} {off : Word} (hn : rd ≠ .x0)
    (op : decoded addr=some (.load k rd rs off)) :
    t.getReg rd=k.read s (s.getReg rs + off):=by
  have eq:=fetched_at code hf
  rw [pc,op] at eq
  rcases ho with rfl|ord
  · contradiction
  rw [classify_sound eq.symm] at ord
  simp only [Micro.exec] at ord
  split at ord
  · cases Option.some.inj ord
    rw [MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_eq hn
  contradiction
theorem op25e4 : decoded 0x25e4=some (.load .w .x15 .x2 220):=by rfl
theorem op27c8 : decoded 0x27c8=some (.load .w .x11 .x22 8):=by rfl
theorem op295c : decoded 0x295c=some (.load .wu .x24 .x30 4):=by rfl
theorem op2a04 : decoded 0x2a04=some (.load .wu .x28 .x30 0):=by rfl
theorem op2a9c : decoded 0x2a9c=some (.load .wu .x1 .x30 0):=by rfl
theorem op3098 : decoded 0x3098=some (.load .w .x10 .x10 20):=by rfl
theorem op3274 : decoded 0x3274=some (.load .d .x28 .x2 56):=by rfl
theorem op32ec : decoded 0x32ec=some (.load .d .x28 .x2 56):=by rfl
theorem read_step {im : Image} (code : im.code=verifyImage.code)
    {s t : MachineState} {i : Instruction} (hf : fetch im s=some i)
    (ho : i = .base .ECALL∨ordinaryStep s i=some t)
    {l : Nat} (hc : Observed s l) : read (mark s.pc) l t:=by
  have origin:=orig s.pc
  cases he : mark s.pc with
  | m25e4 =>
    rw [he] at origin
    have pc : s.pc=0x25e4:=origin.symm
    rw [read,load_result code hf ho pc (by decide : Reg.x15 ≠ .x0) op25e4]
    exact hc.m25e4 pc
  | m27c8 =>
    rw [he] at origin
    have pc : s.pc=0x27c8:=origin.symm
    rw [read,load_result code hf ho pc (by decide : Reg.x11 ≠ .x0) op27c8]
    exact hc.m27c8 pc
  | m295c =>
    rw [he] at origin
    have pc : s.pc=0x295c:=origin.symm
    rw [read,load_result code hf ho pc (by decide : Reg.x24 ≠ .x0) op295c]
    exact hc.m295c pc
  | m2a04 =>
    rw [he] at origin
    have pc : s.pc=0x2a04:=origin.symm
    rw [read,load_result code hf ho pc (by decide : Reg.x28 ≠ .x0) op2a04]
    exact hc.m2a04 pc
  | m2a9c =>
    rw [he] at origin
    have pc : s.pc=0x2a9c:=origin.symm
    rw [read,load_result code hf ho pc (by decide : Reg.x1 ≠ .x0) op2a9c]
    exact hc.m2a9c pc
  | m3098 =>
    rw [he] at origin
    have pc : s.pc=0x3098:=origin.symm
    rw [read,load_result code hf ho pc (by decide : Reg.x10 ≠ .x0) op3098]
    exact hc.m3098 pc
  | m3274 =>
    rw [he] at origin
    have pc : s.pc=0x3274:=origin.symm
    rw [read,load_result code hf ho pc (by decide : Reg.x28 ≠ .x0) op3274]
    exact hc.m3274 pc
  | m32ec =>
    rw [he] at origin
    have pc : s.pc=0x32ec:=origin.symm
    rw [read,load_result code hf ho pc (by decide : Reg.x28 ≠ .x0) op32ec]
    exact hc.m32ec pc
  | _=>trivial
end A156.Clock.Local.Flow
end
section
namespace A156.Clock.Local.Flow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Clock.Ratio A156.DirectMeter
theorem checked : Scale.scan plan 4096 verifyImage.code=true:=by decide +kernel
end A156.Clock.Local.Flow
end
section
namespace A156.Clock.Local.Flow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Clock.Ratio A156.DirectMeter
theorem registers {s : MachineState} {l : Nat} (h : hold (mark s.pc) l s) :
    LocalReads s l:=by
  constructor
  · intro pc
    rw [pc,show mark 0x260c = .g3 from rfl,hold] at h
    obtain ⟨j,hj⟩:=h
    rw [hj]
    exact (by decide +kernel : ∀ k : Fin 3,(word (3+k.val)).toNat ≤ 5) j
  · rintro (pc | pc)
    · rw [pc,show mark 0x3278 = .g22 from rfl,hold] at h
      exact h.1
    rw [pc,show mark 0x32f0 = .g22 from rfl,hold] at h
    exact h.1
  · intro pc
    rw [pc,show mark 0x28f8 = .g7 from rfl,hold] at h
    refine ⟨h.2.1,h.2.2,?_⟩
    rw [h.1]
    unfold Data.cost
    split_ifs <;> decide +kernel
  · intro pc
    rw [pc,show mark 0x2a0c = .g11 from rfl,hold] at h
    exact ⟨h.2.1,h.2.2.2⟩
  · intro pc
    rw [pc,show mark 0x2aa4 = .g13 from rfl,hold] at h
    exact ⟨h.2.1,h.1⟩
  · intro pc
    rw [pc,show mark 0x2b44 = .g17 from rfl,hold] at h
    exact ⟨h.2,h.1⟩
  · intro pc
    rw [pc,show mark 0x30cc = .g21 from rfl,hold] at h
    obtain ⟨⟨j,hj⟩,_⟩:=h
    rw [hj]
    clear hj
    unfold height
    split_ifs <;> revert j <;> decide +kernel
theorem extend {im : Image} (code : im.code=verifyImage.code)
    {s t : MachineState} {i : Instruction} {l : Nat}
    (hs : hold (mark s.pc) l s) (hc : Observed s l)
    (hf : fetch im s=some i)
    (ho : i = .base .ECALL∨ordinaryStep s i=some t)
    (he : (rule (mark s.pc)).holds s t (mark t.pc)) :
    hold (mark t.pc) (follow l s) t:=by
  rw [← motion]
  exact step _ hs (read_step code hf ho hc) he
theorem driven {im : Image} (code : im.code=verifyImage.code)
    (h : Hash) (start : MachineState) (pc : start.pc=4096)
    (hc : Stable h im start) : Disciplined h im start:=by
  have sc : Scale.scan plan 4096 im.code=true:=code.symm ▸ checked
  have hd : A156.DirectMeter.scan credit rows 4096 im.code=true:=code.symm ▸ direct_scan
  intro t l path
  apply registers
  suffices Ready t∧hold (mark t.pc) l t from this.2
  induction path with
  | init =>
    constructor
    · intro bad
      rw [pc] at bad
      contradiction
    rw [pc,show mark 4096 = .g0 from rfl,hold]
    trivial
  | ordinary prev hf ho ih =>
    exact ⟨(normal_credit (fetched hd hf) ho).1,
      extend code ih.2 (hc _ _ prev) hf (.inr ho)
        (Scale.ordinary plan (Scale.fetched plan sc hf) ho)⟩
  | @hash s layer prev hf hz _ ih =>
    exact ⟨(hash_credit (fetched hd hf) ih.1 hz _).1,
      extend code ih.2 (hc _ _ prev) hf (.inl rfl)
        (Scale.hashed plan (Scale.fetched plan sc hf) ih.1 hz _)⟩
def LoadContract (sub : Submission) : Prop :=
 ∀ h x,Stable h (sub.image .verify) (initialState sub .verify x)
theorem contract {sub : Submission} (code : (sub.image .verify).code=verifyImage.code)
    (loads : LoadContract sub) : ReadContract sub :=
  fun h x=>driven code h _ (entry_pc sub x) (loads h x)
end A156.Clock.Local.Flow
end
section
namespace A156.Clock.Local.Flow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Clock.Ratio A156.DirectMeter
def stack : Word:=word 0xfbc250
def Owner (s : MachineState) : Prop := ∃ j : Fin 3,
 extractWord32 (s.getMem (stack + 216)) 1=BitVec.ofNat 32 (4 + j.val)
def Next (s : MachineState) (l : Nat) : Prop:=s.getMem (stack + 56)=word (l+1)
def Table (s : MachineState) (l : Nat) (rs : Reg) : Prop :=
 l < 4∧s.getReg rs=Data.address l 0∧Data.Records s
def Slot (o j : Nat) (k : LoadKind) (v : Nat→ Nat) : Prop :=
 ∀ i : Fin 4, let a := Data.address i.val 0 + word o
             accessValid a k.width=true∧alignToDword a=Data.address i.val j ∧
             k.fromWord (Data.record i.val j) (byteOffset a)=word (v i.val)
theorem slots : Slot 8 1 .w Data.cost∧Slot 4 0 .wu digits ∧
  Slot 0 0 .wu width∧Slot 20 2 .w height:=by
 unfold Slot
 decide +kernel
def Reads (s : MachineState) (rs : Reg) (offset : Nat) (k : LoadKind) (v : Word) : Prop :=
 accessValid (s.getReg rs + word offset) k.width=true ∧
 k.read s (s.getReg rs + word offset)=v
theorem descriptor {s : MachineState} {l o j : Nat} {rs : Reg}
    {k : LoadKind} {v : Nat→ Nat} (t : Table s l rs) (spec : Slot o j k v)
    (hj : j < 6) (hn : k ≠ .d) : Reads s rs o k (word (v l)):=by
  obtain ⟨hl,hr,mem⟩:=t
  obtain ⟨hv,ha,hv'⟩:=spec ⟨l,hl⟩
  unfold Reads
  rw [hr,LoadKind.read_sub _ _ _ hn]
  change alignToDword (Data.address l 0 + word o)=Data.address l j at ha
  rw [ha,mem l j hl hj]
  exact ⟨hv,hv'⟩
theorem owner {s : MachineState} (sp : s.getReg .x2=stack) (o : Owner s) :
    ∃ j : Fin 3,Reads s .x2 220 .w (word (4+j.val)):=by
  obtain ⟨j,h⟩:=o
  refine ⟨j,?_⟩
  unfold Reads
  rw [sp,LoadKind.read_sub _ _ _ (by decide)]
  refine ⟨by decide +kernel,?_⟩
  change (extractWord32 (s.getMem (stack + 216)) 1).signExtend 64=_
  rw [h]
  exact (by decide +kernel : ∀ i : Fin 3,
    (BitVec.ofNat 32 (4+i.val)).signExtend 64=word (4+i.val)) j
theorem succ {s : MachineState} {l : Nat} (sp : s.getReg .x2=stack) (n : Next s l) :
    Reads s .x2 56 .d (word (l+1)):=by
  unfold Reads
  rw [sp]
  exact ⟨by decide +kernel,n⟩
structure Frame (s : MachineState) (l : Nat) : Prop where
 m25e4 : s.pc=0x25e4→ s.getReg .x2=stack∧Owner s
 m27c8 : s.pc=0x27c8→ Table s l .x22
 m295c : s.pc=0x295c→ Table s l .x30
 m2a04 : s.pc=0x2a04→ Table s l .x30
 m2a9c : s.pc=0x2a9c→ Table s l .x30
 m3098 : s.pc=0x3098→ Table s l .x10
 m3274 : s.pc=0x3274→ s.getReg .x2=stack∧Next s l
 m32ec : s.pc=0x32ec→ s.getReg .x2=stack∧Next s l
theorem Frame.observed {s : MachineState} {l : Nat} (h : Frame s l) : Observed s l:=by
  constructor
  · intro pc
    obtain ⟨j,hj⟩:=owner (h.m25e4 pc).1 (h.m25e4 pc).2
    exact ⟨j,hj.2⟩
  · exact fun pc=>(descriptor (h.m27c8 pc) slots.1 (by decide) (by decide)).2
  · exact fun pc=>(descriptor (h.m295c pc) slots.2.1 (by decide) (by decide)).2
  · exact fun pc=>(descriptor (h.m2a04 pc) slots.2.2.1 (by decide) (by decide)).2
  · exact fun pc=>(descriptor (h.m2a9c pc) slots.2.2.1 (by decide) (by decide)).2
  · exact fun pc=>(descriptor (h.m3098 pc) slots.2.2.2 (by decide) (by decide)).2
  · exact fun pc=>(succ (h.m3274 pc).1 (h.m3274 pc).2).2
  · exact fun pc=>(succ (h.m32ec pc).1 (h.m32ec pc).2).2
def FrameContract (sub : Submission) : Prop :=
 ∀ h x s l,Reach h (sub.image .verify) (initialState sub .verify x) s l→ Frame s l
end A156.Clock.Local.Flow
end
section
namespace A156.Clock.Local.Layer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Clock.Ratio A156.DirectMeter
open A156.EntryReads A156.Clock.Local.Flow
inductive Tag | g0 | g1 | m26cc | g2 | m2714 | m2718 | g3 | m2744 | g4 | m27bc | m27c0 | m27c4 | g5 | m27d8 | g6 | m2880 | g7 | m2894 | m2898 | g8 | m2954 | g9 | g10 | g11 | m2a98 | m2fc0 | g12 | m3094 | g13 | g14 | m3274 | g15 | m32ec | m3360 | m3364
deriving DecidableEq,Repr
def packed : Nat:=(0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010122211f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f201d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1f1e1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1c1b1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a19171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171717171618171717171717171717171717171717171717171717171717171717171717171717171717161515151515151515151515151515151515151515151515151515151515151515151515151515151515151514131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131211101010100f0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0d0c0c0c0c0b0a09080808080808080808080808080808080808080808080808080808080807060606060606060606060504030303030303030303030303030303030302<<<11672)+(0x101010101010101010101010101010101<<<224)+0x1010000
def number : Nat→ Tag
| 0 => .g0
| 1 => .g1
| 2 => .m26cc
| 3 => .g2
| 4 => .m2714
| 5 => .m2718
| 6 => .g3
| 7 => .m2744
| 8 => .g4
| 9 => .m27bc
| 10 => .m27c0
| 11 => .m27c4
| 12 => .g5
| 13 => .m27d8
| 14 => .g6
| 15 => .m2880
| 16 => .g7
| 17 => .m2894
| 18 => .m2898
| 19 => .g8
| 20 => .m2954
| 21 => .g9
| 22 => .g10
| 23 => .g11
| 24 => .m2a98
| 25 => .m2fc0
| 26 => .g12
| 27 => .m3094
| 28 => .g13
| 29 => .g14
| 30 => .m3274
| 31 => .g15
| 32 => .m32ec
| 33 => .m3360
| 34 => .m3364
| _ => .g1
def mark (pc : Word) : Tag :=
 if 0x3b0c ≤ pc.toNat ∧ pc.toNat < 0x4000 then .g11 else
  number ((packed >>> (8*((pc.toNat-4096)/4))) % 256)
def allow (_ : StoreKind) (_ : Reg) (_ : Word) : Bool:=true
def rule : Tag→ MRule Tag
| .g0 => .pass [] allow true [.g0,.g1,.m26cc]
| .g1 => .pass [] allow true [.g1]
| .m26cc => .alu .x28 .add (.reg .x0) (.imm 0) .g2
| .g2 => .pass [.x28] allow true [.g2,.m2714]
| .m2714 => .alu .x10 .add (.imm 16502784) (.imm 0) .m2718
| .m2718 => .alu .x22 .add (.reg .x10) (.imm 1896) .g3
| .g3 => .pass [.x22,.x28] allow true [.g3,.m2744]
| .m2744 => .store .d .x2 .x22 32 .g4
| .g4 => .pass [.x22,.x28] allow true [.g4,.m27bc]
| .m27bc => .store .d .x2 .x28 136 .m27c0
| .m27c0 => .alu .x10 .mul (.reg .x28) (.reg .x20) .m27c4
| .m27c4 => .alu .x22 .add (.reg .x22) (.reg .x10) .g5
| .g5 => .pass [.x22] allow true [.g5,.m27d8]
| .m27d8 => .store .d .x2 .x22 128 .g6
| .g6 => .pass [] allow true [.g6,.m2880]
| .m2880 => .load .d .x30 .x2 128 .g7
| .g7 => .pass [.x30] allow true [.g1,.g7,.m2894]
| .m2894 => .load .d .x17 .x2 136 .m2898
| .m2898 => .alu .x7 .add (.reg .x17) (.imm 1) .g8
| .g8 => .pass [.x7,.x30] allow true [.g1,.g8,.m2954]
| .m2954 => .store .d .x2 .x7 56 .g9
| .g9 => .pass [.x30] allow true [.g1,.g10,.g11,.g9]
| .g10 => .pass [] allow true [.g11]
| .g11 => .pass [] allow true [.g1,.g11,.m2a98,.m2fc0]
| .m2a98 => .load .d .x30 .x2 128 .g10
| .m2fc0 => .load .d .x22 .x2 32 .g12
| .g12 => .pass [.x22] allow true [.g12,.m3094]
| .m3094 => .load .d .x10 .x2 128 .g13
| .g13 => .pass [.x22] allow true [.g14]
| .g14 => .pass [.x22] allow true [.g14,.m3274,.m32ec]
| .m3274 => .load .d .x28 .x2 56 .g15
| .g15 => .pass [.x22,.x28] allow true [.g15,.m3360]
| .m32ec => .load .d .x28 .x2 56 .g15
| .m3360 => .alu .x10 .add (.reg .x0) (.imm 4) .m3364
| .m3364 => .branch .ne .x28 .x10 .g4 .g1
def plan : MPlan Tag:=⟨mark,rule⟩
def cells : Tag→ List Nat
| .g4=>[32]
| .m27bc=>[32]
| .m27c0=>[32,136]
| .m27c4=>[32,136]
| .g5=>[32,136]
| .m27d8=>[32,136]
| .g6=>[32,136,128]
| .m2880=>[32,136,128]
| .g7=>[32,136,128]
| .m2894=>[32,128]
| .m2898=>[32,128]
| .g8=>[32,128]
| .m2954=>[32,128]
| .g9=>[32,128,56]
| .g10=>[32,128,56]
| .g11=>[32,128,56]
| .m2a98=>[32,128,56]
| .m2fc0=>[32,128,56]
| .g12=>[32,128,56]
| .m3094=>[32,56]
| .g13=>[32,56]
| .g14=>[32,56]
| .m3274=>[32]
| .g15=>[32]
| .m32ec=>[32]
| .m3360=>[32]
| .m3364=>[32]
| _=>[]
def needsSP : Tag→ Bool
| .m2744=>true
| .m27bc=>true
| .m27d8=>true
| .m2880=>true
| .m2894=>true
| .m2954=>true
| .m2a98=>true
| .m2fc0=>true
| .m3094=>true
| .m3274=>true
| .m32ec=>true
| _=>false
def shift (q : Tag) (l : Nat) (s : MachineState) : Nat :=
 if q = .m3364 then (s.getReg .x28).toNat else l
def Keeps (q : Tag) (s t : MachineState) : Prop :=
 ∀ off ∈ cells q,t.getMem (stack + word off)=s.getMem (stack + word off)
def Aux (q : Tag) (s : MachineState) : Prop :=
 (needsSP q=true→ s.getReg .x2=stack)∧(q = .m27c0→ s.getReg .x20=word 48)
end A156.Clock.Local.Layer
end
section
namespace A156.Clock.Local.Layer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Clock.Ratio A156.DirectMeter
open A156.EntryReads A156.Clock.Local.Flow
def hold (q : Tag) (l : Nat) (s : MachineState) : Prop :=
 match q with
 | .g0=>l=0
 | .g1=>True
 | .m26cc=>l=0
 | .g2=>s.getReg .x28=word l ∧
   l=0
 | .m2714=>s.getReg .x28=word l ∧
   l=0
 | .m2718=>s.getReg .x10=word 0xfbd000 ∧
   s.getReg .x28=word l ∧
   l=0
 | .g3=>s.getReg .x22=Data.address 0 0 ∧
   s.getReg .x28=word l ∧
   l=0
 | .m2744=>s.getReg .x22=Data.address 0 0 ∧
   s.getReg .x28=word l ∧
   l=0
 | .g4=>s.getReg .x22=Data.address 0 0 ∧
   s.getReg .x28=word l ∧
   s.getMem (stack + word 32)=Data.address 0 0 ∧
   l < 4
 | .m27bc=>s.getReg .x22=Data.address 0 0 ∧
   s.getReg .x28=word l ∧
   s.getMem (stack + word 32)=Data.address 0 0 ∧
   l < 4
 | .m27c0=>s.getReg .x22=Data.address 0 0 ∧
   s.getReg .x28=word l ∧
   s.getMem (stack + word 32)=Data.address 0 0 ∧
   s.getMem (stack + word 136)=word l ∧
   l < 4
 | .m27c4=>s.getReg .x10=word (l*48) ∧
   s.getReg .x22=Data.address 0 0 ∧
   s.getMem (stack + word 32)=Data.address 0 0 ∧
   s.getMem (stack + word 136)=word l ∧
   l < 4
 | .g5=>s.getReg .x22=Data.address l 0 ∧
   s.getMem (stack + word 32)=Data.address 0 0 ∧
   s.getMem (stack + word 136)=word l ∧
   l < 4
 | .m27d8=>s.getReg .x22=Data.address l 0 ∧
   s.getMem (stack + word 32)=Data.address 0 0 ∧
   s.getMem (stack + word 136)=word l ∧
   l < 4
 | .g6=>s.getMem (stack + word 32)=Data.address 0 0 ∧
   s.getMem (stack + word 136)=word l ∧
   s.getMem (stack + word 128)=Data.address l 0 ∧
   l < 4
 | .m2880=>s.getMem (stack + word 32)=Data.address 0 0 ∧
   s.getMem (stack + word 136)=word l ∧
   s.getMem (stack + word 128)=Data.address l 0 ∧
   l < 4
 | .g7=>s.getReg .x30=Data.address l 0 ∧
   s.getMem (stack + word 32)=Data.address 0 0 ∧
   s.getMem (stack + word 136)=word l ∧
   s.getMem (stack + word 128)=Data.address l 0 ∧
   l < 4
 | .m2894=>s.getReg .x30=Data.address l 0 ∧
   s.getMem (stack + word 32)=Data.address 0 0 ∧
   s.getMem (stack + word 136)=word l ∧
   s.getMem (stack + word 128)=Data.address l 0 ∧
   l < 4
 | .m2898=>s.getReg .x17=word l ∧
   s.getReg .x30=Data.address l 0 ∧
   s.getMem (stack + word 32)=Data.address 0 0 ∧
   s.getMem (stack + word 128)=Data.address l 0 ∧
   l < 4
 | .g8=>s.getReg .x7=word (l+1) ∧
   s.getReg .x30=Data.address l 0 ∧
   s.getMem (stack + word 32)=Data.address 0 0 ∧
   s.getMem (stack + word 128)=Data.address l 0 ∧
   l < 4
 | .m2954=>s.getReg .x7=word (l+1) ∧
   s.getReg .x30=Data.address l 0 ∧
   s.getMem (stack + word 32)=Data.address 0 0 ∧
   s.getMem (stack + word 128)=Data.address l 0 ∧
   l < 4
 | .g9=>s.getReg .x30=Data.address l 0 ∧
   s.getMem (stack + word 32)=Data.address 0 0 ∧
   s.getMem (stack + word 128)=Data.address l 0 ∧
   s.getMem (stack + word 56)=word (l+1) ∧
   l < 4
 | .g10=>s.getReg .x30=Data.address l 0 ∧
   s.getMem (stack + word 32)=Data.address 0 0 ∧
   s.getMem (stack + word 128)=Data.address l 0 ∧
   s.getMem (stack + word 56)=word (l+1) ∧
   l < 4
 | .g11=>s.getMem (stack + word 32)=Data.address 0 0 ∧
   s.getMem (stack + word 128)=Data.address l 0 ∧
   s.getMem (stack + word 56)=word (l+1) ∧
   l < 4
 | .m2a98=>s.getMem (stack + word 32)=Data.address 0 0 ∧
   s.getMem (stack + word 128)=Data.address l 0 ∧
   s.getMem (stack + word 56)=word (l+1) ∧
   l < 4
 | .m2fc0=>s.getMem (stack + word 32)=Data.address 0 0 ∧
   s.getMem (stack + word 128)=Data.address l 0 ∧
   s.getMem (stack + word 56)=word (l+1) ∧
   l < 4
 | .g12=>s.getReg .x22=Data.address 0 0 ∧
   s.getMem (stack + word 32)=Data.address 0 0 ∧
   s.getMem (stack + word 128)=Data.address l 0 ∧
   s.getMem (stack + word 56)=word (l+1) ∧
   l < 4
 | .m3094=>s.getReg .x22=Data.address 0 0 ∧
   s.getMem (stack + word 32)=Data.address 0 0 ∧
   s.getMem (stack + word 128)=Data.address l 0 ∧
   s.getMem (stack + word 56)=word (l+1) ∧
   l < 4
 | .g13=>s.getReg .x10=Data.address l 0 ∧
   s.getReg .x22=Data.address 0 0 ∧
   s.getMem (stack + word 32)=Data.address 0 0 ∧
   s.getMem (stack + word 56)=word (l+1) ∧
   l < 4
 | .g14=>s.getReg .x22=Data.address 0 0 ∧
   s.getMem (stack + word 32)=Data.address 0 0 ∧
   s.getMem (stack + word 56)=word (l+1) ∧
   l < 4
 | .m3274=>s.getReg .x22=Data.address 0 0 ∧
   s.getMem (stack + word 32)=Data.address 0 0 ∧
   s.getMem (stack + word 56)=word (l+1) ∧
   l < 4
 | .g15=>s.getReg .x22=Data.address 0 0 ∧
   s.getReg .x28=word (l+1) ∧
   s.getMem (stack + word 32)=Data.address 0 0 ∧
   l < 4
 | .m32ec=>s.getReg .x22=Data.address 0 0 ∧
   s.getMem (stack + word 32)=Data.address 0 0 ∧
   s.getMem (stack + word 56)=word (l+1) ∧
   l < 4
 | .m3360=>s.getReg .x22=Data.address 0 0 ∧
   s.getReg .x28=word (l+1) ∧
   s.getMem (stack + word 32)=Data.address 0 0 ∧
   l < 4
 | .m3364=>s.getReg .x10=word 4 ∧
   s.getReg .x22=Data.address 0 0 ∧
   s.getReg .x28=word (l+1) ∧
   s.getMem (stack + word 32)=Data.address 0 0 ∧
   l < 4
def Edge (q : Tag) : Prop :=
 ∀ {l : Nat} {s t : MachineState} {r : Tag},
 hold q l s→ Aux q s→ Keeps q s t→ (rule q).holds s t r→ hold r (shift q l s) t
end A156.Clock.Local.Layer
end
section
namespace A156.Clock.Local.Layer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Clock.Ratio A156.DirectMeter
open A156.EntryReads A156.Clock.Local.Flow
theorem plusOne {l : Nat} (h : l < 4) :
    BinOp.eval .add (word l) 1=word (l+1) :=
  (by decide +kernel : ∀ j : Fin 4,BinOp.eval .add (word j.val) 1=word (j.val+1)) ⟨l,h⟩
theorem stride {l : Nat} (h : l < 4) :
    BinOp.eval .mul (word l) (word 48)=word (l*48) :=
  (by decide +kernel : ∀ j : Fin 4,BinOp.eval .mul (word j.val) (word 48)=word (j.val*48)) ⟨l,h⟩
theorem advance {l : Nat} (h : l < 4) :
    BinOp.eval .add (Data.address 0 0) (word (l*48))=Data.address l 0 :=
  (by decide +kernel : ∀ j : Fin 4,
    BinOp.eval .add (Data.address 0 0) (word (j.val*48))=Data.address j.val 0) ⟨l,h⟩
theorem stepLoop {l : Nat} (h : l < 4)
    (b : CmpOp.eval .ne (word (l+1)) (word 4)=true) :
    word (l+1)=word (word (l+1)).toNat∧(word (l+1)).toNat < 4 :=
  (by decide +kernel : ∀ j : Fin 4, CmpOp.eval .ne (word (j.val+1)) (word 4) = true →
    word (j.val+1)=word (word (j.val+1)).toNat∧(word (j.val+1)).toNat < 4) ⟨l,h⟩ b
theorem edge_g0 : Edge .g0:=by
 intro l s t r h aux mem act
 rw [hold] at h
 rw [rule,MRule.holds] at act
 obtain ⟨dest,keep,_⟩:=act
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl|rfl|rfl
 · change hold .g0 l _
   rw [hold]
   exact h
 · trivial
 · change hold .m26cc l _
   rw [hold]
   exact h
theorem edge_g1 : Edge .g1:=by
 intro l s t r h aux mem act
 rw [hold] at h
 rw [rule,MRule.holds] at act
 obtain ⟨dest,keep,_⟩:=act
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl
 · trivial
theorem edge_m26cc : Edge .m26cc:=by
 intro l s t r h aux mem act
 rw [hold] at h
 rw [rule,MRule.holds] at act
 obtain ⟨dest,keep,_⟩:=act
 rcases dest with rfl
 · change hold .g2 l _
   rw [hold]
   refine ⟨?_ ,?_ ⟩
   · rw [keep .x28,if_pos rfl,h]
     rfl
   · exact h
theorem edge_g2 : Edge .g2:=by
 intro l s t r h aux mem act
 rw [hold] at h
 rw [rule,MRule.holds] at act
 obtain ⟨dest,keep,_⟩:=act
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl|rfl
 · change hold .g2 l _
   rw [hold]
   refine ⟨?_ ,?_ ⟩
   · exact (keep .x28 (by decide)).trans h.1
   · exact h.2
 · change hold .m2714 l _
   rw [hold]
   refine ⟨?_ ,?_ ⟩
   · exact (keep .x28 (by decide)).trans h.1
   · exact h.2
theorem edge_m2714 : Edge .m2714:=by
 intro l s t r h aux mem act
 rw [hold] at h
 rw [rule,MRule.holds] at act
 obtain ⟨dest,keep,_⟩:=act
 rcases dest with rfl
 · change hold .m2718 l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ⟩
   · rw [keep .x10,if_pos rfl]
     rfl
   · rw [keep .x28]
     exact h.1
   · exact h.2
theorem edge_m2718 : Edge .m2718:=by
 intro l s t r h aux mem act
 rw [hold] at h
 rw [rule,MRule.holds] at act
 obtain ⟨dest,keep,_⟩:=act
 rcases dest with rfl
 · change hold .g3 l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ⟩
   · rw [keep .x22,if_pos rfl,Src.eval,Src.eval,h.1]
     rfl
   · rw [keep .x28]
     exact h.2.1
   · exact h.2.2
theorem edge_g3 : Edge .g3:=by
 intro l s t r h aux mem act
 rw [hold] at h
 rw [rule,MRule.holds] at act
 obtain ⟨dest,keep,_⟩:=act
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl|rfl
 · change hold .g3 l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ⟩
   · exact (keep .x22 (by decide)).trans h.1
   · exact (keep .x28 (by decide)).trans h.2.1
   · exact h.2.2
 · change hold .m2744 l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ⟩
   · exact (keep .x22 (by decide)).trans h.1
   · exact (keep .x28 (by decide)).trans h.2.1
   · exact h.2.2
theorem edge_m2744 : Edge .m2744:=by
 intro l s t r h aux mem act
 rw [hold] at h
 rw [rule,MRule.holds] at act
 obtain ⟨dest,_,save,keep⟩:=act
 have sp:=aux.1 rfl
 rcases dest with rfl
 · change hold .g4 l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ,?_ ⟩
   · rw [keep .x22]
     exact h.1
   · rw [keep .x28]
     exact h.2.1
   · rw [save,MachineState.getMem_setPC,sp]
     change (s.setMem (stack + word 32) (s.getReg .x22)).getMem (stack + word 32)=_
     rw [MachineState.getMem_setMem_eq]
     exact h.1
   · exact lt_of_eq_of_lt h.2.2 (by decide)
theorem edge_g4 : Edge .g4:=by
 intro l s t r h aux mem act
 rw [hold] at h
 rw [rule,MRule.holds] at act
 obtain ⟨dest,keep,_⟩:=act
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl|rfl
 · change hold .g4 l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ,?_ ⟩
   · exact (keep .x22 (by decide)).trans h.1
   · exact (keep .x28 (by decide)).trans h.2.1
   · exact (mem 32 (by decide)).trans h.2.2.1
   · exact h.2.2.2
 · change hold .m27bc l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ,?_ ⟩
   · exact (keep .x22 (by decide)).trans h.1
   · exact (keep .x28 (by decide)).trans h.2.1
   · exact (mem 32 (by decide)).trans h.2.2.1
   · exact h.2.2.2
theorem edge_m27bc : Edge .m27bc:=by
 intro l s t r h aux mem act
 rw [hold] at h
 rw [rule,MRule.holds] at act
 obtain ⟨dest,_,save,keep⟩:=act
 have sp:=aux.1 rfl
 rcases dest with rfl
 · change hold .m27c0 l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ⟩
   · rw [keep .x22]
     exact h.1
   · rw [keep .x28]
     exact h.2.1
   · exact (mem 32 (by decide)).trans h.2.2.1
   · rw [save,MachineState.getMem_setPC,sp]
     change (s.setMem (stack + word 136) (s.getReg .x28)).getMem (stack + word 136)=_
     rw [MachineState.getMem_setMem_eq]
     exact h.2.1
   · exact h.2.2.2
theorem edge_m27c0 : Edge .m27c0:=by
 intro l s t r h aux mem act
 rw [hold] at h
 rw [rule,MRule.holds] at act
 obtain ⟨dest,keep,_⟩:=act
 rcases dest with rfl
 · change hold .m27c4 l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ⟩
   · rw [keep .x10,if_pos rfl,Src.eval,Src.eval,h.2.1,aux.2 rfl]
     exact stride h.2.2.2.2
   · rw [keep .x22]
     exact h.1
   · exact (mem 32 (by decide)).trans h.2.2.1
   · exact (mem 136 (by decide)).trans h.2.2.2.1
   · exact h.2.2.2.2
theorem edge_m27c4 : Edge .m27c4:=by
 intro l s t r h aux mem act
 rw [hold] at h
 rw [rule,MRule.holds] at act
 obtain ⟨dest,keep,_⟩:=act
 rcases dest with rfl
 · change hold .g5 l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ,?_ ⟩
   · rw [keep .x22,if_pos rfl,Src.eval,Src.eval,h.2.1,h.1]
     exact advance h.2.2.2.2
   · exact (mem 32 (by decide)).trans h.2.2.1
   · exact (mem 136 (by decide)).trans h.2.2.2.1
   · exact h.2.2.2.2
theorem edge_g5 : Edge .g5:=by
 intro l s t r h aux mem act
 rw [hold] at h
 rw [rule,MRule.holds] at act
 obtain ⟨dest,keep,_⟩:=act
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl|rfl
 · change hold .g5 l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ,?_ ⟩
   · exact (keep .x22 (by decide)).trans h.1
   · exact (mem 32 (by decide)).trans h.2.1
   · exact (mem 136 (by decide)).trans h.2.2.1
   · exact h.2.2.2
 · change hold .m27d8 l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ,?_ ⟩
   · exact (keep .x22 (by decide)).trans h.1
   · exact (mem 32 (by decide)).trans h.2.1
   · exact (mem 136 (by decide)).trans h.2.2.1
   · exact h.2.2.2
theorem edge_m27d8 : Edge .m27d8:=by
 intro l s t r h aux mem act
 rw [hold] at h
 rw [rule,MRule.holds] at act
 obtain ⟨dest,_,save,keep⟩:=act
 have sp:=aux.1 rfl
 rcases dest with rfl
 · change hold .g6 l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ,?_ ⟩
   · exact (mem 32 (by decide)).trans h.2.1
   · exact (mem 136 (by decide)).trans h.2.2.1
   · rw [save,MachineState.getMem_setPC,sp]
     change (s.setMem (stack + word 128) (s.getReg .x22)).getMem (stack + word 128)=_
     rw [MachineState.getMem_setMem_eq]
     exact h.1
   · exact h.2.2.2
theorem edge_g6 : Edge .g6:=by
 intro l s t r h aux mem act
 rw [hold] at h
 rw [rule,MRule.holds] at act
 obtain ⟨dest,keep,_⟩:=act
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl|rfl
 · change hold .g6 l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ,?_ ⟩
   · exact (mem 32 (by decide)).trans h.1
   · exact (mem 136 (by decide)).trans h.2.1
   · exact (mem 128 (by decide)).trans h.2.2.1
   · exact h.2.2.2
 · change hold .m2880 l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ,?_ ⟩
   · exact (mem 32 (by decide)).trans h.1
   · exact (mem 136 (by decide)).trans h.2.1
   · exact (mem 128 (by decide)).trans h.2.2.1
   · exact h.2.2.2
theorem edge_m2880 : Edge .m2880:=by
 intro l s t r h aux mem act
 rw [hold] at h
 rw [rule,MRule.holds] at act
 obtain ⟨dest,_,keep,_⟩:=act
 have sp:=aux.1 rfl
 rcases dest with rfl
 · change hold .g7 l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ⟩
   · rw [keep .x30,if_pos rfl,sp]
     exact h.2.2.1
   · exact (mem 32 (by decide)).trans h.1
   · exact (mem 136 (by decide)).trans h.2.1
   · exact (mem 128 (by decide)).trans h.2.2.1
   · exact h.2.2.2
theorem edge_g7 : Edge .g7:=by
 intro l s t r h aux mem act
 rw [hold] at h
 rw [rule,MRule.holds] at act
 obtain ⟨dest,keep,_⟩:=act
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl|rfl|rfl
 · trivial
 · change hold .g7 l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ⟩
   · exact (keep .x30 (by decide)).trans h.1
   · exact (mem 32 (by decide)).trans h.2.1
   · exact (mem 136 (by decide)).trans h.2.2.1
   · exact (mem 128 (by decide)).trans h.2.2.2.1
   · exact h.2.2.2.2
 · change hold .m2894 l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ⟩
   · exact (keep .x30 (by decide)).trans h.1
   · exact (mem 32 (by decide)).trans h.2.1
   · exact (mem 136 (by decide)).trans h.2.2.1
   · exact (mem 128 (by decide)).trans h.2.2.2.1
   · exact h.2.2.2.2
theorem edge_m2894 : Edge .m2894:=by
 intro l s t r h aux mem act
 rw [hold] at h
 rw [rule,MRule.holds] at act
 obtain ⟨dest,_,keep,_⟩:=act
 have sp:=aux.1 rfl
 rcases dest with rfl
 · change hold .m2898 l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ⟩
   · rw [keep .x17,if_pos rfl,sp]
     exact h.2.2.1
   · rw [keep .x30]
     exact h.1
   · exact (mem 32 (by decide)).trans h.2.1
   · exact (mem 128 (by decide)).trans h.2.2.2.1
   · exact h.2.2.2.2
theorem edge_m2898 : Edge .m2898:=by
 intro l s t r h aux mem act
 rw [hold] at h
 rw [rule,MRule.holds] at act
 obtain ⟨dest,keep,_⟩:=act
 rcases dest with rfl
 · change hold .g8 l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ⟩
   · rw [keep .x7,if_pos rfl,Src.eval,Src.eval,h.1]
     exact plusOne h.2.2.2.2
   · rw [keep .x30]
     exact h.2.1
   · exact (mem 32 (by decide)).trans h.2.2.1
   · exact (mem 128 (by decide)).trans h.2.2.2.1
   · exact h.2.2.2.2
theorem edge_g8 : Edge .g8:=by
 intro l s t r h aux mem act
 rw [hold] at h
 rw [rule,MRule.holds] at act
 obtain ⟨dest,keep,_⟩:=act
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl|rfl|rfl
 · trivial
 · change hold .g8 l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ⟩
   · exact (keep .x7 (by decide)).trans h.1
   · exact (keep .x30 (by decide)).trans h.2.1
   · exact (mem 32 (by decide)).trans h.2.2.1
   · exact (mem 128 (by decide)).trans h.2.2.2.1
   · exact h.2.2.2.2
 · change hold .m2954 l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ⟩
   · exact (keep .x7 (by decide)).trans h.1
   · exact (keep .x30 (by decide)).trans h.2.1
   · exact (mem 32 (by decide)).trans h.2.2.1
   · exact (mem 128 (by decide)).trans h.2.2.2.1
   · exact h.2.2.2.2
theorem edge_m2954 : Edge .m2954:=by
 intro l s t r h aux mem act
 rw [hold] at h
 rw [rule,MRule.holds] at act
 obtain ⟨dest,_,save,keep⟩:=act
 have sp:=aux.1 rfl
 rcases dest with rfl
 · change hold .g9 l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ⟩
   · rw [keep .x30]
     exact h.2.1
   · exact (mem 32 (by decide)).trans h.2.2.1
   · exact (mem 128 (by decide)).trans h.2.2.2.1
   · rw [save,MachineState.getMem_setPC,sp]
     change (s.setMem (stack + word 56) (s.getReg .x7)).getMem (stack + word 56)=_
     rw [MachineState.getMem_setMem_eq]
     exact h.1
   · exact h.2.2.2.2
theorem edge_g9 : Edge .g9:=by
 intro l s t r h aux mem act
 rw [hold] at h
 rw [rule,MRule.holds] at act
 obtain ⟨dest,keep,_⟩:=act
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl|rfl|rfl|rfl
 · trivial
 · change hold .g10 l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ⟩
   · exact (keep .x30 (by decide)).trans h.1
   · exact (mem 32 (by decide)).trans h.2.1
   · exact (mem 128 (by decide)).trans h.2.2.1
   · exact (mem 56 (by decide)).trans h.2.2.2.1
   · exact h.2.2.2.2
 · change hold .g11 l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ,?_ ⟩
   · exact (mem 32 (by decide)).trans h.2.1
   · exact (mem 128 (by decide)).trans h.2.2.1
   · exact (mem 56 (by decide)).trans h.2.2.2.1
   · exact h.2.2.2.2
 · change hold .g9 l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ⟩
   · exact (keep .x30 (by decide)).trans h.1
   · exact (mem 32 (by decide)).trans h.2.1
   · exact (mem 128 (by decide)).trans h.2.2.1
   · exact (mem 56 (by decide)).trans h.2.2.2.1
   · exact h.2.2.2.2
theorem edge_g10 : Edge .g10:=by
 intro l s t r h aux mem act
 rw [hold] at h
 rw [rule,MRule.holds] at act
 obtain ⟨dest,keep,_⟩:=act
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl
 · change hold .g11 l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ,?_ ⟩
   · exact (mem 32 (by decide)).trans h.2.1
   · exact (mem 128 (by decide)).trans h.2.2.1
   · exact (mem 56 (by decide)).trans h.2.2.2.1
   · exact h.2.2.2.2
theorem edge_g11 : Edge .g11:=by
 intro l s t r h aux mem act
 rw [hold] at h
 rw [rule,MRule.holds] at act
 obtain ⟨dest,keep,_⟩:=act
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl|rfl|rfl|rfl
 · trivial
 · change hold .g11 l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ,?_ ⟩
   · exact (mem 32 (by decide)).trans h.1
   · exact (mem 128 (by decide)).trans h.2.1
   · exact (mem 56 (by decide)).trans h.2.2.1
   · exact h.2.2.2
 · change hold .m2a98 l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ,?_ ⟩
   · exact (mem 32 (by decide)).trans h.1
   · exact (mem 128 (by decide)).trans h.2.1
   · exact (mem 56 (by decide)).trans h.2.2.1
   · exact h.2.2.2
 · change hold .m2fc0 l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ,?_ ⟩
   · exact (mem 32 (by decide)).trans h.1
   · exact (mem 128 (by decide)).trans h.2.1
   · exact (mem 56 (by decide)).trans h.2.2.1
   · exact h.2.2.2
theorem edge_m2a98 : Edge .m2a98:=by
 intro l s t r h aux mem act
 rw [hold] at h
 rw [rule,MRule.holds] at act
 obtain ⟨dest,_,keep,_⟩:=act
 have sp:=aux.1 rfl
 rcases dest with rfl
 · change hold .g10 l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ⟩
   · rw [keep .x30,if_pos rfl,sp]
     exact h.2.1
   · exact (mem 32 (by decide)).trans h.1
   · exact (mem 128 (by decide)).trans h.2.1
   · exact (mem 56 (by decide)).trans h.2.2.1
   · exact h.2.2.2
theorem edge_m2fc0 : Edge .m2fc0:=by
 intro l s t r h aux mem act
 rw [hold] at h
 rw [rule,MRule.holds] at act
 obtain ⟨dest,_,keep,_⟩:=act
 have sp:=aux.1 rfl
 rcases dest with rfl
 · change hold .g12 l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ⟩
   · rw [keep .x22,if_pos rfl,sp]
     exact h.1
   · exact (mem 32 (by decide)).trans h.1
   · exact (mem 128 (by decide)).trans h.2.1
   · exact (mem 56 (by decide)).trans h.2.2.1
   · exact h.2.2.2
theorem edge_g12 : Edge .g12:=by
 intro l s t r h aux mem act
 rw [hold] at h
 rw [rule,MRule.holds] at act
 obtain ⟨dest,keep,_⟩:=act
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl|rfl
 · change hold .g12 l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ⟩
   · exact (keep .x22 (by decide)).trans h.1
   · exact (mem 32 (by decide)).trans h.2.1
   · exact (mem 128 (by decide)).trans h.2.2.1
   · exact (mem 56 (by decide)).trans h.2.2.2.1
   · exact h.2.2.2.2
 · change hold .m3094 l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ⟩
   · exact (keep .x22 (by decide)).trans h.1
   · exact (mem 32 (by decide)).trans h.2.1
   · exact (mem 128 (by decide)).trans h.2.2.1
   · exact (mem 56 (by decide)).trans h.2.2.2.1
   · exact h.2.2.2.2
theorem edge_m3094 : Edge .m3094:=by
 intro l s t r h aux mem act
 rw [hold] at h
 rw [rule,MRule.holds] at act
 obtain ⟨dest,_,keep,_⟩:=act
 have sp:=aux.1 rfl
 rcases dest with rfl
 · change hold .g13 l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ⟩
   · rw [keep .x10,if_pos rfl,sp]
     exact h.2.2.1
   · rw [keep .x22]
     exact h.1
   · exact (mem 32 (by decide)).trans h.2.1
   · exact (mem 56 (by decide)).trans h.2.2.2.1
   · exact h.2.2.2.2
theorem edge_g13 : Edge .g13:=by
 intro l s t r h aux mem act
 rw [hold] at h
 rw [rule,MRule.holds] at act
 obtain ⟨dest,keep,_⟩:=act
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl
 · change hold .g14 l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ,?_ ⟩
   · exact (keep .x22 (by decide)).trans h.2.1
   · exact (mem 32 (by decide)).trans h.2.2.1
   · exact (mem 56 (by decide)).trans h.2.2.2.1
   · exact h.2.2.2.2
theorem edge_g14 : Edge .g14:=by
 intro l s t r h aux mem act
 rw [hold] at h
 rw [rule,MRule.holds] at act
 obtain ⟨dest,keep,_⟩:=act
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl|rfl|rfl
 · change hold .g14 l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ,?_ ⟩
   · exact (keep .x22 (by decide)).trans h.1
   · exact (mem 32 (by decide)).trans h.2.1
   · exact (mem 56 (by decide)).trans h.2.2.1
   · exact h.2.2.2
 · change hold .m3274 l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ,?_ ⟩
   · exact (keep .x22 (by decide)).trans h.1
   · exact (mem 32 (by decide)).trans h.2.1
   · exact (mem 56 (by decide)).trans h.2.2.1
   · exact h.2.2.2
 · change hold .m32ec l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ,?_ ⟩
   · exact (keep .x22 (by decide)).trans h.1
   · exact (mem 32 (by decide)).trans h.2.1
   · exact (mem 56 (by decide)).trans h.2.2.1
   · exact h.2.2.2
theorem edge_m3274 : Edge .m3274:=by
 intro l s t r h aux mem act
 rw [hold] at h
 rw [rule,MRule.holds] at act
 obtain ⟨dest,_,keep,_⟩:=act
 have sp:=aux.1 rfl
 rcases dest with rfl
 · change hold .g15 l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ,?_ ⟩
   · rw [keep .x22]
     exact h.1
   · rw [keep .x28,if_pos rfl,sp]
     exact h.2.2.1
   · exact (mem 32 (by decide)).trans h.2.1
   · exact h.2.2.2
theorem edge_g15 : Edge .g15:=by
 intro l s t r h aux mem act
 rw [hold] at h
 rw [rule,MRule.holds] at act
 obtain ⟨dest,keep,_⟩:=act
 simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
 rcases dest with rfl|rfl
 · change hold .g15 l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ,?_ ⟩
   · exact (keep .x22 (by decide)).trans h.1
   · exact (keep .x28 (by decide)).trans h.2.1
   · exact (mem 32 (by decide)).trans h.2.2.1
   · exact h.2.2.2
 · change hold .m3360 l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ,?_ ⟩
   · exact (keep .x22 (by decide)).trans h.1
   · exact (keep .x28 (by decide)).trans h.2.1
   · exact (mem 32 (by decide)).trans h.2.2.1
   · exact h.2.2.2
theorem edge_m32ec : Edge .m32ec:=by
 intro l s t r h aux mem act
 rw [hold] at h
 rw [rule,MRule.holds] at act
 obtain ⟨dest,_,keep,_⟩:=act
 have sp:=aux.1 rfl
 rcases dest with rfl
 · change hold .g15 l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ,?_ ⟩
   · rw [keep .x22]
     exact h.1
   · rw [keep .x28,if_pos rfl,sp]
     exact h.2.2.1
   · exact (mem 32 (by decide)).trans h.2.1
   · exact h.2.2.2
theorem edge_m3360 : Edge .m3360:=by
 intro l s t r h aux mem act
 rw [hold] at h
 rw [rule,MRule.holds] at act
 obtain ⟨dest,keep,_⟩:=act
 rcases dest with rfl
 · change hold .m3364 l _
   rw [hold]
   refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ⟩
   · rw [keep .x10,if_pos rfl]
     rfl
   · rw [keep .x22]
     exact h.1
   · rw [keep .x28]
     exact h.2.1
   · exact (mem 32 (by decide)).trans h.2.2.1
   · exact h.2.2.2
theorem edge_m3364 : Edge .m3364:=by
 intro l s t r h _ mem act
 rw [hold] at h
 obtain ⟨hf,hb,hn,hc,hl⟩:=h
 rw [rule,MRule.holds] at act
 obtain ⟨dest,keep,_⟩:=act
 rw [dest,hn,hf]
 split
 · next test =>
     obtain ⟨he,lt⟩:=stepLoop hl test
     rw [hold,shift,if_pos rfl,hn]
     exact ⟨(keep _).trans hb,(keep _).trans (hn.trans he),
       (mem 32 (by decide)).trans hc,lt⟩
 trivial
theorem step (q : Tag) : Edge q:=by
 cases q
 · exact edge_g0
 · exact edge_g1
 · exact edge_m26cc
 · exact edge_g2
 · exact edge_m2714
 · exact edge_m2718
 · exact edge_g3
 · exact edge_m2744
 · exact edge_g4
 · exact edge_m27bc
 · exact edge_m27c0
 · exact edge_m27c4
 · exact edge_g5
 · exact edge_m27d8
 · exact edge_g6
 · exact edge_m2880
 · exact edge_g7
 · exact edge_m2894
 · exact edge_m2898
 · exact edge_g8
 · exact edge_m2954
 · exact edge_g9
 · exact edge_g10
 · exact edge_g11
 · exact edge_m2a98
 · exact edge_m2fc0
 · exact edge_g12
 · exact edge_m3094
 · exact edge_g13
 · exact edge_g14
 · exact edge_m3274
 · exact edge_g15
 · exact edge_m32ec
 · exact edge_m3360
 · exact edge_m3364
end A156.Clock.Local.Layer
end
section
namespace A156.Clock.Local.Layer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Clock.Ratio A156.DirectMeter
open A156.EntryReads A156.Clock.Local.Flow
def dynamic : List (Nat × Reg × Word) :=
 [(0x2a80,.x30,0),(0x2b18,.x25,0),
  (0x2b70,.x11,16),(0x2b78,.x11,8),(0x2b7c,.x11,0),
  (0x2ba0,.x15,0),(0x2ba4,.x15,8),(0x2ba8,.x15,16),
  (0x2ccc,.x15,0),(0x2cd0,.x15,8),(0x2cd4,.x15,16)]
def calls : List Nat :=
 [0x27b8,0x2c64,0x2de0,0x2f54,0x306c,0x313c]
def avoids (pc a : Word) : Bool :=
 decide (a.toNat < 0xfbd680) &&
 (cells (mark pc)).all (fun j=>decide (stack + word j ≠ alignToDword a))
def storeOK (pc : Word) (rs : Reg) (off : Word) : Bool :=
 if rs = .x2 then avoids pc (expectedSP pc + off)
 else if rs = .x13 then
  decide (0x14e0 ≤ pc.toNat∧pc.toNat ≤ 0x33d8) && avoids pc (word 0xfbd360 + off)
 else decide ((pc.toNat,rs,off) ∈ dynamic)
def action (pc : Word) : Option Micro→ Bool
 | some (.store _ rs _ off)=>storeOK pc rs off
 | _=>true
def ecallOK (pc : Word) : Instruction→ Bool
 | .base .ECALL=>decide (pc.toNat ∈ calls)
 | _=>true
def writes (pc : Word) (i : Instruction) : Bool :=
 if 0x26cc ≤ pc.toNat∧pc.toNat ≤ 0x3364 ∨ 0x3b08 < pc.toNat then
  ecallOK pc i && action pc (classify i)
 else decide (cells (mark pc)=[])
def gate (pc : Word) (i : Instruction) : Bool :=
 plan.check pc i && writes pc i &&
 decide ((mark pc = .m3364 ↔ pc=0x3364) ∧
     (needsSP (mark pc)=true→ expectedSP pc=stack) ∧
     (mark pc = .m27c0→ 0x2730 ≤ pc.toNat∧pc.toNat ≤ 0x3364))
def scan : Nat→ List (BitVec 32)→ Bool
 | _,[]=>true
 | a,w :: ws =>
   (match decodeInstruction w with
     | none=>false
     | some i=>gate (BitVec.ofNat 64 a) i) && scan (a + 4) ws
theorem at_index {ws : List (BitVec 32)} {a n : Nat} {w : BitVec 32} {i : Instruction}
    (h : scan a ws=true) (he : ws[n]? = some w) (hw : decodeInstruction w=some i) :
    gate (BitVec.ofNat 64 (a + 4 * n)) i=true:=by
  induction ws generalizing a n with
  | nil=>simp at he
  | cons u us ih =>
    simp only [scan,Bool.and_eq_true] at h
    cases n with
    | zero=>simp at he; subst u; simpa [hw] using h.1
    | succ n =>
      have h' := ih h.2 (show us[n]? = some w from he)
      rwa [show a + 4 * (n + 1)=a + 4 + 4 * n by omega]
theorem fetched {im : Image} {s : MachineState} {i : Instruction}
    (hc : scan 4096 im.code=true) (hf : fetch im s=some i) :
    gate s.pc i=true:=by
  unfold fetch at hf
  split at hf
  · next ha =>
      cases he : im.code[(s.pc.toNat - 0x1000) / 4]? with
      | none=>rw [he] at hf; contradiction
      | some w =>
        rw [he] at hf
        change decodeInstruction w=some i at hf
        have ho:=at_index hc he hf
        rw [show 4096 + 4 * ((s.pc.toNat - 0x1000) / 4) = s.pc.toNat by omega,
          BitVec.ofNat_toNat] at ho
        simpa using ho
  · contradiction
theorem split_scan {a n : Nat} {ws : List (BitVec 32)}
    (lo : scan a (ws.take n)=true) (hi : scan (a+4*n) (ws.drop n)=true) :
    scan a ws=true:=by
  induction ws generalizing n a with
  | nil=>rfl
  | cons u us ih =>
    cases n with
    | zero=>simpa using hi
    | succ k =>
      simp only [List.take_succ_cons,scan,Bool.and_eq_true] at lo
      rw [List.drop_succ_cons,show a+4*(k+1)=a+4+4*k by omega] at hi
      rw [scan,Bool.and_eq_true]
      exact ⟨lo.1,ih lo.2 hi⟩
end A156.Clock.Local.Layer
end
section
namespace A156.Clock.Local.Layer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Clock.Ratio A156.DirectMeter
open A156.EntryReads A156.Clock.Local.Flow
theorem chunk0 : scan 4096 (verifyImage.code.take 512)=true:=by decide +kernel
theorem chunk1 : scan 6144 ((verifyImage.code.drop 512).take 512)=true:=by decide +kernel
theorem chunk2 : scan 8192 ((verifyImage.code.drop 1024).take 512)=true:=by decide +kernel
theorem chunk3 : scan 10240 ((verifyImage.code.drop 1536).take 512)=true:=by decide +kernel
theorem chunk4 : scan 12288 ((verifyImage.code.drop 2048).take 512)=true:=by decide +kernel
theorem chunk5 : scan 14336 (verifyImage.code.drop 2560)=true:=by decide +kernel
theorem checked : scan 4096 verifyImage.code=true:=by
 apply split_scan chunk0
 apply split_scan chunk1
 rw [List.drop_drop]
 apply split_scan chunk2
 rw [List.drop_drop]
 apply split_scan chunk3
 rw [List.drop_drop]
 apply split_scan chunk4
 rw [List.drop_drop]
 exact chunk5
end A156.Clock.Local.Layer
end

