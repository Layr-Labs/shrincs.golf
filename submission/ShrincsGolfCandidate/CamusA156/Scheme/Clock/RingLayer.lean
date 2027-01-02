-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.DirectMeter
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.Division
import ShrincsGolfCandidate.CamusA156.Scheme.Security.ControlSuccs
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000
section
namespace A156.Clock.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter
open A156.Clock.Ratio
def prelude (a bound : Nat) : Prop :=
 a=0x1000∨a=0x1004∨0x1010 ≤ a∧a < 0x1070 ∨
 0x10b4 ≤ a∧a < bound∨0x34fc ≤ a∧a ≤ 0x3b08
instance (a b : Nat) : Decidable (prelude a b):=by unfold prelude; infer_instance
def climb : Cursor.Data:=Cursor.Data.mk 0 false 0 .x0 .x0 .x7 .x28
 0x14d0 0 0x1638 38 0x166c 1 0x167c 0x1680 38
def up (pc : Word) : Cursor.Tag :=
 let a:=pc.toNat
 if prelude a 0x14d0 then .before
 else if a < 0x14d0∨0x167c < a then .after
 else if a=0x14d0 then .start
 else if a < 0x1638 then .between
 else if a=0x1638 then .stop
 else if a < 0x166c then .body
 else if a=0x166c then .bump
 else if a < 0x167c then .rest
 else .test
def upPlan : Plan Cursor.Tag:=⟨up,Cursor.rule climb⟩
theorem climb_ok : Cursor.Valid climb:=by constructor <;> decide +kernel
def rank : Rank upPlan .test:=⟨Cursor.inv climb,Cursor.paid,Cursor.next climb_ok⟩
theorem climb_scan : upPlan.scan 4096 verifyImage.code=true:=by decide +kernel
theorem forward {im : Image} (code : im.code=verifyImage.code)
    (h : Hash) (fuel : Nat) (s : MachineState) (entry : s.pc=4096) :
    (seen h im fuel s).count 0x167c ≤ 38:=by
  have hr : Ready s:=by intro e; rw [entry] at e; contradiction
  refine upPlan.bound code climb_scan 0x167c rfl rank h fuel s hr 38 ?_
  rw [entry]
  rfl
inductive Tag | before | load | body | dec | rest | test | after
deriving Repr,DecidableEq
def down (pc : Word) : Tag :=
 let a:=pc.toNat
 if a=0x1e40 then .load
 else if prelude a 0x1e40 then .before
 else if a < 0x1e40∨0x20f4 < a then .after
 else if a=0x1f20 then .dec
 else if a=0x1f10 then .test
 else if a ≤ 0x1e64∨0x1f14 ≤ a∧a < 0x1f20 then .body
 else .rest
def descend : Tag→ Rule Tag
| .before => .pass [] [.before,.load,.after]
| .load => .alu .x6 .add (.reg .x0) (.imm 38) .body
| .body => .pass [.x6] [.body,.dec]
| .dec => .alu .x6 .add (.reg .x6) (.imm (-1)) .rest
| .rest => .pass [.x6] [.rest,.test]
| .test => .branch .eq .x6 .x0 .after .body
| .after => .pass [] [.after]
def downPlan : Plan Tag:=⟨down,descend⟩
theorem down_scan : Scale.scan downPlan 4096 verifyImage.code=true:=by decide +kernel
theorem load_at (pc : Word) (h : downPlan.mark pc = .load) : pc.toNat=0x1e40:=by
 simpa [downPlan,down,ite_eq_iff] using h
end A156.Clock.Ring
end
section
namespace A156.Clock.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter
open A156.Clock.Ratio ShrincsGolfCandidate.M167_2832.Machine.Rv
def inv (q : Tag) (s : MachineState) (k : Nat) :=
 match q with
 | .before | .load=>k=38
 | .body | .dec => ∃ j,j < 38∧k=j+1∧s.getReg .x6=BitVec.ofNat 64 (j+1)
 | .rest | .test => ∃ j,j < 38∧k=j+1∧s.getReg .x6=BitVec.ofNat 64 j
 | .after=>k=0
variable {s t : MachineState} {q r : Tag} {k : Nat}
theorem down_paid (h : inv q s k) : hit .test q ≤ k + grant Tag.load 0 q:=by
 by_cases hq : q = .test
 · subst q
   obtain ⟨j,_,rfl,_⟩:=h
   simp [hit,grant]
 simp [hit,hq]
theorem local_math : ∀ j : Fin 38,
  BitVec.ofNat 64 (j.val+1) + (-1)=BitVec.ofNat 64 j.val ∧
  CmpOp.eq.eval (BitVec.ofNat 64 j.val) 0=decide (j.val=0):=by decide +kernel
theorem down_next (h : inv q s k) (act : (downPlan.rule q).holds s t r) :
   ∃ k', inv r t k' ∧ hit .test q + k' ≤ k + grant Tag.load 0 q := by
 cases q <;> simp only [downPlan,descend,Rule.holds,List.mem_cons,List.not_mem_nil,or_false] at act
 case before =>
   rcases act.1 with rfl|rfl|rfl
   · exact ⟨k,h,by simp [hit,grant]⟩
   · exact ⟨k,h,by simp [hit,grant]⟩
   exact ⟨0,rfl,by simp [hit,grant]⟩
 case load =>
   obtain ⟨rfl,up⟩:=act
   refine ⟨k,⟨37,by decide,h,?_⟩,by simp [hit,grant]⟩
   rw [up,if_pos rfl]
   rfl
 case body =>
   obtain ⟨j,hj,hk,hs⟩:=h
   obtain ⟨dst,up⟩:=act
   rcases dst with rfl|rfl <;>
     exact ⟨k,⟨j,hj,hk,(up _ rfl).trans hs⟩,by simp [hit,grant]⟩
 case dec =>
   obtain ⟨j,hj,hk,hs⟩:=h
   obtain ⟨rfl,up⟩:=act
   refine ⟨k,⟨j,hj,hk,?_⟩,by simp [hit,grant]⟩
   rw [up,if_pos rfl,Src.eval,hs]
   exact (local_math ⟨j,hj⟩).1
 case rest =>
   obtain ⟨j,hj,hk,hs⟩:=h
   obtain ⟨dst,up⟩:=act
   rcases dst with rfl|rfl <;>
     exact ⟨k,⟨j,hj,hk,(up _ rfl).trans hs⟩,by simp [hit,grant]⟩
 case test =>
   obtain ⟨j,hj,hk,hs⟩:=h
   obtain ⟨dst,up⟩:=act
   have cmp : CmpOp.eq.eval (BitVec.ofNat 64 j) 0=decide (j=0):=(local_math ⟨j,hj⟩).2
   rw [hs,show s.getReg Reg.x0=0 from rfl,cmp] at dst
   refine ⟨j,?_,by simp [hit,grant,hk,Nat.add_comm]⟩
   cases j with
   | zero =>
     change r = .after at dst
     subst r
     rfl
   | succ j =>
     change r = .body at dst
     subst r
     exact ⟨j,by omega,rfl,(up _).trans hs⟩
 case after =>
   obtain ⟨rfl,_⟩:=act
   exact ⟨0,rfl,by simp [hit,grant]⟩
def downAccount : Account downPlan .test .load 0:=⟨inv,down_paid,down_next⟩
theorem backward {im : Image} (code : im.code=verifyImage.code)
    (h : Hash) (fuel : Nat) (s : MachineState) (entry : s.pc=4096) :
    (seen h im fuel s).count 0x1f10 ≤ 38:=by
  have hr : Ready s:=by intro e; rw [entry] at e; contradiction
  have init : downAccount.inv (downPlan.mark s.pc) s 38:=by rw [entry]; rfl
  simpa only [zero_mul,add_zero] using Scale.bound downPlan code down_scan 0x1f10 rfl 0x1e40
    load_at downAccount h fuel s hr 38 init
end A156.Clock.Ring
end
section
namespace A156.Clock.Layer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Clock.Ratio
inductive Tag
| outside | prime | warm | entry
| lead | startL | bodyL | decL | readyL | endL
| mid | startH | bodyH | decH | readyH | endH
| late | finish
deriving DecidableEq,Repr
def mark (x : Word) : Tag :=
 let a:=x.toNat
 if a=0x2748 then .entry
 else if a=0x24d8 then .prime
 else if 0x24dc ≤ a∧a ≤ 0x2518∨0x26bc ≤ a∧a < 0x2748 then .warm
 else if 0x3b0c ≤ a ∧ a < 0x4000 then .late
 else if a < 0x2748∨0x3364 < a then .outside
 else if a < 0x281c then .lead
 else if a=0x281c then .startL
 else if a=0x284c then .decL
 else if a=0x2850 then .readyL
 else if a=0x2854 then .endL
 else if a < 0x2880 then .bodyL
 else if a < 0x29bc then .mid
 else if a=0x29bc then .startH
 else if a < 0x29e8 then .bodyH
 else if a=0x29e8 then .decH
 else if a=0x29ec then .readyH
 else if a=0x29f0 then .endH
 else if a < 0x3364 then .late
 else .finish
def rule : Tag→ Rule Tag
| .outside => .pass [] [.outside,.prime]
| .prime => .alu .x29 .add (.reg .x0) (.imm (-1)) .warm
| .warm => .pass [.x29] [.warm,.entry]
| .entry => .pass [.x29] [.lead]
| .lead => .pass [.x29] [.lead,.startL]
| .startL => .alu .x6 .add (.reg .x0) (.imm 32) .bodyL
| .bodyL => .pass [.x29,.x6] [.bodyL,.decL]
| .decL => .alu .x6 .add (.reg .x6) (.imm (-1)) .readyL
| .readyL => .pass [.x29,.x6] [.endL]
| .endL => .branch .eq .x6 .x29 .mid .bodyL
| .mid => .pass [.x29] [.mid,.startH,.outside]
| .startH => .alu .x6 .add (.reg .x0) (.imm 63) .bodyH
| .bodyH => .pass [.x29,.x6] [.bodyH,.decH]
| .decH => .alu .x6 .add (.reg .x6) (.imm (-1)) .readyH
| .readyH => .pass [.x29,.x6] [.endH]
| .endH => .branch .ne .x6 .x29 .bodyH .late
| .late => .pass [.x29] [.late,.finish,.outside]
| .finish => .pass [.x29] [.outside,.entry]
def plan : Plan Tag:=⟨mark,rule⟩
theorem checked : Scale.scan plan 4096 verifyImage.code=true:=by decide +kernel
theorem entry_at (pc : Word) (h : plan.mark pc = .entry) : pc.toNat=0x2748:=by
 simpa [plan,mark,ite_eq_iff] using h
end A156.Clock.Layer
end
section
namespace A156.Clock.Layer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Clock.Ratio
inductive Which | low | high | endLayer
def site : Which→ Tag
| .low => .endL
| .high => .endH
| .endLayer => .finish
def amount (w : Which) (low high : Nat) : Nat :=
 match w with
 | .low=>low
 | .high=>high
 | .endLayer=>1
def fee (w : Which):=amount w 33 64
theorem payL (w : Which) (j : Nat) :
  hit (site w) .endL + amount w j 64=amount w (j+1) 64:=by
 cases w <;> simp [hit,amount,site,Nat.add_comm]
theorem payH (w : Which) (j : Nat) :
  hit (site w) .endH + amount w 0 j=amount w 0 (j+1):=by
 cases w <;> simp [hit,amount,site,Nat.add_comm]
theorem payEnd (w : Which) : hit (site w) .finish=amount w 0 0:=by
 cases w <;> rfl
def sentinel (s : MachineState):=s.getReg .x29 = -1
def value (n : Nat) : Word:=BitVec.ofNat 64 n - 1
def tick (s : MachineState) (j : Nat):=sentinel s∧s.getReg .x6=value j
theorem arithmetic : ∀ i : Fin 64,value (i.val+1) + (-1)=value i.val ∧
  value (i.val+1) ≠ (-1):=by decide +kernel
theorem pred_value {i} (h : i < 64) : value (i+1) + (-1)=value i :=
  (arithmetic ⟨i,h⟩).1
theorem test {i : Nat} (h : i < 64) :
    CmpOp.eq.eval (value i) (-1)=decide (i=0) ∧
    CmpOp.ne.eval (value i) (-1)=decide (i≠0):=by
  cases i with
  | zero=>decide +kernel
  | succ n =>
    have hn : value (n+1) ≠ (-1):=(arithmetic ⟨n,by omega⟩).2
    exact ⟨by change (value (n+1) == (-1)) = false; exact beq_eq_false_iff_ne.mpr hn,
      by change (value (n+1) != (-1))=true; exact bne_iff_ne.mpr hn⟩
def inv (w : Which) (q : Tag) (s : MachineState) (k : Nat) :=
 match q with
 | .outside | .prime=>k=0
 | .warm | .entry=>k=0∧sentinel s
 | .lead | .startL=>k=fee w∧sentinel s
 | .bodyL | .decL => ∃ j,j < 33∧tick s (j+1)∧k=amount w (j+1) 64
 | .readyL | .endL => ∃ j,j < 33∧tick s j∧k=amount w (j+1) 64
 | .mid | .startH=>k=amount w 0 64∧sentinel s
 | .bodyH | .decH => ∃ j,j < 64∧tick s (j+1)∧k=amount w 0 (j+1)
 | .readyH | .endH => ∃ j,j < 64∧tick s j∧k=amount w 0 (j+1)
 | .late | .finish=>k=amount w 0 0∧sentinel s
variable {w : Which} {s t : MachineState} {q r : Tag} {j k : Nat}
theorem tick.preserve (a : tick s j) (up : ∀ z,z=Reg.x29∨z=Reg.x6→
  t.getReg z=s.getReg z) : tick t j :=
 ⟨(up _ (.inl rfl)).trans a.1,(up _ (.inr rfl)).trans a.2⟩
theorem advance (a : tick s (j+1)) (hj : j < 64)
   (up : ∀ z,t.getReg z=if Reg.x6=z then s.getReg .x6 + (-1) else s.getReg z) :
   tick t j:=by
 constructor
 · unfold sentinel
   rw [up,if_neg (by decide : Reg.x6 ≠ Reg.x29)]
   exact a.1
 rw [up,if_pos rfl,a.2]
 exact pred_value hj
theorem paid (h : inv w q s k) : hit (site w) q ≤ k + grant .entry (fee w) q:=by
 apply Nat.le_add_right_of_le
 by_cases hlo : q = .endL
 · subst q
   obtain ⟨j,_,_,rfl⟩:=h
   rw [← payL]
   exact Nat.le_add_right _ _
 by_cases hhi : q = .endH
 · subst q
   obtain ⟨j,_,_,rfl⟩:=h
   rw [← payH]
   exact Nat.le_add_right _ _
 by_cases hend : q = .finish
 · subst q
   obtain ⟨rfl,_⟩:=h
   exact (payEnd w).le
 cases w <;> simp [hit,site,hlo,hhi,hend]
@[simp] theorem skip_outside (w : Which) : hit (site w) .outside=0:=by cases w <;> decide
@[simp] theorem skip_prime (w : Which) : hit (site w) .prime=0:=by cases w <;> decide
@[simp] theorem skip_warm (w : Which) : hit (site w) .warm=0:=by cases w <;> decide
@[simp] theorem skip_entry (w : Which) : hit (site w) .entry=0:=by cases w <;> decide
@[simp] theorem skip_lead (w : Which) : hit (site w) .lead=0:=by cases w <;> decide
@[simp] theorem skip_startL (w : Which) : hit (site w) .startL=0:=by cases w <;> decide
@[simp] theorem skip_bodyL (w : Which) : hit (site w) .bodyL=0:=by cases w <;> decide
@[simp] theorem skip_decL (w : Which) : hit (site w) .decL=0:=by cases w <;> decide
@[simp] theorem skip_readyL (w : Which) : hit (site w) .readyL=0:=by cases w <;> decide
@[simp] theorem skip_mid (w : Which) : hit (site w) .mid=0:=by cases w <;> decide
@[simp] theorem skip_startH (w : Which) : hit (site w) .startH=0:=by cases w <;> decide
@[simp] theorem skip_bodyH (w : Which) : hit (site w) .bodyH=0:=by cases w <;> decide
@[simp] theorem skip_decH (w : Which) : hit (site w) .decH=0:=by cases w <;> decide
@[simp] theorem skip_readyH (w : Which) : hit (site w) .readyH=0:=by cases w <;> decide
@[simp] theorem skip_late (w : Which) : hit (site w) .late=0:=by cases w <;> decide
end A156.Clock.Layer
end
section
namespace A156.Clock.Layer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Clock.Ratio
variable {w : Which} {s t : MachineState} {q r : Tag} {j k : Nat}
theorem next_outside (_h : inv w .outside s k) (act : (plan.rule .outside).holds s t r) :
  ∃ k', inv w r t k' ∧ hit (site w) .outside + k' ≤ k + grant Tag.entry (fee w) .outside := by
 simp only [plan,rule,Rule.holds,List.mem_cons,List.not_mem_nil,or_false] at act
 rcases act.1 with rfl|rfl <;> exact ⟨0,rfl,by simp [grant]⟩
theorem next_prime (_h : inv w .prime s k) (act : (plan.rule .prime).holds s t r) :
  ∃ k', inv w r t k' ∧ hit (site w) .prime + k' ≤ k + grant Tag.entry (fee w) .prime := by
 simp only [plan,rule,Rule.holds] at act
 obtain ⟨rfl,up⟩:=act
 refine ⟨0,⟨rfl,?_⟩,by simp [grant]⟩
 rw [sentinel,up,if_pos rfl]
 change (0 : Word) + (-1) = -1
 exact zero_add _
theorem next_warm (h : inv w .warm s k) (act : (plan.rule .warm).holds s t r) :
  ∃ k', inv w r t k' ∧ hit (site w) .warm + k' ≤ k + grant Tag.entry (fee w) .warm := by
 simp only [plan,rule,Rule.holds,List.mem_cons,List.not_mem_nil,or_false] at act
 obtain ⟨hk,hs⟩:=h
 obtain ⟨dst,up⟩:=act
 rcases dst with rfl|rfl <;> exact ⟨k,⟨hk,(up _ rfl).trans hs⟩,by simp [grant]⟩
theorem next_entry (h : inv w .entry s k) (act : (plan.rule .entry).holds s t r) :
  ∃ k', inv w r t k' ∧ hit (site w) .entry + k' ≤ k + grant Tag.entry (fee w) .entry := by
 simp only [plan,rule,Rule.holds,List.mem_cons,List.not_mem_nil,or_false] at act
 obtain ⟨hk,hs⟩:=h
 obtain ⟨rfl,up⟩:=act
 exact ⟨fee w,⟨rfl,(up _ rfl).trans hs⟩,by simp [grant]⟩
theorem next_lead (h : inv w .lead s k) (act : (plan.rule .lead).holds s t r) :
  ∃ k', inv w r t k' ∧ hit (site w) .lead + k' ≤ k + grant Tag.entry (fee w) .lead := by
 simp only [plan,rule,Rule.holds,List.mem_cons,List.not_mem_nil,or_false] at act
 obtain ⟨hk,hs⟩:=h
 obtain ⟨dst,up⟩:=act
 rcases dst with rfl|rfl <;> exact ⟨k,⟨hk,(up _ rfl).trans hs⟩,by simp [grant]⟩
theorem next_startL (h : inv w .startL s k) (act : (plan.rule .startL).holds s t r) :
   ∃ k', inv w r t k' ∧ hit (site w) .startL + k' ≤ k + grant Tag.entry (fee w) .startL := by
 simp only [plan,rule,Rule.holds] at act
 obtain ⟨hk,hs⟩:=h
 obtain ⟨rfl,up⟩:=act
 refine ⟨k,⟨32,by decide,⟨?_,?_⟩,hk⟩,by simp [grant]⟩
 · rw [sentinel,up,if_neg (by decide : Reg.x6 ≠ Reg.x29)]; exact hs
 rw [up,if_pos rfl]
 change (32 : Word)=value (32+1)
 decide +kernel
theorem next_bodyL (h : inv w .bodyL s k) (act : (plan.rule .bodyL).holds s t r) :
  ∃ k', inv w r t k' ∧ hit (site w) .bodyL + k' ≤ k + grant Tag.entry (fee w) .bodyL := by
 simp only [plan,rule,Rule.holds,List.mem_cons,List.not_mem_nil,or_false] at act
 obtain ⟨m,hm,hs,hk⟩:=h
 obtain ⟨dst,up⟩:=act
 rcases dst with rfl|rfl <;> exact ⟨k,⟨m,hm,hs.preserve up,hk⟩,by simp [grant]⟩
theorem next_decL (h : inv w .decL s k) (act : (plan.rule .decL).holds s t r) :
  ∃ k', inv w r t k' ∧ hit (site w) .decL + k' ≤ k + grant Tag.entry (fee w) .decL := by
 simp only [plan,rule,Rule.holds] at act
 obtain ⟨m,hm,hs,hk⟩:=h
 obtain ⟨rfl,up⟩:=act
 exact ⟨k,⟨m,hm,advance hs (by omega) up,hk⟩,by simp [grant]⟩
theorem next_readyL (h : inv w .readyL s k) (act : (plan.rule .readyL).holds s t r) :
  ∃ k', inv w r t k' ∧ hit (site w) .readyL + k' ≤ k + grant Tag.entry (fee w) .readyL := by
 simp only [plan,rule,Rule.holds,List.mem_cons,List.not_mem_nil,or_false] at act
 obtain ⟨m,hm,hs,hk⟩:=h
 obtain ⟨rfl,up⟩:=act
 exact ⟨k,⟨m,hm,hs.preserve up,hk⟩,by simp [grant]⟩
theorem next_endL (h : inv w .endL s k) (act : (plan.rule .endL).holds s t r) :
   ∃ k', inv w r t k' ∧ hit (site w) .endL + k' ≤ k + grant Tag.entry (fee w) .endL := by
 simp only [plan,rule,Rule.holds] at act
 obtain ⟨m,hm,hs,hk⟩:=h
 obtain ⟨dst,up⟩:=act
 have eq : s.getReg .x29 = -1:=hs.1
 have ht:=hs.preserve (t:=t) (fun z _=>up z)
 rw [hs.2,eq,(test (i:=m) (by omega)).1] at dst
 refine ⟨amount w m 64,?_,?_⟩
 · cases m with
   | zero =>
     change r = .mid at dst
     subst r
     exact ⟨rfl,ht.1⟩
   | succ m =>
     change r = .bodyL at dst
     subst r
     exact ⟨m,by omega,ht,rfl⟩
 simp [grant,payL,hk]
theorem next_startH (h : inv w .startH s k) (act : (plan.rule .startH).holds s t r) :
   ∃ k', inv w r t k' ∧ hit (site w) .startH + k' ≤ k + grant Tag.entry (fee w) .startH := by
 simp only [plan,rule,Rule.holds] at act
 obtain ⟨hk,hs⟩:=h
 obtain ⟨rfl,up⟩:=act
 refine ⟨k,⟨63,by decide,⟨?_,?_⟩,hk⟩,by simp [grant]⟩
 · rw [sentinel,up,if_neg (by decide : Reg.x6 ≠ Reg.x29)]; exact hs
 rw [up,if_pos rfl]
 change (63 : Word)=value (63+1)
 decide +kernel
theorem next_bodyH (h : inv w .bodyH s k) (act : (plan.rule .bodyH).holds s t r) :
  ∃ k', inv w r t k' ∧ hit (site w) .bodyH + k' ≤ k + grant Tag.entry (fee w) .bodyH := by
 simp only [plan,rule,Rule.holds,List.mem_cons,List.not_mem_nil,or_false] at act
 obtain ⟨m,hm,hs,hk⟩:=h
 obtain ⟨dst,up⟩:=act
 rcases dst with rfl|rfl <;> exact ⟨k,⟨m,hm,hs.preserve up,hk⟩,by simp [grant]⟩
theorem next_decH (h : inv w .decH s k) (act : (plan.rule .decH).holds s t r) :
  ∃ k', inv w r t k' ∧ hit (site w) .decH + k' ≤ k + grant Tag.entry (fee w) .decH := by
 simp only [plan,rule,Rule.holds] at act
 obtain ⟨m,hm,hs,hk⟩:=h
 obtain ⟨rfl,up⟩:=act
 exact ⟨k,⟨m,hm,advance hs (by omega) up,hk⟩,by simp [grant]⟩
theorem next_readyH (h : inv w .readyH s k) (act : (plan.rule .readyH).holds s t r) :
  ∃ k', inv w r t k' ∧ hit (site w) .readyH + k' ≤ k + grant Tag.entry (fee w) .readyH := by
 simp only [plan,rule,Rule.holds,List.mem_cons,List.not_mem_nil,or_false] at act
 obtain ⟨m,hm,hs,hk⟩:=h
 obtain ⟨rfl,up⟩:=act
 exact ⟨k,⟨m,hm,hs.preserve up,hk⟩,by simp [grant]⟩
theorem next_endH (h : inv w .endH s k) (act : (plan.rule .endH).holds s t r) :
   ∃ k', inv w r t k' ∧ hit (site w) .endH + k' ≤ k + grant Tag.entry (fee w) .endH := by
 simp only [plan,rule,Rule.holds] at act
 obtain ⟨m,hm,hs,hk⟩:=h
 obtain ⟨dst,up⟩:=act
 have eq : s.getReg .x29 = -1:=hs.1
 have ht:=hs.preserve (t:=t) (fun z _=>up z)
 rw [hs.2,eq,(test (i:=m) (by omega)).2] at dst
 refine ⟨amount w 0 m,?_,?_⟩
 · cases m with
   | zero =>
     change r = .late at dst
     subst r
     exact ⟨rfl,ht.1⟩
   | succ m =>
     change r = .bodyH at dst
     subst r
     exact ⟨m,by omega,ht,rfl⟩
 simp [grant,payH,hk]
theorem next_mid (h : inv w .mid s k) (act : (plan.rule .mid).holds s t r) :
   ∃ k', inv w r t k' ∧ hit (site w) .mid + k' ≤ k + grant Tag.entry (fee w) .mid := by
 simp only [plan,rule,Rule.holds,List.mem_cons,List.not_mem_nil,or_false] at act
 obtain ⟨hk,hs⟩:=h
 obtain ⟨dst,up⟩:=act
 rcases dst with rfl|rfl|rfl
 · exact ⟨k,⟨hk,(up _ rfl).trans hs⟩,by simp [grant]⟩
 · exact ⟨k,⟨hk,(up _ rfl).trans hs⟩,by simp [grant]⟩
 exact ⟨0,rfl,by simp [grant]⟩
theorem next_late (h : inv w .late s k) (act : (plan.rule .late).holds s t r) :
   ∃ k', inv w r t k' ∧ hit (site w) .late + k' ≤ k + grant Tag.entry (fee w) .late := by
 simp only [plan,rule,Rule.holds,List.mem_cons,List.not_mem_nil,or_false] at act
 obtain ⟨hk,hs⟩:=h
 obtain ⟨dst,up⟩:=act
 rcases dst with rfl|rfl|rfl
 · exact ⟨k,⟨hk,(up _ rfl).trans hs⟩,by simp [grant]⟩
 · exact ⟨k,⟨hk,(up _ rfl).trans hs⟩,by simp [grant]⟩
 exact ⟨0,rfl,by simp [grant]⟩
theorem next_finish (h : inv w .finish s k) (act : (plan.rule .finish).holds s t r) :
   ∃ k', inv w r t k' ∧ hit (site w) .finish + k' ≤ k + grant Tag.entry (fee w) .finish := by
 simp only [plan,rule,Rule.holds,List.mem_cons,List.not_mem_nil,or_false] at act
 obtain ⟨hk,hs⟩:=h
 obtain ⟨dst,up⟩:=act
 rcases dst with rfl|rfl
 · exact ⟨0,rfl,by simp [grant,payEnd,hk]⟩
 exact ⟨0,⟨rfl,(up _ rfl).trans hs⟩,by simp [grant,payEnd,hk]⟩
theorem next (h : inv w q s k) (act : (plan.rule q).holds s t r) :
  ∃ k', inv w r t k' ∧ hit (site w) q + k' ≤ k + grant .entry (fee w) q := by
 cases q
 case outside=>exact next_outside h act
 case prime=>exact next_prime h act
 case warm=>exact next_warm h act
 case entry=>exact next_entry h act
 case lead=>exact next_lead h act
 case startL=>exact next_startL h act
 case bodyL=>exact next_bodyL h act
 case decL=>exact next_decL h act
 case readyL=>exact next_readyL h act
 case endL=>exact next_endL h act
 case startH=>exact next_startH h act
 case bodyH=>exact next_bodyH h act
 case decH=>exact next_decH h act
 case readyH=>exact next_readyH h act
 case endH=>exact next_endH h act
 case mid=>exact next_mid h act
 case late=>exact next_late h act
 case finish=>exact next_finish h act
def account (w : Which) : Account plan (site w) .entry (fee w):=⟨inv w,paid,next⟩
theorem per_layer {im : Image} (code : im.code=verifyImage.code)
    (h : Hash) (fuel : Nat) (s : MachineState) (entry : s.pc=4096) :
    let v:=seen h im fuel s
    v.count 0x2854 ≤ 33 * v.count 0x2748∧v.count 0x29f0 ≤ 64 * v.count 0x2748 ∧
      v.count 0x3364 ≤ v.count 0x2748:=by
  have hr : Ready s:=by intro e; rw [entry] at e; contradiction
  have init (w) : (account w).inv (plan.mark s.pc) s 0:=by rw [entry]; rfl
  have low:=Scale.bound plan code checked 0x2854 rfl 0x2748 entry_at
    (account .low) h fuel s hr 0 (init _)
  have high:=Scale.bound plan code checked 0x29f0 rfl 0x2748 entry_at
    (account .high) h fuel s hr 0 (init _)
  have last:=Scale.bound plan code checked 0x3364 rfl 0x2748 entry_at
    (account .endLayer) h fuel s hr 0 (init _)
  simpa only [fee,amount,zero_add,one_mul] using And.intro low (And.intro high last)
end A156.Clock.Layer
end
section
namespace A156.DirectMeter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp A156.Images
def pending : List (Nat × Nat) :=
 [(0x260c,5),
  (0x2748,4),
  (0x2904,36),
  (0x2944,36),
  (0x2a68,2145),
  (0x2a8c,44),
  (0x2b00,2035),
  (0x2b24,42),
  (0x2b58,28),
  (0x2bb4,58),
  (0x2ce4,28),
  (0x3184,29)]
def Twelve (v : List Nat) : Prop :=
 ∀ a k,(a,k) ∈ pending→ v.count a ≤ k
theorem sixteen_from_twelve {im : Image} (code : im.code=verifyImage.code)
    (h : Hash) (fuel : Nat) (s : MachineState) (entry : s.pc=4096)
    (caps : Twelve (seen h im fuel s)) : Bounded remaining (seen h im fuel s):=by
  have count:=caps 0x2748 4 (by decide)
  obtain ⟨l,u,e⟩:=Clock.Layer.per_layer code h fuel s entry
  intro i hi
  simp only [remaining,rows,List.take_succ_cons,List.take_zero,List.mem_cons,List.not_mem_nil,
    or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Clock.Ring.forward code h fuel s entry
  · exact Clock.Ring.backward code h fuel s entry
  · exact caps 0x260c 5 (by decide)
  · exact l.trans (Nat.mul_le_mul_left 33 count)
  · exact caps 0x2904 36 (by decide)
  · exact caps 0x2944 36 (by decide)
  · exact u.trans (Nat.mul_le_mul_left 64 count)
  · exact caps 0x2a68 2145 (by decide)
  · exact caps 0x2a8c 44 (by decide)
  · exact caps 0x2b00 2035 (by decide)
  · exact caps 0x2b24 42 (by decide)
  · exact caps 0x2b58 28 (by decide)
  · exact caps 0x2bb4 58 (by decide)
  · exact caps 0x2ce4 28 (by decide)
  · exact caps 0x3184 29 (by decide)
  · exact e.trans count
theorem verification12 (sub : Submission)
  (code : (sub.image .verify).code=verifyImage.code)
  (caps : ∀ h x,Twelve (visits sub h x))
  (blocks : ∀ h x,(evalWithAnswerFn h (sub.run .verify x)).compressions ≤ 2247) :
  sub.VerificationCycles 548000:=by
 refine verification16 sub code ?_ blocks
 intro h x
 exact sixteen_from_twelve code h CYCLE_LIMIT _ (entry_pc sub x) (caps h x)
end A156.DirectMeter
end

