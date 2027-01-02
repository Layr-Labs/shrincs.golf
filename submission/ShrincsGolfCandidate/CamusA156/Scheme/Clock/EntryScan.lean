-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Security.ControlSuccs
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.DirectMeter
import ShrincsGolfCandidate.Upstream.Rv64Machine
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.OwnerSite
set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxHeartbeats 6000000
set_option maxRecDepth 36000
section
namespace A156.EntryReads
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter A156.Yukon
open A156.Clock A156.Clock.Ratio A156.Clock.Local A156.Clock.Local.Data
open ShrincsGolfCandidate.M167_2832.Machine.Rv
namespace LayerConst
inductive Tag
 | out | l1 | l2 | l3 | l4 | l5 | l6 | l7 | loop | t6tmp | t6set
 deriving DecidableEq,Repr
def mark (p : Word) : Tag :=
 let a:=p.toNat
 if a=0x2704 then .l1
 else if a=0x2708 then .l2
 else if a=0x270c then .l3
 else if a=0x2710 then .l4
 else if 0x2714 ≤ a∧a ≤ 0x2724 then .l5
 else if a=0x2728 then .l6
 else if a=0x272c then .l7
 else if 0x2730 ≤ a∧a ≤ 0x3364 then
  if (0x29f8 ≤ a∧a ≤ 0x2fc0)∨(0x31e4 ≤ a∧a ≤ 0x31f0) then .t6tmp
  else if a=0x31f4∨a=0x2fc4 then .t6set
  else .loop
 else if 0x3b0c ≤ a ∧ a < 0x4000 then .t6tmp
 else .out
def rule : Tag→ Rule Tag
 | .out => .pass [] [.out,.l1]
 | .l1 => .alu .x10 .add (.imm (luiVal (BitVec.ofNat 20 1))) (.imm 0) .l2
 | .l2 => .alu .x10 (.w .add) (.reg .x10) (.imm (signExtend12 (BitVec.ofNat 12 0x1a8))) .l3
 | .l3 => .alu .x19 .add (.reg .x2) (.reg .x10) .l4
 | .l4 => .alu .x20 .add (.reg .x0) (.imm (signExtend12 (BitVec.ofNat 12 0x30))) .l5
 | .l5 => .pass [.x19,.x20] [.l5,.l6]
 | .l6 => .alu .x31 .add (.reg .x0) (.imm (signExtend12 (BitVec.ofNat 12 1))) .l7
 | .l7 => .alu .x27 .add (.reg .x0) (.imm (signExtend12 (BitVec.ofNat 12 0x18))) .loop
 | .loop => .pass [.x19,.x20,.x27,.x31] [.loop,.t6tmp,.t6set,.out]
 | .t6tmp => .pass [.x19,.x20,.x27] [.t6tmp,.t6set,.out]
 | .t6set => .alu .x31 .add (.reg .x0) (.imm (signExtend12 (BitVec.ofNat 12 1))) .loop
def plan : Plan Tag:=⟨mark,rule⟩
theorem checked : Scale.scan plan 4096 verifyImage.code=true:=by decide +kernel
def inv : Tag→ MachineState→ Nat→ Prop
 | .out,_,_=>True
 | .l1,_,_=>True
 | .l2,s,_=>s.getReg .x10=word 0x1000
 | .l3,s,_=>s.getReg .x10=word 0x11a8∧s.pc=word 0x270c
 | .l4,s,_=>s.getReg .x19=word 0xfef598
 | .l5,s,_=>s.getReg .x19=word 0xfef598∧s.getReg .x20=word 0x30
 | .l6,s,_=>s.getReg .x19=word 0xfef598∧s.getReg .x20=word 0x30
 | .l7,s,_=>s.getReg .x19=word 0xfef598∧s.getReg .x20=word 0x30∧s.getReg .x31=1
 | .loop,s,_=>s.getReg .x19=word 0xfef598∧s.getReg .x20=word 0x30 ∧
          s.getReg .x27=word 0x18∧s.getReg .x31=1
 | .t6tmp,s,_=>s.getReg .x19=word 0xfef598∧s.getReg .x20=word 0x30 ∧
          s.getReg .x27=word 0x18
 | .t6set,s,_=>s.getReg .x19=word 0xfef598∧s.getReg .x20=word 0x30 ∧
          s.getReg .x27=word 0x18
theorem holds (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2738)
   (h : Hash) {s : MachineState} {layer : Nat}
   (hr : Reach h verifyImage (Data.start key sign m pk sig) s layer) :
   inv (mark s.pc) s layer:=by
 have pc0 : (Data.start key sign m pk sig).pc=4096 :=
   entry_pc (submitted (impl key sign verifyImage)) (m,pk,sig)
 refine reach_plan_inv plan checked inv rfl pc0 (by rw [pc0]; trivial) ?_ hr
 intro u t _ hru hu act
 dsimp only [plan] at hu act ⊢
 cases hq : mark u.pc <;>
   simp only [rule,hq,Rule.holds,List.mem_cons,List.not_mem_nil,or_false] at act hu
 case out =>
   rcases act.1 with hm | hm <;> (rw [hm]; trivial)
 case l1 =>
   rw [act.1]; dsimp only [inv]
   rw [act.2 .x10,if_pos rfl,Src.eval,Src.eval]; decide
 case l2 =>
   rw [act.1]; dsimp only [inv]
   refine ⟨?_,?_⟩
   · rw [act.2 .x10,if_pos rfl,Src.eval,Src.eval,hu]; decide
   · have hmt : mark t.pc = .l3:=act.1
     unfold mark at hmt; dsimp only at hmt
     split at hmt
     · cases hmt
     · split at hmt
       · cases hmt
       · split at hmt
         · next he=>exact BitVec.eq_of_toNat_eq he
         · repeat (split at hmt <;> try cases hmt)
 case l3 =>
   rw [act.1]; dsimp only [inv]
   have hsp : u.getReg .x2=word 0xfee3f0:=sp_main key sign m pk sig h hru (by rw [hu.2]; decide)
   rw [act.2 .x19,if_pos rfl,Src.eval,Src.eval,hsp,hu.1]; decide
 case l4 =>
   rw [act.1]; dsimp only [inv]
   refine ⟨?_,?_⟩
   · rw [act.2 .x19,if_neg (by decide)]; exact hu
   · rw [act.2 .x20,if_pos rfl,Src.eval,Src.eval,show u.getReg .x0=0 from rfl]; decide
 case l5 =>
   rcases act.1 with hm | hm <;>
     (rw [hm]; exact ⟨(act.2 .x19 (by simp)).trans hu.1,(act.2 .x20 (by simp)).trans hu.2⟩)
 case l6 =>
   rw [act.1]; dsimp only [inv]
   refine ⟨?_,?_,?_⟩
   · rw [act.2 .x19,if_neg (by decide)]; exact hu.1
   · rw [act.2 .x20,if_neg (by decide)]; exact hu.2
   · rw [act.2 .x31,if_pos rfl,Src.eval,Src.eval,show u.getReg .x0=0 from rfl]; decide
 case l7 =>
   rw [act.1]; dsimp only [inv]
   refine ⟨?_,?_,?_,?_⟩
   · rw [act.2 .x19,if_neg (by decide)]; exact hu.1
   · rw [act.2 .x20,if_neg (by decide)]; exact hu.2.1
   · rw [act.2 .x27,if_pos rfl,Src.eval,Src.eval,show u.getReg .x0=0 from rfl]; decide
   · rw [act.2 .x31,if_neg (by decide)]; exact hu.2.2
 case loop =>
   rcases act.1 with hm | hm | hm | hm
   · rw [hm]; exact ⟨(act.2 .x19 (by simp)).trans hu.1, (act.2 .x20 (by simp)).trans hu.2.1,
       (act.2 .x27 (by simp)).trans hu.2.2.1,(act.2 .x31 (by simp)).trans hu.2.2.2⟩
   · rw [hm]; exact ⟨(act.2 .x19 (by simp)).trans hu.1, (act.2 .x20 (by simp)).trans hu.2.1,
       (act.2 .x27 (by simp)).trans hu.2.2.1⟩
   · rw [hm]; exact ⟨(act.2 .x19 (by simp)).trans hu.1, (act.2 .x20 (by simp)).trans hu.2.1,
       (act.2 .x27 (by simp)).trans hu.2.2.1⟩
   · rw [hm]; trivial
 case t6tmp =>
   rcases act.1 with hm | hm | hm
   · rw [hm]; exact ⟨(act.2 .x19 (by simp)).trans hu.1, (act.2 .x20 (by simp)).trans hu.2.1,
       (act.2 .x27 (by simp)).trans hu.2.2⟩
   · rw [hm]; exact ⟨(act.2 .x19 (by simp)).trans hu.1, (act.2 .x20 (by simp)).trans hu.2.1,
       (act.2 .x27 (by simp)).trans hu.2.2⟩
   · rw [hm]; trivial
 case t6set =>
   rw [act.1]; dsimp only [inv]
   refine ⟨?_,?_,?_,?_⟩
   · rw [act.2 .x19,if_neg (by decide)]; exact hu.1
   · rw [act.2 .x20,if_neg (by decide)]; exact hu.2.1
   · rw [act.2 .x27,if_neg (by decide)]; exact hu.2.2
   · rw [act.2 .x31,if_pos rfl,Src.eval,Src.eval,show u.getReg .x0=0 from rfl]; decide
end LayerConst
theorem layer_regs (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2738)
   (h : Hash) {s : MachineState} {layer : Nat}
   (hr : Reach h verifyImage (Data.start key sign m pk sig) s layer)
   (hl : 0x2730 ≤ s.pc.toNat∧s.pc.toNat ≤ 0x3364) :
   s.getReg .x19=word 0xfef598∧s.getReg .x20=word 0x30∧s.getReg .x27=word 0x18:=by
 have hi:=LayerConst.holds key sign m pk sig h hr
 unfold LayerConst.mark at hi
 have h1 : s.pc.toNat ≠ 0x2704:=by omega
 have h2 : s.pc.toNat ≠ 0x2708:=by omega
 have h3 : s.pc.toNat ≠ 0x270c:=by omega
 have h4 : s.pc.toNat ≠ 0x2710:=by omega
 have h5 : ¬ (0x2714 ≤ s.pc.toNat∧s.pc.toNat ≤ 0x2724):=by omega
 have h6 : s.pc.toNat ≠ 0x2728:=by omega
 have h7 : s.pc.toNat ≠ 0x272c:=by omega
 simp only [h1,h2,h3,h4,h5,h6,h7,hl,and_self,↓reduceIte] at hi
 split at hi
 · exact hi
 · split at hi
   · exact hi
   · exact ⟨hi.1,hi.2.1,hi.2.2.1⟩
end A156.EntryReads
end
section
namespace A156.Clock.Local.Split
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter
open A156.Clock.Ratio ShrincsGolfCandidate.M167_2832.Machine.Rv
inductive Tag | outside | enter | front | seed | lower | subL | cmpL | sum | halve |
 choose | upper | restore | subH | cmpH
deriving DecidableEq,Repr
def mark (p : Word) : Tag :=
 let n:=p.toNat
 if p=0x2748 then .enter
 else if p=0x28f8 then .seed
 else if 0x2748 < n∧n < 0x28f8 then .front
 else if n=0x28fc then .lower
 else if n=0x2900 then .subL
 else if n=0x2904 then .cmpL
 else if n=0x2908 then .sum
 else if n=0x290c then .halve
 else if 0x2910 ≤ n∧n ≤ 0x2934 then .choose
 else if n=0x2938 then .upper
 else if n=0x293c then .restore
 else if n=0x2940 then .subH
 else if n=0x2944 then .cmpH
 else .outside
def rule : Tag→ Rule Tag
| .outside => .pass [] [.outside,.enter]
| .enter => .pass [] [.front]
| .front => .pass [] [.front,.seed,.outside]
| .seed => .pass [.x17,.x15,.x31] [.sum]
| .lower => .alu .x17 .add (.reg .x12) (.imm 0) .subL
| .subL => .alu .x5 (.w .sub) (.reg .x15) (.reg .x12) .cmpL
| .cmpL => .branch .geu .x31 .x5 .outside .sum
| .sum => .alu .x12 .add (.reg .x15) (.reg .x17) .halve
| .halve => .alu .x12 (.w .srl) (.reg .x12) (.imm 1) .choose
| .choose => .pass [.x17,.x15,.x31,.x12] [.choose,.lower,.upper]
| .upper => .alu .x15 .add (.reg .x12) (.imm 0) .restore
| .restore => .pass [.x17,.x15,.x31] [.subH]
| .subH => .alu .x5 (.w .sub) (.reg .x15) (.reg .x17) .cmpH
| .cmpH => .branch .ltu .x31 .x5 .sum .outside
def plan : Plan Tag:=⟨mark,rule⟩
end A156.Clock.Local.Split
end
section
namespace A156.Clock.Local.Split
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter
open A156.Clock.Ratio ShrincsGolfCandidate.M167_2832.Machine.Rv
theorem checked : Scale.scan plan 4096 verifyImage.code=true:=by decide +kernel
end A156.Clock.Local.Split
end
section
namespace A156.Clock.Local.Split
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter
open A156.Clock.Ratio ShrincsGolfCandidate.M167_2832.Machine.Rv
variable {a b k : Nat}
def Window (lo hi ticks : Nat):=hi ≤ 512∧lo+2 ≤ hi∧hi-lo ≤ 2^ticks
def Narrow (lo hi ticks : Nat) :=
 hi ≤ 512∧lo < hi∧0 < ticks∧hi-lo ≤ 2^(ticks-1)
theorem narrow (h : Window a b k) :
  Narrow ((b+a)/2) b k∧Narrow a ((b+a)/2) k:=by
 unfold Window at h
 cases k with
 | zero=>simp only [pow_zero] at h; omega
 | succ k =>
  rw [pow_succ] at h
  simp only [Narrow,Nat.add_sub_cancel]
  omega
theorem trunc (n : Nat) : (word n).truncate 32=BitVec.ofNat 32 n :=
 BitVec.setWidth_ofNat_of_le (by decide) n
theorem extend (n : Nat) (h : n ≤ 512) : (BitVec.ofNat 32 n).signExtend 64=word n:=by
 have hn : n < 2^32:=by omega
 have hm : (BitVec.ofNat 32 n).msb=false:=by
  rw [BitVec.msb_eq_false_iff_two_mul_lt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn]
  omega
 rw [BitVec.signExtend_eq_setWidth_of_msb_false hm]
 exact BitVec.setWidth_ofNat_of_le_of_lt (by decide) hn
theorem subword (h : Narrow a b k) :
  BinOp.eval (.w .sub) (word b) (word a)=word (b-a):=by
 unfold Narrow at h
 rw [BinOp.eval,trunc,trunc,wordResult,
  BitVec.ofNat_sub_ofNat_of_le b a (by omega) (by omega)]
 exact extend _ (by omega)
theorem shift (n : Nat) (h : n ≤ 1024) :
  BinOp.eval (.w .srl) (word n) 1=word (n/2):=by
 have hn : n < 2^32:=by omega
 have ht : n/2 < 2^32:=by omega
 have base : BitVec.ofNat 32 n >>> 1=BitVec.ofNat 32 (n/2):=by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn,
   Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ht]
 rw [BinOp.eval,trunc,wordResult]
 change (BitVec.ofNat 32 n >>> 1).signExtend 64=_
 rw [base]
 exact extend _ (by omega)
theorem cmp (h : Narrow a b k) :
  CmpOp.ltu.eval 1 (word (b-a))=decide (1 < b-a):=by
 unfold Narrow at h
 change decide ((1 : Word).toNat < (word (b-a)).toNat)=_
 unfold word
 rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show b-a < 2^64 by omega)]
 rfl
end A156.Clock.Local.Split
end
section
namespace A156.Clock.Local.Split
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter
open A156.Clock.Ratio ShrincsGolfCandidate.M167_2832.Machine.Rv
def Seed (s : MachineState) :=
 s.getReg .x17=0∧s.getReg .x31=1 ∧
 2 ≤ (s.getReg .x15).toNat∧(s.getReg .x15).toNat ≤ 512
def slab : Slice plan where
 outside := .outside
 enter := .enter
 need q _ s:=q = .seed→ Seed s
 at_entry pc:=by simp [plan,mark,ite_eq_iff]
 at_branch:=by decide +kernel
 reads s l obs:=by
  intro he
  simp [plan,mark,ite_eq_iff] at he
  exact obs.split he.2
def site (b : Bool):=if b then Tag.cmpH else .cmpL
def price (b : Bool):=if b then 0x2944 else 0x2904
def pol (b : Bool):=slab.policy (site b) (fun _=>9)
def Frame (s : MachineState) (lo hi : Nat) :=
 s.getReg .x17=word lo∧s.getReg .x15=word hi∧s.getReg .x31=1
def History (s : MachineState) (k : Nat) :=
 ∃ a b,Narrow a b k∧Frame s a b∧s.getReg .x5=word (b-a)
def inv (q : Tag) (_l : Nat) (s : MachineState) (k : Nat) :=
 match q with
 | .outside | .enter=>k=0
 | .front | .seed=>k=9
 | .sum => ∃ a b,Window a b k∧Frame s a b
 | .halve => ∃ a b,Window a b k∧Frame s a b∧s.getReg .x12=word (b+a)
 | .choose | .lower | .upper => ∃ a b,Window a b k∧Frame s a b ∧
   s.getReg .x12=word ((b+a)/2)
 | .subL => ∃ a b,Narrow a b k∧Frame s a b∧s.getReg .x12=word a
 | .restore | .subH => ∃ a b,Narrow a b k∧Frame s a b
 | .cmpL | .cmpH=>History s k
variable {d : Bool} {s t : MachineState} {a b l k : Nat} {q r : Tag}
theorem Frame.keep (h : Frame s a b)
  (up : ∀ z,z=Reg.x17∨z=Reg.x15∨z=Reg.x31→ t.getReg z=s.getReg z) :
  Frame t a b :=
 ⟨(up _ (.inl rfl)).trans h.1,(up _ (.inr (.inl rfl))).trans h.2.1,
  (up _ (.inr (.inr rfl))).trans h.2.2⟩
theorem paid (h : inv q l s k) (_ : (pol d).require q l s) :
   (pol d).debit q l ≤ k + (pol d).refill q l:=by
 apply Nat.le_add_right_of_le
 change hit (site d) q ≤ k
 by_cases he : q=site d
 · subst q
   have good : History s k:=by cases d <;> exact h
   obtain ⟨a,b,ok,_⟩:=good
   simp only [hit,if_true]; exact ok.2.2.1
 simp [hit,he]
theorem advance (st : History s k) (up : ∀ z,t.getReg z=s.getReg z)
   (dst : r=if CmpOp.ltu.eval (s.getReg .x31) (s.getReg .x5) then .sum else .outside)
   (d : Bool) (q : Tag) (l : Nat) :
   ∃ k', inv r ((pol d).move q l s) t k' ∧
     (pol d).debit q l + k' ≤ k + (pol d).refill q l := by
 obtain ⟨a,b,ok,st,hx⟩:=st
 have cost : (pol d).debit q l ≤ 1:=by
   change hit (site d) q ≤ 1
   unfold hit
   split <;> decide
 rw [st.2.2,hx,cmp ok] at dst
 simp only [decide_eq_true_eq] at dst
 obtain ⟨hb,_,hk,gap⟩:=ok
 split at dst
 · subst r
   exact ⟨k-1,⟨a,b,⟨hb,by omega,gap⟩,st.keep (fun z _=>up z)⟩,by omega⟩
 subst r
 exact ⟨0,rfl,by omega⟩
end A156.Clock.Local.Split
end
section
namespace A156.Clock.Local.Split
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter
open A156.Clock.Ratio ShrincsGolfCandidate.M167_2832.Machine.Rv
variable {d : Bool} {s t : MachineState} {l k : Nat} {q r : Tag}
theorem next (h : inv q l s k) (read : (pol d).require q l s)
   (act : (plan.rule q).holds s t r) :
   ∃ k', inv r ((pol d).move q l s) t k' ∧
     (pol d).debit q l + k' ≤ k + (pol d).refill q l := by
 cases q
 all_goals simp only [plan,rule,Rule.holds,List.mem_cons,List.not_mem_nil,or_false] at act
 case outside =>
   rcases act.1 with rfl|rfl <;> exact ⟨0,rfl,by cases d <;> simp [pol,Slice.policy,slab,site,hit]⟩
 case enter =>
   obtain ⟨rfl,_⟩:=act
   exact ⟨9,rfl,by cases d <;> simp [pol,Slice.policy,slab,site,hit]⟩
 case front =>
   change k=9 at h
   rcases act.1 with rfl|rfl|rfl
   · exact ⟨k,h,by cases d <;> simp [pol,Slice.policy,slab,site,hit]⟩
   · exact ⟨k,h,by cases d <;> simp [pol,Slice.policy,slab,site,hit]⟩
   exact ⟨0,rfl,by cases d <;> simp [pol,Slice.policy,slab,site,hit]⟩
 case seed =>
   obtain ⟨rfl,up⟩:=act
   change k=9 at h
   subst k
   obtain ⟨z,o,lo,hi⟩:=read rfl
   have st : Frame s 0 (s.getReg .x15).toNat:=by
     refine ⟨z,?_,o⟩
     simp [word]
   exact ⟨9,⟨0,_,⟨hi,lo,by simpa using hi⟩,st.keep up⟩,by cases d <;> simp [pol,Slice.policy,slab,site,hit]⟩
 case sum =>
   obtain ⟨rfl,up⟩:=act
   obtain ⟨a,b,ok,st⟩:=h
   have st' : Frame t a b := ⟨(up _).trans st.1, (up _).trans st.2.1, (up _).trans st.2.2⟩
   refine ⟨k,⟨a,b,ok,st',?_⟩,by cases d <;> simp [pol,Slice.policy,slab,site,hit]⟩
   rw [up,if_pos rfl,Src.eval,Src.eval,st.1,st.2.1]
   exact BitVec.ofNat_add_ofNat b a
 case halve =>
   obtain ⟨rfl,up⟩:=act
   obtain ⟨a,b,ok,st,sm⟩:=h
   have st' : Frame t a b := ⟨(up _).trans st.1, (up _).trans st.2.1, (up _).trans st.2.2⟩
   refine ⟨k,⟨a,b,ok,st',?_⟩,by cases d <;> simp [pol,Slice.policy,slab,site,hit]⟩
   rw [up,if_pos rfl,Src.eval,sm]
   unfold Window at ok
   exact shift _ (by omega)
 case choose =>
   obtain ⟨a,b,ok,st,mid⟩:=h
   obtain ⟨dst,up⟩:=act
   have st' : Frame t a b := st.keep (by
     intro z hz
     exact up z (by rcases hz with rfl|rfl|rfl <;> simp))
   have mid' := (up _ (.inr (.inr (.inr rfl)))).trans mid
   rcases dst with rfl|rfl|rfl <;> exact ⟨k,⟨a,b,ok,st',mid'⟩,by cases d <;> simp [pol,Slice.policy,slab,site,hit]⟩
 case lower =>
   obtain ⟨rfl,up⟩:=act
   obtain ⟨a,b,ok,st,mid⟩:=h
   have lo : t.getReg .x17=word ((b+a)/2):=by
     rw [up,if_pos rfl]
     change s.getReg .x12 + 0=_
     rw [add_zero,mid]
   have st' : Frame t ((b+a)/2) b :=
     ⟨lo,(up _).trans st.2.1,(up _).trans st.2.2⟩
   exact ⟨k,⟨_,b,(narrow ok).1,st',(up _).trans mid⟩,by cases d <;> simp [pol,Slice.policy,slab,site,hit]⟩
 case upper =>
   obtain ⟨rfl,up⟩:=act
   obtain ⟨a,b,ok,st,mid⟩:=h
   have hi : t.getReg .x15=word ((b+a)/2):=by
     rw [up,if_pos rfl]
     change s.getReg .x12 + 0=_
     rw [add_zero,mid]
   have st' : Frame t a ((b+a)/2) :=
     ⟨(up _).trans st.1,hi,(up _).trans st.2.2⟩
   exact ⟨k,⟨a,_,(narrow ok).2,st'⟩,by cases d <;> simp [pol,Slice.policy,slab,site,hit]⟩
 case restore =>
   obtain ⟨rfl,up⟩:=act
   obtain ⟨a,b,ok,st⟩:=h
   exact ⟨k,⟨a,b,ok,st.keep up⟩,by cases d <;> simp [pol,Slice.policy,slab,site,hit]⟩
 case subL =>
   obtain ⟨rfl,up⟩:=act
   obtain ⟨a,b,ok,st,mid⟩:=h
   have st' : Frame t a b := ⟨(up _).trans st.1, (up _).trans st.2.1, (up _).trans st.2.2⟩
   refine ⟨k,⟨a,b,ok,st',?_⟩,by cases d <;> simp [pol,Slice.policy,slab,site,hit]⟩
   rw [up,if_pos rfl,Src.eval,Src.eval,st.2.1,mid]
   exact subword ok
 case subH =>
   obtain ⟨rfl,up⟩:=act
   obtain ⟨a,b,ok,st⟩:=h
   have st' : Frame t a b := ⟨(up _).trans st.1, (up _).trans st.2.1, (up _).trans st.2.2⟩
   refine ⟨k,⟨a,b,ok,st',?_⟩,by cases d <;> simp [pol,Slice.policy,slab,site,hit]⟩
   rw [up,if_pos rfl,Src.eval,Src.eval,st.2.1,st.1]
   exact subword ok
 case cmpL =>
   obtain ⟨dst,up⟩:=act
   refine advance h up ?_ d .cmpL l
   rw [dst,CmpOp.eval,CmpOp.eval]
   cases (s.getReg .x31).ult (s.getReg .x5) <;> rfl
 case cmpH=>exact advance h act.2 act.1 d .cmpH l
def balance (d : Bool) : Balance (pol d):=⟨inv,paid,next⟩
theorem bound (d : Bool) {im : Image} (code : im.code=verifyImage.code)
    (h : Hash) (n : Nat) (s : MachineState) (pc : s.pc=4096) (obs : Disciplined h im s) :
    (seen h im n s).count (price d) ≤ 36:=by
  refine slab.bound (site d) (fun _=>9) _ ?_ checked (balance d) code h n s pc obs ?_
  · cases d <;> decide +kernel
  rfl
end A156.Clock.Local.Split
end
section
namespace A156.Clock.Local.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter
open A156.Clock.Ratio ShrincsGolfCandidate.M167_2832.Machine.Rv
inductive Tag | outside | enter | front | seed | body | dec | rest | test
deriving DecidableEq,Repr
def mark (p : Word) : Tag :=
 if p=0x2748 then .enter
 else if p=0x30cc then .seed
 else if 0x2748 < p.toNat∧p.toNat < 0x30cc  ∨ 0x3b0c ≤ p.toNat ∧ p.toNat < 0x4000 then .front
 else if p.toNat=0x3178 then .dec
 else if p.toNat=0x3184 then .test
 else if 0x3178 < p.toNat∧p.toNat < 0x3184 then .rest
 else if 0x30cc < p.toNat∧p.toNat < 0x3248 then .body
 else .outside
def rule : Tag→ Rule Tag
| .outside => .pass [] [.outside,.enter]
| .enter => .pass [] [.front]
| .front => .pass [] [.front,.seed,.outside]
| .seed => .pass [.x9] [.body]
| .body => .pass [.x9] [.body,.dec]
| .dec => .alu .x9 .add (.reg .x9) (.imm (-1)) .rest
| .rest => .pass [.x9] [.rest,.test]
| .test => .branch .eq .x9 .x0 .outside .body
def plan : Plan Tag:=⟨mark,rule⟩
theorem checked : Scale.scan plan 4096 verifyImage.code=true:=by decide +kernel
end A156.Clock.Local.Tree
end
section
namespace A156.Clock.Local.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter
open A156.Clock.Ratio ShrincsGolfCandidate.M167_2832.Machine.Rv
def fee (l):=height l - 2
def slab : Slice plan where
 outside := .outside
 enter := .enter
 need q l s:=q = .seed→ 1 ≤ (s.getReg .x9).toNat∧(s.getReg .x9).toNat ≤ fee l
 at_entry pc:=by simp [plan,mark,ite_eq_iff]
 at_branch:=by decide +kernel
 reads s l obs:=by
  intro he
  simp [plan,mark,ite_eq_iff] at he
  exact obs.tree he.2
def pol:=slab.policy .test fee
def inv (q : Tag) (l : Nat) (s : MachineState) (k : Nat) :=
 match q with
 | .outside | .enter=>k=0
 | .front | .seed=>k=fee l
 | .body | .dec => ∃ j,j < 8∧k=j+1∧s.getReg .x9=word (j+1)
 | .rest | .test => ∃ j,j < 8∧k=j+1∧s.getReg .x9=word j
variable {s t : MachineState} {l k : Nat} {q r : Tag}
theorem paid (h : inv q l s k) (_ : pol.require q l s) :
   pol.debit q l ≤ k + pol.refill q l:=by
 apply Nat.le_add_right_of_le
 change hit .test q ≤ k
 by_cases he : q = .test
 · subst q
   obtain ⟨j,_,rfl,_⟩:=h
   exact Nat.succ_le_succ (Nat.zero_le j)
 simp [hit,he]
theorem arithmetic : ∀ j : Fin 8,word (j.val+1) + (-1)=word j.val ∧
  CmpOp.eq.eval (word j.val) 0=decide (j.val=0):=by decide +kernel
theorem next (h : inv q l s k) (read : pol.require q l s)
   (act : (plan.rule q).holds s t r) :
   ∃ k', inv r (pol.move q l s) t k' ∧ pol.debit q l + k' ≤ k + pol.refill q l := by
 cases q <;> simp only [plan,rule,Rule.holds,List.mem_cons,List.not_mem_nil,or_false] at act
 case outside =>
   rcases act.1 with rfl|rfl <;> exact ⟨0,rfl,by simp [pol,Slice.policy,slab,hit]⟩
 case enter =>
   obtain ⟨rfl,_⟩:=act
   exact ⟨fee l,rfl,by simp [pol,Slice.policy,slab,hit]⟩
 case front =>
   change k=fee l at h
   rcases act.1 with rfl|rfl|rfl
   · exact ⟨k,h,by simp [pol,Slice.policy,slab,hit]⟩
   · exact ⟨k,h,by simp [pol,Slice.policy,slab,hit]⟩
   exact ⟨0,rfl,by simp [pol,Slice.policy,slab,hit]⟩
 case seed =>
   obtain ⟨rfl,up⟩:=act
   obtain ⟨lo,hi⟩:=read rfl
   change k=fee l at h
   have lim : fee l ≤ 8:=by unfold fee height; split <;> decide
   have z : t.getReg .x9=word (s.getReg .x9).toNat:=by rw [up _ rfl]; simp [word]
   have step : (s.getReg .x9).toNat - 1 + 1=(s.getReg .x9).toNat:=by omega
   exact ⟨(s.getReg .x9).toNat,⟨(s.getReg .x9).toNat - 1,by omega,step.symm,by rw [step]; exact z⟩,
     by simpa [pol,Slice.policy,slab,hit,h] using hi⟩
 case body =>
   obtain ⟨j,hj,hk,hs⟩:=h
   obtain ⟨dst,up⟩:=act
   rcases dst with rfl|rfl <;>
     exact ⟨k,⟨j,hj,hk,(up _ rfl).trans hs⟩,by simp [pol,Slice.policy,slab,hit]⟩
 case dec =>
   obtain ⟨j,hj,hk,hs⟩:=h
   obtain ⟨rfl,up⟩:=act
   refine ⟨k,⟨j,hj,hk,?_⟩,by simp [pol,Slice.policy,slab,hit]⟩
   rw [up,if_pos rfl,Src.eval,hs]
   exact (arithmetic ⟨j,hj⟩).1
 case rest =>
   obtain ⟨j,hj,hk,hs⟩:=h
   obtain ⟨dst,up⟩:=act
   rcases dst with rfl|rfl <;>
     exact ⟨k,⟨j,hj,hk,(up _ rfl).trans hs⟩,by simp [pol,Slice.policy,slab,hit]⟩
 case test =>
   obtain ⟨j,hj,hk,hs⟩:=h
   obtain ⟨dst,up⟩:=act
   have cmp : CmpOp.eq.eval (word j) 0=decide (j=0):=(arithmetic ⟨j,hj⟩).2
   rw [hs,show s.getReg Reg.x0=0 from rfl,cmp] at dst
   refine ⟨j,?_,by simp [pol,Slice.policy,slab,hit,hk,Nat.add_comm]⟩
   cases j with
   | zero =>
     change r = .outside at dst
     subst r
     rfl
   | succ j =>
     change r = .body at dst
     subst r
     exact ⟨j,by omega,rfl,(up _).trans hs⟩
def bal : Balance pol:=⟨inv,paid,next⟩
theorem bound {im : Image} (code : im.code=verifyImage.code)
    (h : Hash) (n : Nat) (s : MachineState) (pc : s.pc=4096) (obs : Disciplined h im s) :
    (seen h im n s).count 0x3184 ≤ 29:=by
  exact slab.bound .test fee 0x3184 rfl checked bal code h n s pc obs rfl
end A156.Clock.Local.Tree
end
section
namespace A156.Clock.Local.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter
open A156.Clock.Ratio ShrincsGolfCandidate.M167_2832.Machine.Rv
inductive Tag | before | init | live | inc | rest | test | after
deriving DecidableEq,Repr
def mark (p : Word) : Tag :=
 let a:=p.toNat
 if p=0x260c then .test
 else if a=0x2528 then .init
 else if a=0x25bc then .inc
 else if 0x25bc < a∧a < 0x260c then .rest
 else if 0x2528 < a∧a ≤ 0x26b8 then .live
 else if a=0x1000∨a=0x1004∨0x1010 ≤ a∧a < 0x1070 ∨
      0x10b4 ≤ a∧a < 0x2458∨0x251c ≤ a∧a < 0x2528∨0x34fc ≤ a∧a ≤ 0x3b08
      then .before
 else .after
def rule : Tag→ Rule Tag
| .before => .pass [] [.before,.init,.after]
| .init => .alu .x8 .add (.reg .x0) (.imm 0) .live
| .live => .pass [.x8] [.live,.inc]
| .inc => .alu .x8 .add (.reg .x8) (.imm 1) .rest
| .rest => .pass [.x8] [.rest,.test]
| .test => .branch .geu .x8 .x15 .after .live
| .after => .pass [] [.after]
def plan : Plan Tag:=⟨mark,rule⟩
theorem checked : Scale.scan plan 4096 verifyImage.code=true:=by decide +kernel
end A156.Clock.Local.Owner
end
section
namespace A156.Clock.Local.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter
open A156.Clock.Ratio ShrincsGolfCandidate.M167_2832.Machine.Rv
def policy : Policy plan where
 require q _ s:=q = .test→ (s.getReg .x15).toNat ≤ 5
 move _ l s:=follow l s
 debit q _:=hit .test q
 refill _ _:=0
theorem sound : Sound policy (observe 0x260c) zero:=by
 constructor
 intro s l obs
 refine ⟨fun he=>obs.owner ?_,rfl,observe_at (p:=plan) (tag:=.test) rfl s l,le_rfl⟩
 simpa [plan,mark,ite_eq_iff] using he
def inv (q : Tag) (_ : Nat) (s : MachineState) (k : Nat) :=
 match q with
 | .before | .init=>k=5
 | .live | .inc => ∃ j,j < 5∧s.getReg .x8=word j∧k+j=5
 | .rest | .test => ∃ j,j < 5∧s.getReg .x8=word (j+1)∧k+j=5
 | .after=>k=0
variable {s t : MachineState} {l k : Nat} {q r : Tag}
theorem paid (h : inv q l s k) (_ : policy.require q l s) :
   policy.debit q l ≤ k + policy.refill q l:=by
 by_cases he : q = .test
 · subst q
   obtain ⟨j,hj,_,hk⟩:=h
   change 1 ≤ k + 0
   omega
 simp [policy,hit,he]
theorem arithmetic : ∀ j : Fin 5,word j.val + 1=word (j.val + 1) ∧
 (word (j.val + 1)).toNat=j.val + 1:=by decide +kernel
theorem next (h : inv q l s k) (read : policy.require q l s)
   (act : (plan.rule q).holds s t r) :
   ∃ k', inv r (policy.move q l s) t k' ∧ policy.debit q l + k' ≤ k + policy.refill q l := by
 cases q <;> simp only [plan,rule,Rule.holds,List.mem_cons,List.not_mem_nil,or_false] at act
 case before =>
   change k=5 at h
   rcases act.1 with rfl|rfl|rfl
   · exact ⟨k,h,by simp [policy,hit]⟩
   · exact ⟨k,h,by simp [policy,hit]⟩
   exact ⟨0,rfl,by simp [policy,hit]⟩
 case init =>
   change k=5 at h
   obtain ⟨rfl,up⟩:=act
   refine ⟨k,⟨0,by decide,?_,h⟩,by simp [policy,hit]⟩
   rw [up,if_pos rfl]
   rfl
 case live =>
   obtain ⟨j,hj,he,hk⟩:=h
   obtain ⟨dst,up⟩:=act
   rcases dst with rfl|rfl <;> exact ⟨k,⟨j,hj,(up _ rfl).trans he,hk⟩,by simp [policy,hit]⟩
 case inc =>
   obtain ⟨j,hj,he,hk⟩:=h
   obtain ⟨rfl,up⟩:=act
   refine ⟨k,⟨j,hj,?_,hk⟩,by simp [policy,hit]⟩
   rw [up,if_pos rfl,Src.eval,he]
   exact (arithmetic ⟨j,hj⟩).1
 case rest =>
   obtain ⟨j,hj,he,hk⟩:=h
   obtain ⟨dst,up⟩:=act
   rcases dst with rfl|rfl <;> exact ⟨k,⟨j,hj,(up _ rfl).trans he,hk⟩,by simp [policy,hit]⟩
 case test =>
   obtain ⟨j,hj,he,hk⟩:=h
   obtain ⟨dst,up⟩:=act
   have bound:=read rfl
   have val : (word (j+1)).toNat=j+1:=(arithmetic ⟨j,hj⟩).2
   simp only [CmpOp.eval,BitVec.ult,he,Bool.not_eq_true',decide_eq_false_iff_not,
     not_lt,val] at dst
   split at dst
   · subst r
     exact ⟨0,rfl,by change 1+0 ≤ k+0; omega⟩
   next hn =>
     subst r
     exact ⟨k-1,⟨j+1,by omega,(up _).trans he,by omega⟩,by change 1+(k-1) ≤ k+0; omega⟩
 case after =>
   obtain ⟨rfl,_⟩:=act
   exact ⟨0,rfl,by simp [policy,hit]⟩
def balance : Balance policy:=⟨inv,paid,next⟩
theorem bound {im : Image} (code : im.code=verifyImage.code)
    (h : Hash) (n : Nat) (s : MachineState) (pc : s.pc=4096) (obs : Disciplined h im s) :
    (seen h im n s).count 0x260c ≤ 5:=by
  have price:=account code checked sound balance h n s pc obs 5 rfl
  simpa only [counted,no_pay,add_zero] using price
end A156.Clock.Local.Owner
end
section
namespace A156.Clock.Local.Unrank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter
open A156.Clock.Ratio ShrincsGolfCandidate.M167_2832.Machine.Rv
inductive Tag
| outside | enter | front | seed | dec | start | zeroD
| walk | inc | probe | cmp | pass | inner | tail | outer
deriving DecidableEq,Repr
def seed (side : Bool) : Nat:=if side then 0x2aa4 else 0x2a0c
def remReg (side : Bool) : Reg:=if side then .x17 else .x22
def widthReg (side : Bool) : Reg:=if side then .x1 else .x28
def digitReg (side : Bool) : Reg:=if side then .x11 else .x7
def roots (side : Bool) (l : Nat):=if side then right l else 11
def tag (k : Nat) : Tag :=
 if k=0x04 then .dec
 else if k=0x08 then .start
 else if k=0x0c then .zeroD
 else if k < 0x50 then .walk
 else if k=0x50 then .inc
 else if k=0x64 then .walk
 else if k=0x68 then .walk
 else if k=0x54 then .cmp
 else if k=0x58 then .pass
 else if k=0x5c then .inner
 else if k=0x80 then .outer
 else .tail
def mark (side : Bool) (pc : Word) : Tag :=
 let a:=pc.toNat
 if pc=0x2748 then .enter
 else if a=seed side then .seed
 else if 0x2748 < a∧a < seed side then .front
 else if seed side < a∧a ≤ seed side + 0x80 then tag (a - seed side)
 else .outside
def rule (side : Bool) : Tag→ Rule Tag
| .outside => .pass [] [.outside,.enter]
| .enter => .pass [] [.front]
| .front => .pass [] [.front,.seed,.outside]
| .seed=>if side then .pass [.x17,.x1] [.dec]
 else .alu .x22 .add (.reg .x18) (.imm 0) .dec
| .dec => .alu (remReg side) (.w .add) (.reg (remReg side)) (.imm (-1)) .start
| .start => .pass [remReg side,widthReg side] [.zeroD,.tail]
| .zeroD => .alu (digitReg side) .add (.reg .x0) (.imm 0) .walk
| .walk => .pass [remReg side,widthReg side,digitReg side] [.walk,.inc,.tail]
| .inc => .alu (digitReg side) .add (.reg (digitReg side)) (.imm 1) .cmp
| .probe => .pass [remReg side,widthReg side,digitReg side] [.cmp]
| .cmp => .branch .geu (digitReg side) (widthReg side) .tail .pass
| .pass => .pass [remReg side,widthReg side,digitReg side] [.inner]
| .inner => .pass [remReg side,widthReg side,digitReg side] [.walk,.tail]
| .tail => .pass [remReg side,widthReg side] [.tail,.outer,.outside]
| .outer => .branch .ne (remReg side) .x0 .dec .outside
def plan (side : Bool) : Plan Tag:=⟨mark side,rule side⟩
theorem left_scan : Scale.scan (plan false) 4096 verifyImage.code=true:=by decide +kernel
theorem right_scan : Scale.scan (plan true) 4096 verifyImage.code=true:=by decide +kernel
theorem checked (side : Bool) : Scale.scan (plan side) 4096 verifyImage.code=true:=by
 cases side
 · exact left_scan
 exact right_scan
end A156.Clock.Local.Unrank
end
