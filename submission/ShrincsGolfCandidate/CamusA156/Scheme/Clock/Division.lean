-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.DirectMeter
set_option autoImplicit false
set_option exponentiation.threshold 22000
set_option maxHeartbeats 16000000
set_option maxRecDepth 35000
section
namespace A156.Clock.Decode
open A156.Images Cursor
theorem valid_high : Valid high:=by constructor <;> decide +kernel
theorem scan_high : (plan high).scan 4096 verifyImage.code=true:=by decide +kernel
end A156.Clock.Decode
end
section
namespace A156.Clock.Decode
open A156.Images Cursor
theorem valid_suffix : Valid suffix:=by constructor <;> decide +kernel
theorem scan_suffix : (plan suffix).scan 4096 verifyImage.code=true:=by decide +kernel
end A156.Clock.Decode
end
section
namespace A156.Clock.Decode
open A156.Images Cursor
theorem valid_nodes : Valid nodes:=by constructor <;> decide +kernel
theorem scan_nodes : (plan nodes).scan 4096 verifyImage.code=true:=by decide +kernel
end A156.Clock.Decode
end
section
namespace A156.Clock.Decode
open A156.Images Cursor
theorem valid_path : Valid path:=by constructor <;> decide +kernel
theorem scan_path : (plan path).scan 4096 verifyImage.code=true:=by decide +kernel
end A156.Clock.Decode
end
section
namespace A156.Clock.Division
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images
open ShrincsGolfCandidate.M167_2832.Machine.Rv
inductive Tag
| before | zero | setup | upper | word | init | limit
| head | shift | mask | ptr | read | dec | rest | inner
| tail | inc | sub | outer | after
deriving DecidableEq,Repr
def mark (x : Word) : Tag :=
 let n:=x.toNat
 if n < 0x3568 then
  if n=0x1000∨n=0x1004∨(0x1010 ≤ n∧n ≤ 0x1060)∨0x34fc ≤ n
   then .before else .after
 else if n > 0x366c then .after
 else if n=0x3568 then .zero
 else if n < 0x357c then .setup
 else if n=0x357c then .upper
 else if n=0x3580 then .word
 else if n < 0x35c4 then .init
 else if n=0x35c4 then .limit
 else if n=0x35c8 then .head
 else if n=0x35cc then .shift
 else if n=0x35d0 then .mask
 else if n=0x35d4 then .ptr
 else if n < 0x35f4 then .read
 else if n=0x35f4 then .dec
 else if n=0x35f8 then .rest
 else if n=0x35fc then .inner
 else if n < 0x3664 then .tail
 else if n=0x3664 then .inc
 else if n=0x3668 then .sub
 else .outer
def rule : Tag→ Rule Tag
| .before => .pass [] [.before,.zero,.after]
| .zero => .alu .x12 .add (.reg .x0) (.imm 0) .setup
| .setup => .pass [.x12] [.setup,.upper]
| .upper => .alu .x17 .add (.imm 0x3000) (.imm 0) .word
| .word => .alu .x17 (.w .add) (.reg .x17) (.imm (-0x68f)) .init
| .init => .pass [.x12,.x17] [.init,.limit]
| .limit => .alu .x18 .add (.reg .x0) (.imm 42) .head
| .head => .pass [.x12,.x17,.x18] [.shift]
| .shift => .alu .x20 .srl (.reg .x17) (.imm 6) .mask
| .mask => .alu .x20 .and (.reg .x20) (.imm (-4)) .ptr
| .ptr => .alu .x20 .add (.reg .x16) (.reg .x20) .read
| .read => .pass [.x12,.x17,.x18,.x16,.x20] [.read,.dec]
| .dec => .alu .x20 .add (.reg .x20) (.imm (-4)) .rest
| .rest => .pass [.x12,.x17,.x18,.x16,.x20] [.inner]
| .inner => .branch .ne .x20 .x16 .read .tail
| .tail => .pass [.x12,.x17,.x18] [.tail,.inc]
| .inc => .alu .x12 .add (.reg .x12) (.imm 1) .sub
| .sub => .alu .x17 .add (.reg .x17) (.imm (-237)) .outer
| .outer => .branch .ne .x12 .x18 .head .after
| .after => .pass [] [.after]
def plan : Plan Tag:=⟨mark,rule⟩
theorem checked : plan.scan 4096 verifyImage.code=true:=by decide +kernel
end A156.Clock.Division
end
section
namespace A156.Clock.Division
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
def index (n : Nat):=BitVec.ofNat 64 (42-n)
def width (n : Nat):=(655+237*n)/256
def maskValue (n : Nat):=BitVec.ofNat 64 (655+237*n)
def distance (j : Nat):=BitVec.ofNat 64 (4*j)
def total : Nat→ Nat
 | 0=>0
 | n+1=>total n + width (n+1)
def site (outer : Bool) : Tag:=if outer then .outer else .inner
def bill (outer : Bool) (n j : Nat) : Nat:=if outer then n+1 else total n + j
def initial (outer : Bool):=bill outer 41 (width 42)
theorem bill_inner (o : Bool) (n j : Nat) :
  hit (site o) .inner + bill o n j=bill o n (j+1):=by
 cases o <;> simp [hit,site,bill]; omega
theorem bill_outer (o : Bool) (n : Nat) :
  hit (site o) .outer + bill o n (width (n+1))=bill o (n+1) 0:=by
 cases o <;> simp [hit,site,bill,total]; omega
theorem bill_end (o : Bool) : hit (site o) .outer + 0=bill o 0 0:=by
 cases o <;> decide
theorem computed :
  initial false=923∧initial true=42 ∧
  ∀ n : Fin 42,
   (maskValue (n.val+1) >>> 6) &&& (-4 : Word)=distance (width (n.val+1)) ∧
   0 < width (n.val+1)∧width (n.val+1) ≤ 41 ∧
   index (n.val+1) + 1=index n.val ∧
   maskValue (n.val+1) + (-237)=maskValue n.val ∧
   (index n.val != (42 : Word))=decide (n.val ≠ 0) ∧
   distance (n.val+1) + (-4)=distance n.val ∧
   distance (n.val+1) ≠ 0:=by decide +kernel
theorem shift_amount {n : Nat} (h : n < 42) :
    BinOp.and.eval (BinOp.srl.eval (maskValue (n+1)) 6) (-4)=distance (width (n+1)) :=
  (computed.2.2 ⟨n,h⟩).1
theorem inner_size {n : Nat} (h : n < 42) :
    ∃ j,j < 42∧width (n+1)=j+1:=by
  obtain ⟨_,a,b,_⟩:=computed.2.2 ⟨n,h⟩
  change 0 < width (n+1) at a
  change width (n+1) ≤ 41 at b
  exact ⟨width (n+1)-1,by omega,by omega⟩
theorem next_index {n : Nat} (h : n < 42) : index (n+1)+1=index n :=
  (computed.2.2 ⟨n,h⟩).2.2.2.1
theorem next_mask {n : Nat} (h : n < 42) : maskValue (n+1)+(-237)=maskValue n :=
  (computed.2.2 ⟨n,h⟩).2.2.2.2.1
theorem branch_outer {n : Nat} (h : n < 42) :
    CmpOp.ne.eval (index n) 42=decide (n ≠ 0):=(computed.2.2 ⟨n,h⟩).2.2.2.2.2.1
theorem next_ptr {j : Nat} (h : j < 42) (p : Word) :
    p + distance (j+1) + (-4)=p + distance j:=by
  rw [BitVec.add_assoc,show distance (j+1)+(-4)=distance j
    from (computed.2.2 ⟨j,h⟩).2.2.2.2.2.2.1]
theorem branch_inner (p : Word) (j : Nat) (h : j < 42) :
  CmpOp.ne.eval (p + distance j) p=decide (j ≠ 0):=by
 cases j with
 | zero=>simp [CmpOp.eval,distance]
 | succ n =>
  have nz : distance (n+1) ≠ 0:=(computed.2.2 ⟨n,by omega⟩).2.2.2.2.2.2.2
  simp [CmpOp.eval]; exact nz
end A156.Clock.Division
end
section
namespace A156.Clock.Division
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
def Row (s : MachineState) (n : Nat) : Prop :=
 s.getReg .x12=index (n+1)∧s.getReg .x17=maskValue (n+1)∧s.getReg .x18=42
def Ptr (s : MachineState) (j : Nat) : Prop :=
 s.getReg .x20=s.getReg .x16 + distance j
def Inv (o : Bool) (q : Tag) (s : MachineState) (k : Nat) : Prop :=
 match q with
 | .before | .zero=>k=initial o
 | .setup | .upper=>k=initial o∧s.getReg .x12=0
 | .word=>k=initial o∧s.getReg .x12=0∧s.getReg .x17=0x3000
 | .init | .limit=>k=initial o∧s.getReg .x12=0∧s.getReg .x17=maskValue 42
 | .head | .shift => ∃ n,n < 42∧Row s n∧k=bill o n (width (n+1))
 | .mask => ∃ n,n < 42∧Row s n∧k=bill o n (width (n+1)) ∧
   s.getReg .x20=BinOp.srl.eval (maskValue (n+1)) 6
 | .ptr => ∃ n,n < 42∧Row s n∧k=bill o n (width (n+1)) ∧
   s.getReg .x20=distance (width (n+1))
 | .read | .dec => ∃ n j,n < 42∧j < 42∧Row s n∧Ptr s (j+1)∧k=bill o n (j+1)
 | .rest | .inner => ∃ n j,n < 42∧j < 42∧Row s n∧Ptr s j∧k=bill o n (j+1)
 | .tail | .inc => ∃ n,n < 42∧Row s n∧k=bill o n 0
 | .sub => ∃ n,n < 42∧s.getReg .x12=index n∧s.getReg .x17=maskValue (n+1) ∧
   s.getReg .x18=42∧k=bill o n 0
 | .outer => ∃ n,n < 42∧s.getReg .x12=index n∧s.getReg .x17=maskValue n ∧
   s.getReg .x18=42∧k=bill o n 0
 | .after=>k=0
variable {o : Bool} {q : Tag} {s t : MachineState} {k n j : Nat}
theorem paid (h : Inv o q s k) : hit (site o) q ≤ k:=by
 by_cases hi : q = .inner
 · subst q
   obtain ⟨n,j,_,_,_,_,rfl⟩:=h
   rw [← bill_inner]
   exact Nat.le_add_right _ _
 by_cases ho : q = .outer
 · subst q
   obtain ⟨n,_,_,_,_,rfl⟩:=h
   cases n with
   | zero=>rw [← bill_end]; exact Nat.le_add_right _ _
   | succ m=>rw [← bill_outer]; exact Nat.le_add_right _ _
 cases o <;> simp [site,hit,hi,ho]
theorem Row.frame (h : Row s n) (a : t.getReg .x12=s.getReg .x12)
  (b : t.getReg .x17=s.getReg .x17) (c : t.getReg .x18=s.getReg .x18) : Row t n :=
 ⟨a.trans h.1,b.trans h.2.1,c.trans h.2.2⟩
theorem Ptr.frame (h : Ptr s j) (a : t.getReg .x16=s.getReg .x16)
  (b : t.getReg .x20=s.getReg .x20) : Ptr t j:=by
 unfold Ptr
 rw [a,b]
 exact h
@[simp] theorem free_before (b : Bool) : hit (site b) .before=0:=by cases b <;> decide
@[simp] theorem free_zero (b : Bool) : hit (site b) .zero=0:=by cases b <;> decide
@[simp] theorem free_setup (b : Bool) : hit (site b) .setup=0:=by cases b <;> decide
@[simp] theorem free_upper (b : Bool) : hit (site b) .upper=0:=by cases b <;> decide
@[simp] theorem free_word (b : Bool) : hit (site b) .word=0:=by cases b <;> decide
@[simp] theorem free_init (b : Bool) : hit (site b) .init=0:=by cases b <;> decide
@[simp] theorem free_limit (b : Bool) : hit (site b) .limit=0:=by cases b <;> decide
@[simp] theorem free_head (b : Bool) : hit (site b) .head=0:=by cases b <;> decide
@[simp] theorem free_shift (b : Bool) : hit (site b) .shift=0:=by cases b <;> decide
@[simp] theorem free_mask (b : Bool) : hit (site b) .mask=0:=by cases b <;> decide
@[simp] theorem free_ptr (b : Bool) : hit (site b) .ptr=0:=by cases b <;> decide
@[simp] theorem free_read (b : Bool) : hit (site b) .read=0:=by cases b <;> decide
@[simp] theorem free_dec (b : Bool) : hit (site b) .dec=0:=by cases b <;> decide
@[simp] theorem free_rest (b : Bool) : hit (site b) .rest=0:=by cases b <;> decide
@[simp] theorem free_tail (b : Bool) : hit (site b) .tail=0:=by cases b <;> decide
@[simp] theorem free_inc (b : Bool) : hit (site b) .inc=0:=by cases b <;> decide
@[simp] theorem free_sub (b : Bool) : hit (site b) .sub=0:=by cases b <;> decide
@[simp] theorem free_after (b : Bool) : hit (site b) .after=0:=by cases b <;> decide
end A156.Clock.Division
end
section
namespace A156.Clock.Division
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.DirectMeter A156.Images
open ShrincsGolfCandidate.M167_2832.Machine.Rv
variable {o : Bool} {q r : Tag} {s t : MachineState} {k : Nat}
theorem step (h : Inv o q s k) (act : (plan.rule q).holds s t r) :
   ∃ k', Inv o r t k' ∧ hit (site o) q + k' ≤ k := by
 cases q <;> simp only [plan,rule,Rule.holds,List.mem_cons,List.not_mem_nil,or_false] at act
 case before =>
   rcases act.1 with rfl|rfl|rfl
   · exact ⟨k,h,by simp⟩
   · exact ⟨k,h,by simp⟩
   exact ⟨0,rfl,by simp⟩
 case zero =>
   obtain ⟨rfl,up⟩:=act
   refine ⟨k,⟨h,?_⟩,by simp⟩
   rw [up]
   rfl
 case setup =>
   obtain ⟨hk,ha⟩:=h
   obtain ⟨whereTo,up⟩:=act
   rcases whereTo with rfl|rfl <;> exact ⟨k,⟨hk,(up _ rfl).trans ha⟩,by simp⟩
 case upper =>
   obtain ⟨hk,ha⟩:=h
   obtain ⟨rfl,up⟩:=act
   refine ⟨k,⟨hk,?_,?_⟩,by simp⟩
   · simpa only [up,if_neg (by decide : Reg.x17 ≠ Reg.x12)] using ha
   rw [up]
   rfl
 case word =>
   obtain ⟨hk,ha,hv⟩:=h
   obtain ⟨rfl,up⟩:=act
   refine ⟨k,⟨hk,?_,?_⟩,by simp⟩
   · simpa only [up,if_neg (by decide : Reg.x17 ≠ Reg.x12)] using ha
   rw [up,if_pos rfl,Src.eval,hv]
   change (BinOp.w .add).eval 12288 (-1679)=maskValue 42
   decide +kernel
 case init =>
   obtain ⟨hk,ha,hv⟩:=h
   obtain ⟨dest,up⟩:=act
   rcases dest with rfl|rfl <;>
     exact ⟨k,⟨hk,(up _ (.inl rfl)).trans ha,(up _ (.inr rfl)).trans hv⟩,by simp⟩
 case limit =>
   obtain ⟨hk,ha,hv⟩:=h
   obtain ⟨rfl,up⟩:=act
   refine ⟨k,⟨41,by decide,⟨?_,?_,?_⟩,hk⟩,by simp⟩
   · rw [up,if_neg (by decide : Reg.x18 ≠ Reg.x12)]; exact ha
   · rw [up,if_neg (by decide : Reg.x18 ≠ Reg.x17)]; exact hv
   rw [up]
   rfl
 case head =>
   obtain ⟨n,hn,row,hk⟩:=h
   obtain ⟨rfl,up⟩:=act
   exact ⟨k,⟨n,hn,row.frame (up _ (by simp)) (up _ (by simp)) (up _ (by simp)),hk⟩,by simp⟩
 case shift =>
   obtain ⟨n,hn,row,hk⟩:=h
   obtain ⟨rfl,up⟩:=act
   refine ⟨k,⟨n,hn,row.frame ?_ ?_ ?_,hk,?_⟩,by simp⟩
   · simp [up]
   · simp [up]
   · simp [up]
   rw [up,if_pos rfl,Src.eval,row.2.1]
   rfl
 case mask =>
   obtain ⟨n,hn,row,hk,hd⟩:=h
   obtain ⟨rfl,up⟩:=act
   refine ⟨k,⟨n,hn,row.frame ?_ ?_ ?_,hk,?_⟩,by simp⟩
   · simp [up]
   · simp [up]
   · simp [up]
   rw [up,if_pos rfl,Src.eval,hd]
   exact shift_amount hn
 case ptr =>
   obtain ⟨n,hn,row,hk,hd⟩:=h
   obtain ⟨rfl,up⟩:=act
   obtain ⟨j,hj,hw⟩:=inner_size hn
   rw [hw] at hk hd
   refine ⟨k,⟨n,j,hn,hj,row.frame ?_ ?_ ?_,?_,hk⟩,by simp⟩
   · simp [up]
   · simp [up]
   · simp [up]
   simp [Ptr,up,Src.eval,BinOp.eval,hd]
 case read =>
   obtain ⟨n,j,hn,hj,row,pt,hk⟩:=h
   obtain ⟨dst,up⟩:=act
   have row' : Row t n := row.frame (up _ (by simp)) (up _ (by simp)) (up _ (by simp))
   have pt' : Ptr t (j+1) := pt.frame (up _ (by simp)) (up _ (by simp))
   rcases dst with rfl|rfl <;> exact ⟨k,⟨n,j,hn,hj,row',pt',hk⟩,by simp⟩
 case dec =>
   obtain ⟨n,j,hn,hj,row,pt,hk⟩:=h
   obtain ⟨rfl,up⟩:=act
   refine ⟨k,⟨n,j,hn,hj,row.frame ?_ ?_ ?_,?_,hk⟩,by simp⟩
   · simp [up]
   · simp [up]
   · simp [up]
   unfold Ptr at pt ⊢
   rw [up,if_pos rfl,Src.eval,pt,up,if_neg (by decide : Reg.x20 ≠ Reg.x16)]
   exact next_ptr hj _
 case rest =>
   obtain ⟨n,j,hn,hj,row,pt,hk⟩:=h
   obtain ⟨rfl,up⟩:=act
   exact ⟨k,⟨n,j,hn,hj,row.frame (up _ (by simp)) (up _ (by simp)) (up _ (by simp)),
     pt.frame (up _ (by simp)) (up _ (by simp)),hk⟩,by simp⟩
 case inner =>
   obtain ⟨n,j,hn,hj,row,pt,hk⟩:=h
   obtain ⟨dst,up⟩:=act
   have row' : Row t n := row.frame (up _) (up _) (up _)
   have pt' : Ptr t j := pt.frame (up _) (up _)
   refine ⟨bill o n j,?_,(bill_inner o n j).trans_le hk.ge⟩
   unfold Ptr at pt
   rw [pt,branch_inner _ _ hj] at dst
   cases j with
   | zero =>
     change r = .tail at dst
     subst r
     exact ⟨n,hn,row',rfl⟩
   | succ j =>
     change r = .read at dst
     subst r
     exact ⟨n,j,hn,by omega,row',pt',rfl⟩
 case tail =>
   obtain ⟨n,hn,row,hk⟩:=h
   obtain ⟨dst,up⟩:=act
   have row' : Row t n := row.frame (up _ (by simp)) (up _ (by simp)) (up _ (by simp))
   rcases dst with rfl|rfl <;> exact ⟨k,⟨n,hn,row',hk⟩,by simp⟩
 case inc =>
   obtain ⟨n,hn,row,hk⟩:=h
   obtain ⟨rfl,up⟩:=act
   refine ⟨k,⟨n,hn,?_,?_,?_,hk⟩,by simp⟩
   · rw [up,if_pos rfl,Src.eval,row.1]; exact next_index hn
   · simpa [up] using row.2.1
   simpa [up] using row.2.2
 case sub =>
   obtain ⟨n,hn,hi,hm,ht,hk⟩:=h
   obtain ⟨rfl,up⟩:=act
   refine ⟨k,⟨n,hn,?_,?_,?_,hk⟩,by simp⟩
   · simpa [up] using hi
   · rw [up,if_pos rfl,Src.eval,hm]; exact next_mask hn
   simpa [up] using ht
 case outer =>
   obtain ⟨n,hn,hi,hm,ht,hk⟩:=h
   obtain ⟨dst,up⟩:=act
   rw [hi,ht,branch_outer hn] at dst
   cases n with
   | zero =>
     change r = .after at dst
     subst r
     exact ⟨0,rfl,(bill_end o).trans_le hk.ge⟩
   | succ n =>
     change r = .head at dst
     subst r
     exact ⟨bill o n (width (n+1)),⟨n,by omega,⟨(up _).trans hi,(up _).trans hm,
       (up _).trans ht⟩,rfl⟩,(bill_outer o n).trans_le hk.ge⟩
 case after =>
   obtain ⟨rfl,_⟩:=act
   exact ⟨0,rfl,by simp⟩
def rank (o : Bool) : Rank plan (site o):=⟨Inv o,paid,step⟩
theorem bounds {im : Image} (code : im.code=verifyImage.code)
    (h : Hash) (fuel : Nat) (s : MachineState) (entry : s.pc=4096) :
    (seen h im fuel s).count 0x35fc ≤ 937∧(seen h im fuel s).count 0x366c ≤ 42:=by
  have hr : Ready s:=by intro e; rw [entry] at e; contradiction
  have begin' (o) : (rank o).inv (plan.mark s.pc) s (initial o) := by rw [entry]; rfl
  exact ⟨(plan.bound code checked 0x35fc rfl (rank false) h fuel s hr _ (begin' false)).trans
    (computed.1.le.trans (by decide)),
    (plan.bound code checked 0x366c rfl (rank true) h fuel s hr _ (begin' true)).trans
    computed.2.1.le⟩
end A156.Clock.Division
end
section
namespace A156.Clock.Decode
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.DirectMeter A156.Images
open Cursor
theorem all_six {im : Image} (code : im.code=verifyImage.code)
    (h : Hash) (fuel : Nat) (s : MachineState) (entry : s.pc=4096) :
    let pcs:=seen h im fuel s
    pcs.count 0x3564 ≤ 41∧pcs.count 0x35fc ≤ 937∧pcs.count 0x366c ≤ 42 ∧
    pcs.count 0x3814 ≤ 36∧pcs.count 0x38a4 ≤ 131∧pcs.count 0x3958 ≤ 65:=by
  have pair:=Division.bounds code h fuel s entry
  exact ⟨bounds valid_high scan_high rfl rfl code h fuel s entry,
    pair.1,pair.2,bounds valid_suffix scan_suffix rfl rfl code h fuel s entry,
    bounds valid_nodes scan_nodes rfl rfl code h fuel s entry,
    bounds valid_path scan_path rfl rfl code h fuel s entry⟩
end A156.Clock.Decode
end
section
namespace A156.DirectMeter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp A156.Images
def remaining:=rows.take 16
theorem complete {im : Image} (code : im.code=verifyImage.code)
    (h : Hash) (fuel : Nat) (s : MachineState) (entry : s.pc=4096)
    (partialCaps : Bounded remaining (seen h im fuel s)) :
    Bounded rows (seen h im fuel s):=by
  obtain ⟨a,b,c,d,e,f⟩:=Clock.Decode.all_six code h fuel s entry
  have splitRows : rows=remaining ++ rows.drop 16:=(List.take_append_drop 16 rows).symm
  intro i hi
  rw [splitRows,List.mem_append] at hi
  rcases hi with hi|hi
  · exact partialCaps i hi
  change i ∈ [⟨13668,9,41⟩,⟨13820,16,937⟩,⟨13932,53,42⟩,⟨14356,5,36⟩,
    ⟨14500,43,131⟩,⟨14680,12,65⟩] at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  · exact f
theorem verification16 (sub : Submission)
  (code : (sub.image .verify).code=verifyImage.code)
  (caps : ∀ h x,Bounded remaining (visits sub h x))
  (blocks : ∀ h x,(evalWithAnswerFn h (sub.run .verify x)).compressions ≤ 2245) :
  sub.VerificationCycles 547600:=by
 refine verification sub code ?_ (fun h x => Nat.le_trans (blocks h x) (by decide))
 intro h x
 exact complete code h CYCLE_LIMIT _ (entry_pc sub x) (caps h x)
end A156.DirectMeter
end

