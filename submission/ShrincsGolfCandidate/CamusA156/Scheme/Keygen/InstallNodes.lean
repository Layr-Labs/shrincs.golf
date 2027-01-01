-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Keygen.LeafGroup
import ShrincsGolfCandidate.CamusA156.Scheme.Keygen.GroupTable
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 520000
set_option maxRecDepth 10000
section
namespace A156.KG.Finish
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
def choice : Word:=2097152
def withPair (r : SymState) : SymState :=
 { r with mem:=(⟨none,16775776⟩,.c 16776952)::r.mem }
def reg8 : SymState :=
 { (fixedInit .key) with regs:=(fixedInit .key).regs.set .x8 (.c choice) }
def regs : SymState:={ reg8 with regs:=reg8.regs.set .x9 (.c choice) }
def code (p n : Nat) (σ : SymState) :=
 symRunAux {noAlias:=true} (Site.key.chunk p n) (Site.key.addr p) n σ
shrincs_block key6516:=code 6516 21 (withPair regs)
shrincs_block key6664:=code 6664 9 (withPair (fixedInit .key))
shrincs_block key6600:=code 6600 16 (fixedInit .key)
theorem mem_same (s : MachineState) (a v : Word) (ok : s.getMem a=v) :
   s.setMem a v=s:=by
 subst v
 apply MachineState.ext' <;> try rfl
 funext b
 by_cases e : b=a
 · subst b; simp [MachineState.setMem,MachineState.getMem]
 · simp [MachineState.setMem,e]
variable {s : MachineState} {p n : Nat} {r : Result} {σ : SymState}
theorem init_fix (sp : s.getReg .x2=stack .key) :
  (fixedInit .key).toState s s.pc=s:=by
 unfold fixedInit
 rw [← SymState.toState_setReg,SymState.init_toState]
 exact KeyPrefix.set_same _ _ _ (by decide) sp
theorem init_regs (sp : s.getReg .x2=stack .key) (a : s.getReg .x8=choice)
  (b : s.getReg .x9=choice) : regs.toState s s.pc=s:=by
 unfold regs
 rw [← SymState.toState_setReg]
 unfold reg8
 rw [← SymState.toState_setReg,init_fix sp,
  KeyPrefix.set_same _ _ _ (by decide) (show s.getReg .x8=(E.c choice).eval s from a)]
 exact KeyPrefix.set_same _ _ _ (by decide) b
theorem init_withPair (e : σ.toState s s.pc=s) (a : Saved s) :
  (withPair σ).toState s s.pc=s:=by
 unfold withPair
 rw [← SymState.toState_setMem,e]
 exact mem_same _ _ _ a.pair
theorem step (e : code p n σ = some r) (lo : 4096 ≤ p) (hi : p + 4*n ≤ 10000)
   (al : p % 4=0) (loc : s.pc=Site.key.addr p) (eq : σ.toState s s.pc=s)
   (sat : r.obligs s) :
   Steps keygenImage s r.steps r.cycles (r.toState s):=by
 have k:=symRunAux_sound {noAlias:=true} Site.key.image s _ _ _ _ _ e
   (Site.key.loc _ _ lo hi al) ((Oblig.all_iff _ _).mp sat)
 rw [loc] at eq
 rw [eq] at k
 exact k.1
end A156.KG.Finish
end
section
namespace A156.KG.Finish
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
structure Copied (s : MachineState) (p : Flow.Pair) : Prop where
 pc : s.pc=6600
 ptr : s.getReg .x2=stack .key
 ret : s.getMem 16776904=6724
 abi : s.getMem 16777128=4104
 lo : loadAt s 16776952=splitNode p.1
 hi : loadAt s 16776976=splitNode p.2
variable {s : MachineState} {p : Flow.Pair}
theorem restore (r : Copied s p) :
   let t:=key6600.res.toState s
   Steps keygenImage s 16 16 t∧KeyExit.Frame t p:=by
 have st := step key6600 (by decide) (by decide) (by decide) r.pc
   (init_fix r.ptr) (by trivial)
 refine ⟨st,⟨?_,rfl,r.abi,congrArg Triple.x r.lo,congrArg Triple.y r.lo,
   congrArg Triple.z r.lo,congrArg Triple.x r.hi,congrArg Triple.y r.hi,
   congrArg Triple.z r.hi⟩⟩
 change s.getMem 16776904 &&& 0xfffffffffffffffe#64=6724
 rw [r.ret]
 rfl
theorem no_pair (loc : s.pc=6664) (sp : s.getReg .x2=stack .key) (a : Saved s) :
   let t:=key6664.res.toState s
   Steps keygenImage s 9 9 t∧Copied t (0,0):=by
 have st := step key6664 (by decide) (by decide) (by decide) loc
   (init_withPair (init_fix sp) a) (by trivial)
 exact ⟨st,⟨rfl,rfl,a.ret,a.abi,rfl,rfl⟩⟩
end A156.KG.Finish
end
section
namespace A156.KG.Finish
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
def idAt (s : MachineState) (o : Nat):=LoadKind.wu.fromWord (s.getMem choice) o
def field (i : Word) (b : Nat):=(i <<< (5 : Nat)) + BitVec.ofNat 64 b
def entry (i : Word):=field i 2107048
def stored (s : MachineState) (i : Word) : Triple :=
 ⟨s.getMem (field i 2107048),s.getMem (field i 2107056),s.getMem (field i 2107064)⟩
theorem stored_eq (s : MachineState) (i : Word) : stored s i=loadAt s (entry i):=by
 unfold stored loadAt entry field
 rw [BitVec.add_assoc,BitVec.add_assoc]
 rfl
structure SafeField (x : Word) : Prop where
 ne : ∀ y : Word,16775776 ≤ y.toNat→ x ≠ y
 ok : accessValid x 8=true
theorem entry_field {i : Word} (hi : i.toNat < 150810) {b : Nat}
    (kb : b ≤ 2107064) (al : b % 8=0) : SafeField (field i b):=by
  have n : (field i b).toNat=i.toNat*32+b:=by
    rw [field,BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ofNat]
    omega
  refine ⟨?_,?_⟩
  · intro y hy eq
    subst y
    omega
  · simp only [accessValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq,n]
    change i.toNat * 32 + b + 8 ≤ 16777216∧_
    omega
structure Record (s : MachineState) (i : Word) (v : Node) : Prop where
 valid : i.toNat < 150810
 read : loadAt s (entry i)=splitNode v
variable {s : MachineState} {p : Flow.Pair}
structure Chosen (s : MachineState) (p : Flow.Pair) : Prop where
 pc : s.pc=6516
 ptr : s.getReg .x2=stack .key
 save : Saved s
 left : s.getReg .x8=choice
 right : s.getReg .x9=choice
 a : Record s (idAt s 0) p.1
 b : Record s (idAt s 4) p.2
theorem Chosen.valid (r : Chosen s p) : key6516.res.obligs s:=by
 have a0:=entry_field r.a.valid (b:=2107048) (by decide) (by decide)
 have a1:=entry_field r.a.valid (b:=2107056) (by decide) (by decide)
 have a2:=entry_field r.a.valid (b:=2107064) (by decide) (by decide)
 have b0:=entry_field r.b.valid (b:=2107048) (by decide) (by decide)
 have b1:=entry_field r.b.valid (b:=2107056) (by decide) (by decide)
 have b2:=entry_field r.b.valid (b:=2107064) (by decide) (by decide)
 exact ⟨b0.ne 16775776 (by decide),b0.ne 16776952 (by decide),b0.ne 16776960 (by decide),b0.ne 16776968 (by decide),b0.ne 16776992 (by decide),b0.ne 16776984 (by decide),
   b0.ok,
   b1.ne 16775776 (by decide),b1.ne 16776952 (by decide),b1.ne 16776960 (by decide),b1.ne 16776968 (by decide),b1.ne 16776992 (by decide),
   b1.ok,
   b2.ne 16775776 (by decide),b2.ne 16776952 (by decide),b2.ne 16776960 (by decide),b2.ne 16776968 (by decide),
   b2.ok,
   a2.ne 16775776 (by decide),a2.ne 16776952 (by decide),a2.ne 16776960 (by decide),
   a2.ok,
   a1.ne 16775776 (by decide),a1.ne 16776952 (by decide),
   a1.ok,
   a0.ne 16775776 (by decide),
   a0.ok⟩
end A156.KG.Finish
end
section
namespace A156.KG.Finish
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
def result (s : MachineState):=key6516.res.toState s
def fromField (o b : Nat) : E :=
 .ld (.bin .add (.bin .sll (.un (.ld .wu o) (.ld (.c choice))) (.c 5)) (.c (BitVec.ofNat 64 b)))
theorem read_field (s : MachineState) (a : Word) (o b : Nat)
  (h : readMem {} ⟨none,a⟩ key6516.res.st.mem=some (fromField o b,[])) :
  (result s).getMem a=s.getMem (field (idAt s o) b):=by
 have found:=key6516.res.toState_getMem_of_read s h (by trivial)
 exact found
theorem read_copy (s : MachineState) (a : Word) (o : Nat)
  (lo : readMem {} ⟨none,a⟩ key6516.res.st.mem=some (fromField o 2107048,[]))
  (mi : readMem {} ⟨none,a+8#64⟩ key6516.res.st.mem=some (fromField o 2107056,[]))
  (hi : readMem {} ⟨none,a+16#64⟩ key6516.res.st.mem=some (fromField o 2107064,[])) :
  loadAt (result s) a=stored s (idAt s o):=by
 unfold loadAt
 rw [read_field s _ _ _ lo,read_field s _ _ _ mi,read_field s _ _ _ hi]
 rfl
theorem left_eq (s : MachineState) :
  loadAt (result s) 16776952=stored s (idAt s 0):=read_copy s _ _ rfl rfl rfl
theorem right_eq (s : MachineState) :
  loadAt (result s) 16776976=stored s (idAt s 4):=read_copy s _ _ rfl rfl rfl
end A156.KG.Finish
end
section
namespace A156.KG.Finish
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
variable {s : MachineState} {p : Flow.Pair}
theorem Chosen.copy (r : Chosen s p) :
   let t:=key6516.res.toState s
   Steps keygenImage s 21 21 t∧Copied t p:=by
 have st := step key6516 (by decide) (by decide) (by decide) r.pc
   (init_withPair (init_regs r.ptr r.left r.right) r.save) r.valid
 exact ⟨st,⟨rfl,rfl,r.save.ret,r.save.abi,
   (left_eq s).trans ((stored_eq s (idAt s 0)).trans r.a.read),
   (right_eq s).trans ((stored_eq s (idAt s 4)).trans r.b.read)⟩⟩
def Decided (s : MachineState) : Option Frozen.Pick→ Prop
 | none=>s.pc=6664∧s.getReg .x2=stack .key∧Saved s
 | some p=>Chosen s (Frozen.nodes p)
def tailFee : Option Frozen.Pick→ Nat
 | none=>25
 | some _=>37
theorem close {v : Option Frozen.Pick} (r : Decided s v) :
    ∃ t,Steps keygenImage s (tailFee v) (tailFee v) t∧KeyExit.Frame t (pairOf v):=by
  cases v with
  | none =>
    obtain ⟨pc,sp,saved⟩:=r
    obtain ⟨a,b⟩:=no_pair pc sp saved
    obtain ⟨k,f⟩:=restore b
    exact ⟨_,a.trans k,f⟩
  | some v =>
    obtain ⟨a,b⟩:=Chosen.copy r
    obtain ⟨k,f⟩:=restore b
    exact ⟨_,a.trans k,f⟩
end A156.KG.Finish
end
section
namespace A156.KG.Finish
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
attribute [local irreducible] topRows afterFiveRows picked play
def Search : Prop := ∀ (h : Hash) (sk : SecretKey) (t : MachineState),
 let rows:=(afterFiveRows h sk).2
 BeforeMatch h sk t rows→
  let r:=picked h rows
  ∃ u n c b,Walk keygenImage h t u r.1 n c b∧Decided u r.2 ∧
   c + tailFee r.2 ≤ 68599937025
theorem matcher (a : Search) : Table.Matcher:=by
 intro h sk s rows ready
 obtain ⟨u,n,c,b,k,d,fee⟩:=a h sk s ready
 obtain ⟨t,r,f⟩:=close d
 have w:=k.trans (Walk.ordinary r)
 rw [List.append_nil] at w
 exact ⟨_,_,_,_,w,f,fee⟩
theorem certified (a : Search) :
  Assembly.GenSimulation ∧ ∀ sk,Fast keygenImage (.keygen sk) :=
 Table.certified (matcher a)
end A156.KG.Finish
end
section
namespace A156.KG.Install
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
theorem extractWord32_replaceWord32_same (w : Word) (pos : Nat) (hpos : pos < 2) (v : BitVec 32) :
  extractWord32 (replaceWord32 w pos v) pos=v:=by
 apply BitVec.eq_of_getLsbD_eq
 intro i hi
 unfold extractWord32 replaceWord32
 simp only [BitVec.truncate_eq_setWidth,BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,
  BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft,
  hi,decide_true,Bool.true_and]
 have hlt64 : pos * 32 + i < 64:=by omega
 have hge : ¬ (pos * 32 + i < pos * 32):=by omega
 have hsub : pos * 32 + i - pos * 32=i:=by omega
 have hi64 : i < 64:=by omega
 have hmask : (4294967295#64).getLsbD i=true:=by
  have : i < 32:=hi
  interval_cases i <;> decide
 simp [hlt64,hge,hsub,hi,hi64,hmask]
theorem extractWord32_replaceWord32_other (w : Word) (p q : Nat)
   (hp : p < 2) (hq : q < 2) (hne : p ≠ q) (v : BitVec 32) :
   extractWord32 (replaceWord32 w p v) q=extractWord32 w q:=by
 apply BitVec.eq_of_getLsbD_eq
 intro i hi
 unfold extractWord32 replaceWord32
 simp only [BitVec.truncate_eq_setWidth,BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,
   BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft,
   hi,decide_true,Bool.true_and]
 rcases (show p=0∧q=1∨p=1∧q=0 by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
 · have hlt64 : 32 + i < 64 := by omega
   have hmask : (4294967295#64).getLsbD (32 + i)=false:=by
     interval_cases i <;> decide
   simp [hlt64]
   intro _; exact hmask
 · have hi64 : i < 64 := by omega
   simp [hi64,hi]
def low (w : Word):=extractWord32 w 0
def highHalf (w : Word):=extractWord32 w 1
theorem merge_zero (w : Word) : low (StoreKind.w.merge w 0 0)=0 :=
 extractWord32_replaceWord32_same w 0 (by decide) _
theorem keep_high (w : Word) : highHalf (StoreKind.w.merge w 0 0)=highHalf w :=
 extractWord32_replaceWord32_other w 0 1 (by decide) (by decide) (by decide) _
end A156.KG.Install
end
section
namespace A156.KG.Install
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
shrincs_block key6236:=fixedEval .key 6236 10
shrincs_block scn6236:=fixedEval .scan 6236 9
def rCall : Site→ Result | .key=>key6236.res | .scan=>scn6236.res
def invoke (z : Site) (s : MachineState):=(rCall z).toState s
def setupPC (z : Site) (p : Nat) : Word :=
 BitVec.ofNat 64 (p + match z with | .key=>0 | .scan=>25416)
def landing : Site→ Word | .key=>6276 | .scan=>30876
def setupCost : Site→ Nat | .key=>10 | .scan=>9
structure Inputs (z : Site) (s : MachineState) : Prop where
 pc : s.pc=setupPC z 6904
 sp : s.getReg .x2=stack z
 ra : s.getReg .x1=landing z
 root : s.getReg .x10=1
 depth : s.getReg .x11=0
 index : s.getReg .x12=0
 argBase : s.getReg .x13=rowBank z
 argOff : s.getReg .x14=srcBuf z
 base : low (s.getMem (rowBank z))=0
 off : low (s.getMem (srcBuf z))=0
def Unchanged (z : Site) (s t : MachineState) :=
 ∀ x,x ≠ rowBank z→ x ≠ srcBuf z→ t.getMem x=s.getMem x
variable {z : Site} {s : MachineState}
theorem called (a : Current z s 103) :
   let t:=invoke z s
   Steps z.image s (setupCost z) (setupCost z) t∧Inputs z t∧Unchanged z s t ∧
   highHalf (t.getMem (rowBank z))=highHalf (s.getMem (rowBank z)) ∧
   highHalf (t.getMem (srcBuf z))=highHalf (s.getMem (srcBuf z)) ∧
   t.getReg .x18=(match z with | .key=>1 | .scan=>9):=by
 have v : Verified z 6236 (setupCost z) (rCall z) [.x1,.x10,.x11,.x12,.x13,.x14,.x18] 360 928:=by
   cases z
   · exact ⟨key6236,by decide,by decide,by decide,rfl,rfl,rfl⟩
   · exact ⟨scn6236,by decide,by decide,by decide,rfl,rfl,rfl⟩
 have run:=(v.run a.pc a.ptr (by cases z <;> trivial)).1.run
 have one : (invoke z s).getMem (rowBank z) =
     StoreKind.w.merge (s.getMem (rowBank z)) 0 0:=by cases z <;> rfl
 have two : (invoke z s).getMem (srcBuf z) =
     StoreKind.w.merge (s.getMem (srcBuf z)) 0 0:=by cases z <;> rfl
 refine ⟨run.of_eq (by cases z <;> rfl) (by cases z <;> rfl),
   ⟨by cases z <;> rfl,by cases z <;> rfl,by cases z <;> rfl,by cases z <;> rfl,
    by cases z <;> rfl,by cases z <;> rfl,by cases z <;> rfl,by cases z <;> rfl,
    (congrArg low one).trans (merge_zero _),(congrArg low two).trans (merge_zero _)⟩,
   ?_,(congrArg highHalf one).trans (keep_high _),(congrArg highHalf two).trans (keep_high _),?_⟩
 · intro x hx hy
   apply Result.toState_getMem_frame
   have ks : (rCall z).st.mem.map Prod.fst =
       [⟨none,srcBuf z⟩,⟨none,rowBank z⟩]:=by cases z <;> rfl
   intro kv hk
   have m:=List.mem_map_of_mem (f:=Prod.fst) hk
   rw [ks] at m
   simp only [List.mem_cons,List.not_mem_nil,or_false] at m
   rcases m with e | e
   · rw [e]; exact hy
   · rw [e]; exact hx
 · cases z
   · rfl
   · exact a.nine
end A156.KG.Install
end
section
namespace A156.KG.Install
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
def chunkMatchOne (w count : Nat) : Nat→ Nat→ List (BitVec w)→ Option (List (BitVec w))
 | _,_,[]=>some []
 | j,v,e :: es =>
   if j < count then
    if BitVec.ofNat w v == e then
     chunkMatchOne w count (j + 1) (v >>> w) es
    else none
   else some (e :: es)
def chunkMatchAt (w : Nat) : List A156.Images.Chunk→ Nat→ List (BitVec w)→ Bool
 | _,_,[]=>true
 | [],_,_ :: _=>false
 | c :: cs,idx,expected =>
   if c.count ≤ idx then
    chunkMatchAt w cs (idx - c.count) expected
   else
    match chunkMatchOne w c.count idx (c.value >>> (w * idx)) expected with
    | none=>false
    | some rest=>chunkMatchAt w cs 0 rest
private theorem map_range_drop_eq {w n : Nat} (v j : Nat) :
    ((List.range n).map fun k=>BitVec.ofNat w (v >>> (w * k))).drop j =
    (List.range (n - j)).map fun k=>BitVec.ofNat w ((v >>> (w * j)) >>> (w * k)):=by
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.getElem_drop,List.getElem_map,List.getElem_range]
    rw [← Nat.shiftRight_add,← Nat.mul_add]
private theorem chunkMatchOne_sound {w count : Nat} :
    ∀ (expected : List (BitVec w)) (j v : Nat) (rest : List (BitVec w)),
      chunkMatchOne w count j v expected=some rest→
      ∃ pre,expected=pre ++ rest ∧
        (rest=[]→ pre <+: (List.range (count - j)).map fun k=>BitVec.ofNat w (v >>> (w * k))) ∧
        (rest ≠ []→ pre=(List.range (count - j)).map fun k=>BitVec.ofNat w (v >>> (w * k))):=by
  intro expected
  induction expected with
  | nil =>
    intro j v rest hok
    simp only [chunkMatchOne,Option.some.injEq] at hok
    subst hok
    exact ⟨[],rfl,fun _=>List.nil_prefix,fun h=>absurd rfl h⟩
  | cons e es ih =>
    intro j v rest hok
    unfold chunkMatchOne at hok
    by_cases hj : j < count
    · rw [if_pos hj] at hok
      split at hok
      · rename_i heq
        have he : BitVec.ofNat w v=e:=beq_iff_eq.mp heq
        obtain ⟨pre,hsplit,hnil,hcons⟩:=ih (j + 1) (v >>> w) rest hok
        have hsub : count - j=(count - (j + 1)) + 1:=by omega
        have hlist : ((List.range (count - j)).map fun k=>BitVec.ofNat w (v >>> (w * k))) =
            e :: ((List.range (count - (j + 1))).map fun k=>BitVec.ofNat w ((v >>> w) >>> (w * k))):=by
          rw [hsub,List.range_succ_eq_map,List.map_cons,List.map_map]
          rw [show w * 0=0 from Nat.mul_zero w,Nat.shiftRight_zero,he]
          congr 1
          apply List.map_congr_left
          intro k _
          simp only [Function.comp_apply]
          rw [← Nat.shiftRight_add,show w * (k + 1)=w + w * k by rw [Nat.mul_add,Nat.mul_one,Nat.add_comm]]
        refine ⟨e :: pre,by rw [hsplit]; rfl,?_,?_⟩
        · intro hr0; rw [hlist]; exact List.cons_prefix_cons.mpr ⟨rfl,hnil hr0⟩
        · intro hrne; rw [hlist,hcons hrne]
      · cases hok
    · rw [if_neg hj,Option.some.injEq] at hok
      subst hok
      have hsub0 : count - j=0:=by omega
      refine ⟨[],rfl,?_,?_⟩
      · intro h; cases h
      · intro _; rw [hsub0]; rfl
theorem chunkMatchAt_sound {w : Nat} (cs : List A156.Images.Chunk) (idx : Nat)
    (expected : List (BitVec w)) (hok : chunkMatchAt w cs idx expected=true) :
    expected <+: (A156.Images.fields w cs).drop idx:=by
  induction cs generalizing idx expected with
  | nil =>
    cases expected with
    | nil=>exact List.nil_prefix
    | cons _ _=>simp [chunkMatchAt] at hok
  | cons c cs ih =>
    cases expected with
    | nil=>exact List.nil_prefix
    | cons e es =>
      unfold chunkMatchAt at hok
      have hflat : A156.Images.fields w (c :: cs) =
          ((List.range c.count).map fun k=>BitVec.ofNat w (c.value >>> (w * k))) ++
            A156.Images.fields w cs:=rfl
      have hlen : ((List.range c.count).map fun k=>BitVec.ofNat w (c.value >>> (w * k))).length =
          c.count:=by simp
      rw [hflat,List.drop_append,hlen]
      by_cases hle : c.count ≤ idx
      · rw [if_pos hle] at hok
        have hnil : ((List.range c.count).map fun k=>BitVec.ofNat w (c.value >>> (w * k))).drop idx=[] :=
          List.drop_eq_nil_of_le (by rw [hlen]; exact hle)
        rw [hnil,List.nil_append]
        exact ih (idx - c.count) (e :: es) hok
      · rw [if_neg hle] at hok
        have hsub0 : idx - c.count=0:=by omega
        rw [hsub0,List.drop_zero,map_range_drop_eq c.value idx]
        cases h1 : chunkMatchOne w c.count idx (c.value >>> (w * idx)) (e :: es) with
        | none=>rw [h1] at hok; cases hok
        | some rest =>
          rw [h1] at hok
          obtain ⟨pre,hsplit,hnil,hcons⟩:=chunkMatchOne_sound (e :: es) idx (c.value >>> (w * idx)) rest h1
          rw [hsplit]
          cases rest with
          | nil =>
            rw [List.append_nil]
            exact (hnil rfl).trans (List.prefix_append _ _)
          | cons r rs =>
            rw [hcons (by simp)]
            have htail:=ih 0 (r :: rs) hok
            rw [List.drop_zero] at htail
            obtain ⟨t,ht⟩:=htail
            exact ⟨t,by rw [List.append_assoc,ht]⟩
open A156.KeyBytes
def word (n : Nat):=BitVec.ofNat 64 n
theorem word_read (s : MachineState) (base : Word) (bs : List Byte) (k : Nat)
   (safe : base.toNat + bs.length + 8 < 2 ^ 64) (inside : 8*k < bs.length) :
   (s.writeBytesAsWords base bs).getMem (base + word (8*k)) =
     bytesToWordLE ((bs.drop (8*k)).take 8):=by
 induction k generalizing s base bs with
 | zero =>
   cases bs with
   | nil=>simp at inside
   | cons b bs =>
     rw [MachineState.writeBytesAsWords]
     change ((s.setMem base _).writeBytesAsWords (base+8) _).getMem (base + 0)=_
     rw [add_zero,getMem_writeBytesAsWords_ne]
     · exact MachineState.getMem_setMem_eq
     intro j hj eq
     simp only [List.length_drop,List.length_cons] at hj safe
     have w:=congrArg BitVec.toNat eq
     rw [BitVec.add_assoc,BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_ofNat,
         show (8 : Word).toNat=8 from rfl,
         Nat.mod_eq_of_lt (show 8*j < 2^64 by omega),
         Nat.mod_eq_of_lt (show 8 + 8*j < 2^64 by omega),
         Nat.mod_eq_of_lt (by omega)] at w
     omega
 | succ k ih =>
   cases bs with
   | nil=>simp at inside
   | cons b bs =>
     simp only [List.length_cons] at safe inside
     have eq : base + word (8*(k+1))=base + 8 + word (8*k):=by
       rw [BitVec.add_assoc]
       change base + word _=base + (word 8 + word _)
       unfold word
       rw [BitVec.ofNat_add_ofNat,show 8*(k+1)=8+8*k by omega]
     rw [MachineState.writeBytesAsWords,eq,ih,List.drop_drop,show 8*(k+1)=8+8*k by omega]
     · rw [BitVec.toNat_add,show (8 : Word).toNat = 8 from rfl,Nat.mod_eq_of_lt (by omega)]
       simp only [List.length_drop,List.length_cons]
       omega
     · simp only [List.length_drop,List.length_cons]
       omega
end A156.KG.Install
end
section
namespace A156.KG.Install
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
def param (capacity : Bool) (d : Nat) : Nat :=
 if capacity then if d=0 then Frozen.mTop 3 else Frozen.mCap 3 d
 else Frozen.mBit 3 (d+1)
def tablePtr (z : Site) (capacity : Bool) : Word :=
 match z,capacity with
 | .key,false | .scan,true=>16777144
 | .key,true | .scan,false=>16777176
def baseData : Site→ Word | .key=>16777136 | .scan=>0xfce4d0
def atIndex (z : Site) (cap : Bool):=((tablePtr z cap).toNat - (baseData z).toNat)/8
def paramBytes (c : Bool) : List (BitVec 8) :=
 (List.range 8).flatMap fun d =>
   let n:=param c d
   [BitVec.ofNat 8 n,BitVec.ofNat 8 (n >>> 8),
    BitVec.ofNat 8 (n >>> 16),BitVec.ofNat 8 (n >>> 24)]
def dataChunks : Site→ List Chunk | .key=>keygenImageData | .scan=>scanData
theorem payload (z : Site) : z.image.data=fields 8 (dataChunks z):=by
 cases z
 · rw [Site.image,keygenImage]; rfl
 · rw [Site.image,scanImage]; rfl
theorem bytes_ok (z : Site) (c : Bool) :
  chunkMatchAt 8 (dataChunks z) (8*atIndex z c) (paramBytes c)=true:=by
 cases z <;> cases c <;> decide +kernel
theorem length_data (z : Site) :
  z.image.data.length=(match z with | .key=>80 | .scan=>203568):=by
 rw [payload,fields_length]
 cases z <;> decide +kernel
theorem config_prefix (z : Site) (c : Bool) :
  paramBytes c <+: z.image.data.drop (8*atIndex z c):=by
 rw [payload]
 exact chunkMatchAt_sound _ _ _ (bytes_ok z c)
end A156.KG.Install
end
section
namespace A156.KG.Install
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
def rawWord (c : Bool) (k : Nat):=bytesToWordLE (((paramBytes c).drop (8*k)).take 8)
def Configured (z : Site) (s : MachineState) : Prop :=
 ∀ c k,k < 4→ s.getMem (slot (tablePtr z c) k)=rawWord c k
theorem config_addr (z : Site) (c : Bool) (k : Nat) (hk : k < 4) :
  slot (tablePtr z c) k=baseData z + word (8 * (atIndex z c + k)) ∧
  16777144 ≤ (slot (tablePtr z c) k).toNat:=by
 cases z <;> cases c <;> interval_cases k <;> decide
theorem config_slice (z : Site) (c : Bool) (k : Nat) (hk : k < 4) :
   bytesToWordLE ((z.image.data.drop (8*(atIndex z c+k))).take 8)=rawWord c k:=by
 obtain ⟨tail,e⟩:=config_prefix z c
 have n : (paramBytes c).length=32:=by cases c <;> rfl
 rw [Nat.mul_add,← List.drop_drop,← e,List.drop_append_of_le_length (by omega),
     List.take_append_of_le_length (by rw [List.length_drop];omega)]
 rfl
theorem config_loaded (z : Site) (s : MachineState) :
  Configured z (s.writeBytesAsWords (baseData z) z.image.data):=by
 intro c k hk
 have h : (baseData z).toNat + z.image.data.length + 8 < 2^64:=by
  rw [length_data];cases z <;> decide
 have i : 8 * (atIndex z c + k) < z.image.data.length:=by
  rw [length_data]
  cases z <;> cases c <;> interval_cases k <;> decide
 rw [(config_addr z c k hk).1,word_read s _ _ _ h i]
 exact config_slice z c k hk
variable {z : Site} {s t : MachineState} {d : Nat}
theorem Configured.keep (a : Configured z s)
  (mem : ∀ x : Word,16777144 ≤ x.toNat→ t.getMem x=s.getMem x) :
  Configured z t :=
 fun c k hk=>(mem _ (config_addr z c k hk).2).trans (a c k hk)
theorem param_at (c : Bool) (d : Nat) (hd : d < 8) :
  extractWord32 (rawWord c (d/2)) (d%2)=BitVec.ofNat 32 (param c d):=by
 cases c <;> interval_cases d <;> decide +kernel
theorem Configured.read (a : Configured z s) (c : Bool) (hd : d < 8) :
  s.getWord32 (tablePtr z c + word (4*d))=BitVec.ofNat 32 (param c d):=by
 have eq : alignToDword (tablePtr z c + word (4*d))=slot (tablePtr z c) (d/2) ∧
   byteOffset (tablePtr z c + word (4*d)) / 4=d%2:=by
  cases z <;> cases c <;> interval_cases d <;> decide
 rw [MachineState.getWord32,eq.1,eq.2,a c _ (by omega),param_at c d hd]
end A156.KG.Install
end
section
namespace A156.KG.Install
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
def cursorBase : Site→ Word | .key=>8424808 | .scan=>2110544
def Global (z : Site) (s : MachineState) :=
 z = .scan→ s.getMem Group.global=cursorBase z
structure Prepared (z : Site) (s : MachineState) (xs : List Node) : Prop extends Inputs z s where
 const : Configured z s
 rows : ResultRows z s 0 412 xs
 storage : Global z s
 keep : s.getReg .x18=(match z with | .key=>1 | .scan=>9)
variable {z : Site} {s t : MachineState} {xs : List Node} {h : Hash} {sk : SecretKey}
theorem Unchanged.far (a : Unchanged z s t) (x : Word) (ok : safe z x) :
   t.getMem x=s.getMem x:=by
 apply a
 · intro e;subst x;cases z <;> revert ok <;> unfold safe clear <;> decide
 · intro e;subst x;cases z <;> revert ok <;> unfold safe clear <;> decide
theorem Unchanged.rows (a : Unchanged z s t) (b : ResultRows z s 0 412 xs) :
  ResultRows z t 0 412 xs:=by
 have w : Shield z 412 0 s t:=fun x ok _=>a.far x ok
 exact ⟨b.1,fun k hk=>(w.before (j:=0+k) (by omega) (by omega)).trans (b.2 k hk)⟩
theorem launch (a : Current z s 103) (rows : ResultRows z s 0 412 xs)
   (cfg : Configured z s) (g : Global z s) :
   let t:=invoke z s
   Steps z.image s (setupCost z) (setupCost z) t∧Prepared z t xs∧Unchanged z s t:=by
 obtain ⟨r,p,b,_,_,v⟩:=called a
 have k : Configured z (invoke z s):=by
   apply cfg.keep
   intro x hx
   apply b
   · intro e;subst x;cases z <;> revert hx <;> decide
   · intro e;subst x;cases z <;> revert hx <;> decide
 exact ⟨r,⟨p,k,b.rows rows,
   fun e=>(b Group.global (by cases z <;> decide) (by cases z <;> decide)).trans (g e),
   by cases z <;> exact v⟩,b⟩
structure KeyPrepared (s : MachineState) (xs : List Node) : Prop extends Prepared .key s xs where
 saved : Saved s
 blank : ∀ x : Word,32 ≤ x.toNat→ x.toNat < 16775760→ outside .key 0 412 x→ s.getMem x=0
theorem begin_key (a : BeforeMatch h sk s xs) :
   let t:=invoke .key s
   Steps keygenImage s 10 10 t∧KeyPrepared t xs:=by
 have cfg : Configured .key s :=
   (config_loaded .key initialMachine).keep (fun x hx=>a.statics (by omega))
 obtain ⟨r,b,m⟩:=launch a.toCurrent a.rowsOK cfg (by intro e;cases e)
 have k : Saved (invoke .key s) :=
   ⟨(m _ (by decide) (by decide)).trans a.saved.pair,
     (m _ (by decide) (by decide)).trans a.saved.ret,
     (m _ (by decide) (by decide)).trans a.saved.abi⟩
 refine ⟨r,⟨b,k,?_⟩⟩
 intro x lo hi out
 apply Eq.trans _ (a.blank lo hi out)
 exact m x (by intro e;subst x;revert hi;decide) (by intro e;subst x;revert hi;decide)
end A156.KG.Install
end
section
namespace A156.KG.Install
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
def coord (z : Site) (p : Nat):=p + (match z with | .key=>0 | .scan=>832)
def localAt (z : Site) (p n : Nat):=evalAt z (coord z p) n
def headPC : Site→ Word | .key=>7028 | .scan=>32440
def nIn : Site→ Nat | .key=>31 | .scan=>30
shrincs_block keyIn:=localAt .key 6904 31
shrincs_block scnIn:=localAt .scan 6904 30
shrincs_block keyOut:=localAt .key 7404 15
shrincs_block scnOut:=localAt .scan 7404 15
def bri : Site→ Result | .key=>keyIn.res | .scan=>scnIn.res
def bro : Site→ Result | .key=>keyOut.res | .scan=>scnOut.res
def down (z : Site) (s : MachineState):=(bri z).toState s
def up (z : Site) (s : MachineState):=(bro z).toState s
variable {z : Site} {s t : MachineState} {b p n : Nat} {r : Result}
theorem local_run (e : localAt z p n=some r) (lo : 4096 ≤ p) (hi : p + 4*n ≤ 9168)
   (al : p%4=0) (s : MachineState) (pc : s.pc=setupPC z p) (ok : r.obligs s) :
   Steps z.image s r.steps r.cycles (r.toState s):=by
 refine run_at e ?_ ?_ ?_ s ?_ ok
 · unfold coord;omega
 · unfold coord;cases z <;> simp only <;> omega
 · unfold coord;cases z <;> simp only <;> omega
 · unfold Site.pc Site.addr coord
   unfold setupPC at pc
   cases z <;> simp only [Nat.add_assoc] at pc ⊢ <;> exact pc
structure Room (z : Site) (b : Nat) : Prop where
 low : 15704888 ≤ b
 align : b % 8=0
 high : b+112 ≤ (stack z).toNat
def negOff (j : Nat):=word (0xffffffffffffff90 + 8*j)
def frameAt (b j : Nat):=word (b+8*j)
def localKey (j : Nat) : Addr:=⟨some (.reg .x2),negOff j⟩
theorem Room.top (h : Room z b) : b+112 ≤ 16775760:=by
 have k : (stack z).toNat ≤ 16775760:=by cases z <;> decide
 exact h.high.trans k
theorem Room.addr (h : Room z b) {j : Nat} (hj : j < 14) :
    (frameAt b j).toNat=b+8*j:=by
  have lim:=h.top
  rw [frameAt,word,BitVec.toNat_ofNat]
  omega
theorem Room.valid (h : Room z b) {j : Nat} (hj : j < 14) :
    accessValid (frameAt b j) 8=true:=by
  have lim:=h.top
  have al:=h.align
  simp only [accessValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq,h.addr hj]
  change b+8*j+8 ≤ 16777216∧_
  omega
theorem Room.minus (h : Room z b) (ptr : s.getReg .x2=word (b+112))
  (j : Nat) (hj : j < 14) : s.getReg .x2 + negOff j=frameAt b j:=by
 have lim:=h.top
 apply BitVec.eq_of_toNat_eq
 rw [ptr,h.addr hj,negOff,BitVec.toNat_add,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
 omega
theorem Room.plus (_h : Room z b) (ptr : s.getReg .x2=word b)
  (j : Nat) (_hj : j < 14) : s.getReg .x2 + word (8*j)=frameAt b j:=by
 rw [ptr,frameAt,word,word,word,BitVec.ofNat_add]
theorem Room.input (h : Room z b) (ptr : s.getReg .x2=word (b+112))
  (j : Nat) (hj : j < 14) :
  accessValid (s.getReg .x2 + negOff j) 8=true:=by
 rw [h.minus ptr j hj];exact h.valid hj
theorem Room.output (h : Room z b) (ptr : s.getReg .x2=word b)
  (j : Nat) (hj : j < 14) :
  accessValid (s.getReg .x2 + word (8*j)) 8=true:=by
 rw [h.plus ptr j hj];exact h.valid hj
end A156.KG.Install
end
section
namespace A156.KG.Install
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
variable {z : Site} {s t u : MachineState} {b d i : Nat}
theorem enter (h : Room z b) (ptr : s.getReg .x2=word (b+112))
   (pc : s.pc=setupPC z 6904) :
   Steps z.image s (nIn z) (nIn z) (down z s):=by
 have e : localAt z 6904 (nIn z)=some (bri z):=by cases z; exact keyIn; exact scnIn
 have ok : (bri z).obligs s:=by
   have a:=h.input ptr
   cases z <;> exact ⟨a 0 (by decide),
     a 1 (by decide),
     a 2 (by decide),
     a 3 (by decide),
     a 4 (by decide),
     a 5 (by decide),
     a 6 (by decide),
     a 7 (by decide),
     a 8 (by decide),
     a 9 (by decide),
     a 10 (by decide),
     a 11 (by decide),
     a 12 (by decide),
     a 13 (by decide)⟩
 exact (local_run e (by decide) (by cases z <;> decide) (by decide) s pc ok).of_eq
   (by cases z <;> rfl) (by cases z <;> rfl)
theorem leave (h : Room z b) (ptr : s.getReg .x2=word b)
   (pc : s.pc=setupPC z 7404) :
   Steps z.image s 15 15 (up z s):=by
 have e : localAt z 7404 15=some (bro z):=by cases z;exact keyOut;exact scnOut
 have ok : (bro z).obligs s:=by
   have a:=h.output ptr
   cases z <;> exact ⟨a 1 (by decide),
     a 2 (by decide),
     a 3 (by decide),
     a 4 (by decide),
     a 5 (by decide),
     a 6 (by decide),
     a 7 (by decide),
     a 8 (by decide),
     a 9 (by decide),
     a 10 (by decide),
     a 11 (by decide),
     a 12 (by decide),
     a 13 (by decide)⟩
 exact (local_run e (by decide) (by decide) (by decide) s pc ok).of_eq
   (by cases z <;> rfl) (by cases z <;> rfl)
end A156.KG.Install
end
section
namespace A156.KG.Install
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
def frameReg : Nat→ Reg
 | 1 => .x27
 | 2 => .x26
 | 3 => .x25
 | 4 => .x24
 | 5 => .x23
 | 6 => .x22
 | 7 => .x21
 | 8 => .x20
 | 9 => .x19
 | 10 => .x18
 | 11 => .x9
 | 12 => .x8
 | 13 => .x1
 | _ => .x0
def savedValue (z : Site) (j : Nat) : E :=
 if j=0 then .c (tablePtr z false) else .reg (frameReg j)
def SavedFrame (z : Site) (b : Nat) (s t : MachineState) :=
 ∀ j < 14,t.getMem (frameAt b j)=(savedValue z j).eval s
def ClearFrame (b : Nat) (x : Word):=x.toNat < b∨b+112 ≤ x.toNat
variable {z : Site} {s t u : MachineState} {b d i : Nat}
theorem locations (z : Site) :
  (bri z).st.mem.map Prod.fst=(List.range 14).map localKey:=by cases z <;> rfl
theorem saved (z : Site) (j : Nat) (hj : j < 14) :
  readMem {} (localKey j) (bri z).st.mem=some (savedValue z j,[]):=by
 cases z <;> interval_cases j <;> rfl
theorem save_regs (h : Room z b) (ptr : s.getReg .x2=word (b+112)) :
  SavedFrame z b s (down z s):=by
 intro j hj
 have k : (localKey j).eval s=frameAt b j:=h.minus ptr _ hj
 rw [← k]
 exact (bri z).toState_getMem_of_read s (saved z j hj) (by trivial)
theorem save_outside (h : Room z b) (ptr : s.getReg .x2=word (b+112))
  (x : Word) (outside : ClearFrame b x) :
  (down z s).getMem x=s.getMem x:=by
 apply Result.toState_getMem_frame
 intro kv mem
 have m:=List.mem_map_of_mem (f:=Prod.fst) mem
 rw [locations] at m
 obtain ⟨j,hj,e⟩:=List.mem_map.mp m
 rw [List.mem_range] at hj
 rw [← e,show (localKey j).eval s=frameAt b j from h.minus ptr _ hj]
 intro eq
 subst x
 unfold ClearFrame at outside
 rw [h.addr hj] at outside
 omega
theorem SavedFrame.kept (a : SavedFrame z b s t) (h : Room z b)
  (pres : ∀ x : Word,b ≤ x.toNat→ x.toNat < b+112→ u.getMem x=t.getMem x) :
  SavedFrame z b s u:=by
 intro j hj
 refine (pres _ ?_ ?_).trans (a _ hj) <;> rw [h.addr hj] <;> omega
end A156.KG.Install
end
section
namespace A156.KG.Install
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
def retPC (x : Word):=x &&& 0xfffffffffffffffe#64
structure Return (s t : MachineState) : Prop where
 pc : t.pc=retPC (s.getReg .x1)
 stack : t.getReg .x2=s.getReg .x2
 saved : ∀ j,0 < j→ j < 14→ t.getReg (frameReg j)=s.getReg (frameReg j)
variable {z : Site} {s t u : MachineState} {b d i : Nat}
theorem ret_frame (h : Room z b) (ptr : t.getReg .x2=word b)
  (sv : SavedFrame z b s t) (j : Nat) (lo : 0 < j) (hi : j < 14) :
  (up z t).getReg (frameReg j)=s.getReg (frameReg j):=by
 have v : (up z t).getReg (frameReg j)=t.getMem (t.getReg .x2 + word (8*j)):=by
  cases z <;> interval_cases j <;> rfl
 rw [v,h.plus ptr j hi,sv j hi]
 unfold savedValue
 rw [if_neg (by omega)]
 rfl
theorem ret_at (h : Room z b) (before : s.getReg .x2=word (b+112))
   (ptr : t.getReg .x2=word b) (sv : SavedFrame z b s t) :
   Return s (up z t):=by
 have k : (up z t).pc=retPC ((up z t).getReg (frameReg 13)):=by cases z <;> rfl
 have sp : (up z t).getReg .x2=t.getReg .x2 + word 112:=by cases z <;> rfl
 refine ⟨k.trans (congrArg retPC (ret_frame h ptr sv 13 (by decide) (by decide))),
   ?_,ret_frame h ptr sv⟩
 rw [sp,before,ptr,word,word,word,BitVec.ofNat_add]
theorem restore (h : Room z b) (before : s.getReg .x2=word (b+112))
  (pc : t.pc=setupPC z 7404) (ptr : t.getReg .x2=word b) (sv : SavedFrame z b s t) :
  Steps z.image t 15 15 (up z t)∧Return s (up z t) ∧
   ∀ x,(up z t).getMem x=t.getMem x :=
 ⟨leave h ptr pc,ret_at h before ptr sv,by intro x;cases z <;> rfl⟩
theorem Return.landing (r : Return s t) (e : s.getReg .x1=Install.landing z) :
  t.pc=Install.landing z:=by
 rw [r.pc,e]
 cases z <;> rfl
theorem Return.child (r : Return s t) (e : s.getReg .x1=setupPC z 7272) :
  t.pc=setupPC z 7272:=by
 rw [r.pc,e]
 cases z <;> rfl
end A156.KG.Install
end
section
namespace A156.KG.Install
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
def heap (d i : Nat):=2^d + i
def bias23 : Site→ Word | .key=>188978561024 | .scan=>15704064
def bias24 : Site→ Word | .key=>8424808 | .scan=>188978561024
structure Arguments (z : Site) (s : MachineState) (b d i : Nat) : Prop where
 pc : s.pc=setupPC z 6904
 sp : s.getReg .x2=word (b+112)
 root : s.getReg .x10=word (heap d i)
 depth : s.getReg .x11=word d
 index : s.getReg .x12=word i
 argBase : s.getReg .x13=rowBank z
 argOff : s.getReg .x14=srcBuf z
structure Held (z : Site) (s : MachineState) (b : Nat) : Prop where
 sp : s.getReg .x2=word b
 off : s.getReg .x8=srcBuf z
 base : s.getReg .x9=rowBank z
 cap : s.getReg .x21=tablePtr z true
 v23 : s.getReg .x23=bias23 z
 v24 : s.getReg .x24=bias24 z
 test : s.getReg .x25=9
 stride : s.getReg .x26=44
 one : s.getReg .x27=1
 bits : s.getMem (word b)=tablePtr z false
structure Level (z : Site) (s : MachineState) (b d : Nat) : Prop extends Held z s b where
 depth : s.getReg .x18=word (d+1)
 remain : s.getReg .x22=word (8-d)
structure Head (z : Site) (s : MachineState) (b d i : Nat) : Prop extends Level z s b d where
 pc : s.pc=headPC z
 id : s.getReg .x10=word (heap d i)
 index : s.getReg .x12=word i
variable {z : Site} {s t u : MachineState} {b d i : Nat}
def rootSP (z : Site):=(stack z).toNat - 112
theorem Inputs.args (p : Inputs z s) : Arguments z s (rootSP z) 0 0 :=
 ⟨p.pc,by cases z <;> exact p.sp,p.root,p.depth,p.index,p.argBase,p.argOff⟩
theorem Room.root (z : Site) : Room z (rootSP z) :=
 ⟨by cases z <;> decide,by cases z <;> decide,by cases z <;> decide⟩
theorem before_head (a : Arguments z s b d i) (room : Room z b) (hd : d ≤ 8) :
   let t:=down z s
   Steps z.image s (nIn z) (nIn z) t∧Head z t b d i∧SavedFrame z b s t ∧
     ∀ x,ClearFrame b x→ t.getMem x=s.getMem x:=by
 have path:=enter room a.sp a.pc
 have frame:=save_regs room a.sp
 have e : (down z s).getReg .x18=inc (s.getReg .x11):=by cases z <;> rfl
 have n : (down z s).getReg .x22=(BinOp.w .sub).eval 8 (s.getReg .x11):=by
   cases z <;> rfl
 rw [a.depth] at e n
 have dt : inc (word d)=word (d+1) ∧
     (BinOp.w .sub).eval 8 (word d)=word (8-d):=by interval_cases d <;> decide
 have sp : (down z s).getReg .x2=word b:=by
   cases z <;> exact room.minus a.sp 0 (by decide)
 have stat : Held z (down z s) b :=
   ⟨sp,by cases z <;> exact a.argOff,by cases z <;> exact a.argBase,
     by cases z <;> rfl,by cases z <;> rfl,by cases z <;> rfl,by cases z <;> rfl,
     by cases z <;> rfl,by cases z <;> rfl,frame 0 (by decide)⟩
 exact ⟨path,⟨⟨stat,e.trans dt.1,n.trans dt.2⟩,by cases z <;> rfl,
   by cases z <;> exact a.root,by cases z <;> exact a.index⟩,frame,save_outside room a.sp⟩
end A156.KG.Install
end
section
namespace A156.KG.Install
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
shrincs_block inLeftK:=localAt .key 7240 8
shrincs_block inLeftS:=localAt .scan 7240 8
shrincs_block inRightK:=localAt .key 7272 5
shrincs_block inRightS:=localAt .scan 7272 5
def armL : Site→ Result | .key=>inLeftK.res | .scan=>inLeftS.res
def armR : Site→ Result | .key=>inRightK.res | .scan=>inRightS.res
def pushLeft (z : Site) (s : MachineState):=(armL z).toState s
def loopRight (z : Site) (s : MachineState):=(armR z).toState s
structure Fork (z : Site) (s : MachineState) (b d i : Nat) : Prop extends Level z s b d where
 pc : s.pc=setupPC z 7240
 id : s.getReg .x10=word (heap d i)
 doubled : s.getReg .x19=word (2*i)
structure Suspended (z : Site) (s : MachineState) (b d i : Nat) : Prop extends Level z s b d where
 doubled : s.getReg .x19=word (2*i)
 left : s.getReg .x20=word (2*heap d i)
variable {z : Site} {s t u : MachineState} {b d i : Nat}
theorem forkSmall (hd : d < 8) (hi : i < 2^d) : heap d i < 256:=by
 have x : 2^d ≤ 128:=by interval_cases d <;> decide
 unfold heap
 omega
theorem splitLeft : heap (d+1) (2*i)=2 * heap d i:=by
 rw [heap,heap,Nat.pow_succ]
 omega
theorem splitRight : heap (d+1) (2*i+1)=2 * heap d i + 1:=by
 rw [heap,heap,Nat.pow_succ]
 omega
theorem wordDouble (k : Nat) (h : k<256) :
  (BinOp.w .sll).eval (word k) 1=word (2*k) ∧
  inc (word (2*k))=word (2*k+1):=by
 have all : ∀ x : Fin 256,
   (BinOp.w .sll).eval (word x.val) 1=word (2*x.val) ∧
   inc (word (2*x.val))=word (2*x.val+1):=by decide +kernel
 exact all ⟨k,h⟩
theorem left (a : Fork z s b d i) (h : Room z b) (hd : d < 8) (hi : i < 2^d) :
   let t:=pushLeft z s
   Steps z.image s 8 8 t∧Arguments z t (b-112) (d+1) (2*i) ∧
     t.getReg .x1=setupPC z 7272∧Suspended z t b d i ∧
     ∀ x : Word,t.getMem x=s.getMem x:=by
 have e : localAt z 7240 8=some (armL z):=by cases z;exact inLeftK;exact inLeftS
 have path:=local_run e (by decide) (by decide) (by decide) s a.pc (by cases z <;> trivial)
 have twice : (pushLeft z s).getReg .x20=(BinOp.w .sll).eval (s.getReg .x10) 1 :=
   by cases z <;> rfl
 rw [a.id,(wordDouble _ (forkSmall hd hi)).1] at twice
 have fr : Level z (pushLeft z s) b d:=by
   cases z <;> exact ⟨⟨a.sp,a.off,a.base,a.cap,a.v23,a.v24,a.test,a.stride,a.one,a.bits⟩,
     a.depth,a.remain⟩
 have reb : b-112+112=b:=by have:=h.low;omega
 refine ⟨path.of_eq (by cases z <;> rfl) (by cases z <;> rfl),
   ⟨by cases z <;> rfl,?_,?_,by cases z <;> exact a.depth,
     by cases z <;> exact a.doubled,by cases z <;> exact a.base,by cases z <;> exact a.off⟩,
   by cases z <;> rfl,⟨fr,by cases z <;> exact a.doubled,twice⟩,by intro x;cases z <;> rfl⟩
 · rw [reb]; exact fr.sp
 · rw [splitLeft]; cases z <;> exact twice
end A156.KG.Install
end
section
namespace A156.KG.Install
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
variable {z : Site} {s t u : MachineState} {b d i : Nat}
theorem Suspended.resume (a : Suspended z s b d i) (r : Return s t)
  (kept : t.getMem (word b)=s.getMem (word b)) : Suspended z t b d i:=by
 have save (j : Nat) (h : 0<j) (k : j<14):=r.saved j h k
 exact ⟨⟨⟨r.stack.trans a.sp,
  (save 12 (by decide) (by decide)).trans a.off,
  (save 11 (by decide) (by decide)).trans a.base,
  (save 7 (by decide) (by decide)).trans a.cap,
  (save 5 (by decide) (by decide)).trans a.v23,
  (save 4 (by decide) (by decide)).trans a.v24,
  (save 3 (by decide) (by decide)).trans a.test,
  (save 2 (by decide) (by decide)).trans a.stride,
  (save 1 (by decide) (by decide)).trans a.one,
  kept.trans a.bits⟩,(save 10 (by decide) (by decide)).trans a.depth,
  (save 6 (by decide) (by decide)).trans a.remain⟩,
  (save 9 (by decide) (by decide)).trans a.doubled,
  (save 8 (by decide) (by decide)).trans a.left⟩
theorem right (a : Suspended z s b d i) (pc : s.pc=setupPC z 7272)
   (hd : d < 8) (hi : i < 2^d) :
   let t:=loopRight z s
   Steps z.image s 5 5 t∧Head z t b (d+1) (2*i+1) ∧ ∀ x : Word,t.getMem x=s.getMem x:=by
 have e : localAt z 7272 5=some (armR z):=by cases z;exact inRightK;exact inRightS
 have path:=local_run e (by decide) (by decide) (by decide) s pc (by cases z <;> trivial)
 have u : (loopRight z s).getReg .x10=inc (s.getReg .x20):=by cases z <;> rfl
 have v : (loopRight z s).getReg .x12=s.getReg .x19 + word 1:=by cases z <;> rfl
 have p : (loopRight z s).getReg .x18=inc (s.getReg .x18):=by cases z <;> rfl
 have q : (loopRight z s).getReg .x22=s.getReg .x22 + 0xffffffffffffffff#64 :=
   by cases z <;> rfl
 rw [a.left,(wordDouble _ (forkSmall hd hi)).2,← splitRight] at u
 rw [a.doubled,word,word,← BitVec.ofNat_add] at v
 have less : inc (word (d+1))=word (d+1+1) ∧
     word (8-d) + 0xffffffffffffffff#64=word (8-(d+1)):=by
   interval_cases d <;> decide
 rw [a.depth,less.1] at p
 rw [a.remain,less.2] at q
 have fr : Held z (loopRight z s) b:=by
   cases z <;> exact ⟨a.sp,a.off,a.base,a.cap,a.v23,a.v24,a.test,a.stride,a.one,a.bits⟩
 exact ⟨path.of_eq (by cases z <;> rfl) (by cases z <;> rfl),
   ⟨⟨fr,p,q⟩,by cases z <;> rfl,u,v⟩,by intro x;cases z <;> rfl⟩
end A156.KG.Install
end
section
namespace A156.KG.Install
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
def leafAt (d i : Nat) : Bool:=decide (d=8∨d=7∧156 ≤ 2*i)
def bitCount (d i : Nat) :=
 if leafAt d i || decide (d=7∨d=6∧156 ≤ 4*i) then 0 else param false d
def limitAt (d i : Nat):=if leafAt d i then 12 else param true d
def maskAt (d i : Nat):=2 ^ bitCount d i - 1
def increase (d i : Nat):=if d=0 then 0 else limitAt d i
def reserve (d i : Nat):=(if leafAt d i then 1 else 3) * increase d i
def structureAt : Nat→ Nat→ Nat→ Frozen.Tr
 | 0,_,_ => .tip 12
 | m+1,d,i =>
   if leafAt d i then .tip 12
   else .join (bitCount d i) (limitAt d i)
      (structureAt m (d+1) (2*i)) (structureAt m (d+1) (2*i+1))
theorem correspondence {m d : Nat} (h : m+d=8) (i : Nat) :
    structureAt m d i=Frozen.shape 3 156 m d i:=by
  induction m generalizing d i with
  | zero=>rfl
  | succ m ih =>
    have tip : leafAt d i=true ↔ m=0∧156 ≤ 2*i:=by
      unfold leafAt;rw [decide_eq_true_eq];omega
    rw [structureAt,Frozen.shape]
    by_cases l : leafAt d i=true
    · rw [if_pos l,if_pos (tip.mp l)];rfl
    rw [if_neg l,if_neg (fun k=>l (tip.mpr k)),ih (by omega),ih (by omega)]
    have bit : bitCount d i =
        if m=0∨m=1∧156 ≤ 4*i then 0 else Frozen.mBit 3 (d+1):=by
      simp only [bitCount,Bool.or_eq_true,l,decide_eq_true_eq]
      by_cases e : m=0∨m=1∧156 ≤ 4*i
      · rw [if_pos (by simp; omega),if_pos e]
      · rw [if_neg (by simp; omega),if_neg e]
        rfl
    rw [bit,limitAt,if_neg l]
    rfl
abbrev U32:=BitVec 32
def small (n : Nat):=BitVec.ofNat 32 n
def cellAt (z : Site) (k j : Nat):=word ((cursorBase z).toNat + 44*k + 4*j)
structure Tape where
 base : U32
 off : U32
 grid : Fin 512→ Fin 11→ U32
def tape (z : Site) (s : MachineState) : Tape :=
 ⟨low (s.getMem (rowBank z)),low (s.getMem (srcBuf z)),
  fun k j=>s.getWord32 (cellAt z k.val j.val)⟩
def Tape.record (a : Tape) (d i : Nat) : Nat→ U32
 | 0=>small (8-d)
 | 1=>small i
 | 2=>if leafAt d i then 1 else 0
 | 3=>small (maskAt d i)
 | 4=>small (limitAt d i)
 | 5=>a.base
 | 6=>a.off
 | _=>0
def Tape.emit (a : Tape) (d i : Nat) : Tape :=
 ⟨a.base + small (reserve d i),a.off + small (increase d i),
  fun k j=>if k.val=heap d i then a.record d i j.val else a.grid k j⟩
def chart : Nat→ Nat→ Nat→ Tape→ Tape
 | 0,d,i,a=>a.emit d i
 | m+1,d,i,a =>
  if leafAt d i then a.emit d i
  else chart m (d+1) (2*i+1) (chart m (d+1) (2*i) (a.emit d i))
def size : Nat→ Nat→ Nat→ Nat
 | 0,_,_=>1
 | m+1,d,i =>
  if leafAt d i then 1
  else 1 + size m (d+1) (2*i) + size m (d+1) (2*i+1)
end A156.KG.Install
end
section
namespace A156.KG.Install
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
def OutsideTree (z : Site) (x : Word) :=
 x.toNat < (cursorBase z).toNat∨(cursorBase z).toNat + 22528 ≤ x.toNat
def Stable (z : Site) (x : Word) :=
 OutsideTree z x∧x ≠ rowBank z∧x ≠ srcBuf z
def Stay (z : Site) (b : Nat) (s t : MachineState) :=
 ∀ x : Word,Stable z x→ (x.toNat < 15704888∨b ≤ x.toNat)→ t.getMem x=s.getMem x
def Environment (z : Site) (s : MachineState):=Configured z s∧Global z s
variable {z : Site} {s t u : MachineState} {b d i : Nat}
theorem area (z : Site) :
  (cursorBase z).toNat % 8=0∧(cursorBase z).toNat + 22528 ≤ 15704880 ∧
  (stack z).toNat ≤ (rowBank z).toNat∧(stack z).toNat ≤ (srcBuf z).toNat:=by
 cases z <;> decide
theorem clean (z : Site) (x : Word) (low : 15704888 ≤ x.toNat)
  (hi : x.toNat < (stack z).toNat) : Stable z x:=by
 have a:=area z
 refine ⟨Or.inr (by omega),?_,?_⟩ <;> intro e <;> subst x <;> omega
theorem Stay.trans (a : Stay z b s t) (r : Stay z b t u) : Stay z b s u :=
 fun x hx k=>(r x hx k).trans (a x hx k)
theorem Stay.of_mem (z : Site) (b : Nat) (m : ∀ x,t.getMem x=s.getMem x) :
  Stay z b s t:=fun x _ _=>m x
theorem Stay.up (a : Stay z b s t) : Stay z (b+112) s t:=by
 intro x ok outside
 exact a x ok (by omega)
theorem Stay.saved (a : Stay z b t u) (h : Room z b) (sv : SavedFrame z b s t) :
  SavedFrame z b s u:=by
 apply sv.kept h
 intro x lo hi
 exact a x (clean z x (h.low.trans lo) (hi.trans_le h.high)) (.inr lo)
theorem Stay.head (a : Stay z b s t) (h : Room z b) :
  t.getMem (word b)=s.getMem (word b):=by
 have e : (word b).toNat=b:=h.addr (j:=0) (by decide)
 exact a _ (clean z _ (e.symm ▸ h.low) (by rw [e];have:=h.high;omega)) (.inr e.ge)
theorem Stay.env (a : Stay z b s t) (h : b ≤ (stack z).toNat) (env : Environment z s) :
   Environment z t:=by
 refine ⟨env.1.keep ?_,fun e => ?_⟩
 · intro x hx
   have w : (stack z).toNat ≤ 16777144∧(rowBank z).toNat < 16777144 ∧
       (srcBuf z).toNat < 16777144:=by cases z <;> decide
   have l:=area z
   refine a x ⟨Or.inr (by omega),?_,?_⟩ (.inr (by omega)) <;> intro k <;> subst x <;> omega
 · exact (a Group.global (by cases z <;> unfold Stable OutsideTree <;> decide)
     (.inl (by decide))).trans (env.2 e)
theorem during_save (h : Room z b) (sp : s.getReg .x2=word (b+112)) :
  Stay z (b+112) s (down z s):=by
 intro x _ hx
 have:=h.low
 exact save_outside h sp x (by unfold ClearFrame;omega)
end A156.KG.Install
end
section
namespace A156.KG.Install
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
variable {z : Site} {s t u : MachineState} {b d i : Nat}
variable {m k j : Nat}
theorem cell_pos (z : Site) (hk : k<512) (hj : j<11) :
  (cellAt z k j).toNat=(cursorBase z).toNat + 44*k + 4*j:=by
 have w:=area z
 rw [cellAt,word,BitVec.toNat_ofNat]
 omega
theorem cell_align (z : Site) (hk : k<512) (hj : j<11) :
  (alignToDword (cellAt z k j)).toNat < 15704888:=by
 have w:=area z
 rw [alignToDword_toNat,cell_pos z hk hj]
 omega
theorem tape_kept (z : Site)
  (keep : ∀ x : Word,(x.toNat < 15704888∨(stack z).toNat ≤ x.toNat)→
   t.getMem x=s.getMem x) : tape z t=tape z s:=by
 have rows:=keep (rowBank z) (Or.inr (area z).2.2.1)
 have src:=keep (srcBuf z) (Or.inr (area z).2.2.2)
 unfold tape
 rw [rows,src]
 congr 1
 funext k j
 unfold MachineState.getWord32
 rw [keep _ (.inl (cell_align z k.isLt j.isLt))]
theorem tape_same (z : Site) (m : ∀ x : Word,t.getMem x=s.getMem x) :
  tape z t=tape z s:=tape_kept z (fun x _=>m x)
theorem tape_down (h : Room z b) (a : Arguments z s b d i) :
  tape z (down z s)=tape z s:=by
 apply tape_kept
 intro x ok
 have:=h.low
 have:=h.high
 exact save_outside h a.sp x (by unfold ClearFrame;omega)
structure Space (z : Site) (b m : Nat) : Prop extends Room z b where
 depth : 15704888 + m*112 ≤ b
theorem Space.root (z : Site) : Space z (rootSP z) 8 :=
 ⟨Room.root z,by cases z <;> decide⟩
theorem Space.left (h : Space z b (m+1)) : Space z (b-112) m:=by
 have w:=h.depth
 have e:=h.align
 have v:=h.high
 exact ⟨⟨by omega,by omega,by omega⟩,by omega⟩
theorem Space.right (h : Space z b (m+1)) : Space z b m :=
 ⟨h.toRoom,by have:=h.depth;omega⟩
end A156.KG.Install
end
section
namespace A156.KG.Install
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
structure Stop (z : Site) (b : Nat) (s : MachineState) : Prop where
 pc : s.pc=setupPC z 7404
 sp : s.getReg .x2=word b
def AtBranch (z : Site) (b d i : Nat) (s : MachineState) : Prop :=
 if leafAt d i then Stop z b s else Fork z s b d i
def Single (z : Site) := ∀ {s : MachineState} {b d i : Nat},
  d ≤ 8→ i < 2^d→ Room z b→ Environment z s→ Head z s b d i→
    ∃ t n c,Steps z.image s n c t∧c ≤ 100∧Stay z b s t ∧
      tape z t=(tape z s).emit d i∧AtBranch z b d i t
def Subtree (z : Site) (m : Nat) := ∀ {s : MachineState} {b d i : Nat},
  m+d=8→ i < 2^d→ Space z b m→ Environment z s→ Head z s b d i→
    ∃ t n c,Steps z.image s n c t∧c ≤ 159*size m d i∧Stay z b s t ∧
      tape z t=chart m d i (tape z s)∧Stop z b t
def Procedure (z : Site) (m : Nat) := ∀ {s : MachineState} {b d i : Nat},
  m+d=8→ i < 2^d→ Space z b m→ Environment z s→ Arguments z s b d i→
    ∃ t n c,Steps z.image s n c t∧c ≤ 159*size m d i+46∧Stay z (b+112) s t ∧
      tape z t=chart m d i (tape z s)∧Return s t
variable {z : Site} {s t u : MachineState} {b d i : Nat}
variable {m : Nat}
theorem procedure (run : Subtree z m) : Procedure z m:=by
 intro s b d i lev hi space env args
 have room:=space.toRoom
 obtain ⟨a,head,sv,_⟩:=before_head args room (by omega)
 have mem:=during_save room args.sp
 have cfg:=mem.env room.high env
 obtain ⟨t,n,c,r,cap,stay,store,stop⟩:=run lev hi space cfg head
 obtain ⟨u,ret,back⟩:=restore room args.sp stop.pc stop.sp (stay.saved room sv)
 rw [tape_down room args] at store
 have ok:=(mem.trans stay.up).trans (Stay.of_mem z (b+112) back)
 have h : nIn z ≤ 31:=by cases z <;> decide
 exact ⟨_,_,_,(a.trans r).trans u,by omega,ok,(tape_same _ back).trans store,ret⟩
theorem last_node (single : Single z) : Subtree z 0:=by
 intro s b d i lev hi space env head
 have hd : d=8:=by omega
 obtain ⟨t,n,c,w,fee,st,tm,f⟩:=single (by omega) hi space.toRoom env head
 rw [AtBranch,if_pos (show leafAt d i=true by simp [leafAt,hd])] at f
 exact ⟨_,_,_,w,fee.trans (by rw [size];decide),st,tm,f⟩
end A156.KG.Install
end
section
namespace A156.KG.Install
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
variable {z : Site} {s t u : MachineState} {b d i : Nat}
variable {m : Nat}
theorem to_right (sub : Procedure z m) (lev : m+1+d=8) (hi : i < 2^d)
   (space : Space z b (m+1)) (env : Environment z s) (p : Fork z s b d i) :
   ∃ t n c,Steps z.image s n c t∧c ≤ 159*size m (d+1) (2*i)+59 ∧
     Stay z b s t∧tape z t=chart m (d+1) (2*i) (tape z s) ∧
     Head z t b (d+1) (2*i+1):=by
 have room:=space.toRoom
 obtain ⟨f,args,ra,old,fr⟩:=left p room (by omega) hi
 have a:=Stay.of_mem z b fr
 have low : b ≤ (stack z).toNat:=by have:=room.high;omega
 have small : 2*i < 2^(d+1):=by rw [Nat.pow_succ];omega
 obtain ⟨u,n,c,k,cap,memory,tab,ret⟩:=sub (by omega) small space.left (a.env low env) args
 rw [show b-112+112=b by have:=room.low;omega] at memory
 have resumed:=old.resume ret (memory.head room)
 obtain ⟨go,head,stay⟩:=right resumed (ret.child ra) (by omega) hi
 rw [tape_same z fr] at tab
 exact ⟨_,_,_,(f.trans k).trans go,by omega,
   (a.trans memory).trans (Stay.of_mem z b stay),(tape_same z stay).trans tab,head⟩
theorem advance (single : Single z) (ih : Subtree z m) : Subtree z (m+1):=by
 intro s b d i lev hi space env head
 obtain ⟨t,n,c,r,cap,stable,tape_eq,atEdge⟩:=single (by omega) hi space.toRoom env head
 by_cases tip : leafAt d i=true
 · rw [AtBranch,if_pos tip] at atEdge
   refine ⟨_,_,_,r,cap.trans ?_,stable,?_,atEdge⟩
   · rw [size,if_pos tip];decide
   · rw [chart,if_pos tip,tape_eq]
 rw [AtBranch,if_neg tip] at atEdge
 have low : b ≤ (stack z).toNat:=by have:=space.high;omega
 obtain ⟨l,n₁,c₁,q,fee,fr,tm,now⟩:=to_right (procedure ih) lev hi space
   (stable.env low env) atEdge
 obtain ⟨u,n₂,c₂,v,lim,keep,save,stop⟩ := ih (by omega)
   (show 2*i+1 < 2^(d+1) by rw [Nat.pow_succ];omega) space.right
   ((stable.trans fr).env low env) now
 refine ⟨_,_,_,(r.trans q).trans v,?_,(stable.trans fr).trans keep,?_,stop⟩
 · rw [size,if_neg tip];omega
 · rw [chart,if_neg tip,save,tm,tape_eq]
theorem recursive (single : Single z) (m : Nat) : Subtree z m:=by
 induction m with
 | zero=>exact last_node single
 | succ m ih=>exact advance single ih
end A156.KG.Install
end
section
namespace A156.KG.Install
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
def total (f : Nat→ Nat→ Nat) : Nat→ Nat→ Nat→ Nat
 | 0,d,i=>f d i
 | m+1,d,i =>
  if leafAt d i then f d i
  else f d i + total f m (d+1) (2*i) + total f m (d+1) (2*i+1)
theorem total_size : size 8 0 0=411:=by decide +kernel
theorem total_store : total reserve 8 0 0=150810:=by decide +kernel
theorem total_order : total increase 8 0 0=51918:=by decide +kernel
theorem chart_count (m d i : Nat) (a : Tape) :
   (chart m d i a).base=a.base + small (total reserve m d i) ∧
   (chart m d i a).off=a.off + small (total increase m d i):=by
 induction m generalizing d i a with
 | zero=>exact ⟨rfl,rfl⟩
 | succ m ih =>
   rw [chart,total,total]
   by_cases tip : leafAt d i=true
   · simp only [if_pos tip,Tape.emit,and_self]
   simp only [if_neg tip]
   obtain ⟨b₁,o₁⟩:=ih (d+1) (2*i) (a.emit d i)
   obtain ⟨b₂,o₂⟩:=ih (d+1) (2*i+1) (chart m (d+1) (2*i) (a.emit d i))
   rw [b₂,o₂,b₁,o₁]
   simp only [Tape.emit,small,BitVec.ofNat_add,BitVec.add_assoc,and_self]
theorem chart_zero (a : Tape) (l : a.base=0) (r : a.off=0) :
  (chart 8 0 0 a).base=150810∧(chart 8 0 0 a).off=51918:=by
 obtain ⟨p,q⟩:=chart_count 8 0 0 a
 rw [p,q,total_store,total_order,l,r]
 exact ⟨rfl,rfl⟩
end A156.KG.Install
end
section
namespace A156.KG.Install
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
attribute [local irreducible] chart
def Outer (z : Site) (s t : MachineState):=Stay z (stack z).toNat s t
structure Installed (z : Site) (s t : MachineState) (xs : List Node) : Prop where
 pc : t.pc=landing z
 sp : t.getReg .x2=stack z
 ret : Return s t
 x18 : t.getReg .x18=(match z with | .key=>1 | .scan=>9)
 cfg : Environment z t
 mem : Outer z s t
 rows : ResultRows z t 0 412 xs
 tape_eq : tape z t=chart 8 0 0 (tape z s)
 last : low (t.getMem (rowBank z))=150810
 order : low (t.getMem (srcBuf z))=51918
variable {z : Site} {s t u : MachineState} {b d i : Nat}
variable {xs : List Node}
theorem Outer.rows (r : Outer z s t) (a : ResultRows z s 0 412 xs) :
   ResultRows z t 0 412 xs:=by
 refine ⟨a.1,?_⟩
 intro k hk
 have pos:=base_below z
 have ok (j : Nat) (hj : j ≤ 16) :
     t.getMem (rowAt z (0+k) + word j)=s.getMem (rowAt z (0+k) + word j):=by
   let x:=rowAt z (0+k) + word j
   have cell : x.toNat=(imageBase z).toNat + 24*(0+k) + j:=row_position z _ _ (by omega) hj
   have layout : (imageBase z).toNat + 24*412 ≤ (cursorBase z).toNat ∨
       (cursorBase z).toNat + 22528 ≤ (imageBase z).toNat:=by cases z <;> decide
   have loc:=area z
   refine r x ⟨?_,?_,?_⟩ (Or.inl (by omega))
   · unfold OutsideTree;omega
   · intro e;rw [e] at cell;omega
   · intro e;rw [e] at cell;omega
 have h0:=ok 0 (by decide)
 rw [show word 0=0#64 by rfl,BitVec.add_zero] at h0
 rw [← a.2 k hk,loadAt,loadAt,h0]
 exact congrArg₂ (fun x y=>Triple.mk _ x y) (ok 8 (by decide)) (ok 16 (by decide))
theorem Outer.saved (a : Outer .key s t) (sv : Saved s) : Saved t:=by
 refine ⟨(a _ ?_ ?_).trans sv.pair,(a _ ?_ ?_).trans sv.ret,(a _ ?_ ?_).trans sv.abi⟩
 all_goals first | (unfold Stable OutsideTree;decide) | decide
theorem installed (sub : Single z) (p : Prepared z s xs) :
   ∃ t n c,Steps z.image s n c t∧c ≤ 65395∧Installed z s t xs:=by
 have env : Environment z s:=⟨p.const,p.storage⟩
 obtain ⟨t,n,c,r,h,w,e,ret⟩ := procedure (recursive sub 8) (show 8+0=8 by decide)
   (by decide) (Space.root z) env p.toInputs.args
 rw [total_size] at h
 rw [show rootSP z + 112=(stack z).toNat by cases z <;> rfl] at w
 have q:=chart_zero (tape z s) p.base p.off
 rw [← e] at q
 exact ⟨_,_,_,r,h,⟨ret.landing p.ra,ret.stack.trans p.sp,ret,
   by cases z <;> exact (ret.saved 10 (by decide) (by decide)).trans p.keep,
   w.env le_rfl env,w,Outer.rows w p.rows,e,q.1,q.2⟩⟩
end A156.KG.Install
end
section
namespace A156.KG.Nodes
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
inductive Port where
 | grid (k : Fin 512) (j : Fin 11)
 | base
 | off
 deriving DecidableEq
def Port.atSite (z : Site) : Port→ Word
 | .grid k j=>cellAt z k.val j.val
 | .base=>rowBank z
 | .off=>srcBuf z
def Port.read (a : Tape) : Port→ U32
 | .grid k j=>a.grid k j
 | .base=>a.base
 | .off=>a.off
variable {z : Site} {s t u : MachineState} {k j d i b : Nat}
theorem Port.mem (s : MachineState) (z : Site) (p : Port) :
  p.read (tape z s)=s.getWord32 (p.atSite z):=by cases p <;> cases z <;> rfl
theorem ext_tape {a r : Tape} (eq : ∀ p : Port,p.read a=p.read r) : a=r:=by
  cases a;cases r
  congr 1
  · exact eq .base
  · exact eq .off
  · funext k j; exact eq (.grid k j)
theorem Port.safe (z : Site) (p : Port) : accessValid (p.atSite z) 4=true:=by
 cases p with
 | base | off=>cases z <;> decide
 | grid k j =>
  have w:=area z
  simp only [atSite,accessValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq,cell_pos z k.isLt j.isLt]
  change _ + 4 ≤ 16777216∧_
  omega
theorem Port.align (z : Site) (p : Port) : (p.atSite z).toNat % 4=0:=by
 have w:=p.safe z
 rw [accessValid,Bool.and_eq_true,decide_eq_true_eq] at w
 exact w.2
theorem Port.inj (z : Site) : Function.Injective (Port.atSite z):=by
 intro p q eq
 have w:=congrArg BitVec.toNat eq
 have space:=area z
 have low:=base_below z
 cases p <;> cases q <;> try rfl
 · rename_i k j l m
   rw [atSite,atSite,cell_pos z k.isLt j.isLt,cell_pos z l.isLt m.isLt] at w
   rw [show k=l by omega,show j=m by omega]
 all_goals first
   | (rename_i k j;rw [atSite,atSite,cell_pos z k.isLt j.isLt] at w;omega)
   | (cases z <;> revert eq <;> exact fun bad=>False.elim (absurd bad (by decide)))
theorem Port.unstable (z : Site) (p : Port) : ¬ Stable z (alignToDword (p.atSite z)):=by
 intro st
 cases p with
 | base =>
  apply st.2.1; cases z <;> rfl
 | off =>
  apply st.2.2; cases z <;> rfl
 | grid k j =>
  have e:=st.1
  have a:=(area z).1
  unfold OutsideTree at e
  rw [alignToDword_toNat,atSite,cell_pos z k.isLt j.isLt] at e
  omega
end A156.KG.Nodes
end
section
namespace A156.KG.Nodes
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
abbrev Journal:=List (Port × U32)
def readBack (a : Tape) (p : Port) : Journal→ U32
 | []=>p.read a
 | (q,v)::tail=>if p=q then v else readBack a p tail
theorem read_append (a g : Tape) (xs ys : Journal) (p : Port)
  (w : p.read g=readBack a p xs) : readBack a p (ys++xs)=readBack g p ys:=by
 induction ys with
 | nil=>exact w.symm
 | cons v k ih=>obtain ⟨q,b⟩:=v;rw [List.cons_append,readBack,readBack,ih]
structure Effects (z : Site) (s t : MachineState) (w : Journal) : Prop where
 stable : ∀ x,Stable z x→ t.getMem x=s.getMem x
 view : ∀ p : Port,p.read (tape z t)=readBack (tape z s) p w
variable {z : Site} {s t u : MachineState} {k j d i b : Nat}
variable {p q : Port} {v : U32} {xs ys : Journal}
theorem Effects.stay (a : Effects z s t xs) (b : Nat) : Stay z b s t :=
 fun x hx _=>a.stable x hx
theorem Effects.trans (a : Effects z s t xs) (e : Effects z t u ys) : Effects z s u (ys++xs) :=
 ⟨fun x k=>(e.stable x k).trans (a.stable x k),
  fun p=>(e.view p).trans (read_append _ _ _ _ _ (a.view p)).symm⟩
theorem Effects.plain (z : Site) (m : ∀ x,t.getMem x=s.getMem x) : Effects z s t [] :=
 ⟨fun x _=>m x,fun p=>congrArg (fun a=>p.read a) (tape_same z m)⟩
theorem Effects.bitptr (a : Effects z s t xs) (r : Room z b) :
  t.getMem (word b)=s.getMem (word b):=(a.stay b).head r
theorem read_after_write (x y : Word) (ax : x.toNat%4=0) (ay : y.toNat%4=0)
   (s : MachineState) (v : U32) :
   (s.setWord32 x v).getWord32 y=if y=x then v else s.getWord32 y:=by
 have i : byteOffset x / 4 < 2:=by rw [byteOffset_eq];omega
 have j : byteOffset y / 4 < 2:=by rw [byteOffset_eq];omega
 by_cases eq : y=x
 · subst y
   rw [if_pos rfl,MachineState.getWord32,MachineState.setWord32,MachineState.getMem_setMem_eq]
   exact extractWord32_replaceWord32_same _ _ i _
 rw [if_neg eq,MachineState.getWord32,MachineState.setWord32,MachineState.getWord32]
 by_cases d : alignToDword y=alignToDword x
 · rw [d,MachineState.getMem_setMem_eq]
   apply extractWord32_replaceWord32_other _ _ _ i j
   intro c
   have h:=congrArg BitVec.toNat d
   rw [alignToDword_toNat,alignToDword_toNat] at h
   rw [byteOffset_eq,byteOffset_eq] at c
   exact eq (BitVec.eq_of_toNat_eq (by omega))
 rw [MachineState.getMem_setMem_ne d]
def put (z : Site) (s : MachineState) (p : Port) (v : U32) (pc : Word) :=
 (s.setWord32 (p.atSite z) v).setPC pc
theorem put_effect (z : Site) (s : MachineState) (p : Port) (v : U32) (pc : Word) :
   Effects z s (put z s p v pc) [(p,v)]:=by
 refine ⟨?_,?_⟩
 · intro x h
   have e : x ≠ alignToDword (p.atSite z):=fun a=>p.unstable z (a ▸ h)
   rw [put,MachineState.getMem_setPC,MachineState.setWord32,MachineState.getMem_setMem_ne e]
 · intro q
   rw [Port.mem,put,show ∀ (t : MachineState) (a : Word),(t.setPC pc).getWord32 a =
     t.getWord32 a from fun _ _=>rfl,read_after_write _ _ (p.align z) (q.align z),
     readBack,readBack,Port.mem]
   simp only [(Port.inj z).eq_iff]
end A156.KG.Nodes
end
