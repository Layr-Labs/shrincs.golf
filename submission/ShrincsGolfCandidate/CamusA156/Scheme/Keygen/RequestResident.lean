-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Keygen.ChildRequest
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 520000
set_option maxRecDepth 10000
section
namespace A156.KG.Request
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Root A156.KG.Child
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
shrincs_block sendT:=run 10360 12
shrincs_block sendJ:=run 10820 12
def sendBlock (tip : Bool):=if tip then sendT.res else sendJ.res
def posted (tip : Bool) (s : MachineState):=(sendBlock tip).toState s
def channel (j : Nat) : Addr:=⟨some (.reg .x2),word (48+8*j)⟩
def part (tip : Bool) : Nat→ E
 | 0 => .reg .x10
 | 2 => .reg (if tip then .x16 else .x12)
 | 3 => .reg (if tip then .x17 else .x16)
 | 4 => .reg (if tip then .x6 else .x17)
 | 5 => .reg (if tip then .x12 else .x5)
 | _ => .c 0
def Parts (tip : Bool) (s : MachineState) (i j n : Nat) (x y : Node) :=
 ∀ k<8,(part tip k).eval s=(Chain.words 3 i j n [x,y]).getD k 0
theorem channel_addr (sp : s.getReg .x2=word b) (k : Nat) :
  (channel k).eval s=pos b (48+8*k):=by
 change s.getReg .x2+word (48+8*k)=_
 rw [sp];rfl
theorem channel_data (tip : Bool) (k : Nat) (hk : k<8) :
  readMem {} (channel k) (sendBlock tip).st.mem=some (part tip k,[]):=by
 cases tip <;> interval_cases k <;> rfl
theorem channel_frame (tip : Bool) (r : Child.Space b) (sp : s.getReg .x2=word b) :
  Private b s (posted tip s):=by
 have slots : (sendBlock tip).st.mem.map Prod.fst=(List.range 8).reverse.map channel:=by
  cases tip <;> rfl
 intro v clear
 apply Result.toState_getMem_frame
 intro kv mem
 have m:=List.mem_map_of_mem (f:=Prod.fst) mem
 rw [slots] at m
 obtain ⟨j,hj,e⟩:=List.mem_map.mp m
 rw [List.mem_reverse,List.mem_range] at hj
 rw [← e,channel_addr sp]
 intro eq
 subst v
 rw [posAddr r (by omega)] at clear
 omega
theorem sent (sp : s.getReg .x2=word b) (data : Parts tip s i j n x y) :
   Sent (posted tip s) b i j n x y:=by
 refine ⟨?_,by cases tip <;> rfl,?_,by cases tip <;> rfl,?_⟩
 · change _=word b+word 48;rw [← sp];cases tip <;> rfl
 · change _=word b+word 16;rw [← sp];cases tip <;> rfl
 · intro k hk
   rw [← channel_addr sp]
   exact ((sendBlock tip).toState_getMem_of_read s (channel_data tip k hk) (by trivial)).trans
     (data k hk)
theorem send (pc : s.pc=after tip 10360) (sp : s.getReg .x2=word b) (r : Child.Space b) :
   Steps keygenImage s 12 12 (posted tip s)∧(posted tip s).pc=after tip 10408:=by
 have q j:=posReg (s:=s) (j:=j) r
 refine ⟨?_,by cases tip <;> rfl⟩
 cases tip
 · exact Child.block (by unfold Child.placed;decide) sendJ pc
     ⟨q 104 (by decide) (by decide) sp,
       q 96 (by decide) (by decide) sp,
       q 88 (by decide) (by decide) sp,
       q 80 (by decide) (by decide) sp,
       q 72 (by decide) (by decide) sp,
       q 64 (by decide) (by decide) sp,
       q 56 (by decide) (by decide) sp,
       q 48 (by decide) (by decide) sp⟩
 · exact Child.block (by unfold Child.placed;decide) sendT pc
     ⟨q 104 (by decide) (by decide) sp,
       q 96 (by decide) (by decide) sp,
       q 88 (by decide) (by decide) sp,
       q 80 (by decide) (by decide) sp,
       q 72 (by decide) (by decide) sp,
       q 64 (by decide) (by decide) sp,
       q 56 (by decide) (by decide) sp,
       q 48 (by decide) (by decide) sp⟩
end A156.KG.Request
end
section
namespace A156.KG.Request
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Root A156.KG.Child
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {vs rows : List Node} {h : Hash}
structure Data (s : MachineState) (k idx : Nat) (vs : List Node) : Prop where
 id : k<512
 fits : idx+vs.length<150810
 base : cursorField s k 5=small idx
 count : cursorField s k 7=small vs.length
 magic : HasReciprocal s
 previous : Child.stores s idx vs
structure Registers (tip : Bool) (s : MachineState) (k : Nat) (L R : U32) : Prop where
 cursor : s.getReg .x8=cellAt .key k 7
 marker : s.getReg (addrReg tip)=Child.ptr k
 bank : tip=false→ s.getReg .x13=2107048#64
 edges : Edges tip s L R
theorem Data.privateFrame (data : Data s k idx vs) (p : Private b s t) (room : Child.Space b) :
   Data t k idx vs :=
 ⟨data.id,data.fits,(p.cursors room data.id (by decide)).trans data.base,
   (p.cursors room data.id (by decide)).trans data.count,p.key room data.magic,
   p.old room (Nat.le_of_lt data.fits) data.previous⟩
theorem Data.same (data : Data s k idx vs) (e : t.mem=s.mem) : Data t k idx vs:=by
 have eq i j : cursorField t i j=cursorField s i j:=by
  simp only [cursorField,MachineState.getWord32,MachineState.getMem,e]
 exact ⟨data.id,data.fits,(eq _ _).trans data.base,(eq _ _).trans data.count,
  (congrFun e _).trans data.magic,data.previous.same e⟩
theorem registers_after (rg : Registers tip s k L R) (pc : s.pc=after tip 10360)
   (data : Data s k idx vs) (room : Child.Space b) (save : Child.Saved b a s)
   (p : Parts tip s i j n x y) (ans : Answer) :
   let u:=writeHash (posted tip s) ans
   Before tip u k idx vs.length L R∧Private b s u∧Child.Saved b a u ∧
     AnswerAt u b ans:=by
 let u:=writeHash (posted tip s) ans
 have ct:=sent save.sp p
 have priv:=channel_frame tip room save.sp
 have keep:=priv.trans (sent_private ct.dst room (ans:=ans))
 have info:=data.privateFrame keep room
 have post:=send pc save.sp room
 refine ⟨⟨?_,info.id,info.fits,info.count,info.base,?_,?_,?_,?_,?_⟩,keep,?_,
   returned ct.dst room (priv.key room data.magic)⟩
 · change (posted tip s).pc+4=_
   rw [post.2]; cases tip <;> rfl
 · cases tip <;> exact rg.cursor
 · cases tip <;> exact rg.marker
 · cases tip <;> exact rg.bank
 · cases tip <;> exact rg.edges.left
 · cases tip <;> exact rg.edges.right
 · apply keep.stack room save (by cases tip <;> rfl)
   intro j lo hi
   cases tip <;> interval_cases j <;> rfl
def Outcome (h : Hash) (a s : MachineState) (b k idx : Nat) (vs : List Node)
  (L R : U32) (v : Paid.Log × Node) (budget : Nat) :=
 ∃ t u steps fee,Walk keygenImage h s t v.1 steps fee 1∧fee≤budget ∧
  Return a t∧Private b s u∧Inserted u t k idx vs.length v.2 L R ∧
  t.getReg .x10=(if vs.contains v.2 then 0 else 1)
theorem exchange (h : Hash) (rows : List Node) (arg : Nat)
  (rg : Registers tip s k L R) (pc : s.pc=after tip 10360)
  (data : Data s k idx vs) (room : Child.Space b) (save : Child.Saved b a s)
  (p : Parts tip s i (arg-1) n x y) (sp : a.getReg .x2=word (b+208)) :
  Outcome h a s b k idx vs L R (watch h ((context rows).ask arg i n x y))
   (14*vs.length+210):=by
 let q:=Chain.request 3 i (arg-1) n [x,y]
 obtain ⟨steps,called⟩:=send pc save.sp room
 have path:=(sent save.sp p).path room called h
 obtain ⟨r,priv,saved,reply⟩:=registers_after rg pc data room save p (h q)
 obtain ⟨t,f,walk,cost,ret,e,code⟩:=answer r saved room reply sp
  (data.privateFrame priv room).previous
 have run:=((Walk.ordinary steps).trans path).trans (Walk.ordinary walk)
 exact ⟨t,_,_,_,run,by omega,ret,priv,e,code⟩
end A156.KG.Request
end
section
namespace A156.KG.Request
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Root A156.KG.Child
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
shrincs_block fuseT:=run 10292 17
shrincs_block fuseJ:=run 10764 14
def fuse (tip : Bool) (s : MachineState) :=
 if tip then fuseT.res.toState s else fuseJ.res.toState s
structure Words (tip : Bool) (s : MachineState) (i j n : Nat) (x y : Node) : Prop where
 index : s.getReg (if tip then .x11 else .x28)=word i
 level : s.getReg (if tip then .x10 else .x7)=word j
 nonce : (if tip then s.getReg .x13 else 0)=word n
 x0 : s.getReg (if tip then .x16 else .x12)=(splitNode x).x
 x1 : s.getReg (if tip then .x17 else .x16)=(splitNode x).y
 x2 : s.getReg (if tip then .x15 else .x10)=(splitNode x).z
 y0 : s.getReg (if tip then .x6 else .x17)=(splitNode y).x
 y1 : s.getReg (if tip then .x12 else .x5)=(splitNode y).y
 y2 : s.getReg (if tip then .x5 else .x11)=(splitNode y).z
theorem headerT (r : Words true s i j n x y) (ix : i<412) (level : j<22) (nonce : n<42) :
  (fuse true s).getReg .x10=word (frame 3 i j n [x,y]):=by
 rw [← tip_header x y ix level nonce,← r.x2,← r.y2,← r.index,← r.level,← r.nonce]
 rfl
theorem headerJ (r : Words false s i j 0 x y) (ix : i<412) (level : j<22) :
  (fuse false s).getReg .x10=word (frame 3 i j 0 [x,y]):=by
 rw [← pair_header x y ix level,← r.x2,← r.y2,← r.index,← r.level]
 rfl
theorem fuse_parts (r : Words tip s i j n x y) (ix : i<412) (level : j<22)
   (nonce : n<42) (join : tip=false→ n=0) : Parts tip (fuse tip s) i j n x y:=by
 have hd : (fuse tip s).getReg .x10=word (frame 3 i j n [x,y]):=by
   cases tip
   · have:=join rfl
     subst n
     exact headerJ r ix level
   · exact headerT r ix level nonce
 intro q hq
 interval_cases q
 · exact hd
 · cases tip <;> rfl
 · cases tip <;> exact r.x0
 · cases tip <;> exact r.x1
 · cases tip <;> exact r.y0
 · cases tip <;> exact r.y1
 · cases tip <;> rfl
 · cases tip <;> rfl
def fuseN (tip : Bool):=if tip then 17 else 14
def fusePC (tip : Bool):=if tip then word 10292 else word 10764
theorem fused (r : Registers tip s k L R) (pc : s.pc=fusePC tip)
   (saved : Child.Saved b a s) :
   Steps keygenImage s (fuseN tip) (fuseN tip) (fuse tip s) ∧
     (fuse tip s).pc=after tip 10360∧(fuse tip s).mem=s.mem ∧
     Registers tip (fuse tip s) k L R∧Child.Saved b a (fuse tip s):=by
 refine ⟨?_,by cases tip <;> rfl,by cases tip <;> rfl,⟨?_,?_,?_,?_,?_⟩,
   ⟨by cases tip <;> exact saved.sp,by cases tip <;> exact saved.bank,?_⟩⟩
 · cases tip
   · exact Child.block (by unfold Child.placed;decide) fuseJ pc (by trivial)
   · exact Child.block (by unfold Child.placed;decide) fuseT pc (by trivial)
 · cases tip <;> exact r.cursor
 · cases tip <;> exact r.marker
 · cases tip <;> exact r.bank
 · cases tip <;> exact r.edges.left
 · cases tip <;> exact r.edges.right
 · intro j lo hi
   have : (fuse tip s).getReg (frameReg j)=s.getReg (frameReg j):=by
     cases tip <;> interval_cases j <;> rfl
   exact this.trans (saved.pass j lo hi)
end A156.KG.Request
end
section
namespace A156.KG.Request
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Root A156.KG.Child
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {vs rows : List Node} {h : Hash} {out : Paid.Log × Node}
theorem Outcome.ahead (steps : Steps keygenImage s n m t) (mem : t.mem=s.mem)
  (win : Outcome h a t b k idx vs L R out j) (lim : m+j≤d) :
  Outcome h a s b k idx vs L R out d:=by
 obtain ⟨v,u,w,fee,path,cost,ret,priv,e,code⟩:=win
 have p : Private b s t:=fun v _=>congrFun mem v
 exact ⟨v,u,_,_,(Walk.ordinary steps).trans path,by omega,ret,p.trans priv,e,code⟩
theorem packed (h : Hash) (rows : List Node) (arg : Nat)
  (rg : Registers tip s k L R) (pc : s.pc=fusePC tip)
  (data : Data s k idx vs) (room : Child.Space b) (save : Child.Saved b a s)
  (p : Words tip s i (arg-1) n x y) (sp : a.getReg .x2=word (b+208))
  (ix : i<412) (level : arg-1<22) (nonce : n<42) (join : tip=false→ n=0) :
  Outcome h a s b k idx vs L R (watch h ((context rows).ask arg i n x y))
   (14*vs.length+227):=by
 obtain ⟨path,here,mem,reg,stay⟩:=fused rg pc save
 have work:=exchange h rows arg reg here (data.same mem) room stay
  (fuse_parts p ix level nonce join) sp
 exact work.ahead path mem (by unfold fuseN; split <;> omega)
theorem Outcome.keep (q : Outcome h a s b k idx vs L R out j)
  (st : Child.Space b) (sp : a.getReg .x2=word (b+208)) :
  ∃ t u steps fee,Walk keygenImage h s t out.1 steps fee 1∧fee≤j ∧
   Return a t∧Private b s u∧Inserted u t k idx vs.length out.2 L R ∧
   t.getReg .x10=(if vs.contains out.2 then 0 else 1) ∧
   ∀ v : Word,(a.getReg .x2).toNat ≤ v.toNat→ t.getMem v=s.getMem v:=by
 obtain ⟨v,u,w,fee,path,cost,ret,priv,e,code⟩:=q
 refine ⟨_,_,_,_,path,cost,ret,priv,e,code,?_⟩
 intro z hz
 have:=st.above.top
 have:=st.low
 rw [sp,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at hz
 exact (e.away (Or.inr (by omega))).trans (priv z (by right;omega))
end A156.KG.Request
end
section
namespace A156.KG.Request
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Root A156.KG.Child
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
def TipPosition (d i : Nat):=d=8∧i<156∨d=7∧78 ≤ i∧i<128
def firstRow (d i : Nat):=2*i + if d=8 then 0 else 156
theorem TipPosition.valid (z : TipPosition d i) : Nodes.Valid d i:=by
 rcases z with ⟨rfl,lt⟩|⟨rfl,_,lt⟩
 · exact ⟨by decide,by omega⟩
 · exact ⟨by decide,lt⟩
theorem TipPosition.bound (z : TipPosition d i) : firstRow d i+1<412:=by
 unfold firstRow
 unfold TipPosition at z
 split <;> omega
theorem TipPosition.lv (z : TipPosition d i) (rows : List Node) :
   (context rows).lv (9-d) i =
     (rows.getD (firstRow d i) 0,rows.getD (firstRow d i+1) 0):=by
 rcases z with ⟨rfl,lt⟩|⟨rfl,ge,lt⟩
 · simp [context,treeCtx,atLeaf,firstRow]
 · have key : ∀ n, 156≤n → 312+(n-156)=n+156 := fun n h => by omega
   simp only [context,treeCtx,atLeaf,firstRow,show 9-7-1=1 by rfl,show ¬1=0 by decide,
     show ¬7=8 by decide,if_false,show deep 3=312 by rfl,show 312/2=156 by rfl,
     key (2*i) (by omega),key (2*i+1) (by omega),show 2*i+1+156=2*i+156+1 by omega]
def arithmetic (arg index : Word) :=
 (index <<< (1:Nat)) + ((BinOp.sltu.eval arg 1 + 0xffffffffffffffff#64) &&& 156)
theorem TipPosition.index (z : TipPosition d i) :
  arithmetic (word (8-d)) (word i)=word (firstRow d i):=by
 have twice : word i <<< (1:Nat)=word (2*i):=by
  have:=z.valid.bound.2
  apply BitVec.eq_of_toNat_eq
  unfold word
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega
 rw [arithmetic,twice,firstRow];unfold word;rw [BitVec.ofNat_add]
 rcases z with ⟨rfl,_⟩|⟨rfl,_,_⟩ <;> rfl
def rowPointer (x : Word) :=
 2097160#64 + (((x <<< (32:Nat)) >>> (32:Nat))*24#64)
theorem rowPointer_eq (h : i<412) : rowPointer (word i)=rowAt .key i:=by
 have e : ((word i <<< (32:Nat)) >>> (32:Nat))=word i:=by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  simp only [word,BitVec.toNat_ofNat]
  omega
 rw [rowPointer,e,BitVec.mul_comm,rowAt,targetAt,BitVec.ofNat_mul]
 rfl
theorem rowInputs {rows : List Node} (qs : ResultRows .key s 0 412 rows) (h : i<412) :
    Readable (rowPointer (word i))∧loadAt s (rowPointer (word i))=splitNode (rows.getD i 0):=by
  rw [rowPointer_eq h]
  exact ⟨(in_memory .key i h).1,by simpa only [Nat.zero_add] using qs.2 i h⟩
end A156.KG.Request
end
section
namespace A156.KG.Request
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Root A156.KG.Child
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
structure Label (s : MachineState) (d i : Nat) : Prop where
 level : cursorField s (heap d i) 0=small (8-d)
 index : cursorField s (heap d i) 1=small i
theorem Label.same (z : Label s d i) (e : t.mem=s.mem) : Label t d i:=by
 have eq j : cursorField t (heap d i) j=cursorField s (heap d i) j:=by
  simp only [cursorField,MachineState.getWord32,MachineState.getMem,e]
 exact ⟨(eq _).trans z.level,(eq _).trans z.index⟩
shrincs_block tipCursor:=run 10184 3
shrincs_block tipIndex:=run 10200 17
def resolved (s : MachineState) (d i : Nat) :=
 Fill.see (tipCursor.res.toState (Fill.see s 10180 .x10 (8-d))) 10196 .x11 i
theorem resolve (z : TipPosition d i) (q : Child.Picked a b d i n 1 s)
  (lab : Label s d i) :
  Steps keygenImage s 5 5 (resolved s d i) ∧
   (resolved s d i).getReg .x14=Child.ptr (heap d i):=by
 have h:=z.valid.bound
 have l:=branch_read (s:=s) (j:=0) (m:=10180) (rd:=.x10) (rs:=.x9)
  (by unfold Child.placed;decide) rfl q.pc q.x9 h.1 (by decide) lab.level (by omega)
 let u:=tipCursor.res.toState (Fill.see s 10180 .x10 (8-d))
 have step:=Child.block (s:=Fill.see s 10180 .x10 (8-d))
  (by unfold Child.placed;decide) tipCursor rfl (by trivial)
 have ptr : u.getReg .x14=Child.ptr (heap d i):=by
  change s.getReg .x14+cursorBase .key=_
  rw [q.x14,BitVec.add_comm];rfl
 have g:=branch_read (s:=u) (j:=1) (m:=10196) (rd:=.x11) (rs:=.x14)
  (by unfold Child.placed;decide) rfl rfl ptr h.1 (by decide)
  (n:=i) lab.index (by omega)
 exact ⟨(l.trans step).trans g,ptr⟩
def located (s : MachineState) (d i : Nat):=tipIndex.res.toState (resolved s d i)
theorem locate (z : TipPosition d i) :
  (located s d i).getReg .x15=rowPointer (word (firstRow d i)) ∧
  (located s d i).getReg .x12=rowPointer (word (firstRow d i+1)):=by
 rw [← word_succ,← z.index]
 unfold rowPointer
 rw [BitVec.add_comm 2097160#64,BitVec.add_comm 2097160#64]
 exact ⟨rfl,rfl⟩
theorem at_rows (z : TipPosition d i) (q : Child.Picked a b d i n 1 s)
   (lab : Label s d i) :
   Steps keygenImage s 22 28 (located s d i) ∧
   Registers true (located s d i) (heap d i) (small n) 4294967295 ∧
   Child.Saved b a (located s d i):=by
 obtain ⟨step,ptr⟩:=resolve z q lab
 have path := Child.block (s:=resolved s d i) (by unfold Child.placed;decide) tipIndex
   rfl (by trivial)
 refine ⟨step.trans path,⟨q.x8,ptr,by intro z;contradiction,?_,rfl⟩,q.sp,q.bank,?_⟩
 · change (s.getReg .x13).truncate 32=_
   rw [q.x13,Nodes.truncate]
 · intro j lo hi
   have : (located s d i).getReg (frameReg j)=s.getReg (frameReg j):=by
     interval_cases j <;> rfl
   exact this.trans (q.pass j lo hi)
end A156.KG.Request
end
section
namespace A156.KG.Request
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Root A156.KG.Child
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {rows vs : List Node}
shrincs_block readT:=run 10268 6
def unpackT (s : MachineState):=readT.res.toState s
theorem readableT (pc : s.pc=word 10268) (r : Registers true s k L R)
   (saved : Child.Saved b a s) (xok : Readable (s.getReg .x15)) (yok : Readable (s.getReg .x12)) :
   Steps keygenImage s 6 6 (unpackT s)∧Registers true (unpackT s) k L R ∧
     Child.Saved b a (unpackT s):=by
 refine ⟨Child.block (by unfold Child.placed;decide) readT pc ?_,⟨r.cursor,r.marker,r.bank,
   r.edges.left,r.edges.right⟩,saved.sp,saved.bank,?_⟩
 · exact ⟨yok.2.1,yok.2.2,yok.1,xok⟩
 · intro j lo hi
   have : (unpackT s).getReg (frameReg j)=s.getReg (frameReg j):=by
     interval_cases j <;> rfl
   exact this.trans (saved.pass j lo hi)
theorem rowsT (xv : loadAt s (s.getReg .x15)=splitNode x)
  (yv : loadAt s (s.getReg .x12)=splitNode y)
  (ix : s.getReg .x11=word i) (lv : s.getReg .x10=word j) (step : s.getReg .x13=word n) :
  Words true (unpackT s) i j n x y:=by
 exact ⟨ix,lv,step,congrArg Triple.x xv,congrArg Triple.y xv,congrArg Triple.z xv,
  congrArg Triple.x yv,congrArg Triple.y yv,congrArg Triple.z yv⟩
theorem tip_run (z : TipPosition d i) (q : Child.Picked a b d i n 1 s)
  (lab : Label s d i) (rs : ResultRows .key s 0 412 rows) :
  let pair:=(context rows).lv (9-d) i
  ∃ t,Steps keygenImage s 28 34 t∧t.mem=s.mem∧t.pc=fusePC true ∧
   Registers true t (heap d i) (small n) 4294967295∧Child.Saved b a t ∧
   Words true t i (9-d-1) n pair.1 pair.2:=by
 obtain ⟨path,reg,save⟩:=at_rows z q lab
 let t:=located s d i
 have bound:=z.bound
 have xok:=rowInputs (s:=t) (i:=firstRow d i) rs (by omega)
 have yok:=rowInputs (s:=t) (i:=firstRow d i+1) rs bound
 rw [← (locate (s:=s) z).1] at xok
 rw [← (locate (s:=s) z).2] at yok
 obtain ⟨step,kept,copy⟩:=readableT rfl reg save xok.1 yok.1
 refine ⟨_,path.trans step,rfl,rfl,kept,copy,?_⟩
 rw [z.lv,show 9-d-1=8-d by omega]
 exact rowsT xok.2 yok.2 rfl rfl q.x13
theorem tip_ask (h : Hash) (z : TipPosition d i) (q : Child.Picked a b d i vs.length 1 s)
  (lab : Label s d i) (rs : ResultRows .key s 0 412 rows)
  (data : Data s (heap d i) idx vs) (room : Child.Space b) (sp : a.getReg .x2=word (b+208))
  (short : vs.length<11) :
  let c:=context rows
  let pair:=c.lv (9-d) i
  Outcome h a s b (heap d i) idx vs (small vs.length) 4294967295
   (watch h (c.ask (9-d) i vs.length pair.1 pair.2)) (14*vs.length+261):=by
 obtain ⟨_,path,mem,pc,rg,save,vals⟩:=tip_run z q lab rs
 have:=z.valid.bound.2
 have u:=packed h rows (9-d) rg pc (data.same mem) room save vals sp
  (by omega) (by omega) (by omega) (by intro eq; contradiction)
 exact u.ahead path mem (by omega)
end A156.KG.Request
end
section
namespace A156.KG.Request
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Root A156.KG.Child
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {p : Fill.Plan} {o : Fill.Cell} {rd : Reg} {q : Pick}
def readID (s : MachineState) (p : Fill.Plan) (o : Fill.Cell) (rd : Reg) (k : Nat) :=
 (s.setReg rd (Fill.outID s p o)).setPC (word (k+4))
theorem read_id (legal : Fill.Legal p) (ok : Child.placed k)
   (code : Child.raw k=some (.load .wu rd .x2 v,1))
   (pc : s.pc=word k) (addr : s.getReg .x2+v=p.loc o) :
   Steps keygenImage s 1 1 (readID s p o rd k):=by
 apply Child.instruction ok code pc
 rw [Micro.exec,addr,show LoadKind.wu.width=4 by rfl,legal.valid,if_pos rfl,
   LoadKind.read,pc,show word k+4=word (k+4) by unfold word;rw [BitVec.ofNat_add];rfl]
 rfl
def getIDs (p : Fill.Plan) (s : MachineState) :=
 readID (readID s p .x .x14 10680) p .y .x15 10684
theorem get_ids (legal : Fill.Legal p) (link : Child.Linked p b d i)
   (saved : Child.Saved b a s) (pc : s.pc=word 10680) :
   Steps keygenImage s 2 2 (getIDs p s):=by
 have fst:=read_id (s:=s) (rd:=.x14) (k:=10680) (o:=.x) (v:=12#64) legal
   (by unfold Child.placed;decide) rfl pc (by
     rw [Fill.Plan.loc,link.x,saved.sp,word,word,BitVec.ofNat_add])
 have snd:=read_id (s:=readID s p .x .x14 10680) (rd:=.x15) (k:=10684) (o:=.y) (v:=8#64)
   legal (by unfold Child.placed;decide) rfl rfl (by
     change s.getReg .x2+8#64=p.yout
     rw [link.y,saved.sp,word,word,BitVec.ofNat_add])
 exact fst.trans snd
def fieldsOK (i : Word):=accessValid (Finish.field i 2107064) 8=true ∧
  accessValid (Finish.field i 2107056) 8=true∧accessValid (Finish.field i 2107048) 8=true
theorem validFields (id : v.toNat<150810) : fieldsOK v :=
 ⟨(Finish.entry_field id (b:=2107064) (by decide) (by decide)).ok,
   (Finish.entry_field id (b:=2107056) (by decide) (by decide)).ok,
   (Finish.entry_field id (b:=2107048) (by decide) (by decide)).ok⟩
shrincs_block unpackJ:=run 10688 17
def valuesJ (p : Fill.Plan) (s : MachineState):=unpackJ.res.toState (getIDs p s)
def finalJ (p : Fill.Plan) (d i : Nat) (s : MachineState) :=
 Fill.see (Fill.see (valuesJ p s) 10756 .x7 (8-d)) 10760 .x28 i
theorem join_values (sel : Fill.Selected p s q) :
   Steps keygenImage (getIDs p s) 17 20 (valuesJ p s) :=
 Child.block (by unfold Child.placed;decide) unpackJ rfl
   ⟨(validFields sel.right.valid).1,(validFields sel.right.valid).2.1,
     (validFields sel.right.valid).2.2,validFields sel.left.valid⟩
theorem join_run (valid : Nodes.Valid d i) (legal : Fill.Legal p) (link : Child.Linked p b d i)
  (saved : Child.Saved b a s) (pc : s.pc=word 10680) (mark : Child.Mark d i s)
  (lab : Label s d i) (sel : Fill.Selected p s q) :
  Steps keygenImage s 21 24 (finalJ p d i s) ∧
   (finalJ p d i s).getReg .x6=Child.ptr (heap d i):=by
 have ids:=get_ids legal link saved pc
 have rows:=join_values sel
 have id : (valuesJ p s).getReg .x6=Child.ptr (heap d i):=by
  change s.getReg .x18*44#64+cursorBase .key=_
  rw [mark.x18,valid.mul,BitVec.add_comm];rfl
 have a:=branch_read (s:=valuesJ p s) (j:=0) (m:=10756) (rd:=.x7) (rs:=.x9)
  (by unfold Child.placed;decide) rfl rfl mark.x9 valid.bound.1 (by decide) lab.level (by omega)
 have:=valid.bound.2
 have b:=branch_read (s:=Fill.see (valuesJ p s) 10756 .x7 (8-d))
  (j:=1) (m:=10760) (rd:=.x28) (rs:=.x6)
  (by unfold Child.placed;decide) rfl rfl id valid.bound.1 (by decide) lab.index (by omega)
 exact ⟨((ids.trans rows).trans a).trans b,id⟩
end A156.KG.Request
end
section
namespace A156.KG.Request
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Root A156.KG.Child
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {p : Fill.Plan} {o : Fill.Cell} {q : Pick} {vs : List Node}
def chosenID (p : Fill.Plan) (s : MachineState) (c : Fill.Cell):=s.getWord32 (p.loc c)
theorem id_left (s : MachineState) (p : Fill.Plan) (o : Fill.Cell) :
  (Fill.outID s p o).truncate 32=chosenID p s o:=by
 simp [Fill.outID,chosenID,BitVec.truncate_eq_setWidth]
theorem join_regs (pc : (finalJ p d i s).getReg .x6=Child.ptr (heap d i))
  (mark : Child.Mark d i s) (saved : Child.Saved b a s) :
  Registers false (finalJ p d i s) (heap d i) (chosenID p s .x) (chosenID p s .y) ∧
  Child.Saved b a (finalJ p d i s):=by
 refine ⟨⟨mark.x8,pc,fun _=>rfl,id_left s p .x,id_left s p .y⟩,saved.sp,saved.bank,?_⟩
 intro j lo hi
 have : (finalJ p d i s).getReg (frameReg j)=s.getReg (frameReg j):=by
  interval_cases j <;> rfl
 exact this.trans (saved.pass j lo hi)
theorem join_words (sel : Fill.Selected p s q) :
  Words false (finalJ p d i s) i (9-d-1) 0 q.1.val q.2.val:=by
 have l:=(Finish.stored_eq _ _).trans sel.left.read
 have r:=(Finish.stored_eq _ _).trans sel.right.read
 rw [show 9-d-1=8-d by omega]
 exact ⟨rfl,rfl,rfl,congrArg Triple.x l,congrArg Triple.y l,congrArg Triple.z l,
  congrArg Triple.x r,congrArg Triple.y r,congrArg Triple.z r⟩
theorem join_ask (h : Hash) (rows : List Node) (valid : Nodes.Valid d i)
  (legal : Fill.Legal p) (link : Child.Linked p b d i)
  (saved : Child.Saved b a s) (pc : s.pc=word 10680) (mark : Child.Mark d i s)
  (lab : Label s d i) (sel : Fill.Selected p s q)
  (data : Data s (heap d i) idx vs) (room : Child.Space b) (sp : a.getReg .x2=word (b+208)) :
  Outcome h a s b (heap d i) idx vs (chosenID p s .x) (chosenID p s .y)
   (watch h ((context rows).ask (9-d) i 0 q.1.val q.2.val)) (14*vs.length+251):=by
 obtain ⟨path,tag⟩:=join_run valid legal link saved pc mark lab sel
 obtain ⟨regs,copy⟩:=join_regs tag mark saved
 have:=valid.bound.2
 have w:=packed h rows (9-d) regs rfl (data.same rfl) room copy
  (join_words sel) sp (by omega) (by omega) (by decide) (by intro; rfl)
 exact w.ahead path rfl (by omega)
end A156.KG.Request
end
section
namespace A156.KG.Request
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Root A156.KG.Child
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {rows vs : List Node} {h : Hash} {c : Ctx}
variable {l r : Tr} {q : Pick} {tail : List Pick} {e : Half} {out : Fill.Status}
abbrev Past:=List ((Node × Node) × Node)
variable {old : Past}
attribute [local irreducible] Fill.go watch
def hitTip (h : Hash) (c : Ctx) (k i n : Nat) :=
 watch h (c.ask k i n (c.lv k i).1 (c.lv k i).2)
def hitJoin (h : Hash) (c : Ctx) (k i : Nat) (q : Pick) :=
 watch h (c.ask k i 0 q.1.val q.2.val)
def attempt (vs : List Node) (entry : VT):=if vs.contains entry.val then none else some entry
def replyT (vs : List Node) (w : Paid.Log × Node) : Fill.Reply :=
 (w.1,attempt vs (.low w.2 vs.length),.tip (vs++[w.2]))
def putJoin (old : Past) (e : Half) : St := .join old e.l e.r e.xs e.ys e.q
def replyJ (old : Past) (out : Fill.Status) (q : Pick) (tail : List Pick)
  (w : Paid.Log × Node) : Fill.Reply :=
 (out.1 ++ w.1,attempt (old.map Prod.snd) (.up w.2 q.1 q.2),
  putJoin (old++[((q.1.val,q.2.val),w.2)]) {out.2.2 with q:=tail})
def runJ (h : Hash) (c : Ctx) (bits : Nat) (l r : Tr) (k i : Nat) (e : Half) :=
 Fill.go h c bits l r k i (l.cap+r.cap) e
theorem tip_eq (short : vs.length<11) :
  watch h (nextM c (.tip 11) k i (.tip vs))=replyT vs (hitTip h c k i vs.length):=by
 rw [nextM,if_pos short]
 simp only [watch_bind,watch_pure,List.append_nil]
 rfl
theorem join_eq (short : old.length < m) (screen : runJ h c n l r k i e=out)
  (rs : Truth out) :
  watch h (nextM c (.join n m l r) k i (putJoin old e))=
   match out.2.2.q with
   | []=>(out.1,none,putJoin old out.2.2)
   | z::zs=>replyJ old out z zs (hitJoin h c k i z):=by
 rw [putJoin,nextM,if_pos short,watch_bind]
 unfold runJ Fill.go at screen
 cases e
 dsimp only at screen ⊢
 rw [screen]
 obtain ⟨u,f,left,right,xs,ys,qs⟩:=out
 change f= !qs.isEmpty at rs
 subst f
 cases qs <;> simp only [List.isEmpty_nil,List.isEmpty_cons,Bool.not_true,Bool.not_false,
  watch_bind,watch_pure,List.append_nil] <;> rfl
theorem tip_length (h : Hash) (xs : List Node) (k i n : Nat) :
  (hitTip h (context xs) k i n).1.length=1:=by unfold hitTip watch;rfl
theorem join_length (h : Hash) (xs : List Node) (k i : Nat) (q : Pick) :
  (hitJoin h (context xs) k i q).1.length=1:=by unfold hitJoin watch;rfl
end A156.KG.Request
end
section
namespace A156.KG.Request
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Root A156.KG.Child
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {rows vs : List Node}
def StableMem (s t : MachineState) := ∀ v : Word,v.toNat<15704888∨16775760≤v.toNat→
  t.getMem v=s.getMem v
theorem StableMem.trans (r : StableMem s t) (q : StableMem t u) : StableMem s u :=
 fun v ok=>(q v ok).trans (r v ok)
theorem StableMem.same (m : t.mem=s.mem) : StableMem s t:=fun v _=>congrFun m v
theorem StableMem.push (room : Child.Space b) (sp : a.getReg .x2=word (b+208))
  (eq : s.mem=(Child.push a).mem) : StableMem a s:=by
 intro z hi
 have:=room.above.top
 have:=room.low
 exact (congrFun eq z).trans (Child.untouched room sp _ (by omega))
theorem Private.stable (p : Private b s t) (room : Child.Space b) : StableMem s t:=by
 intro z ok
 have:=room.above.top
 have:=room.low
 exact p z (by omega)
theorem StableMem.cursor (p : StableMem s t) (hk : k<512) (hj : j<11) :
  cursorField t k j=cursorField s k j:=by
 have:=(cursor_bounds hk hj).2
 unfold cursorField MachineState.getWord32
 rw [p _ (by left;omega)]
theorem StableMem.entry (p : StableMem s t) (hk : k<150810) (hj : j<32) :
  t.getMem (atRec k j)=s.getMem (atRec k j) :=
 p _ (Or.inl (lt_trans (rec_bound hk hj).2 (by decide)))
theorem StableMem.label (p : StableMem s t) (ok : Nodes.Valid d i) (lab : Label s d i) :
  Label t d i :=
 ⟨(p.cursor ok.bound.1 (by decide)).trans lab.level,(p.cursor ok.bound.1 (by decide)).trans lab.index⟩
theorem StableMem.data (p : StableMem s t) (info : Data s k idx vs) : Data t k idx vs:=by
 refine ⟨info.id,info.fits,(p.cursor info.id (by decide)).trans info.base,
   (p.cursor info.id (by decide)).trans info.count,(p 16777136#64 (by decide)).trans info.magic,?_⟩
 intro j y get
 have:=(List.getElem?_eq_some_iff.mp get).1
 have:=info.fits
 have fit : idx+j<150810:=by omega
 exact immutable_value fit (info.previous _ _ get) (fun _ h=>p.entry fit (by omega))
theorem transferRows (src : ResultRows .key s 0 412 rows)
  (p : ∀ v : Word,v.toNat<2107048→ t.getMem v=s.getMem v) :
  ResultRows .key t 0 412 rows:=by
 refine ⟨src.1,?_⟩
 intro k hk
 have stable (j : Nat) (hj : j≤16) :
   t.getMem (rowAt .key (0+k)+word j)=s.getMem (rowAt .key (0+k)+word j):=by
  apply p
  rw [word,row_position _ _ _ (by omega) hj,show (imageBase .key).toNat=2097160 by rfl]
  omega
 have zero:=stable 0 (by decide)
 rw [show word 0=0#64 by rfl,BitVec.add_zero] at zero
 rw [← src.2 k hk,loadAt,loadAt,zero]
 exact congrArg₂ (fun x y=>Triple.mk _ x y) (stable 8 (by decide)) (stable 16 (by decide))
theorem StableMem.table (p : StableMem s t) (src : ResultRows .key s 0 412 rows) :
  ResultRows .key t 0 412 rows :=
 transferRows src (fun v h=>p v (Or.inl (by omega)))
end A156.KG.Request
end
section
namespace A156.KG.Request
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Root A156.KG.Child
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {vs rows : List Node} {h : Hash} {tr : Tr} {st : St} {c : Ctx}
variable {r : Fill.Reply} {z : VT} {cost : Nat}
structure Action (h : Hash) (a t : MachineState) (b k : Nat) (v : Fill.Reply) : Prop where
 travel : ∃ n fee blocks,Walk keygenImage h a t v.1 n fee blocks∧Fill.nextCost k fee v
 returned : Return a t
 above : ∀ x : Word,b+208≤x.toNat→ t.getMem x=a.getMem x
 status : t.getReg .x10=0 ↔ v.2.1=none
def Added (s t : MachineState) (k idx n : Nat) (v : Node) (L R : U32) :=
 ∃ u,StableMem s u∧Inserted u t k idx n v L R
theorem status_eq (status : t.getReg .x10=(if vs.contains z.val then 0 else 1)) :
   t.getReg .x10=0 ↔ attempt vs z=none:=by
 rw [status,attempt]
 split
 · exact iff_of_true rfl rfl
 · exact iff_of_false (by decide) (by intro e; contradiction)
theorem priced_call (paid : cost+144000≤500000*r.1.length) : Fill.nextCost k cost r:=by
 unfold Fill.nextCost
 cases r.2.1 <;> omega
theorem same_stack (room : Child.Space b) (sp : a.getReg .x2=word (b+208)) :
  (a.getReg .x2).toNat=b+208:=by
 have:=room.above.top
 rw [sp,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
theorem exhausted_case (start : Child.Start b d i n n a)
   (cap : tr.cap=n) (seen : Fill.seen st=n) (pos : 0<k) (h : Hash) (c : Ctx) :
   let v:=watch h (nextM c tr k i st)
   ∃ t,Action h a t b k v∧v.2=(none,st)∧StableMem a t:=by
 obtain ⟨run,ret,fail,eq,fee,safe⟩:=exhausted_model start cap seen pos h c
 have:=start.room.above.top
 have:=start.room.low
 refine ⟨_,⟨⟨_,_,_,run,fee⟩,ret,fun x hx=>safe x (.inr hx),?_⟩,eq,?_⟩
 · exact iff_of_true fail (congrArg Prod.fst eq)
 · exact fun x hx=>safe x (by omega)
end A156.KG.Request
end
section
namespace A156.KG.Request
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Root A156.KG.Child
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {vs rows : List Node}
theorem tip_case (h : Hash) (z : TipPosition d i) (lab : Label a d i)
   (start : Child.Start b d i vs.length 11 a)
   (flag : cursorField a (heap d i) 2=small 1)
   (rs : ResultRows .key a 0 412 rows) (data : Data a (heap d i) idx vs)
   (lt : vs.length<11) :
   let v:=watch h (nextM (context rows) (.tip 11) (9-d) i (.tip vs))
   let w:=hitTip h (context rows) (9-d) i vs.length
   ∃ t,Action h a t b (9-d) v∧v=replyT vs w ∧
     Added a t (heap d i) idx vs.length w.2 (small vs.length) 4294967295:=by
 obtain ⟨s,path,q⟩:=Child.ready start lt 1 (by decide) flag
 have mem:=StableMem.push start.room start.sp q.mem
 have ask:=tip_ask h z q (mem.label start.valid lab) (mem.table rs)
   (mem.data data) start.room start.sp lt
 obtain ⟨t,u,_,fee,run,cost,ret,priv,act,status,stk⟩:=ask.keep start.room start.sp
 dsimp only
 rw [tip_eq lt]
 refine ⟨t,⟨⟨_,_,_,(Walk.ordinary path).trans run,?_⟩,ret,?_,?_⟩,rfl,u,
   mem.trans (priv.stable start.room),act⟩
 · apply priced_call
   rw [replyT,tip_length]
   omega
 · rw [same_stack start.room start.sp] at stk
   intro x hx
   exact (stk _ hx).trans ((congrFun q.mem x).trans (Child.untouched start.room start.sp x (.inr hx)))
 · exact status_eq (z:=.low (hitTip h (context rows) (9-d) i vs.length).2 vs.length) status
end A156.KG.Request
end
section
namespace A156.KG.Request
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Root A156.KG.Child
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
def Below (i j : Nat) : Prop := ∃ k,j / 2^k=i
theorem Below.reflZ (i : Nat) : Below i i:=⟨0,by simp⟩
theorem Below.upZ {i j e : Nat} (he : e < 2) (h : Below (2 * i + e) j) : Below i j:=by
  obtain ⟨k,h⟩:=h
  exact ⟨k + 1,by rw [pow_succ,← Nat.div_div_eq_div_mul,h]; omega⟩
theorem Below.geZ {i j : Nat} (h : Below i j) : i ≤ j:=by obtain ⟨k,rfl⟩:=h; exact Nat.div_le_self _ _
theorem Below.neZ {i j : Nat} (hi : 1 ≤ i) (h : Below (2 * i) j) (h' : Below (2 * i + 1) j) : False := by
  obtain ⟨k,h⟩:=h
  obtain ⟨m,h'⟩:=h'
  rcases lt_trichotomy k m with hk | rfl | hk
  · obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_lt hk
    rw [show k + d + 1=k + (d + 1) by omega,pow_add,← Nat.div_div_eq_div_mul,h] at h'
    have:=Nat.div_le_self (2 * i) (2 ^ (d + 1)); omega
  · omega
  · obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_lt hk
    rw [show m + d + 1=m + (d + 1) by omega,pow_add,← Nat.div_div_eq_div_mul,h',pow_succ'] at h
    have : (2 * i + 1) / (2 * 2 ^ d) ≤ (2 * i + 1) / 2:=Nat.div_le_div_left (by have:=Nat.one_le_two_pow (n:=d); omega) (by decide)
    omega
theorem sibling_free (n d i : Nat) (a : Tape) (z : Fin 512) (col : Fin 11)
   (off : ¬Below (heap d i) z.val) :
   (chart n d i a).grid z col=a.grid z col:=by
 induction n generalizing d i a with
 | zero=>exact if_neg (fun e : z.val=heap d i=>off (by rw [e];exact Below.reflZ _))
 | succ n ih =>
   have base : (a.emit d i).grid z col=a.grid z col :=
     if_neg (fun e : z.val=heap d i=>off (by rw [e];exact Below.reflZ _))
   rw [chart];split
   · exact base
   · rw [ih _ _ _ (by rw [splitRight];exact fun g => off (Below.upZ (e:=1) (by decide) g)),
       ih _ _ _ (by rw [splitLeft];exact fun g=>off (Below.upZ (e:=0) (by decide) g)),base]
theorem heap_pos (d i : Nat) : 1 ≤ heap d i:=by
 have:=Nat.two_pow_pos d
 unfold heap
 omega
theorem retain_left (n d i : Nat) (a : Tape) (z : Fin 512) (col : Fin 11)
  (nonterminal : leafAt d i=false)
  (inside : Below (heap (d+1) (2*i)) z.val) :
  (chart (n+1) d i a).grid z col=(chart n (d+1) (2*i) (a.emit d i)).grid z col:=by
 rw [chart,if_neg (by rw [nonterminal];decide)]
 apply sibling_free
 rw [splitRight]
 rw [splitLeft] at inside
 exact Below.neZ (heap_pos d i) inside
end A156.KG.Request
end
section
namespace A156.KG.Request
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Root A156.KG.Child
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
theorem new_stable (e : Root.Entry (fillArg t)) : StableMem t (Fill.newRoot t):=by
 intro v h
 have clean : v.toNat<rootSP .key+24∨rootSP .key+112≤v.toNat:=by
  change v.toNat<16775648+24∨16775648+112≤v.toNat
  omega
 exact Fill.spill_away (Room.root .key) (Fill.top_args e).sp v clean
end A156.KG.Request
end
section
namespace A156.KG.Fill
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Root
open A156.Frozen hiding small
variable {s t u : MachineState} {k j d i b : Nat}
variable {x y : Frozen.VT} {X Y : List Frozen.VT}
variable {e : Half} {n : Nat}
variable {p : Plan} {v w : Word} {a : MachineState} {o : Cell}
structure Anchor (p : Plan) (s : MachineState) (e : Half) (z : Pick) extends Selected p s z where
 leftAt : ∃ j < e.xs.length,holds s p .x (p.bx+j)
 rightAt : ∃ j < e.ys.length,holds s p .y (p.byId+j)
theorem Anchor.same {z : Pick} (a : Anchor p s e z) (m : t.mem=s.mem) :
    Anchor p t e z:=by
  obtain ⟨sel,⟨j,hj,l⟩,⟨i,hi,r⟩⟩:=a
  exact ⟨sel.same m,⟨j,hj,l.same m⟩,⟨i,hi,r.same m⟩⟩
variable {z : VT}
theorem tightEnter7640 (r : Fixed p s e) (pc : s.pc=word 7640) (pos : s.getReg .x10=word n)
  (held : holds s p .y i) (lim : i<150810) (lastRec : Rec s (word i) z.val)
  (next : e.xs[n]? = some x) :
  ∃ t,Piece p s t 17 ∧
   t.pc=(if check p.bits (x,z) then word 7708 else word 7628) ∧
   holds t p .pos (n+1)∧holds t p .y i∧Selected p t (x,z)∧holds t p .x (p.bx+n):=by
 obtain ⟨u,w,here,reg,moved,current,still⟩:=store7640 r pc pos held
 have stored:=w.memory.record r.legal (r.bankX.items n x next)
 have fixed:=w.memory.record r.legal lastRec
 have rd:=part7660 (w.transfer r) here still (by omega)
 let v:=see u 7660 .x11 i
 have rx : Rec v (v.getReg .x10) x.val:=by
  change Rec v (u.getReg .x10) _
  rw [reg]
  exact recSame stored rfl
 have ry : Rec v (v.getReg .x11) z.val:=recSame fixed rfl
 obtain ⟨t,q,same,condition⟩:=probe7664 (rd.transfer (w.transfer r)) rfl rx ry
 have ok : Selected p u (x,z) :=
  ⟨current.present stored,still.present fixed⟩
 have m : t.mem=u.mem:=same
 exact ⟨_,(w.trans rd).trans q,condition,moved.same m,still.same m,ok.same m,current.same m⟩
theorem tightEnter7740 (r : Fixed p s e) (pc : s.pc=word 7740) (pos : s.getReg .x10=word n)
  (held : holds s p .x i) (lim : i<150810) (lastRec : Rec s (word i) z.val)
  (next : e.ys[n]? = some y) :
  ∃ t,Piece p s t 17 ∧
   t.pc=(if check p.bits (z,y) then word 7808 else word 7728) ∧
   holds t p .pos (n+1)∧holds t p .x i∧Selected p t (z,y)∧holds t p .y (p.byId+n):=by
 obtain ⟨u,w,here,reg,moved,current,still⟩:=store7740 r pc pos held
 have stored:=w.memory.record r.legal (r.bankY.items n y next)
 have fixed:=w.memory.record r.legal lastRec
 have rd:=part7760 (w.transfer r) here still (by omega)
 let v:=see u 7760 .x11 i
 have rx : Rec v (v.getReg .x10) y.val:=by
  change Rec v (u.getReg .x10) _
  rw [reg]
  exact recSame stored rfl
 have ry : Rec v (v.getReg .x11) z.val:=recSame fixed rfl
 obtain ⟨t,q,same,condition⟩:=probe7764 (rd.transfer (w.transfer r)) rfl ry rx
 have ok : Selected p u (z,y) :=
  ⟨still.present fixed,current.present stored⟩
 have m : t.mem=u.mem:=same
 exact ⟨_,(w.trans rd).trans q,condition,moved.same m,still.same m,ok.same m,current.same m⟩
variable {z : Pick}
theorem tightAdvanceOne (r : Fixed p s e) (pc : s.pc=beginAt e) (pos : holds s p .pos n)
   (st : Static p s e i) (lt : n < e.ys.length)
   (stable : if e.xs.length=e.ys.length then ∃ j<e.ys.length,i=p.byId+j
     else ∃ j<e.xs.length,i=p.bx+j)
   (item : (tapeAt e.xs e.ys)[n]? = some z) :
   ∃ t,Piece p s t 20∧t.pc=(if check p.bits z then hitAt e else beginAt e) ∧
     holds t p .pos (n+1)∧Static p t e i∧Anchor p t e z:=by
 obtain ⟨v,w,same,reg,ptr⟩:=reach r pc pos lt.le
 rw [if_pos lt] at ptr
 have held:=st.same same
 obtain ⟨id,lim,h⟩:=held
 unfold tapeAt at item
 unfold otherCell at id
 unfold constant at h
 unfold hitAt beginAt
 by_cases eq : e.xs.length=e.ys.length
 · rw [if_pos eq] at id h item ptr stable
   obtain ⟨j,hj,eqi⟩:=stable
   rw [if_pos eq,if_pos eq]
   rw [List.getElem?_map,Option.map_eq_some_iff] at item
   obtain ⟨x,get,rfl⟩:=item
   obtain ⟨u,q,where_,moved,still,out,cur⟩:=tightEnter7640 (w.transfer r) ptr reg id lim h get
   refine ⟨_,w.trans q,where_,moved,⟨?_,lim,?_⟩,⟨out,⟨n,by omega,cur⟩,⟨j,hj,by rw [←eqi];exact still⟩⟩⟩
   · rw [otherCell,if_pos eq];exact still
   · rw [constant,if_pos eq];exact q.memory.record r.legal h
 · rw [if_neg eq] at id h item ptr stable
   obtain ⟨j,hj,eqi⟩:=stable
   rw [if_neg eq,if_neg eq]
   rw [List.getElem?_map,Option.map_eq_some_iff] at item
   obtain ⟨y,get,rfl⟩:=item
   obtain ⟨u,q,where_,moved,still,out,cur⟩:=tightEnter7740 (w.transfer r) ptr reg id lim h get
   refine ⟨_,w.trans q,where_,moved,⟨?_,lim,?_⟩,⟨out,⟨j,hj,by rw [←eqi];exact still⟩,⟨n,lt,cur⟩⟩⟩
   · rw [otherCell,if_neg eq];exact still
   · rw [constant,if_neg eq];exact q.memory.record r.legal h
def tightOutcome (p : Plan) (s : MachineState) (e : Half) : Prop :=
 match e.q with
 | []=>s.pc=askAt e∧holds s p .pos e.ys.length
 | z::tail=>s.pc=word 7856∧Anchor p s e z ∧
   ∃ next,holds s p .pos next∧Lane p.bits {e with q:=tail} next
theorem tightSweep (r : Fixed p s e) (pc : s.pc=beginAt e) (pos : holds s p .pos n)
   (st : Static p s e i) (v : Lane p.bits e n)
   (stable : if e.xs.length=e.ys.length then ∃ j<e.ys.length,i=p.byId+j
     else ∃ j<e.xs.length,i=p.bx+j) :
   ∃ t m,Piece p s t m∧m ≤ 20*(e.ys.length-n)+3∧tightOutcome p t e:=by
 generalize rem : e.ys.length-n=k
 induction k generalizing n s with
 | zero =>
   have done : e.ys.length ≤ n:=by omega
   obtain ⟨t,path,eq,_,atEnd⟩:=reach r pc pos v.bound
   rw [if_neg (Nat.not_lt.mpr done)] at atEnd
   refine ⟨_,_,path,by decide,?_⟩
   rw [tightOutcome,v.exhausted done]
   exact ⟨atEnd,by rw [show e.ys.length=n from Nat.le_antisymm done v.bound];exact pos.same eq⟩
 | succ k ih =>
   have lt : n < e.ys.length:=by omega
   have ok : n < (tapeAt e.xs e.ys).length:=by rw [v.size];exact lt
   have z:=List.getElem?_eq_getElem ok
   obtain ⟨t,path,where_,moved,st',chosen⟩:=tightAdvanceOne r pc pos st lt stable z
   have step:=v.compare z
   split at step
   · rename_i hit
     rw [if_pos hit] at where_
     obtain ⟨tail,first,lane⟩:=step
     obtain ⟨u,last,endPC,mem⟩:=toHit p where_
     refine ⟨_,_,path.trans last,by omega,?_⟩
     rw [tightOutcome,first]
     exact ⟨endPC,chosen.same mem,_,moved.same mem,lane⟩
   · rename_i miss
     rw [if_neg miss] at where_
     obtain ⟨_,_,next,cost,done⟩ := ih (path.transfer r) where_ moved st' step (by omega)
     exact ⟨_,_,path.trans next,by omega,done⟩
theorem tightCycle (r : Fixed p s e) (pc : s.pc=word 7596)
   (pos : holds s p .pos n) (v : Lane p.bits e n) :
   ∃ t m,Piece p s t m∧m ≤ 20*(e.ys.length-n)+11∧tightOutcome p t e:=by
 obtain ⟨t,w,mem,count,here⟩:=loadCounts r pc
 have a:=w.transfer r
 by_cases eq : e.xs.length=e.ys.length
 · rw [if_pos eq] at here
   obtain ⟨path,takePC⟩:=zeroTest a here count
   have b:=path.transfer a
   have pp : holds (calc7608 t) p .pos n:=pos.same mem
   cases size : e.xs.length with
   | zero =>
     rw [if_pos size] at takePC
     have y0 : e.ys.length=0:=eq.symm.trans size
     have bound:=v.bound
     refine ⟨_,_,w.trans path,by omega,?_⟩
     rw [tightOutcome,v.exhausted (by omega),askAt,if_pos eq]
     exact ⟨takePC,by rw [show e.ys.length=n by omega];exact pp⟩
   | succ k =>
     rw [if_neg (by omega)] at takePC
     rw [size] at count
     obtain ⟨u,opened,atLoop,cur,static⟩:=fix7612 b takePC pp count eq (eq.symm.trans size)
     obtain ⟨_,_,end_,cost,exit⟩:=tightSweep (opened.transfer b) atLoop cur static v
       (by rw [if_pos eq];exact ⟨k,by omega,rfl⟩)
     exact ⟨_,_,((w.trans path).trans opened).trans end_,by omega,exit⟩
 · rw [if_neg eq] at here
   have size:=v.bal.resolve_left eq
   rw [size] at count
   obtain ⟨u,opened,atLoop,cur,static⟩:=fix7712 a here (pos.same mem) count eq size
   obtain ⟨_,_,end_,cost,exit⟩:=tightSweep (opened.transfer a) atLoop cur static v
     (by rw [if_neg eq];exact ⟨e.ys.length,by omega,rfl⟩)
   exact ⟨_,_,(w.trans opened).trans end_,by omega,exit⟩
end A156.KG.Fill
end
section
namespace A156.KG.Fill
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Root
open A156.Frozen hiding small
variable {s t u : MachineState} {k j d i b : Nat}
variable {x y : Frozen.VT} {X Y : List Frozen.VT}
variable {e : Half} {n : Nat}
variable {p : Plan} {v w : Word} {a : MachineState} {o : Cell}
variable {h : Hash} {c : Ctx} {l r : Tr} {fuel : Nat}
variable {events : Paid.Log} {state : St}
variable {I : Store p} {m fee nb : Nat}
def tightDelivered (I : Store p) (e : Half) (t : MachineState) : Prop :=
 match e.q with
 | []=>t.getReg .x10=0∧I.cold e t
 | z::tail=>t.getReg .x10=1∧I.live e t∧Readout p t e∧Anchor p t e z ∧
  ∃ n,holds t p .pos n∧Lane p.bits {e with q:=tail} n
def tightCompleted (I : Store p) (h : Hash) (k : Nat) (a s : MachineState) (out : Status) :=
 ∃ t n fee blocks,Walk keygenImage h s t out.1 n fee blocks ∧
  Return a t∧tightDelivered I out.2.2 t∧fee + 39 ≤ budget k out
theorem Active.tightForce (v : Active I a b e s n) (r : Room .key b) (clr : Ready p b) :
   ∃ t m,Steps keygenImage s m m t∧m ≤ 143671∧Inside I a b e t∧tightOutcome p t e:=by
 obtain ⟨u,fee,w,lim,done⟩:=tightCycle v.fixed v.pc v.pos v.queue
 have:=v.fixed.rightBound
 exact ⟨_,_,w.steps,by omega,⟨v.saved.move r v.fixed.legal clr w,w.transfer v.fixed,
   I.kept v.live w.memory⟩,done⟩
theorem tightFound {z : Pick} {tail : List Pick} (r : Room .key b) (args : Args p a b)
    (clr : Ready p b) (path : Steps keygenImage s m m t) (cost : m ≤ 143671)
    (inside : Inside I a b e t) (out : tightOutcome p t e) (pick : e.q=z::tail) :
    tightCompleted I h k a s ([],true,e):=by
  rw [tightOutcome,pick] at out
  obtain ⟨pc,selected,n,pos,queue⟩:=out
  have extra:=part7856 (p:=p) pc
  have saved:=inside.saved.move r inside.fixed.legal clr extra
  obtain ⟨end_,ret,v,mem⟩:=close saved r args.sp rfl
  have same : (pop96 (calc7856 t)).mem=t.mem:=mem
  refine ⟨_,_,_,_,Walk.ordinary ((path.trans extra.steps).trans end_),ret,?_,?_⟩
  · change tightDelivered I e _
    rw [tightDelivered,pick]
    have w:=Shield.plain p same
    exact ⟨v,I.kept inside.live w,inside.fixed.toReadout.transfer w,selected.same same,n,pos.same same,queue⟩
  · change m+1+13+39 ≤ 144000
    omega
theorem tightStopped (room : Room .key b) (args : Args p a b)
   (k0 : Legal p) (clr : Ready p b) (empty : e.q=[])
   (act : Stage I h a k b e s (events,none,state)) :
   tightCompleted I h k a s (events,false,replace e state):=by
 obtain ⟨u,_,_,_,step,landed,lim⟩:=act
 change _ ≤ 500000*events.length+145000*(k-1)+143674 at lim
 have data : u.getReg .x10=0∧I.cold (replace e state) u:=landed.data
 obtain ⟨v,m,path,bound,pc,zero,mem⟩:=rejected p landed.pc data.1
 have saved:=landed.saved.move room k0 clr path
 obtain ⟨end_,ret,answer,same⟩:=close saved room args.sp pc
 have total:=step.trans (Walk.ordinary (path.steps.trans end_))
 rw [List.append_nil] at total
 refine ⟨_,_,_,_,total,ret,?_,?_⟩
 · change tightDelivered I (replace e state) _
   rw [tightDelivered,stop_empty empty]
   exact ⟨answer.trans zero,I.final data.2 (same.trans mem)⟩
 · simp only [budget,Bool.false_eq_true,if_false]
   omega
theorem tightCompleted.prepend {out : Status} (rest : tightCompleted I h k a t out)
    (start : Walk keygenImage h s t events m fee nb) (pay : fee ≤ 500000*events.length) :
    tightCompleted I h k a s (add events out):=by
  obtain ⟨_,_,_,_,path,ret,done,cost⟩:=rest
  refine ⟨_,_,_,_,start.trans path,ret,done,?_⟩
  have join : budget k (add events out)=500000*events.length + budget k out:=by
    change 500000 * (events ++ out.1).length + 144000 + (if out.2.1 then 0 else 145000*(k-1))=_
    simp only [List.length_append,Nat.mul_add,budget,Nat.add_assoc]
  rw [join]
  omega
attribute [local irreducible] go demand watch play nextM fillM save96
theorem tightLoopDone (room : Room .key b) (args : Args p a b) (clr : Ready p b)
  (children : Next I h c l r k i b) (current : Active I a b e s n)
  (time : enough l r e fuel) :
  tightCompleted I h k a s (go h c p.bits l r k i fuel e):=by
 induction fuel using Nat.strong_induction_on generalizing s e n with
 | h fuel ih =>
  obtain ⟨t,m,path,price,loaded,outcome⟩:=current.tightForce room clr
  cases q : e.q with
  | cons z tail =>
   rw [hit q]
   exact tightFound room args clr path price loaded outcome q
  | nil =>
   have stage:=invokeChild room children path price loaded (by rw [tightOutcome,q] at outcome;rw [Outcome,q];exact outcome) current.queue q
   generalize offer : demand h c l r k i e=v at stage
   obtain ⟨calls,answer,st⟩:=v
   cases answer with
   | none =>
    rw [stop_go time q offer]
    exact tightStopped room args current.fixed.legal clr q stage
   | some x =>
    rw [run_go time q offer]
    obtain ⟨lt,remaining,cur⟩:=progress time current.queue offer
    obtain ⟨_,_,_,_,w,pay,active⟩:=continuing room clr cur stage
    exact (ih _ lt active remaining).prepend w pay
def tightFilled (I : Store p) (h : Hash) (k : Nat) (s : MachineState) (out : Status) :=
 ∃ t n fee blocks,Walk keygenImage h s t out.1 n fee blocks∧Return s t ∧
  tightDelivered I out.2.2 t∧fee ≤ budget k out
theorem tightRun_fill (room : Room .key b) (args : Args p s b) (clr : Ready p b)
  (children : Next I h c l r k i b) (data : Readout p (save96 s) e)
  (pos : holds (save96 s) p .pos n) (q : Lane p.bits e n) (ok : I.live e (save96 s)) :
  tightFilled I h k s (go h c p.bits l r k i (l.cap+r.cap) e):=by
 obtain ⟨intro_,pc,saved,regs⟩:=before args room data.legal
 have start : Active I s b e (save96 s) n:=⟨pc,saved,⟨regs,data⟩,pos,q,ok⟩
 obtain ⟨_,_,_,_,step,ret,done,cost⟩:=tightLoopDone room args clr children start (adequate e l r)
 have full:=(Walk.ordinary intro_).trans step
 rw [List.nil_append] at full
 exact ⟨_,_,_,_,full,ret,done,by omega⟩
variable {q : MachineState→ Prop}
theorem tightKept_result {end_ : Half} (w : Protected p b q)
    (done : tightDelivered (keep I w) end_ t) : tightDelivered I end_ t∧q t:=by
  unfold tightDelivered at done ⊢
  split at done
  · exact ⟨⟨done.1,done.2.1⟩,done.2.2⟩
  · exact ⟨⟨done.1,done.2.1.1,done.2.2⟩,done.2.1.2⟩
theorem tightFramed (room : Room .key b) (args : Args p s b) (clr : Ready p b)
  (children : Next I h c l r k i b) (data : Readout p (save96 s) e)
  (pos : holds (save96 s) p .pos n) (ready : Lane p.bits e n) (ok : I.live e (save96 s))
  (w : Protected p b q) (seed : q (save96 s)) :
  let out:=go h c p.bits l r k i (l.cap+r.cap) e
  ∃ t n fee blocks,Walk keygenImage h s t out.1 n fee blocks∧Return s t ∧
   tightDelivered I out.2.2 t∧q t∧fee ≤ budget k out:=by
 obtain ⟨end_,_,_,_,path,ret,finished,cost⟩ :=
  tightRun_fill room args clr (children.retain w) data pos ready ⟨ok,seed⟩
 obtain ⟨key,preserved⟩:=tightKept_result w finished
 exact ⟨_,_,_,_,path,ret,key,preserved,cost⟩
end A156.KG.Fill
end
section
namespace A156.KG.Child
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Root
open A156.Frozen hiding small
variable {s t u : MachineState} {k j d i b n : Nat}
variable {x y : Frozen.VT} {X Y : List Frozen.VT}
variable {a : MachineState} {v w : Word}
variable {m f : Nat} {p : Fill.Plan}
variable {h : Hash} {c : Ctx} {l r : Tr} {state : St} {e : Half}
variable {I : Fill.Store p} {out : Fill.Status} {fuel fee : Nat}
attribute [local irreducible] Fill.go Fill.demand watch play nextM fillM Fill.save96 jump resume
def tightFollow (h : Hash) (I : Fill.Store p) (a : MachineState) (b d i k : Nat) (v : Fill.Status) :=
 ∃ t n fee nb,Walk keygenImage h a t v.1 n (28+(4+fee)+1) nb∧fee ≤ Fill.budget k v ∧
  Truth v∧Saved b a t∧Mark d i t∧Fill.tightDelivered I v.2.2 t ∧
  t.pc=(if v.2.1 then word 10680 else word 11108) ∧
  ∀ x : Word,b+208 ≤ x.toNat→ t.getMem x=a.getMem x
theorem tightRestored (d : Fill.tightDelivered I e s) (mem : t.mem=s.mem)
  (x10 : t.getReg .x10=s.getReg .x10) :
  Fill.tightDelivered I e t∧(t.getReg .x10=0 ↔ e.q=[]):=by
 have same:=Fill.Shield.plain p mem
 unfold Fill.tightDelivered at *
 cases w : e.q with
 | nil =>
  rw [w] at d
  exact ⟨⟨x10.trans d.1,I.final d.2 mem⟩,by rw [x10,d.1];simp⟩
 | cons z tail =>
  rw [w] at d
  obtain ⟨one,ok,r,sel,j,ps,queue⟩:=d
  exact ⟨⟨x10.trans one,I.kept ok same,r.transfer same,sel.same mem,j,ps.same mem,queue⟩,
   by rw [x10,one];simp⟩
theorem tightThrough (st : Start b d i n m a) (lo : 15704888+112 ≤ b)
   (q : Picked a b d i n 0 s) (cpl : Linked p b d i) (cost : Steps keygenImage a 22 28 s)
   (recur : Fill.Next I h c l r k i (b-112))
   (data : Fill.Readout p (Fill.save96 (jump s)) e)
   (pos : Fill.holds (Fill.save96 (jump s)) p .pos j) (lane : Fill.Lane p.bits e j)
   (live : I.live e (Fill.save96 (jump s))) :
   tightFollow h I a b d i k (Fill.go h c p.bits l r k i (l.cap+r.cap) e):=by
 obtain ⟨start,args,_⟩:=launch cpl st.room q
 have truthful:=tells_truth (h:=h) (c:=c) (k:=k) (i:=i) lane (Fill.adequate e l r)
 have walk:=Fill.tightFramed (lower st.room lo) args (cpl.ready st.room) recur data pos lane live
   (cpl.protect st.room data.legal s) (descend_guard q cpl st.room lo)
 generalize out : Fill.go h c p.bits l r k i (l.cap+r.cap) e=v at walk truthful ⊢
 obtain ⟨u,steps,fee,blocks,path,ret,delivery,stack,pay⟩:=walk
 obtain ⟨saved,mark,pc⟩:=back q st.room ret stack
 obtain ⟨br,copy,reg,mem,next,val⟩:=branch pc saved mark
 obtain ⟨tightDelivered,empty⟩:=tightRestored delivery mem val
 have main:=(Walk.ordinary cost).trans ((Walk.ordinary start).trans path)
 have done:=main.trans (Walk.ordinary br)
 rw [List.append_nil] at done
 refine ⟨_,_,_,_,done,pay,truthful,copy,reg,tightDelivered,?_,?_⟩
 · rw [next,← val]
   rw [show v.2.1 = !v.2.2.q.isEmpty from truthful]
   by_cases none : v.2.2.q=[]
   · rw [if_pos (empty.mpr none),none];rfl
   · rw [if_neg (empty.not.mpr none)]
     cases eq : v.2.2.q with
     | nil=>contradiction
     | cons=>rfl
 · intro x hi
   have hs:=stack x (by omega)
   have old : s.getMem x=(push a).getMem x:=by rw [MachineState.getMem,q.mem];rfl
   rw [MachineState.getMem,mem]
   exact hs.trans (old.trans (untouched st.room st.sp x (.inr hi)))
theorem tightFailed (st : Start b d i n m a) (stop : out.2.2.q=[])
   (path : tightFollow h I a b d i k out) (kp : 0 < k) :
   ∃ t w f nb,Walk keygenImage h a t out.1 w f nb∧Return a t∧t.getReg .x10=0 ∧
     I.cold out.2.2 t∧f ≤ 500000*out.1.length + 145000*k ∧
     ∀ x : Word,b+208 ≤ x.toNat→ t.getMem x=a.getMem x:=by
 obtain ⟨s,_,_,_,run,price,truth,copy,_,given,next,safe⟩:=path
 have flag : out.2.1=false:=by rw [Truth] at truth;rw [truth,stop];rfl
 rw [if_neg (by rw [flag];decide)] at next
 rw [Fill.tightDelivered,stop] at given
 obtain ⟨p,r,z,mem⟩:=exit st.room st.sp copy next
 have done:=run.trans (Walk.ordinary p)
 rw [List.append_nil] at done
 refine ⟨_,_,_,_,done,r,z.trans given.1,I.final given.2 mem,?_,?_⟩
 · have h:=failed_price kp price flag
   rw [← Nat.add_assoc] at h
   exact h
 · intro x hi
   rw [MachineState.getMem,mem]
   exact safe x hi
theorem tightPassed {z : Pick} {tail : List Pick} (found : out.2.2.q=z::tail)
    (path : tightFollow h I a b d i k out) :
    ∃ t w f nb,Walk keygenImage h a t out.1 w f nb ∧
      f ≤ 500000*out.1.length+144033∧Saved b a t∧Mark d i t∧t.pc=word 10680 ∧
      I.live out.2.2 t∧Fill.Readout p t out.2.2∧Fill.Anchor p t out.2.2 z ∧
      (∃ j,Fill.holds t p .pos j∧Fill.Lane p.bits {out.2.2 with q:=tail} j) ∧
      ∀ x : Word,b+208 ≤ x.toNat→ t.getMem x=a.getMem x:=by
  obtain ⟨t,_,_,_,run,price,truth,copy,mark,given,next,safe⟩:=path
  have flag : out.2.1=true:=by rw [Truth] at truth;rw [truth,found];rfl
  rw [if_pos flag] at next
  rw [Fill.tightDelivered,found] at given
  rw [Fill.budget,if_pos flag] at price
  exact ⟨_,_,_,_,run,by omega,copy,mark,next,given.2.1,given.2.2.1,given.2.2.2.1,
    given.2.2.2.2,safe⟩
end A156.KG.Child
namespace A156.KG.Request
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Root A156.KG.Child
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {rows : List Node} {h : Hash} {p : Fill.Plan} {I : Fill.Store p}
variable {l r : Tr} {q : Pick} {tail : List Pick} {e : Half} {out : Fill.Status}
variable {old : Past}
attribute [local irreducible] runJ Fill.go watch play nextM
theorem tightPath_truth (path : Child.tightFollow h I a b d i k out) : Child.Truth out:=by
 obtain ⟨_,_,_,_,_,_,yes,_⟩:=path
 exact yes
theorem tightJoin_case (start : Child.Start b d i old.length m a)
   (lt : old.length < m) (link : Child.Linked p b d i)
   (screen : runJ h (context rows) p.bits l r (9-d) i e=out)
   (path : Child.tightFollow h I a b d i (9-d) out)
   (found : out.2.2.q=q::tail)
   (reserve : ∀ s,I.live out.2.2 s→
     Label s d i∧Data s (heap d i) idx (old.map Prod.snd)) :
   let v:=watch h (nextM (context rows) (.join p.bits m l r) (9-d) i (putJoin old e))
   let w:=hitJoin h (context rows) (9-d) i q
   ∃ t s,Action h a t b (9-d) v∧v=replyJ old out q tail w ∧
     I.live out.2.2 s∧Fill.Readout p s out.2.2∧Fill.Anchor p s out.2.2 q ∧
     (∃ j,Fill.holds s p .pos j∧Fill.Lane p.bits {out.2.2 with q:=tail} j) ∧
     Added s t (heap d i) idx old.length w.2 (chosenID p s .x) (chosenID p s .y):=by
 obtain ⟨s,_,_,_,run,f,save,mark,pc,live,r,sel,j,safe⟩:=Child.tightPassed found path
 obtain ⟨lab,data⟩:=reserve s live
 have ask:=join_ask h rows start.valid r.legal link save pc mark lab sel.toSelected data start.room start.sp
 obtain ⟨t,u,_,_,run',cost,ret,priv,act,status,stack⟩:=ask.keep start.room start.sp
 dsimp only
 rw [join_eq lt screen (tightPath_truth path),found]
 rw [List.length_map] at cost act
 refine ⟨t,s,⟨⟨_,_,_,run.trans run',?_⟩,ret,?_,?_⟩,rfl,live,r,sel,j,u,
   priv.stable start.room,act⟩
 · apply priced_call
   have:=start.max
   change _ ≤ 500000*(out.1 ++ (hitJoin h (context rows) (9-d) i q).1).length
   rw [List.length_append,join_length]
   omega
 · rw [same_stack start.room start.sp] at stack
   exact fun x hx=>(stack x hx).trans (safe x hx)
 · exact status_eq (z:=.up (hitJoin h (context rows) (9-d) i q).2 q.1 q.2) status
end A156.KG.Request
end
section
namespace A156.KG.Resident
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Request A156.KG.Root A156.KG.Child
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
structure Stem where
 dep : Nat
 seqn : Nat
 base : Nat
 off : Nat
namespace Stem
def remaining (g : Stem):=8-g.dep
def code (g : Stem):=heap g.dep g.seqn
def terminal (g : Stem):=Install.leafAt g.dep g.seqn
def bits (g : Stem):=bitCount g.dep g.seqn
def cap (g : Stem):=limitAt g.dep g.seqn
def tree (g : Stem):=structureAt g.remaining g.dep g.seqn
def finish (g : Stem):=g.base + Install.total reserve g.remaining g.dep g.seqn
def stop (g : Stem):=g.off + Install.total increase g.remaining g.dep g.seqn
def lo (g : Stem) : Stem :=
 ⟨g.dep+1,2*g.seqn,g.base+reserve g.dep g.seqn,g.off+increase g.dep g.seqn⟩
def hi (g : Stem) : Stem:=⟨g.dep+1,2*g.seqn+1,g.lo.finish,g.lo.stop⟩
def top : Stem:=⟨0,0,0,0⟩
structure Fits (g : Stem) : Prop where
 valid : Nodes.Valid g.dep g.seqn
 short : g.dep=8→ g.seqn < 156
 entries : g.finish ≤ 150810
 ranks : g.stop ≤ 51918
variable {g : Stem}
theorem top_ok : Fits top :=
 ⟨⟨by decide,by decide⟩,by decide,by simpa only [finish,top,remaining,Nat.zero_add] using total_store.le.trans (by decide),
   by simpa only [stop,top,remaining,Nat.zero_add] using total_order.le.trans (by decide)⟩
theorem lo_code (g : Stem) : g.lo.code=2*g.code:=splitLeft
theorem hi_code (g : Stem) : g.hi.code=2*g.code+1:=splitRight
theorem pos (g : Stem) : 1 ≤ g.code:=heap_pos _ _
theorem Fits.lt (ok : Fits g) : g.code<512:=ok.valid.bound.1
theorem Fits.terminal_ok (ok : Fits g) (t : g.terminal=true) : TipPosition g.dep g.seqn:=by
 simp only [terminal,Install.leafAt,decide_eq_true_eq] at t
 have:=ok.valid.index
 rcases t with t|⟨t,h⟩
 · exact Or.inl ⟨t,ok.short t⟩
 rw [t] at this
 exact Or.inr ⟨t,by omega,this⟩
theorem Fits.depth (ok : Fits g) (t : g.terminal=false) : g.dep<8 :=
 Nodes.before_bottom ok.valid (by rw [← show g.terminal=Install.leafAt _ _ from rfl,t];decide)
theorem Fits.recur (ok : Fits g) (t : g.terminal=false) :
  g.remaining=g.lo.remaining+1:=by
 have:=ok.depth t
 change 8-g.dep=8-(g.dep+1)+1
 omega
theorem Fits.bound (ok : Fits g) (t : g.terminal=false) : g.code<256:=by
 have:=ok.depth t
 have a : 2^g.dep≤128:=Nat.pow_le_pow_right (by decide) (show g.dep ≤ 7 by omega)
 have:=ok.valid.index
 unfold code heap
 omega
theorem Fits.level (ok : Fits g) : g.bits≤19∧g.cap≤7183:=by
 obtain ⟨d,i,_,_⟩:=g
 have v : d≤8:=ok.valid.depth
 change bitCount d i ≤ 19∧limitAt d i ≤ 7183
 unfold bitCount limitAt
 constructor <;> split
 · decide
 · interval_cases d <;> decide
 · decide
 · interval_cases d <;> decide
theorem Fits.child_index (ok : Fits g) (t : g.terminal=false) (e : Nat) (e2 : e < 2) :
  Nodes.Valid (g.dep+1) (2*g.seqn+e)∧(g.dep+1=8→ 2*g.seqn+e<156):=by
 have l:=ok.depth t
 have n:=ok.valid.index
 simp only [terminal,Install.leafAt,decide_eq_false_iff_not] at t
 exact ⟨⟨l,by rw [pow_succ];omega⟩,by omega⟩
theorem Fits.last (ok : Fits g) (t : g.terminal=false) :
   g.hi.finish=g.finish∧g.hi.stop=g.stop:=by
 have z : Install.leafAt g.dep g.seqn ≠ true:=by change g.terminal ≠ true;rw [t];decide
 have step:=ok.recur t
 constructor
 · conv=>rhs; unfold finish; rw [step,Install.total,if_neg z]
   change g.base + reserve _ _ + Install.total reserve g.lo.remaining (g.dep+1) (2*g.seqn)
     + Install.total reserve g.lo.remaining (g.dep+1) (2*g.seqn+1)=_
   omega
 · conv=>rhs; unfold stop; rw [step,Install.total,if_neg z]
   change g.off + increase _ _ + Install.total increase g.lo.remaining (g.dep+1) (2*g.seqn)
     + Install.total increase g.lo.remaining (g.dep+1) (2*g.seqn+1)=_
   omega
theorem Fits.left (ok : Fits g) (t : g.terminal=false) : Fits g.lo:=by
 obtain ⟨v,z⟩:=ok.child_index t 0 (by decide)
 refine ⟨v,z,?_,?_⟩
 · exact le_trans (show g.lo.finish ≤ g.hi.finish from Nat.le_add_right _ _)
     ((ok.last t).1.le.trans ok.entries)
 · exact le_trans (show g.lo.stop ≤ g.hi.stop from Nat.le_add_right _ _)
     ((ok.last t).2.le.trans ok.ranks)
theorem Fits.right (ok : Fits g) (t : g.terminal=false) : Fits g.hi:=by
 obtain ⟨v,z⟩:=ok.child_index t 1 (by decide)
 exact ⟨v,z,(ok.last t).1.le.trans ok.entries,(ok.last t).2.le.trans ok.ranks⟩
theorem Fits.own (_ok : Fits g) (n : 0<g.dep) :
   g.base+g.cap≤g.lo.base∧g.lo.base≤g.finish:=by
 refine ⟨?_,?_⟩
 · change g.base + limitAt _ _ ≤ g.base + reserve _ _
   unfold reserve increase
   rw [if_neg (Nat.ne_of_gt n)]
   split <;> omega
 · unfold finish
   change g.base + reserve _ _ ≤ _
   cases g.remaining with
   | zero=>rw [Install.total]
   | succ m=>rw [Install.total]; split <;> omega
theorem Fits.tip_tree (_ok : Fits g) (t : g.terminal=true) :
  g.tree=.tip 11∧g.cap=11:=by
 have t' : Install.leafAt g.dep g.seqn=true := t
 simp only [tree,cap,limitAt,t',if_true]
 cases g.remaining <;> simp only [structureAt,t',if_true,and_self]
theorem Fits.join_tree (ok : Fits g) (t : g.terminal=false) :
  g.tree=.join g.bits g.cap g.lo.tree g.hi.tree:=by
 unfold tree
 rw [ok.recur t,structureAt,if_neg (show Install.leafAt g.dep g.seqn≠true from
  by change g.terminal≠true;rw [t];decide)]
 rfl
end Stem
end A156.KG.Resident
end
section
namespace A156.KG.Resident
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Request A156.KG.Root A156.KG.Child
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {vs vs' : List Node} {z : St} {p : Fill.Plan}
variable {e : Half} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
def values : St→ List Node
 | .tip vs=>vs
 | .join hist _ _ _ _ _=>hist.map Prod.snd
def Extends (z : St) (v : Fill.Reply) : Prop :=
 values z <+: values v.2.2 ∧ ∀ w,v.2.1=some w→ values v.2.2=values z ++ [w.val]
theorem extends_offer (vs : List Node) (item : VT) (y : St)
   (app : values y=vs ++ [item.val]) (z : St) (old : values z=vs) (events : Paid.Log) :
   Extends z (events,Request.attempt vs item,y):=by
 unfold Extends
 dsimp only
 rw [app,old]
 refine ⟨List.prefix_append _ _,?_⟩
 intro w win
 unfold Request.attempt at win
 split at win
 · contradiction
 · cases win
   rfl
theorem extends_tip (vs : List Node) (w : Paid.Log × Node) :
  Extends (.tip vs) (replyT vs w) :=
 extends_offer vs (.low w.2 vs.length) _ rfl _ rfl _
theorem extends_join (old : Past) (out : Fill.Status) (q : Pick) (tail : List Pick)
  (w : Paid.Log × Node) : Extends (putJoin old e) (replyJ old out q tail w):=by
 apply extends_offer (old.map Prod.snd) (.up w.2 q.1 q.2) _ _ _ rfl
 simp only [values,putJoin,List.map_append,List.map_cons,List.map_nil,VT.val]
def Ref (idx : Nat) (vs : List Node) (x : Node) (L : U32) :=
 ∃ j,vs[j]?=some x∧L=small (idx+j)
theorem Ref.extend (r : Ref idx vs x L) (pre : vs <+: vs') : Ref idx vs' x L := by
 obtain ⟨j,v,e⟩:=r
 obtain ⟨ys,rfl⟩:=pre
 exact ⟨j,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp v).1];exact v,e⟩
theorem eq_value (a : Rec s v x) (b : Rec s v y) : x=y:=by
 have eq:=a.read.symm.trans b.read
 rw [Child.words3,eq]
 exact ⟨rfl,rfl,rfl⟩
theorem ref_of_selected {vs : List VT} {o : Fill.Cell} {z : VT} (b : Fill.Bank idx s vs)
    (a : Rec s (Fill.outID s p o) z.val)
    (sel : ∃ j < vs.length,Fill.holds s p o (idx+j)) :
    Ref idx (vs.map VT.val) z.val (chosenID p s o):=by
  obtain ⟨j,hj,holds⟩:=sel
  have stored:=b.items j vs[j] (List.getElem?_eq_getElem hj)
  have eq:=eq_value (holds.present stored) a
  exact ⟨j,by rw [List.getElem?_map,List.getElem?_eq_getElem hj,Option.map_some,eq],holds⟩
theorem anchored (a : Fill.Anchor p s e q) (rd : Fill.Readout p s e)
  (left : values e.l=e.xs.map VT.val) (right : values e.r=e.ys.map VT.val) :
  Ref p.bx (values e.l) q.1.val (chosenID p s .x) ∧
  Ref p.byId (values e.r) q.2.val (chosenID p s .y):=by
 rw [left,right]
 exact ⟨ref_of_selected rd.bankX a.left a.leftAt,ref_of_selected rd.bankY a.right a.rightAt⟩
end A156.KG.Resident
end
section
namespace A156.KG.Resident
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Request A156.KG.Root A156.KG.Child
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
structure Head (g : Stem) (s : MachineState) (n : Nat) : Prop where
 fits : g.Fits
 count : n ≤ g.cap
 room : g.base+n ≤ g.lo.base
 lab : Label s g.dep g.seqn
 flag : cursorField s g.code 2=(if g.terminal then 1 else 0)
 mask : cursorField s g.code 3=small (2^g.bits-1)
 cap : cursorField s g.code 4=small g.cap
 base : cursorField s g.code 5=small g.base
 off : cursorField s g.code 6=small g.off
 seen : cursorField s g.code 7=small n
 f : cursorField s g.code 9=0
 c : cursorField s g.code 10=0
def Links (g : Stem) (s : MachineState) (old : Past) (e : Half) :=
 ∀ j pr,old[j]?=some pr→
  ∃ L R,Typed s (g.base+j) pr.2 L R ∧
   Ref g.lo.base (values e.l) pr.1.1 L∧Ref g.hi.base (values e.r) pr.1.2 R
def Tips (g : Stem) (s : MachineState) (vs : List Node) :=
 ∀ j x,vs[j]?=some x→ Typed s (g.base+j) x (small j) 4294967295
def Mirror (e : Half):=values e.l=e.xs.map VT.val∧values e.r=e.ys.map VT.val
def Queued (g : Stem) (s : MachineState) (e : Half) :=
 ∃ j,cursorField s g.code 8=small j∧Fill.Lane g.bits e j
inductive Stock (s : MachineState) (live : Bool) : Stem→ St→ Prop
 | lone {g : Stem} {vs : List Node} (leaf : g.terminal=true)
     (head : Head g s vs.length) (list : Tips g s vs) : Stock s live g (.tip vs)
 | branch {g : Stem} {old : Past} {e : Half} (fork : g.terminal=false)
     (head : Head g s old.length) (list : Links g s old e)
     (kids : live=true→ Mirror e∧Queued g s e)
     (left : Stock s live g.lo e.l) (right : Stock s live g.hi e.r) :
     Stock s live g (putJoin old e)
theorem Stock.cool (stock : Stock s live g z) : Stock s false g z:=by
 induction stock with
 | lone a b c=>exact .lone a b c
 | branch a b c _ _ _ left right=>exact .branch a b c (by simp) left right
theorem Stock.head (stock : Stock s live g z) : Head g s (values z).length:=by
 cases stock with
 | lone _ hdr _=>exact hdr
 | branch _ hdr _ _ _ _=>rw [putJoin,values,List.length_map];exact hdr
theorem Links.bank (h : Links g s old e) : Child.stores s g.base (old.map Prod.snd):=by
 intro j x eq
 rw [List.getElem?_map,Option.map_eq_some_iff] at eq
 obtain ⟨pr,gets,rfl⟩:=eq
 obtain ⟨_,_,a,_⟩:=h _ _ gets
 exact a.record
theorem Stock.bank (stock : Stock s live g z) : Child.stores s g.base (values z):=by
 cases stock with
 | lone _ _ entries=>exact fun _ _ get=>(entries _ _ get).record
 | branch _ _ links _ _ _=>exact links.bank
theorem Head.fits_mem (hdr : Head g s n) : g.base+n ≤ 150810:=by
 have e : g.lo.base ≤ g.finish:=by
  change g.base + reserve g.dep g.seqn ≤ g.base + Install.total _ g.remaining g.dep g.seqn
  cases g.remaining with
  | zero=>rw [Install.total]
  | succ m=>rw [Install.total]; split <;> omega
 exact hdr.room.trans (e.trans hdr.fits.entries)
theorem Head.prepare (hdr : Head g s vs.length) (nh : 0<g.dep) (lt : vs.length<g.cap)
  (magic : HasReciprocal s) (rs : Child.stores s g.base vs) : Data s g.code g.base vs:=by
 obtain ⟨a,b⟩:=hdr.fits.own nh
 have:=hdr.fits.entries
 exact ⟨hdr.fits.lt,by omega,hdr.base,hdr.seen,magic,rs⟩
theorem Stock.active (st : Stock s true g z) (nd : 0<g.dep) (lt : (values z).length < g.cap)
  (magic : HasReciprocal s) : Data s g.code g.base (values z) :=
 st.head.prepare nd lt magic st.bank
theorem Stock.as_bank {xs : List VT} (stock : Stock s live g z)
    (m : values z=xs.map VT.val) : Fill.Bank g.base s xs:=by
  have h:=stock.head.fits_mem
  rw [m,List.length_map] at h
  refine ⟨h,?_⟩
  intro j x get
  apply stock.bank j x.val
  rw [m,List.getElem?_map,get,Option.map_some]
end A156.KG.Resident
end
section
namespace A156.KG.Resident
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Request A156.KG.Root A156.KG.Child
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
structure Charted (g : Stem) (s : MachineState) (a : Tape) : Prop where
 valid : g.Fits
 base : a.base=small g.base
 off : a.off=small g.off
 grid : ∀ (u : Fin 512) (j : Fin 11),Below g.code u.val→
  (tape .key s).grid u j=(chart g.remaining g.dep g.seqn a).grid u j
variable {α : Tape}
attribute [local irreducible] Fill.newRoot fillArg
theorem Charted.first (ok : Charted g s α) :
  Head g s 0∧cursorField s g.code 8=small 0:=by
 have raw (j : Fin 11) : cursorField s g.code j.val=α.record g.dep g.seqn j.val :=
  (ok.grid ⟨g.code,ok.valid.lt⟩ j (Below.reflZ _)).trans (Fill.grid_top _ _ _ _ _ _ rfl)
 exact ⟨⟨ok.valid,Nat.zero_le _,Nat.le_add_right _ _,⟨raw 0,raw 1⟩,raw 2,raw 3,raw 4,
  (raw 5).trans ok.base,(raw 6).trans ok.off,raw 7,raw 9,raw 10⟩,raw 8⟩
theorem Charted.left (ok : Charted g s α) (branch : g.terminal=false) :
   Charted g.lo s (α.emit g.dep g.seqn):=by
 refine ⟨ok.valid.left branch,?_,?_,?_⟩
 · exact congrArg (· + small (reserve g.dep g.seqn)) ok.base |>.trans
     (BitVec.ofNat_add ..).symm
 · exact congrArg (· + small (increase g.dep g.seqn)) ok.off |>.trans
     (BitVec.ofNat_add ..).symm
 intro u j below
 have up : Below g.code u.val:=Below.upZ (e:=0) (by decide) (by rw [g.lo_code] at below;exact below)
 rw [ok.grid u j up,ok.valid.recur branch]
 exact retain_left _ _ _ _ _ _ branch below
theorem Charted.right (ok : Charted g s α) (branch : g.terminal=false) :
   Charted g.hi s (chart g.lo.remaining g.lo.dep g.lo.seqn (α.emit g.dep g.seqn)):=by
 have left:=ok.left branch
 obtain ⟨base,off⟩:=chart_count g.lo.remaining g.lo.dep g.lo.seqn (α.emit g.dep g.seqn)
 refine ⟨ok.valid.right branch,?_,?_,?_⟩
 · rw [base,left.base]
   exact (BitVec.ofNat_add ..).symm
 · rw [off,left.off]
   exact (BitVec.ofNat_add ..).symm
 intro u j below
 have up : Below g.code u.val:=Below.upZ (e:=1) (by decide) (by rw [g.hi_code] at below;exact below)
 have z : Install.leafAt g.dep g.seqn≠true:=by change g.terminal≠true;rw [branch];decide
 rw [ok.grid u j up,ok.valid.recur branch,chart,if_neg z]
 rfl
theorem no_values (tr : Tr) : values (St.init tr)=[]:=by cases tr <;> rfl
theorem Charted.stock (ok : Charted g s α) : Stock s true g (St.init g.tree):=by
 generalize size : g.remaining=n
 induction n using Nat.strong_induction_on generalizing g α with
 | h n ih =>
   obtain ⟨head,pos⟩:=ok.first
   cases b : g.terminal with
   | true =>
     rw [(ok.valid.tip_tree b).1,St.init]
     exact .lone b head (by intro j x eq;simp at eq)
   | false =>
     rw [ok.valid.join_tree b,St.init]
     have len : g.lo.remaining<n:=by have:=ok.valid.recur b;omega
     let e : Half:=⟨St.init g.lo.tree,St.init g.hi.tree,[],[],[]⟩
     refine .branch (e:=e) b head (by intro j p eq;simp at eq) (fun _ => ⟨?_,0,pos,
       Fill.start _ _ _⟩) (ih _ len (ok.left b) rfl) (ih _ len (ok.right b) rfl)
     exact ⟨no_values _,no_values _⟩
theorem fresh (pre : KeyPrepared s rows) (inst : Installed .key s t rows)
  (entry : Root.Entry (fillArg t)) : Charted Stem.top (Fill.newRoot t) (tape .key s):=by
 refine ⟨Stem.top_ok,pre.base,pre.off,?_⟩
 intro u j _
 rw [Fill.newRoot_grid entry,inst.tape_eq]
 rfl
theorem init_top : St.init Stem.top.tree=putJoin [] Fill.topState:=by
 rw [Stem.top_ok.join_tree (by decide),St.init]
 have l : Stem.top.lo.tree=side 0:=correspondence (by decide : 7+1=8) 0
 have r : Stem.top.hi.tree=side 1:=correspondence (by decide : 7+1=8) 1
 rw [l,r]
 rfl
theorem initial (pre : KeyPrepared s rows) (inst : Installed .key s t rows)
  (entry : Root.Entry (fillArg t)) : Stock (Fill.newRoot t) true Stem.top (putJoin [] Fill.topState):=by
 rw [←init_top]
 exact (fresh pre inst entry).stock
end A156.KG.Resident
end
section
namespace A156.KG.Resident
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Request A156.KG.Root A156.KG.Child
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
def Keeps (s t : MachineState) (i : Nat) :=
 ∀ {x : Node} {L R : U32},Typed s i x L R→ Typed t i x L R
theorem Keeps.from_words (h : i<150810→ ∀ j,j<32→ t.getMem (atRec i j)=s.getMem (atRec i j)) :
   Keeps s t i:=by
 intro x L R r
 have lk (j : Nat) (hj : j=24∨j=28) : t.getWord32 (atRec i j)=s.getWord32 (atRec i j):=by
   unfold MachineState.getWord32
   rw [rec_link r.valid hj,h r.valid 24 (by decide)]
 exact ⟨r.valid,immutable_value r.valid r.record (fun _ hj => h r.valid _ (by omega)),
   (lk _ (.inl rfl)).trans r.pair.left,(lk _ (.inr rfl)).trans r.pair.right⟩
structure Same (g : Stem) (s t : MachineState) : Prop where
 slots : ∀ k j,k<512→ j<11→ Below g.code k→ cursorField t k j=cursorField s k j
 entries : ∀ k,g.base≤k→ k<g.finish→ Keeps s t k
structure Parent (g : Stem) (s t : MachineState) : Prop where
 slots : ∀ j,j<11→ j≠8→ cursorField t g.code j=cursorField s g.code j
 entries : ∀ k,g.base≤k→ k<g.lo.base→ Keeps s t k
theorem Same.stable (g : Stem) (h : StableMem s t) : Same g s t :=
 ⟨fun _ _ k j _=>h.cursor k j,fun _ _ _=>Keeps.from_words fun hk _ hj=>h.entry hk hj⟩
theorem Stem.lower (g : Stem) : g.base≤g.lo.base:=Nat.le_add_right _ _
theorem Stem.cut (g : Stem) : g.lo.base≤g.finish:=by
 change g.base+reserve _ _ ≤ g.base + Install.total reserve g.remaining g.dep g.seqn
 cases g.remaining <;> rw [Install.total]
 split <;> omega
theorem Stem.begin_le (g : Stem) : g.base≤g.finish:=Nat.le_add_right _ _
theorem Stem.to_left (g : Stem) : g.lo.finish≤g.hi.finish:=Nat.le_add_right _ _
theorem Stem.before_left (g : Stem) : g.code<g.lo.code:=by rw [g.lo_code];have:=g.pos;omega
theorem Stem.before_right (g : Stem) : g.code<g.hi.code:=by rw [g.hi_code];omega
theorem Same.parent (h : Same g s t) (ok : g.Fits) : Parent g s t :=
 ⟨fun _ j _=>h.slots _ _ ok.lt j (Below.reflZ _),
  fun _ lo hi=>h.entries _ lo (lt_of_lt_of_le hi g.cut)⟩
theorem Same.left (h : Same g s t) (ok : g.Fits) (fork : g.terminal=false) : Same g.lo s t:=by
 refine ⟨fun k j hk hj below=>h.slots _ _ hk hj ?_,
  fun _ lo hi=>h.entries _ (g.lower.trans lo)
   (lt_of_lt_of_le hi (g.to_left.trans (ok.last fork).1.le))⟩
 rw [g.lo_code] at below
 exact Below.upZ (e:=0) (by decide) below
theorem Same.right (h : Same g s t) (ok : g.Fits) (fork : g.terminal=false) : Same g.hi s t:=by
 refine ⟨fun k j hk hj below=>h.slots _ _ hk hj ?_,
  fun _ lo hi=>h.entries _ ((g.lower.trans g.lo.begin_le).trans lo)
   (lt_of_lt_of_le hi (ok.last fork).1.le)⟩
 rw [g.hi_code] at below
 exact Below.upZ (e:=1) (by decide) below
theorem Head.move (hdr : Head g s n) (m : Parent g s t) : Head g t n :=
 ⟨hdr.fits,hdr.count,hdr.room,⟨(m.slots 0 (by decide) (by decide)).trans hdr.lab.level,
   (m.slots 1 (by decide) (by decide)).trans hdr.lab.index⟩,
   (m.slots 2 (by decide) (by decide)).trans hdr.flag,
   (m.slots 3 (by decide) (by decide)).trans hdr.mask,
   (m.slots 4 (by decide) (by decide)).trans hdr.cap,
   (m.slots 5 (by decide) (by decide)).trans hdr.base,
   (m.slots 6 (by decide) (by decide)).trans hdr.off,
   (m.slots 7 (by decide) (by decide)).trans hdr.seen,
   (m.slots 9 (by decide) (by decide)).trans hdr.f,
   (m.slots 10 (by decide) (by decide)).trans hdr.c⟩
theorem Links.change {e' : Half} (ls : Links g s old e) (hdr : Head g s old.length)
    (m : Parent g s t) (left : values e.l <+: values e'.l)
    (right : values e.r <+: values e'.r) : Links g t old e' := by
  intro j pr eq
  have:=(List.getElem?_eq_some_iff.mp eq).1
  have:=hdr.room
  obtain ⟨L,R,st,lo,hi⟩:=ls _ _ eq
  exact ⟨L,R,m.entries _ (Nat.le_add_right _ _) (by omega) st,lo.extend left,hi.extend right⟩
theorem Tips.change (ls : Tips g s vs) (hdr : Head g s vs.length) (m : Parent g s t) :
  Tips g t vs:=by
 intro j x eq
 have:=(List.getElem?_eq_some_iff.mp eq).1
 have:=hdr.room
 exact m.entries _ (Nat.le_add_right _ _) (by omega) (ls j x eq)
theorem Stock.move (st : Stock s live g z) (m : Same g s t) : Stock t live g z:=by
 induction st with
 | lone leaf hdr stock =>
  have a:=m.parent hdr.fits
  exact .lone leaf (hdr.move a) (stock.change hdr a)
 | branch fork hdr ls act _ _ il ir =>
  have a:=m.parent hdr.fits
  refine .branch fork (hdr.move a) (ls.change hdr a (List.prefix_refl _) (List.prefix_refl _))
   ?_ (il (m.left hdr.fits fork)) (ir (m.right hdr.fits fork))
  intro use_
  obtain ⟨same,j,atj,lane⟩:=act use_
  exact ⟨same,j,(m.slots _ 8 hdr.fits.lt (by decide) (Below.reflZ _)).trans atj,lane⟩
end A156.KG.Resident
end
section
namespace A156.KG.Resident
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Request A156.KG.Root A156.KG.Child
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
def Aside (v : Word):=(2097160≤v.toNat∧v.toNat<2107048) ∨
  (8447336≤v.toNat∧v.toNat<15704888)∨16775760≤v.toNat
structure Beyond (g : Stem) (s t : MachineState) : Prop where
 slots : ∀ k j,k<512→ j<11→ ¬Below g.code k→ cursorField t k j=cursorField s k j
 entries : ∀ k,k<g.base∨g.finish≤k→ Keeps s t k
 aside : ∀ v,Aside v→ t.getMem v=s.getMem v
theorem Beyond.trans (r : Beyond g s t) (p : Beyond g t u) : Beyond g s u :=
 ⟨fun i j a b c=>(p.slots i j a b c).trans (r.slots i j a b c),
  fun i h _ _ _ x=>p.entries i h (r.entries i h x),
  fun i h=>(p.aside i h).trans (r.aside i h)⟩
theorem Beyond.stable (g : Stem) (m : StableMem s t) : Beyond g s t :=
 ⟨fun _ _ hi hj _=>m.cursor hi hj,
  fun _ _=>Keeps.from_words fun hi _ hj=>m.entry hi hj,
  fun i h=>m i (by unfold Aside at h;omega)⟩
theorem Beyond.selfB (g : Stem) (s : MachineState) : Beyond g s s :=
 Beyond.stable g (StableMem.same rfl)
theorem Beyond.left (r : Beyond g.lo s t) (ok : g.Fits) (fork : g.terminal=false) :
   Beyond g s t∧Parent g s t∧Same g.hi s t:=by
 have last:=(ok.last fork).1
 have cut:=g.to_left
 have start:=g.lower
 have n:=g.before_left
 refine ⟨⟨?_,fun k h => r.entries k (by omega),r.aside⟩,
   ⟨fun j hj _=>r.slots _ _ ok.lt hj (fun m=>(Nat.not_le.mpr n) m.geZ),
     fun k _ lt=>r.entries k (.inl lt)⟩,
   ⟨?_,fun k lower _=>r.entries k (.inr lower)⟩⟩
 · intro k j hk hj off
   apply r.slots _ _ hk hj
   rw [g.lo_code]
   exact fun h=>off (Below.upZ (e:=0) (by decide) h)
 · intro k j hk hj on_
   apply r.slots _ _ hk hj
   rw [g.lo_code]
   rw [g.hi_code] at on_
   exact fun h=>Below.neZ g.pos h on_
theorem Beyond.right (r : Beyond g.hi s t) (ok : g.Fits) (fork : g.terminal=false) :
   Beyond g s t∧Parent g s t∧Same g.lo s t:=by
 have last:=(ok.last fork).1
 have cut : g.lo.base≤g.hi.base:=g.lo.begin_le
 have start:=g.lower
 have n:=g.before_right
 refine ⟨⟨?_,fun k h => r.entries k (by omega),r.aside⟩,
   ⟨fun j hj _=>r.slots _ _ ok.lt hj (fun m=>(Nat.not_le.mpr n) m.geZ),
     fun k _ lt=>r.entries k (.inl (lt_of_lt_of_le lt cut))⟩,
   ⟨?_,fun k _ upper=>r.entries k (.inl upper)⟩⟩
 · intro k j hk hj off
   apply r.slots _ _ hk hj
   rw [g.hi_code]
   exact fun h=>off (Below.upZ (e:=1) (by decide) h)
 · intro k j hk hj on_
   apply r.slots _ _ hk hj
   rw [g.hi_code]
   rw [g.lo_code] at on_
   exact Below.neZ g.pos on_
theorem Beyond.magic (r : Beyond g s t) (x : HasReciprocal s) : HasReciprocal t :=
 (r.aside 16777136#64 (by unfold Aside;decide)).trans x
theorem Beyond.table (r : Beyond g s t) (src : ResultRows .key s 0 412 rows) :
  ResultRows .key t 0 412 rows:=by
 refine ⟨src.1,?_⟩
 intro k hk
 have stable (j : Nat) (hj : j≤16) :
   t.getMem (rowAt .key (0+k)+word j)=s.getMem (rowAt .key (0+k)+word j):=by
  apply r.aside
  unfold Aside
  rw [word,row_position _ _ _ (by omega) hj,show (imageBase .key).toNat=2097160 by rfl]
  omega
 have zero:=stable 0 (by decide)
 rw [show word 0=0#64 by rfl,BitVec.add_zero] at zero
 rw [← src.2 k hk,loadAt,loadAt,zero]
 exact congrArg₂ (fun x y=>Triple.mk _ x y) (stable 8 (by decide)) (stable 16 (by decide))
end A156.KG.Resident
end
section
namespace A156.KG.Resident
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Request A156.KG.Root A156.KG.Child
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
structure LocalEdit (g : Stem) (s t : MachineState) (col band : Nat) : Prop where
 low : g.base ≤ band
 slots : ∀ i j,i<512→ j<11→ i≠g.code∨j≠col→ cursorField t i j=cursorField s i j
 entries : ∀ i,i < band∨g.lo.base ≤ i→ Keeps s t i
 aside : ∀ v,Aside v→ t.getMem v=s.getMem v
variable {band col : Nat}
theorem LocalEdit.beyond (m : LocalEdit g s t col band) : Beyond g s t:=by
 refine ⟨?_,fun i h=>m.entries i (by have:=m.low;have:=g.cut;omega),m.aside⟩
 intro i j hi hj off
 exact m.slots i j hi hj (Or.inl (fun eq=>off (by rw [eq];exact Below.reflZ _)))
theorem LocalEdit.left (m : LocalEdit g s t col band) : Same g.lo s t:=by
 refine ⟨?_,fun _ l _=>m.entries _ (.inr l)⟩
 intro i j hi hj inside
 have:=inside.geZ
 have:=g.before_left
 exact m.slots i j hi hj (.inl (by omega))
theorem LocalEdit.right (m : LocalEdit g s t col band) : Same g.hi s t:=by
 refine ⟨?_,fun _ l _=>m.entries _ (.inr (g.lo.begin_le.trans l))⟩
 intro i j hi hj inside
 have:=inside.geZ
 have:=g.before_right
 exact m.slots i j hi hj (.inl (by omega))
theorem LocalEdit.scan (m : LocalEdit g s t 8 g.lo.base) (ok : g.Fits) : Parent g s t :=
 ⟨fun _ hj away=>m.slots _ _ ok.lt hj (.inr away),fun _ _ lt=>m.entries _ (.inl lt)⟩
def Write (g : Stem) (s t : MachineState) (n : Nat) (x : Node) (L R : U32) :=
 Added s t g.code g.base n x L R
theorem Write.view (w : Write g s t n x L R) (bound : g.base+n<g.lo.base) :
   LocalEdit g s t 7 (g.base+n)∧Typed t (g.base+n) x L R ∧
     cursorField t g.code 7=small (n+1):=by
 obtain ⟨u,before,inserted⟩:=w
 refine ⟨⟨Nat.le_add_right _ _,?_,?_,?_⟩,inserted.new,inserted.count⟩
 · intro i j hi hj off
   exact (inserted.same _ _ hi hj off).trans (before.cursor hi hj)
 · intro i other y L' R' st
   have keep : Keeps s u i:=Keeps.from_words (fun hi _ hj=>before.entry hi hj)
   exact inserted.typed (by omega) (keep st)
 · intro v aside
   unfold Aside at aside
   exact (inserted.away (by omega)).trans (before _ (by omega))
theorem Head.bump (hdr : Head g s n) (nd : 0<g.dep) (room : n<g.cap)
   (w : Write g s t n x L R) : Head g t (n+1):=by
 have fit : g.base+n<g.lo.base:=by have:=(hdr.fits.own nd).1;omega
 obtain ⟨m,_,count⟩:=w.view fit
 have same (j : Nat) (hj : j<11) (off : j≠7):=m.slots g.code j hdr.fits.lt hj (.inr off)
 exact ⟨hdr.fits,room,by omega,⟨(same 0 (by decide) (by decide)).trans hdr.lab.level,
   (same 1 (by decide) (by decide)).trans hdr.lab.index⟩,
   (same 2 (by decide) (by decide)).trans hdr.flag,
   (same 3 (by decide) (by decide)).trans hdr.mask,
   (same 4 (by decide) (by decide)).trans hdr.cap,
   (same 5 (by decide) (by decide)).trans hdr.base,
   (same 6 (by decide) (by decide)).trans hdr.off,
   count,(same 9 (by decide) (by decide)).trans hdr.f,(same 10 (by decide) (by decide)).trans hdr.c⟩
end A156.KG.Resident
end
section
namespace A156.KG.Resident
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Request A156.KG.Root A156.KG.Child
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
def Output (v : Word):=v.toNat<2097160∨15704888≤v.toNat∧v.toNat<16775760
structure AtPlan (g : Stem) (p : Fill.Plan) : Prop where
 legal : Fill.Legal p
 fits : g.Fits
 fork : g.terminal=false
 id : p.id=g.code
 bx : p.bx=g.lo.base
 byId : p.byId=g.hi.base
 bits : p.bits=g.bits
 x : Output p.xout
 y : Output p.yout
def sub (g : Stem) (b : Nat) :=
 Child.subPlan b g.dep g.seqn g.lo.base g.hi.base g.bits
theorem AtPlan.top : AtPlan Stem.top Fill.topPlan:=by
 refine ⟨Fill.top_legal,Stem.top_ok,by decide,rfl,rfl,?_,rfl,by unfold Output;decide,
   by unfold Output;decide⟩
 change 48634=0+Install.total reserve 7 1 0
 rw [Nat.zero_add,Fill.left_count]
theorem AtPlan.nested (valid : g.Fits) (fork : g.terminal=false) (room : Child.Space b) :
   AtPlan g (sub g b):=by
 have link : Child.Linked (sub g b) b g.dep g.seqn:=Child.sub_link _ _ _ _ _ _
 have:=room.above.top
 have:=room.low
 refine ⟨link.legal room ⟨g.pos,valid.bound fork⟩ valid.level.1,valid,fork,rfl,rfl,rfl,rfl,?_,?_⟩
 · rw [link.x,Output,word,BitVec.toNat_ofNat];omega
 · rw [link.y,Output,word,BitVec.toNat_ofNat];omega
theorem AtPlan.pos (o : AtPlan g p) : p.loc .pos=cellAt .key g.code 8:=by
 rw [Fill.Plan.loc,Fill.selfPtr,o.id,cellAt,word,word,← BitVec.ofNat_add]
 rfl
theorem AtPlan.mask (o : AtPlan g p) : p.loc .mask=cellAt .key g.code 3:=by
 rw [Fill.Plan.loc,Fill.selfPtr,o.id,cellAt,word,word,← BitVec.ofNat_add]
 rfl
theorem AtPlan.countX (o : AtPlan g p) : p.loc .countX=cellAt .key g.lo.code 7:=by
 rw [Fill.Plan.loc,Fill.childPtr,o.id,cellAt,g.lo_code,word,word,word,
  ← BitVec.ofNat_add,show (cursorBase .key).toNat=8424808 by rfl]
 congr 1
 omega
theorem AtPlan.countY (o : AtPlan g p) : p.loc .countY=cellAt .key g.hi.code 7:=by
 rw [Fill.Plan.loc,Fill.childPtr,o.id,cellAt,g.hi_code,word,word,word,
  ← BitVec.ofNat_add,show (cursorBase .key).toNat=8424808 by rfl]
 congr 1
 omega
theorem AtPlan.baseX (o : AtPlan g p) : p.loc .baseX=cellAt .key g.lo.code 5:=by
 rw [Fill.Plan.loc,Fill.childPtr,o.id,cellAt,g.lo_code,word,word,word,
  ← BitVec.ofNat_add,show (cursorBase .key).toNat=8424808 by rfl]
 congr 1
 omega
theorem AtPlan.baseY (o : AtPlan g p) : p.loc .baseY=cellAt .key g.hi.code 5:=by
 rw [Fill.Plan.loc,Fill.childPtr,o.id,cellAt,g.hi_code,word,word,word,
  ← BitVec.ofNat_add,show (cursorBase .key).toNat=8424808 by rfl]
 congr 1
 omega
end A156.KG.Resident
end
section
namespace A156.KG.Resident
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Request A156.KG.Root A156.KG.Child
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
theorem Output.apart (o : Output v) (hi : k<512) (hj : j<11) : cellAt .key k j ≠ v:=by
 intro eq
 have a:=(cell_pos .key hi hj)
 rw [eq,show (cursorBase .key).toNat=8424808 by rfl] at a
 unfold Output at o
 omega
theorem Output.side (o : Output v)
  (side : Aside w∨2107048≤w.toNat∧w.toNat<8424808) : w ≠ alignToDword v:=by
 intro eq
 subst w
 unfold Aside at side
 rw [alignToDword_toNat] at side
 unfold Output at o
 omega
theorem AtPlan.clear (plan : AtPlan g p)
   (side : Aside w∨2107048≤w.toNat∧w.toNat<8424808) :
   ∀ j,Fill.Changed j→ w≠alignToDword (p.loc j):=by
 rintro j (rfl|rfl|rfl)
 · exact plan.x.side side
 · exact plan.y.side side
 · rw [plan.pos]
   intro eq
   subst w
   have:=cursor_bounds plan.fits.lt (show 8<11 by decide)
   unfold Aside at side
   omega
theorem AtPlan.write (plan : AtPlan g p) (mem : Fill.Shield p s t) :
   LocalEdit g s t 8 g.lo.base:=by
 refine ⟨g.lower,?_,?_,fun _ h=>mem.rest _ (plan.clear (.inl h))⟩
 · intro k j hk hj ne
   apply mem.word32 _ (cursorAligned hk hj)
   rintro o (rfl|rfl|rfl)
   · exact plan.x.apart hk hj
   · exact plan.y.apart hk hj
   · rw [plan.pos]; exact cursor_apart hk hj plan.fits.lt (by decide) ne
 · intro i _
   apply Keeps.from_words
   intro h j hj
   exact mem.rest _ (plan.clear (.inr (rec_bound h hj)))
theorem AtPlan.saved (plan : AtPlan g p) (q : Queued g s e) :
  ∃ j,Fill.holds s p .pos j∧Fill.Lane p.bits e j:=by
 obtain ⟨j,z,v⟩:=q
 rw [plan.bits]
 exact ⟨j,by rw [Fill.holds,plan.pos];exact z,v⟩
theorem AtPlan.read (plan : AtPlan g p) (head : Head g s n) (m : Mirror e)
   (l : Stock s live g.lo e.l) (r : Stock s live g.hi e.r) :
   Fill.Readout p s e:=by
 have a:=l.head
 have b:=r.head
 rw [m.1,List.length_map] at a
 rw [m.2,List.length_map] at b
 refine ⟨plan.legal,a.count.trans a.fits.level.2,b.count.trans b.fits.level.2,?_,?_,?_,?_,?_,?_,?_⟩
 · rw [Fill.holds,plan.countX];exact a.seen
 · rw [Fill.holds,plan.countY];exact b.seen
 · rw [Fill.holds,plan.baseX,plan.bx];exact a.base
 · rw [Fill.holds,plan.baseY,plan.byId];exact b.base
 · rw [Fill.holds,plan.mask,plan.bits];exact head.mask
 · rw [plan.bx];exact l.as_bank m.1
 · rw [plan.byId];exact r.as_bank m.2
end A156.KG.Resident
end
section
namespace A156.KG.Resident
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Request A156.KG.Root A156.KG.Child
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
structure Pending (g : Stem) (origin : MachineState) (old : Past)
  (live : Bool) (e : Half) (s : MachineState) : Prop where
 far : Beyond g origin s
 head : Head g s old.length
 links : Links g s old e
 mirror : live=true→ Mirror e
 left : Stock s live g.lo e.l
 right : Stock s live g.hi e.r
theorem Pending.keep (r : Pending g a old live e s) (plan : AtPlan g p)
  (step : Fill.Shield p s t) : Pending g a old live e t:=by
 have m:=plan.write step
 have f:=m.scan plan.fits
 exact ⟨r.far.trans m.beyond,r.head.move f,
  r.links.change r.head f (List.prefix_refl _) (List.prefix_refl _),r.mirror,
  r.left.move m.left,r.right.move m.right⟩
def storage (plan : AtPlan g p) (a : MachineState) (old : Past) : Fill.Store p where
 live:=Pending g a old true
 cold:=Pending g a old false
 kept:=fun r step=>r.keep plan step
 final:=fun r mem=>r.keep plan (Fill.Shield.plain _ mem)
theorem Pending.read (r : Pending g a old true e s) (plan : AtPlan g p) :
  Fill.Readout p s e :=
 plan.read r.head (r.mirror rfl) r.left r.right
theorem Pending.pack (r : Pending g a old live e s) (fork : g.terminal=false)
  (pos : live=true→ Queued g s e) : Stock s live g (putJoin old e) :=
 .branch fork r.head r.links (fun eq=>⟨r.mirror eq,pos eq⟩) r.left r.right
theorem Pending.cold (r : Pending g a old true e s) : Pending g a old false e s :=
 ⟨r.far,r.head,r.links,by simp,r.left.cool,r.right.cool⟩
theorem same_join {e' : Half} {old' : Past} (eq : putJoin old e=putJoin old' e') :
    old=old' ∧ e=e' := by
  cases e
  cases e'
  simp only [putJoin,St.join.injEq,Half.mk.injEq] at *
  exact eq
theorem open_join (r : Stock s true g (putJoin old e)) (ok : Beyond g a s) :
  Pending g a old true e s∧Queued g s e:=by
 generalize h : putJoin old e=z at r
 cases r with
 | lone =>
  unfold putJoin at h
  contradiction
 | branch fork head links enough left right =>
  obtain ⟨rfl,rfl⟩:=same_join h
  exact ⟨⟨ok,head,links,fun _=>(enough rfl).1,left,right⟩,(enough rfl).2⟩
theorem storage_start (pre : KeyPrepared s rows) (inst : Installed .key s t rows)
  (entry : Root.Entry (fillArg t)) :
  (storage AtPlan.top (Fill.newRoot t) []).live Fill.topState (Fill.newRoot t) :=
 (open_join (initial pre inst entry) (Beyond.selfB _ _)).1
end A156.KG.Resident
end
