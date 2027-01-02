-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.WalkBeforeSteps
import ShrincsGolfCandidate.CamusA156.Scheme.Keygen.PolyChain
set_option autoImplicit false
set_option maxHeartbeats 1220000
set_option maxRecDepth 17000
section
namespace A156.KG.Chain
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
attribute [local irreducible] keygenImage scanImage
structure Travel (z : Site) (h : Hash) (s t : MachineState) (l : Log) (n c b : Nat) : Prop where
 run : Walk z.image h s t l n c b
 keep : RegsPreserved (touched z) s t
 mem : Preserves z 888 1048 s t
variable {z : Site} {s t u : MachineState} {lf j i n m c d b p : Nat} {xs : List Node}
    {h : Hash} {l l' : Log} {q : Query} {a : Answer}
theorem Travel.trans (x : Travel z h s t l n c b) (y : Travel z h t u l' m d p) :
  Travel z h s u (l++l') (n+m) (c+d) (b+p) :=
 ⟨x.run.trans y.run,fun r hr=>(y.keep r hr).trans (x.keep r hr),x.mem.trans y.mem⟩
theorem Travel.still (x : Still z s t n c) : Travel z h s t [] n c 0 :=
 ⟨.ordinary x.run,x.keep,x.mem⟩
theorem written (dst : s.getReg .x12=dstBuf z) (v : Answer) :
  Reply z (writeHash s v) v∧Preserves z 888 1048 s (writeHash s v):=by
 have w:=writeHash_getMem_words s v
 rw [dst] at w
 refine ⟨⟨w.1,w.2.1,w.2.2.1⟩,?_⟩
 intro x hx
 apply KeyPrefix.writeHash_getMem_ne
 all_goals
  rw [dst]
  intro e
  subst x
  unfold clear at hx
  cases z <;> revert hx <;> decide +kernel
theorem reply_kept (r : Reply z s a) (mem : ∀ x,t.getMem x=s.getMem x) :
  Reply z t a :=
 ⟨(mem _).trans r.x,(mem _).trans r.y,(mem _).trans r.z0⟩
theorem after_call (pc : Here z p s) (v : Answer) :
 (writeHash s v).pc=point z p + 4:=congrArg (·+4) pc
theorem resume (post : Posted z s q (stopAt j)) (one : q.blocks=1)
   (ly : Layout z s lf j xs) (atS : At z s i j) (h : Hash) :
   ∃ t,Travel z h s t [(q,h q)] (1 + if j<15 then 0 else 1) (130 + if j<15 then 0 else 1) 1 ∧
     Here z 5984 t∧Layout z t lf j xs∧At z t i j∧Reply z t (h q):=by
 let u:=writeHash s (h q)
 obtain ⟨r,mem⟩:=written post.dst (h q)
 have keep : RegsPreserved (touched z) s u:=fun _ _=>rfl
 have walk:=Walk.hash (h:=h) post.instr post.call post.admit post.arg
 rw [one] at walk
 have travel : Travel z h s u [(q,h q)] 1 130 1:=⟨walk,keep,mem⟩
 have ly' : Layout z u lf j xs := ly.keep keep mem
 have atU : At z u i j:=atS.keep (fun _ _=>rfl)
 have loc : u.pc=point z (stopAt j)+4:=after_call post.pc _
 by_cases hj : j < 15
 · simp only [stopAt,if_pos hj] at loc ⊢
   have e : point z 5980 + 4=point z 5984:=by cases z <;> rfl
   exact ⟨u,travel,loc.trans e,ly',atU,r⟩
 · simp only [stopAt,if_neg hj] at loc ⊢
   have e : point z 6228 + 4=point z 6232:=by cases z <;> rfl
   have k:=run6232 (show Here z 6232 u from loc.trans e)
   have pre : Prepare z u (st6232 z u) 1 1:=quiet k
   exact ⟨st6232 z u,travel.trans (.still pre.widen),by cases z <;> rfl,
     ly'.after pre,atU.keep pre.keep,reply_kept r k.mem⟩
end A156.KG.Chain
end
section
namespace A156.KG.Chain
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
attribute [local irreducible] keygenImage scanImage
def nAt (j i : Nat):=prepN j i + (1 + if j<15 then 0 else 1) + 17
def cAt (j i : Nat):=prepC j i + (130 + if j<15 then 0 else 1) + 23
def due (f : Nat→ Nat) : Nat→ Nat→ Nat
 | 0,_=>0
 | k+1,i=>f i + due f k (i+1)
variable {z : Site} {s t : MachineState} {lf j i : Nat} {xs : List Node} {x : Node}
theorem begin_chain (pc : Here z 5888 s) (ly : Layout z s lf j xs) (idx : index z s=0)
   (cur : acc s=splitNode x) :
   Still z s (st5888 z s) 4 4∧Live z (st5888 z s) lf j xs 0 x:=by
 have r : Still z s (st5888 z s) 4 4:=quiet (run5888 pc)
 have maskEq : mask z (st5888 z s)=s.getReg (argReg z) <<< (28:Nat):=by cases z <;> rfl
 have addr : (BitVec.ofNat 64 j <<< (28:Nat))=fld j 28:=by
   apply BitVec.eq_of_toNat_eq
   rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq,fld,BitVec.toNat_ofNat]
   have h:=ly.jf
   rw [Nat.mod_eq_of_lt (show j<2^64 by omega)]
 rw [ly.arg,addr] at maskEq
 have same : index z (st5888 z s)=index z s:=by cases z <;> rfl
 have valEq : acc (st5888 z s)=acc s:=by cases z <;> rfl
 exact ⟨r,ly.keep r.keep r.mem,⟨same.trans idx,maskEq,by cases z <;> rfl,by cases z <;> rfl⟩,
   by cases z <;> rfl,valEq.trans cur⟩
theorem cycle (live : Live z s lf j xs i x) (hi : i<42) (h : Hash) :
  let q : Query:=choose lf j xs i x
  ∃ t,Travel z h s t [(q,h q)] (nAt j i) (cAt j i) 1 ∧
   Live z t lf j xs (i+1) (project 121 (h q)):=by
 let q : Query:=choose lf j xs i x
 obtain ⟨u,a,post⟩:=prepare live hi
 have one : q.blocks=1:=by unfold q choose;split <;> rfl
 obtain ⟨v,b,loc,ly,atV,reply⟩:=resume post one (live.toLayout.after a) (live.toAt.keep a.keep) h
 obtain ⟨d,next⟩:=advance loc ly atV hi reply
 have w:=((Travel.still a.widen).trans b).trans (.still d)
 exact ⟨_,w,next⟩
end A156.KG.Chain
end
section
namespace A156.KG.Chain
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
attribute [local irreducible] keygenImage scanImage
variable {z : Site} {s t : MachineState} {lf j i : Nat} {xs : List Node} {x : Node}
theorem cycles (live : Live z s lf j xs i x) (k : Nat) (end0 : i+k=42) (h : Hash) :
  let a:=play h (Flow.chain (choose lf j xs) k i x)
  ∃ t,Travel z h s t a.1 (due (nAt j) k i) (due (cAt j) k i) k ∧
   Live z t lf j xs 42 a.2:=by
 induction k generalizing s i x with
 | zero =>
  rw [Nat.add_zero] at end0
  subst i
  exact ⟨s,.still (quiet (Silent.refl _ _ _)),live⟩
 | succ k ih =>
  obtain ⟨u,a,step⟩:=cycle live (by omega) h
  obtain ⟨t,b,out⟩:=ih step (by omega)
  have r:=a.trans b
  rw [Nat.add_comm 1 k] at r
  rw [Flow.chain,play,due,due]
  exact ⟨t,r,out⟩
end A156.KG.Chain
end
section
namespace A156.KG.Chain
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
attribute [local irreducible] keygenImage scanImage
theorem n_fees (j : Nat) : 4+due (nAt j) 42 0=if j<15 then 1600 else 2939:=by
 by_cases hj : j<15
 · have e : nAt j = nAt 0 := by funext i;simp only [nAt,prepN,if_pos hj,if_pos (by decide : 0<15)]
   rw [e,if_pos hj]
   decide +kernel
 · by_cases mid : j<19
   · have e : nAt j = nAt 15 := by funext i;simp only [thirdN,pick,if_pos mid,if_pos (by decide : 15<19),nAt,prepN,if_neg hj,if_neg (by decide : ¬15<15)]
     rw [e,if_neg hj]
     decide +kernel
   · have e : nAt j = nAt 19 := by funext i;simp only [thirdN,pick,if_neg mid,if_neg (by decide : ¬19<19),nAt,prepN,if_neg hj,if_neg (by decide : ¬19<15)]
     rw [e,if_neg hj]
     decide +kernel
theorem c_fees (j : Nat) : 4+due (cAt j) 42 0=if j<15 then 7270 else 8846:=by
 by_cases hj : j<15
 · have e : cAt j = cAt 0 := by funext i;simp only [cAt,prepC,if_pos hj,if_pos (by decide : 0<15)]
   rw [e,if_pos hj]
   decide +kernel
 · by_cases mid : j<19
   · have e : cAt j = cAt 15 := by funext i;simp only [thirdC,pick,if_pos mid,if_pos (by decide : 15<19),cAt,prepC,if_neg hj,if_neg (by decide : ¬15<15)]
     rw [e,if_neg hj]
     decide +kernel
   · have e : cAt j = cAt 19 := by funext i;simp only [thirdC,pick,if_neg mid,if_neg (by decide : ¬19<19),cAt,prepC,if_neg hj,if_neg (by decide : ¬19<15)]
     rw [e,if_neg hj]
     decide +kernel
end A156.KG.Chain
end
section
namespace A156.KG.Chain
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
attribute [local irreducible] keygenImage scanImage
def job (v lf j : Nat) (xs : List Node) :=
 if j<15 then ordinary v lf j else Flow.chain (choose lf j xs) 42 0 (Flow.start v lf j)
theorem choose_eq (v lf j : Nat) (xs : List Node) :
   Flow.chain (choose lf j xs) 42 0 (Flow.start v lf j)=job v lf j xs:=by
 unfold job
 by_cases hj : j < 15
 · have eq : choose lf j xs=fun i x=>circuit 0 3 0 lf j i [x]:=by
     funext i x
     rw [choose,if_pos hj]
     rfl
   rw [eq,if_pos hj]
   rfl
 · rw [if_neg hj]
theorem next_ordinary (xs : List Node) (len : xs.length=15) (k : Nat) :
    nextRow xs k=xs.getD (k+1) 0:=by
 unfold nextRow
 split
 · subst k
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]
   rfl
 · rfl
theorem job_middle (v lf j : Nat) (xs : List Node) (len : xs.length=15)
    (hj : 15 ≤ j) (mid : j<19) : job v lf j xs=absorb v lf xs j:=by
 have p : choose lf j xs=fun i x =>
       let k:=2*((41-i)%8)
       circuit 1 3 0 lf j i [x,xs.getD k 0,xs.getD (k+1) 0]:=by
   funext i x
   rw [choose,if_neg (by omega : ¬ j<15),pick,if_pos mid,next_ordinary xs len]
   rfl
 rw [job,if_neg (by omega : ¬ j<15),p]
 rfl
theorem append_first (xs ms : List Node) (len : xs.length=15) (k : Nat) (h : k<15) :
    (xs++ms).getD k 0=xs.getD k 0:=by
 rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_left (by omega)]
theorem append_rest (xs ms : List Node) (len : xs.length=15) (k : Nat) :
    (xs++ms).getD (15+k) 0=ms.getD k 0:=by
 rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),
   len,Nat.add_sub_cancel_left]
theorem job_last (v lf j : Nat) (xs ms : List Node) (len : xs.length=15)
    (hj : 19 ≤ j) : job v lf j (xs++ms)=topEnd v lf xs ms j:=by
 have p : choose lf j (xs++ms)=fun i x =>
       let z:=topPair xs ms i
       circuit 1 3 0 lf j i [x,z.1,z.2]:=by
   funext i x
   simp only [choose,if_neg (by omega : ¬j<15),pick,if_neg (by omega : ¬j<19),topPair]
   by_cases last : 41-i<2
   · simp only [if_pos last,nextRow,if_neg (by omega : 15+2*(41-i) ≠ 14)]
     rw [append_rest xs ms len,Nat.add_assoc,append_rest xs ms len]
     rfl
   · simp only [if_neg last]
     let k:=2*((41-i-2)%8)
     have b : k≤14:=by unfold k;omega
     have e : nextRow (xs++ms) k=xs.getD (k+1) 0:=by
       rw [← next_ordinary xs len,nextRow,nextRow]
       split
       · rfl
       · exact append_first xs ms len _ (by omega)
     rw [e,append_first xs ms len k (by omega)]
     rfl
 rw [job,if_neg (by omega : ¬j<15),p]
 rfl
variable {z : Site} {s : MachineState} {lf j v : Nat} {xs : List Node}
theorem chain_walk (pc : Here z 5888 s) (ly : Layout z s lf j xs) (idx : index z s=0)
  (cur : acc s=splitNode (Flow.start v lf j)) (h : Hash) :
  let a:=play h (job v lf j xs)
  ∃ t,Travel z h s t a.1 (if j<15 then 1600 else 2939) (if j<15 then 7270 else 8846) 42 ∧
   Here z 5376 t∧acc t=splitNode a.2:=by
 obtain ⟨r,live⟩:=begin_chain pc ly idx cur
 obtain ⟨t,run,final⟩:=cycles live 42 rfl h
 have w:=(Travel.still r).trans run
 have val:=final.current
 have endpc : Here z 5376 t:=final.pc
 rw [n_fees,c_fees,choose_eq] at w
 rw [choose_eq] at val
 exact ⟨t,w,endpc,val⟩
end A156.KG.Chain
end
section
namespace A156.KG.Leaf
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.KG.Chain
attribute [local irreducible] keygenImage scanImage
variable {z : Site} {s : MachineState} {d : Word} {v x i lf j : Nat} {xs : List Node}
theorem with_phase (ctx : Context z s d v x) (hi : i ≤ 8)
  (pc : Here z (outerPc i) s) (idx : index z s=BitVec.ofNat 64 i)
  (a : num (acc s)=suffix v x i) :
  ∃ t n,n ≤ 375*i∧Silent z (polyRegs z) s t n (n+3*i) ∧
   Here z 5888 t∧index z t=0∧num (acc t)=Flow.poly x 9 v:=by
 induction i generalizing s with
 | zero =>
  rw [suffix,Nat.pow_zero,Nat.div_one,Nat.sub_zero] at a
  exact ⟨s,0,by decide,Silent.refl _ _ _,pc,idx,a⟩
 | succ i ih =>
  obtain ⟨u,n,lim,run,go,k,h⟩:=poly_tick ctx pc idx hi a
  obtain ⟨t,m,cap,q,loc,last,ans⟩:=ih (ctx.pass run) (by omega) go k h
  exact ⟨t,n+m,by omega,(run.trans q).cost (by omega),loc,last,ans⟩
theorem clob_included (z : Site) : ∀ r ∈ polyRegs z,r ∈ touched z:=by
 intro r
 cases z <;> cases r <;> decide
theorem powered (pc : Here z 5496 s) (ly : Layout z s lf j xs) (idx : index z s=8)
   (ctx : Context z s d v (22*(lf%4)+j+1)) (a : num (acc s)=digit s d 8) (h : Hash) :
   let w:=play h (job v lf j xs)
   ∃ t n,n+24 ≤ 3024∧Travel z h s t w.1 (n+if j<15 then 1600 else 2939)
     (n+24+if j<15 then 7270 else 8846) 42 ∧
     Here z 5376 t∧acc t=splitNode w.2:=by
 have g : num (acc s)=suffix v (22*(lf%4)+j+1) 8:=by
   rw [a,ctx.digits 8 (by decide),limbOf,suffix,show 9-8=0+1 by decide,
     Flow.poly,Flow.poly,Nat.mul_zero,Nat.add_zero,Nat.mod_mod]
 obtain ⟨u,n,lim,r,go,zero,res⟩:=with_phase ctx (by decide : 8≤8) pc idx g
 have p : Still z s u n (n+24):=quiet (r.widen (clob_included z))
 have cur:=split_eq _ _ (res.trans (start_eq v lf j).symm)
 obtain ⟨t,w,loc,val⟩:=chain_walk go (ly.keep p.keep p.mem) zero cur h
 exact ⟨t,n,by omega,(Travel.still p).trans w,loc,val⟩
end A156.KG.Leaf
end
section
namespace A156.KG.Leaf
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.KG.Chain
attribute [local irreducible] keygenImage scanImage
def countReg : Site→ Reg | .key => .x21 | .scan => .x14
def dirty (z : Site) : List Reg:=[countReg z,argReg z,index0Reg z] ++ touched z
def outer (z : Site) (x : Word):=clear z 136 144 x∧clear z 360 1048 x
def Kept (z : Site) (s t : MachineState) :=
 ∀ x,outer z x→ t.getMem x=s.getMem x
def highSlot (z : Site) (s : MachineState) : Triple :=
 ⟨s.getMem (stack z + 120),s.getMem (stack z + 112),s.getMem (stack z + 104)⟩
structure Stock (z : Site) (s : MachineState) (lf v : Nat) : Prop where
 ptr : s.getReg .x2=stack z
 rows : s.getReg z.baseReg=rowBank z
 pitch : s.getReg z.pitchReg=24
 limit : s.getReg (maxReg z)=14
 recip : s.getReg (magicReg z)=magic
 divisor : s.getReg (divReg z)=150
 delta : s.getReg (incrReg z)=8589934592
 kind : s.getReg .x28=12289
 const : Constants z s
 dst : s.getReg z.coeffReg=bank z
 lfBound : lf < 412
 leaf : s.getReg .x6=fld lf 16
 start : s.getMem (stack z+128)=BitVec.ofNat 64 (22*(lf%4))
 high : num (highSlot z s)=limbOf v 8
 digits : ∀ k < 9,digit s (bank z) k=limbOf v k
def enterPc (z : Site) (j : Nat) : Word :=
 if j=22 then z.addr 4980 else point z 5416
structure Cursor (z : Site) (s : MachineState) (j : Nat) : Prop where
 pc : s.pc=enterPc z j
 j0 : s.getReg (argReg z)=BitVec.ofNat 64 j
 count : s.getReg (countReg z)=BitVec.ofNat 64 j
def row (z : Site) (s : MachineState) (i : Nat):=loadAt s (elem z i)
def Earlier (z : Site) (j : Nat) (s t : MachineState) := ∀ k < j,row z t k=row z s k
variable {z : Site} {s t u : MachineState} {lf v j k : Nat}
theorem bank_ok (z : Site) (j : Nat) (h : j < 27) :
  outer z (slot (bank z) j)∧accessValid (slot (bank z) j) 8=true:=by
 have q : ∀ k : Fin 27,outer z (slot (bank z) k)∧accessValid (slot (bank z) k) 8=true:=by
  unfold outer clear
  cases z <;> decide +kernel
 exact q ⟨j,h⟩
theorem stack_ok (z : Site) (j : Nat) (h : j < 136) :
  outer z (stack z + BitVec.ofNat 64 j):=by
 have r : (stack z).toNat ≤ 16775760:=by cases z <;> decide
 unfold outer clear
 simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
 omega
theorem row_num (z : Site) (j k : Nat) (hj : j<22) (hk : k≤16) :
  (elem z j + BitVec.ofNat 64 k).toNat=(stack z).toNat + 360 + 24*j + k:=by
 have r : (stack z).toNat ≤ 16775760:=by cases z <;> decide
 simp only [elem,rowBank,BitVec.toNat_add,BitVec.toNat_ofNat,show (360:Word).toNat=360 by rfl]
 omega
theorem dirty_included (z : Site) : ∀ r ∈ touched z,r ∈ dirty z :=
 fun _ h=>List.mem_append_right _ h
theorem Kept.trans (a : Kept z s t) (b : Kept z t u) : Kept z s u :=
 fun x hx=>(b x hx).trans (a x hx)
theorem Stock.keep (h : Stock z s lf v) (r : RegsPreserved (dirty z) s t)
   (m : Kept z s t) : Stock z t lf v:=by
 have eq : highSlot z t=highSlot z s:=by
   rw [highSlot,highSlot]
   congr 1
   · exact m _ (stack_ok z 120 (by decide))
   · exact m _ (stack_ok z 112 (by decide))
   · exact m _ (stack_ok z 104 (by decide))
 refine ⟨(r _ (by cases z <;> decide)).trans h.ptr,(r _ (by cases z <;> decide)).trans h.rows,
   (r _ (by cases z <;> decide)).trans h.pitch,(r _ (by cases z <;> decide)).trans h.limit,
   (r _ (by cases z <;> decide)).trans h.recip,(r _ (by cases z <;> decide)).trans h.divisor,
   (r _ (by cases z <;> decide)).trans h.delta,(r _ (by cases z <;> decide)).trans h.kind,
   ⟨(r _ (by cases z <;> decide)).trans h.const.unit,?_,
     (r _ (by cases z <;> decide)).trans h.const.modulus⟩,
   (r _ (by cases z <;> decide)).trans h.dst,h.lfBound,
   (r _ (by cases z <;> decide)).trans h.leaf,
   (m _ (stack_ok z 128 (by decide))).trans h.start,(congrArg num eq).trans h.high,?_⟩
 · rw [H,r _ (by cases z <;> decide)]
   exact h.const.high0
 · intro i hi
   rw [digit,m _ (bank_ok z (3*i) (by omega)).1,m _ (bank_ok z (3*i+1) (by omega)).1,
     m _ (bank_ok z (3*i+2) (by omega)).1]
   exact h.digits i hi
end A156.KG.Leaf
end
section
namespace A156.KG.Leaf
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.KG.Chain
attribute [local irreducible] keygenImage scanImage
shrincs_block key5416:=fixedEval .key 5416 11
shrincs_block scn5416:=fixedEval .scan 5416 11
def res5416 : Site→ Result
 | .key=>key5416.res
 | .scan=>scn5416.res
def st5416 (z : Site) (s : MachineState):=(res5416 z).toState s
theorem block5416 (z : Site) :
   Verified z 5416 11 (res5416 z) (dirty z) 136 144:=by
 cases z
 · exact ⟨key5416,by decide,by decide,by decide,rfl,rfl,rfl⟩
 · exact ⟨scn5416,by decide,by decide,by decide,rfl,rfl,rfl⟩
theorem run5416 {z : Site} {s : MachineState} (pc : Here z 5416 s) (ptr : s.getReg .x2=stack z) :
    Chain.Segment z (dirty z) 136 144 s (st5416 z s) 11 11:=by
  have q:=(block5416 z).run pc ptr (by cases z <;> trivial)
  have e : (res5416 z).steps=11∧(res5416 z).cycles=11:=by
    cases z <;> exact ⟨rfl,rfl⟩
  exact q.1.adjust e.1 e.2
shrincs_block key5396:=fixedEval .key 5396 5
shrincs_block scn5396:=fixedEval .scan 5396 5
def res5396 : Site→ Result
 | .key=>key5396.res
 | .scan=>scn5396.res
def st5396 (z : Site) (s : MachineState):=(res5396 z).toState s
theorem block5396 (z : Site) :
   Verified z 5396 5 (res5396 z) (dirty z) 136 144:=by
 cases z
 · exact ⟨key5396,by decide,by decide,by decide,rfl,rfl,rfl⟩
 · exact ⟨scn5396,by decide,by decide,by decide,rfl,rfl,rfl⟩
theorem run5396 {z : Site} {s : MachineState} (pc : Here z 5396 s) (ptr : s.getReg .x2=stack z) :
    Chain.Segment z (dirty z) 136 144 s (st5396 z s) 5 5:=by
  have q:=(block5396 z).run pc ptr (by cases z <;> trivial)
  have e : (res5396 z).steps=5∧(res5396 z).cycles=5:=by
    cases z <;> exact ⟨rfl,rfl⟩
  exact q.1.adjust e.1 e.2
shrincs_block key5376:=evaluate .key 5376 5
shrincs_block scn5376:=evaluate .scan 5376 5
def res5376 : Site→ Result
 | .key=>key5376.res
 | .scan=>scn5376.res
def st5376 (z : Site) (s : MachineState):=(res5376 z).toState s
theorem run5376 {z : Site} {s : MachineState} (pc : Here z 5376 s)
    (ok : (res5376 z).obligs s) :
    Steps z.image s 5 8 (st5376 z s)∧RegsPreserved (dirty z) s (st5376 z s):=by
  have eq : evaluate z 5376 5=some (res5376 z):=by
    cases z
    · exact key5376
    · exact scn5376
  exact ⟨(run_at eq (by cases z <;> decide) (by cases z <;> decide) (by cases z <;> decide)
    s pc ok).of_eq (by cases z <;> rfl) (by cases z <;> rfl),
    SymState.regsPreserved (st:=(res5376 z).st) (by cases z <;> rfl) s _⟩
end A156.KG.Leaf
end
section
namespace A156.KG.Leaf
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.KG.Chain
attribute [local irreducible] keygenImage scanImage
variable {z : Site} {s t u : MachineState} {lf v j k : Nat}
def row_region (z : Site) (x : Word) :=
 (stack z).toNat + 360 ≤ x.toNat∧x.toNat < (stack z).toNat + 888
theorem row_inside (z : Site) (i : Nat) (hi : i < 22) :
  row_region z (elem z i)∧row_region z (elem z i+8#64)∧row_region z (elem z i+16#64):=by
 have h:=row_num z i 0 hi (by decide)
 rw [show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero] at h
 have h1 : (elem z i+8#64).toNat=(stack z).toNat + 360 + 24*i + 8 :=
  row_num z i 8 hi (by decide)
 have h2 : (elem z i+16#64).toNat=(stack z).toNat + 360 + 24*i + 16 :=
  row_num z i 16 hi (by decide)
 unfold row_region
 omega
theorem row_same (hj : j≤22) (m : ∀ x,row_region z x→ t.getMem x=s.getMem x) :
  Earlier z j s t:=by
 intro i hi
 obtain ⟨e0,e1,e2⟩:=row_inside z i (by omega)
 rw [row,row,loadAt,m _ e0,m _ e1,m _ e2]
 rfl
theorem rows_init (m : Preserves z 136 144 s t) : Earlier z 22 s t :=
 row_same (by decide) (fun x hx=>m x (.inr (by unfold row_region at hx;omega)))
theorem rows_eval (m : Preserves z 888 1048 s t) : Earlier z 22 s t :=
 row_same (by decide) (fun x hx=>m x (.inl hx.2))
theorem later_keep (m : Preserves z 888 1048 s t) : Kept z s t:=by
 intro x hx
 apply m
 have a:=hx.2
 unfold clear at a ⊢
 omega
theorem Earlier.rows {j : Nat} (e : Earlier z 22 s t) {xs : List Node} (h : Rows z s xs j) :
    Rows z t xs j :=
  ⟨h.1,fun i hi=>(e i (by unfold priorCount at hi;split at hi <;> omega)).trans (h.2 i hi)⟩
def atStep (z : Site) (s : MachineState) (j : Nat) :=
 s.getMem (stack z + 136)=BitVec.ofNat 64 (j+1)
theorem atStep.keep (a : atStep z s j) (m : Preserves z 888 1048 s t) : atStep z t j:=by
 have bound : clear z 888 1048 (stack z+136):=by unfold clear; cases z <;> decide
 exact (m _ bound).trans a
def addWord (x y : Word):=(wordResult .add (x.truncate 32) (y.truncate 32)).signExtend 64
theorem mul_arg (lf j : Nat) (hj : j<22) :
  (addWord (BitVec.ofNat 64 (22*(lf%4))) (BitVec.ofNat 64 (j+1))).toNat =
   22*(lf%4)+j+1:=by
 have h : ∀ a : Fin 4,∀ b : Fin 22,
  (addWord (BitVec.ofNat 64 (22*a.val)) (BitVec.ofNat 64 (b.val+1))).toNat =
   22*a.val+b.val+1:=by decide +kernel
 exact h ⟨lf%4,Nat.mod_lt _ (by decide)⟩ ⟨j,hj⟩
theorem ordinary_index (j : Nat) (hj : j<15) :
  ((BitVec.ofNat 64 j &&& 15) <<< (28:Nat))=fld j 28:=by
 have h : ∀ a : Fin 15,((BitVec.ofNat 64 a.val &&& 15) <<< (28:Nat))=fld a.val 28:=by
  decide +kernel
 exact h ⟨j,hj⟩
end A156.KG.Leaf
end
section
namespace A156.KG.Leaf
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.KG.Chain
attribute [local irreducible] keygenImage scanImage
variable {z : Site} {s : MachineState} {lf v j : Nat} {xs : List Node}
structure Source (z : Site) (s : MachineState) (lf j v : Nat) (xs : List Node) : Prop where
 pc : Here z 5496 s
 ly : Layout z s lf j xs
 index : Poly.index z s=8
 ctx : Context z s (bank z) v (22*(lf%4)+j+1)
 first : num (acc s)=digit s (bank z) 8
 saved : atStep z s j
 count : s.getReg (countReg z)=BitVec.ofNat 64 j
theorem setup (base : Stock z s lf v) (pos : Cursor z s j) (hj : j<22)
   (ids : 15≤j→ Rows z s xs j) :
   let t:=st5416 z s
   Chain.Segment z (dirty z) 136 144 s t 11 11∧Source z t lf j v xs:=by
 let t:=st5416 z s
 have pc:=pos.pc
 rw [enterPc,if_neg (by omega : j ≠ 22)] at pc
 have r:=run5416 (show Here z 5416 s from pc) base.ptr
 have st : Stock z t lf v:=base.keep r.keep (fun x h=>r.mem x h.1)
 have count : t.getReg (countReg z)=BitVec.ofNat 64 j :=
   (show t.getReg (countReg z)=s.getReg (countReg z) by cases z <;> rfl).trans pos.count
 have arg : t.getReg (argReg z)=BitVec.ofNat 64 j :=
   (show t.getReg (argReg z)=s.getReg (argReg z) by cases z <;> rfl).trans pos.j0
 have ix : t.getReg (index0Reg z)=(s.getReg (countReg z) &&& 15) <<< (28:Nat):=by
   cases z <;> rfl
 have sp : t.getMem (stack z + 136)=s.getReg (argReg z) + 1:=by cases z <;> rfl
 have ma : mulArg t=addWord (s.getMem (stack z + 128)) (s.getReg (argReg z)+1):=by
   cases z <;> rfl
 have save0 : s.getReg (argReg z)+1=BitVec.ofNat 64 (j+1):=by
   rw [pos.j0,BitVec.ofNat_add]
   rfl
 rw [save0] at sp ma
 rw [base.start] at ma
 rw [pos.count] at ix
 have c0 : acc t=highSlot z s:=by cases z <;> rfl
 refine ⟨r,by cases z <;> rfl,⟨st.ptr,st.rows,st.pitch,hj,st.lfBound,arg,
   fun h=>ix.trans (ordinary_index j h),st.leaf,st.limit,st.recip,st.divisor,st.delta,st.kind,
   fun h=>(rows_init r.mem).rows (ids h)⟩,by cases z <;> rfl,⟨st.const,st.dst,st.pitch,
   ?_,by omega,fun i hi=>(bank_ok z i hi).2,st.digits⟩,?_,sp,count⟩
 · rw [ma,mul_arg lf j hj]
 · rw [c0,base.high,st.digits 8 (by decide)]
structure AtStore (z : Site) (s : MachineState) (lf j v : Nat) (x : Node) : Prop where
 base : Stock z s lf v
 pc : Here z 5376 s
 arg : s.getReg (argReg z)=BitVec.ofNat 64 j
 count : s.getReg (countReg z)=BitVec.ofNat 64 j
 saved : atStep z s j
 current : acc s=splitNode x
theorem to_store (base : Stock z s lf v) (pos : Cursor z s j) (hj : j<22)
   (ids : 15≤j→ Rows z s xs j) (h : Hash) :
   let a:=play h (job v lf j xs)
   ∃ t n c,Walk z.image h s t a.1 n c 42∧c ≤ 11+3024+(if j<15 then 7270 else 8846) ∧
     RegsPreserved (dirty z) s t∧Kept z s t∧Earlier z 22 s t∧AtStore z t lf j v a.2:=by
 obtain ⟨r,u⟩:=setup base pos hj ids
 obtain ⟨t,n,lim,a,go,val⟩:=powered u.pc u.ly u.index u.ctx u.first h
 have keep:=r.keep.trans (c:=dirty z) a.keep (fun _ hh=>hh) (dirty_included z)
 have mem : Kept z s t:=Kept.trans (fun x hx=>r.mem x hx.1) (later_keep a.mem)
 have every : Earlier z 22 s t :=
   fun i hi=>((rows_eval a.mem) i hi).trans ((rows_init r.mem) i hi)
 have stored : AtStore z t lf j v _ :=
   ⟨base.keep keep mem,go,(a.keep _ (by cases z <;> decide)).trans u.ly.arg,
     (a.keep _ (by cases z <;> decide)).trans u.count,u.saved.keep a.mem,val⟩
 refine ⟨t,_,_,(Walk.ordinary r.run).trans a.run,?_,keep,mem,every,stored⟩
 omega
end A156.KG.Leaf
end
section
namespace A156.KG.Leaf
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.KG.Chain
attribute [local irreducible] keygenImage scanImage
def Put (addr : Word) (w : Triple) (s t : MachineState) :=
 ∀ a,t.getMem a=if a=addr+16#64 then w.z
  else if a=addr+8#64 then w.y else if a=addr then w.x else s.getMem a
variable {z : Site} {s t : MachineState} {lf v j : Nat} {x : Node} {a : Word} {w : Triple}
theorem Put.read (p : Put a w s t) : loadAt t a=w:=by
 have e0 : a ≠ a+8#64:=by
  intro e
  exact (by decide : (0#64) ≠ 8#64) ((BitVec.add_right_inj a).mp ((BitVec.add_zero _).trans e))
 have e1 : a ≠ a+16#64:=by
  intro e
  exact (by decide : (0#64) ≠ 16#64) ((BitVec.add_right_inj a).mp ((BitVec.add_zero _).trans e))
 have e2 : a+8#64 ≠ a+16#64:=by
  intro e
  exact (by decide : (8#64) ≠ 16#64) ((BitVec.add_right_inj a).mp e)
 rw [loadAt,p,p (a+8#64),p (a+16#64),if_neg e1,if_neg e0,if_pos rfl,if_neg e2,
  if_pos rfl,if_pos rfl]
theorem Put.outside (p : Put a w s t) {b : Word}
    (h : b ≠ a) (h1 : b ≠ a+8#64) (h2 : b ≠ a+16#64) : t.getMem b=s.getMem b:=by
  rw [p,if_neg h2,if_neg h1,if_neg h]
theorem Put.after (p : Put (elem z j) w s t) (hi : j<22) {b : Word}
    (h : clear z 360 888 b) : t.getMem b=s.getMem b:=by
  obtain ⟨h0,h1,h2⟩:=row_inside z j hi
  apply p.outside
  all_goals
    intro eq
    rw [eq] at h
    unfold clear at h
    unfold row_region at h0 h1 h2
    omega
theorem Put.before (p : Put (elem z j) w s t) (hi : j<22) : Earlier z j s t:=by
 intro i lt
 have keep (k : Nat) (hk : k≤16) : t.getMem (elem z i + BitVec.ofNat 64 k) =
   s.getMem (elem z i + BitVec.ofNat 64 k):=by
  have ne (l : Nat) (hl : l≤16) :
    elem z i + BitVec.ofNat 64 k ≠ elem z j + BitVec.ofNat 64 l:=by
   intro same
   have e:=congrArg BitVec.toNat same
   rw [row_num _ _ _ (by omega) hk,row_num _ _ _ hi hl] at e
   omega
  have h:=ne 0 (by decide)
  rw [show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero] at h
  exact p.outside h (ne 8 (by decide)) (ne 16 (by decide))
 have h:=keep 0 (by decide)
 rw [show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero] at h
 rw [row,row,loadAt,loadAt,h]
 exact congrArg₂ (fun a b=>Triple.mk _ a b) (keep 8 (by decide)) (keep 16 (by decide))
theorem writable (z : Site) (j : Nat) (hj : j<22) : Readable (elem z j):=by
 have h : ∀ i : Fin 22,Readable (elem z i.val):=by unfold Readable; cases z <;> decide +kernel
 exact h ⟨j,hj⟩
theorem write (q : AtStore z s lf j v x) (hj : j<22) :
   let t:=st5376 z s
   Steps z.image s 5 8 t∧RegsPreserved (dirty z) s t ∧
     Put (elem z j) (splitNode x) s t∧Here z 5396 t ∧
     t.getReg (countReg z)=BitVec.ofNat 64 j∧atStep z t j:=by
 let t:=st5376 z s
 have addr : rowAddr z s (argReg z)=elem z j:=by
   rw [rowAddr,q.base.rows,q.arg,q.base.pitch,elem,show (24:Word)=BitVec.ofNat 64 24 by rfl,
     ← BitVec.ofNat_mul,Nat.mul_comm j 24]
 have ok : Readable (rowAddr z s (argReg z)):=by rw [addr];exact writable z j hj
 have sat : (res5376 z).obligs s:=by cases z <;> exact ok
 have p : Put (rowAddr z s (argReg z)) (acc s) s t:=by
   intro a
   have e : rowAddr z s (argReg z) + 0#64=rowAddr z s (argReg z):=BitVec.add_zero _
   have g : t.getMem a =
     if a=rowAddr z s (argReg z) + 16#64 then (acc s).z
     else if a=rowAddr z s (argReg z) + 8#64 then (acc s).y
     else if a=rowAddr z s (argReg z) + 0#64 then (acc s).x
     else s.getMem a:=by cases z <;> rfl
   rw [e] at g
   exact g
 rw [addr,q.current] at p
 have h : clear z 360 888 (stack z+136):=by unfold clear;cases z <;> decide
 have c : t.getReg (countReg z)=s.getReg (countReg z):=by cases z <;> rfl
 obtain ⟨r,a⟩:=run5376 q.pc sat
 exact ⟨r,a,p,by cases z <;> rfl,c.trans q.count,(p.after hj h).trans q.saved⟩
end A156.KG.Leaf
end
section
namespace A156.KG.Leaf
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.KG.Chain
attribute [local irreducible] keygenImage scanImage
variable {z : Site} {s t u : MachineState} {lf v j n m c d b k : Nat} {x : Node}
    {xs : List Node} {h : Hash} {a a' : Log}
theorem increment (pc : Here z 5396 s) (hj : j<22) (ptr : s.getReg .x2=stack z)
   (count : s.getReg (countReg z)=BitVec.ofNat 64 j) (saved : atStep z s j) :
   Chain.Segment z (dirty z) 136 144 s (st5396 z s) 5 5∧Cursor z (st5396 z s) (j+1):=by
 let t:=st5396 z s
 have r:=run5396 pc ptr
 have inc : t.getReg (countReg z)=s.getReg (countReg z)+1:=by cases z <;> rfl
 have mem : t.getReg (argReg z)=s.getMem (stack z+136):=by cases z <;> rfl
 have go : t.pc=if s.getMem (stack z+136) == 22 then z.addr 4980 else point z 5416:=by
   cases z <;> rfl
 have test : ∀ i : Fin 22,((BitVec.ofNat 64 (i.val+1) == 22)=true ↔ i.val+1=22) :=
   by decide +kernel
 unfold atStep at saved
 rw [count,show (1:Word)=BitVec.ofNat 64 1 by rfl,← BitVec.ofNat_add] at inc
 rw [saved] at go mem
 refine ⟨r,?_,mem,inc⟩
 change t.pc=enterPc z (j+1)
 rw [go,enterPc]
 by_cases he : j+1=22
 · rw [if_pos he,if_pos ((test ⟨j,hj⟩).mpr he)]
 · rw [if_neg he,if_neg (mt (test ⟨j,hj⟩).mp he)]
structure Piece (z : Site) (h : Hash) (s t : MachineState) (a : Log) (n c b : Nat) : Prop where
 run : Walk z.image h s t a n c b
 keep : RegsPreserved (dirty z) s t
 mem : Kept z s t
theorem Piece.trans (p : Piece z h s t a n c b) (q : Piece z h t u a' m d k) :
  Piece z h s u (a++a') (n+m) (c+d) (b+k) :=
 ⟨p.run.trans q.run,fun r hr=>(q.keep r hr).trans (p.keep r hr),p.mem.trans q.mem⟩
theorem Piece.refl (z : Site) (h : Hash) (s : MachineState) : Piece z h s s [] 0 0 0 :=
 ⟨.ordinary (.refl _),.refl _ _,fun _ _=>rfl⟩
theorem store (q : AtStore z s lf j v x) (hj : j<22) (h : Hash) :
  ∃ t,Piece z h s t [] 10 13 0∧Cursor z t (j+1)∧Earlier z j s t ∧
   row z t j=splitNode x:=by
 obtain ⟨r,keep,put,pc,c,saved⟩:=write q hj
 have ptr:=(keep .x2 (by cases z <;> decide)).trans q.base.ptr
 obtain ⟨a,b⟩:=increment pc hj ptr c saved
 have mem : Kept z s (st5376 z s):=by
  intro x hx
  apply put.after hj
  have m:=hx.2
  unfold clear at m ⊢
  omega
 have out:=rows_init a.mem
 refine ⟨_,⟨.ordinary (r.trans a.run),fun k hk=>(a.keep k hk).trans (keep k hk),
   mem.trans (fun k hk=>a.mem k hk.1)⟩,b,?_,(out j hj).trans put.read⟩
 exact fun i hi=>(out i (by omega)).trans (put.before hj i hi)
def rate (j : Nat):=if j<15 then 10318 else 11894
theorem iterate (base : Stock z s lf v) (pos : Cursor z s j) (hj : j<22)
   (ids : 15≤j→ Rows z s xs j) (h : Hash) :
   let a:=play h (job v lf j xs)
   ∃ t n c,Piece z h s t a.1 n c 42∧c ≤ rate j∧Cursor z t (j+1)∧Earlier z j s t ∧
     row z t j=splitNode a.2:=by
 obtain ⟨u,n,c,w,lim,regs,mem,earlier,cur⟩:=to_store base pos hj ids h
 obtain ⟨t,d,k,same,val⟩:=store cur hj h
 have r:=Piece.trans (Piece.mk w regs mem) d
 rw [List.append_nil] at r
 refine ⟨t,n+10,c+13,r,?_,k,fun i hi=>(same i hi).trans (earlier i (by omega)),val⟩
 unfold rate
 by_cases ih : j<15
 · rw [if_pos ih] at lim ⊢; omega
 · rw [if_neg ih] at lim ⊢; omega
end A156.KG.Leaf
end
section
namespace A156.KG.Leaf
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.KG.Chain
attribute [local irreducible] keygenImage scanImage
def Range (z : Site) (t : MachineState) (i n : Nat) (ys : List Node) :=
 ys.length=n ∧ ∀ k < n,row z t (i+k)=splitNode (ys.getD k 0)
def Phase (z : Site) (s : MachineState) (i n : Nat) (xs : List Node) :=
 i+n ≤ 15∨(15 ≤ i∧∀ j, i ≤ j→ j < i+n→ priorCount j ≤ i ∧ Rows z s xs j)
variable {z : Site} {s t u : MachineState} {lf v i k n : Nat} {x : Node} {xs ys : List Node}
theorem Phase.ready (m : Phase z s i (n+1) xs) (h : 15 ≤ i) : Rows z s xs i:=by
 rcases m with bad|ok
 · omega
 · exact (ok.2 i (by omega) (by omega)).2
theorem Phase.next (m : Phase z s i (n+1) xs) (e : Earlier z i s t) :
   Phase z t (i+1) n xs:=by
 rcases m with low|⟨high,a⟩
 · exact Or.inl (by omega)
 refine .inr ⟨by omega,?_⟩
 intro j left right
 obtain ⟨b,c⟩:=a j (by omega) (by omega)
 exact ⟨by omega,c.1,fun k hk=>(e k (by omega)).trans (c.2 k hk)⟩
theorem Range.add (tail : Range z t (i+1) n ys) (e : Earlier z (i+1) u t)
  (first : row z u i=splitNode x) : Range z t i (n+1) (x::ys):=by
 refine ⟨by rw [List.length_cons,tail.1],?_⟩
 intro k h
 cases k with
 | zero=>exact (e i (by omega)).trans first
 | succ k =>
  rw [show i+(k+1)=i+1+k by omega]
  exact tail.2 k (by omega)
theorem series_cons (h : Hash) (f : Nat→ Job Node) (i n : Nat) :
  play h (series f (n+1) i) =
   let one:=play h (f i)
   let tail:=play h (series f n (i+1))
   (one.1++tail.1,one.2::tail.2):=by
 rw [series,play_link]
 simp only [play_link,play,List.append_nil]
theorem run_series (f : Nat→ Job Node) (h : Hash) (base : Stock z s lf v) (pos : Cursor z s i)
   (cap : i+n ≤ 22) (mode : Phase z s i n xs)
   (spec : ∀ j,i ≤ j→ j < i+n→ job v lf j xs=f j) :
   let a:=play h (series f n i)
   ∃ t steps c,Piece z h s t a.1 steps c (42*n)∧c ≤ due rate n i ∧
     Cursor z t (i+n)∧Earlier z i s t∧Range z t i n a.2:=by
 induction n generalizing s i with
 | zero =>
   exact ⟨s,0,0,Piece.refl _ _ _,by rw [due],pos,fun _ _ => rfl,
     ⟨rfl,fun _ h=>(Nat.not_lt_zero _ h).elim⟩⟩
 | succ n ih =>
   obtain ⟨u,a,b,p,lim,cur,e,res⟩:=iterate base pos (by omega) mode.ready h
   have eq:=spec i (by omega) (by omega)
   rw [eq] at p res
   obtain ⟨t,d,g,q,l,go,e',tail⟩ := ih (base.keep p.keep p.mem) cur (by omega)
     (mode.next e) (fun j hj hj' => spec j (by omega) (by omega))
   have r:=p.trans q
   rw [Nat.add_comm 42,← Nat.mul_succ] at r
   rw [show i+1+n=i+(n+1) by omega] at go
   rw [series_cons,due]
   exact ⟨t,a+d,b+g,r,by omega,go,
     fun k hk => (e' k (by omega)).trans (e k hk),tail.add e' res⟩
end A156.KG.Leaf
end
section
namespace A156.KG.Leaf
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.KG.Chain
attribute [local irreducible] keygenImage scanImage
attribute [local irreducible] Flow.series Flow.ordinary Flow.absorb
def grouped (v lf : Nat) (xs : List Node) : Job (List Node) :=
 link (series (absorb v lf xs) 4 15) fun ms=>series (topEnd v lf xs ms) 3 19
def body (v lf : Nat) : Job (List Node) :=
 link (series (ordinary v lf) 15 0) (grouped v lf)
theorem finish_eq (v lf : Nat) (h : Hash) :
  play h (topLeaf v lf) =
   let a:=play h (body v lf)
   let q : Query:=request 12 lf 0 0 a.2
   (a.1++([(q,h q)] : Log),project 120 (h q)):=by
 conv_rhs=>rw [body,play_link]
 simp only [topLeaf,grouped,play_link,play,request,List.append_assoc]
 rw [play_link]
variable {z : Site} {s : MachineState} {lf v : Nat} {xs : List Node}
theorem ordinary_pass (base : Stock z s lf v) (start : Cursor z s 0) (h : Hash) :
  let a:=play h (series (ordinary v lf) 15 0)
  ∃ t n c,Piece z h s t a.1 n c (42*15)∧c ≤ due rate 15 0 ∧
   Cursor z t 15∧Rows z t a.2 15:=by
 obtain ⟨u,n,c,p,lim,go,_,front⟩:=run_series (ordinary v lf) h base start
  (show 0+15 ≤ 22 by decide) (show Phase z s 0 15 [] from .inl (by decide))
  (fun j _ hj=>by rw [job,if_pos (show j<15 from hj)])
 rw [Nat.zero_add] at go
 refine ⟨u,n,c,p,lim,go,front.1,?_⟩
 intro k hk
 have e:=front.2 k hk
 rw [Nat.zero_add] at e
 exact e
theorem mid_phase (r : Rows z s xs 15) : Phase z s 15 4 xs:=by
 refine .inr ⟨le_rfl,?_⟩
 intro j a b
 have l : priorCount j=15:=if_pos b
 unfold Rows
 rw [l]
 exact ⟨le_rfl,r⟩
theorem last_phase {t : MachineState} {ms : List Node}
    (r : Rows z s xs 15) (e : Earlier z 15 s t) (m : Range z t 15 4 ms) :
    Phase z t 19 3 (xs++ms):=by
 have l : xs.length=15:=r.1
 refine .inr ⟨by decide,?_⟩
 intro j a b
 have len : priorCount j=19:=if_neg (by omega)
 unfold Rows
 rw [len]
 refine ⟨le_rfl,by rw [List.length_append,l,m.1],?_⟩
 intro u hu
 by_cases front : u<15
 · rw [append_first xs ms l u front]
   exact (e u front).trans (r.2 u front)
 · obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_gt front)
   rw [append_rest xs ms l]
   exact m.2 k (by omega)
theorem join_middle (base : Stock z s lf v) (h : Hash) (p : Job (List Node))
   (q : List Node→ Job (List Node))
   (first : let a := play h p
            ∃ t n c,Piece z h s t a.1 n c (42*4)∧c ≤ due rate 4 15 ∧
              Cursor z t 19∧Earlier z 15 s t∧Range z t 15 4 a.2)
   (last : ∀ t ms,Stock z t lf v→ Cursor z t 19→ Earlier z 15 s t→ Range z t 15 4 ms→
           let a:=play h (q ms)
           ∃ u m d,Piece z h t u a.1 m d (42*3)∧d ≤ due rate 3 19 ∧
             Cursor z u 22∧Earlier z 19 t u∧Range z u 19 3 a.2) :
   let a:=play h (link p q)
   ∃ t n c,Piece z h s t a.1 n c (42*7)∧c ≤ due rate 7 15 ∧
     t.pc=z.addr 4980∧Range z t 19 3 a.2:=by
 obtain ⟨t,n,c,w,lim,go,e,mids⟩:=first
 obtain ⟨u,m,d,f,cap,fin,_,res⟩:=last t _ (base.keep w.keep w.mem) go e mids
 have r:=w.trans f
 have pc:=fin.pc
 rw [enterPc,if_pos (by decide : 22=22)] at pc
 have fees : due rate 4 15 + due rate 3 19=due rate 7 15:=by decide +kernel
 rw [play_link]
 exact ⟨u,n+m,c+d,r,le_trans (Nat.add_le_add lim cap) fees.le,pc,res⟩
theorem absorb_pass (base : Stock z s lf v) (start : Cursor z s 15) (rows : Rows z s xs 15) (h : Hash) :
  let a:=play h (grouped v lf xs)
  ∃ t m d,Piece z h s t a.1 m d (42*7)∧d ≤ due rate 7 15 ∧
   t.pc=z.addr 4980∧Range z t 19 3 a.2:=
 join_middle base h (series (absorb v lf xs) 4 15)
  (fun ms=>series (topEnd v lf xs ms) 3 19)
  (run_series (absorb v lf xs) h base start (show 15+4 ≤ 22 by decide) (mid_phase rows)
    (fun j hj endj=>job_middle v lf j xs rows.1 hj endj))
  (fun _ ms st go e mids=>
    run_series (topEnd v lf xs ms) h st go (show 19+3 ≤ 22 by decide)
     (last_phase rows e mids) (fun j hj _=>job_last v lf j xs ms rows.1 hj))
end A156.KG.Leaf
end
section
namespace A156.KG.Leaf
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.KG.Chain
attribute [local irreducible] keygenImage scanImage
variable {z : Site} {s : MachineState} {lf v : Nat}
theorem join_batch (base : Stock z s lf v) (h : Hash) (p : Job (List Node))
   (q : List Node→ Job (List Node))
   (first : let a := play h p
            ∃ t n c,Piece z h s t a.1 n c (42*15)∧c ≤ due rate 15 0 ∧
              Cursor z t 15∧Rows z t a.2 15)
   (last : ∀ t xs,Stock z t lf v→ Cursor z t 15→ Rows z t xs 15→
           let a:=play h (q xs)
           ∃ u m d,Piece z h t u a.1 m d (42*7)∧d ≤ due rate 7 15 ∧
             u.pc=z.addr 4980∧Range z u 19 3 a.2) :
   let a:=play h (link p q)
   ∃ t n c,Piece z h s t a.1 n c 924∧c ≤ 238028 ∧
     t.pc=z.addr 4980∧Stock z t lf v∧Range z t 19 3 a.2:=by
 obtain ⟨t,n,c,w,lim,go,rows⟩:=first
 obtain ⟨u,m,d,f,cap,pc,res⟩:=last t _ (base.keep w.keep w.mem) go rows
 have r:=w.trans f
 have fees : due rate 15 0 + due rate 7 15=238028:=by decide +kernel
 rw [play_link]
 exact ⟨u,n+m,c+d,r,le_trans (Nat.add_le_add lim cap) fees.le,pc,base.keep r.keep r.mem,res⟩
theorem batch (base : Stock z s lf v) (start : Cursor z s 0) (h : Hash) :
  let a:=play h (body v lf)
  ∃ t n c,Piece z h s t a.1 n c 924∧c ≤ 238028 ∧
   t.pc=z.addr 4980∧Stock z t lf v∧Range z t 19 3 a.2 :=
 join_batch base h (series (ordinary v lf) 15 0) (grouped v lf)
  (ordinary_pass base start h) (fun _ _ st go rows=>absorb_pass st go rows h)
end A156.KG.Leaf
end
section
namespace A156.KG.Leaf
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.KG.Chain
attribute [local irreducible] keygenImage scanImage
def old (z : Site) (p : Nat):=match z with | .key=>p | .scan=>p-20
def finalRegs (z : Site) := .x6 :: dirty z
shrincs_block keyHop:=evaluate .key (old .key 4980) 1
shrincs_block scnHop:=evaluate .scan (old .scan 4980) 1
def hop : Site→ Result
 | .key=>keyHop.res
 | .scan=>scnHop.res
def stHop (z : Site) (s : MachineState):=(hop z).toState s
theorem runHop {z : Site} {s : MachineState} (pc : s.pc=z.addr 4980) :
    Silent z (finalRegs z) s (stHop z s) 1 1:=by
  cases z
  · exact silent_at keyHop (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
  · exact silent_at scnHop (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
shrincs_block key4980:=fixedEval .key (old .key 5104) 34
shrincs_block scn4980:=fixedEval .scan (old .scan 5104) 34
def res4980 : Site→ Result
 | .key=>key4980.res
 | .scan=>scn4980.res
def st4980 (z : Site) (s : MachineState):=(res4980 z).toState (stHop z s)
theorem block4980 (z : Site) :
   Verified z (old z 5104) 34 (res4980 z) (finalRegs z) 888 1048:=by
 cases z
 · exact ⟨key4980,by decide,by decide,by decide,rfl,rfl,rfl⟩
 · exact ⟨scn4980,by decide,by decide,by decide,rfl,rfl,rfl⟩
theorem run4980 {z : Site} {s : MachineState} (pc : s.pc=z.addr 4980)
    (ptr : s.getReg .x2=stack z) :
    Chain.Segment z (finalRegs z) 888 1048 s (st4980 z s) 34 34 ∧
      fetch z.image (st4980 z s)=some (.base .ECALL):=by
  have loc : Here z (old z 5104) (stHop z s):=by cases z <;> rfl
  have keep : (stHop z s).getReg .x2=stack z:=by cases z <;> exact ptr
  have q:=(block4980 z).run loc keep (by cases z <;> trivial)
  have e : (res4980 z).steps=33∧(res4980 z).cycles=33:=by
    cases z <;> exact ⟨rfl,rfl⟩
  exact ⟨(quiet (runHop pc)).trans (q.1.adjust e.1 e.2),q.2 (by cases z <;> rfl)⟩
end A156.KG.Leaf
end
section
namespace A156.KG.Leaf
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.KG.Chain
attribute [local irreducible] keygenImage scanImage
theorem head_eq (lf : Nat) (le : lf<412) (a b c : Node) :
   ((12289:Word) + fld lf 16 + fld (hi [a,b,c]) 40) + 3071 =
     BitVec.ofNat 64 (frame 12 lf 0 0 [a,b,c]):=by
 have t : hi [a,b,c] < 2^24:=by
   simp only [hi]
   rcases last_cases a with ha|ha <;> rcases last_cases b with hb|hb <;>
     rcases last_cases c with hc|hc <;> rw [ha,hb,hc] <;> decide
 rw [show (12289:Word)=BitVec.ofNat 64 12289 by rfl,
     show (3071:Word)=BitVec.ofNat 64 3071 by rfl,fld,fld,← BitVec.ofNat_add,
     ← BitVec.ofNat_add,← BitVec.ofNat_add]
 apply congrArg (BitVec.ofNat 64)
 unfold frame hdr
 rw [Nat.mod_eq_of_lt t]
 omega
end A156.KG.Leaf
end
section
namespace A156.KG.Leaf
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.KG.Chain
attribute [local irreducible] keygenImage scanImage
theorem three_tips (xs : List Node) (len : xs.length=3) :
  ∃ a b c,xs=[a,b,c]:=by
 rcases xs with _|⟨a,_|⟨b,_|⟨c,_|⟨w,ws⟩⟩⟩⟩ <;> simp at len
 exact ⟨a,b,c,rfl⟩
variable {z : Site} {s : MachineState} {lf v : Nat} {xs : List Node}
theorem fold_words (ly : Stock z s lf v) (bank : Range z s 19 3 xs) :
   ∀ u < 8,(st4980 z s).getMem (slot (srcBuf z) u)=(words 12 lf 0 0 xs).getD u 0:=by
 let t:=st4980 z s
 obtain ⟨a,b,c,rfl⟩:=three_tips xs bank.1
 have h0 : row z s 19=splitNode a:=bank.2 0 (by decide)
 have h1 : row z s 20=splitNode b:=bank.2 1 (by decide)
 have h2 : row z s 21=splitNode c:=bank.2 2 (by decide)
 intro u hu
 interval_cases u
 · have eq : t.getMem (slot (srcBuf z) 0) =
       ((s.getReg .x28 + s.getReg .x6) +
         tripleHi (row z s 19).z (row z s 20).z (row z s 21).z) + 3071:=by
       cases z <;> rfl
   rw [eq,h0,h1,h2,hi_triple,ly.kind,ly.leaf,head_eq lf ly.lfBound]
   rfl
 · cases z <;> rfl
 · exact (show t.getMem (slot (srcBuf z) 2)=(row z s 19).x by
       cases z <;> rfl).trans (congrArg Triple.x h0)
 · exact (show t.getMem (slot (srcBuf z) 3)=(row z s 19).y by
       cases z <;> rfl).trans (congrArg Triple.y h0)
 · exact (show t.getMem (slot (srcBuf z) 4)=(row z s 20).x by
       cases z <;> rfl).trans (congrArg Triple.x h1)
 · exact (show t.getMem (slot (srcBuf z) 5)=(row z s 20).y by
       cases z <;> rfl).trans (congrArg Triple.y h1)
 · exact (show t.getMem (slot (srcBuf z) 6)=(row z s 21).x by
       cases z <;> rfl).trans (congrArg Triple.x h2)
 · exact (show t.getMem (slot (srcBuf z) 7)=(row z s 21).y by
       cases z <;> rfl).trans (congrArg Triple.y h2)
theorem post_leaf (pc : s.pc=z.addr 4980) (ly : Stock z s lf v) (bank : Range z s 19 3 xs) :
   Chain.Segment z (finalRegs z) 888 1048 s (st4980 z s) 34 34 ∧
     Posted z (st4980 z s) (request 12 lf 0 0 xs) (old z 5236):=by
 let t:=st4980 z s
 have len : t.getReg .x11=64:=by cases z <;> rfl
 have src : t.getReg .x10=srcBuf z:=by cases z <;> rfl
 have dst : t.getReg .x12=dstBuf z:=by cases z <;> rfl
 obtain ⟨r,fe⟩:=run4980 pc ly.ptr
 exact ⟨r,by cases z <;> rfl,fe,by cases z <;> rfl,valid src dst (.inl len),
   query_inputs (by decide) bank.1.le src len (fold_words ly bank),dst⟩
end A156.KG.Leaf
end
section
namespace A156.KG.Leaf
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.KG.Chain
attribute [local irreducible] keygenImage scanImage
open A156.Sampling
structure Tail (z : Site) (h : Hash) (s t : MachineState) (a : Log) (n c b : Nat) : Prop where
 run : Walk z.image h s t a n c b
 keep : RegsPreserved (finalRegs z) s t
 mem : Kept z s t
variable {z : Site} {s t u : MachineState} {lf v n m c d b k : Nat}
    {xs : List Node} {h : Hash} {a a' : Log}
theorem Tail.trans (p : Tail z h s t a n c b) (q : Tail z h t u a' m d k) :
  Tail z h s u (a++a') (n+m) (c+d) (b+k) :=
 ⟨p.run.trans q.run,fun r hr=>(q.keep r hr).trans (p.keep r hr),p.mem.trans q.mem⟩
theorem Tail.piece (p : Piece z h s t a n c b) : Tail z h s t a n c b :=
 ⟨p.run,p.keep.mono (fun _ h=>List.mem_cons_of_mem _ h),p.mem⟩
theorem last_hash (h : Hash) (pc : s.pc=z.addr 4980) (st : Stock z s lf v)
  (range : Range z s 19 3 xs) :
  let q : Query:=request 12 lf 0 0 xs
  ∃ t,Tail z h s t [(q,h q)] 35 164 1∧t.pc=z.addr 5240∧Reply z t (h q):=by
 let q : Query:=request 12 lf 0 0 xs
 obtain ⟨step,p⟩:=post_leaf pc st range
 obtain ⟨reply,k⟩:=written p.dst (h q)
 have w:=Walk.hash (h:=h) p.instr p.call p.admit p.arg
 have two : q.blocks=1:=rfl
 rw [two] at w
 have eq : point z (old z 5236) + 4=z.addr 5240:=by cases z <;> rfl
 exact ⟨_,⟨(Walk.ordinary step.run).trans w,
  (show RegsPreserved (finalRegs z) s (writeHash (st4980 z s) (h q)) from step.keep),
  later_keep (step.mem.trans k)⟩,(after_call p.pc _).trans eq,reply⟩
theorem leaf_reply (base : Stock z s lf v) (start : Cursor z s 0) (h : Hash) :
  let r:=play h (topLeaf v lf)
  ∃ t n c ans,Tail z h s t r.1 n c 925∧c ≤ 238192 ∧
   t.pc=z.addr 5240∧Reply z t ans∧r.2=project 120 ans:=by
 obtain ⟨u,n,c,w,lim,pc,st,back⟩:=batch base start h
 obtain ⟨t,step,pos,reply⟩:=last_hash h pc st back
 rw [finish_eq]
 exact ⟨t,n+35,c+164,_,(Tail.piece w).trans step,by omega,pos,reply,rfl⟩
end A156.KG.Leaf
end
section
namespace A156.KG.Leaf
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.KG.Chain
attribute [local irreducible] keygenImage scanImage
open A156.Sampling
def extra : Site→ Nat | .key=>0 | .scan=>2
def postPc (z : Site) (p : Nat):=z.addr (p+4*extra z)
def postArg (z : Site) (p : Nat):=old z (p+4*extra z)
def rowIndex (z : Site) (s : MachineState) :=
 s.getMem (stack z + match z with | .key=>88 | .scan=>80)
def targetBase (z : Site) (s : MachineState) :=
 match z with
 | .key=>s.getMem (stack .key + 72)
 | .scan=>s.getMem (stack .scan + 88) + s.getMem (stack .scan + 64)
def targetAt (base : Word) (i : Nat):=base + BitVec.ofNat 64 (24*i)
def exposed (s : MachineState) : Triple:=⟨s.getReg .x12,s.getReg .x10,0⟩
shrincs_block key5240:=fixedEval .key (old .key 5240) 16
shrincs_block scn5240:=fixedEval .scan (old .scan 5240) 18
def res5240 : Site→ Result
 | .key=>key5240.res
 | .scan=>scn5240.res
def st5240 (z : Site) (s : MachineState):=(res5240 z).toState s
theorem block5240 (z : Site) :
   Verified z (old z 5240) (16+extra z) (res5240 z) (finalRegs z) 888 1048:=by
 cases z
 · exact ⟨key5240,by decide,by decide,by decide,rfl,rfl,rfl⟩
 · exact ⟨scn5240,by decide,by decide,by decide,rfl,rfl,rfl⟩
theorem run5240 {z : Site} {s : MachineState} (pc : s.pc=z.addr 5240)
    (ptr : s.getReg .x2=stack z) :
    Chain.Segment z (finalRegs z) 888 1048 s (st5240 z s) (16+extra z) (25+extra z):=by
  have loc : Here z (old z 5240) s:=by cases z <;> exact pc
  have q:=(block5240 z).run loc ptr (by cases z <;> trivial)
  have e : (res5240 z).steps=16+extra z∧(res5240 z).cycles=25+extra z:=by
    cases z <;> exact ⟨rfl,rfl⟩
  exact q.1.adjust e.1 e.2
def upper (y z m d : Word) :=
 let w := (wordResult .sub (z.truncate 32)
   (((rv64_mulhu (z >>> (1:Nat)) m >>> (5:Nat))*d).truncate 32)).signExtend 64
 ((y <<< (8:Nat)) >>> (8:Nat)) ||| (w <<< (56:Nat))
variable {z : Site} {s t : MachineState} {lf v : Nat} {a : Answer}
theorem result_eq (ans : Reply z s a) (m : s.getReg (magicReg z)=magic)
  (d : s.getReg (divReg z)=150) :
  exposed (st5240 z s)=splitNode (project 120 a):=by
 have eq : exposed (st5240 z s) =
   ⟨s.getMem (dstBuf z),upper (s.getMem (dstBuf z+8#64))
    (s.getMem (dstBuf z+16#64)) (s.getReg (magicReg z)) (s.getReg (divReg z)),0⟩:=by
  cases z <;> rfl
 rw [eq,m,d,ans.x,ans.y,ans.z0]
 change Triple.mk _ (hi120 (a.extractLsb' 64 64) (a.extractLsb' 128 64)) _ = _
 obtain ⟨h0,h1,h2⟩:=project120 a
 rw [h0,h1,h2]
 rfl
theorem target_eq (pitch : s.getReg z.pitchReg=24) :
   (st5240 z s).getReg .x11=targetBase z s + rowIndex z s * 24:=by
 let y:=rowIndex z s * s.getReg z.pitchReg
 have u : (st5240 z s).getReg .x11=targetBase z s + y:=by
   cases z
   · rfl
   · unfold targetBase
     rw [BitVec.add_assoc,BitVec.add_comm (s.getMem (stack .scan+64)),← BitVec.add_assoc]
     rfl
 rw [u,show y=rowIndex z s * 24 by unfold y;rw [pitch]]
theorem saved (mem : Kept z s t) :
   targetBase z t=targetBase z s∧rowIndex z t=rowIndex z s:=by
 cases z
 · exact ⟨mem _ (stack_ok .key 72 (by decide)),mem _ (stack_ok .key 88 (by decide))⟩
 · exact ⟨congrArg₂ (·+·) (mem _ (stack_ok .scan 88 (by decide)))
     (mem _ (stack_ok .scan 64 (by decide))),mem _ (stack_ok .scan 80 (by decide))⟩
theorem leaf_result (base : Stock z s lf v) (start : Cursor z s 0)
   (rid : rowIndex z s=BitVec.ofNat 64 lf) (h : Hash) :
   let r:=play h (topLeaf v lf)
   ∃ t n c,Tail z h s t r.1 n c 925∧c ≤ 238217+extra z∧t.pc=postPc z 5304 ∧
     exposed t=splitNode r.2∧t.getReg .x11=targetAt (targetBase z s) lf:=by
 obtain ⟨u,n,c,ans,w,cap,pc,reply,val⟩:=leaf_reply base start h
 have p:=run5240 pc ((w.keep _ (by cases z <;> decide)).trans base.ptr)
 have trans : Tail z h u (st5240 z u) [] (16+extra z) (25+extra z) 0 :=
   ⟨.ordinary p.run,p.keep,later_keep p.mem⟩
 have q:=w.trans trans
 rw [List.append_nil] at q
 have out := result_eq reply ((w.keep _ (by cases z <;> decide)).trans base.recip)
   ((w.keep _ (by cases z <;> decide)).trans base.divisor)
 have target:=target_eq (z:=z) ((w.keep _ (by cases z <;> decide)).trans base.pitch)
 rw [(saved w.mem).1,(saved w.mem).2,rid,show (24:Word)=BitVec.ofNat 64 24 by rfl,
   ← BitVec.ofNat_mul,Nat.mul_comm lf 24] at target
 exact ⟨st5240 z u,_,_,q,by omega,by cases z <;> rfl,
   out.trans (congrArg splitNode val.symm),target⟩
end A156.KG.Leaf
end
section
namespace A156.KG.Leaf
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.KG.Chain
attribute [local irreducible] keygenImage scanImage
def imageBase : Site→ Word
 | .key=>2097160
 | .scan=>7414352
def rowAt (z : Site) (i : Nat):=targetAt (imageBase z) i
theorem base_below (z : Site) :
  (imageBase z).toNat % 8=0∧(imageBase z).toNat + 24*412 ≤ 15704880 ∧
   15704888 ≤ (stack z).toNat∧(stack z).toNat + 1152 ≤ MEMORY_BYTES:=by
 cases z <;> decide
theorem row_position (z : Site) (j k : Nat) (hj : j<412) (hk : k≤16) :
  (rowAt z j + BitVec.ofNat 64 k).toNat=(imageBase z).toNat + 24*j + k:=by
 have l:=base_below z
 simp only [rowAt,targetAt,BitVec.toNat_add,BitVec.toNat_ofNat]
 omega
theorem in_memory (z : Site) (j : Nat) (hj : j<412) :
   Readable (rowAt z j)∧(rowAt z j).toNat + 24 ≤ 15704880:=by
 have room:=base_below z
 have at0:=row_position z j 0 hj (by decide)
 rw [show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero] at at0
 have fit (k : Nat) (hk : k ≤ 16) (al : k%8=0) :
     accessValid (rowAt z j + BitVec.ofNat 64 k) 8=true:=by
   unfold accessValid rangeValid
   rw [row_position z j k hj hk]
   simp only [show ((imageBase z).toNat+24*j+k)%8=0 by omega,
     show (imageBase z).toNat+24*j+k+8≤MEMORY_BYTES by omega,decide_true,Bool.and_self]
 exact ⟨⟨fit 16 (by decide) (by decide),fit 8 (by decide) (by decide),fit 0 (by decide) (by decide)⟩,
   by omega⟩
shrincs_block key5304:=fixedEval .key (postArg .key 5304) 2
shrincs_block scn5304:=fixedEval .scan (postArg .scan 5304) 2
shrincs_block key5312:=fixedEval .key (postArg .key 5312) 5
shrincs_block scn5312:=fixedEval .scan (postArg .scan 5312) 5
def res5304 : Site→ Result
 | .key=>key5304.res
 | .scan=>scn5304.res
def res5312 : Site→ Result
 | .key=>key5312.res
 | .scan=>scn5312.res
structure WriteBlock (z : Site) (p n : Nat) (r : Result) : Prop where
 ev : fixedEval z (postArg z p) n=some r
 low : 4096 ≤ adj z (postArg z p)
 high : adj z (postArg z p) + 4*n ≤ 10000
 align : adj z (postArg z p) % 4=0
 loc : postPc z p=point z (postArg z p)
 steps : r.steps=n
 cycles : r.cycles=n
 regs : regFilePreserved (.x2::finalRegs z) r.st.regs=true
 sp : r.st.regs.get .x2 = .c (stack z)
theorem block5304 (z : Site) : WriteBlock z 5304 2 (res5304 z):=by
 cases z
 · exact ⟨key5304,by decide,by decide,by decide,rfl,rfl,rfl,rfl,rfl⟩
 · exact ⟨scn5304,by decide,by decide,by decide,rfl,rfl,rfl,rfl,rfl⟩
theorem block5312 (z : Site) : WriteBlock z 5312 5 (res5312 z):=by
 cases z
 · exact ⟨key5312,by decide,by decide,by decide,rfl,rfl,rfl,rfl,rfl⟩
 · exact ⟨scn5312,by decide,by decide,by decide,rfl,rfl,rfl,rfl,rfl⟩
theorem WriteBlock.run {z : Site} {s : MachineState} {p n : Nat} {r : Result}
    (b : WriteBlock z p n r) (pc : s.pc=postPc z p) (ptr : s.getReg .x2=stack z)
    (sat : r.obligs s) :
    Steps z.image s n n (r.toState s)∧RegsPreserved (finalRegs z) s (r.toState s):=by
  have t:=symRunAux_sound {} z.image s _ _ _ _ _ b.ev
    (z.loc _ _ b.low b.high b.align) ((Oblig.all_iff s _).mp sat)
  have eq : (fixedInit z).toState s (point z (postArg z p))=s:=by
    unfold fixedInit
    rw [← b.loc,← pc,← SymState.toState_setReg,SymState.init_toState]
    exact KeyPrefix.set_same _ _ _ (by decide) ptr
  rw [eq] at t
  refine ⟨t.1.of_eq b.steps b.cycles,?_⟩
  intro x hx
  by_cases e : x = .x2
  · subst x
    rw [Result.toState_getReg,b.sp,ptr]
    rfl
  · exact SymState.regsPreserved b.regs s _ x (by simp [hx,e])
end A156.KG.Leaf
end
section
namespace A156.KG.Leaf
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.KG.Chain
attribute [local irreducible] keygenImage scanImage
def nextPC (z : Site) (k : Nat):=if k=4 then z.addr 4304 else postPc z 5332
def fi (z : Site) (s : MachineState):=s.getMem (stack z+96)
def after0 (z : Site) (s : MachineState):=(res5304 z).toState s
def after1 (z : Site) (s : MachineState):=(res5312 z).toState (after0 z s)
variable {z : Site} {s t : MachineState} {a : Word} {k : Nat}
theorem step0 (loc : s.pc=postPc z 5304) (ptr : s.getReg .x2=stack z)
  (addr : s.getReg .x11=a) (ok : Readable a) (below : a.toNat+24≤15704880) :
  let u:=after0 z s
  Steps z.image s 2 2 u∧RegsPreserved (finalRegs z) s u ∧
   u.pc=postPc z 5312∧u.getReg .x11=a∧fi z u=fi z s ∧
   ∀ x,u.getMem x =
    if x=a+8#64 then (exposed s).y else if x=a then (exposed s).x else s.getMem x:=by
 let u:=after0 z s
 have hv : Readable (s.getReg .x11):=by rw [addr];exact ok
 have sat : (res5304 z).obligs s:=by cases z <;> exact ⟨hv.2.1,hv.2.2⟩
 obtain ⟨run,keep⟩:=(block5304 z).run loc ptr sat
 have mem (x : Word) : u.getMem x =
   if x=a+8#64 then (exposed s).y else if x=a then (exposed s).x else s.getMem x:=by
  have raw : u.getMem x =
    if x=s.getReg .x11+8#64 then (exposed s).y
    else if x=s.getReg .x11+0#64 then (exposed s).x else s.getMem x:=by cases z <;> rfl
  rw [addr,BitVec.add_zero] at raw
  exact raw
 have sep : (stack z + 96) ≠ a∧(stack z+96) ≠ a + 8#64:=by
  have b:=base_below z
  have hz : (stack z).toNat + 1152 ≤ 2^24:=b.2.2.2
  have sg (k : Word) (hk : k.toNat ≤ 8) : stack z + 96 ≠ a + k:=by
   intro eq
   have e:=congrArg BitVec.toNat eq
   rw [BitVec.toNat_add,BitVec.toNat_add,show (96:Word).toNat=96 by rfl] at e
   omega
  exact ⟨by simpa using sg 0 (by decide),sg 8 (by decide)⟩
 have p : u.getReg .x11=s.getReg .x11:=by cases z <;> rfl
 exact ⟨run,keep,by cases z <;> rfl,p.trans addr,by rw [fi,mem,if_neg sep.2,if_neg sep.1];rfl,mem⟩
theorem flush (loc : s.pc=postPc z 5304) (ptr : s.getReg .x2=stack z)
   (addr : s.getReg .x11=a) (ok : Readable a) (below : a.toNat+24≤15704880)
   (counter : fi z s=BitVec.ofNat 64 k) (hk : k<4) :
   let t:=after1 z s
   Steps z.image s 7 7 t∧RegsPreserved (finalRegs z) s t ∧
     Put a (exposed s) s t∧t.pc=nextPC z (k+1) ∧
     t.getReg .x12=BitVec.ofNat 64 (k+1):=by
 let u:=after0 z s
 let t:=after1 z s
 obtain ⟨r,keep,loc',dest,keepF,m⟩:=step0 loc ptr addr ok below
 have hv : Readable (u.getReg .x11):=by rw [show u.getReg .x11=a from dest];exact ok
 have sat : (res5312 z).obligs u:=by cases z <;> exact hv.1
 obtain ⟨b,p⟩ := (block5312 z).run loc' ((keep _ (by cases z <;> decide)).trans ptr) sat
 have inc : t.getReg .x12=fi z u+1:=by cases z <;> rfl
 have pc : t.pc=if t.getReg .x12 == 4 then z.addr 4304 else postPc z 5332:=by
   cases z <;> simp only [t,after1,res5312,Result.toState_pc,Result.toState_getReg] <;> rfl
 rw [show fi z u=fi z s from keepF,counter,show (1:Word)=BitVec.ofNat 64 1 by rfl,
   ← BitVec.ofNat_add] at inc
 rw [inc] at pc
 refine ⟨r.trans b,fun x hx=>(p x hx).trans (keep x hx),?_,?_,inc⟩
 · intro x
   have raw : t.getMem x =
       if x=u.getReg .x11+16#64 then (exposed s).z else u.getMem x:=by cases z <;> rfl
   rw [show u.getReg .x11=a from dest,show u.getMem x=_ from m x] at raw
   exact raw
 · have h : ∀ i : Fin 4,(BitVec.ofNat 64 (i.val+1) == 4)=true ↔ i.val+1=4 :=
     by decide +kernel
   change t.pc=nextPC z (k+1)
   rw [pc,nextPC]
   by_cases he : k+1=4
   · rw [if_pos he,if_pos ((h ⟨k,hk⟩).mpr he)]
   · rw [if_neg he,if_neg (mt (h ⟨k,hk⟩).mp he)]
end A156.KG.Leaf
end
section
namespace A156.KG.Leaf
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.KG.Chain
attribute [local irreducible] keygenImage scanImage
def other (z : Site) (i : Nat) (x : Word) :=
 x ≠ rowAt z i∧x ≠ rowAt z i+8#64∧x ≠ rowAt z i+16#64
structure Written (z : Site) (s t : MachineState) (lf : Nat) (v : Node) : Prop where
 wrote : loadAt t (rowAt z lf)=splitNode v
 mem : ∀ x,outer z x→ other z lf x→ t.getMem x=s.getMem x
variable {z : Site} {s t u : MachineState} {lf v : Nat} {x : Node}
theorem Written.of_put (m : Kept z s u) (p : Put (rowAt z lf) (splitNode x) u t) :
  Written z s t lf x :=
 ⟨p.read,fun a h n=>(p.outside n.1 n.2.1 n.2.2).trans (m a h)⟩
theorem full_leaf (base : Stock z s lf v) (start : Cursor z s 0)
   (rid : rowIndex z s=BitVec.ofNat 64 lf) (target : targetBase z s=imageBase z)
   (counter : fi z s=BitVec.ofNat 64 (lf%4)) (h : Hash) :
   let r:=play h (topLeaf v lf)
   ∃ t n c,Walk z.image h s t r.1 n c 925∧c ≤ 238224+extra z ∧
     t.pc=nextPC z (lf%4+1)∧t.getReg .x12=BitVec.ofNat 64 (lf%4+1) ∧
     RegsPreserved (finalRegs z) s t∧Written z s t lf r.2:=by
 obtain ⟨u,n,c,run,cap,pc,reply,dest⟩:=leaf_result base start rid h
 rw [target] at dest
 have ptr:=(run.keep .x2 (by cases z <;> decide)).trans base.ptr
 have fi0 : fi z u=fi z s:=run.mem _ (stack_ok z 96 (by decide))
 have mem:=in_memory z lf base.lfBound
 obtain ⟨r,k,p,q,i⟩:=flush pc ptr dest mem.1 mem.2 (fi0.trans counter) (by omega)
 rw [reply] at p
 have w:=run.run.trans (.ordinary r)
 rw [List.append_nil] at w
 exact ⟨_,_,_,w,by omega,q,i,fun x hx => (k x hx).trans (run.keep x hx),
   Written.of_put run.mem p⟩
end A156.KG.Leaf
end
section
namespace A156.KG.Group
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.KG.Chain A156.KG.Leaf
attribute [local irreducible] keygenImage scanImage
def off : Site→ Nat→ Nat | .key,k=>k | .scan,k=>k-8
def cell (z : Site) (k : Nat):=stack z + BitVec.ofNat 64 (off z k)
def global : Word:=15704880
def destination (z : Site) (s : MachineState) :=
 match z with
 | .key=>s.getMem (cell .key 72)
 | .scan=>s.getMem global + s.getMem (cell .scan 72)
def safe (z : Site) (x : Word):=clear z (off z 64) 1048 x∨x=cell z 72
def outside (z : Site) (i n : Nat) (x : Word) :=
 x.toNat < (imageBase z).toNat + 24*i∨(imageBase z).toNat + 24*(i+n) ≤ x.toNat
def Shield (z : Site) (i n : Nat) (s t : MachineState) : Prop :=
 ∀ x,safe z x→ outside z i n x→ t.getMem x=s.getMem x
def ResultRows (z : Site) (s : MachineState) (i n : Nat) (xs : List Node) :=
 xs.length=n ∧ ∀ k < n,loadAt s (rowAt z (i+k))=splitNode (xs.getD k 0)
structure Core (z : Site) (s : MachineState) : Prop where
 ptr : s.getReg .x2=stack z
 rows : s.getReg z.baseReg=rowBank z
 pitch : s.getReg z.pitchReg=24
 limit : s.getReg (maxReg z)=14
 recip : s.getReg (magicReg z)=magic
 divisor : s.getReg (divReg z)=150
 delta : s.getReg (incrReg z)=8589934592
 kind : s.getReg .x28=12289
 const : Constants z s
 dst : s.getReg z.coeffReg=bank z
 base : destination z s=imageBase z
structure AtGroup (z : Site) (s : MachineState) (g v : Nat) : Prop extends Core z s where
 pc : s.pc=z.addr 4936
 index : s.getReg .x7=BitVec.ofNat 64 g
 bound : g < 103
 digits : ∀ k < 9,digit s (bank z) k=limbOf v k
structure Marks (z : Site) (s : MachineState) (g v : Nat) : Prop extends Core z s where
 bound : g < 103
 group : s.getMem (cell z 64)=BitVec.ofNat 64 g
 first : s.getMem (cell z 80)=BitVec.ofNat 64 (4*g)
 high : num (highSlot z s)=limbOf v 8
 digits : ∀ k < 9,digit s (bank z) k=limbOf v k
structure Ready (z : Site) (s : MachineState) (g v j : Nat) : Prop extends Marks z s g v where
 pc : s.pc=nextPC z j
 count : s.getReg .x12=BitVec.ofNat 64 j
variable {z : Site} {s t u : MachineState} {g v i j n m : Nat}
theorem Shield.refl (z : Site) (i n : Nat) (s : MachineState) :
  Shield z i n s s:=fun _ _ _=>rfl
theorem Shield.trans (a : Shield z i n s t) (b : Shield z (i+n) m t u) :
  Shield z i (n+m) s u:=by
 intro x hx ok
 unfold outside at ok
 exact (b x hx (by unfold outside;omega)).trans (a x hx (by unfold outside;omega))
theorem safe_outer (z : Site) (x : Word) (h : safe z x) : outer z x:=by
 rcases h with e | rfl
 · have l : off z 64 ≤ 64 := by cases z <;> decide
   unfold clear at e
   unfold outer clear
   omega
 · unfold outer clear
   cases z <;> decide
theorem safe_setup (z : Site) (x : Word) (h : safe z x) : clear z (off z 88) 136 x:=by
 rcases h with e | rfl
 · have l : off z 64 ≤ off z 88 := by cases z <;> decide
   unfold clear at e ⊢
   omega
 · unfold clear
   cases z <;> decide
theorem shield_regs (r : RegsPreserved (finalRegs z) s t) (h : Core z s)
   (d : destination z t=destination z s) : Core z t:=by
 refine ⟨(r _ (by cases z <;> decide)).trans h.ptr,(r _ (by cases z <;> decide)).trans h.rows,
   (r _ (by cases z <;> decide)).trans h.pitch,(r _ (by cases z <;> decide)).trans h.limit,
   (r _ (by cases z <;> decide)).trans h.recip,(r _ (by cases z <;> decide)).trans h.divisor,
   (r _ (by cases z <;> decide)).trans h.delta,(r _ (by cases z <;> decide)).trans h.kind,
   ⟨(r _ (by cases z <;> decide)).trans h.const.unit,?_,
     (r _ (by cases z <;> decide)).trans h.const.modulus⟩,
   (r _ (by cases z <;> decide)).trans h.dst,d.trans h.base⟩
 rw [H,r _ (by cases z <;> decide)]
 exact h.const.high0
end A156.KG.Group
end
section
namespace A156.KG.Group
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.KG.Chain A156.KG.Leaf
attribute [local irreducible] keygenImage scanImage
variable {z : Site} {s t u : MachineState} {g v i j n m : Nat} {x : Word}
  {p : Node} {xs : List Node}
def Pin (z : Site) (x : Word):=clear z (off z 88) 136 x∧outer z x∧15704880 ≤ x.toNat
def Pins (z : Site) (s t : MachineState) := ∀ a,Pin z a→ t.getMem a=s.getMem a
theorem pin_global (z : Site) : Pin z global:=by
 unfold Pin outer clear
 cases z <;> decide
theorem pin_cell (z : Site) (k : Nat) (hk : k < 88) : Pin z (cell z k):=by
 have ok : ∀ k : Fin 88,Pin z (cell z k.val):=by
  unfold Pin outer clear
  cases z <;> decide +kernel
 exact ok ⟨k,hk⟩
theorem pin_slot (z : Site) (k : Nat) (hk : k < 27) : Pin z (slot (bank z) k):=by
 have ok : ∀ k : Fin 27,Pin z (slot (bank z) k.val):=by
  unfold Pin outer clear
  cases z <;> decide +kernel
 exact ok ⟨k,hk⟩
theorem Pins.dest (p : Pins z s t) : destination z t=destination z s:=by
 cases z
 · exact p _ (pin_cell .key 72 (by decide))
 · exact congrArg₂ (·+·) (p _ (pin_global .scan)) (p _ (pin_cell .scan 72 (by decide)))
theorem Pins.digits (p : Pins z s t)
   (d : ∀ k < 9,digit s (bank z) k=limbOf v k) :
   ∀ k < 9,digit t (bank z) k=limbOf v k:=by
 intro k hk
 rw [digit,p _ (pin_slot z (3*k) (by omega)),p _ (pin_slot z (3*k+1) (by omega)),
   p _ (pin_slot z (3*k+2) (by omega))]
 exact d k hk
theorem Marks.lift (r : Marks z s g v) (keep : RegsPreserved (finalRegs z) s t) (p : Pins z s t)
  (high : highSlot z t=highSlot z s) : Marks z t g v :=
 ⟨shield_regs keep r.toCore p.dest,r.bound,
  (p _ (pin_cell z 64 (by decide))).trans r.group,(p _ (pin_cell z 80 (by decide))).trans r.first,
  (congrArg num high).trans r.high,p.digits r.digits⟩
theorem not_row (hi : i < 412) (q : outside z i 1 x) : other z i x:=by
 have ex (k : Nat) (hk : k ≤ 16) : x ≠ rowAt z i + BitVec.ofNat 64 k:=by
  intro he
  have d:=row_position z i k hi hk
  rw [← he] at d
  unfold outside at q
  omega
 exact ⟨by simpa using ex 0 (by decide),ex 8 (by decide),ex 16 (by decide)⟩
theorem high_enough (hi : i < 412) (q : 15704880 ≤ x.toNat) : outside z i 1 x:=by
 have ok:=base_below z
 unfold outside
 omega
theorem from_leaf (hi : i < 412) (w : Written z s t i p) :
   Shield z i 1 s t∧Pins z s t∧highSlot z t=highSlot z s:=by
 have retained (a : Word) (h : outer z a) (n : 15704880 ≤ a.toNat) : t.getMem a=s.getMem a :=
   w.mem a h (not_row hi (high_enough hi n))
 refine ⟨fun a h d=>w.mem a (safe_outer z a h) (not_row hi d),
   fun a h=>retained a h.2.1 h.2.2,?_⟩
 rw [highSlot,highSlot]
 congr 1
 · exact retained _ (stack_ok z 120 (by decide)) (by cases z <;> decide)
 · exact retained _ (stack_ok z 112 (by decide)) (by cases z <;> decide)
 · exact retained _ (stack_ok z 104 (by decide)) (by cases z <;> decide)
theorem Shield.before (sh : Shield z i n s t) (h : j < i) (bound : j<412) :
   loadAt t (rowAt z j)=loadAt s (rowAt z j):=by
 have low (k : Nat) (hk : k ≤ 16) :
     t.getMem (rowAt z j + BitVec.ofNat 64 k)=s.getMem (rowAt z j + BitVec.ofNat 64 k):=by
   have room:=base_below z
   have e:=row_position z j k bound hk
   apply sh
   · left
     unfold clear
     omega
   · left
     omega
 have h0:=low 0 (by decide)
 rw [show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero] at h0
 rw [loadAt,loadAt,h0]
 exact congrArg₂ (fun a b=>Triple.mk _ a b) (low 8 (by decide)) (low 16 (by decide))
theorem ResultRows.add (tail : ResultRows z t (i+1) n xs) (e : Shield z (i+1) n u t)
  (first : loadAt u (rowAt z i)=splitNode p) (bound : i < 412) :
  ResultRows z t i (n+1) (p::xs):=by
 refine ⟨by rw [List.length_cons,tail.1],?_⟩
 intro k h
 cases k with
 | zero=>exact (e.before (by omega : i < i+1) bound).trans first
 | succ k =>
  rw [show i+(k+1)=i+1+k by omega]
  exact tail.2 k (by omega)
end A156.KG.Group
end
section
namespace A156.KG.Group
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.KG.Chain A156.KG.Leaf
attribute [local irreducible] keygenImage scanImage
def more : Site→ Nat | .key=>0 | .scan=>3
shrincs_block key4936:=fixedEval .key (old .key 4936) 11
shrincs_block scn4936:=fixedEval .scan (old .scan 4936) 11
shrincs_block key5332:=fixedEval .key (postArg .key 5332) 11
shrincs_block scn5332:=fixedEval .scan (postArg .scan 5332) 14
def res4936 : Site→ Result
 | .key=>key4936.res
 | .scan=>scn4936.res
def res5332 : Site→ Result
 | .key=>key5332.res
 | .scan=>scn5332.res
def st4936 (z : Site) (s : MachineState):=(res4936 z).toState s
def st5332 (z : Site) (s : MachineState):=(res5332 z).toState s
theorem block4936 (z : Site) :
   Verified z (old z 4936) 11 (res4936 z) (finalRegs z) (off z 64) 128:=by
 cases z
 · exact ⟨key4936,by decide,by decide,by decide,rfl,rfl,rfl⟩
 · exact ⟨scn4936,by decide,by decide,by decide,rfl,rfl,rfl⟩
theorem block5332 (z : Site) :
   Verified z (postArg z 5332) (11+more z) (res5332 z) (finalRegs z) (off z 88) 136:=by
 cases z
 · exact ⟨key5332,by decide,by decide,by decide,rfl,rfl,rfl⟩
 · exact ⟨scn5332,by decide,by decide,by decide,rfl,rfl,rfl⟩
variable {z : Site} {s : MachineState}
theorem run4936 (loc : s.pc=z.addr 4936) (ptr : s.getReg .x2=stack z) :
  Chain.Segment z (finalRegs z) (off z 64) 128 s (st4936 z s) 11 11:=by
 have pc : Here z (old z 4936) s:=by cases z <;> exact loc
 have q:=(block4936 z).run pc ptr (by cases z <;> trivial)
 have e : (res4936 z).steps=11∧(res4936 z).cycles=11:=by
  cases z <;> exact ⟨rfl,rfl⟩
 exact q.1.adjust e.1 e.2
theorem run5332 (loc : s.pc=postPc z 5332) (ptr : s.getReg .x2=stack z) :
  Chain.Segment z (finalRegs z) (off z 88) 136 s (st5332 z s) (11+more z) (14+more z):=by
 have pc : Here z (postArg z 5332) s:=by cases z <;> exact loc
 have q:=(block5332 z).run pc ptr (by cases z <;> trivial)
 have e : (res5332 z).steps=11+more z∧(res5332 z).cycles=14+more z:=by
  cases z <;> exact ⟨rfl,rfl⟩
 exact q.1.adjust e.1 e.2
end A156.KG.Group
end
section
namespace A156.KG.Group
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.KG.Chain A156.KG.Leaf
attribute [local irreducible] keygenImage scanImage
variable {z : Site} {s t u : MachineState} {g v i j n m : Nat}
theorem shl2 (i : Nat) : BitVec.ofNat 64 i <<< (2:Nat)=BitVec.ofNat 64 (4*i):=by
 apply BitVec.eq_of_toNat_eq
 rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq,BitVec.toNat_ofNat]
 omega
theorem shl16 (i : Nat) : BitVec.ofNat 64 i <<< (16:Nat)=fld i 16:=by
 apply BitVec.eq_of_toNat_eq
 rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq,fld,BitVec.toNat_ofNat]
 omega
theorem preamble (a : AtGroup z s g v) :
   let t:=st4936 z s
   Steps z.image s 11 11 t∧RegsPreserved (finalRegs z) s t ∧
     (∀ x,safe z x→ t.getMem x=s.getMem x)∧Ready z t g v 0:=by
 let t:=st4936 z s
 have r:=run4936 a.pc a.ptr
 have group : t.getMem (cell z 64)=s.getReg .x7:=by cases z <;> rfl
 have first : t.getMem (cell z 80)=s.getReg .x7 <<< (2:Nat):=by cases z <;> rfl
 have high : num (highSlot z t)=digit s (bank z) 8:=by cases z <;> rfl
 have dest : destination z t=destination z s:=by cases z <;> rfl
 have d (k : Nat) (hk : k<27) : t.getMem (slot (bank z) k)=s.getMem (slot (bank z) k):=by
   apply r.mem
   have ok : ∀ k : Fin 27,clear z (off z 64) 128 (slot (bank z) k.val):=by
     unfold clear
     cases z <;> decide +kernel
   exact ok ⟨k,hk⟩
 have same (x : Word) (hx : safe z x) : t.getMem x=s.getMem x:=by
   rcases hx with h|rfl
   · apply r.mem
     unfold clear at *
     omega
   · cases z <;> rfl
 rw [a.index,shl2] at first
 refine ⟨r.run,r.keep,same,⟨⟨shield_regs r.keep a.toCore dest,a.bound,group.trans a.index,
   first,high.trans (a.digits 8 (by decide)),?_⟩,by cases z <;> rfl,by cases z <;> rfl⟩⟩
 intro k hk
 rw [digit,d (3*k) (by omega),d (3*k+1) (by omega),d (3*k+2) (by omega)]
 exact a.digits k hk
end A156.KG.Group
end
section
namespace A156.KG.Group
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.KG.Chain A156.KG.Leaf
attribute [local irreducible] keygenImage scanImage
variable {z : Site} {s t u : MachineState} {g v i j n m : Nat}
structure Prepared (z : Site) (s : MachineState) (g v j : Nat) : Prop where
 kept : Marks z s g v
 base : Stock z s (4*g+j) v
 start : Cursor z s 0
 rid : rowIndex z s=BitVec.ofNat 64 (4*g+j)
 target : targetBase z s=imageBase z
 counter : fi z s=BitVec.ofNat 64 ((4*g+j)%4)
theorem setup (a : Ready z s g v j) (hj : j<4) :
   let t:=st5332 z s
   Steps z.image s (11+more z) (14+more z) t∧RegsPreserved (finalRegs z) s t ∧
     (∀ x,safe z x→ t.getMem x=s.getMem x)∧Prepared z t g v j:=by
 let t:=st5332 z s
 have pc:=a.pc
 rw [nextPC,if_neg (show j≠4 by omega)] at pc
 have r:=run5332 pc a.ptr
 have pins : Pins z s t:=fun x h=>r.mem _ h.1
 have b:=a.toMarks.lift r.keep pins (by cases z <;> rfl)
 have target : targetBase z t=destination z s:=by cases z <;> rfl
 let y:=s.getReg .x12 + s.getMem (cell z 80)
 have eq : y=BitVec.ofNat 64 (4*g+j):=by
   unfold y
   rw [a.count,a.first,← BitVec.ofNat_add,Nat.add_comm]
 have rid : rowIndex z t=y:=by cases z <;> rfl
 have counter : fi z t=s.getReg .x12:=by cases z <;> rfl
 have field : t.getReg .x6=y <<< (16:Nat):=by cases z <;> rfl
 have offset : t.getMem (stack z + 128)=s.getReg .x12 * 22:=by cases z <;> rfl
 have rem : (4*g+j)%4=j:=by omega
 rw [eq,shl16] at field
 rw [a.count,show (22:Word)=BitVec.ofNat 64 22 by rfl,← BitVec.ofNat_mul,Nat.mul_comm] at offset
 have bound:=a.bound
 refine ⟨r.run,r.keep,fun x h=>r.mem _ (safe_setup z x h),
   ⟨b,⟨b.ptr,b.rows,b.pitch,b.limit,b.recip,b.divisor,b.delta,b.kind,b.const,b.dst,by omega,
     field,by rw [rem];exact offset,b.high,b.digits⟩,
     ⟨by cases z <;> rfl,by cases z <;> rfl,by cases z <;> rfl⟩,rid.trans eq,target.trans a.base,?_⟩⟩
 rw [rem]
 exact counter.trans a.count
end A156.KG.Group
end
