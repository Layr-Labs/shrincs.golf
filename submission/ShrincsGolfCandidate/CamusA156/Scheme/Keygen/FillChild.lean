-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Keygen.NodesRoot
import ShrincsGolfCandidate.CamusA156.Scheme.Keygen.RootFill
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 520000
set_option maxRecDepth 10000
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
theorem store7640 (r : Fixed p s e) (pc : s.pc=word 7640)
   (pos : s.getReg .x10=word n) (held : holds s p .y i) :
   ∃ t,Piece p s t 5∧t.pc=word 7660∧t.getReg .x10=word (p.bx+n) ∧
     holds t p .pos (n+1)∧holds t p .x (p.bx+n)∧holds t p .y i:=by
 have bound:=r.bankX.fits
 have a:=part7640 r pc r.baseX (by omega)
 have b:=part7644 (p:=p) (s:=see s 7640 .x11 p.bx) rfl
 let t:=calc7644 (see s 7640 .x11 p.bx)
 have next : t.getReg .x12=s.getReg .x10 + 1#64:=by rfl
 rw [pos,word_succ] at next
 have c:=part7648 ((a.trans b).transfer r) rfl next
 let u:=writeAt t p .pos (n+1) 7652
 have d:=part7652 (p:=p) (s:=u) rfl
 have id : (calc7652 u).getReg .x10=word p.bx + s.getReg .x10:=rfl
 rw [pos,show word p.bx+word n=word (p.bx+n) by unfold word; rw [BitVec.ofNat_add]] at id
 have path:=((a.trans b).trans c).trans d
 have f:=part7656 (path.transfer r) rfl id
 have updated : holds u p .pos (n+1):=holds.updated r.legal
 have frozen : holds t p .y i:=held.same rfl
 have again : holds u p .y i:=frozen.other r.legal (by decide)
 refine ⟨_,path.trans f,rfl,id,?_,holds.updated r.legal,?_⟩
 · exact (updated.same (t:=calc7652 u) rfl).other r.legal (by decide)
 · exact (again.same (t:=calc7652 u) rfl).other r.legal (by decide)
theorem store7740 (r : Fixed p s e) (pc : s.pc=word 7740)
   (pos : s.getReg .x10=word n) (held : holds s p .x i) :
   ∃ t,Piece p s t 5∧t.pc=word 7760∧t.getReg .x10=word (p.byId+n) ∧
     holds t p .pos (n+1)∧holds t p .y (p.byId+n)∧holds t p .x i:=by
 have bound:=r.bankY.fits
 have a:=part7740 r pc r.baseY (by omega)
 have b:=part7744 (p:=p) (s:=see s 7740 .x11 p.byId) rfl
 let t:=calc7744 (see s 7740 .x11 p.byId)
 have next : t.getReg .x12=s.getReg .x10 + 1#64:=by rfl
 rw [pos,word_succ] at next
 have c:=part7748 ((a.trans b).transfer r) rfl next
 let u:=writeAt t p .pos (n+1) 7752
 have d:=part7752 (p:=p) (s:=u) rfl
 have id : (calc7752 u).getReg .x10=word p.byId + s.getReg .x10:=rfl
 rw [pos,show word p.byId+word n=word (p.byId+n) by unfold word; rw [BitVec.ofNat_add]] at id
 have path:=((a.trans b).trans c).trans d
 have f:=part7756 (path.transfer r) rfl id
 have updated : holds u p .pos (n+1):=holds.updated r.legal
 have frozen : holds t p .x i:=held.same rfl
 have again : holds u p .x i:=frozen.other r.legal (by decide)
 refine ⟨_,path.trans f,rfl,id,?_,holds.updated r.legal,?_⟩
 · exact (updated.same (t:=calc7752 u) rfl).other r.legal (by decide)
 · exact (again.same (t:=calc7752 u) rfl).other r.legal (by decide)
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
def outID (s : MachineState) (p : Plan) (o : Cell) :=
 (s.getWord32 (p.loc o)).zeroExtend 64
structure Selected (p : Plan) (s : MachineState) (z : Pick) : Prop where
 left : Rec s (outID s p .x) z.1.val
 right : Rec s (outID s p .y) z.2.val
theorem holds.present (h : holds s p o n) (k : Rec s (word n) x.val) :
  Rec s (outID s p o) x.val:=by
 unfold holds at h
 rw [outID,h,← Nodes.truncate,idFits k.valid]
 exact k
theorem Selected.same {z : Pick} (ok : Selected p s z) (m : t.mem=s.mem) : Selected p t z:=by
  have id (o : Cell) : outID t p o=outID s p o:=by
    unfold outID MachineState.getWord32 MachineState.getMem
    rw [m]
  constructor
  · rw [id];exact recSame ok.left m
  · rw [id];exact recSame ok.right m
variable {z : VT}
theorem enter7640 (r : Fixed p s e) (pc : s.pc=word 7640) (pos : s.getReg .x10=word n)
  (held : holds s p .y i) (lim : i<197430) (lastRec : Rec s (word i) z.val)
  (next : e.xs[n]? = some x) :
  ∃ t,Piece p s t 17 ∧
   t.pc=(if check p.bits (x,z) then word 7708 else word 7628) ∧
   holds t p .pos (n+1)∧holds t p .y i∧Selected p t (x,z):=by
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
 exact ⟨_,(w.trans rd).trans q,condition,moved.same m,still.same m,ok.same m⟩
theorem enter7740 (r : Fixed p s e) (pc : s.pc=word 7740) (pos : s.getReg .x10=word n)
  (held : holds s p .x i) (lim : i<197430) (lastRec : Rec s (word i) z.val)
  (next : e.ys[n]? = some y) :
  ∃ t,Piece p s t 17 ∧
   t.pc=(if check p.bits (z,y) then word 7808 else word 7728) ∧
   holds t p .pos (n+1)∧holds t p .x i∧Selected p t (z,y):=by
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
 exact ⟨_,(w.trans rd).trans q,condition,moved.same m,still.same m,ok.same m⟩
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
variable {z : Pick}
def beginAt (e : Half):=if e.xs.length=e.ys.length then word 7628 else word 7728
def askAt (e : Half):=if e.xs.length=e.ys.length then word 7812 else word 7832
def hitAt (e : Half):=if e.xs.length=e.ys.length then word 7708 else word 7808
def otherCell (e : Half) : Cell:=if e.xs.length=e.ys.length then .y else .x
def constant (e : Half) : VT:=if e.xs.length=e.ys.length then last e.ys else last e.xs
structure Static (p : Plan) (s : MachineState) (e : Half) (i : Nat) : Prop where
 definite : holds s p (otherCell e) i
 within : i<197430
 entry : Rec s (word i) (constant e).val
theorem Static.same (v : Static p s e i) (h : t.mem=s.mem) : Static p t e i :=
 ⟨v.definite.same h,v.within,recSame v.entry h⟩
theorem reach (r : Fixed p s e) (pc : s.pc=beginAt e)
   (pos : holds s p .pos n) (le : n ≤ e.ys.length) :
   ∃ t,Piece p s t 3∧t.mem=s.mem∧t.getReg .x10=word n ∧
     t.pc=if n < e.ys.length then (if e.xs.length=e.ys.length then word 7640 else word 7740)
       else askAt e:=by
 by_cases eq : e.xs.length=e.ys.length
 · rw [beginAt,if_pos eq] at pc
   rw [if_pos eq,askAt,if_pos eq,← eq]
   exact guard7628 r pc pos (by omega)
 · rw [beginAt,if_neg eq] at pc
   rw [if_neg eq,askAt,if_neg eq]
   exact guard7728 r pc pos le
theorem advanceOne (r : Fixed p s e) (pc : s.pc=beginAt e) (pos : holds s p .pos n)
   (st : Static p s e i) (lt : n < e.ys.length)
   (item : (tapeAt e.xs e.ys)[n]? = some z) :
   ∃ t,Piece p s t 20∧t.pc=(if check p.bits z then hitAt e else beginAt e) ∧
     holds t p .pos (n+1)∧Static p t e i∧Selected p t z:=by
 obtain ⟨v,w,same,reg,ptr⟩:=reach r pc pos lt.le
 rw [if_pos lt] at ptr
 have held:=st.same same
 obtain ⟨id,lim,h⟩:=held
 unfold tapeAt at item
 unfold otherCell at id
 unfold constant at h
 unfold hitAt beginAt
 by_cases eq : e.xs.length=e.ys.length
 · rw [if_pos eq] at id h item ptr
   rw [if_pos eq,if_pos eq]
   rw [List.getElem?_map,Option.map_eq_some_iff] at item
   obtain ⟨x,get,rfl⟩:=item
   obtain ⟨u,q,where_,moved,still,out⟩:=enter7640 (w.transfer r) ptr reg id lim h get
   refine ⟨_,w.trans q,where_,moved,⟨?_,lim,?_⟩,out⟩
   · rw [otherCell,if_pos eq];exact still
   · rw [constant,if_pos eq];exact q.memory.record r.legal h
 · rw [if_neg eq] at id h item ptr
   rw [if_neg eq,if_neg eq]
   rw [List.getElem?_map,Option.map_eq_some_iff] at item
   obtain ⟨y,get,rfl⟩:=item
   obtain ⟨u,q,where_,moved,still,out⟩:=enter7740 (w.transfer r) ptr reg id lim h get
   refine ⟨_,w.trans q,where_,moved,⟨?_,lim,?_⟩,out⟩
   · rw [otherCell,if_neg eq];exact still
   · rw [constant,if_neg eq];exact q.memory.record r.legal h
theorem toHit (p : Plan) (pc : s.pc=hitAt e) :
   ∃ t,Piece p s t 1∧t.pc=word 7856∧t.mem=s.mem:=by
 unfold hitAt at pc
 split at pc
 · exact ⟨_,part7708 pc,rfl,rfl⟩
 · exact ⟨_,part7808 pc,rfl,rfl⟩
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
def Outcome (p : Plan) (s : MachineState) (e : Half) : Prop :=
 match e.q with
 | []=>s.pc=askAt e∧holds s p .pos e.ys.length
 | z::tail=>s.pc=word 7856∧Selected p s z ∧
   ∃ next,holds s p .pos next∧Lane p.bits {e with q:=tail} next
theorem sweep (r : Fixed p s e) (pc : s.pc=beginAt e) (pos : holds s p .pos n)
   (st : Static p s e i) (v : Lane p.bits e n) :
   ∃ t m,Piece p s t m∧m ≤ 20*(e.ys.length-n)+3∧Outcome p t e:=by
 generalize rem : e.ys.length-n=k
 induction k generalizing n s with
 | zero =>
   have done : e.ys.length ≤ n:=by omega
   obtain ⟨t,path,eq,_,atEnd⟩:=reach r pc pos v.bound
   rw [if_neg (Nat.not_lt.mpr done)] at atEnd
   refine ⟨_,_,path,by decide,?_⟩
   rw [Outcome,v.exhausted done]
   exact ⟨atEnd,by rw [show e.ys.length=n from Nat.le_antisymm done v.bound];exact pos.same eq⟩
 | succ k ih =>
   have lt : n < e.ys.length:=by omega
   have ok : n < (tapeAt e.xs e.ys).length:=by rw [v.size];exact lt
   have z:=List.getElem?_eq_getElem ok
   obtain ⟨t,path,where_,moved,st',chosen⟩:=advanceOne r pc pos st lt z
   have step:=v.compare z
   split at step
   · rename_i hit
     rw [if_pos hit] at where_
     obtain ⟨tail,first,lane⟩:=step
     obtain ⟨u,last,endPC,mem⟩:=toHit p where_
     refine ⟨_,_,path.trans last,by omega,?_⟩
     rw [Outcome,first]
     exact ⟨endPC,chosen.same mem,_,moved.same mem,lane⟩
   · rename_i miss
     rw [if_neg miss] at where_
     obtain ⟨_,_,next,cost,done⟩ := ih (path.transfer r) where_ moved st' step (by omega)
     exact ⟨_,_,path.trans next,by omega,done⟩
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
theorem loadCounts (r : Fixed p s e) (pc : s.pc=word 7596) :
   ∃ t,Piece p s t 3∧t.mem=s.mem∧t.getReg .x10=word e.xs.length ∧
     t.pc=if e.xs.length=e.ys.length then word 7608 else word 7712:=by
 have xl:=r.leftBound
 have yl:=r.rightBound
 have one:=part7596 r pc r.lenX (by omega)
 have two:=part7600 (one.transfer r) rfl (one.transfer r).lenY (by omega)
 let w:=see (see s 7596 .x10 e.xs.length) 7600 .x11 e.ys.length
 have three:=part7604 (p:=p) (s:=w) rfl
 have pc' : (calc7604 w).pc = if (word e.xs.length != word e.ys.length) then word 7712 else word 7608 := rfl
 simp only [bne_iff_ne,ne_eq,word_injective (show e.xs.length≤67870 by omega)
   (show e.ys.length≤67870 by omega),ite_not] at pc'
 exact ⟨_,(one.trans two).trans three,rfl,rfl,pc'⟩
theorem zeroTest (r : Fixed p s e) (pc : s.pc=word 7608) (x : s.getReg .x10=word e.xs.length) :
  Piece p s (calc7608 s) 1∧(calc7608 s).pc =
   if e.xs.length=0 then word 7812 else word 7612:=by
 have lim:=r.leftBound
 have d : (calc7608 s).pc=if (s.getReg .x10 == word 0) then word 7812 else word 7612:=rfl
 simp only [x,beq_iff_eq,word_injective (show e.xs.length ≤ 67870 by omega) (show 0≤67870 by decide)] at d
 exact ⟨part7608 pc,d⟩
theorem addrLast (n m : Nat) : word (n+1) + word m + 0xffffffffffffffff#64=word (m+n):=by
 rw [BitVec.add_comm (word (n+1)),BitVec.add_assoc,word_pred]
 unfold word
 rw [BitVec.ofNat_add]
theorem fix7612 (r : Fixed p s e) (pc : s.pc=word 7612) (pos : holds s p .pos i)
   (x : s.getReg .x10=word (n+1)) (eq : e.xs.length=e.ys.length)
   (size : e.ys.length=n+1) :
   ∃ t,Piece p s t 4∧t.pc=beginAt e∧holds t p .pos i∧Static p t e (p.byId+n):=by
 have bound:=r.bankY.fits
 have a:=part7612 r pc r.baseY (by omega)
 let u:=calc7616 (see s 7612 .x11 p.byId)
 have b:=part7616 (p:=p) (s:=see s 7612 .x11 p.byId) rfl
 have id : u.getReg .x10=s.getReg .x10 + word p.byId + 0xffffffffffffffff#64:=rfl
 rw [x,addrLast] at id
 have c:=part7624 ((a.trans b).transfer r) rfl id
 have path:=(a.trans b).trans c
 have prev : holds u p .pos i:=pos.same rfl
 refine ⟨_,path,?_,prev.other r.legal (by decide),⟨?_,by omega,?_⟩⟩
 · rw [beginAt,if_pos eq];rfl
 · rw [otherCell,if_pos eq];exact holds.updated r.legal
 · rw [constant,if_pos eq];exact path.memory.record r.legal (r.bankY.last size)
theorem fix7712 (r : Fixed p s e) (pc : s.pc=word 7712) (pos : holds s p .pos i)
   (x : s.getReg .x10=word (n+1)) (eq : e.xs.length≠e.ys.length)
   (size : e.xs.length=n+1) :
   ∃ t,Piece p s t 4∧t.pc=beginAt e∧holds t p .pos i∧Static p t e (p.bx+n):=by
 have bound:=r.bankX.fits
 have a:=part7712 r pc r.baseX (by omega)
 let u:=calc7716 (see s 7712 .x11 p.bx)
 have b:=part7716 (p:=p) (s:=see s 7712 .x11 p.bx) rfl
 have id : u.getReg .x10=s.getReg .x10 + word p.bx + 0xffffffffffffffff#64:=rfl
 rw [x,addrLast] at id
 have c:=part7724 ((a.trans b).transfer r) rfl id
 have path:=(a.trans b).trans c
 have prev : holds u p .pos i:=pos.same rfl
 refine ⟨_,path,?_,prev.other r.legal (by decide),⟨?_,by omega,?_⟩⟩
 · rw [beginAt,if_neg eq];rfl
 · rw [otherCell,if_neg eq];exact holds.updated r.legal
 · rw [constant,if_neg eq];exact path.memory.record r.legal (r.bankX.last size)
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
theorem cycle (r : Fixed p s e) (pc : s.pc=word 7596)
   (pos : holds s p .pos n) (v : Lane p.bits e n) :
   ∃ t m,Piece p s t m∧m ≤ 20*(e.ys.length-n)+11∧Outcome p t e:=by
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
     rw [Outcome,v.exhausted (by omega),askAt,if_pos eq]
     exact ⟨takePC,by rw [show e.ys.length=n by omega];exact pp⟩
   | succ k =>
     rw [if_neg (by omega)] at takePC
     rw [size] at count
     obtain ⟨u,opened,atLoop,cur,static⟩:=fix7612 b takePC pp count eq (eq.symm.trans size)
     obtain ⟨_,_,end_,cost,exit⟩:=sweep (opened.transfer b) atLoop cur static v
     exact ⟨_,_,((w.trans path).trans opened).trans end_,by omega,exit⟩
 · rw [if_neg eq] at here
   have size:=v.bal.resolve_left eq
   rw [size] at count
   obtain ⟨u,opened,atLoop,cur,static⟩:=fix7712 a here (pos.same mem) count eq size
   obtain ⟨_,_,end_,cost,exit⟩:=sweep (opened.transfer a) atLoop cur static v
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
shrincs_block saveBlock:=run 7464 33
shrincs_block popBlock:=run 7860 13
def save96 (s : MachineState):=saveBlock.res.toState s
def pop96 (s : MachineState):=popBlock.res.toState s
structure Copy96 (b : Nat) (a s : MachineState) : Prop where
 sp : s.getReg .x2=frameAt b 2
 bank : ∀ j,3 ≤ j→ j < 14→ s.getMem (frameAt b j)=a.getReg (frameReg j)
 x26 : s.getReg .x26=a.getReg .x26
 x27 : s.getReg .x27=a.getReg .x27
theorem spill (r : Room .key b) (sp : s.getReg .x2=word (b+112))
   (pc : s.pc=word 7464) : Steps keygenImage s 33 39 (save96 s):=by
 have a:=r.input sp
 have ok : saveBlock.res.obligs s :=
   ⟨a 3 (by decide),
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
 exact block (by unfold placed;decide) saveBlock pc ok
theorem spill_to (r : Room .key b) (sp : s.getReg .x2=word (b+112)) :
   Copy96 b s (save96 s):=by
 refine ⟨r.minus sp 2 (by decide),?_,rfl,rfl⟩
 intro j lo hi
 have w : readMem {} (localKey j) saveBlock.res.st.mem=some (.reg (frameReg j),[]):=by
   interval_cases j <;> rfl
 have src : (localKey j).eval s=frameAt b j:=r.minus sp _ hi
 rw [← src]
 exact saveBlock.res.toState_getMem_of_read s w (by trivial)
theorem spill_away (r : Room .key b) (sp : s.getReg .x2=word (b+112))
  (x : Word) (diff : x.toNat < b+24∨b+112 ≤ x.toNat) :
  (save96 s).getMem x=s.getMem x:=by
 have slots : saveBlock.res.st.mem.map Prod.fst = (List.range' 3 11).map localKey := by rfl
 apply Result.toState_getMem_frame
 intro kv mem
 have m:=List.mem_map_of_mem (f:=Prod.fst) mem
 rw [slots] at m
 obtain ⟨j,hj,e⟩:=List.mem_map.mp m
 rw [List.mem_range'] at hj
 have hi : j < 14:=by omega
 rw [← e,show (localKey j).eval s=frameAt b j from r.minus sp _ hi]
 intro eq
 subst x
 rw [r.addr hi] at diff
 omega
theorem offset (a : Copy96 b s t) (j : Nat) :
  t.getReg .x2 + word (8*j)=frameAt b (j+2):=by
 rw [a.sp,frameAt,frameAt,word,word,word,← BitVec.ofNat_add]
 congr 1
 omega
theorem back96 (r : Room .key b) (a : Copy96 b s t) (pc : t.pc=word 7860) :
   Steps keygenImage t 13 13 (pop96 t):=by
 have ok (j : Nat) (lo : j < 12) : accessValid (t.getReg .x2 + word (8*j)) 8=true:=by
   rw [offset a j];exact r.valid (by omega)
 have valid : popBlock.res.obligs t :=
   ⟨ok 1 (by decide),
    ok 2 (by decide),
    ok 3 (by decide),
    ok 4 (by decide),
    ok 5 (by decide),
    ok 6 (by decide),
    ok 7 (by decide),
    ok 8 (by decide),
    ok 9 (by decide),
    ok 10 (by decide),
    ok 11 (by decide)⟩
 exact block (by unfold placed;decide) popBlock pc valid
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
def Clear (b : Nat) (x : Word):=x.toNat < 15704888∨b + 112 ≤ x.toNat
def Ready (p : Plan) (b : Nat):=Clear b p.xout∧Clear b p.yout
theorem clear_cell (k : Legal p) (h : Ready p b) (c : Changed o) : Clear b (p.loc o):=by
 rcases c with rfl | rfl | rfl
 · exact h.1
 · exact h.2
 · have:=k.id
   left
   simp only [Plan.loc,selfPtr,word,← BitVec.ofNat_add,BitVec.toNat_ofNat]
   rw [Nat.mod_eq_of_lt (by omega : _ < 2^64)]
   omega
theorem frame_disjoint (r : Room .key b) (h : Clear b v) (lo : 3 ≤ j) (hi : j < 14) :
  frameAt b j ≠ alignToDword v:=by
 intro eq
 have k:=congrArg BitVec.toNat eq
 rw [r.addr hi,alignToDword_toNat] at k
 have:=r.low
 have:=r.align
 unfold Clear at h
 omega
theorem Copy96.move (h : Copy96 b a s) (r : Room .key b) (k : Legal p) (c : Ready p b)
   (w : Piece p s t n) : Copy96 b a t :=
 ⟨(w.preserved .x2 (by decide) (by decide) (by decide)).trans h.sp,
  fun j lo hi=>(w.memory.rest _ (fun j ch=>frame_disjoint r (clear_cell k c ch) lo hi)).trans
    (h.bank _ lo hi),
  (w.preserved .x26 (by decide) (by decide) (by decide)).trans h.x26,
  (w.preserved .x27 (by decide) (by decide) (by decide)).trans h.x27⟩
theorem restored (h : Copy96 b a s) (j : Nat) (lo : 3 ≤ j) (hi : j<14) :
  (pop96 s).getReg (frameReg j)=a.getReg (frameReg j):=by
 have k : (pop96 s).getReg (frameReg j)=s.getMem (s.getReg .x2 + word (8*(j-2))):=by
  interval_cases j <;> rfl
 rw [k,offset h,Nat.sub_add_cancel (by omega : 2≤j),h.bank j lo hi]
theorem close (h : Copy96 b a s) (r : Room .key b) (before : a.getReg .x2=word (b+112))
   (pc : s.pc=word 7860) :
   Steps keygenImage s 13 13 (pop96 s)∧Return a (pop96 s) ∧
     (pop96 s).getReg .x10=s.getReg .x10∧(pop96 s).mem=s.mem:=by
 have p : (pop96 s).pc=retPC ((pop96 s).getReg (frameReg 13)):=by rfl
 have sp : (pop96 s).getReg .x2=s.getReg .x2 + word (8*12):=rfl
 refine ⟨back96 r h pc,⟨p.trans (congrArg retPC (restored h 13 (by decide) (by decide))),
   ?_,?_⟩,rfl,rfl⟩
 · rw [sp,offset h,before,frameAt]
 · intro j lo hi
   by_cases a3 : 3≤j
   · exact restored h j a3 hi
   have : j=1∨j=2:=by omega
   rcases this with rfl | rfl
   · exact h.x27
   · exact h.x26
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
structure Args (p : Plan) (s : MachineState) (b : Nat) : Prop where
 sp : s.getReg .x2=word (b+112)
 pc : s.pc=word 7464
 id : s.getReg .x10=word p.id
 x : s.getReg .x11=p.xout
 y : s.getReg .x12=p.yout
def times44 (x : Word):=(((x <<< (32:Nat)) >>> (32:Nat))*44#64)
theorem timesLiteral (i : Nat) (lim : i<512) : times44 (word i)=word (44*i):=by
 have id : ((word i <<< (32:Nat)) >>> (32:Nat))=word i:=by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  simp only [word,BitVec.toNat_ofNat]
  omega
 rw [times44,id,BitVec.mul_comm]
 change word 44 * _=_
 unfold word;rw [BitVec.ofNat_mul]
theorem start_regs (a : Args p s b) (l : Legal p) : Regs p (save96 s):=by
 let double:=(BinOp.w .sll).eval (s.getReg .x10) 1
 have d : double=word (2*p.id):=by
  unfold double;rw [a.id];exact (wordDouble p.id l.id.2).1
 have size:=l.id
 have lptr (m : Nat) :
   times44 double + word (8424808+m)=childPtr p + word m:=by
  rw [d,timesLiteral _ (by omega),childPtr]
  unfold word;rw [← BitVec.ofNat_add,← BitVec.ofNat_add];congr 1;omega
 have self (m : Nat) :
   times44 (s.getReg .x10) + word (8424808+m)=selfPtr p + word m:=by
  rw [a.id,timesLiteral _ (by omega),selfPtr]
  unfold word;rw [← BitVec.ofNat_add,← BitVec.ofNat_add];congr 1;omega
 have root : times44 double + word 8424808=childPtr p:=by
  have h:=lptr 0
  rw [show word 0=0#64 by rfl,BitVec.add_zero] at h
  exact h
 have nxt : double + 1#64=word (2*p.id+1):=by rw [d,word_succ]
 exact ⟨a.y,a.x,d,nxt,root,lptr 28,lptr 20,self 32,self 12,rfl⟩
theorem before (a : Args p s b) (r : Room .key b) (k : Legal p) :
  Steps keygenImage s 33 39 (save96 s)∧(save96 s).pc=word 7596 ∧
   Copy96 b s (save96 s)∧Regs p (save96 s) :=
 ⟨spill r a.sp a.pc,rfl,spill_to r a.sp,start_regs a k⟩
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
shrincs_block leftBody:=run 7812 3
shrincs_block rightBody:=run 7832 3
def childId (p : Plan) (e : Half) :=
 if e.xs.length=e.ys.length then 2*p.id else 2*p.id+1
def resumeAt (e : Half):=if e.xs.length=e.ys.length then word 7824 else word 7844
def nextArg (s : MachineState) (e : Half) :=
 if e.xs.length=e.ys.length then leftBody.res.toState s else rightBody.res.toState s
structure Called (p : Plan) (b : Nat) (e : Half) (s : MachineState) : Prop where
 pc : s.pc=word 10084
 ra : s.getReg .x1=resumeAt e
 sp : s.getReg .x2=frameAt b 2
 id : s.getReg .x10=word (childId p e)
theorem launch (r : Regs p s) (w : Copy96 b a s) (pc : s.pc=askAt e) :
   Steps keygenImage s 3 3 (nextArg s e)∧Called p b e (nextArg s e) ∧
     (nextArg s e).mem=s.mem∧Regs p (nextArg s e)∧Copy96 b a (nextArg s e):=by
 have ok : placed 7812:=by unfold placed; decide
 have ok' : placed 7832 := by unfold placed;decide
 have left:=r.l
 have right:=r.r
 by_cases eq : e.xs.length=e.ys.length
 · rw [askAt,if_pos eq] at pc
   rw [nextArg,if_pos eq]
   refine ⟨block ok leftBody pc (by trivial),⟨rfl,?_,w.sp,?_⟩,rfl,
     ⟨r.y,r.x,r.l,r.r,r.ch,r.nx,r.bx,r.ps,r.ms,r.ds⟩,⟨w.sp,w.bank,w.x26,w.x27⟩⟩
   · rw [resumeAt,if_pos eq];rfl
   · rw [childId,if_pos eq];exact left
 · rw [askAt,if_neg eq] at pc
   rw [nextArg,if_neg eq]
   refine ⟨block ok' rightBody pc (by trivial),⟨rfl,?_,w.sp,?_⟩,rfl,
     ⟨r.y,r.x,r.l,r.r,r.ch,r.nx,r.bx,r.ps,r.ms,r.ds⟩,⟨w.sp,w.bank,w.x26,w.x27⟩⟩
   · rw [resumeAt,if_neg eq];rfl
   · rw [childId,if_neg eq];exact right
theorem Regs.returned (r : Regs p s) (ret : Return s t) : Regs p t :=
 ⟨(ret.saved 12 (by decide) (by decide)).trans r.y,
  (ret.saved 11 (by decide) (by decide)).trans r.x,
  (ret.saved 10 (by decide) (by decide)).trans r.l,
  (ret.saved 9 (by decide) (by decide)).trans r.r,
  (ret.saved 8 (by decide) (by decide)).trans r.ch,
  (ret.saved 7 (by decide) (by decide)).trans r.nx,
  (ret.saved 6 (by decide) (by decide)).trans r.bx,
  (ret.saved 5 (by decide) (by decide)).trans r.ps,
  (ret.saved 4 (by decide) (by decide)).trans r.ms,
  (ret.saved 3 (by decide) (by decide)).trans r.ds⟩
def StackSafe (b : Nat) (s t : MachineState) := ∀ x : Word,b+16 ≤ x.toNat→ t.getMem x=s.getMem x
theorem Copy96.returned (r : Room .key b) (c : Copy96 b a s)
   (ret : Return s t) (stack : StackSafe b s t) : Copy96 b a t:=by
 refine ⟨ret.stack.trans c.sp,?_,(ret.saved 2 (by decide) (by decide)).trans c.x26,
   (ret.saved 1 (by decide) (by decide)).trans c.x27⟩
 intro j lo hi
 rw [stack _ (by rw [r.addr hi];omega),c.bank j lo hi]
theorem Called.back (a : Called p b e s) (ret : Return s t) : t.pc=resumeAt e:=by
 rw [ret.pc,a.ra,resumeAt]
 split <;> rfl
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
theorem afterLeft (s : MachineState) :
  (calc7824 s).pc=if s.getReg .x10=0 then word 7828 else word 7848:=by
 have d : (calc7824 s).pc=if (s.getReg .x10 != 0) then word 7848 else word 7828:=rfl
 simpa only [bne_iff_ne,ne_eq,ite_not] using d
theorem afterRight (s : MachineState) :
  (calc7844 s).pc=if s.getReg .x10=0 then word 7860 else word 7848:=by
 have d : (calc7844 s).pc=if (s.getReg .x10 == 0) then word 7860 else word 7848:=rfl
 simpa only [beq_iff_eq] using d
theorem rejected (p : Plan) (pc : s.pc=resumeAt e) (zero : s.getReg .x10=0) :
   ∃ t m,Piece p s t m∧m≤2∧t.pc=word 7860∧t.getReg .x10=0∧t.mem=s.mem:=by
 unfold resumeAt at pc
 split at pc
 · have k:=afterLeft s
   rw [if_pos zero] at k
   exact ⟨_,_,(part7824 pc).trans (part7828 k),by decide,rfl,zero,rfl⟩
 · have k:=afterRight s
   rw [if_pos zero] at k
   exact ⟨_,_,part7844 pc,by decide,k,zero,rfl⟩
theorem accepted (p : Plan) (pc : s.pc=resumeAt e) (ok : s.getReg .x10≠0) :
   ∃ t,Piece p s t 1∧t.pc=word 7848∧t.mem=s.mem:=by
 unfold resumeAt at pc
 split at pc
 · have k:=afterLeft s
   rw [if_neg ok] at k
   exact ⟨_,part7824 pc,k,rfl⟩
 · have k:=afterRight s
   rw [if_neg ok] at k
   exact ⟨_,part7844 pc,k,rfl⟩
theorem resume {prev : Half} (r : Fixed p s e) (pc : s.pc=resumeAt prev) (ok : s.getReg .x10≠0) :
    ∃ t,Piece p s t 3∧t.pc=word 7596∧holds t p .pos 0:=by
  obtain ⟨a,w,enter,_⟩:=accepted p pc ok
  have reset:=part7848 (w.transfer r) enter (n:=0) rfl
  have end_:=part7852 (p:=p) (s:=writeAt a p .pos 0 7852) rfl
  refine ⟨_,(w.trans reset).trans end_,rfl,?_⟩
  exact (holds.updated (s:=a) (o:=.pos) (n:=0) (f:=7852) r.legal).same rfl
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
abbrev Reply:=Paid.Log × Option VT × St
def demand (h : Hash) (c : Ctx) (l r : Tr) (k i : Nat) (e : Half) : Reply :=
 if e.xs.length=e.ys.length then watch h (nextM c l (k-1) (2*i) e.l)
 else watch h (nextM c r (k-1) (2*i+1) e.r)
def replace (e : Half) (state : St) :=
 if e.xs.length=e.ys.length then {e with l:=state} else {e with r:=state}
def grow (bits : Nat) (e : Half) (state : St) (x : VT) :=
 if e.xs.length=e.ys.length then pushL bits e state x else pushR bits e state x
theorem stop_empty (empty : e.q=[]) (state : St) : (replace e state).q=[]:=by
 unfold replace;split <;> exact empty
theorem stop_go (a : enough l r e fuel) (empty : e.q=[])
   (called : demand h c l r k i e=(events,none,state)) :
   go h c b l r k i fuel e=(events,false,replace e state):=by
 unfold demand at called
 split at called
 · rename_i eq
   rw [left a empty eq,called,replace,if_pos eq]
   simp only [add,List.append_nil]
 · rename_i ne
   rw [right a empty ne,called,replace,if_neg ne]
   simp only [add,List.append_nil]
theorem run_go (a : enough l r e fuel) (empty : e.q=[])
   (called : demand h c l r k i e=(events,some x,state)) :
   go h c b l r k i fuel e=add events (go h c b l r k i (fuel-1) (grow b e state x)):=by
 unfold demand at called
 split at called
 · rename_i eq
   rw [left a empty eq,called,grow,if_pos eq]
 · rename_i ne
   rw [right a empty ne,called,grow,if_neg ne]
theorem progress (a : enough l r e fuel) (v : Lane b e n)
   (called : demand h c l r k i e=(events,some x,state)) :
   fuel-1<fuel∧enough l r (grow b e state x) (fuel-1)∧Lane b (grow b e state x) 0:=by
 unfold demand at called
 split at called
 · rename_i eq
   rw [grow,if_pos eq]
   exact ⟨by have:=next_some called;unfold enough at a;omega,a.left called,v.push_left eq x state⟩
 · rename_i ne
   rw [grow,if_neg ne]
   exact ⟨by have:=next_some called;unfold enough at a;omega,a.right called,v.push_right ne x state⟩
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
structure Store (p : Plan) where
 live : Half→ MachineState→ Prop
 cold : Half→ MachineState→ Prop
 kept : ∀ {e s t},live e s→ Shield p s t→ live e t
 final : ∀ {e s t},cold e s→ t.mem=s.mem→ cold e t
def nextCost (k fee : Nat) (v : Reply) : Prop :=
 match v.2.1 with
 | some _=>fee + 144000 ≤ 500000 * v.1.length
 | none=>fee ≤ 500000 * v.1.length + 145000*k
def budget (k : Nat) (out : Status) : Nat :=
 500000*out.1.length + 144000 + if out.2.1 then 0 else 145000*(k-1)
variable {I : Store p}
def responds (I : Store p) (e : Half) (t : MachineState) (v : Reply) : Prop :=
 match v.2.1 with
 | none=>t.getReg .x10=0∧I.cold (replace e v.2.2) t
 | some x=>t.getReg .x10 ≠ 0 ∧
  Readout p t (grow p.bits e v.2.2 x)∧I.live (grow p.bits e v.2.2 x) t
def Next (I : Store p) (h : Hash) (c : Ctx) (l r : Tr) (k i b : Nat) :=
 ∀ e s,e.q=[]→ Lane p.bits e e.ys.length→
  Called p b e s→ holds s p .pos e.ys.length→ Readout p s e→ I.live e s→
  let v:=demand h c l r k i e
  ∃ t n fee blocks,Walk keygenImage h s t v.1 n fee blocks ∧
   Return s t∧StackSafe b s t∧nextCost (k-1) fee v∧responds I e t v
def delivered (I : Store p) (e : Half) (t : MachineState) : Prop :=
 match e.q with
 | []=>t.getReg .x10=0∧I.cold e t
 | z::tail=>t.getReg .x10=1∧I.live e t∧Readout p t e∧Selected p t z ∧
  ∃ n,holds t p .pos n∧Lane p.bits {e with q:=tail} n
def Completed (I : Store p) (h : Hash) (k : Nat) (a s : MachineState) (out : Status) :=
 ∃ t n fee blocks,Walk keygenImage h s t out.1 n fee blocks ∧
  Return a t∧delivered I out.2.2 t∧fee + 39 ≤ budget k out
structure Active (I : Store p) (a : MachineState) (b : Nat) (e : Half)
  (s : MachineState) (n : Nat) : Prop where
 pc : s.pc=word 7596
 saved : Copy96 b a s
 fixed : Fixed p s e
 pos : holds s p .pos n
 queue : Lane p.bits e n
 live : I.live e s
structure Inside (I : Store p) (a : MachineState) (b : Nat) (e : Half) (s : MachineState) : Prop where
 saved : Copy96 b a s
 fixed : Fixed p s e
 live : I.live e s
theorem Active.force (v : Active I a b e s n) (r : Room .key b) (clr : Ready p b) :
   ∃ t m,Steps keygenImage s m m t∧m ≤ 143671∧Inside I a b e t∧Outcome p t e:=by
 obtain ⟨u,fee,w,lim,done⟩:=cycle v.fixed v.pc v.pos v.queue
 have:=v.fixed.rightBound
 exact ⟨_,_,w.steps,by omega,⟨v.saved.move r v.fixed.legal clr w,w.transfer v.fixed,
   I.kept v.live w.memory⟩,done⟩
theorem Lane.full (v : Lane p.bits e n) (empty : e.q=[]) : Lane p.bits e e.ys.length:=by
 refine ⟨v.bal,le_rfl,?_⟩
 rw [empty,List.drop_eq_nil_of_le v.size.le]
 rfl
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
theorem found {z : Pick} {tail : List Pick} (r : Room .key b) (args : Args p a b)
    (clr : Ready p b) (path : Steps keygenImage s m m t) (cost : m ≤ 143671)
    (inside : Inside I a b e t) (out : Outcome p t e) (pick : e.q=z::tail) :
    Completed I h k a s ([],true,e):=by
  rw [Outcome,pick] at out
  obtain ⟨pc,selected,n,pos,queue⟩:=out
  have extra:=part7856 (p:=p) pc
  have saved:=inside.saved.move r inside.fixed.legal clr extra
  obtain ⟨end_,ret,v,mem⟩:=close saved r args.sp rfl
  have same : (pop96 (calc7856 t)).mem=t.mem:=mem
  refine ⟨_,_,_,_,Walk.ordinary ((path.trans extra.steps).trans end_),ret,?_,?_⟩
  · change delivered I e _
    rw [delivered,pick]
    have w:=Shield.plain p same
    exact ⟨v,I.kept inside.live w,inside.fixed.toReadout.transfer w,selected.same same,n,pos.same same,queue⟩
  · change m+1+13+39 ≤ 144000
    omega
structure Landed (I : Store p) (a : MachineState) (b : Nat) (e : Half)
  (t : MachineState) (res : Reply) : Prop where
 pc : t.pc=resumeAt e
 regs : Regs p t
 saved : Copy96 b a t
 data : responds I e t res
def Stage (I : Store p) (h : Hash) (a : MachineState) (k b : Nat)
  (e : Half) (s : MachineState) (res : Reply) : Prop :=
 ∃ t n fee blocks,Walk keygenImage h s t res.1 n fee blocks ∧
  Landed I a b e t res ∧
  (match res.2.1 with
  | some _=>fee+3 ≤ 500000 * res.1.length
  | none=>fee ≤ 500000 * res.1.length + 145000*(k-1) + 143674)
theorem invokeChild {r' : Tr} (r : Room .key b) (recur : Next I h c l r' k i b)
    (path : Steps keygenImage s m m t) (cost : m ≤ 143671) (inside : Inside I a b e t)
    (out : Outcome p t e) (lane : Lane p.bits e n) (empty : e.q=[]) :
    Stage I h a k b e s (demand h c l r' k i e) := by
  rw [Outcome,empty] at out
  obtain ⟨start,called,mem,regs,save⟩:=launch inside.fixed.toRegs inside.saved out.1
  have shield:=Shield.plain p mem
  obtain ⟨end_,_,fee,_,w,ret,stack,lim,done⟩:=recur e _ empty (lane.full empty) called
    (out.2.same mem) (inside.fixed.toReadout.transfer shield) (I.kept inside.live shield)
  have total:=(Walk.ordinary (path.trans start)).trans w
  rw [List.nil_append] at total
  refine ⟨_,_,_,_,total,⟨called.back ret,regs.returned ret,save.returned r ret stack,done⟩,?_⟩
  unfold nextCost at lim
  split at lim <;> omega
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
theorem stopped (room : Room .key b) (args : Args p a b)
   (k0 : Legal p) (clr : Ready p b) (empty : e.q=[])
   (act : Stage I h a k b e s (events,none,state)) :
   Completed I h k a s (events,false,replace e state):=by
 obtain ⟨u,_,_,_,step,landed,lim⟩:=act
 change _ ≤ 500000*events.length+145000*(k-1)+143674 at lim
 have data : u.getReg .x10=0∧I.cold (replace e state) u:=landed.data
 obtain ⟨v,m,path,bound,pc,zero,mem⟩:=rejected p landed.pc data.1
 have saved:=landed.saved.move room k0 clr path
 obtain ⟨end_,ret,answer,same⟩:=close saved room args.sp pc
 have total:=step.trans (Walk.ordinary (path.steps.trans end_))
 rw [List.append_nil] at total
 refine ⟨_,_,_,_,total,ret,?_,?_⟩
 · change delivered I (replace e state) _
   rw [delivered,stop_empty empty]
   exact ⟨answer.trans zero,I.final data.2 (same.trans mem)⟩
 · simp only [budget,Bool.false_eq_true,if_false]
   omega
theorem continuing (room : Room .key b) (clr : Ready p b)
  (lane : Lane p.bits (grow p.bits e state x) 0)
  (act : Stage I h a k b e s (events,some x,state)) :
  ∃ u m fee nb,Walk keygenImage h s u events m fee nb∧fee ≤ 500000*events.length ∧
   Active I a b (grow p.bits e state x) u 0:=by
 obtain ⟨t,_,_,_,step,landed,lim⟩:=act
 have data : t.getReg .x10≠0∧Readout p t (grow p.bits e state x) ∧
   I.live (grow p.bits e state x) t:=landed.data
 have ready : Fixed p t (grow p.bits e state x):=⟨landed.regs,data.2.1⟩
 obtain ⟨u,path,pc,zero⟩:=resume ready landed.pc data.1
 have total:=step.trans (Walk.ordinary path.steps)
 rw [List.append_nil] at total
 exact ⟨_,_,_,_,total,lim,pc,landed.saved.move room ready.legal clr path,
  path.transfer ready,zero,lane,I.kept data.2.2 path.memory⟩
theorem Completed.prepend {out : Status} (rest : Completed I h k a t out)
    (start : Walk keygenImage h s t events m fee nb) (pay : fee ≤ 500000*events.length) :
    Completed I h k a s (add events out):=by
  obtain ⟨_,_,_,_,path,ret,done,cost⟩:=rest
  refine ⟨_,_,_,_,start.trans path,ret,done,?_⟩
  have join : budget k (add events out)=500000*events.length + budget k out:=by
    change 500000 * (events ++ out.1).length + 144000 + (if out.2.1 then 0 else 145000*(k-1))=_
    simp only [List.length_append,Nat.mul_add,budget,Nat.add_assoc]
  rw [join]
  omega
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
attribute [local irreducible] go demand watch play nextM fillM save96
theorem loopDone (room : Room .key b) (args : Args p a b) (clr : Ready p b)
  (children : Next I h c l r k i b) (current : Active I a b e s n)
  (time : enough l r e fuel) :
  Completed I h k a s (go h c p.bits l r k i fuel e):=by
 induction fuel using Nat.strong_induction_on generalizing s e n with
 | h fuel ih =>
  obtain ⟨t,m,path,price,loaded,outcome⟩:=current.force room clr
  cases q : e.q with
  | cons z tail =>
   rw [hit q]
   exact found room args clr path price loaded outcome q
  | nil =>
   have stage:=invokeChild room children path price loaded outcome current.queue q
   generalize offer : demand h c l r k i e=v at stage
   obtain ⟨calls,answer,st⟩:=v
   cases answer with
   | none =>
    rw [stop_go time q offer]
    exact stopped room args current.fixed.legal clr q stage
   | some x =>
    rw [run_go time q offer]
    obtain ⟨lt,remaining,cur⟩:=progress time current.queue offer
    obtain ⟨_,_,_,_,w,pay,active⟩:=continuing room clr cur stage
    exact (ih _ lt active remaining).prepend w pay
def Filled (I : Store p) (h : Hash) (k : Nat) (s : MachineState) (out : Status) :=
 ∃ t n fee blocks,Walk keygenImage h s t out.1 n fee blocks∧Return s t ∧
  delivered I out.2.2 t∧fee ≤ budget k out
theorem run_fill (room : Room .key b) (args : Args p s b) (clr : Ready p b)
  (children : Next I h c l r k i b) (data : Readout p (save96 s) e)
  (pos : holds (save96 s) p .pos n) (q : Lane p.bits e n) (ok : I.live e (save96 s)) :
  Filled I h k s (go h c p.bits l r k i (l.cap+r.cap) e):=by
 obtain ⟨intro_,pc,saved,regs⟩:=before args room data.legal
 have start : Active I s b e (save96 s) n:=⟨pc,saved,⟨regs,data⟩,pos,q,ok⟩
 obtain ⟨_,_,_,_,step,ret,done,cost⟩:=loopDone room args clr children start (adequate e l r)
 have full:=(Walk.ordinary intro_).trans step
 rw [List.nil_append] at full
 exact ⟨_,_,_,_,full,ret,done,by omega⟩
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
theorem grid_before (m d i : Nat) (a : Tape) (z : Fin 512) (col : Fin 11) (lt : z.val < heap d i) :
   (chart m d i a).grid z col=a.grid z col:=by
 have old : (a.emit d i).grid z col=a.grid z col:=if_neg (Nat.ne_of_lt lt)
 induction m generalizing d i a with
 | zero=>exact old
 | succ m ih =>
   rw [chart]
   split
   · exact old
   · have inner : ∀ i (g : Tape),z.val < heap (d+1) i→
         (chart m (d+1) i g).grid z col=g.grid z col:=by
       intro i g less
       exact ih _ _ _ less (if_neg (Nat.ne_of_lt less))
     rw [inner _ _ (by rw [splitRight];omega),inner _ _ (by rw [splitLeft];omega),old]
theorem grid_top (m d i : Nat) (a : Tape) (z : Fin 512) (col : Fin 11) (eq : z.val=heap d i) :
   (chart m d i a).grid z col=a.record d i col.val:=by
 have old : (a.emit d i).grid z col=a.record d i col.val:=if_pos eq
 have pos : 0 < heap d i:=by
   unfold heap
   have:=Nat.two_pow_pos d
   omega
 cases m with
 | zero=>exact old
 | succ m =>
   rw [chart];split
   · exact old
   · rw [grid_before _ _ _ _ _ _ (by rw [splitRight];omega),
       grid_before _ _ _ _ _ _ (by rw [splitLeft];omega),old]
theorem root_chart (a : Tape) (j : Fin 11) :
  (chart 8 0 0 a).grid 1 j=a.record 0 0 j.val :=
 grid_top _ _ _ _ _ _ (by rfl)
theorem first_chart (a : Tape) (j : Fin 11) :
  (chart 8 0 0 a).grid 2 j=(a.emit 0 0).record 1 0 j.val:=by
 change (chart 7 1 1 (chart 7 1 0 (a.emit 0 0))).grid 2 j=_
 rw [grid_before _ _ _ _ _ _ (by decide)]
 exact grid_top _ _ _ _ _ _ (by rfl)
theorem second_chart (a : Tape) (j : Fin 11) :
  (chart 8 0 0 a).grid 3 j=(chart 7 1 0 (a.emit 0 0)).record 1 1 j.val:=by
 change (chart 7 1 1 (chart 7 1 0 (a.emit 0 0))).grid 3 j=_
 exact grid_top _ _ _ _ _ _ (by rfl)
theorem left_count : Install.total reserve 7 1 0=111765:=by decide +kernel
theorem start_base (a : Tape) (zero : a.base=0) :
  (chart 8 0 0 a).grid 2 5=small 0∧(chart 8 0 0 a).grid 3 5=small 111765:=by
 rw [first_chart,second_chart]
 change a.base+small (reserve 0 0)=small 0 ∧
  (chart 7 1 0 (a.emit 0 0)).base=small 111765
 rw [(chart_count 7 1 0 (a.emit 0 0)).1,left_count]
 change a.base+small (reserve 0 0)=_∧a.base+small (reserve 0 0)+small 111765=_
 rw [zero]
 exact ⟨rfl,rfl⟩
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
structure Protected (p : Plan) (b : Nat) (q : MachineState→ Prop) : Prop where
 scan : ∀ {s t},q s→ Shield p s t→ q t
 calls : ∀ {s t},q s→ StackSafe b s t→ q t
variable {q : MachineState→ Prop}
def keep (I : Store p) (w : Protected p b q) : Store p where
 live e s:=I.live e s∧q s
 cold e s:=I.cold e s∧q s
 kept h m:=⟨I.kept h.1 m,w.scan h.2 m⟩
 final h m:=⟨I.final h.1 m,w.scan h.2 (Shield.plain p m)⟩
theorem Next.retain (child : Next I h c l r k i b) (w : Protected p b q) :
   Next (keep I w) h c l r k i b:=by
 intro e s empty lane pc pos read live
 obtain ⟨t,_,_,_,step,ret,safe,cost,data⟩:=child e s empty lane pc pos read live.1
 refine ⟨_,_,_,_,step,ret,safe,cost,?_⟩
 have survived:=w.calls live.2 safe
 unfold responds at data ⊢
 split at data
 · exact ⟨data.1,data.2,survived⟩
 · exact ⟨data.1,data.2.1,data.2.2,survived⟩
theorem kept_result {end_ : Half} (w : Protected p b q)
    (done : delivered (keep I w) end_ t) : delivered I end_ t∧q t:=by
  unfold delivered at done ⊢
  split at done
  · exact ⟨⟨done.1,done.2.1⟩,done.2.2⟩
  · exact ⟨⟨done.1,done.2.1.1,done.2.2⟩,done.2.1.2⟩
theorem framed (room : Room .key b) (args : Args p s b) (clr : Ready p b)
  (children : Next I h c l r k i b) (data : Readout p (save96 s) e)
  (pos : holds (save96 s) p .pos n) (ready : Lane p.bits e n) (ok : I.live e (save96 s))
  (w : Protected p b q) (seed : q (save96 s)) :
  let out:=go h c p.bits l r k i (l.cap+r.cap) e
  ∃ t n fee blocks,Walk keygenImage h s t out.1 n fee blocks∧Return s t ∧
   delivered I out.2.2 t∧q t∧fee ≤ budget k out:=by
 obtain ⟨end_,_,_,_,path,ret,finished,cost⟩ :=
  run_fill room args clr (children.retain w) data pos ready ⟨ok,seed⟩
 obtain ⟨key,preserved⟩:=kept_result w finished
 exact ⟨_,_,_,_,path,ret,key,preserved,cost⟩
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
def topPlan : Plan:=⟨1,2097152,2097156,0,111765,19⟩
def topState : Half:=⟨St.init (side 0),St.init (side 1),[],[],[]⟩
def newRoot (s : MachineState):=save96 (fillArg s)
theorem top_legal : Legal topPlan :=
 ⟨by decide,by decide,by decide,by decide,by unfold Outside;decide,
   by unfold Outside;decide,by decide⟩
theorem top_ready : Ready topPlan (rootSP .key):=by unfold Ready Clear;decide
theorem top_args (a : Root.Entry s) : Args topPlan s (rootSP .key) :=
 ⟨a.stackEq,a.pc,a.root,a.x,a.y⟩
theorem top_saved (a : Root.Entry s) : Saved (save96 s) :=
 ⟨(spill_away (Room.root .key) (top_args a).sp _ (by decide)).trans a.save.pair,
  (spill_away (Room.root .key) (top_args a).sp _ (by decide)).trans a.save.ret,
  (spill_away (Room.root .key) (top_args a).sp _ (by decide)).trans a.save.abi⟩
theorem top_guard : Protected topPlan (rootSP .key) Saved:=by
 constructor
 · intro s t old pres
   refine ⟨(pres.rest _ ?_).trans old.pair,(pres.rest _ ?_).trans old.ret,
     (pres.rest _ ?_).trans old.abi⟩
   all_goals intro j c;rcases c with rfl | rfl | rfl <;> decide
 · intro s t old pres
   exact ⟨(pres _ (by decide)).trans old.pair,(pres _ (by decide)).trans old.ret,
     (pres _ (by decide)).trans old.abi⟩
attribute [local irreducible] chart side fillArg save96
variable {xs : List Node}
theorem newRoot_grid (a : Root.Entry (fillArg t)) (k : Fin 512) (j : Fin 11) :
  (tape .key (newRoot t)).grid k j=(tape .key t).grid k j:=by
 have low : (alignToDword (cellAt .key k.val j.val)).toNat < rootSP .key + 24:=by
  rw [alignToDword_toNat,cell_pos .key k.isLt j.isLt]
  rw [show (cursorBase .key).toNat=8424808 by rfl,show rootSP .key=16775648 by rfl]
  omega
 have cut:=spill_away (Room.root .key) (top_args a).sp _ (Or.inl low)
 change (newRoot t).getWord32 _=t.getWord32 _
 unfold newRoot MachineState.getWord32
 rw [cut]
 unfold fillArg
 rfl
theorem setup_read (prep : KeyPrepared s xs) (inst : Installed .key s t xs)
   (a : Root.Entry (fillArg t)) : Readout topPlan (newRoot t) topState ∧
     holds (newRoot t) topPlan .pos 0:=by
 have raw (k : Fin 512) (j : Fin 11) :
     (tape .key (newRoot t)).grid k j=(chart 8 0 0 (tape .key s)).grid k j:=by
   rw [newRoot_grid a,inst.tape_eq]
 obtain ⟨bx,byId⟩:=start_base (tape .key s) prep.base
 have lensL:=(raw 2 7).trans (first_chart _ _)
 have lensR:=(raw 3 7).trans (second_chart _ _)
 have mask:=(raw 1 3).trans (root_chart _ _)
 have pos:=(raw 1 8).trans (root_chart _ _)
 refine ⟨⟨top_legal,by exact (show 0 ≤ 7183 by decide),by exact (show 0 ≤ 7183 by decide),
   lensL,lensR,(raw 2 5).trans bx,(raw 3 5).trans byId,mask,?_,?_⟩,pos⟩
 · change Bank 0 _ []
   exact ⟨by decide,by simp⟩
 · change Bank 111765 _ []
   exact ⟨by decide,by simp⟩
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
def residual : Tr→ St→ Nat
 | .tip n,.tip xs=>n-xs.length
 | .join _ n l r,.join xs u v _ _ _=>(n-xs.length) + residual l u + residual r v
 | _,_=>0
def price (l r : Tr) (e : Half):=residual l e.l + residual r e.r
def Charged (h : Hash) (c : Ctx) (l : Tr) (k i : Nat) :=
 ∀ s, let ret := watch h (nextM c l k i s)
      ret.1.length + residual l ret.2.2 ≤ residual l s
def Bound (l r : Tr) (e : Half) (out : Status) :=
 out.1.length + price l r out.2.2 ≤ price l r e
theorem hit_zero (l r : Tr) (e : Half) (v : Bool) : Bound l r e ([],v,e):=by
 simp only [Bound,List.length_nil,Nat.zero_add,le_refl]
theorem payL (credit : events.length + residual l state ≤ residual l e.l) :
   Bound l r e (events,false,{e with l:=state}) ∧
   (∀ y out,Bound l r (pushL b e state y) out→ Bound l r e (add events out)):=by
 simp only [Bound,price,pushL,add,List.length_append]
 constructor
 · omega
 · intro y out a; omega
theorem payR (credit : events.length + residual r state ≤ residual r e.r) :
   Bound l r e (events,false,{e with r:=state}) ∧
   (∀ y out,Bound l r (pushR b e state y) out→ Bound l r e (add events out)):=by
 simp only [Bound,price,pushR,add,List.length_append]
 constructor
 · omega
 · intro y out a; omega
theorem fill_charge (L : Charged h c l (k-1) (2*i))
   (R : Charged h c r (k-1) (2*i+1)) (b fuel : Nat) (e : Half) :
   Bound l r e (go h c b l r k i fuel e):=by
 induction fuel generalizing e with
 | zero=>rw [go,fillM,watch_pure];exact hit_zero ..
 | succ n ih =>
   cases empty : e.q with
   | cons z tail=>rw [hit empty];exact hit_zero ..
   | nil =>
     rw [go,fillM,empty,if_neg (by decide)]
     split
     · rw [watch_bind]
       have a:=L e.l
       generalize watch h (nextM c l (k-1) (2*i) e.l)=v at a ⊢
       obtain ⟨cost,opt,u⟩:=v
       change cost.length + residual l u ≤ residual l e.l at a
       obtain ⟨no,yes⟩:=payL (r:=r) (b:=b) a
       cases opt with
       | none=>simpa only [watch_pure,List.append_nil,empty] using no
       | some z=>exact yes z _ (ih _)
     · rw [watch_bind]
       have a:=R e.r
       generalize watch h (nextM c r (k-1) (2*i+1) e.r)=v at a ⊢
       obtain ⟨cost,opt,u⟩:=v
       change cost.length + residual r u ≤ residual r e.r at a
       obtain ⟨no,yes⟩:=payR (l:=l) (b:=b) a
       cases opt with
       | none=>simpa only [watch_pure,List.append_nil,empty] using no
       | some z=>exact yes z _ (ih _)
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
def Simple (h : Hash) (c : Ctx) :=
 ∀ k i n x y,(watch h (c.ask k i n x y)).1.length=1
theorem next_charge (ask : Simple h c) (t : Tr) (k i : Nat) : Charged h c t k i:=by
 unfold Simple at ask
 induction t generalizing k i with
 | tip n =>
   intro s
   cases s with
   | join =>
     rw [nextM,watch_pure] <;> simp
   | tip xs =>
     rw [nextM]
     split
     · simp only [watch_bind,watch_pure,List.append_nil,ask,residual,List.length_append,
         List.length_singleton]
       omega
     · rw [watch_pure];simp
 | join b n l r ihl ihr =>
   intro s
   cases s with
   | tip =>
     rw [nextM,watch_pure] <;> simp
   | join xs u v X Y q =>
     rw [nextM]
     split
     · have a:=fill_charge (ihl (k-1) (2*i)) (i:=i) (k:=k) (ihr (k-1) (2*i+1)) b
         (l.cap+r.cap) ⟨u,v,X,Y,q⟩
       rw [watch_bind]
       unfold go at a
       generalize watch h (fillM ..)=result at a ⊢
       obtain ⟨calls,flag,l',r',X',Y',q'⟩:=result
       simp only [Bound,price] at a
       cases flag <;> cases q' <;>
         simp only [watch_bind,watch_pure,List.append_nil,ask,residual,List.length_append,
           List.length_singleton] <;> omega
     · rw [watch_pure];simp
def capacity : Tr→ Nat
 | .tip q=>q
 | .join _ n l r=>n + capacity l + capacity r
theorem residual_init (t : Tr) : residual t (St.init t)=capacity t:=by
 induction t <;> simp_all only [St.init,residual,capacity,List.length_nil,Nat.sub_zero]
theorem initial_count (ask : Simple h c) (l r : Tr) :
  (watch h (initialFill c l r)).1.length ≤ capacity l + capacity r:=by
 have a:=fill_charge (k:=9) (i:=0) (next_charge ask l 8 0) (next_charge ask r 8 1) 19
  (l.cap+r.cap) ⟨St.init l,St.init r,[],[],[]⟩
 rw [Bound] at a
 have lim:=(Nat.le_add_right _ _).trans a
 simp only [price,residual_init] at lim
 exact lim
theorem top_count : capacity (side 0) + capacity (side 1)=67870:=by decide +kernel
theorem front_length (h : Hash) (xs : List Node) : (front h xs).1.length ≤ 67870:=by
 have ask : Simple h (context xs):=by intro k i n x y; rfl
 rw [← top_count]
 exact initial_count ask _ _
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
variable {xs : List Node} {T : Store topPlan}
attribute [local irreducible] side go picked play watch fillM nextM demand context front chart save96 fillArg
theorem top_eq (h : Hash) (xs : List Node) :
  go h (context xs) topPlan.bits (side 0) (side 1) 9 0
   ((side 0).cap + (side 1).cap) topState=front h xs:=(root_go h xs).symm
theorem top_budget (h : Hash) (xs : List Node) :
  budget 9 (front h xs) ≤ 33936304000:=by
 have:=front_length h xs
 unfold budget
 split <;> omega
def FilledRoot (T : Store topPlan) (h : Hash) (xs : List Node) (s : MachineState) :=
 ∃ t n fee blocks,Walk keygenImage h s t (front h xs).1 n fee blocks ∧
  ReturnAt t 6304∧delivered T (front h xs).2.2 t∧fee ≤ 33936304000
theorem run_root (prep : KeyPrepared s xs) (inst : Installed .key s t xs)
   (entry : Root.Entry (fillArg t)) (initial : T.live topState (newRoot t))
   (children : Next T h (context xs) (side 0) (side 1) 9 0 (rootSP .key)) :
   FilledRoot T h xs (fillArg t):=by
 obtain ⟨read,pos⟩:=setup_read prep inst entry
 have lane : Lane topPlan.bits topState 0:=start _ _ _
 have complete:=framed (Room.root .key) (top_args entry) top_ready children read pos lane
   initial top_guard (top_saved entry)
 rw [top_eq] at complete
 obtain ⟨last,_,_,_,w,ret,done,save,fee⟩:=complete
 have pc:=ret.pc
 rw [entry.ra] at pc
 refine ⟨_,_,_,_,w,⟨⟨ret.stack.trans entry.stackEq,?_,?_⟩,save,pc⟩,done,
   fee.trans (top_budget h xs)⟩
 · exact (ret.saved 12 (by decide) (by decide)).trans entry.left
 · exact (ret.saved 11 (by decide) (by decide)).trans entry.right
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
variable {xs : List Node} {T : Store topPlan}
attribute [local irreducible] side go picked play watch fillM nextM demand context front batchM
def afterEmpty (T : Store topPlan) (h : Hash) (c : Ctx) (l r : Tr) (e : Half) :=
 let L:=watch h (batchM c l 8 0 e.l)
 let R:=watch h (batchM c r 8 1 e.r)
 ∀ v,e.q=[]→ ReturnAt v 6304→ v.getReg .x10=0→ T.cold e v→
  ∃ u t i d b j f k,
   Walk keygenImage h (batchLeft v) u L.1 i d b∧ReturnAt u 6320 ∧
   Walk keygenImage h (batchRight u) t R.1 j f k∧Fallback t L.2.2 R.2.2 ∧
   d+f ≤ 33992696904
def Batches (T : Store topPlan) (h : Hash) (xs : List Node) :=
 afterEmpty T h (context xs) (side 0) (side 1) (front h xs).2.2
theorem price_pair {d f : Nat} (stored : Fallback s X Y) (L : fee ≤ 33936304000)
    (B : d+f ≤ 33992696904) :
    7+fee+(4+d+3+f+rowCap X Y)+Finish.tailFee (finalPair X Y) ≤ allowed:=by
  have bound:=Nat.mul_le_mul stored.leftBound
    (Nat.add_le_add_left (Nat.mul_le_mul_left 13 stored.rightBound) 18)
  have tail : Finish.tailFee (finalPair X Y) ≤ 37:=by cases finalPair X Y <;> simp only [Finish.tailFee] <;> decide
  unfold rowCap allowed
  omega
theorem finish (back : afterEmpty T h c l r e) (ret : ReturnAt s 6304) (done : delivered T e s)
   (lim : fee ≤ 33936304000) : Await h c l r e s (7+fee):=by
 unfold Await
 unfold delivered at done
 cases eq : e.q with
 | nil =>
   rw [eq] at done
   obtain ⟨_,_,_,_,_,_,_,_,l,rt,r,stored,fees⟩:=back s eq ret done.1 done.2
   exact ⟨done.1,_,_,_,_,_,_,_,_,l,rt,r,stored,price_pair stored lim fees⟩
 | cons z tail =>
   rw [eq] at done
   obtain ⟨ans,_,_,sel,_⟩:=done
   refine ⟨?_,sel.left,sel.right,?_⟩
   · rw [ans];decide
   · unfold allowed;omega
theorem root_calls (ready : FilledRoot T h xs s) (back : Batches T h xs) : CallsAt h xs s:=by
 obtain ⟨v,i,fee,b,w,ret,done,lim⟩:=ready
 exact ⟨v,i,fee,b,w,ret,finish back ret done lim⟩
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
attribute [local irreducible] scanImage
open A156.KG.Install
open A156.KG.Root
open A156.Frozen hiding small
variable {s t u : MachineState} {k j d i b : Nat}
variable {x y : Frozen.VT} {X Y : List Frozen.VT}
def machine : List (BitVec 32) := [
  0xf3010113, 0x0c113423, 0x0c813023, 0x0a913c23, 0x0b213823, 0x02051593, 0x00b00613, 0x02261613,
  0x02c5b4b3, 0x00809637, 0xd6860613, 0x009604b3, 0x01c4a683, 0x0104a703, 0x00e69663, 0x00000513,
  0x3c00006f, 0x0205d913, 0x02c00593, 0x02b90733, 0x00e60633, 0x00862583, 0x01c48413, 0x1e058263,
  0x0004a503, 0x008095b7, 0xd6858593, 0x00e58733, 0x00472583, 0x00153613, 0x00159793, 0xfff60613,
  0x09c67613, 0x00c78633, 0x02061793, 0x0207d793, 0x01800813, 0x030787b3, 0x002008b7, 0x00888893,
  0x00f887b3, 0x00160613, 0x02061613, 0x02065613, 0x03060633, 0x00c88633, 0x0007b803, 0x0087b883,
  0x0107b783, 0x01063283, 0x00063303, 0x00863603, 0x0017f793, 0x00129293, 0x0022f293, 0x00f2e7b3,
  0x02879793, 0x03459593, 0x0245d593, 0x03b51513, 0x01f55513, 0x03969293, 0x0182d293, 0x00556533,
  0x00b56533, 0x000035b7, 0x3005859b, 0x00b56533, 0x00a7e533, 0x02a13823, 0x02013c23, 0x05013023,
  0x05113423, 0x04613823, 0x04c13c23, 0x06013023, 0x06013423, 0x03010513, 0x04000593, 0x01010613,
  0x00000293, 0x00000073, 0x00042503, 0x01472783, 0x00150593, 0x00b42023, 0x00f50533, 0x02051813,
  0x01b85513, 0x00202637, 0x02013703, 0x010008b7, 0xfb08b283, 0x6a860893, 0x00a88533, 0x00275613,
  0x02563633, 0x00165613, 0x09c00293, 0x01813303, 0x02560633, 0x40c7073b, 0x01013603, 0x00831313,
  0x00835293, 0x03871713, 0x00e2e733, 0x00c53023, 0x00e53423, 0x00053823, 0x00d52c23, 0xfff00693,
  0x00d52e23, 0x00f586bb, 0x00100513, 0x22d7fa63, 0x00000513, 0x02079793, 0x0207d293, 0x02085313,
  0x02069693, 0x0206d693, 0x00128793, 0x00529293, 0x01128833, 0x01080813, 0x406008b3, 0x00100293,
  0x01c0006f, 0x00d7b533, 0x00154513, 0xfff5859b, 0x00178793, 0x02080813, 0x1e058263, 0x00f88333,
  0xfe5302e3, 0xff083303, 0xfcc31ee3, 0xff883303, 0xfce31ae3, 0x00083303, 0xfc0316e3, 0x1c00006f,
  0x00c10593, 0x00810613, 0xfffff097, 0x37c080e7, 0x1a050863, 0x00c16703, 0x00816783, 0x00571513,
  0x002025b7, 0x6a858693, 0x00a68533, 0x00579593, 0x00b685b3, 0x00053603, 0x00853803, 0x01053503,
  0x0005b883, 0x0085b283, 0x0105b583, 0x02c00313, 0x02690333, 0x008093b7, 0xd6838393, 0x00638333,
  0x0004a383, 0x00432e03, 0x00157513, 0x00159593, 0x0025f593, 0x00a5e533, 0x02851513, 0x034e1e13,
  0x024e5593, 0x03b39393, 0x01f3d393, 0x0075e5b3, 0x000033b7, 0x3003839b, 0x0075e5b3, 0x00a5e533,
  0x02a13823, 0x02013c23, 0x04c13023, 0x05013423, 0x05113823, 0x04513c23, 0x06013023, 0x06013423,
  0x03010513, 0x04000593, 0x01010613, 0x00000293, 0x00000073, 0x00042503, 0x01432883, 0x00150593,
  0x00b42023, 0x01150533, 0x02051293, 0x02013503, 0x01000637, 0xfb063603, 0x01b2d813, 0x01068333,
  0x00255813, 0x02c83633, 0x00165613, 0x09c00813, 0x01813383, 0x03060633, 0x40c5053b, 0x01013603,
  0x00839393, 0x0083d813, 0x03851513, 0x00a86833, 0x00c33023, 0x01033423, 0x00033823, 0x00e32c23,
  0x00f32e23, 0x0115873b, 0x00100513, 0x06e8fa63, 0x00000513, 0x02089893, 0x0208d893, 0x0202d293,
  0x02071713, 0x02075713, 0x00188793, 0x00589893, 0x00d886b3, 0x01068693, 0x405008b3, 0x00100293,
  0x01c0006f, 0x00e7b533, 0x00154513, 0xfff5859b, 0x00178793, 0x02068693, 0x02058263, 0x00f88333,
  0xfe5302e3, 0xff06b303, 0xfcc31ee3, 0xff86b303, 0xfd031ae3, 0x0006b303, 0xfc0316e3, 0x00157513,
  0x0c813083, 0x0c013403, 0x0b813483, 0x0b013903, 0x0d010113, 0x00008067]
theorem page : CodeAt keygenImage (word 10084) machine := by
  have e : machine = Site.key.chunk 10084 262 := by unfold machine; rfl
  refine ⟨by decide,by decide,by decide,?_⟩
  rw [e]
  exact List.take_prefix ..
def cut (p : Nat) := machine.drop ((p-10084)/4)
def placed (p : Nat) := 10084 ≤ p ∧ p<11132 ∧ p%4=0
theorem placed.atPC {p : Nat} (a : placed p) : CodeAt keygenImage (word p) (cut p) := by
  have len : machine.length = 262 := rfl
  have cap : (cut p).length ≤ 262 := by unfold cut;rw [List.length_drop];omega
  unfold placed at a
  have pc : (word p).toNat = p := by rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega,by omega,by omega,?_⟩
  rw [pc,show (p-4096)/4 = ((word 10084).toNat-4096)/4 + (p-10084)/4 by
    rw [show (word 10084).toNat=10084 by rfl];omega,← List.drop_drop]
  obtain ⟨ys,e⟩ := page.2.2.2
  rw [← e,List.drop_append]
  exact List.prefix_append _ _
def raw (p : Nat) := (cut p).head?.bind singleOp
variable {p n c : Nat} {op : Micro} {res : Result}
theorem instruction (a : placed p) (e : raw p = some (op,c))
    (pc : s.pc = word p) (r : op.exec s = some t) : Steps keygenImage s 1 c t := by
  have site := a.atPC
  unfold raw at e
  cases shape : cut p with
  | nil => rw [shape] at e;contradiction
  | cons w l =>
    rw [shape] at site e
    have read := site.fetch s pc
    simp only [List.head?_cons,Option.bind_some,singleOp] at e
    cases h : decodeInstruction w with
    | none => rw [h] at e; contradiction
    | some ins =>
      rw [h] at read e
      cases hc : classify ins with
      | none => simp [hc] at e
      | some m =>
        simp only [Option.bind_some,hc,Option.map_some,Option.some.injEq,Prod.mk.injEq] at e
        obtain ⟨rfl,rfl⟩ := e
        exact (Steps.step read ((classify_sound hc s).trans r) (.refl _)).of_eq rfl (Nat.add_zero _)
def run (p n : Nat) := symRun {} (cut p) (word p) n
theorem block (a : placed p) (e : run p n = some res)
    (pc : s.pc = word p) (ok : res.obligs s) :
    Steps keygenImage s res.steps res.cycles (res.toState s) :=
  symRun_sound e a.atPC s pc ok
end A156.KG.Child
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
structure Space (b : Nat) : Prop where
 low : 15704888 ≤ b
 above : Room .key (b+96)
structure Saved (b : Nat) (a s : MachineState) : Prop where
 sp : s.getReg .x2=word b
 bank : ∀ j,10 ≤ j→ j < 14→ s.getMem (frameAt (b+96) j)=a.getReg (frameReg j)
 pass : ∀ j,0 < j→ j < 10→ s.getReg (frameReg j)=a.getReg (frameReg j)
shrincs_block first:=run 10084 12
shrincs_block last:=run 11108 6
def push (a : MachineState):=first.res.toState a
def pop (s : MachineState):=last.res.toState s
theorem entrance (r : Space b) (sp : a.getReg .x2=word (b+208))
  (pc : a.pc=word 10084) : Steps keygenImage a 12 15 (push a):=by
 have q:=r.above.input sp
 have ok : first.res.obligs a :=
  ⟨q 10 (by decide),q 11 (by decide),q 12 (by decide),q 13 (by decide)⟩
 exact block (by unfold placed;decide) first pc ok
theorem record (r : Space b) (sp : a.getReg .x2=word (b+208)) :
   Saved b a (push a):=by
 refine ⟨?_,?_,?_⟩
 · change a.getReg .x2 + 0xffffffffffffff30#64=word b
   rw [sp,word,BitVec.ofNat_add,BitVec.add_assoc]
   exact BitVec.add_zero _
 · intro j lo hi
   have w : readMem {} (localKey j) first.res.st.mem=some (.reg (frameReg j),[]):=by
     interval_cases j <;> rfl
   have src : (localKey j).eval a=frameAt (b+96) j:=r.above.minus sp _ hi
   rw [← src]
   exact first.res.toState_getMem_of_read a w (by trivial)
 · intro j lo hi
   interval_cases j <;> rfl
theorem untouched (r : Space b) (sp : a.getReg .x2=word (b+208))
  (x : Word) (diff : x.toNat < b+176∨b+208 ≤ x.toNat) :
  (push a).getMem x=a.getMem x:=by
 have slots : first.res.st.mem.map Prod.fst = (List.range' 10 4).map localKey := by rfl
 apply Result.toState_getMem_frame
 intro kv mem
 have m:=List.mem_map_of_mem (f:=Prod.fst) mem
 rw [slots] at m
 obtain ⟨j,hj,e⟩:=List.mem_map.mp m
 rw [List.mem_range'] at hj
 have hi : j < 14:=by omega
 rw [← e,show (localKey j).eval a=frameAt (b+96) j from r.above.minus sp _ hi]
 intro eq
 subst x
 rw [r.above.addr hi] at diff
 omega
theorem Saved.off (h : Saved b a s) (j : Nat) :
  s.getReg .x2 + word (96+8*j)=frameAt (b+96) j:=by
 rw [h.sp,frameAt,word,word,word,← BitVec.ofNat_add,Nat.add_assoc]
theorem Saved.read (h : Saved b a s) (j : Nat) (lo : 10 ≤ j) (hi : j<14) :
  (pop s).getReg (frameReg j)=a.getReg (frameReg j):=by
 have k : (pop s).getReg (frameReg j)=s.getMem (s.getReg .x2 + word (96+8*j)):=by
  interval_cases j <;> rfl
 rw [k,h.off,h.bank j lo hi]
theorem exit (r : Space b) (sp : a.getReg .x2=word (b+208)) (h : Saved b a s)
   (pc : s.pc=word 11108) :
   Steps keygenImage s 6 6 (pop s)∧Return a (pop s) ∧
     (pop s).getReg .x10=s.getReg .x10∧(pop s).mem=s.mem:=by
 have ok (j : Nat) (lo : j < 14) :
     accessValid (s.getReg .x2 + word (96+8*j)) 8=true:=by
   rw [h.off];exact r.above.valid lo
 have valid : last.res.obligs s :=
   ⟨ok 10 (by decide),ok 11 (by decide),ok 12 (by decide),ok 13 (by decide)⟩
 have p : (pop s).pc=retPC ((pop s).getReg (frameReg 13)):=by rfl
 have x2 : (pop s).getReg .x2=s.getReg .x2 + word 208:=rfl
 refine ⟨block (by unfold placed;decide) last pc valid,⟨p.trans
   (congrArg retPC (h.read 13 (by decide) (by decide))),?_,?_⟩,rfl,rfl⟩
 · rw [x2,h.sp,sp,word,word,word,BitVec.ofNat_add]
 · intro j lo hi
   by_cases high : 10≤j
   · exact h.read j high hi
   have small : j<10:=by omega
   have q : (pop s).getReg (frameReg j)=s.getReg (frameReg j):=by interval_cases j <;> rfl
   exact q.trans (h.pass j lo small)
end A156.KG.Child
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
variable {m : Nat} {rd rs : Reg} {δ : Word} {l : LoadKind}
def ptr (k : Nat):=cursorBase .key + word (44*k)
theorem field (k j : Nat) : ptr k + word (4*j)=cellAt .key k j:=by
 unfold ptr cellAt word
 rw [BitVec.ofNat_add,BitVec.ofNat_add,BitVec.ofNat_toNat]
 rfl
theorem smallWord (n : Nat) (lim : n < 2^31) :
  (small n).signExtend 64=word n∧(small n).setWidth 64=word n:=by
 have widen : (small n).setWidth 64=word n:=by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,word,small,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
   Nat.mod_eq_of_lt (show n<2^32 by omega)]
 have e : (small n).msb=false:=by
  rw [BitVec.msb_eq_decide,small,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show n<2^32 by omega)]
  apply decide_eq_false;omega
 exact ⟨by rw [BitVec.signExtend_eq_setWidth_of_msb_false e,widen],widen⟩
theorem access32 (hk : k<512) (hj : j<11) : accessValid (cellAt .key k j) 4=true:=by
 simp only [accessValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq,cell_pos .key hk hj]
 change 8424808+44*k+4*j+4 ≤ 16777216∧(8424808+44*k+4*j)%4=0
 omega
theorem load (a : placed m) (code : raw m=some (.load l rd rs δ,1))
   (pc : s.pc=word m) (atAddr : s.getReg rs + δ = v)
   (safe : accessValid v 4=true) (contents : s.getWord32 v=small n)
   (cap : n < 2^31) (lw : l=.w∨l=.wu) :
   Steps keygenImage s 1 1 (Fill.see s m rd n):=by
 have out : l.read s v=word n:=by
   rcases lw with rfl | rfl
   · rw [LoadKind.read,contents];exact (smallWord n cap).1
   · rw [LoadKind.read,contents];exact (smallWord n cap).2
 have width : l.width=4:=by rcases lw with rfl | rfl <;> rfl
 apply instruction a code pc
 rw [Micro.exec,atAddr,width,safe,if_pos rfl,out,pc,show word m + 4=word (m+4) by
   unfold word;rw [BitVec.ofNat_add];rfl]
 rfl
theorem branch_read (a : placed m) (code : raw m=some (.load .w rd rs (word (4*j)),1))
  (pc : s.pc=word m) (base : s.getReg rs=ptr k) (hk : k<512) (hj : j<11)
  (contents : cursorField s k j=small n) (cap : n < 2^31) :
  Steps keygenImage s 1 1 (Fill.see s m rd n) :=
 load a code pc (by rw [base,field]) (access32 hk hj) contents cap (.inl rfl)
theorem pushed_read (r : Space b) (sp : a.getReg .x2=word (b+208))
  (hk : k<512) (hj : j<11) :
  cursorField (push a) k j=cursorField a k j:=by
 have:=cell_align .key hk hj
 have:=r.low
 unfold cursorField MachineState.getWord32
 rw [untouched r sp _ (by left;omega)]
theorem pushed_id (ck : Nodes.Valid d i) (id : a.getReg .x10=word (heap d i)) :
  (push a).getReg .x9=ptr (heap d i) ∧
  (push a).getReg .x11=word (heap d i) <<< (32:Nat) ∧
  (push a).getReg .x12=cursorBase .key:=by
 have x : (push a).getReg .x9 =
   rv64_mulhu (a.getReg .x10 <<< (32:Nat)) 188978561024#64 + cursorBase .key:=by rfl
 rw [x,id,ck.scaled,BitVec.add_comm]
 exact ⟨rfl,by rw [← id];rfl,rfl⟩
end A156.KG.Child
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
variable {m : Nat}
structure Start (b d i n m : Nat) (a : MachineState) : Prop where
 room : Space b
 pc : a.pc=word 10084
 sp : a.getReg .x2=word (b+208)
 id : a.getReg .x10=word (heap d i)
 valid : Nodes.Valid d i
 seen : cursorField a (heap d i) 7=small n
 cap : cursorField a (heap d i) 4=small m
 le : n ≤ m
 max : m ≤ 7183
shrincs_block compareLen:=run 10140 1
shrincs_block noMore:=run 10144 2
def two (a : MachineState) (n m : Nat) :=
 Fill.see (Fill.see (push a) 10132 .x13 n) 10136 .x14 m
def gate (a : MachineState) (n m : Nat):=compareLen.res.toState (two a n m)
theorem test (v : Start b d i n m a) :
   Steps keygenImage a 15 18 (gate a n m)∧Saved b a (gate a n m) ∧
   (gate a n m).pc=(if n=m then word 10144 else word 10152):=by
 have ld:=v.le
 have lim:=v.max
 have h:=v.valid.bound.1
 have first:=entrance v.room v.sp v.pc
 have pos:=(pushed_id v.valid v.id).1
 have len:=branch_read (s:=push a) (j:=7) (k:=heap d i) (m:=10132) (rd:=.x13) (rs:=.x9) (n:=n)
   (by unfold placed;decide) rfl rfl pos h (show 7<11 by decide)
   ((pushed_read v.room v.sp h (by decide)).trans v.seen) (by omega)
 have cap:=branch_read (s:=Fill.see (push a) 10132 .x13 n)
   (j:=4) (k:=heap d i) (m:=10136) (rd:=.x14) (rs:=.x9) (n:=m)
   (by unfold placed;decide) rfl rfl pos h (show 4<11 by decide)
   ((pushed_read v.room v.sp h (by decide)).trans v.cap) (by omega)
 have br:=block (s:=two a n m) (by unfold placed;decide) compareLen rfl (by trivial)
 have save:=record v.room v.sp
 have how : (gate a n m).pc=if !(word n == word m) then word 10152 else word 10144:=by rfl
 refine ⟨((first.trans len).trans cap).trans br,⟨save.sp,save.bank,?_⟩,?_⟩
 · intro j lo hi
   have eq : (gate a n m).getReg (frameReg j)=(push a).getReg (frameReg j):=by
     interval_cases j <;> rfl
   exact eq.trans (save.pass j lo hi)
 · rw [how]
   have id:=Root.word_injective (show n≤67870 by omega) (show m≤67870 by omega)
   by_cases eq : n=m
   · rw [if_pos eq,eq,beq_self_eq_true];rfl
   · rw [if_neg eq,beq_eq_false_iff_ne.mpr (id.not.mpr eq)];rfl
def reject (s : MachineState):=pop (noMore.res.toState s)
theorem stop (save : Saved b a s) (sp : a.getReg .x2=word (b+208))
  (r : Space b) (pc : s.pc=word 10144) :
  Steps keygenImage s 8 8 (reject s)∧Return a (reject s) ∧
   (reject s).getReg .x10=0∧(reject s).mem=s.mem:=by
 have z:=block (by unfold placed;decide) noMore pc (by trivial)
 have w : Saved b a (noMore.res.toState s):=by
  refine ⟨save.sp,save.bank,?_⟩
  intro j lo hi
  have eq : (noMore.res.toState s).getReg (frameReg j)=s.getReg (frameReg j):=by
   interval_cases j <;> rfl
  exact eq.trans (save.pass j lo hi)
 obtain ⟨q,ret,value,mem⟩:=exit r sp w rfl
 exact ⟨z.trans q,ret,value,mem⟩
theorem exhausted (v : Start b d i n n a) :
  Steps keygenImage a 23 26 (reject (gate a n n))∧Return a (reject (gate a n n)) ∧
   (reject (gate a n n)).getReg .x10=0 ∧
   ∀ x : Word,x.toNat<b+176∨b+208 ≤ x.toNat→
    (reject (gate a n n)).getMem x=a.getMem x:=by
 obtain ⟨p,save,pc⟩:=test v
 rw [if_pos rfl] at pc
 obtain ⟨q,ret,value,mem⟩:=stop save v.sp v.room pc
 refine ⟨p.trans q,ret,value,?_⟩
 intro x safe
 have same : (reject (gate a n n)).mem=(push a).mem:=mem
 rw [MachineState.getMem,same]
 exact untouched v.room v.sp x safe
end A156.KG.Child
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
variable {m : Nat}
shrincs_block scaleId:=run 10152 4
shrincs_block choose:=run 10172 2
structure Mark (d i : Nat) (s : MachineState) : Prop where
 x9 : s.getReg .x9=ptr (heap d i)
 x8 : s.getReg .x8=cellAt .key (heap d i) 7
 x18 : s.getReg .x18=word (heap d i)
structure Picked (a : MachineState) (b d i n f : Nat) (s : MachineState) : Prop
  extends Saved b a s,Mark d i s where
 pc : s.pc=if f=0 then word 10660 else word 10180
 x10 : s.getReg .x10=word (heap d i)
 x13 : s.getReg .x13=word n
 x14 : s.getReg .x14=word (44*heap d i)
 mem : s.mem=(push a).mem
def pick (s : MachineState) (f : Nat) :=
 choose.res.toState (Fill.see (scaleId.res.toState s) 10168 .x11 f)
theorem dispatch (save : Saved b a s) (pc : s.pc=word 10152)
   (h : Nodes.Valid d i) (x9 : s.getReg .x9=ptr (heap d i))
   (x10 : s.getReg .x10=word (heap d i)) (x11 : s.getReg .x11=word (heap d i) <<< (32:Nat))
   (x12 : s.getReg .x12=cursorBase .key) (x13 : s.getReg .x13=word n)
   (mem : s.mem=(push a).mem) (f : Nat) (smallF : f≤1) (flag : cursorField s (heap d i) 2=small f) :
   Steps keygenImage s 7 10 (pick s f)∧Picked a b d i n f (pick s f):=by
 let u:=scaleId.res.toState s
 have q:=block (by unfold placed;decide) scaleId pc (by trivial)
 have h18 : u.getReg .x18=s.getReg .x11 >>> (32:Nat):=rfl
 rw [x11,h.literal] at h18
 have h14 : u.getReg .x14=u.getReg .x18 * 44#64:=rfl
 rw [h18,h.mul] at h14
 have h12 : u.getReg .x12=s.getReg .x12 + u.getReg .x14:=by rfl
 rw [x12,h14] at h12
 have l:=branch_read (s:=u) (j:=2) (k:=heap d i) (m:=10168) (rd:=.x11) (rs:=.x12) (n:=f)
   (by unfold placed;decide) rfl rfl h12 h.bound.1 (by decide) flag (by omega)
 have br:=block (s:=Fill.see u 10168 .x11 f) (by unfold placed;decide) choose rfl (by trivial)
 refine ⟨(q.trans l).trans br,⟨⟨save.sp,save.bank,?_⟩,⟨x9,?_,h18⟩,?_,x10,x13,h14,mem⟩⟩
 · intro j lo hi
   have eq : (pick s f).getReg (frameReg j)=s.getReg (frameReg j):=by
     interval_cases j <;> rfl
   exact eq.trans (save.pass j lo hi)
 · have q8 : (pick s f).getReg .x8 = s.getReg .x9 + word (4*7) := by rfl
   rw [q8,x9,field]
 · interval_cases f <;> rfl
theorem ready (v : Start b d i n m a) (lt : n < m)
  (f : Nat) (smallF : f≤1) (flag : cursorField a (heap d i) 2=small f) :
  ∃ u,Steps keygenImage a 22 28 u∧Picked a b d i n f u:=by
 obtain ⟨p,save,pc⟩:=test v
 rw [if_neg (ne_of_lt lt)] at pc
 obtain ⟨x9,x11,x12⟩:=pushed_id v.valid v.id
 have f2:=(pushed_read v.room v.sp v.valid.bound.1 (show 2<11 by decide)).trans flag
 obtain ⟨q,r⟩:=dispatch (n:=n) save pc v.valid x9 v.id x11 x12 rfl rfl f smallF f2
 exact ⟨_,p.trans q,r⟩
end A156.KG.Child
end
