-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Keygen.TipLookup
import ShrincsGolfCandidate.CamusA156.Scheme.Keygen.ResidentTip
import ShrincsGolfCandidate.CamusA156.Scheme.Security.HardPath
import ShrincsGolfCandidate.CamusA156.Scheme.Security.FtsFrozen
import ShrincsGolfCandidate.CamusA156.Scheme.Security.FrozenHT
import ShrincsGolfCandidate.CamusA156.Scheme.Security.OfferTailRates
import ShrincsGolfCandidate.CamusA156.Scheme.Security.FrozenTrust
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 520000
set_option maxRecDepth 10000
section
namespace A156.KG.Lookup
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete (Frame Built Line rowOf Away Held lookupFee Output)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
shrincs_block b11260:=run 11260 3
shrincs_block b11308:=run 11308 3
theorem word_y (pc : s.pc=atWord side 11260) (a : Rec s (word i) x) (z : Rec s (word j) y)
   (local_ : s.getReg .x29=Finish.entry (word i))
   (remote : s.getReg (targetReg side)=Finish.entry (word j)) :
   ∃ t,Quiet scratch s t 3∧t.getReg .x29=Finish.entry (word i) ∧
     t.pc=(if (splitNode x).y=(splitNode y).y then atWord side 11272 else word 11224):=by
 have l : s.getReg .x29+8#64=Finish.field (word i) 2107056:=by
   rw [local_,Finish.entry,Finish.field,BitVec.add_assoc];rfl
 have r : s.getReg (targetReg side)+8#64=Finish.field (word j) 2107056:=by
   rw [remote,Finish.entry,Finish.field,BitVec.add_assoc];rfl
 have safe1 : accessValid (s.getReg .x29+8#64) 8=true:=by
   rw [l];exact (Finish.entry_field a.valid (by decide) (by decide)).ok
 have safe2 : accessValid (s.getReg (targetReg side)+8#64) 8=true:=by
   rw [r];exact (Finish.entry_field z.valid (by decide) (by decide)).ok
 have lx : s.getMem (Finish.field (word i) 2107056)=(splitNode x).y :=
   congrArg Triple.y ((Finish.stored_eq s _).trans a.read)
 have ry : s.getMem (Finish.field (word j) 2107056)=(splitNode y).y :=
   congrArg Triple.y ((Finish.stored_eq s _).trans z.read)
 let t:=if side then b11308.res.toState s else b11260.res.toState s
 have br : t.pc=(if s.getMem (s.getReg .x29+8#64) != s.getMem (s.getReg (targetReg side)+8#64)
        then word 11224 else atWord side 11272):=by cases side <;> rfl
 have p : Quiet scratch s t 3:=by
   cases side
   · exact quiet (by unfold placed;decide) b11260 pc ⟨safe2,safe1⟩ rfl rfl rfl rfl
   · exact quiet (by unfold placed;decide) b11308 pc ⟨safe2,safe1⟩ rfl rfl rfl rfl
 refine ⟨t,p,by cases side <;> exact local_,?_⟩
 rw [br,l,r,lx,ry]
 simp only [bne_iff_ne,ite_not]
shrincs_block b11272:=run 11272 3
shrincs_block b11320:=run 11320 3
theorem word_z (pc : s.pc=atWord side 11272) (a : Rec s (word i) x) (z : Rec s (word j) y)
   (local_ : s.getReg .x29=Finish.entry (word i))
   (remote : s.getReg (targetReg side)=Finish.entry (word j)) :
   ∃ t,Quiet scratch s t 3∧t.pc=(if (splitNode x).z=(splitNode y).z then atWord side 11284 else word 11224):=by
 have l : s.getReg .x29+16#64=Finish.field (word i) 2107064:=by
   rw [local_,Finish.entry,Finish.field,BitVec.add_assoc];rfl
 have r : s.getReg (targetReg side)+16#64=Finish.field (word j) 2107064:=by
   rw [remote,Finish.entry,Finish.field,BitVec.add_assoc];rfl
 have safe1 : accessValid (s.getReg .x29+16#64) 8=true:=by
   rw [l];exact (Finish.entry_field a.valid (by decide) (by decide)).ok
 have safe2 : accessValid (s.getReg (targetReg side)+16#64) 8=true:=by
   rw [r];exact (Finish.entry_field z.valid (by decide) (by decide)).ok
 have lx : s.getMem (Finish.field (word i) 2107064)=(splitNode x).z :=
   congrArg Triple.z ((Finish.stored_eq s _).trans a.read)
 have ry : s.getMem (Finish.field (word j) 2107064)=(splitNode y).z :=
   congrArg Triple.z ((Finish.stored_eq s _).trans z.read)
 let t:=if side then b11320.res.toState s else b11272.res.toState s
 have br : t.pc=(if s.getMem (s.getReg .x29+16#64) != s.getMem (s.getReg (targetReg side)+16#64)
        then word 11224 else atWord side 11284):=by cases side <;> rfl
 have p : Quiet scratch s t 3:=by
   cases side
   · exact quiet (by unfold placed;decide) b11272 pc ⟨safe2,safe1⟩ rfl rfl rfl rfl
   · exact quiet (by unfold placed;decide) b11320 pc ⟨safe2,safe1⟩ rfl rfl rfl rfl
 refine ⟨t,p,?_⟩
 rw [br,l,r,lx,ry]
 simp only [bne_iff_ne,ite_not]
end A156.KG.Lookup
end
section
namespace A156.KG.Lookup
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete (Frame Built Line rowOf Away Held lookupFee Output)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
theorem Quiet.target (p : Quiet scratch s t n) (side : Bool) :
  t.getReg (targetReg side)=s.getReg (targetReg side) :=
 p.keep _ (by cases side <;> decide)
theorem one_child (pc : s.pc=phase side 11240)
   (control : s.getReg .x28=atRec k 28) (bank : s.getReg .x5=word 2107048)
   (hk : k<150810) (hi : i<150810) (link : s.getWord32 (atRec k (linkOff side))=small i)
   (a : Rec s (word i) x) (z : Rec s (word j) y)
   (remote : s.getReg (targetReg side)=Finish.entry (word j))
   (saved : side=false→ s.getReg .x11=(splitNode y).x) :
   ∃ t n,Quiet scratch s t n∧n≤12 ∧
     t.pc=(if x=y then atWord side 11284 else word 11224):=by
 obtain ⟨u,p,here,loc⟩:=fetch_link pc control bank hk hi link
 have ry:=(p.target side).trans remote
 obtain ⟨t,n,q,cost,where_,start⟩:=low here (recSame a p.mem) (recSame z p.mem)
   loc ry (fun h=>(p.keep _ (by decide)).trans (saved h))
 have f:=p.trans q
 simp only [Child.words3]
 by_cases ex : (splitNode x).x=(splitNode y).x
 · rw [if_pos ex] at start
   obtain ⟨v,r,pointer,next⟩:=word_y start (recSame a f.mem) (recSame z f.mem) where_
     ((f.target side).trans remote)
   have g:=f.trans r
   by_cases ey : (splitNode x).y=(splitNode y).y
   · rw [if_pos ey] at next
     obtain ⟨_,w,last⟩:=word_z next (recSame a g.mem) (recSame z g.mem) pointer
       ((g.target side).trans remote)
     exact ⟨_,_,g.trans w,by omega,by simpa only [ex,ey,true_and] using last⟩
   · exact ⟨_,_,g,by omega,by rw [if_neg (fun h=>ey h.2.1)];rw [if_neg ey] at next;exact next⟩
 · exact ⟨_,_,f,by omega,by rw [if_neg (fun h=>ex h.1)];rw [if_neg ex] at start;exact start⟩
structure Access (s : MachineState) (idx a₁ a₂ : Nat) (key : Pair) : Prop where
 addr : s.getReg .x28=atRec idx 28
 bank : s.getReg .x5=word 2107048
 left : s.getReg .x6=Finish.entry (word a₁)
 right : s.getReg .x7=Finish.entry (word a₂)
 first : s.getReg .x11=(splitNode key.1).x
theorem both (pc : s.pc=word 11240) (r : Access s idx a₁ a₂ key)
   (l : Rec s (word a₁) key.1) (z : Rec s (word a₂) key.2)
   (edge : Edge g s idx p₁ x) :
   ∃ t n,Quiet scratch s t n∧n≤24∧t.pc=(if p₁=key then word 11332 else word 11224):=by
 obtain ⟨i,j,entry,_,hi,li,_,hj,rj⟩:=edge
 obtain ⟨u,n,p,cost,br⟩:=one_child (side:=false) pc r.addr r.bank entry.valid hi entry.pair.left
   li l r.left (fun _=>r.first)
 by_cases same : p₁.1=key.1
 · rw [if_pos same] at br
   have slot : u.getWord32 (atRec idx 28)=small j:=by
     simpa only [MachineState.getWord32,MachineState.getMem,p.mem] using entry.pair.right
   obtain ⟨t,m,q,fee,last⟩:=one_child (side:=true) br
     ((p.keep _ (by decide)).trans r.addr) ((p.keep _ (by decide)).trans r.bank)
     entry.valid hj slot (recSame rj p.mem) (recSame z p.mem)
     ((p.keep .x7 (by decide)).trans r.right) (fun h=>by contradiction)
   have eq : p₁=key ↔ p₁.2=key.2:=⟨fun h=>congrArg Prod.snd h,Prod.ext same⟩
   rw [if_congr eq rfl rfl]
   exact ⟨_,_,p.trans q,by omega,last⟩
 · rw [if_neg same] at br
   exact ⟨_,_,p,by omega,by rw [if_neg (fun h=>same (congrArg Prod.fst h))];exact br⟩
end A156.KG.Lookup
end
section
namespace A156.KG.Lookup
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete (Frame Built Line rowOf Away Held lookupFee Output)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
structure Scan (s : MachineState) (idx n a₁ a₂ : Nat) (key : Pair) extends Access s idx a₁ a₂ key where
 id : s.getReg .x10=word idx
 count : s.getReg .x17=word n
 bound : idx+n≤150810
def scanPc (n : Nat):=if n=0 then word 11344 else word 11240
theorem Scan.move (r : Scan s idx n a₁ a₂ key) (p : Quiet scratch s t m) :
   Scan t idx n a₁ a₂ key :=
 ⟨⟨(p.keep _ (by decide)).trans r.addr,(p.keep _ (by decide)).trans r.bank,
   (p.keep _ (by decide)).trans r.left,(p.keep _ (by decide)).trans r.right,
   (p.keep _ (by decide)).trans r.first⟩,
  (p.keep _ (by decide)).trans r.id,(p.keep _ (by decide)).trans r.count,r.bound⟩
theorem edge_shift (i : Nat) : atRec i 28=Finish.field (word i) 2107064 +12#64:=by
 rw [atRec,Finish.entry,Finish.field,Finish.field,BitVec.add_assoc,BitVec.add_assoc];rfl
theorem edge_next (fit : idx<150810) : atRec idx 28+32#64=atRec (idx+1) 28:=by
 rw [edge_shift,edge_shift,← Child.field_advance fit,BitVec.add_assoc,BitVec.add_assoc];rfl
shrincs_block b11224:=run 11224 4
shrincs_block b11332:=run 11332 1
theorem advance (r : Scan s idx (n+1) a₁ a₂ key) (pc : s.pc=word 11224) :
   ∃ t,Quiet loopScratch s t 4∧t.pc=scanPc n∧Scan t (idx+1) n a₁ a₂ key:=by
 have h:=r.bound
 have dec : (BinOp.w .add).eval (s.getReg .x17) 0xffffffffffffffff#64=word n:=by
   rw [r.count,Child.dec32 (by omega)]
 have cnt : (b11224.res.toState s).getReg .x17=word n:=dec
 have br : (b11224.res.toState s).pc=
     if (b11224.res.toState s).getReg .x17 == 0#64
      then word 11344 else word 11240:=by rfl
 refine ⟨_,quiet (by unfold placed;decide) b11224 pc (by trivial) rfl rfl rfl rfl,
   ?_,⟨⟨?_,r.bank,r.left,r.right,r.first⟩,?_,dec,by omega⟩⟩
 · rw [br,cnt,scanPc];simp only [beq_iff_eq,Child.small_zero (by omega : n<150810)]
 · change s.getReg .x28 + 32#64=_
   rw [r.addr,edge_next (by omega)]
 · change s.getReg .x10 + 1#64=_
   rw [r.id,word_succ]
theorem stop (pc : s.pc=word 11332) :
  ∃ t,Quiet loopScratch s t 1∧t.pc=word 11620∧t.getReg .x10=s.getReg .x10 :=
 ⟨_,quiet (by unfold placed;decide) b11332 pc (by trivial) rfl rfl rfl rfl,rfl,rfl⟩
end A156.KG.Lookup
end
section
namespace A156.KG.Lookup
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete (Frame Built Line rowOf Away Held lookupFee Output)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
def slot (key : Pair) : Past→ Nat
 | []=>0
 | (pr,_)::m=>if pr=key then 0 else slot key m + 1
theorem lookup_step (pr key : Pair) (x : Node) (old : Past) :
   ((pr,x)::old).lookup key=if pr=key then some x else old.lookup key:=by
 rw [List.lookup_cons]
 by_cases e : pr=key
 · rw [if_pos e,e,beq_self_eq_true]
 · rw [if_neg e,beq_eq_false_iff_ne.mpr (Ne.symm e)]
theorem slot_found (hit : old.lookup key=some x) :
   old[slot key old]?=some (key,x):=by
 induction old with
 | nil=>contradiction
 | cons z zs ih =>
   obtain ⟨pr,v⟩:=z
   rw [lookup_step] at hit
   rw [slot]
   by_cases e : pr=key
   · rw [if_pos e] at hit ⊢
     subst pr
     cases hit
     rfl
   · rw [if_neg e] at hit ⊢
     exact ih hit
theorem slot_missing (miss : old.lookup key=none) : slot key old=old.length:=by
 induction old with
 | nil=>rfl
 | cons z zs ih =>
   obtain ⟨pr,v⟩:=z
   rw [lookup_step] at miss
   rw [slot,List.length_cons]
   by_cases e : pr=key
   · rw [if_pos e] at miss
     contradiction
   · rw [if_neg e] at miss ⊢
     rw [ih miss]
def outcome (t : MachineState) (idx : Nat) (key : Pair) (old : Past) :=
 t.getReg .x10=word (idx+slot key old) ∧
 t.pc=if old.lookup key=none then word 11344 else word 11620
theorem find (pc : s.pc=scanPc old.length) (r : Scan s idx old.length a₁ a₂ key)
   (l : Rec s (word a₁) key.1) (z : Rec s (word a₂) key.2)
   (entries : Ledger g s idx old) :
   ∃ t n,Quiet loopScratch s t n∧n≤28*old.length∧outcome t idx key old:=by
 induction old generalizing idx s with
 | nil=>exact ⟨s,0,⟨Steps.refl _,rfl,fun _ _=>rfl⟩,Nat.zero_le _,r.id,pc⟩
 | cons pr zs ih =>
   obtain ⟨pair,v⟩:=pr
   rw [List.length_cons,scanPc,if_neg (Nat.succ_ne_zero _)] at pc
   rw [List.length_cons] at r ⊢
   obtain ⟨u,m,p,cost,where_⟩:=both pc r.toAccess l z entries.head
   change u.pc=(if pair=key then word 11332 else word 11224) at where_
   by_cases eq : pair=key
   · rw [if_pos eq] at where_
     obtain ⟨t,q,last,value⟩:=stop where_
     refine ⟨_,_,(widen p).trans q,by omega,?_⟩
     rw [outcome,slot,lookup_step,if_pos eq,if_pos eq,if_neg (by simp)]
     exact ⟨value.trans (r.move p).id,last⟩
   · rw [if_neg eq] at where_
     obtain ⟨a,q,next,move⟩:=advance (r.move p) where_
     have f:=(widen p).trans q
     obtain ⟨t,n,w,fee,cell,flag⟩ :=
       ih next move (recSame l f.mem) (recSame z f.mem) (entries.tail.same f.mem)
     refine ⟨_,_,f.trans w,by omega,?_⟩
     rw [outcome,slot,lookup_step,if_neg eq,if_neg eq,
       show idx+(slot key zs+1)=idx+1+slot key zs by omega]
     exact ⟨cell,flag⟩
end A156.KG.Lookup
end
section
namespace A156.KG.Lookup
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete (Frame Built Line rowOf Away Held lookupFee Output)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
def work : List Reg:=[.x2,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x28,.x29,.x30,.x31]
theorem outer (p : Quiet loopScratch s t n) : Quiet work s t n:=by
 apply p.widen
 intro r h
 simp only [loopScratch,work,List.mem_cons,List.not_mem_nil] at h ⊢
 tauto
theorem room (ok : g.Fits) (fork : g.terminal=false) (f : Frame g b) :
  Child.Space (b-176):=by
 have h:=f.stack
 rw [ok.recur fork] at h
 have:=f.align
 have:=f.high
 exact ⟨by omega,by omega,by omega,by change b-176+96+112≤16775760;omega⟩
structure Args (s : MachineState) (b k a₁ a₂ : Nat) : Prop where
 pc : s.pc=word 11132
 sp : s.getReg .x2=word b
 cur : s.getReg .x10=Child.ptr k
 first : s.getReg .x11=word a₁
 second : s.getReg .x12=word a₂
structure Loaded (s : MachineState) (b k idx n a₁ a₂ : Nat) : Prop where
 sp : s.getReg .x2=pos (b-176) 16
 cur : s.getReg .x15=Child.ptr k
 src : s.getReg .x13=word a₁
 first : s.getReg .x11=word a₁
 second : s.getReg .x12=word a₂
 base : s.getReg .x10=word idx
 cnt : s.getReg .x17=word n
theorem seeWork {rd : Reg} (rdMem : rd∈work) (step : Steps keygenImage s 1 1 (Fill.see s m rd n)) :
    Quiet work s (Fill.see s m rd n) 1:=by
  refine ⟨step,by cases rd <;> rfl,?_⟩
  intro r hr
  rw [Fill.see,MachineState.getReg_setPC,MachineState.getReg_setReg_ne]
  exact Ne.symm fun he=>hr (he ▸ rdMem)
shrincs_block b11132:=run 11132 3
theorem load (a : Args s b k a₁ a₂) (lo : 176≤b) (hk : k<512) (fit : idx+n<150810)
   (base : cursorField s k 5=small idx) (count : cursorField s k 7=small n) :
   ∃ t,Quiet work s t 5∧t.pc=word 11152∧Loaded t b k idx n a₁ a₂ := by
 have p:=quiet (rs:=work) (by unfold placed;decide) b11132 a.pc (by trivial) rfl rfl rfl rfl
 let t:=b11132.res.toState s
 have q := seeWork (rd:=.x10) (by decide) (read_cell (s:=t) (rd:=.x10) (src:=.x10)
   (m:=11144) (kind:=.wu) (by unfold placed;decide) rfl rfl a.cur hk (by decide)
   (show cursorField t k 5=small idx from base) (by omega) (.inr rfl))
 let u:=Fill.see t 11144 .x10 idx
 have r := seeWork (rd:=.x17) (by decide) (read_cell (s:=u) (rd:=.x17) (src:=.x15)
   (m:=11148) (kind:=.w) (by unfold placed;decide) rfl rfl a.cur hk (by decide)
   (show cursorField u k 7=small n from count) (by omega) (.inl rfl))
 refine ⟨_,(p.trans q).trans r,rfl,⟨?_,a.cur,a.first,a.first,a.second,rfl,rfl⟩⟩
 change s.getReg .x2+0xffffffffffffff60#64=_
 rw [a.sp,show word b=word (b-176)+word 176 by
   unfold word;rw [←BitVec.ofNat_add,Nat.sub_add_cancel lo],pos,BitVec.add_assoc]
 rfl
end A156.KG.Lookup
end
section
namespace A156.KG.Lookup
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete (Frame Built Line rowOf Away Held lookupFee Output)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
structure Source (s : MachineState) (b k a₁ a₂ : Nat) (key : Pair) : Prop where
 sp : s.getReg .x2=pos (b-176) 16
 cur : s.getReg .x15=Child.ptr k
 src : s.getReg .x13=word a₁
 dst : s.getReg .x14=word a₂
 high : s.getReg .x16=word a₁ <<< (32:Nat)
 first : s.getReg .x11=(splitNode key.1).x
 second : s.getReg .x12=word a₂
theorem Source.transfer (e : Source s b k a₁ a₂ key) (p : Quiet loopScratch s t n) :
   Source t b k a₁ a₂ key :=
 ⟨(p.keep _ (by decide)).trans e.sp,(p.keep _ (by decide)).trans e.cur,
   (p.keep _ (by decide)).trans e.src,(p.keep _ (by decide)).trans e.dst,
   (p.keep _ (by decide)).trans e.high,(p.keep _ (by decide)).trans e.first,
   (p.keep _ (by decide)).trans e.second⟩
structure Branch (s : MachineState) (b k idx n a₁ a₂ : Nat) (key : Pair) : Prop
  extends Source s b k a₁ a₂ key where
 pc : s.pc=if n=0 then word 11336 else word 11192
 base : s.getReg .x10=word idx
 cnt : s.getReg .x17=word n
 bank : s.getReg .x5=word 2107048
 left : s.getReg .x6=Finish.entry (word a₁)
shrincs_block b11152:=run 11152 6
shrincs_block b11176:=run 11176 4
theorem branch (s₀ : Loaded s b k idx n a₁ a₂) (pc : s.pc=word 11152)
   (fit : idx+n<150810) (lo : a₁<150810) (r : Rec s (word a₁) key.1) :
   ∃ t,Quiet work s t 10∧Branch t b k idx n a₁ a₂ key:=by
 have loc : ((s.getReg .x11 <<< (32:Nat)) >>> (27:Nat)) + word 2107048=Finish.entry (word a₁):=by
   rw [s₀.first,Request.offset lo];rfl
 obtain ⟨ok,first⟩:=readLo r loc
 rw [BitVec.add_zero] at ok
 have p:=quiet (rs:=work) (by unfold placed;decide) b11152 pc ok rfl rfl rfl rfl
 let u:=b11152.res.toState s
 have q:=quiet (s:=u) (rs:=work) (by unfold placed;decide) b11176 rfl (by trivial) rfl rfl rfl rfl
 let t:=b11176.res.toState u
 have raw : t.getReg .x7=(BinOp.w .add).eval (s.getReg .x10) 0#64:=by rfl
 have end_ : t.getReg .x28=(BinOp.w .add).eval (s.getReg .x17) (s.getReg .x10):=by rfl
 have br : t.pc=if !BitVec.ult (t.getReg .x7) (t.getReg .x28) then word 11336 else word 11192:=by rfl
 rw [s₀.base,Child.word_add32,BitVec.add_zero,Child.word_small (by omega)] at raw
 rw [s₀.base,s₀.cnt,Child.add32 (by omega)] at end_
 rw [raw,end_,BTip.u_lit (by omega) (by omega)] at br
 refine ⟨_,p.trans q,⟨⟨s₀.sp,s₀.cur,s₀.src,s₀.second,?_,first,s₀.second⟩,
   ?_,s₀.base,s₀.cnt,rfl,loc⟩⟩
 · change (s.getReg .x11 <<< (32:Nat))=_
   rw [s₀.first]
 · by_cases e : n=0
   · rw [if_pos e]
     rw [decide_eq_false (by omega : ¬idx<n+idx)] at br
     exact br
   · rw [if_neg e]
     rw [decide_eq_true (by omega : idx<n+idx)] at br
     exact br
end A156.KG.Lookup
end
section
namespace A156.KG.Lookup
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete (Frame Built Line rowOf Away Held lookupFee Output)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
shrincs_block b11192:=run 11192 8
shrincs_block b11336:=run 11336 2
theorem launch (r : Branch s b k idx n a₁ a₂ key) (fit : idx+n<150810)
  (hi : a₂<150810) (active : n≠0) :
  ∃ t,Quiet work s t 8∧t.pc=scanPc n ∧
   Scan t idx n a₁ a₂ key∧Source t b k a₁ a₂ key:=by
 have start:=r.pc
 rw [if_neg active] at start
 have p:=quiet (rs:=work) (by unfold placed;decide) b11192 start (by trivial) rfl rfl rfl rfl
 let t:=b11192.res.toState s
 have y : t.getReg .x12=Child.zext (s.getReg .x14):=by rfl
 rw [r.dst,Child.zext_word hi.le] at y
 have z : t.getReg .x7=s.getReg .x5+((s.getReg .x14 <<< (32:Nat)) >>> (27:Nat)):=by rfl
 rw [r.bank,r.dst,Request.offset hi,BitVec.add_comm] at z
 have a : t.getReg .x28=((s.getReg .x10 <<< (5:Nat))+s.getReg .x5)+28#64:=by rfl
 rw [r.base,r.bank] at a
 refine ⟨t,p,?_,⟨⟨a,r.bank,r.left,z,r.first⟩,r.base,r.cnt,fit.le⟩,
   ⟨r.sp,r.cur,r.src,r.dst,r.high,r.first,y⟩⟩
 rw [scanPc,if_neg active]
 rfl
theorem empty (r : Branch s b k idx 0 a₁ a₂ key) (hi : a₂<150810) :
  ∃ t,Quiet work s t 2∧outcome t idx key []∧Source t b k a₁ a₂ key:=by
 have start : s.pc=word 11336:=r.pc
 have p:=quiet (rs:=work) (by unfold placed;decide) b11336 start (by trivial) rfl rfl rfl rfl
 have y : (b11336.res.toState s).getReg .x12=Child.zext (s.getReg .x14):=by rfl
 rw [r.dst,Child.zext_word hi.le] at y
 exact ⟨_,p,⟨r.base,rfl⟩,⟨r.sp,r.cur,r.src,r.dst,r.high,r.first,y⟩⟩
theorem search (a : Args s b k a₁ a₂) (top : 176≤b) (hk : k<512)
  (fit : idx+old.length<150810) (lo : a₁<150810) (hi : a₂<150810)
  (base : cursorField s k 5=small idx) (count : cursorField s k 7=small old.length)
  (l : Rec s (word a₁) key.1) (z : Rec s (word a₂) key.2)
  (entries : Ledger g s idx old) :
  ∃ t n,Quiet work s t n∧n≤23+28*old.length ∧
   outcome t idx key old∧Source t b k a₁ a₂ key:=by
 obtain ⟨u,p,pc,ld⟩:=load a top hk fit base count
 obtain ⟨v,q,r⟩:=branch ld pc fit lo (recSame l p.mem)
 cases old with
 | nil =>
  obtain ⟨t,w,e,f⟩:=empty r hi
  exact ⟨_,_,(p.trans q).trans w,by decide,e,f⟩
 | cons a₀ zs =>
  obtain ⟨_,w,go,reg,src⟩:=launch r fit hi (by simp)
  have o:=(p.trans q).trans w
  obtain ⟨_,_,m,cost,arrived⟩:=find go reg (recSame l o.mem) (recSame z o.mem)
   (entries.same o.mem)
  exact ⟨_,_,o.trans (outer m),by omega,arrived,src.transfer m⟩
end A156.KG.Lookup
end
section
namespace A156.KG.Lookup
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete (Frame Built Line rowOf Away Held lookupFee Output)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
def pass (s t : MachineState) :=
 ∀ j,0<j→ j<14→ t.getReg (frameReg j)=s.getReg (frameReg j)
theorem pass.trans (p : pass s t) (q : pass t u) : pass s u :=
 fun j a b=>(q j a b).trans (p j a b)
theorem Quiet.saved (p : Quiet work s t n) : pass s t:=by
 intro j lo hi
 exact p.keep _ (by interval_cases j <;> decide)
shrincs_block b11620:=run 11620 3
theorem finish (pc : t.pc=word 11620) (stack : t.getReg .x2=pos (b-176) 16)
  (lo : 176≤b) (sp : s.getReg .x2=word b) (saved : pass s t)
  (value : t.getReg .x10=word idx) (fit : idx<150810) :
  ∃ u,Steps keygenImage t 3 3 u∧Return s u∧u.mem=t.mem∧u.getReg .x10=word idx:=by
 have a:=quiet (rs:=work) (by unfold placed;decide) b11620 pc (by trivial) rfl rfl rfl rfl
 let u:=b11620.res.toState t
 have out : u.getReg .x10=(BinOp.w .add).eval (t.getReg .x10) 0#64:=by rfl
 rw [value,Child.word_add32,BitVec.add_zero,Child.word_small (by omega)] at out
 have ran : u.pc=retPC (t.getReg .x1):=by rfl
 have reg : t.getReg .x1=s.getReg .x1:=saved 13 (by decide) (by decide)
 have same : u.getReg .x2=t.getReg .x2+160#64:=by rfl
 refine ⟨u,a.path,⟨ran.trans (congrArg retPC reg),?_,saved.trans a.saved⟩,a.mem,out⟩
 rw [same,stack,sp,pos,BitVec.add_assoc]
 change word (b-176)+word 176=word b
 unfold word
 rw [←BitVec.ofNat_add,Nat.sub_add_cancel lo]
theorem hit (a : Args s b k a₁ a₂) (top : 176≤b) (fit : idx+old.length<150810)
  (p : Quiet work s t n) (out : outcome t idx key old)
  (src : Source t b k a₁ a₂ key) (found : old.lookup key=some x) :
  ∃ u,Steps keygenImage s (n+3) (n+3) u∧Return s u∧u.mem=s.mem ∧
   u.getReg .x10=word (idx+slot key old)∧old[slot key old]?=some (key,x):=by
 obtain ⟨id,pc⟩:=out
 rw [found,if_neg (by simp)] at pc
 have get:=slot_found found
 have:=(List.getElem?_eq_some_iff.mp get).1
 obtain ⟨u,q,back,mem,result⟩:=finish pc src.sp top a.sp p.saved id (by omega)
 exact ⟨u,p.path.trans q,back,mem.trans p.mem,result,get⟩
end A156.KG.Lookup
end
section
namespace A156.KG.Lookup
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete (Frame Built Line rowOf Away Held lookupFee Output)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
structure Packet (s : MachineState) (b k a₁ a₂ : Nat) : Prop where
 sp : s.getReg .x2=pos (b-176) 16
 cur : s.getReg .x15=Child.ptr k
 src : s.getReg .x13=word a₁
 dst : s.getReg .x14=word a₂
 bank : s.getReg .x16=2107048#64
structure NodeWords (s : MachineState) (key : Pair) : Prop where
 x0 : s.getReg .x11=(splitNode key.1).x
 x1 : s.getReg .x17=(splitNode key.1).y
 x2 : s.getReg .x10=(splitNode key.1).z
 y0 : s.getReg .x5=(splitNode key.2).x
 y1 : s.getReg .x6=(splitNode key.2).y
 y2 : s.getReg .x12=(splitNode key.2).z
shrincs_block b11344:=run 11344 7
shrincs_block b11372:=run 11372 5
theorem addresses (s₀ : Source s b k a₁ a₂ key) (pc : s.pc=word 11344)
  (lo : a₁<150810) :
  ∃ t,Quiet work s t 7∧t.pc=word 11372∧Packet t b k a₁ a₂ ∧
   t.getReg .x10=Finish.entry (word a₁)∧t.getReg .x12=Finish.entry (word a₂) ∧
   t.getReg .x11=(splitNode key.1).x:=by
 have q:=quiet (rs:=work) (by unfold placed;decide) b11344 pc (by trivial) rfl rfl rfl rfl
 let t:=b11344.res.toState s
 have left : t.getReg .x10=(((s.getReg .x16 >>> (32:Nat)) <<< (5:Nat))+2107048#64):=by rfl
 have right : t.getReg .x12=((s.getReg .x12 <<< (5:Nat))+2107048#64):=by rfl
 rw [s₀.high,show ((word a₁ <<< (32:Nat)) >>> (32:Nat))=word a₁ from Child.zext_word lo.le] at left
 rw [s₀.second] at right
 exact ⟨_,q,rfl,⟨s₀.sp,s₀.cur,s₀.src,s₀.dst,rfl⟩,left,right,s₀.first⟩
theorem field_at (s : MachineState) (v : Word) (c : Rec s (word k) x)
  (addr : v=Finish.entry (word k)) :
  accessValid (v+16#64) 8=true∧accessValid (v+8#64) 8=true∧accessValid (v+0#64) 8=true ∧
  s.getMem v=(splitNode x).x∧s.getMem (v+8#64)=(splitNode x).y ∧
  s.getMem (v+16#64)=(splitNode x).z:=by
 have v₀ := readLo c addr
 have mid : v+8#64=Finish.field (word k) 2107056:=by
  rw [addr,Finish.entry,Finish.field,BitVec.add_assoc];rfl
 have hi : v+16#64=Finish.field (word k) 2107064:=by
  rw [addr,Finish.entry,Finish.field,BitVec.add_assoc];rfl
 have w:=(Finish.stored_eq _ _).trans c.read
 rw [mid,hi]
 exact ⟨(validFields c.valid).1,(validFields c.valid).2.1,v₀.1,v₀.2,
  congrArg Triple.y w,congrArg Triple.z w⟩
theorem read_nodes (s₀ : Source s b k a₁ a₂ key) (pc : s.pc=word 11344)
  (lo : a₁<150810) (l : Rec s (word a₁) key.1) (z : Rec s (word a₂) key.2) :
  ∃ t,Quiet work s t 12∧t.pc=word 11392∧Packet t b k a₁ a₂ ∧ NodeWords t key:=by
 obtain ⟨u,p,go,r,left,right,first⟩:=addresses s₀ pc lo
 obtain ⟨a,b,_,_,x1,x2⟩:=field_at u _ (recSame l p.mem) left
 obtain ⟨d,e,f,y0,y1,y2⟩:=field_at u _ (recSame z p.mem) right
 have q:=quiet (rs:=work) (by unfold placed;decide) b11372 go ⟨d,e,f,a,b⟩ rfl rfl rfl rfl
 exact ⟨_,p.trans q,rfl,⟨r.sp,r.cur,r.src,r.dst,r.bank⟩,⟨first,x1,x2,y0,y1,y2⟩⟩
end A156.KG.Lookup
end
section
namespace A156.KG.Lookup
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete (Frame Built Line rowOf Away Held lookupFee Output)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
def payload : Nat→ E
 | 0 => .reg .x10
 | 2 => .reg .x11
 | 3 => .reg .x17
 | 4 => .reg .x5
 | 5 => .reg .x6
 | _ => .c 0
def Ready (s : MachineState) (i j : Nat) (key : Pair) :=
 ∀ u<8,(payload u).eval s=(Chain.words 3 i j 0 [key.1,key.2]).getD u 0
shrincs_block b11400:=run 11400 14
theorem frame_words (x : NodeWords s key) (tag : s.getReg .x28=word i) (level : s.getReg .x7=word j)
   (ix : i<412) (lv : j<22) :
   Ready (b11400.res.toState s) i j key:=by
 have hd : (b11400.res.toState s).getReg .x10=word (frame 3 i j 0 [key.1,key.2]):=by
   rw [← pair_header key.1 key.2 ix lv,← x.x2,← x.y2,← tag,← level]
   rfl
 intro u hu
 interval_cases u
 · exact hd
 · rfl
 · exact x.x0
 · exact x.x1
 · exact x.y0
 · exact x.y1
 · rfl
 · rfl
theorem header (r : Packet s b k a₁ a₂) (pc : s.pc=word 11392) (x : NodeWords s key)
   (hk : k<512) (level : cursorField s k 0=small j) (tag : cursorField s k 1=small i)
   (ix : i<412) (lv : j<22) :
   ∃ t,Quiet work s t 16∧t.pc=word 11456∧Packet t b k a₁ a₂ ∧ Ready t i j key:=by
 have q := seeWork (rd:=.x7) (by decide) (read_cell (s:=s) (rd:=.x7) (src:=.x15)
   (m:=11392) (kind:=.w) (by unfold placed;decide) rfl pc r.cur hk (by decide)
   level (by omega) (.inl rfl))
 let t:=Fill.see s 11392 .x7 j
 have p := seeWork (rd:=.x28) (by decide) (read_cell (s:=t) (rd:=.x28) (src:=.x15)
   (m:=11396) (kind:=.w) (by unfold placed;decide) rfl rfl r.cur hk (by decide)
   (show cursorField t k 1=small i from tag) (by omega) (.inl rfl))
 let u:=Fill.see t 11396 .x28 i
 have w:=quiet (s:=u) (rs:=work) (by unfold placed;decide) b11400 rfl (by trivial) rfl rfl rfl rfl
 have x' : NodeWords u key := ⟨x.x0,x.x1,x.x2,x.y0,x.y1,x.y2⟩
 exact ⟨_,(q.trans p).trans w,rfl,⟨r.sp,r.cur,r.src,r.dst,r.bank⟩,frame_words x' rfl rfl ix lv⟩
end A156.KG.Lookup
end
section
namespace A156.KG.Lookup
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete (Frame Built Line rowOf Away Held lookupFee Output)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
shrincs_block b11456:=run 11456 12
def msg (s : MachineState):=b11456.res.toState s
def buffer (i : Nat) : Addr:=⟨some (.reg .x2),word (32+8*i)⟩
theorem loc (sp : s.getReg .x2=pos b 16) (j : Nat) (_j8 : j<8) :
  (buffer j).eval s=pos b (48+8*j):=by
 change s.getReg .x2+word (32+8*j)=_
 rw [sp,Request.plus,show 16+(32+8*j)=48+8*j by omega]
theorem read_back (j : Nat) (_j8 : j<8) :
  readMem {} (buffer j) b11456.res.st.mem=some (payload j,[]):=by
 interval_cases j <;> rfl
theorem frame_only (r : Child.Space b) (sp : s.getReg .x2=pos b 16) :
  Private b s (msg s):=by
 have slots : b11456.res.st.mem.map Prod.fst=(List.range 8).reverse.map buffer:=by rfl
 intro v clear
 apply Result.toState_getMem_frame
 intro kv mem
 have m:=List.mem_map_of_mem (f:=Prod.fst) mem
 rw [slots] at m
 obtain ⟨j,hj,e⟩:=List.mem_map.mp m
 rw [List.mem_reverse,List.mem_range] at hj
 rw [← e,loc sp _ hj]
 intro eq
 subst v
 rw [posAddr r (by omega)] at clear
 omega
theorem sent (sp : s.getReg .x2=pos b 16) (data : Ready s i j key) :
   Sent (msg s) b i j 0 key.1 key.2:=by
 refine ⟨?_,rfl,sp,rfl,?_⟩
 · change s.getReg .x2+word 32=pos b 48
   rw [sp,Request.plus]
 · intro u hu
   rw [← loc sp u hu]
   exact (b11456.res.toState_getMem_of_read s (read_back u hu) (by trivial)).trans (data u hu)
theorem position (sp : s.getReg .x2=pos b 16) (r : Child.Space b) (j : Nat)
  (hi : j<192) (a : j%8=0) : accessValid (s.getReg .x2+word j) 8=true:=by
 rw [sp,Request.plus]
 exact posSafe r (by omega) (by omega)
theorem send (pc : s.pc=word 11456) (sp : s.getReg .x2=pos b 16) (r : Child.Space b) :
   Steps keygenImage s 12 12 (msg s)∧(msg s).pc=word 11504:=by
 have w:=position sp r
 exact ⟨block (by unfold placed;decide) b11456 pc ⟨w 88 (by decide) (by decide),
   w 80 (by decide) (by decide),w 72 (by decide) (by decide),w 64 (by decide) (by decide),
   w 56 (by decide) (by decide),w 48 (by decide) (by decide),w 40 (by decide) (by decide),
   w 32 (by decide) (by decide)⟩,rfl⟩
theorem query (pc : s.pc=word 11504) (z : Sent s b i j 0 x y)
  (r : Child.Space b) (h : Hash) :
  let req:=Chain.request 3 i j 0 [x,y]
  Walk keygenImage h s (writeHash s (h req)) [(req,h req)] 1 130 1:=by
 have read : fetch keygenImage s=some (.base .ECALL) :=
  (show CodeAt keygenImage (word 11504) (0x73#32 :: (cut 11504).tail)
   from (show placed 11504 by unfold placed;decide).atPC).fetch s pc
 exact Walk.hash read z.call (z.valid r) (z.input r)
end A156.KG.Lookup
end
section
namespace A156.KG.Lookup
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete (Frame Built Line rowOf Away Held lookupFee Output)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
def ask (g : Stem) (key : Pair):=Chain.request 3 g.seqn (8-g.dep) 0 [key.1,key.2]
theorem exchange (h : Hash) (ok : g.Fits) (space : Child.Space (b-176))
   (r : Source s b g.code a₁ a₂ key) (pc : s.pc=word 11344) (lab : Label s g.dep g.seqn)
   (lo : a₁<150810) (l : Rec s (word a₁) key.1) (z : Rec s (word a₂) key.2)
   (magic : HasReciprocal s) :
   let req:=ask g key
   ∃ t,Walk keygenImage h s t [(req,h req)] 41 170 1∧t.pc=word 11508 ∧
     Private (b-176) s t∧pass s t∧Packet t b g.code a₁ a₂ ∧
     AnswerAt t (b-176) (h req):=by
 obtain ⟨u,p,here,reg,nodes⟩:=read_nodes r pc lo l z
 have tag:=lab.same p.mem
 have:=ok.valid.bound.2
 obtain ⟨v,q,go,src,data⟩:=header reg here nodes ok.lt tag.level tag.index (by omega) (by omega)
 obtain ⟨save,at_⟩:=send go src.sp space
 have content:=sent src.sp data
 have path:=query at_ content space h
 let t:=writeHash (msg v) (h (ask g key))
 have keep : Private (b-176) s (msg v) :=
   Private.trans (fun x _=>congrFun (p.trans q).mem x) (frame_only space src.sp)
 have priv : Private (b-176) s t:=keep.trans (sent_private content.dst space)
 have regs : pass v t:=by intro j lo hi;interval_cases j <;> rfl
 refine ⟨t,(Walk.ordinary ((p.trans q).path.trans save)).trans path,?_,priv,
    (p.trans q).saved.trans regs,⟨src.sp,src.cur,src.src,src.dst,src.bank⟩,
    returned content.dst space (keep.key space magic)⟩
 change (msg v).pc+4=_
 rw [at_]
 rfl
theorem ask_reference (h : Hash) (rows : List Node) (g : Stem) (key : Pair) :
  watch h ((context rows).ask (9-g.dep) g.seqn 0 key.1 key.2) =
   ([(ask g key,h (ask g key))],project 120 (h (ask g key))):=by
 unfold ask
 rw [show 8-g.dep=9-g.dep-1 by omega]
 rfl
end A156.KG.Lookup
end
section
namespace A156.KG.Lookup
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete (Frame Built Line rowOf Away Held lookupFee Output)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
variable {rd rs : Reg} {δ : Word}
theorem write (p : placed k) (code : Lookup.raw k=some (.store .w rs rd δ,1))
   (pc : s.pc=word k) (loc : s.getReg rs + δ=v) (ok : accessValid v 4=true)
   (val : (s.getReg rd).truncate 32=L) : Steps keygenImage s 1 1 (put32 s v L k):=by
 apply instruction p code pc
 rw [Micro.exec,loc,show StoreKind.w.width=4 by rfl,ok,if_pos rfl,
   StoreKind.write,val,pc,show word k + 4=word (k+4) by unfold word;rw [BitVec.ofNat_add];rfl]
 rfl
theorem increment (pc : s.pc=word 11516) (count : s.getReg .x10=word n) :
  Steps keygenImage s 1 1 (Fill.see s 11516 .x12 (n+1)):=by
 have code : Lookup.raw 11516=some (.alu .x12 .add (.reg .x10) (.imm 1),1):=rfl
 apply instruction (by unfold placed;decide) code pc
 change some ((s.setReg .x12 (s.getReg .x10 + 1#64)).setPC (s.pc+4))=_
 rw [pc,count,word_succ]
 rfl
theorem count (pc : s.pc=word 11508) (r : Packet s b k a₁ a₂)
   (hk : k<512) (fit : idx+n<150810) (base : cursorField s k 5=small idx)
   (cnt : cursorField s k 7=small n) :
   ∃ t,Steps keygenImage s 4 4 t∧t.pc=word 11524∧pass s t ∧
     Packet t b k a₁ a₂ ∧ t.getReg .x10=word n∧t.getReg .x11=word idx∧Bump s t k n:=by
 have p := read_cell (rd:=.x10) (src:=.x15) (kind:=.w) (by unfold placed;decide) rfl
   pc r.cur hk (by decide) cnt (by omega) (.inl rfl)
 let u:=Fill.see s 11508 .x10 n
 have q:=read_cell (s:=u) (m:=11512) (rd:=.x11) (src:=.x15) (kind:=.w)
   (by unfold placed;decide) rfl rfl r.cur hk (by decide)
   (show cursorField u k 5=small idx from base) (by omega) (.inl rfl)
 let a:=Fill.see u 11512 .x11 idx
 have w:=increment (s:=a) (n:=n) rfl rfl
 let c:=Fill.see a 11516 .x12 (n+1)
 have pos : c.getReg .x15+28#64=cellAt .key k 7:=by
   change s.getReg .x15+word (4*7)=_
   rw [r.cur,Child.field]
 have last:=write (s:=c) (rs:=.x15) (rd:=.x12) (δ:=28#64) (k:=11520)
   (L:=small (n+1)) (by unfold placed;decide) rfl rfl pos (Child.access32 hk (by decide))
   (Nodes.truncate _)
 exact ⟨_,((p.trans q).trans w).trans last,rfl,by intro j lo hi;interval_cases j <;> rfl,
   ⟨r.sp,r.cur,r.src,r.dst,r.bank⟩,rfl,rfl,effect hk rfl⟩
end A156.KG.Lookup
end
section
namespace A156.KG.Lookup
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete (Frame Built Line rowOf Away Held lookupFee Output)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
structure Written (s : MachineState) (b idx a₁ a₂ : Nat) (x : Node) : Prop where
 sp : s.getReg .x2=pos (b-176) 16
 value : s.getReg .x10=word idx
 ptr : s.getReg .x11=Finish.entry (word idx)
 src : s.getReg .x13=word a₁
 dst : s.getReg .x14=word a₂
 lo : s.getReg .x15=(splitNode x).x
 hi : s.getReg .x12=(splitNode x).y
 top : (splitNode x).z=0
shrincs_block b11524:=run 11524 19
def prepared (s : MachineState):=b11524.res.toState s
theorem parts (reply : AnswerAt s b ans) (sp : s.getReg .x2=pos b 16) :
  (prepared s).getReg .x15=(splitNode (project 120 ans)).x ∧
  (prepared s).getReg .x12=(splitNode (project 120 ans)).y:=by
 have low : (prepared s).getReg .x15=s.getMem (s.getReg .x2):=by rfl
 have high : (prepared s).getReg .x12=Leaf.upper (s.getMem (s.getReg .x2+word 8))
   (s.getMem (s.getReg .x2+word 16)) (s.getMem 16777136#64) 170:=by rfl
 have magic_ok:=reply.key
 unfold HasReciprocal at magic_ok
 rw [low,high,sp,Request.plus,Request.plus,magic_ok,reply.x,reply.y,reply.z]
 exact ⟨(Chain.project120 ans).1,(Chain.project120 ans).2.1⟩
theorem projection (pc : s.pc=word 11524) (r : Packet s b k a₁ a₂)
   (space : Child.Space (b-176)) (reply : AnswerAt s (b-176) ans)
   (cnt : s.getReg .x10=word n) (base : s.getReg .x11=word idx) (fit : idx+n<150810) :
   Steps keygenImage s 19 25 (prepared s)∧(prepared s).pc=word 11600 ∧
     (prepared s).mem=s.mem∧pass s (prepared s) ∧
     Written (prepared s) b (idx+n) a₁ a₂ (project 120 ans):=by
 have sum : s.getReg .x10+s.getReg .x11=word (idx+n):=by
   rw [cnt,base,BitVec.add_comm,word,word,word,BitVec.ofNat_add]
 have dst : (prepared s).getReg .x11=s.getReg .x16+
     (((s.getReg .x10+s.getReg .x11) <<< (32:Nat)) >>> (27:Nat)):=by rfl
 rw [r.bank,sum,Request.offset fit,BitVec.add_comm] at dst
 have v:=position r.sp space
 have path := block (by unfold placed;decide) b11524 pc
   ⟨v 0 (by decide) (by decide),v 8 (by decide) (by decide),v 16 (by decide) (by decide)⟩
 obtain ⟨lo,hi⟩:=parts reply r.sp
 exact ⟨path,rfl,rfl,by intro j lo hi;interval_cases j <;> rfl,
   ⟨r.sp,sum,dst,r.src,r.dst,lo,hi,(Chain.project120 ans).2.2.symm⟩⟩
end A156.KG.Lookup
end
section
namespace A156.KG.Lookup
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete (Frame Built Line rowOf Away Held lookupFee Output)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
shrincs_block b11600:=run 11600 3
def deposited (s : MachineState):=b11600.res.toState s
theorem row_value (r : Written s b idx a₁ a₂ x) :
  Leaf.Put (Finish.entry (word idx)) (splitNode x) s (deposited s):=by
 intro v
 have row : (deposited s).getMem v =
   if v=s.getReg .x11+16#64 then 0#64
   else if v=s.getReg .x11+8#64 then s.getReg .x12
   else if v=s.getReg .x11+0#64 then s.getReg .x15
   else s.getMem v:=by rfl
 rw [row,r.ptr,r.hi,r.lo,BitVec.add_zero,r.top]
 rfl
def firstLink (s : MachineState) (idx a₁ : Nat):=put32 s (atRec idx 24) (small a₁) 11612
def linked (s : MachineState) (idx a₁ a₂ : Nat) :=
 put32 (firstLink s idx a₁) (atRec idx 28) (small a₂) 11616
theorem deposit (r : Written s b idx a₁ a₂ x) (fit : idx<150810) (pc : s.pc=word 11600) :
  let u:=linked (deposited s) idx a₁ a₂
  Steps keygenImage s 5 5 u∧u.pc=word 11620∧pass s u ∧
   u.getReg .x2=pos (b-176) 16∧u.getReg .x10=word idx:=by
 have ok : Readable (s.getReg .x11):=by rw [r.ptr];exact rec_ok fit
 have q:=block (by unfold placed;decide) b11600 pc ok
 have p:=write (s:=deposited s) (rs:=.x11) (rd:=.x13)
  (δ:=24#64) (k:=11612) (L:=small a₁) (by unfold placed;decide) rfl rfl
  (by change s.getReg .x11+24#64=_;rw [r.ptr];rfl)
  (rec_safe32 fit (show 24<32 by decide) (by decide))
  (by change (s.getReg .x13).truncate 32=_;rw [r.src,Nodes.truncate])
 have z:=write (s:=firstLink (deposited s) idx a₁) (rs:=.x11) (rd:=.x14)
  (δ:=28#64) (k:=11616) (L:=small a₂) (by unfold placed;decide) rfl rfl
  (by change s.getReg .x11+28#64=_;rw [r.ptr];rfl)
  (rec_safe32 fit (show 28<32 by decide) (by decide))
  (by change (s.getReg .x14).truncate 32=_;rw [r.dst,Nodes.truncate])
 exact ⟨(q.trans p).trans z,rfl,by intro j lo hi;interval_cases j <;> rfl,r.sp,r.value⟩
theorem row_effect (r : Written s b idx a₁ a₂ x) (fit : idx<150810) :
   let t:=linked (deposited s) idx a₁ a₂
   Typed t idx x (small a₁) (small a₂) ∧
   ∀ v,Clear idx v→ t.getMem v=s.getMem v:=by
 have cap : (word idx).toNat<150810:=by
   rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
   exact fit
 obtain ⟨pair,stay⟩:=write_plain (i:=11612) (j:=11616) (L:=small a₁) (R:=small a₂)
   (s:=deposited s) (t:=firstLink (deposited s) idx a₁) fit rfl
 refine ⟨⟨fit,immutable_value fit (s:=deposited s) ⟨cap,(row_value r).read⟩ ?_,pair⟩,?_⟩
 · intro j hj
   apply stay
   intro e
   have:=(rec_identity (m:=j) (j:=24) fit fit (by decide) (by omega) e).2
   omega
 · intro v clear
   have low:=clear 0 (by decide)
   rw [rec_zero] at low
   exact (stay v (clear 24 (by decide))).trans
     ((row_value r).outside low (clear 8 (by decide)) (clear 16 (by decide)))
end A156.KG.Lookup
end
section
namespace A156.KG.Lookup
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete (Frame Built Line rowOf Away Held lookupFee Output)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
theorem commit (hk : k<512) (bump : Bump a s k n) (mem : t.mem=s.mem)
   (r : Written t b (idx+n) a₁ a₂ x) (fit : idx+n<150810) :
   Inserted a (linked (deposited t) (idx+n) a₁ a₂) k idx n x (small a₁) (small a₂):=by
 obtain ⟨entry,rest⟩:=row_effect r fit
 have intact (i j : Nat) (hi : i<512) (hj : j<11) :
     cursorField (linked (deposited t) (idx+n) a₁ a₂) i j=cursorField s i j:=by
   have different:=outside_record fit _ (Or.inr (cursor_bounds hi hj).1)
   unfold cursorField MachineState.getWord32
   rw [rest _ different]
   simp only [MachineState.getMem,mem]
 exact ⟨hk,entry,(intact _ _ hk (by decide)).trans bump.count,
   fun i j hi hj ne=>(intact i j hi hj).trans (bump.same i j hi hj ne),
   fun v ne ok=>(rest v ok).trans ((congrFun mem v).trans (bump.far v ne))⟩
theorem install (pc : s.pc=word 11508) (r : Packet s b k a₁ a₂)
  (hk : k<512) (fit : idx+n<150810) (base : cursorField s k 5=small idx)
  (cnt : cursorField s k 7=small n) (space : Child.Space (b-176))
  (reply : AnswerAt s (b-176) ans) :
  ∃ t,Steps keygenImage s 28 34 t∧t.pc=word 11620∧pass s t ∧
   t.getReg .x2=pos (b-176) 16∧t.getReg .x10=word (idx+n) ∧
   Inserted s t k idx n (project 120 ans) (small a₁) (small a₂):=by
 obtain ⟨u,p,here,save,reg,m,i,bump⟩:=count pc r hk fit base cnt
 obtain ⟨q,go,same,stay,w⟩:=projection here reg space (bump.reply hk space reply) m i fit
 obtain ⟨z,last,back,sp,val⟩:=deposit w fit go
 exact ⟨_,(p.trans q).trans z,last,(save.trans stay).trans back,sp,val,commit hk bump same w fit⟩
theorem miss (h : Hash) (ok : g.Fits) (space : Child.Space (b-176)) (top : 176≤b)
  (a : Args s b g.code a₁ a₂) (fit : g.base+n<150810) (p : Quiet work s t m)
  (src : Source t b g.code a₁ a₂ key) (pc : t.pc=word 11344)
  (lab : Label s g.dep g.seqn) (lo : a₁<150810)
  (l : Rec s (word a₁) key.1) (z : Rec s (word a₂) key.2)
  (magic : HasReciprocal s) (base : cursorField s g.code 5=small g.base)
  (cnt : cursorField s g.code 7=small n) :
  let req:=ask g key
  ∃ u v,Walk keygenImage h s v [(req,h req)] (m+72) (m+207) 1∧Return s v ∧
   Private (b-176) s u∧Inserted u v g.code g.base n (project 120 (h req)) (small a₁) (small a₂) ∧
   v.getReg .x10=word (g.base+n):=by
 have priv : Private (b-176) s t:=fun j _=>congrFun p.mem j
 obtain ⟨u,w,here,owned,keep,reg,data⟩:=exchange h ok space src pc (lab.same p.mem)
  lo (recSame l p.mem) (recSame z p.mem) (priv.key space magic)
 have stay:=priv.trans owned
 obtain ⟨v,q,go,back,sp,val,ins⟩:=install here reg ok.lt fit
  ((stay.cursors space ok.lt (by decide)).trans base)
  ((stay.cursors space ok.lt (by decide)).trans cnt) space data
 obtain ⟨v',r,ret,mem,out⟩:=finish go sp top a.sp ((p.saved.trans keep).trans back) val fit
 have steps:=((Walk.ordinary p.path).trans w).trans (Walk.ordinary (q.trans r))
 exact ⟨u,v',steps,ret,stay,ins.move mem,out⟩
end A156.KG.Lookup
end
section
namespace A156.KG.Lookup
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete (Frame Built Line rowOf Away Held lookupFee Output)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
def insert (h : Hash) (g : Stem) (key : Pair) (old : Past) :=
 old ++ [(key,project 120 (h (ask g key)))]
def update (h : Hash) (g : Stem) (key : Pair) (old : Past) : Past :=
 if old.lookup key=none then insert h g key old else old
def trace (h : Hash) (g : Stem) (key : Pair) (old : Past) : Paid.Log :=
 if old.lookup key=none then [(ask g key,h (ask g key))] else []
theorem bind (h : Hash) (rows : List Node) (g : Stem) (key : Pair) (ks : List Pair) (old : Past) :
  watch h (addM (context rows) (9-g.dep) g.seqn (key::ks) old) =
   let next:=watch h (addM (context rows) (9-g.dep) g.seqn ks (update h g key old))
   (trace h g key old ++ next.1,next.2):=by
 rw [addM,update,trace]
 cases e : old.lookup key with
 | none =>
  rw [if_neg (by decide),watch_bind,ask_reference,if_pos rfl,if_pos rfl]
  rfl
 | some x =>
  rw [if_pos (by rfl),if_neg (by simp),if_neg (by simp)]
  rfl
theorem at_insert {pr : Pair × Node} (get : old[j]?=some pr) (h : Hash) (g : Stem) (key : Pair) :
    (insert h g key old)[j]?=some pr:=by
  rw [insert,List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).1,get]
theorem at_update {pr : Pair × Node} (get : old[j]?=some pr) (h : Hash) (g : Stem) (key : Pair) :
    (update h g key old)[j]?=some pr:=by
  rw [update];split
  · exact at_insert get _ _ _
  · exact get
theorem last_insert (h : Hash) (g : Stem) (key : Pair) (old : Past) :
  (insert h g key old)[old.length]?=some (key,project 120 (h (ask g key))):=by
 rw [insert,List.getElem?_append_right le_rfl,Nat.sub_self]
 rfl
theorem len (h : Hash) (g : Stem) (key : Pair) (old : Past) :
   (update h g key old).length ≤ old.length+1:=by
 rw [update];split
 · rw [insert,List.length_append];rfl
 · omega
theorem lookup_append {tail : Past} (miss : old.lookup key=none) :
    (old++tail).lookup key=tail.lookup key:=by
  induction old with
  | nil=>rfl
  | cons z zs ih =>
    obtain ⟨pr,v⟩:=z
    rw [lookup_step] at miss
    rw [List.cons_append,lookup_step]
    split at miss
    · contradiction
    · rename_i e
      rw [if_neg e,ih miss]
theorem read_update (h : Hash) (g : Stem) (key : Pair) (old : Past) :
   let m:=update h g key old
   ∃ x,m.lookup key=some x∧m[slot key old]?=some (key,x):=by
 rw [update]
 cases e : old.lookup key with
 | none =>
   rw [if_pos rfl]
   refine ⟨project 120 (h (ask g key)),?_,?_⟩
   · rw [insert,lookup_append e,List.lookup_cons_self]
   · rw [slot_missing e,last_insert]
 | some x =>
   rw [if_neg (by simp)]
   exact ⟨x,e,slot_found e⟩
end A156.KG.Lookup
end
section
namespace A156.KG.Lookup
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete (Frame Built Line rowOf Away Held lookupFee Output)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
structure Foot (g : Stem) (b idx : Nat) (s t : MachineState) : Prop where
 stack : ∀ v : Word,b≤v.toNat→ t.getMem v=s.getMem v
 other : ∀ i j,i<150810→ j<32→ i≠idx→ t.getMem (atRec i j)=s.getMem (atRec i j)
 slots : ∀ i j,i<512→ j<11→ i≠g.code∨j≠7→ cursorField t i j=cursorField s i j
 tags : ∀ c k,k<51918→ Complete.tag t c k=Complete.tag s c k
 low : ∀ v : Word,v.toNat<2107048→ t.getMem v=s.getMem v
theorem Foot.same (mem : t.mem=s.mem) : Foot g b idx s t :=
 ⟨fun _ _=>congrFun mem _,fun _ _ _ _ _=>congrFun mem _,
  fun _ _ _ _ _=>by simp only [cursorField,MachineState.getWord32,MachineState.getMem,mem],
  fun _ _ _=>by simp only [Complete.tag,MachineState.getWord32,MachineState.getMem,mem],
  fun _ _=>congrFun mem _⟩
theorem Foot.append (f : Frame g b) (p : Private (b-176) s u)
   (z : Inserted u t g.code g.base n x L R) : Foot g b (g.base+n) s t:=by
 have:=f.lower
 refine ⟨fun _ above => (z.away (.inr (by omega))).trans (p _ (.inr (by omega))),
   ?_,?_,?_,fun v low=>(z.away (.inl low)).trans (p v (.inl (by omega)))⟩
 · intro i j hi hj ne
   exact (z.keep hi ne hj).trans (p _ (.inl (by have:=(rec_bound hi hj).2;omega)))
 · intro i j hi hj ne
   refine (z.same _ _ hi hj ne).trans ?_
   unfold cursorField MachineState.getWord32
   rw [p _ (.inl (by have:=(cursor_bounds hi hj).2;omega))]
 · intro kind k hk
   have h : 8447336≤(alignToDword (Complete.ptr kind k)).toNat ∧
       (alignToDword (Complete.ptr kind k)).toNat<15704888:=by
     rw [alignToDword_toNat,BTip.ptrNum _ hk]
     cases kind <;> simp only [BTip.baseOf,if_true,Bool.false_eq_true,if_false] <;> omega
   unfold Complete.tag MachineState.getWord32
   rw [z.away (.inr h.1),p _ (.inl (by omega))]
theorem Foot.record (p : Foot g b idx s t) (hi : i<150810) (ne : i≠idx)
  (r : Rec s (word i) x) : Rec t (word i) x :=
 immutable_value hi r (fun _ hj=>p.other _ _ hi (by omega) ne)
theorem Foot.typed (p : Foot g b idx s t) (ne : i≠idx) (r : Typed s i x L R) :
  Typed t i x L R:=by
 have link (j : Nat) (hj : j=24∨j=28) : t.getWord32 (atRec i j)=s.getWord32 (atRec i j):=by
  unfold MachineState.getWord32
  rw [rec_link r.valid hj,p.other _ _ r.valid (by decide) ne]
 exact ⟨r.valid,p.record r.valid ne r.record,
  (link 24 (by decide)).trans r.pair.left,(link 28 (by decide)).trans r.pair.right⟩
theorem Foot.outside (p : Foot g b idx s t) (f : Frame g b) (r : rowOf g idx) :
   Complete.Away g s t:=by
 have:=g.cut
 have:=f.high
 obtain ⟨_,_⟩:=r
 refine ⟨?_,fun _ _ hi hj diff => p.other _ _ hi hj (by omega),
   fun _ _ hk _=>p.tags _ _ hk,p.low,fun _ above=>p.stack _ (by omega)⟩
 exact fun i j hi hj ne=>p.slots _ _ hi hj (.inl (fun eq=>ne (by rw [eq];exact Below.reflZ _)))
end A156.KG.Lookup
end
section
namespace A156.KG.Lookup
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete (Frame Built Line rowOf Away Held lookupFee Output)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
variable {entry : Pair × Node} {left right : Output}
theorem join_width (nd : 0<g.dep) (fork : g.terminal=false) :
  g.lo.base=g.base+3*g.cap:=by
 change g.base+reserve g.dep g.seqn=_
 unfold reserve increase
 rw [if_neg (Nat.ne_of_gt nd),show leafAt g.dep g.seqn=false from fork]
 rfl
structure StateAt (g : Stem) (s : MachineState) (old : Past) : Prop where
 ok : g.Fits
 deep : 0<g.dep
 fork : g.terminal=false
 lab : Label s g.dep g.seqn
 magic : HasReciprocal s
 base : cursorField s g.code 5=small g.base
 count : cursorField s g.code 7=small old.length
 ledger : Ledger g s g.base old
 len : old.length≤3*g.cap
theorem initial (q : Complete.Completed g b s old e left right)
  (nd : 0<g.dep) (fork : g.terminal=false) (magic : HasReciprocal s) :
  StateAt g s old:=by
 have:=q.head.count
 exact ⟨q.head.fits,nd,fork,q.head.lab,magic,q.head.base,q.head.seen,prior q,by omega⟩
theorem StateAt.same (r : StateAt g s old) (mem : t.mem=s.mem) :
  StateAt g t old:=by
 have eq j : cursorField t g.code j=cursorField s g.code j:=by
  simp only [cursorField,MachineState.getWord32,MachineState.getMem,mem]
 exact ⟨r.ok,r.deep,r.fork,r.lab.same mem,(congrFun mem _).trans r.magic,
   (eq _).trans r.base,(eq _).trans r.count,r.ledger.same mem,r.len⟩
theorem StateAt.own (r : StateAt g s old) (lt : j<3*g.cap) : rowOf g (g.base+j) :=
 ⟨Nat.le_add_right _ _,by rw [join_width r.deep r.fork];omega⟩
theorem below_left (row : rowOf g idx) (left : rowOf g.lo i) : i≠idx :=
 ne_of_gt (lt_of_lt_of_le row.2 left.1)
theorem below_right (row : rowOf g idx) (right : rowOf g.hi j) : j≠idx :=
 ne_of_gt (lt_of_lt_of_le row.2 (le_trans (show g.lo.base≤g.hi.base from Nat.le_add_right _ _) right.1))
theorem Foot.edge (f : Foot g b idx s t) (own : rowOf g idx)
  (entry : Edge g s i key x) (ne : i≠idx) : Edge g t i key x:=by
 obtain ⟨u,v,q,ou,lu,vu,ov,lv,vv⟩:=entry
 exact ⟨u,v,f.typed ne q,ou,lu,f.record lu (below_left own ou) vu,
   ov,lv,f.record lv (below_right own ov) vv⟩
theorem Ledger.append (ledger : Ledger g s g.base old)
   (f : Foot g b (g.base+old.length) s t) (own : rowOf g (g.base+old.length))
   (last : Edge g t (g.base+old.length) key x) : Ledger g t g.base (old++[(key,x)]):=by
 intro j pr get
 by_cases short : j<old.length
 · rw [List.getElem?_append_left short] at get
   exact f.edge own (ledger _ _ get) (by omega)
 have h:=(List.getElem?_eq_some_iff.mp get).1
 rw [List.length_append,List.length_singleton] at h
 have eq : j=old.length:=by omega
 subst j
 rw [List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] at get
 subst pr
 exact last
end A156.KG.Lookup
end
section
namespace A156.KG.Lookup
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete (Frame Built Line rowOf Away Held lookupFee Output)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
structure Children (g : Stem) (s : MachineState) (a₁ a₂ : Nat) (key : Pair) : Prop where
 ownL : rowOf g.lo a₁
 ownR : rowOf g.hi a₂
 left : Rec s (word a₁) key.1
 right : Rec s (word a₂) key.2
theorem StateAt.extended (r : StateAt g s old) (f : Frame g b)
   (lt : old.length<3*g.cap) (q : Children g s a₁ a₂ key)
   (p : Private (b-176) s u)
   (entry : Inserted u t g.code g.base old.length x (small a₁) (small a₂)) :
   Foot g b (g.base+old.length) s t∧StateAt g t (old++[(key,x)]):=by
 have lo:=Complete.fits_id (r.ok.left r.fork) q.ownL
 have hi:=Complete.fits_id (r.ok.right r.fork) q.ownR
 have row:=r.own lt
 have w:=Foot.append f p entry
 have next : Edge g t (g.base+old.length) key x :=
   ⟨a₁,a₂,entry.new,q.ownL,lo,w.record lo (below_left row q.ownL) q.left,
     q.ownR,hi,w.record hi (below_right row q.ownR) q.right⟩
 refine ⟨w,r.ok,r.deep,r.fork,⟨?_,?_⟩,(w.outside f row).literal r.magic,
     (w.slots _ _ r.ok.lt (by decide) (.inr (by decide))).trans r.base,
     ?_,r.ledger.append w row next,?_⟩
 · exact (w.slots _ _ r.ok.lt (by decide) (.inr (by decide))).trans r.lab.level
 · exact (w.slots _ _ r.ok.lt (by decide) (.inr (by decide))).trans r.lab.index
 · rw [List.length_append,List.length_singleton]
   exact entry.count
 · rw [List.length_append,List.length_singleton];omega
def fee (key : Pair) (old : Past) :=
  (if old.lookup key=none then 230 else 26)+28*old.length
theorem call (h : Hash) (f : Frame g b) (r : StateAt g s old)
  (lt : old.length<3*g.cap) (q : Children g s a₁ a₂ key)
  (a : Args s b g.code a₁ a₂) :
  ∃ t n c d,Walk keygenImage h s t (trace h g key old) n c d ∧
   c≤fee key old∧d=(if old.lookup key=none then 1 else 0)∧Return s t ∧
   t.getReg .x10=word (g.base+slot key old)∧Foot g b (g.base+old.length) s t ∧
   StateAt g t (update h g key old):=by
 have fit:=Complete.fits_id r.ok (r.own lt)
 have lo:=Complete.fits_id (r.ok.left r.fork) q.ownL
 have hi:=Complete.fits_id (r.ok.right r.fork) q.ownR
 have top : 176≤b:=by have:=f.lower;omega
 obtain ⟨u,m,p,cost,out,src⟩:=search a top r.ok.lt fit lo hi r.base r.count
  q.left q.right r.ledger
 cases found : old.lookup key with
 | none =>
  have here:=out.2
  rw [found,if_pos rfl] at here
  obtain ⟨v,t,w,ret,priv,ins,id⟩:=miss h r.ok (room r.ok r.fork f) top a fit p src here
   r.lab lo q.left q.right r.magic r.base r.count
  obtain ⟨frame_,state⟩:=r.extended f lt q priv ins
  simp only [trace,fee,update,found,if_true,slot_missing found]
  exact ⟨t,_,_,_,w,by omega,rfl,ret,id,frame_,state⟩
 | some x =>
  obtain ⟨t,w,ret,mem,id,_⟩:=hit a top fit p out src found
  simp only [trace,fee,update,found,reduceCtorEq,if_false]
  exact ⟨t,_,_,_,Walk.ordinary w,by omega,rfl,ret,id,Foot.same mem,r.same mem⟩
end A156.KG.Lookup
end
section
namespace A156.KG.Lookup
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete (Frame Built Line rowOf Away Held lookupFee Output)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
theorem within (h : old.length<3*g.cap) (key : Pair) :
  fee key old+310 ≤ lookupFee g.cap:=by
 unfold fee lookupFee;split <;> omega
end A156.KG.Lookup
end
section
namespace A156.KG.Merge
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete
open A156.KG.Lookup (StateAt Children Foot Edge Ledger)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
variable {ks qs : List Pair} {z₁ z₂ : VT} {left right : Output} {entry : Pair × Node}
def writeRight (s : MachineState) (idx a₂ : Nat) :=
 put32 s (atRec idx 28) (small a₂) 8828
def relink (s : MachineState) (idx a₁ a₂ : Nat) :=
 put32 (writeRight s idx a₂) (atRec idx 24) (small a₁) 8832
theorem refresh (s : MachineState) (ok : idx<150810) (a₁ a₂ : Nat) :
  PairAt (relink s idx a₁ a₂) idx (small a₁) (small a₂):=by
 have p:=rec_align32 ok (show 24<32 by decide) (by decide)
 have w:=rec_align32 ok (show 28<32 by decide) (by decide)
 have ne : atRec idx 28≠atRec idx 24 :=
  fun e=>(by decide : 28≠(24:Nat)) (rec_identity (j:=24) (m:=28) ok ok (by decide) (by decide) e).2
 have d:=adjacent (i:=8828) (j:=8832) (s:=s) (t:=writeRight s idx a₂)
  (L:=small a₂) (R:=small a₁) _ _ w p ne rfl
 exact ⟨d.2,d.1⟩
theorem relink_out (s : MachineState) (ok : idx<150810) (a₁ a₂ : Nat)
   (v : Word) (ne : v≠atRec idx 24) :
   (relink s idx a₁ a₂).getMem v=s.getMem v:=by
 rw [relink,away32 (by rw [rec_link ok (by decide)];exact ne),writeRight,
   away32 (by rw [rec_link ok (by decide)];exact ne)]
theorem relink_slot (ok : idx<150810) (hi : i<512) (hj : j<11) :
  cursorField (relink s idx a₁ a₂) i j=cursorField s i j:=by
 have ne:=outside_record ok _ (Or.inr (cursor_bounds hi hj).1)
 unfold cursorField MachineState.getWord32
 rw [relink_out _ ok _ _ _ (ne 24 (by decide))]
theorem relink_foot (ok : idx<150810) (f : Frame g b) (s : MachineState) (a₁ a₂ : Nat) :
   Foot g b idx s (relink s idx a₁ a₂):=by
 have:=(rec_bound ok (show 24<32 by decide)).2
 have:=f.lower
 refine ⟨fun v above => relink_out _ ok _ _ v (by intro e;rw [e] at above;omega),
   ?_,fun _ _ hi hj _=>relink_slot ok hi hj,?_,
   fun v low=>relink_out _ ok _ _ v (outside_record ok v (.inl low) 24 (by decide))⟩
 · intro i j hi hj ne
   exact relink_out _ ok _ _ _ (fun e=>ne (rec_identity ok hi (by decide) hj e).1)
 · intro kind k hk
   unfold Complete.tag MachineState.getWord32
   have hi : 8424808≤(alignToDword (Complete.ptr kind k)).toNat:=by
     rw [alignToDword_toNat,BTip.ptrNum _ hk]
     cases kind <;> simp only [BTip.baseOf,if_true,Bool.false_eq_true,if_false] <;> omega
   rw [relink_out _ ok _ _ _ (outside_record ok _ (.inr hi) 24 (by decide))]
theorem relink_record (ok : idx<150810) (r : Rec s (word idx) x) (a₁ a₂ : Nat) :
  Rec (relink s idx a₁ a₂) (word idx) x:=by
 apply immutable_value ok r
 intro j hj
 apply relink_out _ ok
 intro e
 have:=(rec_identity (m:=j) (j:=24) ok ok (by decide) (by omega) e).2
 omega
end A156.KG.Merge
end
section
namespace A156.KG.Merge
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete
open A156.KG.Lookup (StateAt Children Foot Edge Ledger)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
variable {ks qs : List Pair} {z₁ z₂ : VT} {left right : Output} {entry : Pair × Node}
theorem carry_children (f : Foot g b idx s t) (row : rowOf g idx)
  (ok : g.Fits) (fork : g.terminal=false)
  (q : Children g s a₁ a₂ key) : Children g t a₁ a₂ key :=
 ⟨q.ownL,q.ownR,
  f.record (fits_id (ok.left fork) q.ownL) (Lookup.below_left row q.ownL) q.left,
  f.record (fits_id (ok.right fork) q.ownR) (Lookup.below_right row q.ownR) q.right⟩
theorem new_edge (ok : g.Fits) (fork : g.terminal=false) (row : rowOf g idx)
  (f : Frame g b) (q : Children g s a₁ a₂ key) (rec_ : Rec s (word idx) x) :
  Edge g (relink s idx a₁ a₂) idx key x:=by
 have fit:=fits_id ok row
 have pair:=carry_children (relink_foot fit f s a₁ a₂) row ok fork q
 exact ⟨a₁,a₂,⟨fit,relink_record fit rec_ a₁ a₂,refresh s fit a₁ a₂⟩,
  pair.ownL,fits_id (ok.left fork) pair.ownL,pair.left,
  pair.ownR,fits_id (ok.right fork) pair.ownR,pair.right⟩
theorem update_links (r : StateAt g s old) (f : Frame g b) (get : old[j]?=some (key,x))
   (q : Children g s a₁ a₂ key) :
   let t:=relink s (g.base+j) a₁ a₂
   StateAt g t old∧PairAt t (g.base+j) (small a₁) (small a₂) ∧
     Foot g b (g.base+j) s t:=by
 have row:=r.own ((List.getElem?_eq_some_iff.mp get).1.trans_le r.len)
 have fit:=fits_id r.ok row
 have delta:=relink_foot fit f s a₁ a₂
 have out:=(delta.outside f row).literal r.magic
 refine ⟨⟨r.ok,r.deep,r.fork,⟨?_,?_⟩,out,?_,?_,?_,r.len⟩,refresh s fit a₁ a₂,delta⟩
 · exact (relink_slot fit r.ok.lt (by decide)).trans r.lab.level
 · exact (relink_slot fit r.ok.lt (by decide)).trans r.lab.index
 · exact (relink_slot fit r.ok.lt (by decide)).trans r.base
 · exact (relink_slot fit r.ok.lt (by decide)).trans r.count
 · intro i pr hit
   by_cases same : i=j
   · subst i
     rw [get,Option.some.injEq] at hit
     subst pr
     obtain ⟨_,_,entry,_⟩:=r.ledger _ _ get
     exact new_edge r.ok r.fork row f q entry.record
   · exact delta.edge row (r.ledger i pr hit) (by omega)
end A156.KG.Merge
end
section
namespace A156.KG.Merge
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete
open A156.KG.Lookup (StateAt Children Foot Edge Ledger)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
variable {ks qs : List Pair} {z₁ z₂ : VT} {left right : Output} {entry : Pair × Node}
structure Guard (g : Stem) (b : Nat) (s t : MachineState) : Prop where
 far : Complete.Away g s t
 stack : ∀ v : Word,b≤v.toNat→ t.getMem v=s.getMem v
 slots : ∀ i j,i<512→ j<11→ i≠g.code∨j≠7∧j≠9→ cursorField t i j=cursorField s i j
 child : ∀ i j,i<150810→ j<32→ g.lo.base ≤ i→ t.getMem (atRec i j)=s.getMem (atRec i j)
 tags : ∀ c i,i<51918→ g.lo.off ≤ i→ Complete.tag t c i=Complete.tag s c i
theorem Guard.trans (p : Guard g b s t) (q : Guard g b t u) : Guard g b s u :=
 ⟨p.far.trans q.far,fun _ h=>(q.stack _ h).trans (p.stack _ h),
  fun _ _ hi hj ne=>(q.slots _ _ hi hj ne).trans (p.slots _ _ hi hj ne),
  fun _ _ hi hj low=>(q.child _ _ hi hj low).trans (p.child _ _ hi hj low),
  fun _ _ hi low=>(q.tags _ _ hi low).trans (p.tags _ _ hi low)⟩
theorem Guard.same (mem : t.mem=s.mem) : Guard g b s t :=
 ⟨Complete.Away.stable g (StableMem.same mem),fun _ _=>congrFun mem _,
  fun _ _ _ _ _=>by simp only [cursorField,MachineState.getWord32,MachineState.getMem,mem],
  fun _ _ _ _ _=>congrFun mem _,
  fun _ _ _ _=>by simp only [Complete.tag,MachineState.getWord32,MachineState.getMem,mem]⟩
theorem Guard.foot (f : Frame g b) (r : rowOf g idx) (p : Foot g b idx s t) : Guard g b s t :=
 ⟨p.outside f r,p.stack,fun _ _ hi hj ne=>p.slots _ _ hi hj (ne.imp_right And.left),
  fun _ _ hi hj low=>p.other _ _ hi hj (ne_of_gt (lt_of_lt_of_le r.2 low)),
  fun _ _ hi _=>p.tags _ _ hi⟩
theorem Guard.count (f : Frame g b) (ok : g.Fits) :
   Guard g b s (BTip.setCount s g 9 n pc):=by
 have:=f.lower
 have h : 9<11:=by decide
 have a:=BTip.area_count (s:=s) (n:=n) (pc:=pc) ok f (Or.inl rfl : 9=9∨9=10)
 exact ⟨a.far,fun _ ht => BTip.count_clear ok h (.inr (by omega)),
   fun _ _ hi hj ne=>BTip.count_there ok h hi hj (ne.imp_right And.right),
   fun _ _ hi hj _=>a.all _ _ hi hj,fun _ _ hi _=>BTip.count_array ok h hi⟩
theorem Guard.tag (f : Frame g b) (ok : g.Fits) (nd : 0<g.dep) (lt : j<g.cap) :
   Guard g b s (BTip.putTag s use_ (g.off+j) i pc):=by
 have:=f.lower
 have:=rank_room ok nd
 have cap : g.off+j<51918:=by omega
 have a:=BTip.area_tag (s:=s) (i:=i) (use_:=use_) (pc:=pc) ok nd f lt
 exact ⟨a.far,fun _ ht => BTip.tag_clear cap (.inr (by omega)),
   fun _ _ hi hj _=>BTip.tag_cursor cap hi hj,
   fun _ _ hi hj _=>a.all _ _ hi hj,fun _ _ hi lo=>BTip.tag_there cap hi (.inr (by omega))⟩
theorem Guard.view {other : Stem} (p : Guard g b s t) (ok : other.Fits)
    (ord : g.code<other.code) (data : g.lo.base≤other.base) (ranks : g.lo.off≤other.off) :
    View other s t:=by
  refine ⟨⟨?_,fun _ lo _=>Keeps.from_words (fun hi _ hj=>p.child _ _ hi hj (data.trans lo))⟩,
    fun _ _ row rec_=>immutable_value (fits_id ok row) rec_
      (fun _ hj=>p.child _ _ (fits_id ok row) (by omega) (data.trans row.1)),?_⟩
  · intro i j hi hj below
    exact p.slots _ _ hi hj (.inl (ne_of_gt (ord.trans_le below.geZ)))
  · intro kind i lo hi
    exact p.tags _ _ (lt_of_lt_of_le hi ((rank_cut other).trans ok.ranks)) (ranks.trans lo)
theorem Guard.childL (p : Guard g b s t) (ok : g.lo.Fits) : View g.lo s t :=
 p.view ok g.before_left le_rfl le_rfl
theorem Guard.childR (p : Guard g b s t) (ok : g.hi.Fits) : View g.hi s t :=
 p.view ok g.before_right g.lo.begin_le (rank_lower g.lo)
end A156.KG.Merge
end
section
namespace A156.KG.Merge
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete
open A156.KG.Lookup (StateAt Children Foot Edge Ledger)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
variable {ks qs : List Pair} {z₁ z₂ : VT} {left right : Output} {entry : Pair × Node}
variable {fs cs : List Pair} {kind : Bool} {new : Past}
structure Indexes (g : Stem) (s : MachineState) (old : Past) (kind : Bool) (ks : List Pair) : Prop where
 cap : ks.length≤g.cap
 data : ∀ j key,ks[j]?=some key→ ∃ i x,
  Complete.tag s kind (g.off+j)=small (g.base+i) ∧
  old[i]?=some (key,x)∧old.lookup key=some x
theorem Indexes.nil (g : Stem) (s : MachineState) (m : Past) (kind : Bool) :
  Indexes g s m kind [] :=
 ⟨Nat.zero_le _,fun j key h=>by simp at h⟩
theorem Indexes.move (v : Indexes g s old kind ks)
  (tag : ∀ j,j<ks.length→ Complete.tag t kind (g.off+j)=Complete.tag s kind (g.off+j)) :
  Indexes g t old kind ks:=by
 refine ⟨v.cap,?_⟩
 intro j key hit
 obtain ⟨i,x,e,get,first⟩:=v.data _ _ hit
 exact ⟨i,x,(tag j (List.getElem?_eq_some_iff.mp hit).1).trans e,get,first⟩
theorem Indexes.updated (v : Indexes g s old kind ks) (h : Hash) (key : Pair) :
   Indexes g s (Lookup.update h g key old) kind ks:=by
 refine ⟨v.cap,?_⟩
 intro j k hit
 obtain ⟨i,x,e,get,first⟩:=v.data _ _ hit
 refine ⟨i,x,e,Lookup.at_update get _ _ _,?_⟩
 rw [Lookup.update];split
 · rw [Lookup.insert,List.lookup_append,first];rfl
 · exact first
theorem Indexes.add (v : Indexes g s old kind ks)
   (lt : ks.length<g.cap)
   (tag : Complete.tag s kind (g.off+ks.length)=small (g.base+i))
   (get : old[i]?=some (key,x)) (first : old.lookup key=some x) :
   Indexes g s old kind (ks++[key]):=by
 refine ⟨by rw [List.length_append,List.length_singleton];omega,?_⟩
 intro j k hit
 by_cases before : j<ks.length
 · rw [List.getElem?_append_left before] at hit
   exact v.data j k hit
 have hj:=(List.getElem?_eq_some_iff.mp hit).1
 rw [List.length_append,List.length_singleton] at hj
 have same : j=ks.length:=by omega
 subst j
 rw [List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] at hit
 subst k
 exact ⟨i,x,tag,get,first⟩
theorem Indexes.position (v : Indexes g s old kind ks) (hit : ks[j]?=some key) :
  ∃ i,Complete.tag s kind (g.off+j)=small (g.base+i) ∧
   (old.map Prod.snd)[i]?=some (answerAt old key):=by
 obtain ⟨i,x,tag,get,first⟩:=v.data _ _ hit
 exact ⟨i,tag,by rw [List.getElem?_map,get,answerAt,first];rfl⟩
theorem Indexes.line (v : Indexes g s old kind ks) (st : StateAt g s old) :
  Line g s kind (ks.map (answerAt old)):=by
 refine ⟨by rw [List.length_map];exact v.cap,?_⟩
 intro j x hit
 rw [List.getElem?_map,Option.map_eq_some_iff] at hit
 obtain ⟨key,keyAt,rfl⟩:=hit
 obtain ⟨i,tag,get⟩:=v.position keyAt
 have hi:=(List.getElem?_eq_some_iff.mp get).1
 rw [List.length_map] at hi
 exact ⟨g.base+i,st.own (hi.trans_le st.len),tag,st.ledger.bank _ _ get⟩
end A156.KG.Merge
end
section
namespace A156.KG.Merge
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete
open A156.KG.Lookup (StateAt Children Foot Edge Ledger)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
variable {ks qs : List Pair} {z₁ z₂ : VT} {left right : Output} {entry : Pair × Node}
variable {fs cs : List Pair} {kind : Bool} {new : Past}
structure Fixed (g : Stem) (s : MachineState) (e : Half) (left right : Output) : Prop where
 ok : g.Fits
 deep : 0<g.dep
 fork : g.terminal=false
 cap : cursorField s g.code 4=small g.cap
 off : cursorField s g.code 6=small g.off
 mask : cursorField s g.code 3=small (2^g.bits-1)
 zero : cursorField s g.code 10=0
 lhs : Built g.lo s e.l left.2.1 left.2.2
 rhs : Built g.hi s e.r right.2.1 right.2.2
theorem Fixed.move (c : Fixed g s e left right) (delta : Guard g b s t) :
  Fixed g t e left right :=
 ⟨c.ok,c.deep,c.fork,
  (delta.slots _ _ c.ok.lt (by decide) (.inr (by decide))).trans c.cap,
  (delta.slots _ _ c.ok.lt (by decide) (.inr (by decide))).trans c.off,
  (delta.slots _ _ c.ok.lt (by decide) (.inr (by decide))).trans c.mask,
  (delta.slots _ _ c.ok.lt (by decide) (.inr (by decide))).trans c.zero,
  c.lhs.transfer (delta.childL c.lhs.ok),c.rhs.transfer (delta.childR c.rhs.ok)⟩
theorem Fixed.same (c : Fixed g s e left right) (mem : t.mem=s.mem) :
  Fixed g t e left right:=c.move (Guard.same (b:=0) mem)
structure Lists (g : Stem) (s : MachineState) (old : Past) (fs cs : List Pair) : Prop where
 bank : StateAt g s old
 f : Indexes g s old false fs
 c : Indexes g s old true cs
 count : cursorField s g.code 9=small fs.length
 used : old.length≤g.cap+fs.length+cs.length
theorem Lists.free (a : Lists g s old fs cs) (pending : fs.length<g.cap∨cs.length<g.cap) :
  old.length<3*g.cap:=by
 have:=a.f.cap
 have:=a.c.cap
 have:=a.used
 omega
theorem Lists.same (r : Lists g s old fs cs) (mem : t.mem=s.mem) : Lists g t old fs cs:=by
 have eq (kind k) : Complete.tag t kind k=Complete.tag s kind k:=by
  simp only [Complete.tag,MachineState.getWord32,MachineState.getMem,mem]
 exact ⟨r.bank.same mem,r.f.move (fun _ _=>eq _ _),r.c.move (fun _ _=>eq _ _),
  by simpa only [cursorField,MachineState.getWord32,MachineState.getMem,mem] using r.count,r.used⟩
theorem start (q : Completed g b s old e left right) (nd : 0<g.dep) (fork : g.terminal=false)
  (magic : HasReciprocal s) :
  Fixed g s e left right∧Lists g s old [] [] :=
 ⟨⟨q.head.fits,nd,fork,q.head.cap,q.head.off,q.head.mask,q.head.c,q.first,q.second⟩,
  ⟨Lookup.initial q nd fork magic,Indexes.nil _ _ _ _,Indexes.nil _ _ _ _,q.head.f,q.head.count⟩⟩
theorem through_array (st : StateAt g s old) (p : BTip.Area g b s t) : StateAt g t old:=by
 have ok:=st.ok
 refine ⟨ok,st.deep,st.fork,⟨?_,?_⟩,p.far.literal st.magic,?_,?_,?_,st.len⟩
 · exact (p.slot 0 (by decide) (by decide) (by decide)).trans st.lab.level
 · exact (p.slot 1 (by decide) (by decide) (by decide)).trans st.lab.index
 · exact (p.slot 5 (by decide) (by decide) (by decide)).trans st.base
 · exact (p.slot 7 (by decide) (by decide) (by decide)).trans st.count
 · intro j pr get
   obtain ⟨u,v,q,ou,lu,vu,ov,lv,vv⟩:=st.ledger _ _ get
   exact ⟨u,v,Keeps.from_words (fun hi _ hj=>p.all _ _ hi hj) q,
     ou,lu,p.record lu vu,ov,lv,p.record lv vv⟩
end A156.KG.Merge
end
section
namespace A156.KG.Merge
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete
open A156.KG.Lookup (StateAt Children Foot Edge Ledger)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
variable {ks qs : List Pair} {z₁ z₂ : VT} {left right : Output} {entry : Pair × Node}
variable {fs cs : List Pair} {kind : Bool} {new : Past}
structure Pending (g : Stem) (s : MachineState) (old : Past) (fs cs : List Pair)
  (key : Pair) (idx k : Nat) : Prop where
 bank : StateAt g s old
 f : Indexes g s old false fs
 c : Indexes g s old true cs
 count : cursorField s g.code 9=small k
 used : old.length≤g.cap+fs.length+cs.length+1
 value : ∃ x,old.lookup key=some x∧old[idx]?=some (key,x)
theorem Pending.row (p : Pending g s old fs cs key idx k) : rowOf g (g.base+idx):=by
 obtain ⟨_,_,hit⟩:=p.value
 exact p.bank.own ((List.getElem?_eq_some_iff.mp hit).1.trans_le p.bank.len)
theorem Pending.transfer (p : Pending g s old fs cs key idx k)
   (q : StateAt g t old)
   (tag : ∀ kind i,i<51918→ Complete.tag t kind i=Complete.tag s kind i)
   (cnt : cursorField t g.code 9=small n) : Pending g t old fs cs key idx n:=by
 have:=(rank_room q.ok q.deep).2
 have:=p.f.cap
 have:=p.c.cap
 exact ⟨q,p.f.move (fun _ hj => tag _ _ (by omega)),p.c.move (fun _ hj => tag _ _ (by omega)),
   cnt,p.used,p.value⟩
theorem Pending.same (p : Pending g s old fs cs key idx k) (mem : t.mem=s.mem) :
  Pending g t old fs cs key idx k :=
 p.transfer (p.bank.same mem)
  (fun _ _ _=>by simp only [Complete.tag,MachineState.getWord32,MachineState.getMem,mem])
  (by simpa only [cursorField,MachineState.getWord32,MachineState.getMem,mem] using p.count)
theorem Pending.refresh (p : Pending g s old fs cs key idx k)
  (f : Frame g b) (q : Children g s a₁ a₂ key) :
  let t:=relink s (g.base+idx) a₁ a₂
  Guard g b s t∧Pending g t old fs cs key idx k ∧
   PairAt t (g.base+idx) (small a₁) (small a₂):=by
 obtain ⟨_,_,hit⟩:=p.value
 obtain ⟨r,pair,d⟩:=update_links p.bank f hit q
 exact ⟨Guard.foot f p.row d,p.transfer r d.tags
  ((d.slots _ _ r.ok.lt (by decide) (.inr (by decide))).trans p.count),pair⟩
theorem Pending.increment (p : Pending g s old fs cs key idx fs.length) (f : Frame g b) :
  Pending g (BTip.setCount s g 9 (fs.length+1) pc) old fs cs key idx (fs.length+1):=by
 have ok:=p.bank.ok
 exact p.transfer (through_array p.bank (BTip.area_count ok f (.inl rfl)))
  (fun _ _ hi=>BTip.count_array ok (by decide) hi) (BTip.count_here ok (by decide))
theorem Lists.prepare (a : Lists g s old fs cs)
   (q : StateAt g t (Lookup.update h g key old))
   (p : Foot g b (g.base+old.length) s t) :
   Pending g t (Lookup.update h g key old) fs cs key (Lookup.slot key old) fs.length:=by
 have:=(rank_room q.ok q.deep).2
 have:=a.f.cap
 have:=a.c.cap
 exact ⟨q,(a.f.updated h key).move (fun _ hj => p.tags _ _ (by omega)),
   (a.c.updated h key).move (fun _ hj=>p.tags _ _ (by omega)),
   (p.slots _ _ q.ok.lt (by decide) (.inr (by decide))).trans a.count,
   (Lookup.len _ _ _ _).trans (Nat.add_le_add_right a.used 1),Lookup.read_update h g key old⟩
end A156.KG.Merge
end
section
namespace A156.KG.Merge
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
open A156.KG.Complete
open A156.KG.Lookup (StateAt Children Foot Edge Ledger)
variable {goal rem_ : Nat} {xs : List Node}
variable {a₁ a₂ n₁ n₂ pc ret off : Nat} {us ys : List Node} {p₁ p₂ : Pair}
variable {key : Pair} {side : Bool} {u₁ u₂ : Node}
variable {ks qs : List Pair} {z₁ z₂ : VT} {left right : Output} {entry : Pair × Node}
variable {fs cs : List Pair} {kind : Bool} {new : Past}
theorem Pending.pushF (p : Pending g s old fs cs key idx (fs.length+1))
   (f : Frame g b) (lt : fs.length<g.cap) :
   Lists g (BTip.putTag s false (g.off+fs.length) (g.base+idx) pc) old (fs++[key]) cs:=by
 have r:=p.bank
 have:=(rank_room r.ok r.deep).2
 have hi : g.off+fs.length<51918:=by omega
 have:=p.c.cap
 obtain ⟨x,first,get⟩:=p.value
 refine ⟨through_array r (BTip.area_tag r.ok r.deep f lt),?_,?_,?_,?_⟩
 · exact Indexes.add (p.f.move (fun _ hj => BTip.tag_there hi (by omega) (.inr (by omega))))
     lt (BTip.tag_here hi) get first
 · exact p.c.move (fun _ hj=>BTip.tag_there hi (by omega) (.inl (by decide)))
 · rw [List.length_append,List.length_singleton]
   exact (BTip.tag_cursor hi r.ok.lt (by decide)).trans p.count
 · have:=p.used;rw [List.length_append,List.length_singleton];omega
theorem Pending.pushC (p : Pending g s old fs cs key idx fs.length)
   (f : Frame g b) (lt : cs.length<g.cap) :
   Lists g (BTip.putTag s true (g.off+cs.length) (g.base+idx) pc) old fs (cs++[key]):=by
 have r:=p.bank
 have:=(rank_room r.ok r.deep).2
 have hi : g.off+cs.length<51918:=by omega
 have:=p.f.cap
 obtain ⟨x,first,get⟩:=p.value
 refine ⟨through_array r (BTip.area_tag r.ok r.deep f lt),?_,?_,?_,?_⟩
 · exact p.f.move (fun _ hj=>BTip.tag_there hi (by omega) (.inl (by decide)))
 · exact Indexes.add (p.c.move (fun _ hj => BTip.tag_there hi (by omega) (.inr (by omega))))
     lt (BTip.tag_here hi) get first
 · exact (BTip.tag_cursor hi r.ok.lt (by decide)).trans p.count
 · have:=p.used;rw [List.length_append,List.length_singleton];omega
theorem Lists.query (h : Hash) (r : Lists g s old fs cs)
  (f : Frame g b) (pending : fs.length<g.cap∨cs.length<g.cap)
  (q : Children g s a₁ a₂ key) (arg : Lookup.Args s b g.code a₁ a₂) :
  ∃ t n c d,Walk keygenImage h s t (Lookup.trace h g key old) n c d ∧
   c+310≤lookupFee g.cap∧Return s t∧t.getReg .x10=word (g.base+Lookup.slot key old) ∧
   Guard g b s t∧Pending g t (Lookup.update h g key old) fs cs key
    (Lookup.slot key old) fs.length∧Children g t a₁ a₂ key:=by
 have lt:=r.free pending
 obtain ⟨t,n,c,d,walk,cost,_,back,id,step,out⟩:=Lookup.call h f r.bank lt q arg
 have row:=r.bank.own lt
 exact ⟨t,n,c,d,walk,(Nat.add_le_add_right cost 310).trans (Lookup.within lt key),
  back,id,Guard.foot f row step,r.prepare out step,carry_children step row r.bank.ok r.bank.fork q⟩
end A156.KG.Merge
end
