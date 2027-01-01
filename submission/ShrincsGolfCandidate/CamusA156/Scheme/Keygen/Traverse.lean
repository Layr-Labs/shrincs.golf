-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Keygen.MergeCompact
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
section
namespace A156.KG.Traverse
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
open A156.KG.Merge
open A156.KG.BTip (Area Channels Compare Sweep appendUnique screened)
variable {todo zs : List Node} {len end_ : Nat}
open A156.KG.Compact
variable {aL aR iL iR : Nat} {α β : VT} {as bs : List VT}
theorem chosen (a : Built g s z raw X) (get : X[j]?=some α) :
  ∃ k,rowOf g k∧Complete.tag s true (g.off+j)=small k∧Rec s (word k) α.val:=by
 exact a.usable.data j α.val (by rw [List.getElem?_map,get,Option.map_some])
theorem mask_small (r : g.Fits) : 2^g.bits - 1 < 2^31:=by
 have h:=Nat.pow_le_pow_right (n:=2) (by decide) r.level.1
 omega
theorem id_lt (ok : g.Fits) (r : rowOf g i) : i<150810:=fits_id ok r
theorem thumb (ok : g.Fits) (x y : Node) :
  ((((splitNode y).x ^^^ (splitNode x).x) &&& word (2^g.bits-1)) != 0#64)=
   !agree g.bits x y:=by
 have:=ok.level.1
 rw [←lowMatch_ok g.bits (by omega)]
 rfl
theorem bound (ok : g.Fits) (nd : 0<g.dep) (lt : i<g.cap) : g.off+i<51918 :=
 lt_of_lt_of_le (Nat.add_lt_add_left lt _) (rank_room ok nd).2
end A156.KG.Traverse
end
section
namespace A156.KG.Traverse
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
open A156.KG.Merge
open A156.KG.BTip (Area Channels Compare Sweep appendUnique screened)
variable {todo zs : List Node} {len end_ : Nat}
open A156.KG.Compact
variable {aL aR iL iR : Nat} {α β : VT} {as bs : List VT}
attribute [local irreducible] watch context Compact.collect
structure Span (g : Stem) (b : Nat) (s t : MachineState) (h : Hash) (rows : List Node)
  (old : Past) (ks : List Pair) (fee : Nat) : Prop where
 delta : Guard g b s t
 run : ∃ n c d,Walk keygenImage h s t (collect h rows g ks old).1 n c d ∧
  c ≤ fee+ks.length*lookupFee g.cap
theorem Span.nil (p : Steps keygenImage s n m t) (same : t.mem=s.mem) :
   Span g b s t h rows old [] m:=by
 refine ⟨Guard.same same,n,m,0,?_,?_⟩
 · rw [collect_nil];exact Walk.ordinary p
 · simp
theorem Span.skip (h : Hash) (rows : List Node) (g : Stem) (b : Nat)
  (s : MachineState) (old : Past) : Span g b s s h rows old [] 0 :=
 Span.nil (Steps.refl s) rfl
theorem Span.single (p : Walk keygenImage h s t (Lookup.trace h g key old) n m k)
  (delta : Guard g b s t) (fee : m≤lookupFee g.cap) :
  Span g b s t h rows old [key] 0:=by
 refine ⟨delta,n,m,k,?_,by simpa using fee⟩
 rw [collect_cons,collect_nil]
 simpa only [List.append_nil] using p
theorem update_single :
  (collect h rows g [key] old).2=Lookup.update h g key old:=by
 rw [collect_cons,collect_nil]
theorem Span.join (w₁ : Span g b s t h rows old ks n)
   (w₂ : Span g b t u h rows (collect h rows g ks old).2 qs m) :
   Span g b s u h rows old (ks++qs) (n+m):=by
 obtain ⟨n₁,c₁,d₁,p,a⟩:=w₁.run
 obtain ⟨n₂,c₂,d₂,q,z⟩:=w₂.run
 refine ⟨w₁.delta.trans w₂.delta,n₁+n₂,c₁+c₂,d₁+d₂,?_,?_⟩
 · rw [collect_append];exact p.trans q
 · rw [List.length_append,Nat.add_mul];omega
theorem Span.pre (p : Steps keygenImage s i k t) (same : t.mem=s.mem)
  (w : Span g b t u h rows old ks n) : Span g b s u h rows old ks (k+n):=by
 obtain ⟨n₁,c₁,d₁,q,z⟩:=w.run
 exact ⟨(Guard.same same).trans w.delta,_,_,_,(Walk.ordinary p).trans q,by omega⟩
theorem Span.post (w : Span g b s t h rows old ks n) (p : Steps keygenImage t i k u)
  (same : u.mem=t.mem) : Span g b s u h rows old ks (n+k):=by
 obtain ⟨n₁,c₁,d₁,q,z⟩:=w.run
 have a:=q.trans (Walk.ordinary p)
 rw [List.append_nil] at a
 exact ⟨w.delta.trans (Guard.same same),_,_,_,a,by omega⟩
theorem Span.weaken (w : Span g b s t h rows old ks n) (m' : n ≤ m) :
  Span g b s t h rows old ks m:=by
 obtain ⟨n₁,c₁,d₁,q,z⟩:=w.run
 exact ⟨w.delta,_,_,_,q,by omega⟩
theorem stack_same (fr : Frame g b) (d : Guard g b s t) (hj : j<14) :
  t.getMem (frameAt b j)=s.getMem (frameAt b j):=d.stack _ (by rw [fr.room.addr hj];omega)
end A156.KG.Traverse
end
section
namespace A156.KG.Traverse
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
open A156.KG.Merge
open A156.KG.BTip (Area Channels Compare Sweep appendUnique screened)
variable {todo zs : List Node} {len end_ : Nat}
open A156.KG.Compact
variable {aL aR iL iR : Nat} {α β : VT} {as bs : List VT}
def Scratch (b : Nat) (s t : MachineState) :=
 ∀ v : Word,v.toNat<b∨b+48≤v.toNat→ t.getMem v=s.getMem v
theorem Scratch.same (p : t.mem=s.mem) : Scratch b s t:=fun v _=>congrFun p v
theorem Scratch.trans (p : Scratch b s t) (q : Scratch b t u) : Scratch b s u :=
 fun v h=>(q v h).trans (p v h)
theorem Scratch.stable (q : Scratch b s t) (fr : Frame g b) : StableMem s t:=by
 have:=fr.lower
 have:=fr.high
 exact fun _ h=>q _ (by omega)
theorem Scratch.held (q : Scratch b s t) : Held b s t :=
 fun v h=>q _ (.inr (by omega))
theorem Scratch.array (q : Scratch b s t) (fr : Frame g b) (h : j<51918) :
  Complete.tag t use_ j=Complete.tag s use_ j:=by
 unfold Complete.tag MachineState.getWord32
 rw [q.stable fr _ (Or.inl ?_)]
 cases use_ <;> simp only [Complete.ptr,Root.addr,word,if_true,Bool.false_eq_true,if_false,
  alignToDword_toNat,BitVec.toNat_ofNat] <;> omega
theorem Scratch.guard (q : Scratch b s t) (fr : Frame g b) : Guard g (b+48) s t:=by
 have w:=q.stable fr
 exact ⟨Complete.Away.stable _ w,fun v e=>q v (.inr e),
  fun _ _ lo hi _=>w.cursor lo hi,fun _ _ lo hi _=>w.entry lo hi,fun _ _ hj _=>q.array fr hj⟩
theorem Scratch.lists (q : Scratch b s t) (fr : Frame g b) (ls : Lists g s old fs cs) :
  Lists g t old fs cs:=by
 have w:=q.stable fr
 have p : Area g b s t:=⟨q.held,Complete.Away.stable _ w,fun _ _ lo hi=>w.entry lo hi,
  fun _ hi _ _=>w.cursor ls.bank.ok.lt hi⟩
 have ht {n : Nat} (hn : n<g.cap):=bound ls.bank.ok ls.bank.deep hn
 exact ⟨through_array ls.bank p,
  ls.f.move (fun _ hj=>q.array fr (ht (hj.trans_le ls.f.cap))),
  ls.c.move (fun _ hj=>q.array fr (ht (hj.trans_le ls.c.cap))),
  (w.cursor ls.bank.ok.lt (by decide)).trans ls.count,ls.used⟩
theorem Scratch.parent (q : Scratch b s t) (fr : Frame g b) :
  t.getMem (frameAt b 6)=s.getMem (frameAt b 6) :=
 q _ (.inr (by rw [fr.room.addr (by decide)]))
structure Stored (g : Stem) (b : Nat) (s : MachineState) : Prop where
 sp : s.getReg .x2=word b
 cursor : s.getReg .x20=Child.ptr g.lo.code
 lo : s.getMem (frameAt b 0)=word g.lo.code
 addr : s.getMem (frameAt b 1)=word (44*g.code)
 link : s.getMem (frameAt b 2)=word (44*g.lo.code)
 code : s.getMem (frameAt b 3)=word g.code
 parent : s.getMem (frameAt b 6)=Child.ptr g.code
theorem Stored.same (z : Stored g b s) (mem : t.mem=s.mem)
  (sp : t.getReg .x2=s.getReg .x2) (base : t.getReg .x20=s.getReg .x20) : Stored g b t :=
 ⟨sp.trans z.sp,base.trans z.cursor,(congrFun mem _).trans z.lo,(congrFun mem _).trans z.addr,
  (congrFun mem _).trans z.link,(congrFun mem _).trans z.code,(congrFun mem _).trans z.parent⟩
end A156.KG.Traverse
end
section
namespace A156.KG.Traverse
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
open A156.KG.Merge
open A156.KG.BTip (Area Channels Compare Sweep appendUnique screened)
variable {todo zs : List Node} {len end_ : Nat}
open A156.KG.Compact
variable {aL aR iL iR : Nat} {α β : VT} {as bs : List VT}
def addrOf (i : Nat) : Addr:=⟨some (.reg .x2),word (8*i)⟩
theorem addr_eq (sp : s.getReg .x2=word b) (i : Nat) :
  (addrOf i).eval s=frameAt b i:=by
 change s.getReg .x2 + word (8*i)=word (b+8*i)
 rw [sp,word,word,word,BitVec.ofNat_add]
theorem access (fr : Frame g b) (sp : s.getReg .x2=word b) (hi : i<14) :
  accessValid ((addrOf i).eval s) 8=true:=by
 rw [addr_eq sp]
 exact fr.room.valid hi
theorem apart (fr : Frame g b) (hi : i<14) (hj : j<14) (ne : i≠j) :
  frameAt b i ≠ frameAt b j:=by
 intro h
 have q:=congrArg BitVec.toNat h
 rw [fr.room.addr hi,fr.room.addr hj] at q
 omega
structure Save (b : Nat) (s t : MachineState) (i j : Nat) (x y : Word) : Prop where
 private_ : Scratch b s t
 first : t.getMem (frameAt b i)=x
 second : t.getMem (frameAt b j)=y
 other : ∀ k,k<14→ k≠i→ k≠j→ t.getMem (frameAt b k)=s.getMem (frameAt b k)
theorem saves {op : Result} {x y : E} (fr : Frame g b) (sp : s.getReg .x2=word b)
    (hi : i<6) (hj : j<6) (ne : i≠j)
    (mem : op.st.mem=[(addrOf i,x),(addrOf j,y)]) :
    Save b s (op.toState s) i j (x.eval s) (y.eval s):=by
  have a:=fr.room.addr (show i<14 by omega)
  have z:=fr.room.addr (show j<14 by omega)
  have change_ (w : Word) : (op.toState s).getMem w =
      if w=frameAt b i then x.eval s else if w=frameAt b j then y.eval s else s.getMem w:=by
    rw [Result.toState_getMem,mem,memEval,memEval,memEval,addr_eq sp,addr_eq sp]
  refine ⟨?_,?_,?_,?_⟩
  · intro w h
    have h₁ : w≠frameAt b i:=by intro e;rw [e] at h;omega
    have h₂ : w≠frameAt b j:=by intro e;rw [e] at h;omega
    rw [change_,if_neg h₁,if_neg h₂]
  · rw [change_,if_pos rfl]
  · rw [change_,if_neg (apart fr (by omega) (by omega) ne.symm),if_pos rfl]
  · intro k hk h₁ h₂
    rw [change_,if_neg (apart fr hk (by omega) h₁),if_neg (apart fr hk (by omega) h₂)]
theorem saved_base (q : Save b s t 4 5 v w) (r : Stored g b s)
  (sp : t.getReg .x2=s.getReg .x2) (base : t.getReg .x20=s.getReg .x20) : Stored g b t :=
 ⟨sp.trans r.sp,base.trans r.cursor,
  (q.other _ (by decide) (by decide) (by decide)).trans r.lo,
  (q.other _ (by decide) (by decide) (by decide)).trans r.addr,
  (q.other _ (by decide) (by decide) (by decide)).trans r.link,
  (q.other _ (by decide) (by decide) (by decide)).trans r.code,
  (q.other _ (by decide) (by decide) (by decide)).trans r.parent⟩
end A156.KG.Traverse
end
section
namespace A156.KG.Traverse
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
open A156.KG.Merge
open A156.KG.BTip (Area Channels Compare Sweep appendUnique screened)
variable {todo zs : List Node} {len end_ : Nat}
open A156.KG.Compact
variable {aL aR iL iR : Nat} {α β : VT} {as bs : List VT}
shrincs_block b8736:=Complete.run 8736 4
shrincs_block b8756:=Complete.run 8756 4
shrincs_block b8776:=Complete.run 8776 3
theorem right_id (pc : s.pc=word 8732) (r : Fixed g s e left right)
   (base : s.getReg .x20=Child.ptr g.lo.code) (adr : s.getReg .x27=word 8447336)
   (current : s.getReg .x24=word j) (get : right.2.2[j]?=some β) :
   ∃ t aR,Part [.x18] s t 6∧t.pc=word 8756∧t.getReg .x11=s.getReg .x11 ∧
     t.getReg .x18=word aR∧rowOf g.hi aR∧Rec s (word aR) β.val:=by
 obtain ⟨k,h,tag,rec_⟩:=chosen r.rhs get
 have lim:=id_lt r.rhs.ok h
 have valid:=bound r.rhs.ok r.rhs.deep (lt_of_lt_of_le
   (List.getElem?_eq_some_iff.mp get).1 r.rhs.use_bound)
 have p := load_part (rs:=[.x18]) (rd:=.x10) (.inr (by decide)) <|
   right_load (s:=s) (g:=g) (mode:=.w) (m:=8732) (j:=6) (by unfold placed;decide)
     rfl pc base r.rhs.ok (by decide) r.rhs.offset (by omega) (.inl rfl)
 let u:=Fill.see s 8732 .x10 g.hi.off
 have q:=part (s:=u) (rs:=[.x18]) (by unfold placed;decide) b8736 rfl (by trivial) rfl rfl rfl rfl
 let v:=b8736.res.toState u
 have loc : v.getReg .x10=Complete.ptr true (g.hi.off+j):=by
   change s.getReg .x27+(((s.getReg .x24+word g.hi.off) <<< (32:Nat)) >>> (30:Nat))=_
   rw [current,adr,BitVec.add_comm,BitVec.add_comm (word j)]
   exact BTip.channel_index true _ _ valid
 have last := load_part (rs:=[.x18]) (rd:=.x18) (.inl (by decide)) <|
   loadB (s:=v) (m:=8752) (rs:=.x10) (kind:=.wu) (δ:=0#64) (n:=k)
     (by unfold placed;decide) rfl rfl (by rw [BitVec.add_zero,loc])
     (BTip.ptrValid true valid) tag (by omega) (.inr rfl)
 exact ⟨_,k,(p.trans q).trans last,rfl,rfl,rfl,h,rec_⟩
theorem judge (pc : s.pc=word 8756) (r : Fixed g s e left right)
   (p₁ : Rec s (word aL) x) (p₂ : Rec s (word aR) y)
   (loc : s.getReg .x23=Finish.entry (word aL))
   (id : s.getReg .x18=word aR) (base : s.getReg .x8=word 2107048)
   (ptr : s.getReg .x25=cellAt .key g.code 3) :
   ∃ t,Part [] s t 8∧t.pc=(if agree g.bits x y then word 8788 else word 8716) ∧
     t.getReg .x11=s.getReg .x11:=by
 have addr : s.getReg .x8+(s.getReg .x18 <<< (5:Nat))=Finish.entry (word aR):=by
   rw [id,base,BitVec.add_comm];rfl
 obtain ⟨lo,lv⟩:=Lookup.readLo p₁ loc
 obtain ⟨hi,hv⟩:=Lookup.readLo p₂ addr
 have p:=part (rs:=[]) (by unfold placed;decide) b8756 pc ⟨hi,lo⟩ rfl rfl rfl rfl
 let u:=b8756.res.toState s
 have q := load_part (rs:=[]) (rd:=.x13) (.inr (by decide)) <|
   loadB (s:=u) (m:=8772) (rs:=.x25) (kind:=.wu) (δ:=0#64) (n:=2^g.bits-1)
     (by unfold placed;decide) rfl rfl (by rw [BitVec.add_zero];exact ptr)
     (Child.access32 r.ok.lt (show 3<11 by decide)) r.mask (mask_small r.ok) (.inr rfl)
 let v:=Fill.see u 8772 .x13 (2^g.bits-1)
 have last:=part (s:=v) (rs:=[]) (by unfold placed;decide) b8776 rfl (by trivial) rfl rfl rfl rfl
 refine ⟨_,(p.trans q).trans last,?_,rfl⟩
 change (if ((s.getMem (s.getReg .x8+(s.getReg .x18 <<< (5:Nat))) ^^^
     s.getMem (s.getReg .x23)) &&& word (2^g.bits-1)) != 0#64 then word 8716 else word 8788)=_
 rw [lv,hv,thumb r.ok]
 cases agree g.bits x y <;> rfl
end A156.KG.Traverse
end
section
namespace A156.KG.Traverse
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
open A156.KG.Merge
open A156.KG.BTip (Area Channels Compare Sweep appendUnique screened)
variable {todo zs : List Node} {len end_ : Nat}
open A156.KG.Compact
variable {aL aR iL iR : Nat} {α β : VT} {as bs : List VT}
structure Control (g : Stem) (b : Nat) (s : MachineState) : Prop where
 sp : s.getReg .x2=word b
 store : s.getReg .x8=word 2107048
 cursor : s.getReg .x20=Child.ptr g.lo.code
 cap : s.getReg .x22=cellAt .key g.code 4
 mask : s.getReg .x25=cellAt .key g.code 3
 dest : s.getReg .x26=cellAt .key g.code 6
 target : s.getReg .x27=word 8447336
 code : s.getMem (frameAt b 3)=word g.code
 offset : s.getMem (frameAt b 4)=cellAt .key g.lo.code 6
 size : s.getMem (frameAt b 5)=cellAt .key g.lo.code 10
 parent : s.getMem (frameAt b 6)=Child.ptr g.code
def changing : List Reg:=[.x9,.x18,.x19,.x21,.x23,.x24]
theorem Control.move (r : Control g b s) (fr : Frame g b)
   (d : Guard g b s t) (reg : Merge.Saved changing s t) : Control g b t :=
 ⟨(reg _ (by decide) (by decide)).trans r.sp,
  (reg _ (by decide) (by decide)).trans r.store,
  (reg _ (by decide) (by decide)).trans r.cursor,
  (reg _ (by decide) (by decide)).trans r.cap,
  (reg _ (by decide) (by decide)).trans r.mask,
  (reg _ (by decide) (by decide)).trans r.dest,
  (reg _ (by decide) (by decide)).trans r.target,
  (stack_same fr d (by decide)).trans r.code,
  (stack_same fr d (by decide)).trans r.offset,
  (stack_same fr d (by decide)).trans r.size,
  (stack_same fr d (by decide)).trans r.parent⟩
structure Outer (g : Stem) (b i n : Nat) (s : MachineState) : Prop extends Control g b s where
 count : s.getReg .x19=word n
 outer : s.getReg .x21=word i
theorem Outer.frame (r : Outer g b i n s) (fr : Frame g b) (p : Part [] s t k) :
  Outer g b i n t :=
 ⟨r.toControl.move fr (Guard.same p.same) (p.regs.narrow _),
  (p.regs _ (by decide) (by decide)).trans r.count,
  (p.regs _ (by decide) (by decide)).trans r.outer⟩
theorem Outer.begin (r : Outer g b i n s) (pc : s.pc=word 9184) : Begin g b n s :=
 ⟨pc,r.sp,r.code,r.count⟩
structure Inner (g : Stem) (b i j n len aL : Nat) (x : Node) (s : MachineState) : Prop
  extends Outer g b i n s where
 id : s.getReg .x9=word aL
 loc : s.getReg .x23=Finish.entry (word aL)
 inner : s.getReg .x24=word j
 lim : s.getReg .x11=word len
 row : rowOf g.lo aL
 val : Rec s (word aL) x
theorem Inner.move {rs : List Reg} (r : Inner g b i j n len aL x s) (fr : Frame g b)
    (d : Guard g b s t) (saved : Merge.Saved rs s t) (ok : rs⊆[.x18,.x19,.x24])
    (idx : t.getReg .x24=word k) (ct : t.getReg .x19=word m)
    (length : t.getReg .x11=word len) (good : g.lo.Fits) : Inner g b i k m len aL x t:=by
  have reg:=saved.more ok
  have w : [Reg.x18,.x19,.x24]⊆changing:=by simp [changing]
  exact ⟨⟨r.toControl.move fr d (reg.more w),ct,(reg _ (by decide) (by decide)).trans r.outer⟩,
    (reg _ (by decide) (by decide)).trans r.id,(reg _ (by decide) (by decide)).trans r.loc,
    idx,length,r.row,(d.childL good).records _ _ r.row r.val⟩
theorem Inner.buf (r : Inner g b i j n len aL x s) : CStore g s n :=
 ⟨r.cursor,r.dest,r.store,r.target,r.count⟩
end A156.KG.Traverse
end
section
namespace A156.KG.Traverse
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
open A156.KG.Merge
open A156.KG.BTip (Area Channels Compare Sweep appendUnique screened)
variable {todo zs : List Node} {len end_ : Nat}
open A156.KG.Compact
variable {aL aR iL iR : Nat} {α β : VT} {as bs : List VT}
shrincs_block b8656:=Complete.run 8656 1
shrincs_block b8728:=Complete.run 8728 1
shrincs_block b8716:=Complete.run 8716 2
shrincs_block b8664:=Complete.run 8664 1
theorem compared {k l : Word} (lo : i<2^64) (hi : j<2^64) :
    (if !BitVec.ult (word i) (word j) then k else l)=(if i<j then l else k):=by
  rw [BTip.u_lit lo hi]
  by_cases q : i<j <;> simp [q]
theorem in_gate (pc : s.pc=word 8724) (r : Inner g b i j n len aL x s) (fr : Frame g b)
   (fixed : Fixed g s e left right) (lim : n≤g.cap) :
   ∃ t,Part [] s t 2∧Inner g b i j n len aL x t ∧
     t.pc=(if n<g.cap then word 8732 else word 8636):=by
 have:=fixed.ok.level.2
 have a := load_part (rs:=[]) (rd:=.x10) (.inr (by decide)) <|
   BTip.fieldB (s:=s) (m:=8724) (rs:=.x22) (by unfold placed;decide) rfl pc r.cap
     fixed.ok.lt (by decide) fixed.cap (by omega)
 let u:=Fill.see s 8724 .x10 g.cap
 have d:=part (s:=u) (rs:=[]) (by unfold placed;decide) b8728 rfl (by trivial) rfl rfl rfl rfl
 have p:=a.trans d
 refine ⟨_,p,r.move fr (Guard.same p.same) p.regs (by simp) r.inner r.count r.lim fixed.lhs.ok,?_⟩
 change (if !BitVec.ult (s.getReg .x19) (word g.cap) then word 8636 else word 8732)=_
 rw [r.count,compared (by omega) (by omega)]
theorem tick (pc : s.pc=word 8716) (r : Inner g b i j n right.2.2.length aL x s)
  (fr : Frame g b) (fixed : Fixed g s e left right) (lt : j<right.2.2.length) :
  ∃ t,Part [.x24] s t 2∧Inner g b i (j+1) n right.2.2.length aL x t ∧
   t.pc=(if j+1<right.2.2.length then word 8724 else word 8636):=by
 have:=fixed.rhs.use_bound
 have:=fixed.rhs.ok.level.2
 have p:=part (rs:=[.x24]) (by unfold placed;decide) b8716 pc (by trivial) rfl rfl rfl rfl
 have step : (b8716.res.toState s).getReg .x24=word (j+1):=by
  change (BinOp.w .add).eval (s.getReg .x24) 1#64=_
  rw [r.inner,next32 (by omega)]
 refine ⟨_,p,r.move fr (Guard.same p.same) p.regs (by simp) step r.count r.lim fixed.lhs.ok,?_⟩
 change (if !BitVec.ult ((b8716.res.toState s).getReg .x24) (s.getReg .x11)
  then word 8636 else word 8724)=_
 rw [step,r.lim,compared (by omega) (by omega)]
theorem out_gate (pc : s.pc=word 8652) (r : Outer g b i n s) (fixed : Fixed g s e left right)
   (lim : n≤g.cap) :
   ∃ t,Part [] s t 2∧t.getReg .x10=s.getReg .x10∧t.pc=(if n<g.cap then word 8660 else word 9184):=by
 have:=fixed.ok.level.2
 have a := load_part (rs:=[]) (rd:=.x11) (.inr (by decide)) <|
   BTip.fieldB (s:=s) (m:=8652) (rs:=.x22) (by unfold placed;decide) rfl pc r.cap
     fixed.ok.lt (by decide) fixed.cap (by omega)
 let u:=Fill.see s 8652 .x11 g.cap
 have d:=part (s:=u) (rs:=[]) (by unfold placed;decide) b8656 rfl (by trivial) rfl rfl rfl rfl
 refine ⟨_,a.trans d,rfl,?_⟩
 change (if !BitVec.ult (s.getReg .x19) (word g.cap) then word 9184 else word 8660)=_
 rw [r.count,compared (by omega) (by omega)]
theorem right_present (pc : s.pc=word 8660) (r : Control g b s) (fixed : Fixed g s e left right) :
   ∃ t,Part [] s t 2∧t.getReg .x10=s.getReg .x10∧t.getReg .x11=word right.2.2.length ∧
     t.pc=(if right.2.2.length=0 then word 8644 else word 8668):=by
 have:=fixed.rhs.use_bound
 have:=fixed.rhs.ok.level.2
 have a := load_part (rs:=[]) (rd:=.x11) (.inr (by decide)) <|
   right_load (s:=s) (g:=g) (mode:=.w) (m:=8660) (j:=10) (by unfold placed;decide)
     rfl pc r.cursor fixed.rhs.ok (by decide) fixed.rhs.c (by omega) (.inl rfl)
 let u:=Fill.see s 8660 .x11 right.2.2.length
 have d:=part (s:=u) (rs:=[]) (by unfold placed;decide) b8664 rfl (by trivial) rfl rfl rfl rfl
 refine ⟨_,a.trans d,rfl,rfl,?_⟩
 change (if word right.2.2.length == word 0 then word 8644 else word 8668)=_
 simp only [beq_iff_eq,word_injective (m:=right.2.2.length) (n:=0) (by omega) (by decide)]
end A156.KG.Traverse
end
section
namespace A156.KG.Traverse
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
open A156.KG.Merge
open A156.KG.BTip (Area Channels Compare Sweep appendUnique screened)
variable {todo zs : List Node} {len end_ : Nat}
open A156.KG.Compact
variable {aL aR iL iR : Nat} {α β : VT} {as bs : List VT}
attribute [local irreducible] watch context Compact.collect
def hit (g : Stem) (x y : Node) : List Pair :=
 if agree g.bits x y then [(x,y)] else []
theorem visit (h : Hash) (rows : List Node) (pc : s.pc=word 8732)
   (fr : Frame g b) (r : Inner g b i j cs.length right.2.2.length aL x s)
   (fixed : Fixed g s e left right) (ls : Lists g s old fs cs)
   (room : cs.length<g.cap) (get : right.2.2[j]?=some β) :
   let ks:=hit g x β.val
   ∃ t,Span g b s t h rows old ks 14 ∧
     Lists g t (Compact.collect h rows g ks old).2 fs (cs++ks) ∧
     Inner g b i j (cs++ks).length right.2.2.length aL x t∧t.pc=word 8716:=by
 obtain ⟨u,aR,q,here,len,id,own,rv⟩:=right_id pc fixed r.cursor r.target r.inner get
 obtain ⟨v,p,go,lim⟩:=judge here (fixed.same q.same)
   (recSame r.val q.same) (recSame rv q.same)
   ((q.regs _ (by decide) (by decide)).trans r.loc) id
   ((q.regs _ (by decide) (by decide)).trans r.store)
   ((q.regs _ (by decide) (by decide)).trans r.mask)
 have z:=q.trans (p.widen _)
 have a := r.move fr (Guard.same z.same) z.regs (by simp)
   ((z.regs _ (by decide) (by decide)).trans r.inner)
   ((z.regs _ (by decide) (by decide)).trans r.count)
   (lim.trans (len.trans r.lim)) fixed.lhs.ok
 dsimp only [hit]
 split <;> rename_i match_
 · rw [if_pos match_] at go
   have site : SiteAt .chosen g v b aL aR :=
     ⟨go,a.sp,a.parent,a.id,(p.regs .x18 (by decide) (by decide)).trans id⟩
   have ch : Children g v aL aR (x,β.val):=⟨a.row,own,a.val,recSame rv z.same⟩
   obtain ⟨t,n,c,d,w,fee,guard,regs,next,wpc,limit,ct⟩ :=
     oneC h fr site a.buf (fixed.same z.same) (ls.same z.same) ch room
   have walk:=Span.single (rows:=rows) w guard (show c≤lookupFee g.cap by omega)
   rw [update_single]
   exact ⟨_,Span.pre z.path z.same walk,next,
     a.move fr guard regs (by simp)
       ((regs _ (by decide) (by decide)).trans a.inner) (by simpa using ct) limit fixed.lhs.ok,wpc⟩
 · rw [if_neg match_] at go
   rw [collect_nil,List.append_nil]
   exact ⟨_,Span.nil z.path z.same,ls.same z.same,a,go⟩
end A156.KG.Traverse
end
section
namespace A156.KG.Traverse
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
open A156.KG.Merge
open A156.KG.BTip (Area Channels Compare Sweep appendUnique screened)
variable {todo zs : List Node} {len end_ : Nat}
open A156.KG.Compact
variable {aL aR iL iR : Nat} {α β : VT} {as bs : List VT}
def hits (g : Stem) (x : Node) (ys : List VT) : List Pair :=
 (ys.filter fun z=>agree g.bits x z.val).map fun z=>(x,z.val)
def chosenKeys (g : Stem) (xs ys : List VT):=(pairs g.bits xs ys).map edges
theorem more_keys (room : cs.length<g.cap) :
   (hits g x (β::bs)).take (g.cap-cs.length) =
     hit g x β.val ++ (hits g x bs).take (g.cap-(cs++hit g x β.val).length):=by
 unfold hits hit
 rw [List.filter_cons]
 split
 · rw [List.map_cons,List.length_append,List.length_singleton,
     show g.cap-cs.length=g.cap-(cs.length+1)+1 by omega]
   rfl
 · rw [List.append_nil];rfl
theorem join_keys {a b : List Pair} :
    (a++b).take (n-cs.length) =
      let first:=a.take (n-cs.length)
      first ++ b.take (n-(cs++first).length):=by
  dsimp only
  rw [List.take_append,List.length_append,List.length_take]
  congr 2
  omega
theorem more_rows :
  (chosenKeys g (α::as) Y).take (g.cap-cs.length) =
   let first:=(hits g α.val Y).take (g.cap-cs.length)
   first ++ (chosenKeys g as Y).take (g.cap-(cs++first).length):=by
 have eq : chosenKeys g (α::as) Y=hits g α.val Y ++ chosenKeys g as Y:=by
  unfold chosenKeys hits pairs
  rw [List.flatMap_cons,List.map_append,List.map_map]
  rfl
 rw [eq,join_keys]
theorem drop_more {γ : Type} {xs ys : List γ} {z : γ}
    (h : xs.drop i=z::ys) : xs[i]?=some z∧xs.drop (i+1)=ys∧xs.length=i+1+ys.length:=by
  have get:=congrArg (fun a=>a[0]?) h
  have l:=congrArg List.length h
  rw [List.length_drop,List.length_cons] at l
  refine ⟨?_,?_,by omega⟩
  · simpa only [List.getElem?_drop,Nat.add_zero,List.getElem?_cons_zero] using get
  · rw [←List.drop_drop,h];rfl
theorem chosen_eq :
  (chosenKeys g left.2.2 right.2.2).take g.cap=(candidates g left right).map edges:=by
 rw [chosenKeys,candidates,List.map_take]
end A156.KG.Traverse
end
section
namespace A156.KG.Traverse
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
open A156.KG.Merge
open A156.KG.BTip (Area Channels Compare Sweep appendUnique screened)
variable {todo zs : List Node} {len end_ : Nat}
open A156.KG.Compact
variable {aL aR iL iR : Nat} {α β : VT} {as bs : List VT}
attribute [local irreducible] watch context Compact.collect
theorem row (h : Hash) (rows : List Node) (fr : Frame g b)
   (fixed : Fixed g s e left right) (ls : Lists g s old fs cs)
   (r : Inner g b i j cs.length right.2.2.length aL x s)
   (tail : right.2.2.drop j=Y)
   (pc : s.pc=(if j<right.2.2.length then word 8724 else word 8636)) :
   let ks:=(hits g x Y).take (g.cap-cs.length)
   ∃ t,Span g b s t h rows old ks (18*Y.length) ∧
     Lists g t (Compact.collect h rows g ks old).2 fs (cs++ks) ∧
     Outer g b i (cs++ks).length t∧t.pc=word 8636:=by
 induction Y generalizing j old cs s with
 | nil =>
   have zero:=congrArg List.length tail
   rw [List.length_drop,List.length_nil] at zero
   rw [if_neg (by omega : ¬ j<right.2.2.length)] at pc
   simp only [hits,List.filter_nil,List.map_nil,List.take_nil,List.length_nil,Nat.mul_zero,
     collect_nil,List.append_nil]
   exact ⟨_,Span.skip h rows g b s old,ls,r.toOuter,pc⟩
 | cons β bs ih =>
   obtain ⟨get,rem_,len⟩:=drop_more tail
   have lt:=(List.getElem?_eq_some_iff.mp get).1
   rw [if_pos lt] at pc
   obtain ⟨u,p,reg,gate⟩:=in_gate pc r fr fixed ls.c.cap
   by_cases room : cs.length<g.cap
   · rw [if_pos room] at gate
     obtain ⟨v,w,next,z,go⟩:=visit h rows gate fr reg (fixed.same p.same) (ls.same p.same) room get
     have q:=Span.pre p.path p.same w
     have f:=fixed.move q.delta
     obtain ⟨a,d,r',tickpc⟩:=tick go z fr f lt
     obtain ⟨t,last,out,ctrl,end_⟩ := ih (f.same d.same) (next.same d.same) r' rem_ tickpc
     have whole:=(q.post d.path d.same).join last
     dsimp only
     rw [more_keys room,List.length_cons,Nat.mul_succ]
     refine ⟨_,whole.weaken (by omega),?_,?_,end_⟩
     · rw [collect_append,←List.append_assoc];exact out
     · rw [←List.append_assoc];exact ctrl
   · rw [if_neg room] at gate
     simp only [show g.cap-cs.length=0 by omega,List.take_zero,collect_nil,List.append_nil]
     exact ⟨_,(Span.nil p.path p.same).weaken (by rw [List.length_cons];omega),ls.same p.same,
            reg.toOuter,gate⟩
end A156.KG.Traverse
end
section
namespace A156.KG.Traverse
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
open A156.KG.Merge
open A156.KG.BTip (Area Channels Compare Sweep appendUnique screened)
variable {todo zs : List Node} {len end_ : Nat}
open A156.KG.Compact
variable {aL aR iL iR : Nat} {α β : VT} {as bs : List VT}
shrincs_block b8668:=Complete.run 8668 1
shrincs_block b8676:=Complete.run 8676 4
shrincs_block b8696:=Complete.run 8696 5
theorem left_id (fr : Frame g b) (r : Outer g b i n s) (pc : s.pc=word 8668)
   (fixed : Fixed g s e left right) (get : left.2.2[i]?=some α) :
   ∃ t aL,Part [] s t 7∧t.pc=word 8696∧t.getReg .x11=s.getReg .x11 ∧
     t.getReg .x10=word aL∧rowOf g.lo aL∧Rec s (word aL) α.val:=by
 obtain ⟨k,h,tag,rec_⟩:=chosen fixed.lhs get
 have lim:=id_lt fixed.lhs.ok h
 have valid:=bound fixed.lhs.ok fixed.lhs.deep (lt_of_lt_of_le
   (List.getElem?_eq_some_iff.mp get).1 fixed.lhs.use_bound)
 have ok : accessValid (offAddr.eval s) 8=true:=by
   rw [offFrame r.sp];exact fr.room.valid (by decide)
 have a:=part (rs:=[]) (by unfold placed;decide) b8668 pc ok rfl rfl rfl rfl
 let z:=b8668.res.toState s
 have off : z.getReg .x10=cellAt .key g.lo.code 6:=by
   change s.getMem (offAddr.eval s)=_
   rw [offFrame r.sp]
   exact r.offset
 have p := load_part (rs:=[]) (rd:=.x10) (.inr (by decide)) <|
   BTip.fieldB (s:=z) (m:=8672) (rs:=.x10) (by unfold placed;decide) rfl rfl
     off fixed.lhs.ok.lt (by decide)
     (show cursorField z g.lo.code 6=small g.lo.off from fixed.lhs.offset) (by omega)
 let u:=Fill.see z 8672 .x10 g.lo.off
 have q:=part (s:=u) (rs:=[]) (by unfold placed;decide) b8676 rfl (by trivial) rfl rfl rfl rfl
 let v:=b8676.res.toState u
 have loc : v.getReg .x10=Complete.ptr true (g.lo.off+i):=by
   change s.getReg .x27+(((word g.lo.off+s.getReg .x21) <<< (32:Nat)) >>> (30:Nat))=_
   rw [r.outer,r.target,BitVec.add_comm]
   exact BTip.channel_index true _ _ valid
 have last := load_part (rs:=[]) (rd:=.x10) (.inr (by decide)) <|
   loadB (s:=v) (m:=8692) (rs:=.x10) (kind:=.wu) (δ:=0#64) (n:=k)
     (by unfold placed;decide) rfl rfl (by rw [BitVec.add_zero,loc])
     (BTip.ptrValid true valid) tag (by omega) (.inr rfl)
 exact ⟨_,k,((a.trans p).trans q).trans last,rfl,rfl,rfl,h,rec_⟩
theorem start_row (fr : Frame g b) (r : Outer g b i n s) (pc : s.pc=word 8668)
   (fixed : Fixed g s e left right) (get : left.2.2[i]?=some α)
   (len : s.getReg .x11=word right.2.2.length) :
   ∃ t aL,Steps keygenImage s 12 12 t∧t.mem=s.mem∧t.pc=word 8724 ∧
     Inner g b i 0 n right.2.2.length aL α.val t:=by
 obtain ⟨u,k,p,go,lim,here,own,val⟩:=left_id fr r pc fixed get
 have hi:=id_lt fixed.lhs.ok own
 have q := part (rs:=[.x9,.x23,.x24]) (by unfold placed;decide) b8696 go
   (by trivial) rfl rfl rfl rfl
 have same:=q.same.trans p.same
 have w:=r.frame fr p
 refine ⟨_,k,p.path.trans q.path,same,rfl,⟨⟨w.toControl.move fr (Guard.same q.same)
   (q.regs.more (by simp [changing])),w.count,w.outer⟩,?_,?_,rfl,lim.trans len,own,recSame val same⟩⟩
 · change (BinOp.w .add).eval (u.getReg .x10) 0#64=_
   rw [here,signed hi]
 · change u.getReg .x8+(u.getReg .x10 <<< (5:Nat))=_
   rw [w.store,here,BitVec.add_comm];rfl
end A156.KG.Traverse
end
section
namespace A156.KG.Traverse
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
open A156.KG.Merge
open A156.KG.BTip (Area Channels Compare Sweep appendUnique screened)
variable {todo zs : List Node} {len end_ : Nat}
open A156.KG.Compact
variable {aL aR iL iR : Nat} {α β : VT} {as bs : List VT}
def lengthAddr : Addr:=⟨some (.reg .x2),word 40⟩
theorem lengthFrame (sp : s.getReg .x2=word b) : lengthAddr.eval s=frameAt b 5:=by
 change s.getReg .x2+word 40=word (b+40)
 rw [sp,word,word,word,BitVec.ofNat_add]
shrincs_block b8636:=Complete.run 8636 1
shrincs_block b8644:=Complete.run 8644 2
def Change (s : MachineState) (len : Nat) :=
 s.pc=word 8636∨s.pc=word 8644∧s.getReg .x10=word len
theorem restore (pc : Change s left.2.2.length) (fr : Frame g b) (r : Control g b s)
   (fixed : Fixed g s e left right) :
   ∃ t k,Part [] s t k∧k≤2∧t.pc=word 8644∧t.getReg .x10=word left.2.2.length:=by
 rcases pc with pc|⟨go,len⟩
 · have ok : accessValid (lengthAddr.eval s) 8=true:=by
     rw [lengthFrame r.sp];exact fr.room.valid (by decide)
   have a:=part (rs:=[]) (by unfold placed;decide) b8636 pc ok rfl rfl rfl rfl
   let z:=b8636.res.toState s
   have off : z.getReg .x10=cellAt .key g.lo.code 10:=by
     change s.getMem (lengthAddr.eval s)=_
     rw [lengthFrame r.sp]
     exact r.size
   have p := load_part (rs:=[]) (rd:=.x10) (.inr (by decide)) <|
     BTip.fieldB (s:=z) (m:=8640) (rs:=.x10) (by unfold placed;decide) rfl rfl
       off fixed.lhs.ok.lt (by decide)
       (show cursorField z g.lo.code 10=small left.2.2.length from fixed.lhs.c)
       (count_limit fixed.lhs.ok fixed.lhs.use_bound)
   exact ⟨_,_,a.trans p,by decide,rfl,rfl⟩
 · exact ⟨s,0,⟨Steps.refl _,rfl,fun _ _ _=>rfl⟩,by decide,go,len⟩
theorem advance (pc : Change s left.2.2.length) (fr : Frame g b) (r : Outer g b i n s)
   (fixed : Fixed g s e left right) (lt : i<left.2.2.length) :
   ∃ t k,Steps keygenImage s k k t∧t.mem=s.mem∧k≤4∧Outer g b (i+1) n t ∧
     t.getReg .x10=word left.2.2.length ∧
     t.pc=(if i+1<left.2.2.length then word 8652 else word 9184):=by
 obtain ⟨u,k,p,bd,go,len⟩:=restore pc fr r.toControl fixed
 have z:=r.frame fr p
 have:=fixed.lhs.use_bound
 have:=fixed.lhs.ok.level.2
 have q:=part (rs:=[.x21]) (by unfold placed;decide) b8644 go (by trivial) rfl rfl rfl rfl
 let t:=b8644.res.toState u
 have tick : t.getReg .x21=word (i+1):=by
   change (BinOp.w .add).eval (u.getReg .x21) 1#64=_
   rw [z.outer,next32 (by omega)]
 refine ⟨_,_,p.path.trans q.path,q.same.trans p.same,by omega,
   ⟨z.toControl.move fr (Guard.same q.same) (q.regs.more (by simp [changing])),z.count,tick⟩,len,?_⟩
 change (if !BitVec.ult (t.getReg .x21) (u.getReg .x10) then word 9184 else word 8652)=_
 rw [tick,len,compared (by omega) (by omega)]
end A156.KG.Traverse
end
section
namespace A156.KG.Traverse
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
open A156.KG.Merge
open A156.KG.BTip (Area Channels Compare Sweep appendUnique screened)
variable {todo zs : List Node} {len end_ : Nat}
open A156.KG.Compact
variable {aL aR iL iR : Nat} {α β : VT} {as bs : List VT}
attribute [local irreducible] watch context Compact.collect
theorem run_row (h : Hash) (rows : List Node) (fr : Frame g b)
   (fixed : Fixed g s e left right) (ls : Lists g s old fs cs)
   (r : Outer g b i cs.length s) (pc : s.pc=word 8660)
   (len : s.getReg .x10=word left.2.2.length) (get : left.2.2[i]?=some α) :
   let ks:=(hits g α.val right.2.2).take (g.cap-cs.length)
   ∃ t,Span g b s t h rows old ks (14+18*right.2.2.length) ∧
     Lists g t (Compact.collect h rows g ks old).2 fs (cs++ks) ∧
     Outer g b i (cs++ks).length t∧Change t left.2.2.length:=by
 obtain ⟨u,p,id,lim,go⟩:=right_present pc r.toControl fixed
 have q:=r.frame fr p
 by_cases empty : right.2.2.length=0
 · rw [if_pos empty] at go
   have eq : hits g α.val right.2.2=[]:=by rw [List.length_eq_zero_iff.mp empty];rfl
   simp only [eq,List.take_nil,collect_nil,List.append_nil]
   exact ⟨_,(Span.nil p.path p.same).weaken (by omega),ls.same p.same,q,.inr ⟨go,id.trans len⟩⟩
 rw [if_neg empty] at go
 obtain ⟨v,k,step,same,enter,z⟩:=start_row fr q go (fixed.same p.same) get lim
 have eq : v.pc=(if 0<right.2.2.length then word 8724 else word 8636):=by
   rw [if_pos (by omega : 0<right.2.2.length),enter]
 have mem:=same.trans p.same
 obtain ⟨t,w,next,ctrl,exit⟩ :=
   row h rows fr (fixed.same mem) (ls.same mem) z (List.drop_zero) eq
 exact ⟨_,Span.pre (p.path.trans step) mem w,next,ctrl,.inl exit⟩
theorem to_next (h : Hash) (rows : List Node) (fr : Frame g b)
  (fixed : Fixed g s e left right) (ls : Lists g s old fs cs)
  (r : Outer g b i cs.length s) (pc : s.pc=word 8660)
  (len : s.getReg .x10=word left.2.2.length) (get : left.2.2[i]?=some α) :
  let ks:=(hits g α.val right.2.2).take (g.cap-cs.length)
  ∃ t,Span g b s t h rows old ks (18+18*right.2.2.length) ∧
   Lists g t (Compact.collect h rows g ks old).2 fs (cs++ks) ∧
   Outer g b (i+1) (cs++ks).length t∧t.getReg .x10=word left.2.2.length ∧
   t.pc=(if i+1<left.2.2.length then word 8652 else word 9184):=by
 obtain ⟨u,w,next,z,here⟩:=run_row h rows fr fixed ls r pc len get
 obtain ⟨t,k,p,mem,hk,out,lz,go⟩ :=
  advance here fr z (fixed.move w.delta) (List.getElem?_eq_some_iff.mp get).1
 exact ⟨_,(w.post p mem).weaken (by omega),next.same mem,out,lz,go⟩
end A156.KG.Traverse
end
section
namespace A156.KG.Traverse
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
open A156.KG.Merge
open A156.KG.BTip (Area Channels Compare Sweep appendUnique screened)
variable {todo zs : List Node} {len end_ : Nat}
open A156.KG.Compact
variable {aL aR iL iR : Nat} {α β : VT} {as bs : List VT}
attribute [local irreducible] watch context Compact.collect
theorem outer (h : Hash) (rows : List Node) (fr : Frame g b)
   (fixed : Fixed g s e left right) (ls : Lists g s old fs cs)
   (r : Outer g b i cs.length s) (tail : left.2.2.drop i=X)
   (len : s.getReg .x10=word left.2.2.length)
   (pc : s.pc=(if i<left.2.2.length then word 8652 else word 9184)) :
   let ks:=(chosenKeys g X right.2.2).take (g.cap-cs.length)
   ∃ t,Span g b s t h rows old ks (X.length*(20+18*right.2.2.length)) ∧
     Lists g t (Compact.collect h rows g ks old).2 fs (cs++ks) ∧
     Begin g b (cs++ks).length t:=by
 induction X generalizing i old cs s with
 | nil =>
   have zero:=congrArg List.length tail
   rw [List.length_drop,List.length_nil] at zero
   rw [if_neg (by omega : ¬ i<left.2.2.length)] at pc
   have eq : chosenKeys g [] right.2.2=[]:=rfl
   simp only [eq,List.length_nil,Nat.zero_mul,List.take_nil,collect_nil,List.append_nil]
   exact ⟨_,Span.skip h rows g b s old,ls,r.begin pc⟩
 | cons α as ih =>
   obtain ⟨get,rem_,len'⟩:=drop_more tail
   have lt:=(List.getElem?_eq_some_iff.mp get).1
   rw [if_pos lt] at pc
   obtain ⟨u,p,same,gate⟩:=out_gate pc r fixed ls.c.cap
   have reg:=r.frame fr p
   by_cases room : cs.length<g.cap
   · rw [if_pos room] at gate
     obtain ⟨v,w,next,z,lim,go⟩ :=
       to_next h rows fr (fixed.same p.same) (ls.same p.same) reg gate (same.trans len) get
     have q:=Span.pre p.path p.same w
     obtain ⟨t,last,out,ctrl⟩:=ih (fixed.move q.delta) next z rem_ lim go
     have whole:=q.join last
     dsimp only
     rw [more_rows,List.length_cons,Nat.succ_mul]
     refine ⟨_,whole.weaken (by omega),?_,?_⟩
     · rw [collect_append,←List.append_assoc];exact out
     · rw [←List.append_assoc];exact ctrl
   · rw [if_neg room] at gate
     simp only [show g.cap-cs.length=0 by omega,List.take_zero,collect_nil,List.append_nil]
     exact ⟨_,(Span.nil p.path p.same).weaken (by rw [List.length_cons,Nat.succ_mul];omega),
       ls.same p.same,reg.begin gate⟩
theorem all_candidates (h : Hash) (rows : List Node) (fr : Frame g b)
  (fixed : Fixed g s e left right) (ls : Lists g s old fs [])
  (r : Outer g b 0 0 s) (len : s.getReg .x10=word left.2.2.length)
  (nz : 0<left.2.2.length) (pc : s.pc=word 8652) :
  let ks:=(candidates g left right).map edges
  ∃ t,Span g b s t h rows old ks (left.2.2.length*(20+18*right.2.2.length)) ∧
   Lists g t (Compact.collect h rows g ks old).2 fs ks∧Begin g b ks.length t:=by
 have go : s.pc=(if 0<left.2.2.length then word 8652 else word 9184):=by rw [if_pos nz,pc]
 have p:=outer h rows fr fixed ls r (List.drop_zero) len go
 simpa only [List.length_nil,Nat.sub_zero,chosen_eq,List.nil_append] using p
end A156.KG.Traverse
end
section
namespace A156.KG.Traverse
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
open A156.KG.Merge
open A156.KG.BTip (Area Channels Compare Sweep appendUnique screened)
variable {todo zs : List Node} {len end_ : Nat}
open A156.KG.Compact
variable {aL aR iL iR : Nat} {α β : VT} {as bs : List VT}
shrincs_block b8520:=Complete.run 8520 4
shrincs_block b8540:=Complete.run 8540 2
structure Choose (g : Stem) (b len : Nat) (s : MachineState) : Prop extends Stored g b s where
 pc : s.pc=if len=0 then word 9472 else word 8548
 length : s.getReg .x10=word len
 base : s.getReg .x11=cursorBase .key
 addrL : s.getReg .x12=Child.ptr g.lo.code
 id : s.getReg .x14=word g.code
theorem leading (fr : Frame g b) (r : Stored g b s) (pc : s.pc=word 8520) :
  ∃ t,Steps keygenImage s 4 4 t∧t.mem=s.mem∧Stored g b t∧t.pc=word 8536 ∧
   t.getReg .x11=cursorBase .key∧t.getReg .x12=Child.ptr g.lo.code:=by
 let u:=b8520.res.toState s
 have p:=block (by unfold placed;decide) b8520 pc (access fr r.sp (show 2<14 by decide))
 have addr : u.getReg .x12=Child.ptr g.lo.code:=by
  have eq : u.getReg .x12=s.getMem ((addrOf 2).eval s)+8424808#64:=rfl
  rw [eq,addr_eq r.sp,r.link,BitVec.add_comm];rfl
 exact ⟨u,p,rfl,r.same (t:=u) rfl rfl rfl,rfl,rfl,addr⟩
theorem prelude (fr : Frame g b) (r : Stored g b s) (pc : s.pc=word 8520)
   (fixed : Fixed g s e left right) :
   ∃ t,Steps keygenImage s 7 7 t∧t.mem=s.mem∧Choose g b left.2.2.length t:=by
 obtain ⟨u,p,mem,z,here,base,addr⟩:=leading fr r pc
 have y:=fixed.same mem
 have q:=readB (s:=u) (m:=8536) (rd:=.x10) (rs:=.x12) (j:=10)
     (by unfold placed;decide) rfl here addr fixed.lhs.ok.lt (by decide)
     (show cursorField u g.lo.code 10=small left.2.2.length from y.lhs.c)
     (count_limit fixed.lhs.ok fixed.lhs.use_bound)
 let v:=Fill.see u 8536 .x10 left.2.2.length
 have last := block (s:=v) (by unfold placed;decide) b8540 rfl
   (access fr (s:=v) z.sp (show 3<14 by decide))
 have:=fixed.lhs.use_bound
 have:=fixed.lhs.ok.level.2
 refine ⟨_,(p.trans q).trans last,mem,⟨z.same (t:=b8540.res.toState v) rfl rfl rfl,?_,rfl,base,addr,?_⟩⟩
 · change (if word left.2.2.length == word 0 then word 9472 else word 8548)=_
   simp only [beq_iff_eq,word_injective (m:=left.2.2.length) (n:=0) (by omega) (by decide)]
 · have eq : (b8540.res.toState v).getReg .x14=u.getMem ((addrOf 3).eval u):=rfl
   rw [eq,addr_eq z.sp,z.code]
shrincs_block b8548:=Complete.run 8548 22
theorem launch (fr : Frame g b) (r : Choose g b len s) (nz : 0<len) :
   ∃ t,Steps keygenImage s 22 28 t∧Scratch b s t∧Outer g b 0 0 t ∧
     t.pc=word 8652∧t.getReg .x10=word len:=by
 have pc:=r.pc
 rw [if_neg (ne_of_gt nz)] at pc
 have ok (i) (hi : i<14):=access fr r.sp hi
 have p := block (by unfold placed;decide) b8548 pc
   ⟨ok 4 (by decide),ok 0 (by decide),ok 5 (by decide),ok 1 (by decide)⟩
 have save:=saves (i:=4) (j:=5) (op:=b8548.res) fr r.sp (by decide) (by decide) (by decide) rfl
 have keep:=saved_base save r.toStored rfl rfl
 refine ⟨_,p,save.private_,⟨⟨r.sp,rfl,r.cursor,?_,?_,?_,rfl,keep.code,?_,?_,keep.parent⟩,rfl,rfl⟩,
   rfl,r.length⟩
 · change s.getReg .x11+s.getMem ((addrOf 1).eval s)+16#64=_
   rw [addr_eq r.sp,r.addr,r.base]
   exact Child.field _ 4
 · change s.getReg .x11+BTip.mul44 (s.getReg .x14)+12#64=_
   rw [r.base,r.id,BTip.mul44_eq]
   exact Child.field _ 3
 · change s.getReg .x11+BTip.mul44 (s.getReg .x14)+24#64=_
   rw [r.base,r.id,BTip.mul44_eq]
   exact Child.field _ 6
 · rw [save.first]
   have z : s.getMem (s.getReg .x2)=word g.lo.code:=by
     rw [r.sp];exact r.lo
   change s.getReg .x11+BTip.mul44 (s.getMem (s.getReg .x2))+24#64=_
   rw [r.base,z,BTip.mul44_eq]
   exact Child.field _ 6
 · rw [save.second]
   change s.getReg .x12+40#64=_
   rw [r.addrL]
   exact Child.field _ 10
end A156.KG.Traverse
end
section
namespace A156.KG.Traverse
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
open A156.KG.Merge
open A156.KG.BTip (Area Channels Compare Sweep appendUnique screened)
variable {todo zs : List Node} {len end_ : Nat}
open A156.KG.Compact
variable {aL aR iL iR : Nat} {α β : VT} {as bs : List VT}
attribute [local irreducible] watch context Compact.collect
theorem move_guard (p : Guard g b s t) (lo : b≤k) : Guard g k s t :=
 ⟨p.far,fun _ h=>p.stack _ (lo.trans h),p.slots,p.child,p.tags⟩
theorem candidates_from_stack (h : Hash) (rows : List Node) (fr : Frame g b)
   (fixed : Fixed g s e left right) (ls : Lists g s old fs [])
   (r : Stored g b s) (pc : s.pc=word 8520) :
   let ks:=(candidates g left right).map edges
   ∃ t,Span g (b+48) s t h rows old ks (35+left.2.2.length*(20+18*right.2.2.length)) ∧
     Lists g t (Compact.collect h rows g ks old).2 fs ks∧Compact.Entry g b t ks:=by
 obtain ⟨u,q,mem,step⟩:=prelude fr r pc fixed
 have go:=step.pc
 by_cases empty : left.2.2.length=0
 · have nil : (candidates g left right).map edges=[]:=by
     unfold candidates pairs
     rw [List.length_eq_zero_iff.mp empty]
     simp
   simp only [nil,collect_nil]
   rw [if_pos empty] at go
   exact ⟨u,(Span.nil q mem).weaken (by omega),ls.same mem,.inr ⟨rfl,go,step.sp⟩⟩
 have nz : 0<left.2.2.length:=by omega
 obtain ⟨v,p,priv,reg,enter,len⟩:=launch fr step nz
 have d:=(Scratch.same mem).trans priv
 have e₁ := d.guard fr
 obtain ⟨t,a,next,out⟩ :=
   all_candidates h rows fr (fixed.move e₁) (d.lists fr ls) reg len nz enter
 obtain ⟨n,c,i,walk,fee⟩:=a.run
 exact ⟨t,⟨e₁.trans (move_guard a.delta (by omega)),_,_,_,
   (Walk.ordinary (q.trans p)).trans walk,by omega⟩,next,.inl out⟩
end A156.KG.Traverse
end
section
namespace A156.KG.Traverse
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
open A156.KG.Merge
open A156.KG.BTip (Area Channels Compare Sweep appendUnique screened)
variable {todo zs : List Node} {len end_ : Nat}
open A156.KG.Compact
variable {aL aR iL iR : Nat} {α β : VT} {as bs : List VT}
attribute [local irreducible] watch context Compact.collect
def discoveryFee (x y : Nat):=128*(x+1)*(y+1)
theorem combine_fee (x y i j n k : Nat) (a : i≤x) (z : j≤y) (lim : k≤2*n) :
  20+discoveryFee x y+(35+i*(20+18*j))+k*lookupFee n ≤ pairFee n x y:=by
 have hi : i*(20+18*j)≤20*(x+1)*(y+1):=by
  rw [Nat.mul_comm 20 (x+1),Nat.mul_assoc]
  exact Nat.mul_le_mul (by omega) (by omega)
 have left : 128*(x+1)*(y+1)+20*(x+1)*(y+1)≤200*(x+1)*(y+1):=by
  rw [←Nat.add_mul,←Nat.add_mul]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
 have queries:=Nat.mul_le_mul_right (lookupFee n) lim
 rw [Nat.mul_comm 2 n,Nat.mul_assoc] at queries
 unfold pairFee discoveryFee
 omega
theorem combined (r : Fixed g s e left right)
  (ls : Lists g s old fs cs) :
  20+discoveryFee g.lo.cap g.hi.cap+
   (35+left.2.2.length*(20+18*right.2.2.length))+(fs++cs).length*lookupFee g.cap ≤
    pairFee g.cap g.lo.tree.cap g.hi.tree.cap:=by
 rw [r.lhs.ok.capacity,r.rhs.ok.capacity]
 refine combine_fee _ _ _ _ _ _ r.lhs.use_bound r.rhs.use_bound ?_
 rw [List.length_append]
 have:=ls.f.cap
 have:=ls.c.cap
 omega
end A156.KG.Traverse
end
section
namespace A156.KG.Traverse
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
open A156.KG.Merge
open A156.KG.BTip (Area Channels Compare Sweep appendUnique screened)
variable {todo zs : List Node} {len end_ : Nat}
open A156.KG.Compact
variable {aL aR iL iR : Nat} {α β : VT} {as bs : List VT}
theorem counts (lim : n+m<2^32) :
   word m=(BinOp.w .sub).eval 0#64 (word n) ↔ n+m=0:=by
 constructor
 · intro e
   have low:=congrArg (fun w : Word=>w.truncate 32) e
   change (word m).truncate 32=(Nodes.read32 (0#32-(word n).truncate 32)).truncate 32 at low
   rw [Nodes.read32_low,Nodes.truncate,Nodes.truncate] at low
   have z : small n+small m=0#32:=by
     rw [low,BitVec.add_comm,BitVec.sub_add_cancel]
   rw [small,small,←BitVec.ofNat_add,BitVec.toNat_eq,BitVec.toNat_ofNat,
     Nat.mod_eq_of_lt lim] at z
   exact z
 · intro e
   obtain ⟨rfl,rfl⟩ : n=0∧m=0:=by omega
   rfl
theorem u32fit (cap : n<2^32) : ((word n <<< (32:Nat)) >>> (32:Nat))=word n:=by
 apply BitVec.eq_of_toNat_eq
 rw [BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftRight_eq_div_pow,
  Nat.shiftLeft_eq,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n<2^64)]
 omega
end A156.KG.Traverse
end
section
namespace A156.KG.Traverse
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
open A156.KG.Merge
open A156.KG.BTip (Area Channels Compare Sweep appendUnique screened)
variable {todo zs : List Node} {len end_ : Nat}
open A156.KG.Compact
variable {aL aR iL iR : Nat} {α β : VT} {as bs : List VT}
shrincs_block b8464:=Complete.run 8464 7
shrincs_block b8500:=Complete.run 8500 5
structure Started (g : Stem) (b : Nat) (s : MachineState) : Prop where
 pc : s.pc=word 8492
 sp : s.getReg .x2=word b
 base : s.getReg .x8=cursorBase .key
 factor : s.getReg .x11=44#64
 left : s.getReg .x20=Child.ptr g.lo.code
 id : s.getReg .x21=word g.code
 lo : s.getMem (frameAt b 0)=word g.lo.code
 link : s.getMem (frameAt b 2)=word (44*g.lo.code)
 parent : s.getMem (frameAt b 6)=Child.ptr g.code
theorem prime (fr : Frame g b) (r : After g b s 8464) (ok : g.lo.Fits) :
   ∃ t,Steps keygenImage s 7 10 t∧Scratch b s t∧Started g b t:=by
 have a := block (by unfold placed;decide) b8464 r.point
   ⟨access fr r.sp (show 2<14 by decide),access fr r.sp (show 0<14 by decide)⟩
 have save:=saves (i:=2) (j:=0) (op:=b8464.res) fr r.sp (by decide) (by decide) (by decide) rfl
 have:=ok.lt
 have u : ((s.getReg .x9 <<< (32:Nat)) >>> (32:Nat))=word g.lo.code:=by
   rw [r.first,u32fit (by omega)]
 have z : BTip.mul44 ((s.getReg .x9 <<< (32:Nat)) >>> (32:Nat))=word (44*g.lo.code):=by
   rw [u,BTip.mul44_eq]
 refine ⟨_,a,save.private_,⟨rfl,r.sp,r.cursor,rfl,?_,r.slot,save.second.trans u,save.first.trans z,
   (save.other _ (by decide) (by decide) (by decide)).trans r.cell⟩⟩
 change s.getReg .x8+BTip.mul44 ((s.getReg .x9 <<< (32:Nat)) >>> (32:Nat))=_
 rw [r.cursor,z];rfl
structure Ready (g : Stem) (b n m : Nat) (s : MachineState) : Prop extends Stored g b s where
 pc : s.pc=if n+m=0 then word 8520 else word 9532
 table : s.getReg .x8=cursorBase .key
 x : s.getReg .x10=word n
 y : s.getReg .x12=word m
theorem lengths (fr : Frame g b) (r : Started g b s) (fixed : Fixed g s e left right) :
   ∃ t,Steps keygenImage s 7 10 t∧Scratch b s t ∧
     Ready g b left.2.1.length right.2.1.length t:=by
 have lh:=fixed.lhs.discovery.cap
 have rh:=fixed.rhs.discovery.cap
 have:=fixed.lhs.ok.level.2
 have:=fixed.rhs.ok.level.2
 have p := readB (s:=s) (m:=8492) (rd:=.x10) (rs:=.x20) (j:=9) (by unfold placed;decide)
   rfl r.pc r.left fixed.lhs.ok.lt (by decide) fixed.lhs.f (by omega)
 let u:=Fill.see s 8492 .x10 left.2.1.length
 have q:=right_load (s:=u) (g:=g) (mode:=.w) (m:=8496) (rd:=.x12) (j:=9)
   (by unfold placed;decide) rfl rfl r.left fixed.rhs.ok (by decide)
   (show cursorField u g.hi.code 9=small right.2.1.length from fixed.rhs.f) (by omega) (.inl rfl)
 let v:=Fill.see u 8496 .x12 right.2.1.length
 have a := block (s:=v) (by unfold placed;decide) b8500 rfl
   ⟨access fr (s:=v) r.sp (show 1<14 by decide),access fr (s:=v) r.sp (show 3<14 by decide)⟩
 have save:=saves (s:=v) (i:=1) (j:=3) (op:=b8500.res) fr r.sp (by decide) (by decide) (by decide) rfl
 have z : s.getReg .x21*s.getReg .x11=word (44*g.code):=by
   rw [r.id,r.factor];exact BTip.mul44_eq _
 refine ⟨_,(p.trans q).trans a,save.private_,⟨⟨r.sp,r.left,
   (save.other _ (by decide) (by decide) (by decide)).trans r.lo,save.first.trans z,
   (save.other _ (by decide) (by decide) (by decide)).trans r.link,save.second.trans r.id,
   (save.other _ (by decide) (by decide) (by decide)).trans r.parent⟩,?_,r.base,rfl,rfl⟩⟩
 change (if word right.2.1.length != (BinOp.w .sub).eval 0#64 (word left.2.1.length)
   then word 9532 else word 8520)=_
 simp only [bne_iff_ne,ne_eq,counts (n:=left.2.1.length) (m:=right.2.1.length) (by omega),ite_not]
end A156.KG.Traverse
end
section
namespace A156.KG.Traverse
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
open A156.KG.Merge
open A156.KG.BTip (Area Channels Compare Sweep appendUnique screened)
variable {todo zs : List Node} {len end_ : Nat}
open A156.KG.Compact
variable {aL aR iL iR : Nat} {α β : VT} {as bs : List VT}
attribute [local irreducible] watch context Compact.collect
def DiscoveryWork :=
 ∀ (h : Hash) (rows : List Node) (g : Stem) (b : Nat) (s : MachineState)
   (old : Past) (e : Half) (l r : Output),
  Frame g b→ Fixed g s e l r→ Lists g s old [] []→
  Ready g b l.2.1.length r.2.1.length s→ 0<l.2.1.length+r.2.1.length→
  let fs:=discoveries g l r
  ∃ t,Span g (b+48) s t h rows old fs (discoveryFee g.lo.cap g.hi.cap) ∧
   Lists g t (Compact.collect h rows g fs old).2 fs []∧Stored g b t∧t.pc=word 8520
theorem through_discovery (work : DiscoveryWork) (h : Hash) (rows : List Node)
   (fr : Frame g b) (fixed : Fixed g s e left right) (ls : Lists g s old [] [])
   (r : After g b s 8464) :
   let F:=discoveries g left right
   ∃ t,Span g (b+48) s t h rows old F (20+discoveryFee g.lo.cap g.hi.cap) ∧
     Lists g t (Compact.collect h rows g F old).2 F []∧Stored g b t∧t.pc=word 8520:=by
 obtain ⟨u,p,d,a⟩:=prime fr r fixed.lhs.ok
 obtain ⟨v,q,z,reg⟩:=lengths fr a (fixed.move (d.guard fr))
 have guard:=(d.trans z).guard fr
 have partial_ : Span g (b+48) s v h rows old [] 20:=by
   refine ⟨guard,14,20,0,?_,by simp⟩
   rw [collect_nil]
   exact Walk.ordinary (p.trans q)
 have next:=(d.trans z).lists fr ls
 have go:=reg.pc
 by_cases empty : left.2.1.length+right.2.1.length=0
 · have no : discoveries g left right=[]:=by
     unfold discoveries dl
     rw [empty,disc,List.take_nil]
   rw [if_pos empty] at go
   simp only [no,collect_nil]
   exact ⟨v,partial_.weaken (by omega),next,reg.toStored,go⟩
 obtain ⟨t,w,out,rest_,end_⟩:=work h rows g b v old e left right fr
   (fixed.move guard) next reg (by omega)
 obtain ⟨n,c,i,path,fee⟩:=w.run
 exact ⟨t,⟨guard.trans w.delta,_,_,_,(Walk.ordinary (p.trans q)).trans path,by omega⟩,out,rest_,end_⟩
theorem traverse (work : DiscoveryWork) : PairWork:=by
 intro h rows g b s old e left right nd fork fr initial magic
 obtain ⟨fixed,ls⟩:=Merge.start initial nd fork magic
 obtain ⟨v,w,next,reg,go⟩:=through_discovery work h rows fr fixed ls initial.regs
 obtain ⟨t,step,out,entry⟩:=candidates_from_stack h rows fr (fixed.move w.delta) next reg go
 have path:=w.join step
 have f:=fixed.move path.delta
 obtain ⟨n,c,d,run,fee⟩:=path.run
 refine ⟨t,n,c,d,run,fee.trans (combined f out),
  fun v hv=>path.delta.stack _ (by omega),path.delta.far,f,?_,entry⟩
 rw [collect_append]
 exact out
theorem with_discovery (work : DiscoveryWork) :
  Assembly.GenSimulation ∧ ∀ sk,Fast keygenImage (.keygen sk) :=
 with_pairs (traverse work)
end A156.KG.Traverse
end
section
namespace A156.KG.Discover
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
open A156.KG.Merge
open A156.KG.BTip (Area Channels Compare Sweep appendUnique screened)
variable {todo zs : List Node} {len end_ : Nat}
open A156.KG.Compact
variable {aL aR iL iR : Nat} {α β : VT} {as bs : List VT}
open A156.KG.Traverse
variable {j₁ j₂ stage pos lim piv : Nat} {odd : Bool} {pivot scan : Node}
attribute [local irreducible] watch context Compact.collect
def pickSide (odd : Bool) (g : Stem):=if odd then g.hi else g.lo
def stream (odd : Bool) (left right : Output):=if odd then left.2.1 else right.2.1
def polar (odd : Bool) (x y : Node) : Pair:=if odd then (y,x) else (x,y)
def fitsPair (g : Stem) (odd : Bool) (x y : Node) :=
 agree g.bits (polar odd x y).1 (polar odd x y).2
def push (g : Stem) (odd : Bool) (x y : Node) : List Pair :=
 if fitsPair g odd x y then [polar odd x y] else []
def slice (g : Stem) (odd : Bool) (x : Node) (ys : List Node) : List Pair :=
 (ys.filter (fitsPair g odd x)).map (polar odd x)
theorem slice_cons (room : fs.length<g.cap) :
   (slice g odd x (y::ys)).take (g.cap-fs.length) =
     push g odd x y ++ (slice g odd x ys).take (g.cap-(fs++push g odd x y).length):=by
 unfold slice push
 rw [List.filter_cons]
 split
 · rw [List.map_cons,List.length_append,List.length_singleton,
     show g.cap-fs.length=g.cap-(fs.length+1)+1 by omega]
   rfl
 · rw [List.append_nil];rfl
def enterPC (odd : Bool):=if odd then word 9936 else word 9740
def dataPC (odd : Bool):=if odd then word 9944 else word 9748
def tickPC (odd : Bool):=if odd then word 10064 else word 9864
def modeOf (odd : Bool):=if odd then Mode.odd else Mode.even
def endReg (odd : Bool):=if odd then Reg.x21 else Reg.x8
def idReg (odd : Bool):=if odd then Reg.x9 else Reg.x21
def scanReg (odd : Bool):=if odd then Reg.x27 else Reg.x9
def ptrReg (odd : Bool):=if odd then Reg.x8 else Reg.x27
def flexible : List Reg:=[.x8,.x9,.x21,.x27]
structure Live (g : Stem) (b stage n : Nat) (s : MachineState) : Prop extends Stored g b s where
 mask : s.getReg .x18=cellAt .key g.code 3
 store : s.getReg .x19=word 2107048
 target : s.getReg .x22=word 8718816
 pos : s.getReg .x23=word stage
 dest : s.getReg .x24=cellAt .key g.code 9
 total : s.getReg .x25=cellAt .key g.lo.code 9
 cap : s.getReg .x26=cellAt .key g.code 4
 off : s.getMem (frameAt b 4)=cellAt .key g.code 6
 lob : s.getMem (frameAt b 5)=cellAt .key g.lo.code 6
 count : s.getReg .x11=word n
theorem Live.buf (r : Live g b stage n s) : FStore g b s:=⟨r.dest,r.target,r.off⟩
theorem Live.move (r : Live g b stage n s) (fr : Frame g b) (d : Guard g b s t)
   (regs : Merge.Saved flexible s t) (ct : t.getReg .x11=word m) : Live g b stage m t :=
 ⟨⟨(regs _ (by decide) (by decide)).trans r.sp,(regs _ (by decide) (by decide)).trans r.cursor,
   (stack_same fr d (by decide)).trans r.lo,(stack_same fr d (by decide)).trans r.addr,
   (stack_same fr d (by decide)).trans r.link,(stack_same fr d (by decide)).trans r.code,
   (stack_same fr d (by decide)).trans r.parent⟩,
   (regs _ (by decide) (by decide)).trans r.mask,(regs _ (by decide) (by decide)).trans r.store,
   (regs _ (by decide) (by decide)).trans r.target,(regs _ (by decide) (by decide)).trans r.pos,
   (regs _ (by decide) (by decide)).trans r.dest,(regs _ (by decide) (by decide)).trans r.total,
   (regs _ (by decide) (by decide)).trans r.cap,(stack_same fr d (by decide)).trans r.off,
   (stack_same fr d (by decide)).trans r.lob,ct⟩
structure Cycle (odd : Bool) (g : Stem) (b stage n j lim piv : Nat) (x : Node)
  (s : MachineState) : Prop extends Live g b stage n s where
 end_ : s.getReg (endReg odd)=word (lim-1)
 id : s.getReg (idReg odd)=word piv
 index : s.getReg (scanReg odd)=word j
 address : s.getReg (ptrReg odd)=Finish.entry (word piv)
 own : rowOf (pickSide odd g) piv
 val : Rec s (word piv) x
theorem Cycle.move (r : Cycle odd g b stage n j lim piv x s) (fr : Frame g b)
   (fixed : Fixed g s e left right) (d : Guard g b s t)
   (regs : Merge.Saved [scanReg odd] s t)
   (ct : t.getReg .x11=word m) (ix : t.getReg (scanReg odd)=word k) :
   Cycle odd g b stage m k lim piv x t:=by
 have flex : [scanReg odd]⊆flexible:=by cases odd <;> simp [scanReg,flexible]
 refine ⟨r.toLive.move fr d (regs.more flex) ct,
   (regs _ (by cases odd <;> decide) (by cases odd <;> decide)).trans r.end_,
   (regs _ (by cases odd <;> decide) (by cases odd <;> decide)).trans r.id,ix,
   (regs _ (by cases odd <;> decide) (by cases odd <;> decide)).trans r.address,r.own,?_⟩
 cases odd
 · exact (d.childL fixed.lhs.ok).records _ _ r.own r.val
 · exact (d.childR fixed.rhs.ok).records _ _ r.own r.val
end A156.KG.Discover
end
section
namespace A156.KG.Discover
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
open A156.KG.Merge
open A156.KG.BTip (Area Channels Compare Sweep appendUnique screened)
variable {todo zs : List Node} {len end_ : Nat}
open A156.KG.Compact
variable {aL aR iL iR : Nat} {α β : VT} {as bs : List VT}
open A156.KG.Traverse
variable {j₁ j₂ stage pos lim piv : Nat} {odd : Bool} {pivot scan : Node}
attribute [local irreducible] watch context Compact.collect
shrincs_block b9752:=Complete.run 9752 4
theorem even_id (pc : s.pc=word 9748) (r : Fixed g s e left right)
   (q : Cycle false g b stage n j lim piv x s) (get : right.2.1[j]?=some y) :
   ∃ t k,Part [] s t 6∧t.pc=word 9772∧t.getReg .x11=s.getReg .x11 ∧
     t.getReg .x12=word k∧rowOf g.hi k∧Rec s (word k) y:=by
 obtain ⟨k,h,tag,rec_⟩:=r.rhs.discovery.data j y get
 have hlt:=id_lt r.rhs.ok h
 have valid:=bound r.rhs.ok r.rhs.deep (lt_of_lt_of_le
   (List.getElem?_eq_some_iff.mp get).1 r.rhs.discovery.cap)
 have p := load_part (rs:=[]) (rd:=.x10) (.inr (by decide)) <|
   right_load (s:=s) (g:=g) (mode:=.w) (m:=9748) (j:=6) (by unfold placed;decide)
     rfl pc q.cursor r.rhs.ok (by decide) r.rhs.offset (by omega) (.inl rfl)
 let u:=Fill.see s 9748 .x10 g.hi.off
 have step:=part (s:=u) (rs:=[]) (by unfold placed;decide) b9752 rfl (by trivial) rfl rfl rfl rfl
 let v:=b9752.res.toState u
 have loc : v.getReg .x10=Complete.ptr false (g.hi.off+j):=by
   have cur : s.getReg .x9=word j:=q.index
   change s.getReg .x22+(((s.getReg .x9+word g.hi.off) <<< (32:Nat)) >>> (30:Nat))=_
   rw [cur,q.target,BitVec.add_comm,BitVec.add_comm (word j)]
   exact BTip.channel_index false _ _ valid
 have last := load_part (rs:=[]) (rd:=.x12) (.inr (by decide)) <|
   loadB (s:=v) (m:=9768) (rs:=.x10) (kind:=.wu) (δ:=0#64) (n:=k)
     (by unfold placed;decide) rfl rfl (by rw [BitVec.add_zero,loc])
     (BTip.ptrValid false valid) tag (by omega) (.inr rfl)
 exact ⟨_,k,(p.trans step).trans last,rfl,rfl,rfl,h,rec_⟩
end A156.KG.Discover
end
section
namespace A156.KG.Discover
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
open A156.KG.Merge
open A156.KG.BTip (Area Channels Compare Sweep appendUnique screened)
variable {todo zs : List Node} {len end_ : Nat}
open A156.KG.Compact
variable {aL aR iL iR : Nat} {α β : VT} {as bs : List VT}
open A156.KG.Traverse
variable {j₁ j₂ stage pos lim piv : Nat} {odd : Bool} {pivot scan : Node}
attribute [local irreducible] watch context Compact.collect
shrincs_block b9772:=Complete.run 9772 4
shrincs_block b9792:=Complete.run 9792 3
theorem even_match (pc : s.pc=word 9772) (r : Fixed g s e left right)
   (q : Cycle false g b stage n j lim piv x s)
   (id : s.getReg .x12=word k) (data : Rec s (word k) y) :
   ∃ t,Part [] s t 8 ∧
     t.pc=(if fitsPair g false x y then word 9804 else word 9864) ∧
     t.getReg .x11=s.getReg .x11∧t.getReg .x12=word k:=by
 have addr : s.getReg .x19+(s.getReg .x12 <<< (5:Nat))=Finish.entry (word k):=by
   rw [id,q.store,BitVec.add_comm];rfl
 have ref : s.getReg .x27=Finish.entry (word piv):=q.address
 obtain ⟨lo,lv⟩:=Lookup.readLo q.val ref
 obtain ⟨hi,hv⟩:=Lookup.readLo data addr
 have p:=part (rs:=[]) (by unfold placed;decide) b9772 pc ⟨hi,lo⟩ rfl rfl rfl rfl
 let u:=b9772.res.toState s
 have d := load_part (rs:=[]) (rd:=.x14) (.inr (by decide)) <|
   loadB (s:=u) (m:=9788) (rs:=.x18) (kind:=.wu) (δ:=0#64) (n:=2^g.bits-1)
     (by unfold placed;decide) rfl rfl (by rw [BitVec.add_zero];exact q.mask)
     (Child.access32 r.ok.lt (show 3<11 by decide)) r.mask (mask_small r.ok) (.inr rfl)
 let v:=Fill.see u 9788 .x14 (2^g.bits-1)
 have last:=part (s:=v) (rs:=[]) (by unfold placed;decide) b9792 rfl (by trivial) rfl rfl rfl rfl
 refine ⟨_,(p.trans d).trans last,?_,rfl,id⟩
 change (if ((s.getMem (s.getReg .x19+(s.getReg .x12 <<< (5:Nat))) ^^^ s.getMem (s.getReg .x27)) &&& word (2^g.bits-1)) != 0#64
   then word 9864 else word 9804)=(if agree g.bits x y then word 9804 else word 9864)
 rw [lv,hv,thumb r.ok]
 cases agree g.bits x y <;> rfl
end A156.KG.Discover
end
section
namespace A156.KG.Discover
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
open A156.KG.Merge
open A156.KG.BTip (Area Channels Compare Sweep appendUnique screened)
variable {todo zs : List Node} {len end_ : Nat}
open A156.KG.Compact
variable {aL aR iL iR : Nat} {α β : VT} {as bs : List VT}
open A156.KG.Traverse
variable {j₁ j₂ stage pos lim piv : Nat} {odd : Bool} {pivot scan : Node}
attribute [local irreducible] watch context Compact.collect
shrincs_block b9944:=Complete.run 9944 1
shrincs_block b9952:=Complete.run 9952 4
theorem odd_id (fr : Frame g b) (pc : s.pc=word 9944) (r : Fixed g s e left right)
   (q : Cycle true g b stage n j lim piv x s) (get : left.2.1[j]?=some y) :
   ∃ t k,Part [] s t 7∧t.pc=word 9972∧t.getReg .x11=s.getReg .x11 ∧
     t.getReg .x10=word k∧rowOf g.lo k∧Rec s (word k) y:=by
 obtain ⟨k,h,tag,rec_⟩:=r.lhs.discovery.data j y get
 have hlt:=id_lt r.lhs.ok h
 have valid:=bound r.lhs.ok r.lhs.deep (lt_of_lt_of_le
   (List.getElem?_eq_some_iff.mp get).1 r.lhs.discovery.cap)
 have ok : accessValid (lengthAddr.eval s) 8=true:=by
   rw [lengthFrame q.sp];exact fr.room.valid (by decide)
 have a := part (rs:=[]) (by unfold placed;decide) b9944 pc
   ok rfl rfl rfl rfl
 let z:=b9944.res.toState s
 have off : z.getReg .x10=cellAt .key g.lo.code 6:=by
   have eq : z.getReg .x10=s.getMem (lengthAddr.eval s):=rfl
   rw [eq,lengthFrame q.sp,q.lob]
 have p := load_part (rs:=[]) (rd:=.x10) (.inr (by decide)) <|
   BTip.fieldB (s:=z) (m:=9948) (rs:=.x10) (by unfold placed;decide) rfl rfl
     off r.lhs.ok.lt (by decide)
     (show cursorField z g.lo.code 6=small g.lo.off from r.lhs.offset) (by omega)
 let u:=Fill.see z 9948 .x10 g.lo.off
 have step:=part (s:=u) (rs:=[]) (by unfold placed;decide) b9952 rfl (by trivial) rfl rfl rfl rfl
 let v:=b9952.res.toState u
 have loc : v.getReg .x10=Complete.ptr false (g.lo.off+j):=by
   have cur : s.getReg .x27=word j:=q.index
   change s.getReg .x22+(((s.getReg .x27+word g.lo.off) <<< (32:Nat)) >>> (30:Nat))=_
   rw [cur,q.target,BitVec.add_comm,BitVec.add_comm (word j)]
   exact BTip.channel_index false _ _ valid
 have last := load_part (rs:=[]) (rd:=.x10) (.inr (by decide)) <|
   loadB (s:=v) (m:=9968) (rs:=.x10) (kind:=.wu) (δ:=0#64) (n:=k)
     (by unfold placed;decide) rfl rfl (by rw [BitVec.add_zero,loc])
     (BTip.ptrValid false valid) tag (by omega) (.inr rfl)
 exact ⟨_,k,((a.trans p).trans step).trans last,rfl,rfl,rfl,h,rec_⟩
end A156.KG.Discover
end
section
namespace A156.KG.Discover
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
open A156.KG.Merge
open A156.KG.BTip (Area Channels Compare Sweep appendUnique screened)
variable {todo zs : List Node} {len end_ : Nat}
open A156.KG.Compact
variable {aL aR iL iR : Nat} {α β : VT} {as bs : List VT}
open A156.KG.Traverse
variable {j₁ j₂ stage pos lim piv : Nat} {odd : Bool} {pivot scan : Node}
attribute [local irreducible] watch context Compact.collect
shrincs_block b9972:=Complete.run 9972 4
shrincs_block b9992:=Complete.run 9992 3
theorem odd_match (pc : s.pc=word 9972) (r : Fixed g s e left right)
   (q : Cycle true g b stage n j lim piv x s)
   (id : s.getReg .x10=word k) (data : Rec s (word k) y) :
   ∃ t,Part [] s t 8 ∧
     t.pc=(if fitsPair g true x y then word 10004 else word 10064) ∧
     t.getReg .x11=s.getReg .x11∧t.getReg .x10=word k:=by
 have addr : s.getReg .x19+(s.getReg .x10 <<< (5:Nat))=Finish.entry (word k):=by
   rw [id,q.store,BitVec.add_comm];rfl
 have ref : s.getReg .x8=Finish.entry (word piv):=q.address
 obtain ⟨lo,lv⟩:=Lookup.readLo q.val ref
 obtain ⟨hi,hv⟩:=Lookup.readLo data addr
 have p:=part (rs:=[]) (by unfold placed;decide) b9972 pc ⟨lo,hi⟩ rfl rfl rfl rfl
 let u:=b9972.res.toState s
 have d := load_part (rs:=[]) (rd:=.x14) (.inr (by decide)) <|
   loadB (s:=u) (m:=9988) (rs:=.x18) (kind:=.wu) (δ:=0#64) (n:=2^g.bits-1)
     (by unfold placed;decide) rfl rfl (by rw [BitVec.add_zero];exact q.mask)
     (Child.access32 r.ok.lt (show 3<11 by decide)) r.mask (mask_small r.ok) (.inr rfl)
 let v:=Fill.see u 9988 .x14 (2^g.bits-1)
 have last:=part (s:=v) (rs:=[]) (by unfold placed;decide) b9992 rfl (by trivial) rfl rfl rfl rfl
 refine ⟨_,(p.trans d).trans last,?_,rfl,id⟩
 change (if ((s.getMem (s.getReg .x8) ^^^ s.getMem (s.getReg .x19+(s.getReg .x10 <<< (5:Nat)))) &&& word (2^g.bits-1)) != 0#64
   then word 10064 else word 10004)=(if agree g.bits y x then word 10004 else word 10064)
 rw [lv,hv,thumb r.ok]
 cases agree g.bits y x <;> rfl
end A156.KG.Discover
end
section
namespace A156.KG.Discover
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
open A156.KG.Merge
open A156.KG.BTip (Area Channels Compare Sweep appendUnique screened)
variable {todo zs : List Node} {len end_ : Nat}
open A156.KG.Compact
variable {aL aR iL iR : Nat} {α β : VT} {as bs : List VT}
open A156.KG.Traverse
variable {j₁ j₂ stage pos lim piv : Nat} {odd : Bool} {pivot scan : Node}
attribute [local irreducible] watch context Compact.collect
theorem check_pair (fr : Frame g b) (pc : s.pc=dataPC odd)
   (r : Cycle odd g b stage n j lim piv x s) (fixed : Fixed g s e left right)
   (get : (stream odd left right)[j]?=some y) :
   ∃ t k,Part [] s t k∧k≤15∧t.getReg .x11=s.getReg .x11 ∧
     (fitsPair g odd x y=true→ ∃ a b₀,SiteAt (modeOf odd) g t b a b₀ ∧
       Children g t a b₀ (polar odd x y)) ∧
     (fitsPair g odd x y=false→ t.pc=tickPC odd):=by
 cases odd
 · obtain ⟨u,ki,p,here,cnt,id,own,val⟩:=even_id pc fixed r get
   have z:=r.move fr fixed (Guard.same p.same) (p.regs.narrow _) (cnt.trans r.count)
     ((p.regs _ (by decide) (by decide)).trans r.index)
   obtain ⟨t,q,go,carry,key⟩:=even_match here (fixed.same p.same) z id (recSame val p.same)
   have w:=p.trans q
   refine ⟨_,_,w,by decide,carry.trans cnt,?_,?_⟩
   · intro success
     rw [if_pos success] at go
     exact ⟨piv,ki,⟨go,(w.regs _ (by decide) (by decide)).trans r.sp,
       (congrFun w.same _).trans r.parent,(w.regs .x21 (by decide) (by decide)).trans r.id,key⟩,
       r.own,own,recSame r.val w.same,recSame val w.same⟩
   · intro failure
     rw [failure,if_neg (by decide : ¬ false=true)] at go
     exact go
 · obtain ⟨u,ki,p,here,cnt,id,own,val⟩:=odd_id fr pc fixed r get
   have z:=r.move fr fixed (Guard.same p.same) (p.regs.narrow _) (cnt.trans r.count)
     ((p.regs _ (by decide) (by decide)).trans r.index)
   obtain ⟨t,q,go,carry,key⟩:=odd_match here (fixed.same p.same) z id (recSame val p.same)
   have w:=p.trans q
   refine ⟨_,_,w,by decide,carry.trans cnt,?_,?_⟩
   · intro success
     rw [if_pos success] at go
     exact ⟨ki,piv,⟨go,(w.regs _ (by decide) (by decide)).trans r.sp,
       (congrFun w.same _).trans r.parent,key,(w.regs .x9 (by decide) (by decide)).trans r.id⟩,
       own,r.own,recSame val w.same,recSame r.val w.same⟩
   · intro failure
     rw [failure,if_neg (by decide : ¬ false=true)] at go
     exact go
theorem one (h : Hash) (rows : List Node)
   (fr : Frame g b) (pc : s.pc=dataPC odd) (r : Cycle odd g b stage fs.length j lim piv x s)
   (fixed : Fixed g s e left right) (ls : Lists g s old fs [])
   (room : fs.length<g.cap) (get : (stream odd left right)[j]?=some y) :
   let ks:=push g odd x y
   ∃ t,Span g b s t h rows old ks 15 ∧
     Lists g t (Compact.collect h rows g ks old).2 (fs++ks) [] ∧
     Cycle odd g b stage (fs++ks).length j lim piv x t∧t.pc=tickPC odd:=by
 obtain ⟨u,k,p,fee,cnt,hit,skip⟩:=check_pair fr pc r fixed get
 have z:=r.move fr fixed (Guard.same p.same) (p.regs.narrow _) (cnt.trans r.count)
   ((p.regs _ (by cases odd <;> decide) (by cases odd <;> decide)).trans r.index)
 dsimp only [push]
 split <;> rename_i truth
 · obtain ⟨a₁,a₂,site,ch⟩:=hit truth
   obtain ⟨t,n,c,d,w,cost,delta,regs,next,go,end_⟩ :=
     oneF h fr site (by cases odd <;> decide) z.buf (fixed.same p.same)
       (ls.same p.same) ch room
   have a:=Span.single (rows:=rows) w delta (show c≤lookupFee g.cap by omega)
   rw [update_single]
   exact ⟨_,(Span.pre p.path p.same a).weaken (by omega),next,
     z.move fr (fixed.same p.same) delta (regs.narrow _) (by simpa using end_)
       ((regs _ (by cases odd <;> decide) (by simp)).trans z.index),
     by cases odd <;> exact go⟩
 · rw [collect_nil,List.append_nil]
   exact ⟨_,(Span.nil p.path p.same).weaken fee,ls.same p.same,z,skip (by simpa using truth)⟩
end A156.KG.Discover
end
