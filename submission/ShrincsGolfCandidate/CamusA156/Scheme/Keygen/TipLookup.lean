-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Keygen.ResidentTip
import ShrincsGolfCandidate.CamusA156.Scheme.Keygen.RequestResident
import ShrincsGolfCandidate.CamusA156.Scheme.Keygen.ChildRequest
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
namespace A156.KG.BTip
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
structure Writing (g : Stem) (b n : Nat) (s : MachineState) (x : Node) : Prop extends Stage g b n s where
 pc : s.pc=word 8388
 next : s.getReg .x10=word (n+1)
 index : s.getReg .x5=word g.base
 dest : s.getReg .x11=Finish.entry (word (g.base+n))
 lo : s.getReg .x8=(splitNode x).x
 hi : s.getReg .x12=(splitNode x).y
 top : (splitNode x).z=0
shrincs_block b8324:=run 8324 16
def calcReply (s : MachineState):=b8324.res.toState s
theorem project_path (reg : Incremented g b n s) (f : Frame g b) :
   Steps keygenImage s 16 22 (calcReply s):=by
 have ok (j : Nat) (lt : j<208) (al : j%8=0) :
     accessValid (s.getReg .x2+word (40+j)) 8=true:=by
   rw [stack_pos reg.sp];exact posSafe (inner_room f) lt al
 exact block (by unfold placed;decide) b8324 reg.pc
   ⟨ok 16 (by decide) (by decide),ok 24 (by decide) (by decide),ok 32 (by decide) (by decide)⟩
theorem outputs (reg : Incremented g b n s) (reply : AnswerAt s (b+40) ans) :
  (calcReply s).getReg .x8=(splitNode (project 120 ans)).x ∧
  (calcReply s).getReg .x12=(splitNode (project 120 ans)).y:=by
 have low : (calcReply s).getReg .x8=s.getMem (s.getReg .x2+word (40+16)):=rfl
 have high : (calcReply s).getReg .x12 =
   Leaf.upper (s.getMem (s.getReg .x2+word (40+24))) (s.getMem (s.getReg .x2+word (40+32)))
    (s.getReg .x28) (s.getReg .x30):=rfl
 rw [low,high,stack_pos reg.sp,stack_pos reg.sp,stack_pos reg.sp,
  reg.magicEq,reg.modu,reply.x,reply.y,reply.z]
 exact ⟨(Chain.project120 ans).1,(Chain.project120 ans).2.1⟩
theorem target (reg : Incremented g b n s) (lim : g.base+n<150810) :
  (calcReply s).getReg .x11=Finish.entry (word (g.base+n)):=by
 have send : (calcReply s).getReg .x11=s.getReg .x29 +
  (((s.getReg .x11 + s.getReg .x5) <<< (32:Nat)) >>> (27:Nat)):=rfl
 have sum : s.getReg .x11 + s.getReg .x5=word (g.base+n):=by
  rw [reg.count,reg.index,BitVec.add_comm,word,word,word,BitVec.ofNat_add]
 rw [send,sum,Request.offset lim,reg.bank,BitVec.add_comm]
 rfl
theorem prepare (reg : Stage g b n s) (pc : s.pc=word 8308) (hdr : Head g s n)
  (lim : g.base+n<150810) (lt : n<11) (f : Frame g b) (reply : AnswerAt s (b+40) ans) :
  ∃ t,Steps keygenImage s 20 26 t∧Writing g b n t (project 120 ans)∧Bump s t g.code n:=by
 obtain ⟨u,p,r,m⟩:=bump reg pc hdr lt
 obtain ⟨lo,hi⟩:=outputs r (m.reply hdr.fits.lt (inner_room f) reply)
 refine ⟨_,p.trans (project_path r f),⟨⟨⟨r.sp,r.slot,r.addr,r.seen,r.cap,r.seq,r.base,r.stride,r.rows0,r.tag,r.magicEq,r.bank,r.modu,r.neg⟩,r.nonce⟩,rfl,r.next,r.index,
  target r lim,lo,hi,(Chain.project120 ans).2.2.symm⟩,?_⟩
 exact ⟨m.count,m.same,m.far⟩
end A156.KG.BTip
end
section
namespace A156.KG.BTip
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
shrincs_block b8388:=run 8388 1
shrincs_block b8396:=run 8396 2
def lowStore (s : MachineState):=b8388.res.toState s
def wholeStore (s : MachineState):=b8396.res.toState (Fill.see (lowStore s) 8392 .x8 11)
theorem low_preserves (r : Writing g b n s x) (lim : g.base+n<150810) (ok : g.Fits) :
  cursorField (lowStore s) g.code 4=cursorField s g.code 4:=by
 have ne:=outside_record lim _ (Or.inr (cursor_bounds ok.lt (show 4<11 by decide)).1) 0 (by decide)
 have m : (lowStore s).getMem (alignToDword (cellAt .key g.code 4))=
   s.getMem (alignToDword (cellAt .key g.code 4)):=by
  apply Result.toState_getMem_frame
  intro kv own
  have f:=List.mem_map_of_mem (f:=Prod.fst) own
  rw [show b8388.res.st.mem.map Prod.fst=[⟨some (.reg .x11),0#64⟩] by rfl,List.mem_singleton] at f
  rw [f]
  change _≠s.getReg .x11+0#64
  rw [r.dest];exact ne
 unfold cursorField MachineState.getWord32
 rw [m]
theorem store_nodes (r : Writing g b n s x) (lim : g.base+n<150810)
  (ok : g.Fits) (cap : cursorField s g.code 4=small 11) :
  Steps keygenImage s 4 4 (wholeStore s):=by
 have read : Readable (s.getReg .x11):=by rw [r.dest];exact rec_ok lim
 have a:=block (by unfold placed;decide) b8388 r.pc read.2.2
 have q:=fieldB (s:=lowStore s) (n:=11) (m:=8392) (rd:=.x8)
  (by unfold placed;decide) rfl rfl r.cap ok.lt (by decide)
  ((low_preserves r lim ok).trans cap) (by decide)
 have e:=block (s:=Fill.see (lowStore s) 8392 .x8 11)
  (by unfold placed;decide) b8396 rfl ⟨read.1,read.2.1⟩
 exact (a.trans q).trans e
theorem stored (r : Writing g b n s x) :
  Leaf.Put (Finish.entry (word (g.base+n))) (splitNode x) s (wholeStore s):=by
 intro v
 have row : (wholeStore s).getMem v =
   if v=s.getReg .x11+16#64 then 0#64
   else if v=s.getReg .x11+8#64 then s.getReg .x12
   else if v=s.getReg .x11+0#64 then s.getReg .x8
   else s.getMem v:=rfl
 rw [row,r.dest,r.hi,r.lo,BitVec.add_zero,r.top]
 rfl
def tagged (g : Stem) (n : Nat) (s : MachineState) :=
 put32 (wholeStore s) (atRec (g.base+n) 24) (small n) 8404
def linked (g : Stem) (n : Nat) (s : MachineState) :=
 put32 (tagged g n s) (atRec (g.base+n) 28) 4294967295 8408
theorem write_tags (r : Writing g b n s x) (lim : g.base+n<150810) :
  Steps keygenImage (wholeStore s) 2 2 (linked g n s):=by
 have loc : (wholeStore s).getReg .x11=Finish.entry (word (g.base+n)):=r.dest
 have nonce : ((wholeStore s).getReg .x9).truncate 32=small n:=by
  change (s.getReg .x9).truncate 32=_
  rw [r.nonce,Nodes.truncate]
 have first:=storeB (s:=wholeStore s) (k:=8404) (rs:=.x11) (rd:=.x9) (δ:=24#64)
  (by unfold placed;decide) rfl rfl (by rw [loc];rfl)
  (rec_safe32 lim (show 24<32 by decide) (by decide)) nonce
 have hi : ((tagged g n s).getReg .x31).truncate 32=4294967295:=by
  change (s.getReg .x31).truncate 32=_
  rw [r.neg];rfl
 have p : (tagged g n s).getReg .x11=Finish.entry (word (g.base+n)):=r.dest
 have last:=storeB (s:=tagged g n s) (k:=8408) (rs:=.x11) (rd:=.x31) (δ:=28#64)
  (by unfold placed;decide) rfl rfl (by rw [p];rfl) (rec_safe32 lim (show 28<32 by decide) (by decide)) hi
 exact first.trans last
end A156.KG.BTip
end
section
namespace A156.KG.BTip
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
theorem produced (h : i<150810) (p : Leaf.Put (Finish.entry (word i)) (splitNode x) s u)
   (pair : PairAt t i L R) (rest : ∀ v,v≠atRec i 24→ t.getMem v=u.getMem v) :
   Typed t i x L R ∧ ∀ v,Clear i v→ t.getMem v=s.getMem v:=by
 have cap : (word i).toNat<150810:=by
   rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
   exact h
 refine ⟨⟨h,immutable_value h (s:=u) ⟨cap,p.read⟩ ?_,pair⟩,?_⟩
 · intro j hj
   apply rest
   intro eq
   have:=(rec_identity (m:=j) (j:=24) h h (by decide) (by omega) eq).2
   omega
 · intro v clear
   have low:=clear 0 (by decide)
   rw [rec_zero] at low
   exact (rest v (clear 24 (by decide))).trans (p.outside low (clear 8 (by decide)) (clear 16 (by decide)))
theorem append_result (hk : k<512) (count : Bump a s k n)
   (typed : Typed t (idx+n) x L R) (rest : ∀ v,Clear (idx+n) v→ t.getMem v=s.getMem v) :
   Inserted a t k idx n x L R:=by
 have intact (i j : Nat) (hi : i<512) (hj : j<11) :
     cursorField t i j=cursorField s i j:=by
   have different:=outside_record typed.valid _ (Or.inr (cursor_bounds hi hj).1)
   unfold cursorField MachineState.getWord32
   rw [rest _ different]
 exact ⟨hk,typed,(intact _ _ hk (by decide)).trans count.count,
   fun i j hi hj ne=>(intact i j hi hj).trans (count.same i j hi hj ne),
   fun v ne ok=>(rest v ok).trans (count.far v ne)⟩
theorem placed_result (r : Writing g b n s x) (lim : g.base+n<150810)
  (ok : g.Fits) (count : Bump a s g.code n) :
  Inserted a (linked g n s) g.code g.base n x (small n) 4294967295:=by
 obtain ⟨pair,rest⟩:=write_plain (s:=wholeStore s) (t:=tagged g n s) (L:=small n) (R:=4294967295)
  (i:=8404) (j:=8408) lim rfl
 obtain ⟨p,f⟩:=produced lim (stored r) pair rest
 exact append_result ok.lt count p f
theorem mem_result (r : Inserted s t k idx n x L R) (mem : u.mem=t.mem) :
  Inserted s u k idx n x L R:=by
 have same (i j : Nat) : cursorField u i j=cursorField t i j:=by
  simp only [cursorField,MachineState.getWord32,MachineState.getMem,mem]
 have new_ : Typed u (idx+n) x L R :=
  Keeps.from_words (s:=t) (t:=u) (fun _ _ _=>congrFun mem _) r.new
 exact ⟨r.valid,new_,(same _ _).trans r.count,fun _ _ hi hj off =>
  (same _ _).trans (r.same _ _ hi hj off),fun _ ne cl=>(congrFun mem _).trans (r.other _ ne cl)⟩
shrincs_block b8412:=run 8412 2
structure Advance (g : Stem) (b n : Nat) (s : MachineState) : Prop extends Stage g b n s where
 pc : s.pc=if n<11 then word 8108 else word 8420
 index : s.getReg .x5=word g.base
 count : s.getReg .x10=word n
theorem advance (reg : Writing g b n s x) (lim : g.base+n<150810)
  (ok : g.Fits) (count : Bump a s g.code n) (cap : cursorField a g.code 4=small 11) :
  ∃ t,Steps keygenImage s 8 8 t∧Advance g b (n+1) t ∧
   Inserted a t g.code g.base n x (small n) 4294967295:=by
 have mx:=(count.same g.code 4 ok.lt (by decide) (.inr (by decide))).trans cap
 have pair:=(store_nodes reg lim ok mx).trans (write_tags reg lim)
 have op:=block (s:=linked g n s) (by unfold placed;decide) b8412 rfl (by trivial)
 let t:=b8412.res.toState (linked g n s)
 have test : t.pc=if BitVec.ult (s.getReg .x10) (word 11) then word 8108 else word 8420:=rfl
 rw [reg.next,u_lit (by omega) (by decide)] at test
 simp only [decide_eq_true_eq] at test
 have eq : t.mem=(linked g n s).mem:=rfl
 exact ⟨_,pair.trans op,⟨⟨⟨reg.sp,reg.slot,reg.addr,reg.seen,reg.cap,reg.seq,reg.base,reg.stride,reg.rows0,reg.tag,reg.magicEq,reg.bank,reg.modu,reg.neg⟩,reg.next⟩,test,reg.index,reg.next⟩,
  mem_result (placed_result reg lim ok count) eq⟩
end A156.KG.BTip
end
section
namespace A156.KG.BTip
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
theorem tag_bound (use_ : Bool) (hk : k<51918) :
  8447336 ≤ (alignToDword (Complete.ptr use_ k)).toNat ∧
  (alignToDword (Complete.ptr use_ k)).toNat < 8990296:=by
 cases use_ <;> simp only [Complete.ptr,Root.addr,word,if_true,Bool.false_eq_true,if_false,
  alignToDword_toNat,BitVec.toNat_ofNat] <;> omega
theorem away_record (r : Inserted s t g.code g.base n x L R)
   (fit : g.base+n<g.lo.base) : Complete.Away g s t:=by
 refine ⟨?_,?_,?_,fun _ lo=>r.away (.inl lo),fun _ hi=>r.away (.inr (by omega))⟩
 · intro i j hi hj off
   exact r.same _ _ hi hj (Or.inl (fun eq=>off (by rw [eq];exact Below.reflZ _)))
 · intro i j hi hj other
   have:=g.cut
   exact r.keep hi (by omega) hj
 · intro use_ m hm _
   unfold Complete.tag MachineState.getWord32
   rw [r.away (Or.inr (tag_bound use_ hm).1)]
theorem step (h : Hash) (nd : 0<g.dep) (reg : Begin g b vs.length s) (hdr : Head g s vs.length)
  (tips : Tips g s vs) (leaf : g.terminal=true) (f : Frame g b) (key : HasReciprocal s)
  (tab : ResultRows .key s 0 412 rows) (short : vs.length<11) :
  let hit:=hitTip h (context rows) (9-g.dep) g.seqn vs.length
  ∃ t,Walk keygenImage h s t hit.1 78 219 1∧Advance g b (vs.length+1) t ∧
   Head g t (vs.length+1)∧Tips g t (vs++[hit.2])∧Held b s t∧Complete.Away g s t:=by
 rw [hit_eq]
 have ok:=hdr.fits
 have cap:=(ok.tip_tree leaf).2
 have lt : vs.length<g.cap:=by omega
 have fit:=hdr.space nd lt
 have lim:=lt_of_lt_of_le fit (g.cut.trans ok.entries)
 obtain ⟨u,req,pc,live_,priv,ans⟩:=read_query h reg hdr leaf f key tab short
 have saved:=priv.stable (inner_room f)
 have src:=hdr.move ((Same.stable g saved).parent ok)
 obtain ⟨v,calc_,ready_,bump_⟩:=prepare live_ pc src lim short f ans
 obtain ⟨t,write,new_,delta⟩:=advance ready_ lim ok bump_ (by rw [src.cap,cap])
 have action : Write g s t vs.length (project 120 (h (query g rows vs.length))) (small vs.length) 4294967295 :=
  ⟨u,saved,delta⟩
 have edit:=action.view fit
 have run:=req.trans (Walk.ordinary (calc_.trans write))
 rw [List.append_nil] at run
 refine ⟨_,run,new_,hdr.bump nd lt action,tips.append edit.1 edit.2.1,?_,
  (Complete.Away.stable _ saved).trans (away_record delta fit)⟩
 intro w high
 have:=f.lower
 exact (delta.away (.inr (by omega))).trans (priv _ (.inr (by omega)))
end A156.KG.BTip
end
section
namespace A156.KG.BTip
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
attribute [local irreducible] watch batchM context hitTip
def packet (c : Ctx) (k i n : Nat) : CoreJob Node:=do
 let v ← c.ask k i n (c.lv k i).1 (c.lv k i).2
 pure v
def suffix (h : Hash) (c : Ctx) (k i : Nat) (vs : List Node) :=
 let z:=watch h (forL (packet c k i) ((List.range 11).drop vs.length))
 (z.1,vs++z.2)
def offered (vs : List Node):=(List.range 11).map fun n=>VT.low (vs.getD n 0) n
def simple (vs : List Node):=lone vs (offered vs)
theorem expansion (h : Hash) (rows : List Node) (ok : g.Fits) (leaf : g.terminal=true)
  (vs : List Node) :
  runBatch h rows g (.tip vs)=
   let r:=suffix h (context rows) (9-g.dep) g.seqn vs
   (r.1,r.2,simple r.2):=by
 rw [runBatch,(ok.tip_tree leaf).1,batchM]
 simp only [watch_bind,watch_pure,List.append_nil]
 rfl
theorem tail_nil (done : vs.length=11) : suffix h c k i vs=([],vs):=by
 have e : (List.range 11).drop vs.length=[] :=
  List.drop_of_length_le (by rw [List.length_range,done])
 simp only [suffix,e,forL,watch_pure,List.append_nil]
theorem tail_cons (short : vs.length<11) :
  suffix h c k i vs=
   let take:=hitTip h c k i vs.length
   let rest:=suffix h c k i (vs++[take.2])
   (take.1++rest.1,rest.2):=by
 have next:=List.drop_eq_getElem_cons (l:=List.range 11) (i:=vs.length)
  (by rw [List.length_range];exact short)
 rw [List.getElem_range] at next
 unfold suffix hitTip
 rw [next,forL]
 simp only [packet,watch_bind,watch_pure,List.append_nil,List.length_append,
  List.length_singleton,List.append_assoc,List.singleton_append]
end A156.KG.BTip
end
section
namespace A156.KG.BTip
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
attribute [local irreducible] watch batchM context hitTip suffix
structure ReadyList (g : Stem) (b : Nat) (t : MachineState) (vs : List Node) : Prop where
 regs : EndFill g b t
 full : vs.length=11
 head : Head g t vs.length
 tips : Tips g t vs
def Filled (h : Hash) (g : Stem) (b : Nat) (s : MachineState)
  (out : Paid.Log × List Node) (fee : Nat) :=
 ∃ t n c d,Walk keygenImage h s t out.1 n c d∧c≤fee∧Held b s t ∧
  Complete.Away g s t∧ReadyList g b t out.2
theorem terminal
   (reg : Advance g b vs.length s)
   (hdr : Head g s vs.length) (tips : Tips g s vs) (done : vs.length=11) :
   Filled h g b s (suffix h (context rows) (9-g.dep) g.seqn vs) 2:=by
 rw [tail_nil done]
 rw [done] at reg
 obtain ⟨t,a,mem,exit⟩:=last_exit reg.toStage reg.pc reg.index reg.count
   (g.begin_le.trans hdr.fits.entries)
 have same:=(Same.stable g (StableMem.same mem)).parent hdr.fits
 exact ⟨_,_,_,_,Walk.ordinary a,by decide,fun v _ => congrFun mem v,
   Complete.Away.stable _ (StableMem.same mem),exit,done,hdr.move same,tips.change hdr same⟩
theorem loop (h : Hash) (f : Frame g b) (leaf : g.terminal=true) (nd : 0<g.dep)
   (reg : Begin g b vs.length s)
   (hdr : Head g s vs.length) (tips : Tips g s vs) (key : HasReciprocal s)
   (tab : ResultRows .key s 0 412 rows) (short : vs.length<11) :
   Filled h g b s (suffix h (context rows) (9-g.dep) g.seqn vs) (219*(11-vs.length)+2):=by
 generalize fuel : 11-vs.length=N
 induction N using Nat.strong_induction_on generalizing s vs with
 | h N ih =>
   obtain ⟨u,run,next,head',tips',keep,mem⟩:=step h nd reg hdr tips leaf f key tab short
   let hit:=hitTip h (context rows) (9-g.dep) g.seqn vs.length
   let ys:=vs++[hit.2]
   have size : ys.length=vs.length+1:=by rw [show ys=vs++[hit.2] by rfl,List.length_append];rfl
   have ready' : Advance g b ys.length u := by rw [size];exact next
   have hd : Head g u ys.length:=by rw [size];exact head'
   have more : Filled h g b u (suffix h (context rows) (9-g.dep) g.seqn ys)
       (219*(11-ys.length)+2):=by
     rcases lt_or_eq_of_le (show ys.length≤11 by omega) with small_ | done
     · have pc:=ready'.pc
       rw [if_pos small_] at pc
       exact ih _ (by omega) ⟨ready'.toStage,pc⟩ hd tips' (mem.literal key) (mem.table tab) small_ rfl
     · rw [show 219*(11-ys.length)+2=2 by omega]
       exact terminal ready' hd tips' done
   obtain ⟨t,_,_,_,back,bound,high,extra,final⟩:=more
   rw [tail_cons short]
   exact ⟨_,_,_,_,run.trans back,by omega,keep.trans high,mem.trans extra,final⟩
end A156.KG.BTip
end
section
namespace A156.KG.BTip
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
attribute [local irreducible] watch batchM context hitTip suffix runBatch
theorem first_phase (h : Hash) (nd : 0<g.dep) (leaf : g.terminal=true)
   (f : Frame g b) (op : Opened g b s) (hdr : Head g s vs.length)
   (tips : Tips g s vs) (key : HasReciprocal s) (tab : ResultRows .key s 0 412 rows) :
   Filled h g b s (suffix h (context rows) (9-g.dep) g.seqn vs) 3315:=by
 obtain ⟨u,p,mem,ready_⟩:=gate op leaf hdr
 have room:=hdr.fits
 have lim:=hdr.count
 rw [(room.tip_tree leaf).2] at lim
 rcases lt_or_eq_of_le lim with lt | eq
 · obtain ⟨prep,same,reg⟩:=start ready_ lt ((congrFun mem _).trans key)
   have flat:=StableMem.same (same.trans mem)
   have own:=(Same.stable g flat).parent room
   obtain ⟨_,_,_,_,run,cost,held,keep,list⟩:=loop h f leaf nd reg (hdr.move own) (tips.change hdr own)
     ((congrFun (same.trans mem) _).trans key) (flat.table tab) lt
   exact ⟨_,_,_,_,(Walk.ordinary (p.trans prep)).trans run,by omega,
     fun v a=>(held v a).trans (congrFun (same.trans mem) v),
     (Complete.Away.stable _ flat).trans keep,list⟩
 · have head:=hdr.move ((Same.stable g (StableMem.same mem)).parent room)
   rw [eq] at head ready_
   obtain ⟨v,run,same,reg⟩:=short_exit ready_ head
   have flat:=StableMem.same (same.trans mem)
   have own:=(Same.stable g flat).parent room
   rw [tail_nil eq]
   exact ⟨_,_,_,_,Walk.ordinary (p.trans run),by decide,fun v _ => congrFun (same.trans mem) v,
     Complete.Away.stable _ flat,reg,eq,hdr.move own,tips.change hdr own⟩
def Scans := ∀ (g : Stem) (b : Nat) (s : MachineState) (xs : List Node),
 0<g.dep→ g.terminal=true→ Frame g b→ ReadyList g b s xs→
 ∃ t n c,Steps keygenImage s n c t∧c≤36000∧t.pc=word 9472∧t.getReg .x2=word b ∧
  Held b s t∧Complete.Away g s t∧Built g t (.tip xs) xs (simple xs)
theorem shorten {xs : List Node} (prev : vs <+: xs)
    (built : Built g t (.tip xs) raw X) : Built g t (.tip vs) raw X:=by
  have len : vs.length≤xs.length:=prev.length_le
  have stores : Child.stores t g.base xs:=built.keep
  have small : xs.length≤g.cap:=built.old
  refine ⟨built.ok,built.deep,?_,len.trans small,built.offset,built.f,built.c,built.discovery,built.usable⟩
  intro j x eq
  change vs[j]?=some x at eq
  obtain ⟨tail,rfl⟩:=prev
  apply stores
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp eq).1]
  exact eq
theorem tip_of_scan (scan : Scans) : TipWork:=by
 intro h rows g b s vs nd leaf f op hdr tips key tab
 obtain ⟨u,_,_,_,first,cost,held,keep,ready_⟩:=first_phase h nd leaf f op hdr tips key tab
 obtain ⟨_,_,_,last,lim,pc,sp,stack,fine,res⟩:=scan g b u _ nd leaf f ready_
 have prev : vs <+: (suffix h (context rows) (9-g.dep) g.seqn vs).2:=by
  unfold suffix;exact List.prefix_append _ _
 have all:=first.trans (Walk.ordinary last)
 rw [List.append_nil] at all
 rw [expansion _ _ hdr.fits leaf]
 refine ⟨_,_,_,_,all,?_,pc,sp,held.trans stack,keep.trans fine,shorten prev res⟩
 rw [(hdr.fits.tip_tree leaf).1,fee,tipFee]
 omega
end A156.KG.BTip
end
section
namespace A156.KG.BTip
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
variable {goal rem_ : Nat} {xs : List Node}
def solo (goal : Nat) (x : Node) : Nat→ List Node→ Bool
 | _,[]=>true
 | i,y::ys=>if i=goal then solo goal x (i+1) ys
    else if y=x then false else solo goal x (i+1) ys
theorem no_later (lt : goal < i) :
   solo goal x i xs=decide (xs.count x=0):=by
 induction xs generalizing i with
 | nil=>simp [solo]
 | cons y ys ih =>
   rw [solo,if_neg (by omega : i≠goal),ih (by omega)]
   by_cases same : y=x
   · subst y
     simp
   · rw [if_neg same,List.count_cons_of_ne same]
theorem unique_index (hit : xs[j]?=some x) :
   solo (idx+j) x idx xs=decide (xs.count x=1):=by
 induction xs generalizing idx j with
 | nil=>simp at hit
 | cons y ys ih =>
   cases j with
   | zero =>
     simp only [List.getElem?_cons_zero,Option.some.injEq] at hit
     subst y
     rw [Nat.add_zero,solo,if_pos rfl,no_later (by omega),List.count_cons_self]
     simp
   | succ j =>
     rw [List.getElem?_cons_succ] at hit
     rw [solo,if_neg (by omega : idx≠idx+(j+1)),show idx+(j+1)=idx+1+j by omega,ih (idx:=idx+1) hit]
     by_cases same : y=x
     · subst y
       have k : 0<ys.count x:=List.count_pos_iff.mpr (List.mem_of_getElem? hit)
       rw [if_pos rfl,List.count_cons_self,decide_eq_false (by omega : ¬ys.count x+1=1)]
     · rw [if_neg same,List.count_cons_of_ne same]
def testPC (tip : Bool) (pc : Nat):=if tip then word pc else word (pc+328)
def stepPC (tip : Bool):=testPC tip 9064
def cmpPC (tip : Bool):=testPC tip 9096
def checkPC (tip : Bool):=if tip then word 9092 else word 9416
def endPC (tip : Bool):=testPC tip 9132
def indexValue (tip : Bool) (goal idx : Nat):=if tip then word goal-word idx else 0#64-word goal
def upperReg (tip : Bool) : Reg:=if tip then .x15 else .x14
structure Compare (tip : Bool) (s : MachineState) (idx n goal : Nat) : Prop where
 fits : idx+n < 150810
 target : goal < 150810
 flag : s.getReg .x31=0#64
 count : s.getReg .x20=word (n+1)
 limit : s.getReg (upperReg tip)=word (idx+n+1)
 loc : s.getReg .x18=Finish.field (word idx) 2107064
 ix : s.getReg .x19=word (idx+1)
 mark : s.getReg .x9=indexValue tip goal idx
 candidate : s.getReg .x8=Finish.entry (word goal)
 one : tip=false→ s.getReg .x29=1#64
def preserve (rs : List Reg) (s t : MachineState) :=
 ∀ r,r∉rs→ t.getReg r=s.getReg r
structure Sweep (s t : MachineState) (n : Nat) : Prop where
 path : Steps keygenImage s n n t
 mem : t.mem=s.mem
 keep : preserve [.x9,.x18,.x19,.x20,.x21,.x22,.x31] s t
structure Test (s t : MachineState) (n : Nat) : Prop where
 path : Steps keygenImage s n n t
 mem : t.mem=s.mem
 keep : preserve [.x21,.x22] s t
theorem Sweep.trans (p : Sweep s t n) (q : Sweep t u m) : Sweep s u (n+m) :=
 ⟨p.path.trans q.path,q.mem.trans p.mem,fun _ h=>(q.keep _ h).trans (p.keep _ h)⟩
theorem Test.trans (p : Test s t n) (q : Test t u m) : Test s u (n+m) :=
 ⟨p.path.trans q.path,q.mem.trans p.mem,fun _ h=>(q.keep _ h).trans (p.keep _ h)⟩
theorem Test.sweep (q : Test s t n) : Sweep s t n:=by
 refine ⟨q.path,q.mem,?_⟩
 intro r h
 apply q.keep
 simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
 tauto
theorem Compare.move (reg : Compare tip s idx n goal) (w : Test s t m) : Compare tip t idx n goal :=
 ⟨reg.fits,reg.target,(w.keep _ (by decide)).trans reg.flag,(w.keep _ (by decide)).trans reg.count,
   (w.keep _ (by cases tip <;> decide)).trans reg.limit,(w.keep _ (by decide)).trans reg.loc,
   (w.keep _ (by decide)).trans reg.ix,(w.keep _ (by decide)).trans reg.mark,
   (w.keep _ (by decide)).trans reg.candidate,fun eq=>(w.keep _ (by decide)).trans (reg.one eq)⟩
end A156.KG.BTip
end
section
namespace A156.KG.BTip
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
variable {goal rem_ : Nat} {xs : List Node}
theorem shot {r : Result} (a : placed k) (code : run k n=some r)
    (pc : s.pc=word k) (ok : r.obligs s) (len : r.steps=n) (cost : r.cycles=n)
    (reg : regFilePreserved [.x21,.x22] r.st.regs=true) (mem : r.st.mem=[]) :
    Test s (r.toState s) n:=by
  refine ⟨(block a code pc ok).of_eq len cost,?_,?_⟩
  · funext j
    change (r.toState s).getMem j=s.getMem j
    rw [Result.toState_getMem,mem];rfl
  · intro x hx
    exact SymState.regsPreserved reg s _ x hx
theorem same_id (l : idx<150810) (r : goal<150810) :
  word goal=word idx ↔ idx=goal:=by
 rw [BitVec.toNat_eq,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
  Nat.mod_eq_of_lt (by omega : goal<2^64),Nat.mod_eq_of_lt (by omega : idx<2^64)]
 exact eq_comm
theorem compare_self (l : idx<150810) (r : goal<150810) :
   (word goal - word idx=0#64 ↔ idx=goal) ∧
   (0#64-word goal + word (idx+1)=1#64 ↔ idx=goal):=by
 constructor
 · rw [BitVec.sub_eq_iff_eq_add,BitVec.zero_add,same_id l r]
 · rw [←word_succ,←BitVec.add_assoc,←BitVec.eq_sub_iff_add_eq,BitVec.sub_self,
     ←BitVec.eq_sub_iff_add_eq]
   constructor
   · intro h
     have w:=congrArg BitVec.toNat h
     simp only [BitVec.toNat_sub,word,BitVec.toNat_ofNat,show (0#64).toNat=0 by rfl] at w
     omega
   · rintro rfl
     rfl
shrincs_block b9092:=run 9092 1
shrincs_block b9416:=run 9416 2
theorem skip_self (reg : Compare tip s idx n goal) (pc : s.pc=checkPC tip) :
   ∃ t k,Test s t k∧k≤2∧t.pc=(if idx=goal then stepPC tip else cmpPC tip):=by
 have co:=reg.fits
 have test:=compare_self (by omega : idx<150810) reg.target
 cases tip
 · have which : (b9416.res.toState s).pc =
       if s.getReg .x9+s.getReg .x19 == s.getReg .x29 then stepPC false else cmpPC false:=rfl
   refine ⟨_,_,shot (by unfold placed;decide) b9416 pc (by trivial) rfl rfl rfl rfl,by decide,?_⟩
   rw [which,reg.mark,reg.ix,reg.one rfl]
   simp only [indexValue,Bool.false_eq_true,if_false,beq_iff_eq,test.2]
 · have which : (b9092.res.toState s).pc =
       if s.getReg .x9 == 0#64 then stepPC true else cmpPC true:=rfl
   refine ⟨_,_,shot (by unfold placed;decide) b9092 pc (by trivial) rfl rfl rfl rfl,by decide,?_⟩
   rw [which,reg.mark]
   simp only [indexValue,if_true,beq_iff_eq,test.1]
end A156.KG.BTip
end
section
namespace A156.KG.BTip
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
variable {goal rem_ : Nat} {xs : List Node}
shrincs_block b9096:=run 9096 3
shrincs_block b9424:=run 9424 3
def at9096 (tip : Bool) (s : MachineState) :=
 if tip then b9096.res.toState s else b9424.res.toState s
theorem test_x (reg : Compare tip s idx n goal) (pc : s.pc=testPC tip 9096)
   (r : Rec s (word idx) x) (z : Rec s (word goal) y) :
   Test s (at9096 tip s) 3∧(at9096 tip s).pc=
     (if (splitNode x).x=(splitNode y).x then testPC tip 9108 else stepPC tip):=by
 have left : s.getReg .x18 + 0xfffffffffffffff0#64=Finish.field (word idx) 2107048:=by
   rw [reg.loc,Finish.field,BitVec.add_assoc];rfl
 have right : s.getReg .x8 + 0#64=Finish.field (word goal) 2107048:=by
   rw [reg.candidate,Finish.entry,Finish.field,BitVec.add_assoc];rfl
 have l : accessValid (s.getReg .x18 + 0xfffffffffffffff0#64) 8=true:=by
   rw [left];exact (Finish.entry_field r.valid (by decide) (by decide)).ok
 have h : accessValid (s.getReg .x8 + 0#64) 8=true:=by
   rw [right];exact (Finish.entry_field z.valid (by decide) (by decide)).ok
 have first : s.getMem (Finish.field (word idx) 2107048)=(splitNode x).x :=
   congrArg Triple.x ((Finish.stored_eq s _).trans r.read)
 have second : s.getMem (Finish.field (word goal) 2107048)=(splitNode y).x :=
   congrArg Triple.x ((Finish.stored_eq s _).trans z.read)
 have br : (at9096 tip s).pc=
     (if s.getMem (s.getReg .x18+0xfffffffffffffff0#64) != s.getMem (s.getReg .x8+0#64)
      then stepPC tip else testPC tip 9108):=by rw [BitVec.add_zero];cases tip <;> rfl
 constructor
 · cases tip
   · exact shot (by unfold placed;decide) b9424 pc ⟨h,l⟩ rfl rfl rfl rfl
   · exact shot (by unfold placed;decide) b9096 pc ⟨h,l⟩ rfl rfl rfl rfl
 · rw [br,left,right,first,second]
   simp only [bne_iff_ne,ite_not]
shrincs_block b9108:=run 9108 3
shrincs_block b9436:=run 9436 3
def at9108 (tip : Bool) (s : MachineState) :=
 if tip then b9108.res.toState s else b9436.res.toState s
theorem test_y (reg : Compare tip s idx n goal) (pc : s.pc=testPC tip 9108)
   (r : Rec s (word idx) x) (z : Rec s (word goal) y) :
   Test s (at9108 tip s) 3∧(at9108 tip s).pc=
     (if (splitNode x).y=(splitNode y).y then testPC tip 9120 else stepPC tip):=by
 have left : s.getReg .x18 + 0xfffffffffffffff8#64=Finish.field (word idx) 2107056:=by
   rw [reg.loc,Finish.field,BitVec.add_assoc];rfl
 have right : s.getReg .x8 + 8#64=Finish.field (word goal) 2107056:=by
   rw [reg.candidate,Finish.entry,Finish.field,BitVec.add_assoc];rfl
 have l : accessValid (s.getReg .x18 + 0xfffffffffffffff8#64) 8=true:=by
   rw [left];exact (Finish.entry_field r.valid (by decide) (by decide)).ok
 have h : accessValid (s.getReg .x8 + 8#64) 8=true:=by
   rw [right];exact (Finish.entry_field z.valid (by decide) (by decide)).ok
 have first : s.getMem (Finish.field (word idx) 2107056)=(splitNode x).y :=
   congrArg Triple.y ((Finish.stored_eq s _).trans r.read)
 have second : s.getMem (Finish.field (word goal) 2107056)=(splitNode y).y :=
   congrArg Triple.y ((Finish.stored_eq s _).trans z.read)
 have br : (at9108 tip s).pc=
     (if s.getMem (s.getReg .x18+0xfffffffffffffff8#64) != s.getMem (s.getReg .x8+8#64)
      then stepPC tip else testPC tip 9120):=by cases tip <;> rfl
 constructor
 · cases tip
   · exact shot (by unfold placed;decide) b9436 pc ⟨h,l⟩ rfl rfl rfl rfl
   · exact shot (by unfold placed;decide) b9108 pc ⟨h,l⟩ rfl rfl rfl rfl
 · rw [br,left,right,first,second]
   simp only [bne_iff_ne,ite_not]
shrincs_block b9120:=run 9120 3
shrincs_block b9448:=run 9448 3
def at9120 (tip : Bool) (s : MachineState) :=
 if tip then b9120.res.toState s else b9448.res.toState s
theorem test_z (reg : Compare tip s idx n goal) (pc : s.pc=testPC tip 9120)
   (r : Rec s (word idx) x) (z : Rec s (word goal) y) :
   Test s (at9120 tip s) 3∧(at9120 tip s).pc=
     (if (splitNode x).z=(splitNode y).z then testPC tip 9132 else stepPC tip):=by
 have left : s.getReg .x18 + 0#64=Finish.field (word idx) 2107064:=by
   rw [reg.loc,Finish.field,BitVec.add_assoc];rfl
 have right : s.getReg .x8 + 16#64=Finish.field (word goal) 2107064:=by
   rw [reg.candidate,Finish.entry,Finish.field,BitVec.add_assoc];rfl
 have l : accessValid (s.getReg .x18 + 0#64) 8=true:=by
   rw [left];exact (Finish.entry_field r.valid (by decide) (by decide)).ok
 have h : accessValid (s.getReg .x8 + 16#64) 8=true:=by
   rw [right];exact (Finish.entry_field z.valid (by decide) (by decide)).ok
 have first : s.getMem (Finish.field (word idx) 2107064)=(splitNode x).z :=
   congrArg Triple.z ((Finish.stored_eq s _).trans r.read)
 have second : s.getMem (Finish.field (word goal) 2107064)=(splitNode y).z :=
   congrArg Triple.z ((Finish.stored_eq s _).trans z.read)
 have br : (at9120 tip s).pc=
     (if s.getMem (s.getReg .x18+0#64) != s.getMem (s.getReg .x8+16#64)
      then stepPC tip else testPC tip 9132):=by rw [BitVec.add_zero];cases tip <;> rfl
 constructor
 · cases tip
   · exact shot (by unfold placed;decide) b9448 pc ⟨h,l⟩ rfl rfl rfl rfl
   · exact shot (by unfold placed;decide) b9120 pc ⟨h,l⟩ rfl rfl rfl rfl
 · rw [br,left,right,first,second]
   simp only [bne_iff_ne,ite_not]
end A156.KG.BTip
end
section
namespace A156.KG.BTip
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
variable {goal rem_ : Nat} {xs : List Node}
theorem compare_words (r : Compare tip s idx n goal) (pc : s.pc=cmpPC tip)
   (read : Rec s (word idx) x) (z : Rec s (word goal) y) :
   ∃ t k,Test s t k∧k≤9∧t.pc=(if x=y then endPC tip else stepPC tip):=by
 simp only [Child.words3]
 obtain ⟨u1,pc1⟩:=test_x r pc read z
 by_cases ex : (splitNode x).x=(splitNode y).x
 · rw [if_pos ex] at pc1
   obtain ⟨u2,pc2⟩:=test_y (r.move u1) pc1 (recSame read u1.mem) (recSame z u1.mem)
   by_cases ey : (splitNode x).y=(splitNode y).y
   · rw [if_pos ey] at pc2
     have keep:=u1.trans u2
     obtain ⟨u3,pc3⟩:=test_z (r.move keep) pc2 (recSame read keep.mem) (recSame z keep.mem)
     exact ⟨_,_,keep.trans u3,by decide,by simpa only [ex,ey,true_and,endPC] using pc3⟩
   · rw [if_neg ey] at pc2
     exact ⟨_,_,u1.trans u2,by decide,by rw [if_neg (fun h=>ey h.2.1)]; exact pc2⟩
 · rw [if_neg ex] at pc1
   exact ⟨_,_,u1,by decide,by rw [if_neg (fun h=>ex h.1)];exact pc1⟩
theorem test_one (reg : Compare tip s idx n goal) (pc : s.pc=checkPC tip)
   (read : Rec s (word idx) x) (z : Rec s (word goal) y) :
   ∃ t k,Test s t k∧k≤11∧t.pc=(if idx=goal then stepPC tip
     else if x=y then endPC tip else stepPC tip):=by
 obtain ⟨u,_,start,cost,next⟩:=skip_self reg pc
 by_cases self : idx=goal
 · rw [if_pos self] at next ⊢
   exact ⟨_,_,start,by omega,next⟩
 · rw [if_neg self] at next ⊢
   obtain ⟨_,_,fin,time,out⟩:=compare_words (reg.move start) next
     (recSame read start.mem) (recSame z start.mem)
   exact ⟨_,_,start.trans fin,by omega,out⟩
theorem stride_mark (idx goal : Nat) :
  word goal-word idx+0xffffffffffffffff#64=word goal-word (idx+1):=by
 rw [BitVec.eq_sub_iff_add_eq,BitVec.add_assoc,BitVec.add_comm 0xffffffffffffffff#64,
  word_pred,BitVec.sub_add_cancel]
shrincs_block b9064:=run 9064 7
shrincs_block b9392:=run 9392 6
def motion (tip : Bool) (s : MachineState) :=
 if tip then b9064.res.toState s else b9392.res.toState s
def shiftCost (tip : Bool):=if tip then 7 else 6
theorem shifted {r : Result} (a : placed k) (code : run k n=some r)
    (pc : s.pc=word k) (ok : r.obligs s) (len : r.steps=n) (cost : r.cycles=n)
    (reg : regFilePreserved [.x9,.x18,.x19,.x20,.x21,.x22,.x31] r.st.regs=true)
    (mem : r.st.mem=[]) :
    Sweep s (r.toState s) n:=by
  refine ⟨(block a code pc ok).of_eq len cost,?_,?_⟩
  · funext j
    change (r.toState s).getMem j=s.getMem j
    rw [Result.toState_getMem,mem];rfl
  · exact fun x hx=>SymState.regsPreserved reg s _ x hx
theorem drive (reg : Compare tip s idx n goal) (pc : s.pc=stepPC tip) :
   Sweep s (motion tip s) (shiftCost tip)∧shiftCost tip≤7 ∧
   (motion tip s).getReg .x20=word n ∧
   (motion tip s).getReg .x31=(if n=0 then 1#64 else 0#64) ∧
   (motion tip s).pc=(if n=0 then endPC tip else checkPC tip):=by
 have co:=reg.fits
 have cnt : (motion tip s).getReg .x20 =
     (BinOp.w .add).eval (s.getReg .x20) 0xffffffffffffffff#64:=by cases tip <;> rfl
 rw [reg.count,Child.dec32 (by omega)] at cnt
 have flag : (motion tip s).getReg .x31 =
     (BinOp.sltu.eval (s.getReg .x19) (s.getReg (upperReg tip)) ^^^ 1#64):=by
   cases tip <;> rfl
 rw [reg.ix,reg.limit,Child.flag_next co] at flag
 have test : (motion tip s).pc =
     if (motion tip s).getReg .x20 == 0#64 then endPC tip else checkPC tip:=by
   cases tip <;> rfl
 refine ⟨?_,by cases tip <;> decide,cnt,flag,?_⟩
 · cases tip
   · exact shifted (by unfold placed;decide) b9392 pc (by trivial) rfl rfl rfl rfl
   · exact shifted (by unfold placed;decide) b9064 pc (by trivial) rfl rfl rfl rfl
 · rw [test,cnt]
   simp only [beq_iff_eq,Child.small_zero (show n<150810 by omega)]
end A156.KG.BTip
end
section
namespace A156.KG.BTip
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
variable {goal rem_ : Nat} {xs : List Node}
theorem another (reg : Compare tip s idx (n+1) goal) (pc : s.pc=stepPC tip) :
   Sweep s (motion tip s) (shiftCost tip)∧shiftCost tip≤7 ∧
   (motion tip s).pc=checkPC tip∧Compare tip (motion tip s) (idx+1) n goal:=by
 obtain ⟨run,cost,cnt,flag,where_⟩:=drive reg pc
 have h:=reg.fits
 have ptr : (motion tip s).getReg .x18=s.getReg .x18 + 32#64:=by cases tip <;> rfl
 have num : (motion tip s).getReg .x19=s.getReg .x19 + 1#64:=by cases tip <;> rfl
 rw [if_neg (Nat.succ_ne_zero _)] at flag where_
 refine ⟨run,cost,where_,⟨by omega,reg.target,flag,cnt,?_,?_,?_,?_,
   (run.keep _ (by decide)).trans reg.candidate,fun q=>(run.keep _ (by decide)).trans (reg.one q)⟩⟩
 · rw [run.keep _ (by cases tip <;> decide),reg.limit,show idx+1+n=idx+(n+1) by omega]
 · rw [ptr,reg.loc,Child.field_advance (by omega)]
 · rw [num,reg.ix,word_succ]
 · cases tip
   · exact reg.mark
   · change s.getReg .x9 + 0xffffffffffffffff#64=_
     rw [reg.mark];exact stride_mark _ _
theorem sweep (reg : Compare tip s idx xs.length goal) (pc : s.pc=checkPC tip)
   (input : Child.stores s idx (x::xs)) (candidate : Rec s (word goal) y) :
   ∃ t n,Sweep s t n∧n≤18*(xs.length+1)∧t.pc=endPC tip ∧
     t.getReg .x31=(if solo goal y idx (x::xs) then 1#64 else 0#64):=by
 induction xs generalizing s idx x with
 | nil =>
   obtain ⟨u,i,test,cost,out⟩:=test_one reg pc input.head candidate
   have ready_:=reg.move test
   have h : solo goal y idx [x]=true∨solo goal y idx [x]=false:=by cases solo goal y idx [x] <;> simp
   rcases h with h | h
   · have go : u.pc=stepPC tip:=by
       rw [solo,solo] at h
       split at out <;> simp_all only [if_true,if_false]
       split at out <;> simp_all only [if_true,if_false,Bool.false_eq_true]
     obtain ⟨move,time,_,flag,location⟩:=drive ready_ go
     exact ⟨_,_,test.sweep.trans move,by rw [List.length_nil];omega,location,by rw [h];exact flag⟩
   · have stop : u.pc=endPC tip:=by
       rw [solo,solo] at h
       split at out <;> simp_all only [if_true,if_false,Bool.true_eq_false]
       split at out <;> simp_all only [if_true,if_false,Bool.true_eq_false]
     exact ⟨_,_,test.sweep,by rw [List.length_nil];omega,stop,by rw [h];exact ready_.flag⟩
 | cons z zs ih =>
   obtain ⟨u,i,test,cost,out⟩:=test_one reg pc input.head candidate
   have ready_:=reg.move test
   rw [solo,List.length_cons]
   by_cases dupe : idx≠goal∧x=y
   · rw [if_neg dupe.1,if_pos dupe.2] at out ⊢
     exact ⟨_,_,test.sweep,by omega,out,ready_.flag⟩
   · have go : u.pc=stepPC tip:=by
       by_cases is : idx=goal
       · rw [if_pos is] at out;exact out
       · rw [if_neg is,if_neg (fun e=>dupe ⟨is,e⟩)] at out;exact out
     obtain ⟨drive,time,next,forward⟩:=another ready_ go
     have together:=test.sweep.trans drive
     obtain ⟨t,j,tail,price,exit,answer⟩ :=
       ih forward next (input.tail.same together.mem) (recSame candidate together.mem)
     refine ⟨_,_,together.trans tail,by omega,exit,?_⟩
     by_cases is : idx=goal
     · rw [if_pos is];exact answer
     · rw [if_neg is,if_neg (fun e=>dupe ⟨is,e⟩)];exact answer
end A156.KG.BTip
end
section
namespace A156.KG.BTip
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
variable {goal rem_ : Nat} {xs : List Node}
theorem single (reg : Compare tip s idx n (idx+j)) (pc : s.pc=checkPC tip)
  (data : Child.stores s idx xs) (hit : xs[j]?=some x) (len : xs.length=n+1) :
  ∃ t k,Sweep s t k∧k≤18*xs.length∧t.pc=endPC tip ∧
   t.getReg .x31=(if xs.count x=1 then 1#64 else 0#64):=by
 cases xs with
 | nil=>simp at hit
 | cons y ys =>
  have size : ys.length=n:=by simpa using len
  subst n
  obtain ⟨t,k,path,fee,finish,ret⟩:=sweep reg pc data (data _ _ hit)
  simp only [unique_index hit,decide_eq_true_eq] at ret
  exact ⟨t,k,path,fee,finish,ret⟩
theorem single_tip (reg : Compare true s idx 10 (idx+j)) (pc : s.pc=word 9092)
  (data : Child.stores s idx xs) (hit : xs[j]?=some x) (len : xs.length=11) :
  ∃ t k,Sweep s t k∧k≤270∧t.pc=word 9132 ∧
   t.getReg .x31=(if xs.count x=1 then 1#64 else 0#64):=by
 obtain ⟨t,k,run,lim,loc,value⟩:=single reg pc data hit len
 exact ⟨_,_,run,by omega,loc,value⟩
theorem single_join (reg : Compare false s idx n (idx+j)) (pc : s.pc=word 9416)
  (data : Child.stores s idx xs) (hit : xs[j]?=some x) (len : xs.length=n+1) :
  ∃ t k,Sweep s t k∧k≤18*xs.length∧t.pc=word 9460 ∧
   t.getReg .x31=(if xs.count x=1 then 1#64 else 0#64) :=
 single reg pc data hit len
end A156.KG.BTip
end
section
namespace A156.KG.BTip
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
variable {goal rem_ : Nat} {xs : List Node}
variable {use' : Bool} {pc : Nat}
def baseOf (kind : Bool):=if kind then 8447336 else 8718816
theorem ptrEq (kind : Bool) (i : Nat) : Complete.ptr kind i=word (baseOf kind+4*i):=by
 cases kind <;> rfl
theorem ptrNum (kind : Bool) (lt : k<51918) :
  (Complete.ptr kind k).toNat=baseOf kind+4*k:=by
 rw [ptrEq,word,BitVec.toNat_ofNat]
 apply Nat.mod_eq_of_lt
 unfold baseOf; split <;> omega
theorem ptrAlign (kind : Bool) (lt : k<51918) :
  (Complete.ptr kind k).toNat%4=0:=by
 rw [ptrNum _ lt];unfold baseOf;split <;> omega
theorem ptrValid (kind : Bool) (lt : k<51918) :
  accessValid (Complete.ptr kind k) 4=true:=by
 simp only [accessValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq,ptrNum _ lt]
 change baseOf kind+4*k+4≤16777216∧_
 unfold baseOf; split <;> omega
theorem ptrApart (a : i<51918) (b : j<51918) (off : use_≠use' ∨ i≠j) :
  Complete.ptr use_ i≠Complete.ptr use' j := by
 intro eq
 have e:=congrArg BitVec.toNat eq
 rw [ptrNum _ a,ptrNum _ b] at e
 cases use_ <;> cases use' <;> simp [baseOf] at e off <;> omega
theorem channel_index (kind : Bool) (i j : Nat) (fit : i+j<51918) :
  (((word i+word j) <<< (32:Nat)) >>> (30:Nat)) + word (baseOf kind)=Complete.ptr kind (i+j):=by
 have val : word i+word j=word (i+j):=by unfold word;rw [BitVec.ofNat_add]
 have shift : (word (i+j) <<< (32:Nat)) >>> (30:Nat)=word (4*(i+j)):=by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftRight_eq_div_pow,
   Nat.shiftLeft_eq,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
   Nat.mod_eq_of_lt (by omega : i+j<2^64),Nat.mod_eq_of_lt (by omega : (i+j)*2^32<2^64)]
  omega
 rw [val,shift,BitVec.add_comm,ptrEq,word,word,word,BitVec.ofNat_add]
def putTag (s : MachineState) (use_ : Bool) (k i pc : Nat) :=
 put32 s (Complete.ptr use_ k) (small i) pc
theorem tag_here (h : k<51918) :
  Complete.tag (putTag s use_ k i pc) use_ k=small i :=
 (read32 (ptrAlign use_ h) (ptrAlign use_ h)).trans (if_pos rfl)
theorem tag_there (a : k<51918) (b : j<51918) (off : use'≠use_∨j≠k) :
  Complete.tag (putTag s use_ k i pc) use' j=Complete.tag s use' j :=
 (read32 (ptrAlign use_ a) (ptrAlign use' b)).trans (if_neg (ptrApart b a off))
theorem tag_clear (h : k<51918) (away : v.toNat<8447336∨8990296≤v.toNat) :
  (putTag s use_ k i pc).getMem v=s.getMem v:=by
 apply away32
 intro e
 have:=tag_bound use_ h
 rw [e] at away
 omega
theorem tag_cursor (h : k<51918) (lo : j<512) (hi : n<11) :
  cursorField (putTag s use_ k i pc) j n=cursorField s j n:=by
 unfold cursorField MachineState.getWord32
 rw [tag_clear h (Or.inl (cursor_bounds lo hi).2)]
end A156.KG.BTip
end
section
namespace A156.KG.BTip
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
variable {goal rem_ : Nat} {xs : List Node}
variable {use' : Bool} {pc : Nat}
structure Area (g : Stem) (b : Nat) (s t : MachineState) : Prop where
 held : Held b s t
 far : Complete.Away g s t
 all : ∀ i j,i<150810→ j<32→ t.getMem (atRec i j)=s.getMem (atRec i j)
 slot : ∀ j,j<11→ j≠9→ j≠10→ cursorField t g.code j=cursorField s g.code j
theorem Area.same (e : t.mem=s.mem) : Area g b s t :=
 ⟨fun v _=>congrFun e v,Complete.Away.stable _ (StableMem.same e),fun _ _ _ _=>congrFun e _,
  fun _ _ _ _=>by simp only [cursorField,MachineState.getWord32,MachineState.getMem,e]⟩
theorem Area.trans (p : Area g b s t) (q : Area g b t u) : Area g b s u :=
 ⟨p.held.trans q.held,p.far.trans q.far,fun _ _ h j=>(q.all _ _ h j).trans (p.all _ _ h j),
  fun _ h l r=>(q.slot _ h l r).trans (p.slot _ h l r)⟩
theorem Area.record (p : Area g b s t) (hi : i<150810) (r : Rec s (word i) x) :
  Rec t (word i) x :=
 immutable_value hi r (fun _ h=>p.all _ _ hi (by omega))
theorem Area.stored (p : Area g b s t) (lim : idx+xs.length≤150810) (r : Child.stores s idx xs) :
  Child.stores t idx xs:=by
 intro j y get
 have:=(List.getElem?_eq_some_iff.mp get).1
 exact p.record (by omega) (r _ _ get)
theorem area_tag (ok : g.Fits) (nd : 0<g.dep) (f : Frame g b) (lt : j<g.cap) :
   Area g b s (putTag s use_ (g.off+j) i pc):=by
 have:=(rank_room ok nd).2
 have:=(rank_room ok nd).1
 have:=rank_cut g
 have:=f.lower
 have h : g.off+j<51918:=by omega
 refine ⟨fun _ high => tag_clear h (.inr (by omega)),⟨fun _ _ hi hj _ => tag_cursor h hi hj,
   fun _ _ hi hj _=>tag_clear h (.inl (lt_trans (rec_bound hi hj).2 (by decide))),
   ?_,fun _ low=>tag_clear h (.inl (by omega)),fun _ high=>tag_clear h (.inr (by omega))⟩,
   fun _ _ hi hj=>tag_clear h (.inl (lt_trans (rec_bound hi hj).2 (by decide))),
   fun _ hj _ _=>tag_cursor h ok.lt hj⟩
 intro kind k hk apart
 exact tag_there h hk (.inr (by omega))
def setCount (s : MachineState) (g : Stem) (col n pc : Nat) :=
 put32 s (cellAt .key g.code col) (small n) pc
variable {col : Nat}
theorem count_here (ok : g.Fits) (hc : col<11) :
  cursorField (setCount s g col n pc) g.code col=small n :=
 (read32 (cursorAligned ok.lt hc) (cursorAligned ok.lt hc)).trans (if_pos rfl)
theorem count_there (ok : g.Fits) (hc : col<11) (hi : i<512) (hj : j<11)
  (ne : i≠g.code∨j≠col) :
  cursorField (setCount s g col n pc) i j=cursorField s i j :=
 (read32 (cursorAligned ok.lt hc) (cursorAligned hi hj)).trans (if_neg (cursor_apart hi hj ok.lt hc ne))
theorem count_clear (ok : g.Fits) (hc : col<11)
  (away : v.toNat<8424808∨8447336≤v.toNat) :
  (setCount s g col n pc).getMem v=s.getMem v:=by
 apply away32
 intro e
 have:=cursor_bounds ok.lt hc
 rw [e] at away
 omega
theorem count_array (ok : g.Fits) (hc : col<11) (hk : k<51918) :
  Complete.tag (setCount s g col n pc) use_ k=Complete.tag s use_ k:=by
 unfold Complete.tag MachineState.getWord32
 rw [count_clear ok hc (.inr (tag_bound use_ hk).1)]
theorem area_count (ok : g.Fits) (f : Frame g b) (flag : col=9∨col=10) :
   Area g b s (setCount s g col n pc):=by
 have:=f.lower
 have hc : col<11:=by omega
 refine ⟨fun _ high => count_clear ok hc (.inr (by omega)),⟨?_,
   fun _ _ hi hj _=>count_clear ok hc (.inl (rec_bound hi hj).2),
   fun _ _ hk _=>count_array ok hc hk,
   fun _ low=>count_clear ok hc (.inl (by omega)),fun _ high=>count_clear ok hc (.inr (by omega))⟩,
   fun _ _ hi hj=>count_clear ok hc (.inl (rec_bound hi hj).2),
   fun _ hj a b=>count_there ok hc ok.lt hj (.inr (by omega))⟩
 intro k j hk hj free
 exact count_there ok hc hk hj (.inl (fun e=>free (by rw [e];exact Below.reflZ _)))
end A156.KG.BTip
end
section
namespace A156.KG.BTip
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
variable {goal rem_ : Nat} {xs : List Node}
variable {pc col : Nat} {kind : Bool}
theorem line_nil (g : Stem) (s : MachineState) (kind : Bool) :
  Line g s kind []:=⟨Nat.zero_le _,by simp⟩
theorem line_move (ok : g.Fits) (r : Line g s use_ xs) (p : Area g b s t)
  (same : ∀ j,j<xs.length→ Complete.tag t use_ (g.off+j)=Complete.tag s use_ (g.off+j)) :
  Line g t use_ xs:=by
 refine ⟨r.cap,?_⟩
 intro j y hit
 obtain ⟨i,own,ref,val⟩:=r.data _ _ hit
 have lt:=(List.getElem?_eq_some_iff.mp hit).1
 exact ⟨i,own,(same j lt).trans ref,p.record (fits_id ok own) val⟩
theorem line_count (ok : g.Fits) (nd : 0<g.dep) (f : Frame g b) (r : Line g s use_ xs)
  (hc : col=9∨col=10) :
  Line g (setCount s g col n pc) use_ xs:=by
 have:=(rank_room ok nd).2
 have:=r.cap
 exact line_move ok r (area_count ok f hc)
  (fun _ hj=>count_array ok (by omega) (by omega))
theorem line_other (ok : g.Fits) (nd : 0<g.dep) (f : Frame g b) (r : Line g s use_ xs)
  (away : use_≠kind∨xs.length≤k) (lt : k<g.cap) :
  Line g (putTag s kind (g.off+k) i pc) use_ xs:=by
 have:=(rank_room ok nd).2
 have:=r.cap
 apply line_move ok r (area_tag ok nd f lt)
 intro j hj
 exact tag_there (by omega) (by omega) (away.imp_right (fun _=>by omega))
theorem line_push (ok : g.Fits) (nd : 0<g.dep) (f : Frame g b) (r : Line g s use_ xs)
   (eq : k=xs.length) (lt : k<g.cap) (own : rowOf g i) (val : Rec s (word i) x) :
   Line g (putTag s use_ (g.off+k) i pc) use_ (xs++[x]):=by
 have:=(rank_room ok nd).2
 subst k
 have keep:=line_other (kind:=use_) (i:=i) (pc:=pc) ok nd f r (.inr le_rfl) lt
 refine ⟨by rw [List.length_append,List.length_singleton];omega,?_⟩
 intro j y hit
 by_cases before : j<xs.length
 · rw [List.getElem?_append_left before] at hit
   exact keep.data j y hit
 have hj:=(List.getElem?_eq_some_iff.mp hit).1
 rw [List.length_append,List.length_singleton] at hj
 have same : j=xs.length:=by omega
 subst j
 rw [List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] at hit
 subst y
 exact ⟨i,own,tag_here (by omega),(area_tag ok nd f lt).record (fits_id ok own) val⟩
end A156.KG.BTip
end
section
namespace A156.KG.BTip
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
variable {goal rem_ : Nat} {xs : List Node}
structure Stations (g : Stem) (b : Nat) (s : MachineState) : Prop where
 sp : s.getReg .x2=word b
 first : s.getReg .x6=word (g.base+1)
 bank : s.getReg .x7=word 2107048
 total : s.getReg .x10=word 11
 stop : s.getReg .x11=word (g.base+11)
 fptr : s.getReg .x13=cellAt .key g.code 9
 offset : s.getReg .x14=word g.off
 high : s.getReg .x15=word (g.base+11)
 cptr : s.getReg .x16=cellAt .key g.code 10
 field : s.getReg .x28=Finish.field (word g.base) 2107064
 disc : s.getReg .x29=word 8718816
 chosen : s.getReg .x30=word 8447336
structure DrawRegs (g : Stem) (b j k : Nat) (s : MachineState) : Prop extends Stations g b s where
 next : s.getReg .x5=word k
 index : s.getReg .x12=word j
 row : s.getReg .x17=word (g.base+j)
shrincs_block b8892:=run 8892 6
shrincs_block b8920:=run 8920 6
shrincs_block b8948:=run 8948 11
theorem prepare_draw (nd : 0<g.dep) (r : ReadyList g b s xs) :
   ∃ t,Steps keygenImage s 25 28 t∧t.mem=s.mem∧t.pc=word 9008∧DrawRegs g b 0 0 t:=by
 have ok:=r.head.fits
 have room:=r.head.room
 have len:=r.full
 have hi:=g.cut.trans ok.entries
 have off:=(rank_room ok nd).2
 have reg:=r.regs
 let a:=b8892.res.toState s
 have p:=block (by unfold placed;decide) b8892 reg.pc (by trivial)
 have loc : a.getReg .x6=Child.ptr g.code:=by
   change mul44 (s.getReg .x21)+cursorBase .key=_
   rw [reg.slot,mul44_eq,BitVec.add_comm];rfl
 have q:=readB (s:=a) (k:=g.code) (n:=g.off) (j:=6) (m:=8916) (rd:=.x14) (rs:=.x6)
   (by unfold placed;decide) rfl rfl loc ok.lt (by decide) r.head.off (by omega)
 let u:=Fill.see a 8916 .x14 g.off
 let v:=b8920.res.toState u
 have w:=block (s:=u) (by unfold placed;decide) b8920 rfl (by trivial)
 have count:=readB (s:=v) (k:=g.code) (n:=0) (j:=9) (m:=8944) (rd:=.x5) (rs:=.x6)
   (by unfold placed;decide) rfl rfl loc ok.lt (by decide) r.head.f (by decide)
 let y:=Fill.see v 8944 .x5 0
 let t:=b8948.res.toState y
 have z' := block (s:=y) (by unfold placed;decide) b8948 rfl (by trivial)
 have base : y.getReg .x17=word g.base:=by
   change Child.zext (s.getReg .x5)=_
   rw [reg.base,Child.zext_word (by omega)]
 refine ⟨t,(((p.trans q).trans w).trans count).trans z',rfl,rfl,
   ⟨⟨reg.sp,?_,rfl,reg.count,reg.last,?_,rfl,?_,?_,?_,rfl,rfl⟩,rfl,rfl,base⟩⟩
 · change y.getReg .x17+1#64=_
   rw [base,word,word,BitVec.ofNat_add]
 · rw [← Child.field,← loc];rfl
 · change Child.zext (s.getReg .x11)=_
   rw [reg.last,Child.zext_word (by omega)]
 · rw [← Child.field,← loc];rfl
 · change (((s.getReg .x5 <<< (32:Nat)) >>> (27:Nat))+word 2107064)=_
   rw [reg.base,Fill.entryShift (by rw [word,BitVec.toNat_ofNat];omega)]
   rfl
end A156.KG.BTip
end
section
namespace A156.KG.BTip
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
variable {goal rem_ : Nat} {xs : List Node}
variable {ys : List Node} {pc : Nat}
structure Channels (g : Stem) (s : MachineState) (xs ys : List Node) (k : Nat) : Prop where
 f : Line g s false xs
 c : Line g s true ys
 count : cursorField s g.code 10=small k
theorem Channels.same (cs : Channels g s xs ys k) (ok : g.Fits) (nd : 0<g.dep)
  (same : t.mem=s.mem) : Channels g t xs ys k:=by
 refine ⟨cs.f.transfer (View.same _ same) ok nd,cs.c.transfer (View.same _ same) ok nd,?_⟩
 simpa only [cursorField,MachineState.getWord32,MachineState.getMem,same] using cs.count
theorem Channels.addF (cs : Channels g s xs ys k) (ok : g.Fits)
  (nd : 0<g.dep) (fr : Frame g b) (eq : j=xs.length) (lt : j<g.cap)
  (own : rowOf g i) (val : Rec s (word i) x) :
  Channels g (putTag s false (g.off+j) i pc) (xs++[x]) ys k:=by
 have:=(rank_room ok nd).2
 exact ⟨line_push ok nd fr cs.f eq lt own val,
  line_other ok nd fr cs.c (.inl (by decide)) lt,
  (tag_cursor (by omega) ok.lt (by decide)).trans cs.count⟩
theorem Channels.setC (cs : Channels g s xs ys k) (ok : g.Fits) (nd : 0<g.dep)
  (fr : Frame g b) : Channels g (setCount s g 10 n pc) xs ys n :=
 ⟨line_count ok nd fr cs.f (.inr rfl),line_count ok nd fr cs.c (.inr rfl),
  count_here ok (by decide)⟩
theorem Channels.addC (cs : Channels g s xs ys k) (ok : g.Fits)
   (nd : 0<g.dep) (fr : Frame g b) (eq : j=ys.length) (lt : j<g.cap)
   (own : rowOf g i) (val : Rec s (word i) x) :
   Channels g (putTag s true (g.off+j) i pc) xs (ys++[x]) k:=by
 have:=(rank_room ok nd).2
 exact ⟨line_other ok nd fr cs.f (.inl (by decide)) lt,
   line_push ok nd fr cs.c eq lt own val,
   (tag_cursor (by omega) ok.lt (by decide)).trans cs.count⟩
theorem Channels.setF (cs : Channels g s xs ys k) (ok : g.Fits) (nd : 0<g.dep)
  (fr : Frame g b) : Channels g (setCount s g 9 n pc) xs ys k :=
 ⟨line_count ok nd fr cs.f (.inl rfl),line_count ok nd fr cs.c (.inl rfl),
  (count_there ok (by decide) ok.lt (by decide) (.inr (by decide))).trans cs.count⟩
theorem Channels.init (hd : Head g s n) : Channels g s [] [] 0 :=
 ⟨line_nil _ _ _,line_nil _ _ _,hd.c⟩
end A156.KG.BTip
end
section
namespace A156.KG.BTip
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
variable {goal rem_ : Nat} {xs : List Node}
variable {ys : List Node}
shrincs_block b9008:=run 9008 6
shrincs_block b9036:=run 9036 7
theorem mark (ok : g.Fits) (nd : 0<g.dep) (fr : Frame g b)
   (reg : DrawRegs g b j j s) (pc : s.pc=word 9008)
   (cs : Channels g s xs ys k) (eq : j=xs.length) (lt : j<11) (cap : g.cap=11)
   (val : Rec s (word (g.base+j)) x) :
   ∃ t,Steps keygenImage s 14 14 t∧Area g b s t∧DrawRegs g b j (j+1) t ∧
     Channels g t (xs++[x]) ys k∧Compare true t g.base 10 (g.base+j)∧t.pc=word 9092:=by
 have lim:=(rank_room ok nd).2
 have hi:=(ok.own nd).1
 have:=g.cut.trans ok.entries
 have bound : j<g.cap:=by omega
 have fits : g.off+j<51918:=by omega
 have home : rowOf g (g.base+j):=⟨Nat.le_add_right _ _,by omega⟩
 let u:=b9008.res.toState s
 let v:=putTag u false (g.off+j) (g.base+j) 9032
 let t:=b9036.res.toState v
 have p:=block (by unfold placed;decide) b9008 pc (by trivial)
 have slot : u.getReg .x8=Complete.ptr false (g.off+j):=by
   change s.getReg .x29+(((s.getReg .x5+s.getReg .x14) <<< (32:Nat)) >>> (30:Nat))=_
   rw [reg.disc,reg.next,reg.offset,BitVec.add_comm (word j),BitVec.add_comm]
   exact channel_index false _ _ fits
 have q:=storeB (s:=u) (k:=9032) (rs:=.x8) (rd:=.x17)
   (δ:=0#64) (v:=Complete.ptr false (g.off+j)) (x32:=small (g.base+j))
   (by unfold placed;decide) rfl rfl (by rw [BitVec.add_zero,slot]) (ptrValid false fits)
   (by change (s.getReg .x17).truncate 32=_;rw [reg.row];exact Nodes.truncate _)
 have r:=block (s:=v) (by unfold placed;decide) b9036 rfl (by trivial)
 have more : t.getReg .x5=word (j+1):=by
   change s.getReg .x5+1#64=_
   rw [reg.next,word,word,BitVec.ofNat_add]
 have best : t.getReg .x8=Finish.entry (word (g.base+j)):=by
   change s.getReg .x7+(s.getReg .x17 <<< (5:Nat))=_
   rw [reg.bank,reg.row,BitVec.add_comm]
   rfl
 have index : t.getReg .x9=indexValue true (g.base+j) g.base:=by
   change s.getReg .x12=word (g.base+j)-word g.base
   rw [reg.index,BitVec.eq_sub_iff_add_eq,BitVec.add_comm,word,word,word,BitVec.ofNat_add]
 have mid : Area g b u v:=area_tag ok nd fr bound
 have span : Area g b s t:=(Area.same (s:=s) (t:=u) rfl).trans (mid.trans (Area.same (s:=v) (t:=t) rfl))
 have keep:=(cs.same (t:=u) ok nd rfl).addF (pc:=9032) ok nd fr eq bound home (recSame val rfl)
 exact ⟨_,(p.trans q).trans r,span,
   ⟨⟨reg.sp,reg.first,reg.bank,reg.total,reg.stop,reg.fptr,
     reg.offset,reg.high,reg.cptr,reg.field,reg.disc,reg.chosen⟩,
     more,reg.index,reg.row⟩,
   keep.same ok nd rfl,⟨by omega,by omega,rfl,reg.total,reg.high,reg.field,reg.first,index,best,
     fun h=>by contradiction⟩,rfl⟩
end A156.KG.BTip
end
section
namespace A156.KG.BTip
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
variable {goal rem_ : Nat} {xs : List Node}
variable {ys : List Node}
theorem DrawRegs.sweep (reg : DrawRegs g b j k s) (w : Sweep s t n) : DrawRegs g b j k t :=
 ⟨⟨(w.keep _ (by decide)).trans reg.sp,(w.keep _ (by decide)).trans reg.first,(w.keep _ (by decide)).trans reg.bank,(w.keep _ (by decide)).trans reg.total,(w.keep _ (by decide)).trans reg.stop,(w.keep _ (by decide)).trans reg.fptr,
     (w.keep _ (by decide)).trans reg.offset,(w.keep _ (by decide)).trans reg.high,(w.keep _ (by decide)).trans reg.cptr,(w.keep _ (by decide)).trans reg.field,(w.keep _ (by decide)).trans reg.disc,(w.keep _ (by decide)).trans reg.chosen⟩,
     (w.keep _ (by decide)).trans reg.next,(w.keep _ (by decide)).trans reg.index,(w.keep _ (by decide)).trans reg.row⟩
shrincs_block b9132:=run 9132 2
theorem choose (reg : DrawRegs g b j k s) (pc : s.pc=word 9132)
   (flag : s.getReg .x31=(if n=1 then 1#64 else 0#64)) :
   ∃ t,Steps keygenImage s 2 2 t∧t.mem=s.mem∧DrawRegs g b j k t ∧
     t.pc=(if n=1 then word 9140 else word 8992):=by
 have br : (b9132.res.toState s).pc=
   (if ((s.getReg .x31 &&& 1#64)==0#64) then word 8992 else word 9140):=rfl
 refine ⟨_,block (by unfold placed;decide) b9132 pc (by trivial),rfl,
   ⟨⟨reg.sp,reg.first,reg.bank,reg.total,reg.stop,reg.fptr,
     reg.offset,reg.high,reg.cptr,reg.field,reg.disc,reg.chosen⟩,
     reg.next,reg.index,reg.row⟩,?_⟩
 rw [br,flag]
 split <;> rfl
shrincs_block b9144:=run 9144 1
shrincs_block b9152:=run 9152 4
shrincs_block b9172:=run 9172 1
theorem choose_add (ok : g.Fits) (nd : 0<g.dep) (fr : Frame g b)
  (reg : DrawRegs g b j k s) (pc : s.pc=word 9140)
  (cs : Channels g s xs ys ys.length) (lt : ys.length<g.cap)
  (own : rowOf g (g.base+j)) (val : Rec s (word (g.base+j)) x) :
  ∃ t,Steps keygenImage s 9 9 t∧Area g b s t∧DrawRegs g b j k t ∧
   Channels g t xs (ys++[x]) (ys.length+1)∧t.pc=word 8992:=by
 have lim:=(rank_room ok nd).2
 have fits : g.off+ys.length<51918:=by omega
 let a:=Fill.see s 9140 .x31 ys.length
 let u:=b9144.res.toState a
 let v:=setCount u g 10 (ys.length+1) 9148
 let w:=b9152.res.toState v
 let y:=putTag w true (g.off+ys.length) (g.base+j) 9168
 let t:=b9172.res.toState y
 have read:=fieldB (m:=9140) (rs:=.x16) (rd:=.x31) (j:=10)
  (by unfold placed;decide) rfl pc reg.cptr ok.lt (by decide) cs.count (by omega)
 have inc:=block (s:=a) (by unfold placed;decide) b9144 rfl (by trivial)
 have tick : u.getReg .x8=word (ys.length+1):=Root.word_succ _
 have write:=storeB (s:=u) (k:=9148) (rs:=.x16) (rd:=.x8) (δ:=0#64)
  (v:=cellAt .key g.code 10) (x32:=small (ys.length+1))
  (by unfold placed;decide) rfl rfl (by rw [BitVec.add_zero];exact reg.cptr)
  (Child.access32 ok.lt (by decide)) (by rw [tick];exact Nodes.truncate _)
 have slide:=block (s:=v) (by unfold placed;decide) b9152 rfl (by trivial)
 have slot : w.getReg .x31=Complete.ptr true (g.off+ys.length):=by
  change s.getReg .x30+(((word ys.length+s.getReg .x14) <<< (32:Nat)) >>> (30:Nat))=_
  rw [reg.chosen,reg.offset,BitVec.add_comm (word ys.length),BitVec.add_comm]
  exact channel_index true _ _ fits
 have send:=storeB (s:=w) (k:=9168) (rs:=.x31) (rd:=.x17) (δ:=0#64)
  (v:=Complete.ptr true (g.off+ys.length)) (x32:=small (g.base+j))
  (by unfold placed;decide) rfl rfl (by rw [BitVec.add_zero,slot]) (ptrValid true fits)
  (by change (s.getReg .x17).truncate 32=_;rw [reg.row];exact Nodes.truncate _)
 have jump:=block (s:=y) (by unfold placed;decide) b9172 rfl (by trivial)
 have p : Area g b s u:=Area.same rfl
 have q : Area g b u v:=area_count ok fr (.inr rfl)
 have r : Area g b v w:=Area.same rfl
 have z : Area g b w y:=area_tag ok nd fr lt
 have last : Area g b y t:=Area.same rfl
 have before:=(p.trans q).trans r
 have stored:=before.record (fits_id ok own) val
 have mid : Channels g w xs ys (ys.length+1) :=
  ((cs.same (t:=u) ok nd rfl).setC (n:=ys.length+1) (pc:=9148) ok nd fr).same ok nd rfl
 have after : Channels g y xs (ys++[x]) (ys.length+1) :=
  mid.addC ok nd fr rfl lt own stored
 exact ⟨_,((((read.trans inc).trans write).trans slide).trans send).trans jump,
  (before.trans z).trans last,
  ⟨⟨reg.sp,reg.first,reg.bank,reg.total,reg.stop,reg.fptr,
   reg.offset,reg.high,reg.cptr,reg.field,reg.disc,reg.chosen⟩,
   reg.next,reg.index,reg.row⟩,after.same ok nd rfl,rfl⟩
end A156.KG.BTip
end
section
namespace A156.KG.BTip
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
variable {goal rem_ : Nat} {xs : List Node}
variable {ys : List Node}
shrincs_block b8992:=run 8992 4
def nextLoop (j : Nat):=if j=11 then word 9176 else word 9008
theorem next_row (hi : g.base+11≤150810) (lt : j<11)
   (reg : DrawRegs g b j (j+1) s) (pc : s.pc=word 8992) :
   ∃ t,Steps keygenImage s 4 4 t∧t.mem=s.mem∧DrawRegs g b (j+1) (j+1) t ∧
     t.pc=nextLoop (j+1):=by
 let t:=b8992.res.toState s
 have num : t.getReg .x31=(BinOp.w .add).eval (s.getReg .x17) (word 1):=rfl
 rw [reg.row,Child.add32 (by omega),Nat.add_assoc] at num
 have br : t.pc=(if s.getReg .x11==t.getReg .x31 then word 9176 else word 9008):=rfl
 have cnt : t.getReg .x12=word (j+1):=by
   change s.getReg .x12+1#64=_
   rw [reg.index,Root.word_succ]
 have row : t.getReg .x17=word (g.base+(j+1)):=by
   change s.getReg .x17+1#64=_
   rw [reg.row,Root.word_succ,Nat.add_assoc]
 refine ⟨t,block (by unfold placed;decide) b8992 pc (by trivial),rfl,
   ⟨⟨reg.sp,reg.first,reg.bank,reg.total,reg.stop,reg.fptr,
     reg.offset,reg.high,reg.cptr,reg.field,reg.disc,reg.chosen⟩,
     reg.next,cnt,row⟩,?_⟩
 have eq : word (g.base+11)=word (g.base+(j+1)) ↔ j+1=11:=by
   rw [BitVec.toNat_eq,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
   omega
 rw [br,reg.stop,num,nextLoop]
 simp only [beq_iff_eq,eq]
shrincs_block b9180:=run 9180 1
theorem set_final (ok : g.Fits) (nd : 0<g.dep) (fr : Frame g b)
  (reg : DrawRegs g b j k s) (pc : s.pc=word 9176)
  (cs : Channels g s xs ys n) :
  ∃ t,Steps keygenImage s 2 2 t∧Area g b s t∧t.pc=word 9472∧t.getReg .x2=word b ∧
   cursorField t g.code 9=small k∧Channels g t xs ys n:=by
 let u:=setCount s g 9 k 9176
 let t:=b9180.res.toState u
 have p:=storeB (s:=s) (k:=9176) (rs:=.x13) (rd:=.x5) (δ:=0#64)
  (v:=cellAt .key g.code 9) (x32:=small k)
  (by unfold placed;decide) rfl pc (by rw [BitVec.add_zero,reg.fptr])
  (Child.access32 ok.lt (by decide)) (by rw [reg.next];exact Nodes.truncate _)
 have q:=block (s:=u) (by unfold placed;decide) b9180 rfl (by trivial)
 have edit : Area g b s u:=area_count ok fr (.inl rfl)
 have span : Area g b u t:=Area.same rfl
 have count : cursorField u g.code 9=small k:=count_here ok (by decide)
 have after : Channels g u xs ys n:=cs.setF ok nd fr
 exact ⟨_,p.trans q,edit.trans span,rfl,reg.sp,count,after.same ok nd rfl⟩
end A156.KG.BTip
end
section
namespace A156.KG.BTip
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
variable {goal rem_ : Nat} {xs : List Node}
variable {ys : List Node}
def appendUnique (vs ys : List Node) (x : Node) :=
 if vs.count x=1 then ys++[x] else ys
theorem select_row (ok : g.Fits) (nd : 0<g.dep) (fr : Frame g b)
   (reg : DrawRegs g b j (j+1) s) (pc : s.pc=word 9132)
   (cs : Channels g s xs ys ys.length) (lt : ys.length<g.cap)
   (own : rowOf g (g.base+j)) (val : Rec s (word (g.base+j)) x)
   (flag : s.getReg .x31=(if vs.count x=1 then 1#64 else 0#64)) :
   let zs:=appendUnique vs ys x
   ∃ t n,Steps keygenImage s n n t∧n≤11∧Area g b s t∧DrawRegs g b j (j+1) t ∧
     Channels g t xs zs zs.length∧t.pc=word 8992:=by
 obtain ⟨u,p,mem,reg',where_⟩:=choose reg pc flag
 have span : Area g b s u:=Area.same mem
 have rows:=cs.same ok nd mem
 dsimp only [appendUnique]
 by_cases unique : vs.count x=1
 · rw [if_pos unique] at where_ ⊢
   obtain ⟨_,q,w,b',keep,dest⟩ := choose_add ok nd fr reg' where_ rows lt own (recSame val mem)
   rw [List.length_append,List.length_singleton]
   exact ⟨_,_,p.trans q,by decide,span.trans w,b',keep,dest⟩
 · rw [if_neg unique] at where_ ⊢
   exact ⟨_,_,p,by decide,span,reg',rows,where_⟩
theorem draw_one (ok : g.Fits) (nd : 0<g.dep) (fr : Frame g b) (cap : g.cap=11)
   (reg : DrawRegs g b j j s) (pc : s.pc=word 9008)
   (cs : Channels g s xs ys ys.length) (eq : j=xs.length) (small : ys.length≤j)
   (bank : Child.stores s g.base vs) (len : vs.length=11) (hit : vs[j]?=some x) :
   let zs:=appendUnique vs ys x
   ∃ t n,Steps keygenImage s n n t∧n≤299∧Area g b s t ∧
     DrawRegs g b (j+1) (j+1) t∧Channels g t (xs++[x]) zs zs.length ∧
     t.pc=nextLoop (j+1):=by
 have room:=(ok.own nd).1
 have:=g.cut.trans ok.entries
 have lt:=(List.getElem?_eq_some_iff.mp hit).1
 have own : rowOf g (g.base+j):=⟨Nat.le_add_right _ _,by omega⟩
 have before:=bank _ _ hit
 obtain ⟨u,p,span,reg',fresh,scan,atScan⟩ :=
   mark ok nd fr reg pc cs eq (by omega) cap before
 have rows:=span.stored (by omega : g.base+vs.length≤150810) bank
 obtain ⟨v,k,walk,lim,atEnd,flag⟩:=single_tip scan atScan rows hit len
 have static : Area g b u v:=Area.same walk.mem
 obtain ⟨w,n,q,cost,delta,out,kept,last⟩ :=
   select_row ok nd fr (reg'.sweep walk) atEnd (fresh.same ok nd walk.mem)
     (by omega) own (recSame (rows _ _ hit) walk.mem) flag
 obtain ⟨t,step,mem,done,addr⟩ :=
   next_row (by omega : g.base+11≤150810) (by omega) out last
 have final : Area g b w t:=Area.same mem
 exact ⟨_,_,((p.trans walk.path).trans q).trans step,by omega,
   ((span.trans static).trans delta).trans final,done,kept.same ok nd mem,addr⟩
end A156.KG.BTip
end
section
namespace A156.KG.BTip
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
variable {goal rem_ : Nat} {xs : List Node}
variable {ys todo : List Node}
def screened (vs todo : List Node):=todo.filter fun x=>vs.count x == 1
theorem append_lim (n : ys.length≤j) : (appendUnique vs ys x).length≤j+1:=by
 unfold appendUnique
 split
 · rw [List.length_append,List.length_singleton];omega
 · omega
theorem append_screen :
   appendUnique vs ys x ++ screened vs todo=ys ++ screened vs (x::todo):=by
 by_cases h : vs.count x=1
 · simp [screened,appendUnique,h]
 · simp [screened,appendUnique,h,beq_iff_eq]
theorem survey (ok : g.Fits) (nd : 0<g.dep) (fr : Frame g b) (cap : g.cap=11)
  (len : vs.length=11) (rest : xs++todo=vs) (limit : ys.length≤xs.length)
  (bank : Child.stores s g.base vs)
  (reg : DrawRegs g b xs.length xs.length s) (pc : s.pc=nextLoop xs.length)
  (cs : Channels g s xs ys ys.length) :
  let zs:=ys++screened vs todo
  ∃ t n,Steps keygenImage s n n t∧n≤299*todo.length∧Area g b s t ∧
   DrawRegs g b 11 11 t∧Channels g t vs zs zs.length∧t.pc=word 9176:=by
 induction todo generalizing s xs ys with
 | nil =>
  rw [List.append_nil] at rest
  subst xs
  rw [len] at reg pc
  simp only [screened,List.filter_nil,List.append_nil]
  exact ⟨_,_,Steps.refl _,by decide,Area.same rfl,reg,cs,pc⟩
 | cons x todo ih =>
  have count:=congrArg List.length rest
  rw [List.length_append,List.length_cons,len] at count
  have hit : vs[xs.length]?=some x:=by
   rw [←rest,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  rw [nextLoop,if_neg (by omega : xs.length≠11)] at pc
  obtain ⟨u,i,p,cost,delta,live,updated,dest⟩ :=
   draw_one ok nd fr cap reg pc cs rfl limit bank len hit
  have next : xs++[x]++todo=vs:=by
   rw [List.append_assoc];exact rest
  have new_len : (xs++[x]).length=xs.length+1:=by simp
  have bound : (appendUnique vs ys x).length≤(xs++[x]).length:=by
   rw [new_len];exact append_lim limit
  have room:=(ok.own nd).1
  have hi:=g.cut.trans ok.entries
  have after:=delta.stored (by omega : g.base+vs.length≤150810) bank
  rw [←new_len] at live dest
  obtain ⟨t,n,q,fee,end_,done,ch,addr⟩:=ih next bound after live dest updated
  rw [append_screen] at ch
  exact ⟨_,_,p.trans q,by rw [List.length_cons];omega,delta.trans end_,done,ch,addr⟩
end A156.KG.BTip
end
section
namespace A156.KG.BTip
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
variable {goal rem_ : Nat} {xs : List Node}
theorem screened_map (vs : List Node) (xs : List VT) :
  (lone vs xs).map VT.val=screened vs (xs.map VT.val):=by
 rw [lone,screened,List.filter_map];rfl
theorem offered_values (len : vs.length=11) :
  (offered vs).map VT.val=vs:=by
 rw [offered,List.map_map,←len]
 exact OfferFresh.asRange vs
theorem simple_values (len : vs.length=11) :
  (simple vs).map VT.val=screened vs vs:=by
 rw [simple,screened_map,offered_values len]
theorem scanned (nd : 0<g.dep) (leaf : g.terminal=true) (fr : Frame g b)
   (r : ReadyList g b s vs) :
   ∃ t n,Steps keygenImage s n (n+3) t∧n+3≤4515∧t.pc=word 9472∧t.getReg .x2=word b ∧
     Held b s t∧Complete.Away g s t∧Built g t (.tip vs) vs (simple vs):=by
 have ok:=r.head.fits
 have cap:=(ok.tip_tree leaf).2
 have bank : Child.stores s g.base vs:=fun _ _ p=>(r.tips _ _ p).record
 obtain ⟨u,p,mem,atLoop,reg⟩:=prepare_draw nd r
 have initial : Area g b s u:=Area.same mem
 have start:=(Channels.init r.head).same ok nd mem
 obtain ⟨v,i,q,fee,span,last,done,loc⟩ :=
   survey (xs:=[]) (ys:=[]) (todo:=vs) ok nd fr cap r.full rfl le_rfl
     (bank.same mem) reg atLoop start
 obtain ⟨t,w,change_,pc,sp,final,out⟩:=set_final ok nd fr last loc done
 have effects:=(initial.trans span).trans change_
 have counts : Channels g t vs ((simple vs).map VT.val) (simple vs).length:=by
   rw [← List.length_map (f:=VT.val) (as:=simple vs),simple_values r.full]
   exact out
 have length:=r.full
 have open_:=r.head.count
 have end_ : cursorField t g.code 9=small vs.length:=by rw [length];exact final
 have off:=(effects.slot 6 (by decide) (by decide) (by decide)).trans r.head.off
 exact ⟨t,25+i+2,((p.trans q).trans w).of_eq rfl (by omega),by omega,pc,sp,
   effects.held,effects.far,ok,nd,effects.stored r.head.fits_mem bank,
   open_,off,end_,counts.count,counts.f,counts.c⟩
theorem finished : Scans:=by
 intro g b s xs nd leaf fr r
 obtain ⟨t,n,steps,lim,ready⟩:=scanned nd leaf fr r
 exact ⟨_,_,_,steps,by omega,ready⟩
theorem tips : TipWork:=tip_of_scan finished
theorem with_merges (merges : MergeWork) :
  Assembly.GenSimulation ∧ ∀ sk,Fast keygenImage (.keygen sk) :=
 local_sufficient tips merges
end A156.KG.BTip
end
section
namespace A156.KG.Lookup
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
  0xf6010113, 0x00058693, 0x00050793, 0x01456503, 0x01c7a883, 0x02059813, 0x002025b7, 0x6a858293,
  0x01b85313, 0x00628333, 0x00033583, 0x0005039b, 0x00a88e3b, 0x00060713, 0x09c3fa63, 0x02071393,
  0x0203d613, 0x01b3d393, 0x007283b3, 0x00551e13, 0x005e0e33, 0x01ce0e13, 0x0140006f, 0x00150513,
  0xfff8889b, 0x020e0e13, 0x06088663, 0xffce6e83, 0x005e9e93, 0x01d28eb3, 0x000ebf03, 0xfebf10e3,
  0x008ebf03, 0x00833f83, 0xfdff1ae3, 0x010ebe83, 0x01033f03, 0xfdee94e3, 0x000e6e83, 0x005e9e93,
  0x01d28eb3, 0x000ebf03, 0x0003bf83, 0xfbff18e3, 0x008ebf03, 0x0083bf83, 0xfbff12e3, 0x010ebe83,
  0x0103bf03, 0xf9ee9ce3, 0x1200006f, 0x02071613, 0x02065613, 0x02085513, 0x00551513, 0x00202837,
  0x6a880813, 0x00a80533, 0x00561613, 0x00c80633, 0x00853883, 0x01053503, 0x00063283, 0x00863303,
  0x01063603, 0x0007a383, 0x0047ae03, 0x00157513, 0x00161613, 0x00267613, 0x00a66533, 0x02851513,
  0x034e1e13, 0x024e5613, 0x03b39393, 0x01f3d393, 0x00766633, 0x000033b7, 0x3003839b, 0x00766633,
  0x00a66533, 0x02a13023, 0x02013423, 0x02b13823, 0x03113c23, 0x04513023, 0x04613423, 0x04013823,
  0x04013c23, 0x02010513, 0x04000593, 0x00010613, 0x00000293, 0x00000073, 0x01c7a503, 0x0147a583,
  0x00150613, 0x00c7ae23, 0x00b50533, 0x02051593, 0x01013603, 0x010007b7, 0xfb07b783, 0x01b5d593,
  0x00b805b3, 0x00265813, 0x02f837b3, 0x0057d793, 0x0a000813, 0x00813883, 0x030787b3, 0x40f6063b,
  0x00013783, 0x00889893, 0x0088d813, 0x03861613, 0x00c86633, 0x00f5b023, 0x00c5b423, 0x0005b823,
  0x00d5ac23, 0x00e5ae23, 0x0005051b, 0x0a010113, 0x00008067]
theorem page : CodeAt keygenImage (word 11132) machine := by
  have e : machine = Site.key.chunk 11132 125 := by unfold machine; rfl
  refine ⟨by decide,by decide,by decide,?_⟩
  rw [e]
  exact List.take_prefix ..
def cut (p : Nat) := machine.drop ((p-11132)/4)
def placed (p : Nat) := 11132 ≤ p ∧ p<11632 ∧ p%4=0
theorem placed.atPC {p : Nat} (a : placed p) : CodeAt keygenImage (word p) (cut p) := by
  have len : machine.length = 125 := rfl
  have cap : (cut p).length ≤ 125 := by unfold cut;rw [List.length_drop];omega
  unfold placed at a
  have pc : (word p).toNat = p := by rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega,by omega,by omega,?_⟩
  rw [pc,show (p-4096)/4 = ((word 11132).toNat-4096)/4 + (p-11132)/4 by
    rw [show (word 11132).toNat=11132 by rfl];omega,← List.drop_drop]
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
variable {key : Pair} {entry : Pair × Node} {left right : Output}
def Edge (g : Stem) (s : MachineState) (k : Nat) (key : Pair) (x : Node) :=
 ∃ i j,Typed s k x (small i) (small j) ∧
  rowOf g.lo i∧i<150810∧Rec s (word i) key.1 ∧
  rowOf g.hi j∧j<150810∧Rec s (word j) key.2
def Ledger (g : Stem) (s : MachineState) (idx : Nat) (m : Past) :=
 ∀ j e,m[j]?=some e→ Edge g s (idx+j) e.1 e.2
theorem Ledger.head (d : Ledger g s idx (entry::old)) :
  Edge g s idx entry.1 entry.2:=d 0 _ rfl
theorem Ledger.tail (d : Ledger g s idx (entry::old)) :
  Ledger g s (idx+1) old:=by
 intro j a hit
 have h:=d (j+1) a hit
 rw [show idx+1+j=idx+(j+1) by omega]
 exact h
theorem Ledger.bank (d : Ledger g s idx old) :
  Child.stores s idx (old.map Prod.snd):=by
 intro j x hit
 rw [List.getElem?_map,Option.map_eq_some_iff] at hit
 obtain ⟨e,pos,rfl⟩:=hit
 obtain ⟨_,_,z,_⟩:=d _ _ pos
 exact z.record
theorem from_ref (r : Built g s z raw X) (v : Ref g.base (values z) x L) :
  ∃ i,L=small i∧rowOf g i∧i<150810∧Rec s (word i) x:=by
 obtain ⟨j,hit,eq⟩:=v
 have lt:=(List.getElem?_eq_some_iff.mp hit).1
 have:=r.old
 have:=(r.ok.own r.deep).1
 have own : rowOf g (g.base+j):=⟨Nat.le_add_right _ _,by omega⟩
 exact ⟨_,eq,own,Complete.fits_id r.ok own,r.keep _ _ hit⟩
theorem prior (r : Complete.Completed g b s old e left right) :
  Ledger g s g.base old:=by
 intro j pr hit
 obtain ⟨L,R,entry,a,c⟩:=r.links _ _ hit
 obtain ⟨u,rfl,ou,lu,vu⟩:=from_ref r.first a
 obtain ⟨v,rfl,ov,lv,vv⟩:=from_ref r.second c
 exact ⟨u,v,entry,ou,lu,vu,ov,lv,vv⟩
theorem Edge.same (d : Edge g s k key x) (mem : t.mem=s.mem) :
   Edge g t k key x:=by
 obtain ⟨i,j,a,oi,li,vi,oj,lj,vj⟩:=d
 refine ⟨i,j,⟨a.valid,recSame a.record mem,?_,?_⟩,oi,li,recSame vi mem,oj,lj,recSame vj mem⟩
 · simpa only [MachineState.getWord32,MachineState.getMem,mem] using a.pair.left
 · simpa only [MachineState.getWord32,MachineState.getMem,mem] using a.pair.right
theorem Ledger.same (d : Ledger g s k old) (mem : t.mem=s.mem) :
  Ledger g t k old:=fun _ _ h=>(d _ _ h).same mem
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
structure Quiet (rs : List Reg) (s t : MachineState) (n : Nat) : Prop where
 path : Steps keygenImage s n n t
 mem : t.mem=s.mem
 keep : BTip.preserve rs s t
variable {rs rs' : List Reg} {op : Result} {rd src : Reg} {δ : Word} {kind : LoadKind}
theorem Quiet.trans (p : Quiet rs s t n) (q : Quiet rs t u m) :
  Quiet rs s u (n+m) :=
 ⟨p.path.trans q.path,q.mem.trans p.mem,fun _ h=>(q.keep _ h).trans (p.keep _ h)⟩
theorem Quiet.widen (p : Quiet rs s t n) (more : rs⊆rs') : Quiet rs' s t n :=
 ⟨p.path,p.mem,fun _ h=>p.keep _ (fun j=>h (more j))⟩
theorem quiet (a : placed k) (code : run k n=some op)
   (pc : s.pc=word k) (ok : op.obligs s) (len : op.steps=n) (cost : op.cycles=n)
   (reg : regFilePreserved rs op.st.regs=true) (mem : op.st.mem=[]) :
   Quiet rs s (op.toState s) n:=by
 refine ⟨(block a code pc ok).of_eq len cost,?_,?_⟩
 · funext j
   change (op.toState s).getMem j=s.getMem j
   rw [Result.toState_getMem,mem];rfl
 · intro x hx
   exact SymState.regsPreserved reg s _ x hx
theorem load32 (a : placed m) (code : Lookup.raw m=some (.load kind rd src δ,1))
   (pc : s.pc=word m) (atAddr : s.getReg src + δ = v)
   (safe : accessValid v 4=true) (contents : s.getWord32 v=small n)
   (cap : n < 2^31) (lw : kind=.w∨kind=.wu) :
   Steps keygenImage s 1 1 (Fill.see s m rd n):=by
 have out : kind.read s v=word n:=by
   rcases lw with rfl | rfl
   · rw [LoadKind.read,contents];exact (Child.smallWord n cap).1
   · rw [LoadKind.read,contents];exact (Child.smallWord n cap).2
 have width : kind.width=4:=by rcases lw with rfl | rfl <;> rfl
 apply instruction a code pc
 rw [Micro.exec,atAddr,width,safe,if_pos rfl,out,pc,show word m + 4=word (m+4) by
   unfold word;rw [BitVec.ofNat_add];rfl]
 rfl
theorem read_cell (a : placed m)
  (code : Lookup.raw m=some (.load kind rd src (word (4*j)),1))
  (pc : s.pc=word m) (base : s.getReg src=Child.ptr k) (hk : k<512) (hj : j<11)
  (contents : cursorField s k j=small n) (cap : n < 2^31) (lw : kind=.w∨kind=.wu) :
  Steps keygenImage s 1 1 (Fill.see s m rd n) :=
 load32 a code pc (by rw [base,Child.field]) (Child.access32 hk hj) contents cap lw
def scratch : List Reg:=[.x29,.x30,.x31]
def loopScratch : List Reg:=[.x10,.x17,.x28,.x29,.x30,.x31]
theorem checked_load (a : placed k) (code : Lookup.raw k=some (.load .wu .x29 .x28 δ,1))
  (pc : s.pc=word k) (atAddr : s.getReg .x28 + δ = v)
  (safe : accessValid v 4=true) (contents : s.getWord32 v=small n)
  (cap : n < 2^31) : Quiet scratch s (Fill.see s k .x29 n) 1:=by
 refine ⟨load32 a code pc atAddr safe contents cap (.inr rfl),rfl,?_⟩
 intro r hr
 rw [Fill.see,MachineState.getReg_setPC,MachineState.getReg_setReg_ne]
 exact Ne.symm fun he=>hr (he ▸ (by decide : Reg.x29∈scratch))
theorem widen (p : Quiet scratch s t n) : Quiet loopScratch s t n:=by
 apply p.widen
 intro r h
 simp only [scratch,loopScratch,List.mem_cons,List.not_mem_nil] at h ⊢
 tauto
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
def phase (side : Bool) (d : Nat):=word (if side then d+44 else d)
def atWord (side : Bool) (d : Nat):=word (if side then d+48 else d)
def targetReg (side : Bool):=if side then Reg.x7 else Reg.x6
def linkOff (side : Bool):=if side then 28 else 24
shrincs_block b11244:=run 11244 2
shrincs_block b11288:=run 11288 2
theorem fetch_link (pc : s.pc=phase side 11240)
   (control : s.getReg .x28=atRec k 28) (bank : s.getReg .x5=word 2107048)
   (hk : k<150810) (hi : i<150810) (link : s.getWord32 (atRec k (linkOff side))=small i) :
   ∃ t,Quiet scratch s t 3∧t.pc=phase side 11252 ∧
     t.getReg .x29=Finish.entry (word i):=by
 have pointer : s.getReg .x5+(word i <<< (5:Nat))=Finish.entry (word i):=by
   rw [bank,BitVec.add_comm];rfl
 cases side
 · have loc : s.getReg .x28+0xfffffffffffffffc#64=atRec k 24:=by
     rw [control,atRec,atRec,BitVec.add_assoc];rfl
   have q := checked_load (by unfold placed;decide) rfl (show s.pc=word 11240 from pc) loc
     (rec_safe32 hk (by decide) (by decide)) link (by omega)
   have p:=quiet (s:=Fill.see s 11240 .x29 i) (rs:=scratch)
     (by unfold placed;decide) b11244 rfl (by trivial) rfl rfl rfl rfl
   exact ⟨_,q.trans p,rfl,pointer⟩
 · have loc : s.getReg .x28+0#64=atRec k 28 := by rw [control,BitVec.add_zero]
   have q := checked_load (by unfold placed;decide) rfl (show s.pc=word 11284 from pc) loc
     (rec_safe32 hk (by decide) (by decide)) link (by omega)
   have p:=quiet (s:=Fill.see s 11284 .x29 i) (rs:=scratch)
     (by unfold placed;decide) b11288 rfl (by trivial) rfl rfl rfl rfl
   exact ⟨_,q.trans p,rfl,pointer⟩
theorem readLo (a : Rec s (word i) x) (e : v=Finish.entry (word i)) :
   accessValid (v+0#64) 8=true∧s.getMem v=(splitNode x).x:=by
 rw [e,BitVec.add_zero]
 exact ⟨(Finish.entry_field a.valid (by decide) (by decide)).ok,
   congrArg Triple.x ((Finish.stored_eq s _).trans a.read)⟩
shrincs_block b11252:=run 11252 2
shrincs_block b11296:=run 11296 3
theorem low (pc : s.pc=phase side 11252) (a : Rec s (word i) x) (z : Rec s (word j) y)
   (local_ : s.getReg .x29=Finish.entry (word i))
   (remote : s.getReg (targetReg side)=Finish.entry (word j))
   (saved : side=false→ s.getReg .x11=(splitNode y).x) :
   ∃ t n,Quiet scratch s t n∧n≤3∧t.getReg .x29=Finish.entry (word i) ∧
     t.pc=(if (splitNode x).x=(splitNode y).x then atWord side 11260 else word 11224):=by
 obtain ⟨lo,lv⟩:=readLo a local_
 cases side
 · have br : (b11252.res.toState s).pc=
       (if s.getMem (s.getReg .x29) != s.getReg .x11 then word 11224 else word 11260):=rfl
   refine ⟨_,_,quiet (by unfold placed;decide) b11252 pc lo rfl rfl rfl rfl,by decide,local_,?_⟩
   rw [br,lv,saved rfl]
   simp only [bne_iff_ne,ite_not,atWord,Bool.false_eq_true,if_false]
 · obtain ⟨hi,hv⟩:=readLo z remote
   have br : (b11296.res.toState s).pc=
       (if s.getMem (s.getReg .x29) != s.getMem (s.getReg (targetReg true))
        then word 11224 else word 11308):=rfl
   refine ⟨_,_,quiet (by unfold placed;decide) b11296 pc ⟨hi,lo⟩ rfl rfl rfl rfl,by decide,local_,?_⟩
   rw [br,lv,hv]
   simp only [bne_iff_ne,ite_not,atWord,if_true]
end A156.KG.Lookup
end
