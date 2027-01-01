-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Keygen.ChildRequest
import ShrincsGolfCandidate.CamusA156.Scheme.Keygen.RequestResident
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 520000
set_option maxRecDepth 10000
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
variable {v0 : Fill.Reply}
theorem Stock.choose (w : Stock s true g z) (b : Bool) : Stock s b g z:=by
 cases b
 · exact w.cool
 · exact w
structure Post (g : Stem) (z : St) (s t : MachineState) (v : Fill.Reply) : Prop where
 edit : Beyond g s t
 growth : Extends z v
 stock : Stock t v.2.1.isSome g v.2.2
theorem Post.cold (p : Post g z s t v0) : Stock t false g v0.2.2:=p.stock.cool
theorem Post.grown {v : VT} (p : Post g z s t v0) (w : v0.2.1=some v) :
    Stock t true g v0.2.2∧values v0.2.2=values z++[v.val]:=by
  have st:=p.stock
  rw [w] at st
  exact ⟨st,p.growth.2 _ w⟩
theorem Post.stop {z' : St} (m : Beyond g s t) (cold : Stock t false g z') (same : values z'=values z)
    (stop : v0.2=(none,z')) : Post g z s t v0:=by
  refine ⟨m,?_,?_⟩
  · unfold Extends
    rw [stop]
    exact ⟨by dsimp only;rw [same],fun _ eq=>nomatch eq⟩
  · rw [stop]; exact cold
theorem Head.space (hdr : Head g s n) (nd : 0<g.dep) (lt : n<g.cap) :
  g.base+n<g.lo.base:=by
 have:=(hdr.fits.own nd).1
 omega
theorem Tips.append (m : LocalEdit g s t 7 (g.base+vs.length)) (ls : Tips g s vs)
   (new_ : Typed t (g.base+vs.length) x (small vs.length) 4294967295) :
   Tips g t (vs++[x]):=by
 intro j y eq
 by_cases hit : j<vs.length
 · rw [List.getElem?_append_left hit] at eq
   exact m.entries _ (Or.inl (by omega)) (ls _ _ eq)
 · have len:=(List.getElem?_eq_some_iff.mp eq).1
   rw [List.length_append,List.length_singleton] at len
   have hj : j=vs.length:=by omega
   subst j
   simp at eq
   subst y
   exact new_
theorem tip_post (nd : 0<g.dep) (leaf : g.terminal=true) (hdr : Head g s vs.length)
  (ls : Tips g s vs) (lt : vs.length<g.cap) (w : Paid.Log × Node)
  (act : Write g s t vs.length w.2 (small vs.length) 4294967295) :
  Post g (.tip vs) s t (replyT vs w):=by
 obtain ⟨m,entry,_⟩:=act.view (hdr.space nd lt)
 have cap:=hdr.bump nd lt act
 refine ⟨m.beyond,extends_tip vs w,?_⟩
 apply Stock.choose
 refine Stock.lone leaf ?_ (ls.append m entry)
 rw [List.length_append,List.length_singleton]
 exact cap
theorem Links.append (m : LocalEdit g s t 7 (g.base+old.length)) (ls : Links g s old e)
   (new_ : Typed t (g.base+old.length) x L R)
   (a : Ref g.lo.base (values e.l) q.1.val L) (b : Ref g.hi.base (values e.r) q.2.val R)
   (tail : List Pick) :
   Links g t (old++[((q.1.val,q.2.val),x)]) {e with q:=tail}:=by
 intro j y eq
 by_cases hit : j<old.length
 · rw [List.getElem?_append_left hit] at eq
   obtain ⟨l,r,v,u,w⟩:=ls j y eq
   exact ⟨l,r,m.entries _ (Or.inl (by omega)) v,u,w⟩
 · have len:=(List.getElem?_eq_some_iff.mp eq).1
   rw [List.length_append,List.length_singleton] at len
   have hj : j=old.length:=by omega
   subst j
   simp at eq
   subst y
   exact ⟨L,R,new_,a,b⟩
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
variable {out : Fill.Status} {tail : List Pick}
theorem Pending.reserve (r : Pending g a old true e s)
   (nd : 0<g.dep) (lt : old.length<g.cap) (magic : HasReciprocal a) :
   Label s g.dep g.seqn∧Data s g.code g.base (old.map Prod.snd):=by
 refine ⟨r.head.lab,Head.prepare ?_ nd ?_ (r.far.magic magic) r.links.bank⟩
 · rw [List.length_map];exact r.head
 · rw [List.length_map];exact lt
theorem join_post (nd : 0<g.dep) (plan : AtPlan g p)
   (r : Pending g a old true out.2.2 s) (lt : old.length<g.cap)
   (sel : Fill.Anchor p s out.2.2 q)
   (pos : ∃ j,Fill.holds s p .pos j∧Fill.Lane p.bits {out.2.2 with q:=tail} j)
   (w : Paid.Log × Node)
   (act : Write g s t old.length w.2 (chosenID p s .x) (chosenID p s .y)) :
   Post g (putJoin old e) a t (replyJ old out q tail w):=by
 have rd:=r.read plan
 obtain ⟨m,entry,_⟩:=act.view (r.head.space nd lt)
 have head:=r.head.bump nd lt act
 obtain ⟨lo,hi⟩:=anchored sel rd (r.mirror rfl).1 (r.mirror rfl).2
 rw [plan.bx] at lo
 rw [plan.byId] at hi
 have links:=r.links.append m entry lo hi tail
 refine ⟨r.far.trans m.beyond,extends_join old out q tail w,?_⟩
 apply Stock.choose
 refine Stock.branch plan.fork ?_ links ?_ (r.left.move m.left) (r.right.move m.right)
 · rw [List.length_append,List.length_singleton];exact head
 · intro _
   obtain ⟨j,hj,law⟩:=pos
   rw [plan.bits] at law
   rw [Fill.holds,plan.pos] at hj
   exact ⟨r.mirror rfl,j,(m.slots _ 8 plan.fits.lt (by decide) (Or.inr (by decide))).trans hj,law⟩
theorem stopped_post (fork : g.terminal=false) (r : Pending g a old false out.2.2 t)
  {v : Fill.Reply} (stop : v.2=(none,putJoin old out.2.2)) :
  Post g (putJoin old e) a t v :=
 Post.stop r.far (r.pack fork (by simp)) rfl stop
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
variable {resp : Fill.Reply}
theorem Pending.left_reply (cur : Pending g a old true e s) (plan : AtPlan g p)
   (side : e.xs.length=e.ys.length)
   (reply : Post g.lo e.l s t resp) (flag : t.getReg .x10=0 ↔ resp.2.1=none) :
   Fill.responds (storage plan a old) e t resp:=by
 obtain ⟨outer,parent,sibling⟩:=reply.edit.left plan.fits plan.fork
 have opposite:=cur.right.move sibling
 have hdr:=cur.head.move parent
 obtain ⟨events,v,new_⟩:=resp
 cases v with
 | none =>
   have gs : Pending g a old false {e with l:=new_} t :=
     ⟨cur.far.trans outer,hdr,cur.links.change cur.head parent reply.growth.1 (List.prefix_refl _),
       by simp,reply.cold,opposite.cool⟩
   simp only [Fill.responds,Fill.replace,if_pos side]
   exact ⟨flag.mpr rfl,gs⟩
 | some x =>
   obtain ⟨active,grown⟩:=reply.grown (v:=x) rfl
   change values new_=values e.l++[x.val] at grown
   have sync : values new_=(e.xs++[x]).map VT.val:=by
     rw [grown,(cur.mirror rfl).1,List.map_append];rfl
   have gs : Pending g a old true (Fill.pushL p.bits e new_ x) t :=
     ⟨cur.far.trans outer,hdr,cur.links.change cur.head parent reply.growth.1 (List.prefix_refl _),
       fun _=>⟨sync,(cur.mirror rfl).2⟩,active,opposite⟩
   simp only [Fill.responds,Fill.grow,if_pos side]
   exact ⟨(fun z=>by cases flag.mp z),gs.read plan,gs⟩
theorem Pending.right_reply (cur : Pending g a old true e s) (plan : AtPlan g p)
   (side : e.xs.length≠e.ys.length)
   (reply : Post g.hi e.r s t resp) (flag : t.getReg .x10=0 ↔ resp.2.1=none) :
   Fill.responds (storage plan a old) e t resp:=by
 obtain ⟨outer,parent,sibling⟩:=reply.edit.right plan.fits plan.fork
 have opposite:=cur.left.move sibling
 have hdr:=cur.head.move parent
 obtain ⟨events,v,new_⟩:=resp
 cases v with
 | none =>
   have gs : Pending g a old false {e with r:=new_} t :=
     ⟨cur.far.trans outer,hdr,cur.links.change cur.head parent (List.prefix_refl _) reply.growth.1,
       by simp,opposite.cool,reply.cold⟩
   simp only [Fill.responds,Fill.replace,if_neg side]
   exact ⟨flag.mpr rfl,gs⟩
 | some x =>
   obtain ⟨active,grown⟩:=reply.grown (v:=x) rfl
   change values new_=values e.r++[x.val] at grown
   have sync : values new_=(e.ys++[x]).map VT.val:=by
     rw [grown,(cur.mirror rfl).2,List.map_append];rfl
   have gs : Pending g a old true (Fill.pushR p.bits e new_ x) t :=
     ⟨cur.far.trans outer,hdr,cur.links.change cur.head parent (List.prefix_refl _) reply.growth.1,
       fun _=>⟨(cur.mirror rfl).1,sync⟩,opposite,active⟩
   simp only [Fill.responds,Fill.grow,if_neg side]
   exact ⟨(fun z=>by cases flag.mp z),gs.read plan,gs⟩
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
structure Depth (g : Stem) (b : Nat) : Prop where
 base : Room .key b
 room : 15704888+304*g.remaining≤b
structure DepthN (g : Stem) (b : Nat) : Prop where
 frame : Child.Space b
 room : 15704888+112+304*g.remaining≤b
theorem Depth.top : Depth Stem.top (rootSP .key):=⟨Room.root _,by decide⟩
theorem Depth.children (d : Depth g b) (ok : g.Fits) (fork : g.terminal=false) :
  DepthN g.lo (b-192)∧DepthN g.hi (b-192):=by
 have low:=d.room
 rw [ok.recur fork] at low
 have hi:=d.base.high
 have a:=d.base.align
 have frm : Child.Space (b-192):=⟨by omega,by constructor <;> omega⟩
 have bound : 15704888+112+304*g.lo.remaining≤b-192:=by omega
 exact ⟨⟨frm,bound⟩,⟨frm,bound⟩⟩
theorem DepthN.down (d : DepthN g b) : Depth g (b-112):=by
 have:=d.room
 exact ⟨Child.lower d.frame (by omega),by omega⟩
theorem Depth.sp (d : Depth g b) : frameAt b 2=word (b-192+208):=by
 have:=d.base.low
 unfold frameAt
 congr 1
 omega
theorem Depth.safe (d : Depth g b) {v : Fill.Reply} (act : Action h s t (b-192) n v) :
    Fill.StackSafe b s t:=by
  have:=d.base.low
  exact fun k hk=>act.above k (by omega)
theorem k_left (g : Stem) : 9-g.dep-1=9-g.lo.dep:=by change _=9-(g.dep+1);omega
theorem k_right (g : Stem) : 9-g.dep-1=9-g.hi.dep:=k_left g
theorem AtPlan.calledL (plan : AtPlan g p) (depth : Depth g b)
  (call : Fill.Called p b e s) (side : e.xs.length=e.ys.length)
  (hdr : Head g.lo s n) :
  Child.Start (b-192) g.lo.dep g.lo.seqn n g.lo.cap s:=by
 refine ⟨(depth.children plan.fits plan.fork).1.frame,call.pc,call.sp.trans depth.sp,?_,
  hdr.fits.valid,hdr.seen,hdr.cap,hdr.count,hdr.fits.level.2⟩
 change s.getReg .x10=word g.lo.code
 rw [call.id,Fill.childId,if_pos side,plan.id,g.lo_code]
theorem AtPlan.calledR (plan : AtPlan g p) (depth : Depth g b)
  (call : Fill.Called p b e s) (side : e.xs.length≠e.ys.length)
  (hdr : Head g.hi s n) :
  Child.Start (b-192) g.hi.dep g.hi.seqn n g.hi.cap s:=by
 refine ⟨(depth.children plan.fits plan.fork).2.frame,call.pc,call.sp.trans depth.sp,?_,
  hdr.fits.valid,hdr.seen,hdr.cap,hdr.count,hdr.fits.level.2⟩
 change s.getReg .x10=word g.hi.code
 rw [call.id,Fill.childId,if_neg side,plan.id,g.hi_code]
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
attribute [local irreducible] watch nextM context Fill.go Fill.save96
def Done (h : Hash) (rows : List Node) (g : Stem) (b : Nat) (z : St) (s : MachineState) :=
 let v:=watch h (nextM (context rows) g.tree (9-g.dep) g.seqn z)
 ∃ t,Action h s t b (9-g.dep) v∧Post g z s t v
def Works (h : Hash) (rows : List Node) (g : Stem) :=
 ∀ b s z,0<g.dep→ DepthN g b→ Stock s true g z→
  Child.Start b g.dep g.seqn (values z).length g.cap s→
  HasReciprocal s→ ResultRows .key s 0 412 rows→ Done h rows g b z s
theorem two_calls (plan : AtPlan g p) (depth : Depth g b)
   (magic : HasReciprocal a) (table : ResultRows .key a 0 412 rows)
   (il : Works h rows g.lo) (ir : Works h rows g.hi) :
   Fill.Next (storage plan a old) h (context rows) g.lo.tree g.hi.tree (9-g.dep) g.seqn b:=by
 intro e s _ _ call _ _ st
 change Pending g a old true e s at st
 have key:=st.far.magic magic
 have rs:=st.far.table table
 obtain ⟨dl,dr⟩:=depth.children plan.fits plan.fork
 by_cases side : e.xs.length=e.ys.length
 · have start:=plan.calledL depth call side st.left.head
   obtain ⟨t,act,post⟩:=il _ _ _ (Nat.succ_pos _) dl st.left start key rs
   obtain ⟨n,c,z,path,cost⟩:=act.travel
   dsimp only
   rw [Fill.demand,if_pos side,k_left]
   exact ⟨t,n,c,z,path,act.returned,depth.safe act,cost,st.left_reply plan side post act.status⟩
 · have start:=plan.calledR depth call side st.right.head
   obtain ⟨t,act,post⟩:=ir _ _ _ (Nat.succ_pos _) dr st.right start key rs
   obtain ⟨n,c,z,path,cost⟩:=act.travel
   dsimp only
   rw [Fill.demand,if_neg side,k_right]
   exact ⟨t,n,c,z,path,act.returned,depth.safe act,cost,st.right_reply plan side post act.status⟩
theorem seen_eq (z : St) : Fill.seen z=(values z).length:=by
 cases z <;> simp only [Fill.seen,values,List.length_map]
theorem Stem.Fits.capacity (ok : g.Fits) : g.tree.cap=g.cap:=by
 cases tip_ : g.terminal with
 | true=>rw [(ok.tip_tree tip_).1,(ok.tip_tree tip_).2]; rfl
 | false=>rw [ok.join_tree tip_];rfl
theorem full_call (cur : Stock s true g z)
  (start : Child.Start b g.dep g.seqn (values z).length g.cap s)
  (full : (values z).length=g.cap) : Done h rows g b z s:=by
 have dep:=start.valid.depth
 rw [full] at start
 obtain ⟨t,act,stop,mem⟩:=exhausted_case start cur.head.fits.capacity
  ((seen_eq z).trans full) (by omega : 0 < 9-g.dep) h (context rows)
 exact ⟨t,act,Post.stop (Beyond.stable g mem) (cur.cool.move (Same.stable g mem)) rfl stop⟩
theorem terminal_call (leaf : g.terminal=true) (hdr : Head g s vs.length) (ls : Tips g s vs)
  (nd : 0<g.dep) (start : Child.Start b g.dep g.seqn vs.length g.cap s)
  (lt : vs.length<g.cap) (magic : HasReciprocal s) (table : ResultRows .key s 0 412 rows) :
  Done h rows g b (.tip vs) s:=by
 obtain ⟨tree,cap⟩:=hdr.fits.tip_tree leaf
 have flag:=hdr.flag
 rw [if_pos leaf] at flag
 have info:=hdr.prepare nd lt magic (fun j x get=>(ls j x get).record)
 rw [cap] at start
 obtain ⟨t,act,reply,write⟩:=tip_case h (hdr.fits.terminal_ok leaf) hdr.lab start flag table info
  (lt_of_lt_of_eq lt cap)
 unfold Done
 rw [tree]
 refine ⟨t,act,?_⟩
 rw [reply]
 exact tip_post nd leaf hdr ls lt _ write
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
attribute [local irreducible] watch nextM context Fill.go Fill.save96 Child.jump runJ
theorem descent_mem (depth : DepthN g b) (start : Child.Start b g.dep g.seqn n g.cap a)
  (step : Child.Picked a b g.dep g.seqn n 0 s) : StableMem a (Fill.save96 (Child.jump s)):=by
 have link : Child.Linked (sub g b) b g.dep g.seqn:=Child.sub_link _ _ _ _ _ _
 obtain ⟨_,args,flat⟩:=Child.launch link start.room step
 have before:=StableMem.push start.room start.sp (flat.trans step.mem)
 have high:=depth.frame.above.top
 have low:=depth.room
 intro v free
 rw [Fill.spill_away depth.down.base args.sp v (by omega)]
 exact before v free
theorem enter (depth : DepthN g b) (plan : AtPlan g (sub g b))
  (cur : Stock s true g (putJoin old e))
  (start : Child.Start b g.dep g.seqn old.length g.cap s)
  (lt : old.length<g.cap) (magic : HasReciprocal s) (table : ResultRows .key s 0 412 rows)
  (il : Works h rows g.lo) (ir : Works h rows g.hi) :
  Child.tightFollow h (storage plan s old) s b g.dep g.seqn (9-g.dep)
   (runJ h (context rows) g.bits g.lo.tree g.hi.tree (9-g.dep) g.seqn e):=by
 have flag:=cur.head.flag
 rw [if_neg (show g.terminal≠true by rw [plan.fork];decide)] at flag
 obtain ⟨u,path,step⟩:=Child.ready start lt 0 (by decide) flag
 have link : Child.Linked (sub g b) b g.dep g.seqn:=Child.sub_link _ _ _ _ _ _
 have mem:=descent_mem depth start step
 have live:=cur.move (Same.stable g mem)
 obtain ⟨pend,q⟩:=open_join live (Beyond.stable g mem)
 obtain ⟨j,id,lane⟩:=plan.saved q
 have recur:=two_calls (old:=old) plan depth.down magic table il ir
 have low:=depth.room
 unfold runJ
 exact Child.tightThrough start (by omega) step link path recur (pend.read plan) id lane pend
variable {out : Fill.Status}
theorem no_pair (plan : AtPlan g (sub g b))
  (start : Child.Start b g.dep g.seqn old.length g.cap s)
  (lt : old.length<g.cap)
  (screen : runJ h (context rows) g.bits g.lo.tree g.hi.tree (9-g.dep) g.seqn e=out)
  (path : Child.tightFollow h (storage plan s old) s b g.dep g.seqn (9-g.dep) out)
  (empty : out.2.2.q=[]) : Done h rows g b (putJoin old e) s:=by
 have:=start.valid.depth
 obtain ⟨t,_,_,_,run,ret,z,cold,fee,stack⟩:=Child.tightFailed start empty path (by omega)
 unfold Done
 rw [plan.fits.join_tree plan.fork,join_eq lt screen (tightPath_truth path),empty]
 exact ⟨t,⟨⟨_,_,_,run,fee⟩,ret,stack,iff_of_true z rfl⟩,
  stopped_post (out:=out) plan.fork cold rfl⟩
theorem pair (plan : AtPlan g (sub g b)) (nd : 0<g.dep)
  (start : Child.Start b g.dep g.seqn old.length g.cap s)
  (lt : old.length<g.cap) (magic : HasReciprocal s)
  (screen : runJ h (context rows) g.bits g.lo.tree g.hi.tree (9-g.dep) g.seqn e=out)
  (path : Child.tightFollow h (storage plan s old) s b g.dep g.seqn (9-g.dep) out)
  {tail : List Pick} (found : out.2.2.q=q::tail) : Done h rows g b (putJoin old e) s:=by
 have link : Child.Linked (sub g b) b g.dep g.seqn:=Child.sub_link _ _ _ _ _ _
 have valid (u : MachineState) (ok : Pending g s old true out.2.2 u):=ok.reserve nd lt magic
 obtain ⟨t,u,act,eq,live,_,sel,pos,write⟩ :=
  tightJoin_case start lt link screen path found valid
 unfold Done
 rw [plan.fits.join_tree plan.fork]
 refine ⟨t,act,?_⟩
 change Post g _ _ _ (watch h (nextM (context rows)
  (.join (sub g b).bits g.cap g.lo.tree g.hi.tree) (9-g.dep) g.seqn (putJoin old e)))
 rw [eq]
 exact join_post (out:=out) nd plan live lt sel pos _ write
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
attribute [local irreducible] watch nextM context Fill.go Fill.save96 Child.jump runJ
theorem joined (nd : 0<g.dep) (depth : DepthN g b) (fork : g.terminal=false)
  (cur : Stock s true g (putJoin old e))
  (start : Child.Start b g.dep g.seqn old.length g.cap s)
  (lt : old.length<g.cap) (magic : HasReciprocal s) (table : ResultRows .key s 0 412 rows)
  (il : Works h rows g.lo) (ir : Works h rows g.hi) : Done h rows g b (putJoin old e) s:=by
 have plan:=AtPlan.nested cur.head.fits fork depth.frame
 have path:=enter depth plan cur start lt magic table il ir
 generalize eq : runJ h (context rows) g.bits g.lo.tree g.hi.tree (9-g.dep) g.seqn e=out at path
 cases found : out.2.2.q with
 | nil=>exact no_pair plan start lt eq path found
 | cons q tail=>exact pair plan nd start lt magic eq path found
theorem all_steps (h : Hash) (rows : List Node) (g : Stem) : Works h rows g:=by
 generalize eq : g.remaining=n
 induction n using Nat.strong_induction_on generalizing g with
 | h n ih =>
   intro b s z nd depth cur start magic table
   rcases lt_or_eq_of_le start.le with lt | full
   · cases cur with
     | lone leaf hdr entries=>exact terminal_call leaf hdr entries nd start lt magic table
     | @branch g old e fork hdr links usable left right =>
       rw [putJoin,values,List.length_map] at start lt
       have len : g.lo.remaining<n:=by have:=hdr.fits.recur fork;omega
       exact joined (e:=e) nd depth fork (.branch fork hdr links usable left right)
         start lt magic table (ih _ len g.lo rfl) (ih _ len g.hi rfl)
   · exact full_call cur start full
theorem root_next (h : Hash) (rows : List Node) (a : MachineState) (magic : HasReciprocal a)
  (table : ResultRows .key a 0 412 rows) :
  Fill.Next (storage AtPlan.top a []) h (context rows) (side 0) (side 1) 9 0 (rootSP .key):=by
 have il:=all_steps h rows Stem.top.lo
 have ir:=all_steps h rows Stem.top.hi
 have l : Stem.top.lo.tree=side 0:=correspondence (by decide : 7+1=8) 0
 have r : Stem.top.hi.tree=side 1:=correspondence (by decide : 7+1=8) 1
 rw [←l,←r]
 exact two_calls AtPlan.top Depth.top magic table il ir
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
attribute [local irreducible] Fill.newRoot fillArg afterFiveRows front side context
 watch batchM nextM picked play Fill.go
def topStore (t : MachineState):=storage AtPlan.top (Fill.newRoot t) []
theorem run (h : Hash) (pre : KeyPrepared s rows) (inst : Installed .key s t rows)
  (entry : Root.Entry (fillArg t)) (key : HasReciprocal (Fill.newRoot t)) :
  Fill.FilledRoot (topStore t) h rows (fillArg t) :=
 Fill.run_root pre inst entry (storage_start pre inst entry)
  (root_next h rows _ key ((new_stable entry).table inst.rows))
def BatchOnly : Prop :=
 ∀ (h : Hash) (rows : List Node),
  let e:=(front h rows).2.2
  let left:=watch h (batchM (context rows) (side 0) 8 0 e.l)
  let right:=watch h (batchM (context rows) (side 1) 8 1 e.r)
  ∀ v,e.q=[]→ ReturnAt v 6304→ v.getReg .x10=0→ HasReciprocal v→
   ResultRows .key v 0 412 rows→
   Stock v false Stem.top.lo e.l→ Stock v false Stem.top.hi e.r→
   ∃ u t i d b j f k,
    Walk keygenImage h (batchLeft v) u left.1 i d b∧ReturnAt u 6320 ∧
    Walk keygenImage h (batchRight u) t right.1 j f k∧Fallback t left.2.2 right.2.2 ∧
    d+f ≤ 33992696904
theorem only_batch (work : BatchOnly) (h : Hash) (inst : Installed .key s t rows)
  (entry : Root.Entry (fillArg t)) (key : HasReciprocal (Fill.newRoot t)) :
  Fill.Batches (topStore t) h rows:=by
 intro v empty ret no cold
 change Pending Stem.top (Fill.newRoot t) [] false (front h rows).2.2 v at cold
 exact work h rows v empty ret no (cold.far.magic key)
  (cold.far.table ((new_stable entry).table inst.rows)) cold.left cold.right
theorem reduce (work : BatchOnly) : Request.WithLiteral:=by
 intro h rows s t pre inst entry key
 exact ⟨topStore t,storage_start pre inst entry,
  root_next h rows _ key ((new_stable entry).table inst.rows),only_batch work h inst entry key⟩
theorem certified (work : BatchOnly) :
  Assembly.GenSimulation ∧ ∀ sk,Fast keygenImage (.keygen sk) :=
 Request.certified (reduce work)
end A156.KG.Resident
end
section
namespace A156.KG.Complete
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root A156.KG.Child
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
attribute [local irreducible] Fill.newRoot fillArg afterFiveRows front side context
 watch batchM nextM picked play Fill.go
structure AtFork (rows : List Node) (e : Half) (s : MachineState) : Prop where
 empty : e.q=[]
 ret : ReturnAt s 6304
 zero : s.getReg .x10=0
 literal : HasReciprocal s
 table : ResultRows .key s 0 412 rows
 mask : cursorField s 1 3=small 524287
 left : Stock s false Stem.top.lo e.l
 right : Stock s false Stem.top.hi e.r
theorem fork (empty : e.q=[]) (ret : ReturnAt s 6304) (zero : s.getReg .x10=0)
  (key : HasReciprocal a) (rs : ResultRows .key a 0 412 rows)
  (cur : Pending Stem.top a [] false e s) : AtFork rows e s :=
 ⟨empty,ret,zero,cur.far.magic key,cur.far.table rs,cur.head.mask,cur.left,cur.right⟩
def FinishBoth (h : Hash) (rows : List Node) (e : Half) (s : MachineState) :=
 let left:=watch h (batchM (context rows) (side 0) 8 0 e.l)
 let right:=watch h (batchM (context rows) (side 1) 8 1 e.r)
 ∃ u t i d b j f k,
  Walk keygenImage h (batchLeft s) u left.1 i d b∧ReturnAt u 6320 ∧
  Walk keygenImage h (batchRight u) t right.1 j f k∧Fallback t left.2.2 right.2.2 ∧
  d+f ≤ 33992696904
def ForBatches : Prop :=
 ∀ (h : Hash) (rows : List Node) (v : MachineState),
  let e:=(front h rows).2.2
  AtFork rows e v→ FinishBoth h rows e v
theorem adapt (work : ForBatches) (h : Hash) (inst : Installed .key s t rows)
  (entry : Root.Entry (fillArg t)) (key : HasReciprocal (Fill.newRoot t)) :
  Fill.Batches (topStore t) h rows:=by
 intro v empty ret zero cold
 exact work h rows v (fork empty ret zero key ((new_stable entry).table inst.rows) cold)
theorem reduce (work : ForBatches) : Request.WithLiteral:=by
 intro h rows s t pre inst entry key
 exact ⟨topStore t,storage_start pre inst entry,
  root_next h rows _ key ((new_stable entry).table inst.rows),adapt work h inst entry key⟩
theorem certified (work : ForBatches) :
  Assembly.GenSimulation ∧ ∀ sk,Fast keygenImage (.keygen sk) :=
 Request.certified (reduce work)
end A156.KG.Complete
end
section
namespace A156.KG.Complete
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root A156.KG.Child
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
def lookupFee (n : Nat):=512+28*(3*n)
def filterFee (n : Nat):=64+18*(3*n)
def joinFee (n x y : Nat) :=
 5000+200*(x+1)*(y+1)+n*(2*lookupFee n+filterFee n)
def tipFee:=40000
def fee : Tr→ Nat
 | .tip _=>tipFee
 | .join _ n l r=>fee l + fee r + joinFee n l.cap r.cap
theorem total_fee : fee (side 0)+fee (side 1)=30986074032:=by decide +kernel
theorem under_goal : fee (side 0)+fee (side 1)≤33992696904:=by rw [total_fee];decide
theorem rank_cut (g : Stem) : g.lo.off ≤ g.stop:=by
 change g.off + increase _ _ ≤ g.off + Install.total increase g.remaining _ _
 cases g.remaining <;> rw [Install.total]
 split <;> omega
theorem rank_positive (g : Stem) : g.off ≤ g.lo.off:=Nat.le_add_right _ _
theorem rank_lower (g : Stem) : g.off ≤ g.stop:=Nat.le_add_right _ _
theorem rank_left (g : Stem) : g.lo.stop ≤ g.hi.stop:=Nat.le_add_right _ _
theorem rank_room (ok : g.Fits) (nd : 0<g.dep) : g.off+g.cap=g.lo.off∧g.off+g.cap≤67870:=by
 have eq : g.off+g.cap=g.lo.off:=by
  change g.off+g.cap=g.off+increase g.dep g.seqn
  rw [increase,if_neg (Nat.ne_of_gt nd)];rfl
 exact ⟨eq,eq.le.trans ((rank_cut g).trans ok.ranks)⟩
theorem reserve_join (ok : g.Fits) (nd : 0<g.dep) (branch : g.terminal=false) :
  g.base+3*g.cap=g.lo.base∧g.base+3*g.cap≤197430:=by
 have eq : g.base+3*g.cap=g.lo.base:=by
  change _=g.base+reserve g.dep g.seqn
  have z : Install.leafAt g.dep g.seqn≠true:=by change g.terminal≠true;rw [branch];decide
  rw [reserve,increase,if_neg (Nat.ne_of_gt nd),if_neg z];rfl
 exact ⟨eq,eq.le.trans (g.cut.trans ok.entries)⟩
end A156.KG.Complete
end
section
namespace A156.KG.Complete
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root A156.KG.Child
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
def ptr (use_ : Bool) (k : Nat) : Word :=
 if use_ then Root.addr k else word (8718816+4*k)
def tag (s : MachineState) (use_ : Bool) (k : Nat):=s.getWord32 (ptr use_ k)
def rowOf (g : Stem) (i : Nat):=g.base ≤ i∧i < g.lo.base
structure Line (g : Stem) (s : MachineState) (use_ : Bool) (xs : List Node) : Prop where
 cap : xs.length≤g.cap
 data : ∀ j x,xs[j]?=some x→
  ∃ i,rowOf g i∧tag s use_ (g.off+j)=small i∧Rec s (word i) x
structure Built (g : Stem) (s : MachineState) (z : St) (raw : List Node) (xs : List VT) : Prop where
 ok : g.Fits
 deep : 0<g.dep
 keep : Child.stores s g.base (values z)
 old : (values z).length≤g.cap
 offset : cursorField s g.code 6=small g.off
 f : cursorField s g.code 9=small raw.length
 c : cursorField s g.code 10=small xs.length
 discovery : Line g s false raw
 usable : Line g s true (xs.map VT.val)
theorem fits_id (ok : g.Fits) (r : rowOf g i) : i<197430 :=
 lt_of_lt_of_le r.2 (g.cut.trans ok.entries)
theorem extend_id (ok : i<197430) : (small i).zeroExtend 64=word i:=by
 apply BitVec.eq_of_toNat_eq
 unfold small word
 rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
 omega
theorem Built.use_bound (r : Built g s z raw X) : X.length≤g.cap:=by
 have:=r.usable.cap
 rwa [List.length_map] at this
theorem Built.segment (r : Built g s z raw X) : Root.Segment s g.off X:=by
 have h:=(rank_room r.ok r.deep).2
 have:=r.use_bound
 refine ⟨by omega,?_⟩
 intro j x get
 obtain ⟨i,bound,eq,v⟩:=r.usable.data j x.val (by rw [List.getElem?_map,get,Option.map_some])
 change s.getWord32 (Root.addr (g.off+j))=small i at eq
 rw [which,eq,extend_id (fits_id r.ok bound)]
 exact v
structure Away (g : Stem) (s t : MachineState) : Prop where
 cursor : ∀ i j,i<512→ j<11→ ¬Below g.code i→ cursorField t i j=cursorField s i j
 slots : ∀ i j,i<197430→ j<32→ i<g.base∨g.finish ≤ i→ t.getMem (atRec i j)=s.getMem (atRec i j)
 arrays : ∀ use_ k,k<67870→ k<g.off∨g.stop ≤ k→ tag t use_ k=tag s use_ k
 low : ∀ v : Word,v.toNat<2107048→ t.getMem v=s.getMem v
 high : ∀ v : Word,16775760≤v.toNat→ t.getMem v=s.getMem v
structure View (g : Stem) (s t : MachineState) : Prop where
 part : Same g s t
 records : ∀ i x,rowOf g i→ Rec s (word i) x→ Rec t (word i) x
 lists : ∀ use_ k,g.off ≤ k→ k<g.lo.off→ tag t use_ k=tag s use_ k
theorem View.same (g : Stem) (mem : t.mem=s.mem) : View g s t :=
 ⟨Same.stable _ (StableMem.same mem),fun _ _ _ r=>recSame r mem,
  fun _ _ _ _=>by simp only [tag,MachineState.getWord32,MachineState.getMem,mem]⟩
theorem Line.transfer (r : Line g s use_ raw) (view : View g s t)
  (ok : g.Fits) (nd : 0<g.dep) : Line g t use_ raw:=by
 refine ⟨r.cap,?_⟩
 intro j x get
 obtain ⟨i,h,eq,val⟩:=r.data j x get
 have:=(List.getElem?_eq_some_iff.mp get).1
 have:=r.cap
 have:=(rank_room ok nd).1
 exact ⟨i,h,(view.lists _ _ (Nat.le_add_right _ _) (by omega)).trans eq,view.records i x h val⟩
theorem Built.transfer (r : Built g s z raw X) (v : View g s t) : Built g t z raw X:=by
 have cur (j : Nat) (h : j<11):=v.part.slots _ _ r.ok.lt h (Below.reflZ _)
 refine ⟨r.ok,r.deep,?_,r.old,(cur 6 (by decide)).trans r.offset,(cur 9 (by decide)).trans r.f,
   (cur 10 (by decide)).trans r.c,r.discovery.transfer v r.ok r.deep,r.usable.transfer v r.ok r.deep⟩
 intro j x get
 have:=(List.getElem?_eq_some_iff.mp get).1
 have:=r.old
 have:=(r.ok.own r.deep).1
 exact v.records _ _ ⟨Nat.le_add_right _ _,by omega⟩ (r.keep _ _ get)
end A156.KG.Complete
end
section
namespace A156.KG.Complete
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root A156.KG.Child
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
variable {other : Stem}
structure Separate (g other : Stem) : Prop where
 cells : ∀ i,Below other.code i→ ¬Below g.code i
 banks : other.finish≤g.base∨g.finish≤other.base
 ranks : other.stop≤g.off∨g.stop≤other.off
theorem Separate.sides (g : Stem) : Separate g.lo g.hi:=by
 refine ⟨?_,.inr le_rfl,.inr le_rfl⟩
 intro i right left
 rw [g.lo_code] at left
 rw [g.hi_code] at right
 exact Below.neZ g.pos left right
theorem Separate.swap (r : Separate g other) : Separate other g :=
 ⟨fun _ x y=>r.cells _ y x,r.banks.symm,r.ranks.symm⟩
theorem Away.view (m : Away g s t) (sep : Separate g other) (ok : other.Fits) :
   View other s t:=by
 have a:=sep.banks
 have b:=sep.ranks
 have f:=other.cut
 have z:=rank_cut other
 refine ⟨⟨fun _ _ hi hj on_=>m.cursor _ _ hi hj (sep.cells _ on_),?_⟩,?_,?_⟩
 · intro k lo hi
   exact Keeps.from_words fun hk _ hj=>m.slots _ _ hk hj (by omega)
 · intro i y contact old
   have h:=fits_id ok contact
   obtain ⟨l,r⟩:=contact
   exact immutable_value h old (fun j hj=>m.slots _ _ h (by omega) (by omega))
 · intro use_ k lo hi
   have:=ok.ranks
   exact m.arrays use_ k (by omega) (by omega)
theorem Away.trans (w : Away g s t) (p : Away g t u) : Away g s u :=
 ⟨fun _ _ hi hj ne=>(p.cursor _ _ hi hj ne).trans (w.cursor _ _ hi hj ne),
  fun _ _ hi hj ne=>(p.slots _ _ hi hj ne).trans (w.slots _ _ hi hj ne),
  fun _ _ hi ne=>(p.arrays _ _ hi ne).trans (w.arrays _ _ hi ne),
  fun _ h=>(p.low _ h).trans (w.low _ h),fun _ h=>(p.high _ h).trans (w.high _ h)⟩
theorem Away.stable (g : Stem) (m : StableMem s t) : Away g s t:=by
 refine ⟨fun _ _ hi hj _=>m.cursor hi hj,fun _ _ hi hj _=>m.entry hi hj,
  ?_,fun _ h=>m _ (.inl (by omega)),fun _ h=>m _ (.inr h)⟩
 intro use_ k hk _
 unfold tag MachineState.getWord32
 rw [m _ (Or.inl ?_)]
 cases use_ <;> simp only [ptr,Root.addr,word,if_true,Bool.false_eq_true,if_false,
  alignToDword_toNat,BitVec.toNat_ofNat] <;> omega
theorem Away.table (m : Away g s t) (src : ResultRows .key s 0 412 rows) :
  ResultRows .key t 0 412 rows:=transferRows src m.low
theorem Away.literal (m : Away g s t) (src : HasReciprocal s) : HasReciprocal t :=
 (m.high _ (by decide : 16775760≤(16777136#64).toNat)).trans src
theorem Away.saved (m : Away g s t) (old : Table.Saved s) : Table.Saved t :=
 ⟨(m.high 16775776 (by decide)).trans old.pair,(m.high 16776904 (by decide)).trans old.ret,
   (m.high 16777128 (by decide)).trans old.abi⟩
theorem Away.parent (m : Away g s t) (ok : other.Fits) (ord : other.code<g.code)
  (cut : other.lo.base ≤ g.base) : Parent other s t:=by
 refine ⟨fun _ hj _=>m.cursor _ _ ok.lt hj (fun r=>(Nat.not_le.mpr ord) r.geZ),?_⟩
 intro k _ hi
 exact Keeps.from_words fun hk _ hj=>m.slots _ _ hk hj (.inl (lt_of_lt_of_le hi cut))
theorem Away.left (m : Away g.lo s t) (ok : g.Fits) (fork : g.terminal=false) :
   Away g s t:=by
 have:=ok.last fork
 have:=g.lower
 have:=g.to_left
 have:=rank_positive g
 have:=rank_left g
 refine ⟨?_,fun _ _ hi hj h => m.slots _ _ hi hj (by omega),
   fun _ _ hi h=>m.arrays _ _ hi (by omega),m.low,m.high⟩
 intro k j hk hj off
 apply m.cursor _ _ hk hj
 rw [g.lo_code]
 exact fun h=>off (Below.upZ (e:=0) (by decide) h)
theorem Away.right (m : Away g.hi s t) (ok : g.Fits) (fork : g.terminal=false) :
   Away g s t:=by
 have:=ok.last fork
 have x : g.base≤g.hi.base:=g.lower.trans g.lo.begin_le
 have y : g.off≤g.hi.off:=(rank_positive g).trans (rank_lower g.lo)
 refine ⟨?_,fun _ _ hi hj h => m.slots _ _ hi hj (by omega),
   fun _ _ hi h=>m.arrays _ _ hi (by omega),m.low,m.high⟩
 intro k j hk hj off
 apply m.cursor _ _ hk hj
 rw [g.hi_code]
 exact fun h=>off (Below.upZ (e:=1) (by decide) h)
end A156.KG.Complete
end
section
namespace A156.KG.Complete
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root A156.KG.Child
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
structure Frame (g : Stem) (b : Nat) : Prop where
 stack : 15704888+160+320*g.remaining≤b
 align : b%8=0
 high : b+320≤16775760
theorem Frame.lower (f : Frame g b) : 15704888+160≤b:=by have:=f.stack;omega
theorem Frame.down (f : Frame g b) (ok : g.Fits) (branch : g.terminal=false) :
  Frame g.lo (b-320)∧Frame g.hi (b-320):=by
 have bound:=f.stack
 rw [ok.recur branch] at bound
 have:=f.high
 have:=f.align
 have next : Frame g.lo (b-320):=⟨by omega,by omega,by omega⟩
 exact ⟨next,⟨next.stack,next.align,next.high⟩⟩
structure Args (g : Stem) (b : Nat) (s : MachineState) : Prop where
 pc : s.pc=word 7912
 sp : s.getReg .x2=word (b+320)
 id : s.getReg .x10=word g.code
def KeepStack (b : Nat) (s t : MachineState) :=
 ∀ w : Word,b+320≤w.toNat→ t.getMem w=s.getMem w
abbrev Output:=Paid.Log × List Node × List VT
def runBatch (h : Hash) (rows : List Node) (g : Stem) (z : St) : Output :=
 watch h (batchM (context rows) g.tree (9-g.dep) g.seqn z)
def Delivered (h : Hash) (g : Stem) (b : Nat) (s : MachineState) (z : St) (out : Output) :=
 ∃ t n c d,Walk keygenImage h s t out.1 n c d∧c≤fee g.tree∧Return s t ∧
  KeepStack b s t∧Away g s t∧Built g t z out.2.1 out.2.2
def Task (h : Hash) (rows : List Node) (g : Stem) :=
 ∀ b s z,0<g.dep→ Frame g b→ Args g b s→ Stock s false g z→
  HasReciprocal s→ ResultRows .key s 0 412 rows→ Delivered h g b s z (runBatch h rows g z)
def Both := ∀ (h : Hash) (rows : List Node),Task h rows Stem.top.lo∧Task h rows Stem.top.hi
theorem back {i pc : Nat} (st : BatchArg s i pc) (p : Return s t) (m : Away g s t)
    (ret : retPC (word pc)=word pc) : ReturnAt t pc:=by
  refine ⟨⟨p.stack.trans st.stackEq,(p.saved 12 (by decide) (by decide)).trans st.left,
    (p.saved 11 (by decide) (by decide)).trans st.right⟩,m.saved st.save,?_⟩
  rw [p.pc,st.ra,ret]
theorem mask_left (m : Away Stem.top.lo s t) : cursorField t 1 3=cursorField s 1 3 :=
 m.cursor 1 3 (by decide) (by decide) (fun bl=>(show ¬2≤1 by decide) bl.geZ)
theorem mask_right (m : Away Stem.top.hi s t) : cursorField t 1 3=cursorField s 1 3 :=
 m.cursor 1 3 (by decide) (by decide) (fun bl=>(show ¬3≤1 by decide) bl.geZ)
theorem from_lists {z' : St} {ys : List Node}
    (ret : ReturnAt t 6332) (mask : cursorField t 1 3=small 524287)
    (a : Built Stem.top.lo t z raw X) (b : Built Stem.top.hi t z' ys Y) : Fallback t X Y :=
  ⟨ret.toPairBase,ret.pc,ret.save,⟨_,_,a.segment,b.segment,a.offset,b.offset,a.c,b.c,mask⟩,
    a.use_bound.trans a.ok.level.2,b.use_bound.trans b.ok.level.2⟩
end A156.KG.Complete
end
section
namespace A156.KG.Complete
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root A156.KG.Child
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
attribute [local irreducible] batchM watch context batchLeft batchRight
theorem topLeft : Stem.top.lo.tree=side 0:=correspondence (by decide : 7+1=8) 0
theorem topRight : Stem.top.hi.tree=side 1:=correspondence (by decide : 7+1=8) 1
theorem left_call (left : Task h rows Stem.top.lo) (a : AtFork rows e s) :
   let x:=watch h (batchM (context rows) (side 0) 8 0 e.l)
   ∃ t n c b,Walk keygenImage h (batchLeft s) t x.1 n c b∧c≤fee (side 0) ∧
     ReturnAt t 6320∧HasReciprocal t∧ResultRows .key t 0 412 rows ∧
     cursorField t 1 3=small 524287∧Built Stem.top.lo t e.l x.2.1 x.2.2 ∧
     Stock t false Stem.top.hi e.r:=by
 obtain ⟨_,args,mem⟩:=launchLeft a.ret a.zero
 have frame : Frame Stem.top.lo 16775440:=by constructor <;> decide
 have call : Args Stem.top.lo 16775440 (batchLeft s):=⟨args.pc,args.stackEq,args.side⟩
 have start:=StableMem.same mem
 have data:=a.left.move (Same.stable _ start)
 obtain ⟨t,n,c,b,path,limit,ret,_,move_,built⟩ :=
   left _ _ _ (by decide) frame call data (by unfold HasReciprocal;exact (start _ (by decide)).trans a.literal)
     (start.table a.table)
 have total:=(Away.stable _ start).trans move_
 have y:=a.right.move (total.view (Separate.sides _) a.right.head.fits).part
 rw [←topLeft]
 exact ⟨t,n,c,b,path,limit,back args ret move_ (by decide),total.literal a.literal,
   total.table a.table,(mask_left total).trans a.mask,built,y⟩
theorem right_call (right : Task h rows Stem.top.hi) (ret : ReturnAt s 6320)
   (magic : HasReciprocal s) (table : ResultRows .key s 0 412 rows)
   (mask : cursorField s 1 3=small 524287) (left : Built Stem.top.lo s e.l raw X)
   (old : Stock s false Stem.top.hi e.r) :
   let y:=watch h (batchM (context rows) (side 1) 8 1 e.r)
   ∃ t n c b,Walk keygenImage h (batchRight s) t y.1 n c b∧c≤fee (side 1) ∧
     Fallback t X y.2.2:=by
 obtain ⟨_,args,mem⟩:=launchRight ret
 have frame : Frame Stem.top.hi 16775440:=by constructor <;> decide
 have call : Args Stem.top.hi 16775440 (batchRight s):=⟨args.pc,args.stackEq,args.side⟩
 have start:=StableMem.same mem
 have data:=old.move (Same.stable _ start)
 obtain ⟨t,n,c,b,path,limit,ret,_,move_,built⟩ :=
   right _ _ _ (by decide) frame call data (by unfold HasReciprocal;exact (start _ (by decide)).trans magic)
     (start.table table)
 have total:=(Away.stable _ start).trans move_
 have x:=left.transfer (total.view (Separate.sides _).swap left.ok)
 rw [←topRight]
 exact ⟨t,n,c,b,path,limit,from_lists (back args ret move_ (by decide))
   ((mask_right total).trans mask) x built⟩
theorem for_batches (ok : Both) : ForBatches:=by
 intro h rows s e ready
 obtain ⟨l,r⟩:=ok h rows
 obtain ⟨u,i,d,b,L,lim,ret,key,rs,m,x,old⟩:=left_call l ready
 obtain ⟨t,j,f,k,R,lim',pair⟩:=right_call (e:=e) r ret key rs m x old
 exact ⟨u,t,i,d,b,j,f,k,L,ret,R,pair,(Nat.add_le_add lim lim').trans under_goal⟩
theorem both_sufficient (ok : Both) :
  Assembly.GenSimulation ∧ ∀ sk,Fast keygenImage (.keygen sk) :=
 Complete.certified (for_batches ok)
end A156.KG.Complete
end
section
namespace A156.KG.Complete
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
  0xec010113, 0x12113c23, 0x12813823, 0x12913423, 0x13213023, 0x11313c23, 0x11413823, 0x11513423,
  0x11613023, 0x0f713c23, 0x0f813823, 0x0f913423, 0x0fa13023, 0x0db13c23, 0x02051593, 0x00b00613,
  0x02261613, 0x02c5b633, 0x008096b7, 0xd6868413, 0x00c40b33, 0x008b2603, 0x0205da93, 0x1a060663,
  0x02c00513, 0x02aa85b3, 0x00b40733, 0x01c72503, 0x01072603, 0x34c57463, 0x01c70693, 0x01070713,
  0x00809637, 0xd6860613, 0x00b605b3, 0x00458793, 0x01458813, 0x01800893, 0x002005b7, 0x00858313,
  0x000035b7, 0x3005839b, 0x002025b7, 0x01000637, 0xfb063e03, 0x6a858e93, 0x09c00f13, 0xfff00f93,
  0x00050493, 0x000b2503, 0x0007a583, 0x00153613, 0x00159293, 0xfff60613, 0x09c67613, 0x00c28633,
  0x02061293, 0x0202d293, 0x031282b3, 0x005302b3, 0x00160613, 0x02061613, 0x02065613, 0x03160633,
  0x00c30633, 0x0002b403, 0x0082b903, 0x0102b283, 0x01063983, 0x00063a03, 0x00863603, 0x0012f293,
  0x00199993, 0x0029f993, 0x0059e2b3, 0x02829293, 0x03459593, 0x0245d593, 0x03b51513, 0x01f55513,
  0x03949993, 0x0189d993, 0x01356533, 0x00b56533, 0x00756533, 0x00a2e533, 0x04a13c23, 0x06013023,
  0x06813423, 0x07213823, 0x07413c23, 0x08c13023, 0x08013423, 0x08013823, 0x05810513, 0x04000593,
  0x03810613, 0x00000293, 0x00000073, 0x0006a583, 0x00082283, 0x0015851b, 0x00a6a023, 0x005585b3,
  0x04813603, 0x02059593, 0x01b5d593, 0x00be85b3, 0x00265413, 0x03c43433, 0x00145413, 0x04013903,
  0x03e40433, 0x4086063b, 0x03813403, 0x00891913, 0x00895913, 0x03861613, 0x00c96633, 0x0085b023,
  0x00072403, 0x00c5b423, 0x0005b823, 0x0095ac23, 0x01f5ae23, 0x00050493, 0xec8566e3, 0x00a285bb,
  0x1cb2ea63, 0x4140006f, 0x03613823, 0x0015149b, 0x00048513, 0x00000097, 0xdec080e7, 0x00148513,
  0x00000097, 0xde0080e7, 0x02049493, 0x0204d493, 0x02c00593, 0x00913023, 0x02b48a33, 0x01413823,
  0x01440a33, 0x024a2503, 0x050a2603, 0x40a006bb, 0x01513c23, 0x02ba85b3, 0x00b13423, 0x3ed61c63,
  0x00809537, 0xd6850593, 0x01013603, 0x00c58633, 0x02862503, 0x01813703, 0x3a050063, 0x00000a93,
  0x00000993, 0x00813b03, 0x01658b33, 0x010b0b13, 0x02860613, 0x02c13423, 0x02c00613, 0x00013683,
  0x02c686b3, 0x00d586b3, 0x01868693, 0x02d13023, 0x02c70633, 0x00c585b3, 0x00c58c93, 0x01858d13,
  0x0080e5b7, 0x56858d93, 0x002025b7, 0x6a858413, 0x0140006f, 0x02813503, 0x00052503, 0x001a8a9b,
  0x20aafc63, 0x000b2583, 0x20b9f863, 0x054a2583, 0xfe0586e3, 0x02013503, 0x00052503, 0x01550533,
  0x02051513, 0x01e55513, 0x00ad8533, 0x00056503, 0x00000c13, 0x0005049b, 0x00551513, 0x00a40bb3,
  0x00c0006f, 0x001c0c1b, 0xfabc76e3, 0x000b2503, 0xfaa9f2e3, 0x044a2503, 0x00ac0533, 0x02051513,
  0x01e55513, 0x00ad8533, 0x00056903, 0x000bb503, 0x00591613, 0x00c40633, 0x00063603, 0x000ce683,
  0x00a64533, 0x00d57533, 0xfa051ee3, 0x0009091b, 0x03013503, 0x00048593, 0x00090613, 0x00001097,
  0x918080e7, 0x02051593, 0x01b5d593, 0x000d2603, 0x00b405b3, 0x0125ae23, 0x0095ac23, 0x01360633,
  0x0019899b, 0x02061613, 0x054a2583, 0x01e65613, 0x00cd8633, 0x00a62023, 0xf6dff06f, 0x00809637,
  0xd6860613, 0x00b605b3, 0x0145a283, 0x00a285bb, 0x24b2f463, 0x00000613, 0x02c00693, 0x02da86b3,
  0x00809737, 0xd6870713, 0x00d70333, 0x01832703, 0x02430693, 0x02029393, 0x0203d893, 0x02059793,
  0x0207d793, 0x02830813, 0x02432283, 0x00188313, 0x01b3de13, 0x002023b7, 0x6a838393, 0x007e0e33,
  0x010e0e13, 0x00851eb7, 0x9e0e8e93, 0x0080ef37, 0x568f0f13, 0x0140006f, 0x00188f9b, 0x00188893,
  0x00160613, 0x0bf58663, 0x00000f93, 0x00e28433, 0x00128293, 0x02041413, 0x01e45413, 0x008e8433,
  0x01142023, 0x00589413, 0x00838433, 0x00060493, 0x000e0913, 0x00030993, 0x00050a13, 0x0200006f,
  0x00f9bfb3, 0x001fcf93, 0xfffa0a1b, 0x00198993, 0x02090913, 0xfff48493, 0x020a0663, 0xfe0482e3,
  0xff093a83, 0x00043b03, 0xfd6a9ce3, 0xff893a83, 0x00843b03, 0xfd6a96e3, 0x00093a83, 0x01043b03,
  0xfd6a90e3, 0x001fff93, 0xf60f88e3, 0x00082f83, 0x001f8413, 0x00882023, 0x00ef8fb3, 0x020f9f93,
  0x01efdf93, 0x01ff0fb3, 0x011fa023, 0xf4dff06f, 0x0056a023, 0x1240006f, 0x01813583, 0x10098e63,
  0x02c00513, 0x02a58533, 0x008095b7, 0xd6858593, 0x00a587b3, 0x0147e383, 0x01c7a503, 0x00000593,
  0x0187a603, 0x007506bb, 0x02069713, 0x02075713, 0x02878793, 0x02099993, 0x0209d813, 0x00138893,
  0x00539313, 0x002022b7, 0x6a828293, 0x00530333, 0x01030313, 0x0003839b, 0x0080ee37, 0x568e0e13,
  0x00100e93, 0x02c0006f, 0x0007af83, 0x001f8413, 0x0087a023, 0x00cf8fb3, 0x020f9f93, 0x01efdf93,
  0x01fe0fb3, 0x01efa023, 0x00158593, 0x09058663, 0x00b60f33, 0x020f1f13, 0x01ef5f13, 0x01ee0f33,
  0x000f6f03, 0xfcd3f2e3, 0x00000f93, 0x005f1413, 0x00828433, 0x41e004b3, 0x00030913, 0x00088993,
  0x00050a13, 0x01c0006f, 0x00e9bfb3, 0x001fcf93, 0xfffa0a1b, 0x00198993, 0x02090913, 0x020a0863,
  0x01348ab3, 0xffda82e3, 0xff093a83, 0x00043b03, 0xfd6a9ce3, 0xff893a83, 0x00843b03, 0xfd6a96e3,
  0x00093a83, 0x01043b03, 0xfd6a90e3, 0x001fff93, 0xf40f9ce3, 0xf75ff06f, 0x13813083, 0x13013403,
  0x12813483, 0x12013903, 0x11813983, 0x11013a03, 0x10813a83, 0x10013b03, 0x0f813b83, 0x0f013c03,
  0x0e813c83, 0x0e013d03, 0x0d813d83, 0x14010113, 0x00008067, 0x00000b93, 0x00813683, 0x00d40433,
  0x02440c13, 0x024a0c93, 0x008095b7, 0xd6858593, 0x00d586b3, 0x01068d13, 0x01013703, 0x00e585b3,
  0x01858593, 0x02b13423, 0x00c68913, 0x01868693, 0x02d13023, 0x000c2583, 0x008516b7, 0x9e068b13,
  0x002026b7, 0x6a868993, 0x0180006f, 0x000ca503, 0x050a2603, 0x001b8b9b, 0x00a606bb, 0xbadbf2e3,
  0x000d2683, 0xb8d5fee3, 0x001bf693, 0x001bda9b, 0x0e069263, 0xfcaafce3, 0x00200513, 0xfcabe8e3,
  0x050a2503, 0xfc0504e3, 0x02813503, 0x00052503, 0x00000493, 0xfffa8613, 0x01550533, 0x02051513,
  0x01e55513, 0x00ab0533, 0x00056503, 0x002ab693, 0xfff68693, 0x00c6f433, 0x00050a9b, 0x00551513,
  0x00a98db3, 0x000d2503, 0xf8a5f2e3, 0x044a2503, 0x00a48533, 0x02051513, 0x01e55513, 0x00ab0533,
  0x00056603, 0x000db503, 0x00561693, 0x00d986b3, 0x0006b683, 0x00096703, 0x00a6c533, 0x00e57533,
  0x04051063, 0x0006061b, 0x03013503, 0x000a8593, 0x00000097, 0x524080e7, 0x000c2603, 0x02013583,
  0x0005a683, 0x0016059b, 0x00bc2023, 0x00d60633, 0x02061613, 0x01e65613, 0x00cb0633, 0x00a62023,
  0xf09406e3, 0x050a2503, 0x0014849b, 0xf6a4ece3, 0xefdff06f, 0xeecafce3, 0x000ca503, 0xee0508e3,
  0x044a2503, 0x01550533, 0x02051513, 0x01e55513, 0x00ab0533, 0x00056503, 0x00000d93, 0x0005049b,
  0x00551513, 0x00a98433, 0x000d2503, 0xeca5f0e3, 0x02813503, 0x00052503, 0x00ad8533, 0x02051513,
  0x01e55513, 0x00ab0533, 0x00056503, 0x00551613, 0x00c98633, 0x00063603, 0x00043683, 0x00096703,
  0x00c6c633, 0x00e67633, 0x04061063, 0x0005059b, 0x03013503, 0x00048613, 0x00000097, 0x45c080e7,
  0x000c2603, 0x02013583, 0x0005a683, 0x0016059b, 0x00bc2023, 0x00d60633, 0x02061613, 0x01e65613,
  0x00cb0633, 0x00a62023, 0xe5ba82e3, 0x000ca503, 0x001d8d9b, 0xf6adeae3, 0xe35ff06f]
theorem page : CodeAt keygenImage (word 7912) machine := by
  have e : machine = Site.key.chunk 7912 543 := by unfold machine; rfl
  refine ⟨by decide,by decide,by decide,?_⟩
  rw [e]
  exact List.take_prefix ..
def cut (p : Nat) := machine.drop ((p-7912)/4)
def placed (p : Nat) := 7912 ≤ p ∧ p<10084 ∧ p%4=0
theorem placed.atPC {p : Nat} (a : placed p) : CodeAt keygenImage (word p) (cut p) := by
  have len : machine.length = 543 := rfl
  have cap : (cut p).length ≤ 543 := by unfold cut;rw [List.length_drop];omega
  unfold placed at a
  have pc : (word p).toNat = p := by rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega,by omega,by omega,?_⟩
  rw [pc,show (p-4096)/4 = ((word 7912).toNat-4096)/4 + (p-7912)/4 by
    rw [show (word 7912).toNat=7912 by rfl];omega,← List.drop_drop]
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
end A156.KG.Complete
end
section
namespace A156.KG.Complete
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root A156.KG.Child
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
shrincs_block b7912:=run 7912 21
shrincs_block b9472:=run 9472 15
def pro (s : MachineState):=b7912.res.toState s
def epi (s : MachineState):=b9472.res.toState s
structure Saved13 (b : Nat) (a s : MachineState) : Prop where
 sp : s.getReg .x2=word b
 saved : ∀ j,0<j→ j<14→ s.getMem (frameAt (b+208) j)=a.getReg (frameReg j)
theorem Frame.upper (f : Frame g b) : Room .key (b+208):=by
 have:=f.lower
 have:=f.align
 exact ⟨by omega,by omega,f.high⟩
theorem open_path (f : Frame g b) (arg : Args g b a) :
  Steps keygenImage a 21 24 (pro a):=by
 have ok:=f.upper.input arg.sp
 have valid : b7912.res.obligs a :=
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
  ok 11 (by decide),
  ok 12 (by decide),
  ok 13 (by decide)⟩
 exact block (by unfold placed;decide) b7912 arg.pc valid
theorem open_saved (f : Frame g b) (arg : Args g b a) : Saved13 b a (pro a):=by
 refine ⟨?_,?_⟩
 · change a.getReg .x2 + 0xfffffffffffffec0#64=word b
   rw [arg.sp,word,BitVec.ofNat_add,BitVec.add_assoc]
   exact BitVec.add_zero _
 · intro j lo hi
   have w : readMem {} (localKey j) b7912.res.st.mem=some (.reg (frameReg j),[]):=by
     interval_cases j <;> rfl
   have src : (localKey j).eval a=frameAt (b+208) j:=f.upper.minus arg.sp _ hi
   rw [←src]
   exact b7912.res.toState_getMem_of_read a w (by trivial)
theorem open_mem (f : Frame g b) (arg : Args g b a) (x : Word)
  (free : x.toNat<b+216∨b+320 ≤ x.toNat) : (pro a).getMem x=a.getMem x:=by
 have cells : b7912.res.st.mem.map Prod.fst = (List.range' 1 13).map localKey := by rfl
 apply Result.toState_getMem_frame
 intro kv elem
 have m:=List.mem_map_of_mem (f:=Prod.fst) elem
 rw [cells] at m
 obtain ⟨j,hj,e⟩:=List.mem_map.mp m
 rw [List.mem_range'] at hj
 have hi : j<14:=by omega
 rw [←e,show (localKey j).eval a=frameAt (b+208) j from f.upper.minus arg.sp _ hi]
 intro eq
 subst x
 rw [f.upper.addr hi] at free
 omega
theorem open_stable (f : Frame g b) (arg : Args g b a) : StableMem a (pro a):=by
 have:=f.high
 have:=f.lower
 exact fun x h=>open_mem f arg x (by omega)
theorem Saved13.off (h : Saved13 b a s) (j : Nat) :
  s.getReg .x2 + word (208+8*j)=frameAt (b+208) j:=by
 rw [h.sp,frameAt,word,word,word,← BitVec.ofNat_add,Nat.add_assoc]
theorem Saved13.read (h : Saved13 b a s) (j : Nat) (lo : 0<j) (hi : j<14) :
  (epi s).getReg (frameReg j)=a.getReg (frameReg j):=by
 have k : (epi s).getReg (frameReg j)=s.getMem (s.getReg .x2 + word (208+8*j)):=by
  interval_cases j <;> rfl
 rw [k,h.off,h.saved j lo hi]
theorem finish_exit (f : Frame g b) (arg : Args g b a) (old : Saved13 b a s)
   (pc : s.pc=word 9472) :
   Steps keygenImage s 15 15 (epi s)∧Return a (epi s)∧(epi s).mem=s.mem:=by
 have ok (j : Nat) (lo : j<14) :
     accessValid (s.getReg .x2 + word (208+8*j)) 8=true:=by
   rw [old.off];exact f.upper.valid lo
 have valid : b9472.res.obligs s :=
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
   ok 11 (by decide),
   ok 12 (by decide),
   ok 13 (by decide)⟩
 have p : (epi s).pc=retPC ((epi s).getReg (frameReg 13)):=by rfl
 have x2 : (epi s).getReg .x2=s.getReg .x2 + word 320:=rfl
 refine ⟨block (by unfold placed;decide) b9472 pc valid,⟨p.trans
   (congrArg retPC (old.read 13 (by decide) (by decide))),?_,old.read⟩,rfl⟩
 rw [x2,old.sp,arg.sp,word,word,word,BitVec.ofNat_add]
end A156.KG.Complete
end
section
namespace A156.KG.Complete
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root A156.KG.Child
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
variable {rd rs : Reg} {δ : Word} {kind : LoadKind}
theorem loadB (a : placed m) (code : Complete.raw m=some (.load kind rd rs δ,1))
   (pc : s.pc=word m) (atAddr : s.getReg rs + δ = v)
   (safe : accessValid v 4=true) (contents : s.getWord32 v=small n)
   (cap : n < 2^31) (lw : kind=.w∨kind=.wu) :
   Steps keygenImage s 1 1 (Fill.see s m rd n):=by
 have out : kind.read s v=word n:=by
   rcases lw with rfl | rfl
   · rw [LoadKind.read,contents];exact (smallWord n cap).1
   · rw [LoadKind.read,contents];exact (smallWord n cap).2
 have width : kind.width=4:=by rcases lw with rfl | rfl <;> rfl
 apply instruction a code pc
 rw [Micro.exec,atAddr,width,safe,if_pos rfl,out,pc,show word m + 4=word (m+4) by
   unfold word;rw [BitVec.ofNat_add];rfl]
 rfl
theorem readB (a : placed m) (code : Complete.raw m=some (.load .w rd rs (word (4*j)),1))
  (pc : s.pc=word m) (base : s.getReg rs=Child.ptr k) (hk : k<512) (hj : j<11)
  (contents : cursorField s k j=small n) (cap : n < 2^31) :
  Steps keygenImage s 1 1 (Fill.see s m rd n) :=
 loadB a code pc (by rw [base,field]) (access32 hk hj) contents cap (.inl rfl)
shrincs_block b8000:=run 8000 2
def branch (a : MachineState) (f : Nat):=b8000.res.toState (Fill.see (pro a) 7996 .x12 f)
structure Started (g : Stem) (b : Nat) (a s : MachineState) : Prop extends Saved13 b a s where
 pc : s.pc=(if g.terminal then word 8008 else word 8432)
 id : s.getReg .x10=word g.code
 cursor : s.getReg .x8=cursorBase .key
 slot : s.getReg .x21=word g.code
 address : s.getReg .x22=Child.ptr g.code
theorem pro_ptr (arg : Args g b a) (ok : g.Fits) :
  (pro a).getReg .x22=Child.ptr g.code:=by
 have eq : (pro a).getReg .x22 =
   rv64_mulhu (a.getReg .x10 <<< (32:Nat)) 188978561024#64 + cursorBase .key:=by rfl
 rw [eq,arg.id,Stem.code,ok.valid.scaled,BitVec.add_comm]
 rfl
theorem dispatch (f : Frame g b) (arg : Args g b a) (hdr : Head g a n) :
   ∃ s,Steps keygenImage a 24 27 s∧Started g b a s∧StableMem a s∧KeepStack b a s:=by
 have path:=open_path f arg
 have save:=open_saved f arg
 have stable:=open_stable f arg
 have ptr_:=pro_ptr arg hdr.fits
 let flag:=if g.terminal then 1 else 0
 have input : cursorField (pro a) g.code 2=small flag:=by
   rw [stable.cursor hdr.fits.lt (by decide),hdr.flag]
   unfold flag
   split <;> rfl
 have read:=readB (rd:=.x12) (rs:=.x22) (m:=7996) (n:=flag) (j:=2)
   (by unfold placed;decide) rfl rfl ptr_ hdr.fits.lt (by decide) input (by unfold flag;split <;> decide)
 have jump_ := block (s:=Fill.see (pro a) 7996 .x12 flag) (by unfold placed;decide) b8000 rfl
   (by trivial)
 have slot : (branch a flag).getReg .x21=((a.getReg .x10 <<< (32:Nat)) >>> (32:Nat)):=by rfl
 rw [arg.id,Stem.code,hdr.fits.valid.literal] at slot
 refine ⟨branch a flag,(path.trans read).trans jump_,
   ⟨⟨save.sp,save.saved⟩,?_,arg.id,rfl,slot,ptr_⟩,stable,fun x h=>open_mem f arg x (Or.inr h)⟩
 unfold flag
 split <;> rfl
end A156.KG.Complete
end
section
namespace A156.KG.Complete
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root A156.KG.Child
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
attribute [local irreducible] batchM watch context runBatch
structure Opened (g : Stem) (b : Nat) (s : MachineState) : Prop where
 pc : s.pc=(if g.terminal then word 8008 else word 8432)
 sp : s.getReg .x2=word b
 id : s.getReg .x10=word g.code
 cursor : s.getReg .x8=cursorBase .key
 slot : s.getReg .x21=word g.code
 address : s.getReg .x22=Child.ptr g.code
def Held (b : Nat) (s t : MachineState) :=
 ∀ w : Word,b+216≤w.toNat→ t.getMem w=s.getMem w
theorem Held.trans (f : Held b s t) (q : Held b t u) : Held b s u :=
 fun x h=>(q x h).trans (f x h)
theorem Held.saved (f : Frame g b) (z : Held b s t) (prev : Saved13 b a s)
  (sp : t.getReg .x2=word b) : Saved13 b a t:=by
 refine ⟨sp,?_⟩
 intro j lo hi
 rw [z _ (by rw [f.upper.addr hi];omega)]
 exact prev.saved _ lo hi
def BodyRun (h : Hash) (g : Stem) (b : Nat) (s : MachineState) (z : St) (out : Output) :=
 ∃ t n c d,Walk keygenImage h s t out.1 n c d∧c+42≤fee g.tree ∧
  t.pc=word 9472∧t.getReg .x2=word b∧Held b s t∧Away g s t ∧
  Built g t z out.2.1 out.2.2
def Body (h : Hash) (rows : List Node) (g : Stem) :=
 ∀ b s z,0<g.dep→ Frame g b→ Opened g b s→ Stock s false g z→
  HasReciprocal s→ ResultRows .key s 0 412 rows→ BodyRun h g b s z (runBatch h rows g z)
theorem wrap_body (inside : Body h rows g) : Task h rows g:=by
 intro b a z nd frame args stock key table
 obtain ⟨s,open_,setup,mem,stack⟩:=dispatch frame args stock.head
 have pre:=Away.stable g mem
 have start : Opened g b s :=
   ⟨setup.pc,setup.sp,setup.id,setup.cursor,setup.slot,setup.address⟩
 obtain ⟨t,n,c,d,steps,time,pc,sp,held,changes,built⟩ :=
   inside b s z nd frame start (stock.move (Same.stable _ mem)) (pre.literal key) (pre.table table)
 obtain ⟨last,ret,flat⟩:=finish_exit frame args (held.saved frame setup.toSaved13 sp) pc
 have run:=((Walk.ordinary open_).trans steps).trans (Walk.ordinary last)
 rw [List.nil_append,List.append_nil] at run
 refine ⟨_,_,_,_,run,by omega,ret,?_,pre.trans (changes.trans (Away.stable _ (StableMem.same flat))),
   built.transfer (View.same _ flat)⟩
 exact fun w hw=>(congrFun flat w).trans ((held w (by omega)).trans (stack w hw))
end A156.KG.Complete
end
section
namespace A156.KG.Complete
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root A156.KG.Child
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
shrincs_block b8432:=run 8432 5
shrincs_block b8452:=run 8452 3
def goL (s : MachineState):=b8432.res.toState s
def goR (s : MachineState):=b8452.res.toState s
def savedPtr : Addr:=⟨some (.reg .x2),word 48⟩
theorem Frame.room (f : Frame g b) : Room .key b:=by
 have:=f.lower
 have ub:=f.high
 exact ⟨by omega,f.align,by change b+112≤16775760;omega⟩
theorem ptrAddr (sp : s.getReg .x2=word b) : savedPtr.eval s=frameAt b 6:=by
 change s.getReg .x2 + word 48=word (b+48)
 rw [sp,word,word,word,BitVec.ofNat_add]
theorem goL_memory (sp : s.getReg .x2=word b) :
   (goL s).getMem (frameAt b 6)=s.getReg .x22 ∧
   ∀ w : Word,w≠frameAt b 6→ (goL s).getMem w=s.getMem w:=by
 constructor
 · have st : readMem {} savedPtr b8432.res.st.mem=some (.reg .x22,[]):=rfl
   rw [← ptrAddr sp]
   exact b8432.res.toState_getMem_of_read s st (by trivial)
 · intro w ne
   apply Result.toState_getMem_frame
   intro kv lst
   have x:=List.mem_map_of_mem (f:=Prod.fst) lst
   rw [show b8432.res.st.mem.map Prod.fst=[savedPtr] by rfl,List.mem_singleton] at x
   rw [x,ptrAddr sp]
   exact ne
theorem goL_before (f : Frame g b) (op : Opened g b s) (ok : g.Fits)
   (fork : g.terminal=false) :
   Steps keygenImage s 5 5 (goL s)∧Args g.lo (b-320) (goL s) ∧
     StableMem s (goL s)∧Held b s (goL s):=by
 have br:=op.pc
 rw [fork] at br
 have top:=f.high
 have bot:=f.lower
 have ok48 : accessValid (savedPtr.eval s) 8=true:=by
   rw [ptrAddr op.sp];exact f.room.valid (by decide)
 have z : (goL s).getReg .x10=(BinOp.w .sll).eval (s.getReg .x10) 1:=rfl
 have lt:=(ok.left fork).lt
 rw [g.lo_code] at lt
 rw [op.id,(wordDouble g.code (by omega)).1,←g.lo_code] at z
 have bound:=f.room.addr (j:=6) (by decide)
 refine ⟨block (by unfold placed;decide) b8432 br ok48,⟨rfl,?_,z⟩,?_,?_⟩
 · rw [Nat.sub_add_cancel (by omega : 320≤b)];exact op.sp
 · intro w wc
   apply (goL_memory op.sp).2
   intro eq;subst w;omega
 · intro w wc
   apply (goL_memory op.sp).2
   intro eq;subst w;omega
structure After (g : Stem) (b : Nat) (s : MachineState) (pc : Nat) : Prop where
 point : s.pc=word pc
 sp : s.getReg .x2=word b
 cursor : s.getReg .x8=cursorBase .key
 first : s.getReg .x9=word g.lo.code
 slot : s.getReg .x21=word g.code
 cell : s.getMem (frameAt b 6)=Child.ptr g.code
theorem goL_after (f : Frame g b) (op : Opened g b s) (ok : g.Fits)
   (fork : g.terminal=false) (ret : Return (goL s) t) (stack : KeepStack (b-320) (goL s) t) :
   After g b t 8452:=by
 obtain ⟨_,arg,_,_⟩:=goL_before f op ok fork
 refine ⟨by rw [ret.pc,show (goL s).getReg .x1=word 8452 by rfl];rfl,ret.stack.trans op.sp,
   (ret.saved 12 (by decide) (by decide)).trans op.cursor,
   (ret.saved 11 (by decide) (by decide)).trans arg.id,
   (ret.saved 7 (by decide) (by decide)).trans op.slot,?_⟩
 rw [stack _ (by rw [f.room.addr (by decide)];have:=f.lower;omega),(goL_memory op.sp).1,op.address]
theorem goR_before (f : Frame g b) (arg : After g b s 8452) :
   Steps keygenImage s 3 3 (goR s)∧Args g.hi (b-320) (goR s)∧(goR s).mem=s.mem:=by
 have z : (goR s).getReg .x10=s.getReg .x9 + word 1:=rfl
 have:=f.lower
 refine ⟨block (by unfold placed;decide) b8452 arg.point (by trivial),⟨rfl,?_,?_⟩,rfl⟩
 · rw [Nat.sub_add_cancel (by omega : 320≤b)];exact arg.sp
 · rw [z,arg.first,g.lo_code,g.hi_code,word,word,word,BitVec.ofNat_add]
theorem goR_after (f : Frame g b) (arg : After g b s 8452) (ret : Return (goR s) t)
   (stack : KeepStack (b-320) (goR s) t) : After g b t 8464:=by
 refine ⟨by rw [ret.pc,show (goR s).getReg .x1=word 8464 by rfl];rfl,ret.stack.trans arg.sp,
   (ret.saved 12 (by decide) (by decide)).trans arg.cursor,
   (ret.saved 11 (by decide) (by decide)).trans arg.first,
   (ret.saved 7 (by decide) (by decide)).trans arg.slot,?_⟩
 rw [stack _ (by rw [f.room.addr (by decide)];have:=f.lower;omega)]
 exact arg.cell
end A156.KG.Complete
end
section
namespace A156.KG.Complete
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root A156.KG.Child
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
attribute [local irreducible] watch batchM runBatch context
theorem chain_parent (x : Parent g s t) (y : Parent g t u) : Parent g s u :=
 ⟨fun j hi ne=>(y.slots j hi ne).trans (x.slots _ hi ne),
  fun i low high _ _ _ rec_=>y.entries i low high (x.entries i low high rec_)⟩
theorem keep_held (f : Frame g b) (m : KeepStack (b-320) s t) : Held b s t :=
 fun v hv=>m _ (by have:=f.lower;omega)
structure Completed (g : Stem) (b : Nat) (t : MachineState) (old : Past)
  (e : Half) (left right : Output) : Prop where
 regs : After g b t 8464
 head : Head g t old.length
 links : Links g t old e
 first : Built g.lo t e.l left.2.1 left.2.2
 second : Built g.hi t e.r right.2.1 right.2.2
theorem children (il : Task h rows g.lo) (ir : Task h rows g.hi)
   (f : Frame g b) (op : Opened g b s) (fork : g.terminal=false)
   (hdr : Head g s old.length) (links : Links g s old e)
   (left : Stock s false g.lo e.l) (right : Stock s false g.hi e.r)
   (key : HasReciprocal s) (table : ResultRows .key s 0 412 rows) :
   let l:=runBatch h rows g.lo e.l
   let r:=runBatch h rows g.hi e.r
   ∃ t n c d,Walk keygenImage h s t (l.1 ++ r.1) n c d ∧
     c≤fee g.lo.tree+fee g.hi.tree+8∧Held b s t∧Away g s t ∧
     Completed g b t old e l r:=by
 have ok:=hdr.fits
 obtain ⟨fl,fr⟩:=f.down ok fork
 obtain ⟨go,al,pre,high⟩:=goL_before f op ok fork
 have start:=Away.stable g.lo pre
 obtain ⟨u,ni,ci,di,wl,hl,ret,stack,lmem,bx⟩ :=
   il _ _ _ (Nat.succ_pos _) fl al (left.move (Same.stable _ pre)) (start.literal key) (start.table table)
 have mid:=goL_after f op ok fork ret stack
 have mem:=start.trans lmem
 have right' := right.move (mem.view (Separate.sides g) right.head.fits).part
 obtain ⟨out,ar,eq⟩:=goR_before f mid
 have jump_:=StableMem.same eq
 have enter:=Away.stable g.hi jump_
 obtain ⟨t,nj,cj,dj,wr,hr,fin,safe,rmem,by'⟩ :=
   ir _ _ _ (Nat.succ_pos _) fr ar (right'.move (Same.stable _ jump_))
     (enter.literal (mem.literal key)) (enter.table (mem.table table))
 have last:=goR_after f mid fin safe
 have edge:=enter.trans rmem
 have vx:=bx.transfer (edge.view (Separate.sides g).swap bx.ok)
 have parent:=chain_parent (mem.parent ok g.before_left le_rfl)
   (edge.parent ok g.before_right g.lo.begin_le)
 have run:=(((Walk.ordinary go).trans wl).trans (Walk.ordinary out)).trans wr
 simp only [List.nil_append,List.append_nil] at run
 have both:=(mem.left ok fork).trans (edge.right ok fork)
 have held : Held b u (goR u):=fun w _=>congrFun eq w
 refine ⟨_,_,_,_,run,by omega,((high.trans (keep_held f stack)).trans held).trans (keep_held f safe),
   both,⟨last,hdr.move parent,?_,vx,by'⟩⟩
 exact links.change hdr parent (List.prefix_refl _) (List.prefix_refl _)
end A156.KG.Complete
end
section
namespace A156.KG.Complete
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root A156.KG.Child
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
attribute [local irreducible] watch batchM context
def discoveries (g : Stem) (left right : Output) :=
 dl g.bits g.cap left.2.1 right.2.1
def candidates (g : Stem) (left right : Output) :=
 (pairs g.bits left.2.2 right.2.2).take g.cap
def edges (z : VT × VT):=(z.1.val,z.2.val)
def answerAt (m : Past) (x : Node × Node):=(m.lookup x).getD 0
def unpack (m : Past) (z : VT × VT):=VT.up (answerAt m (edges z)) z.1 z.2
def completeJoin (h : Hash) (rows : List Node) (g : Stem) (old : Past)
  (left right : Output) : Output :=
 let F:=discoveries g left right
 let C:=candidates g left right
 let v:=watch h (addM (context rows) (9-g.dep) g.seqn (F ++ C.map edges) old)
 (v.1,F.map (answerAt v.2),lone (v.2.map Prod.snd) (C.map (unpack v.2)))
theorem expand_join (h : Hash) (rows : List Node) (ok : g.Fits) (fork : g.terminal=false)
  (old : Past) (e : Half) :
  runBatch h rows g (putJoin old e) =
   let l:=runBatch h rows g.lo e.l
   let r:=runBatch h rows g.hi e.r
   let x:=completeJoin h rows g old l r
   (l.1 ++ r.1 ++ x.1,x.2):=by
 unfold runBatch
 rw [ok.join_tree fork,putJoin,batchM]
 simp only [watch_bind,watch_pure,List.append_nil,List.append_assoc]
 rw [k_left g]
 rfl
def MergeWork :=
 ∀ (h : Hash) (rows : List Node) (g : Stem) (b : Nat) (s : MachineState)
  (old : Past) (e : Half) (l r : Output),
  0<g.dep→ g.terminal=false→ Frame g b→ Completed g b s old e l r→
  HasReciprocal s→ ResultRows .key s 0 412 rows→
  let out:=completeJoin h rows g old l r
  ∃ t n c d,Walk keygenImage h s t out.1 n c d ∧
   c+50≤joinFee g.cap g.lo.tree.cap g.hi.tree.cap ∧
   t.pc=word 9472∧t.getReg .x2=word b∧Held b s t∧Away g s t ∧
   Built g t (putJoin old e) out.2.1 out.2.2
def TipWork :=
 ∀ (h : Hash) (rows : List Node) (g : Stem) (b : Nat) (s : MachineState) (vs : List Node),
  0<g.dep→ g.terminal=true→ Frame g b→ Opened g b s→ Head g s vs.length→ Tips g s vs→
  HasReciprocal s→ ResultRows .key s 0 412 rows→
  BodyRun h g b s (.tip vs) (runBatch h rows g (.tip vs))
end A156.KG.Complete
end
section
namespace A156.KG.Complete
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KG.Poly A156.Flow A156.Paid A156.Trace
open A156.Sampling
open A156.KG.Chain A156.KG.Leaf A156.KG.Group A156.KG.Table
attribute [local irreducible] keygenImage scanImage
open A156.KG.Install
open A156.KG.Resident A156.KG.Request A156.KG.Root A156.KG.Child
open A156.Frozen hiding small
variable {s t u a : MachineState} {k j d i b n m idx : Nat}
variable {x y : Node} {v w : Word} {ans : Answer} {tip : Bool}
variable {L R : U32}
variable {g : Stem} {z : St} {p : Fill.Plan} {e : Half} {old : Past} {vs rows : List Node}
variable {live : Bool} {q : Pick} {h : Hash} {c : Ctx} {l r : Tr}
variable {X Y : List VT} {raw : List Node} {use_ : Bool} {o : Nat}
attribute [local irreducible] watch batchM context runBatch completeJoin
theorem fork_body (merges : MergeWork) (il : Task h rows g.lo) (ir : Task h rows g.hi)
  (nd : 0<g.dep) (f : Frame g b) (op : Opened g b s) (fork : g.terminal=false)
  (hdr : Head g s old.length) (links : Links g s old e)
  (left : Stock s false g.lo e.l) (right : Stock s false g.hi e.r)
  (key : HasReciprocal s) (table : ResultRows .key s 0 412 rows) :
  BodyRun h g b s (putJoin old e) (runBatch h rows g (putJoin old e)):=by
 obtain ⟨t,_,_,_,pair,fee',held,mem,post⟩ :=
  children il ir f op fork hdr links left right key table
 obtain ⟨u,_,_,_,combine,lim,pc,sp,stack,effect,final⟩ :=
  merges h rows g b t old e _ _ nd fork f post (mem.literal key) (mem.table table)
 rw [expand_join _ _ hdr.fits fork]
 refine ⟨_,_,_,_,pair.trans combine,?_,pc,sp,held.trans stack,mem.trans effect,final⟩
 rw [hdr.fits.join_tree fork,fee]
 omega
theorem all_batches (tips : TipWork) (merges : MergeWork)
  (h : Hash) (rows : List Node) (g : Stem) : Task h rows g:=by
 generalize eq : g.remaining=n
 induction n using Nat.strong_induction_on generalizing g with
 | h n ih =>
  apply wrap_body
  intro b s z nd frame op cur key table
  cases cur with
  | lone leaf hdr stock=>exact tips h rows g b s _ nd leaf frame op hdr stock key table
  | @branch g old e fork hdr links _ left right =>
   have len : g.lo.remaining<n:=by have:=hdr.fits.recur fork;omega
   exact fork_body merges (ih _ len g.lo rfl) (ih _ len g.hi rfl)
    nd frame op fork hdr links left right key table
theorem batches (tips : TipWork) (merges : MergeWork) : Both :=
 fun h rows=>⟨all_batches tips merges h rows _,all_batches tips merges h rows _⟩
theorem local_sufficient (tips : TipWork) (merges : MergeWork) :
  Assembly.GenSimulation ∧ ∀ sk,Fast keygenImage (.keygen sk) :=
 both_sufficient (batches tips merges)
end A156.KG.Complete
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
def mul44 (w : Word):=w*44#64
theorem mul44_eq (n : Nat) : mul44 (word n)=word (44*n):=by
 rw [mul44,BitVec.mul_comm,word,word,BitVec.ofNat_mul]
theorem u_lit (lo : i<2^64) (hi : j<2^64) :
  BitVec.ult (word i) (word j)=decide (i<j):=by
 rw [BitVec.ult_eq_decide,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
   Nat.mod_eq_of_lt lo,Nat.mod_eq_of_lt hi]
theorem inner_room (f : Frame g b) : Child.Space (b+40):=by
 have:=f.high
 have:=f.lower
 have:=f.align
 exact ⟨by omega,by omega,by omega,by change b+40+96+112≤16775760;omega⟩
structure Gate (g : Stem) (b n : Nat) (s : MachineState) : Prop where
 pc : s.pc=(if n<15 then word 8032 else word 8868)
 sp : s.getReg .x2=word b
 slot : s.getReg .x21=word g.code
 addr : s.getReg .x22=Child.ptr g.code
 count : s.getReg .x10=word n
 delta : s.getReg .x11=word (44*g.code)
 ptr : s.getReg .x14=Child.ptr g.code
structure EndFill (g : Stem) (b : Nat) (s : MachineState) : Prop where
 pc : s.pc=word 8892
 sp : s.getReg .x2=word b
 slot : s.getReg .x21=word g.code
 base : s.getReg .x5=word g.base
 count : s.getReg .x10=word 15
 last : s.getReg .x11=word (g.base+15)
shrincs_block b8008:=run 8008 3
shrincs_block b8028:=run 8028 1
theorem gate (op : Opened g b s) (leaf : g.terminal=true) (hdr : Head g s n) :
  ∃ t,Steps keygenImage s 6 9 t∧t.mem=s.mem∧Gate g b n t:=by
 have cap:=(hdr.fits.tip_tree leaf).2
 have hi:=hdr.count
 rw [cap] at hi
 have pc:=op.pc
 rw [leaf] at pc
 have step:=block (by unfold placed;decide) b8008 pc (by trivial)
 let t:=b8008.res.toState s
 have dx : t.getReg .x11=mul44 (s.getReg .x21):=rfl
 rw [op.slot,mul44_eq] at dx
 have loc : t.getReg .x14=s.getReg .x8 + t.getReg .x11:=rfl
 rw [op.cursor,dx] at loc
 have count:=readB (s:=t) (k:=g.code) (n:=n) (j:=7) (m:=8020)
  (rs:=.x14) (rd:=.x10) (by unfold placed;decide) rfl rfl loc hdr.fits.lt
  (by decide) hdr.seen (by omega)
 have ck : cursorField s g.code 4=small 15:=by rw [hdr.cap,cap]
 have mx:=readB (s:=Fill.see t 8020 .x10 n) (k:=g.code) (n:=15) (j:=4) (m:=8024)
  (rs:=.x14) (rd:=.x12) (by unfold placed;decide) rfl rfl loc hdr.fits.lt
  (by decide) ck (by decide)
 let u:=Fill.see (Fill.see t 8020 .x10 n) 8024 .x12 15
 have final:=block (s:=u) (by unfold placed;decide) b8028 rfl (by trivial)
 have br : (b8028.res.toState u).pc=if !BitVec.ult (word n) (word 15) then word 8868 else word 8032:=rfl
 rw [u_lit (by omega) (by decide)] at br
 refine ⟨_,((step.trans count).trans mx).trans final,rfl,⟨?_,op.sp,op.slot,op.address,rfl,dx,loc⟩⟩
 by_cases short : n<15 <;> simp only [short,decide_true,decide_false,if_true,if_false] at br ⊢ <;> exact br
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
structure Fixed (g : Stem) (b : Nat) (s : MachineState) : Prop where
 sp : s.getReg .x2=word b
 slot : s.getReg .x21=word g.code
 addr : s.getReg .x22=Child.ptr g.code
 seen : s.getReg .x13=cellAt .key g.code 7
 cap : s.getReg .x14=cellAt .key g.code 4
 seq : s.getReg .x15=cellAt .key g.code 1
 base : s.getReg .x16=cellAt .key g.code 5
 stride : s.getReg .x17=24#64
 rows0 : s.getReg .x6=2097160#64
 tag : s.getReg .x7=13056#64
 magicEq : s.getReg .x28=magic
 bank : s.getReg .x29=2107048#64
 modu : s.getReg .x30=156#64
 neg : s.getReg .x31=0xffffffffffffffff#64
structure Stage (g : Stem) (b n : Nat) (s : MachineState) : Prop extends Fixed g b s where
 nonce : s.getReg .x9=word n
structure Begin (g : Stem) (b n : Nat) (s : MachineState) : Prop extends Stage g b n s where
 pc : s.pc=word 8108
shrincs_block b8032:=run 8032 19
def ready (s : MachineState):=b8032.res.toState s
theorem start (r : Gate g b n s) (lt : n<15) (key : HasReciprocal s) :
   Steps keygenImage s 19 19 (ready s)∧(ready s).mem=s.mem∧Begin g b n (ready s):=by
 have pc:=r.pc
 rw [if_pos lt] at pc
 have loc : s.getReg .x11 + cursorBase .key=Child.ptr g.code:=by
   rw [r.delta,BitVec.add_comm];rfl
 refine ⟨block (by unfold placed;decide) b8032 pc (by trivial),rfl,⟨⟨⟨r.sp,r.slot,r.addr,?_,?_,?_,?_,
   rfl,rfl,rfl,key,rfl,rfl,rfl⟩,r.count⟩,rfl⟩⟩
 · rw [← Child.field,←r.ptr];rfl
 · rw [← Child.field,←r.ptr];rfl
 · rw [← Child.field,←loc,BitVec.add_assoc];rfl
 · rw [← Child.field,←loc,BitVec.add_assoc];rfl
shrincs_block b8868:=run 8868 3
shrincs_block b8884:=run 8884 2
shrincs_block b8420:=run 8420 2
theorem positive (lim : i≤197430) : BitVec.ult (word i) (word (i+15))=true:=by
 rw [u_lit (by omega) (by omega),decide_eq_true (by omega : i < i+15)]
theorem short_exit (r : Gate g b 15 s) (hdr : Head g s 15) :
  ∃ t,Steps keygenImage s 6 6 t∧t.mem=s.mem∧EndFill g b t:=by
 have pc : s.pc=word 8868:=r.pc
 have a:=block (by unfold placed;decide) b8868 pc (by trivial)
 let t:=b8868.res.toState s
 have loc : t.getReg .x11=Child.ptr g.code:=by
  change s.getReg .x11 + cursorBase .key=_
  rw [r.delta,BitVec.add_comm];rfl
 have lim:=g.begin_le.trans hdr.fits.entries
 have l:=readB (s:=t) (k:=g.code) (n:=g.base) (j:=5) (m:=8880) (rd:=.x5) (rs:=.x11)
  (by unfold placed;decide) rfl rfl loc hdr.fits.lt (by decide) hdr.base (by omega)
 let u:=Fill.see t 8880 .x5 g.base
 let last:=b8884.res.toState u
 have z:=block (s:=u) (by unfold placed;decide) b8884 rfl (by trivial)
 have num : last.getReg .x11=(BinOp.w .add).eval (word g.base) (s.getReg .x10):=rfl
 rw [r.count,Child.add32 (by omega)] at num
 have br : last.pc=if !BitVec.ult (word g.base) (last.getReg .x11)
   then word 9472 else word 8892:=rfl
 rw [num,positive lim] at br
 exact ⟨_,(a.trans l).trans z,rfl,⟨br,r.sp,r.slot,rfl,r.count,num⟩⟩
theorem last_exit (r : Stage g b 15 s) (pc : s.pc=word 8420) (base : s.getReg .x5=word g.base)
  (count : s.getReg .x10=word 15) (lim : g.base≤197430) :
  ∃ t,Steps keygenImage s 2 2 t∧t.mem=s.mem∧EndFill g b t:=by
 let t:=b8420.res.toState s
 have w:=block (by unfold placed;decide) b8420 pc (by trivial)
 have num : t.getReg .x11=(BinOp.w .add).eval (s.getReg .x5) (s.getReg .x10):=rfl
 rw [count,base,Child.add32 (by omega)] at num
 have br : t.pc=if BitVec.ult (s.getReg .x5) (t.getReg .x11) then word 8892 else word 8428:=rfl
 rw [base,num,positive lim] at br
 exact ⟨_,w,rfl,⟨br,r.sp,r.slot,base,count,num⟩⟩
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
shrincs_block b8116:=run 8116 14
shrincs_block b8172:=run 8172 6
def labels (s : MachineState) (d i : Nat) :=
 Fill.see (Fill.see s 8108 .x10 (8-d)) 8112 .x11 i
theorem reads (reg : Begin g b n s) (hdr : Head g s n) :
  Steps keygenImage s 2 2 (labels s g.dep g.seqn):=by
 have ok:=hdr.fits
 have:=ok.valid.bound.2
 have a:=readB (s:=s) (m:=8108) (rs:=.x22) (rd:=.x10) (j:=0) (k:=g.code)
  (n:=8-g.dep) (by unfold placed;decide) rfl reg.pc reg.addr ok.lt (by decide) hdr.lab.level (by omega)
 have z:=loadB (s:=Fill.see s 8108 .x10 (8-g.dep)) (n:=g.seqn) (m:=8112)
  (rs:=.x15) (rd:=.x11) (δ:=0#64) (kind:=.w) (by unfold placed;decide) rfl rfl
  (by rw [BitVec.add_zero];exact reg.seq) (Child.access32 ok.lt (show 1<11 by decide))
  hdr.lab.index (by omega) (.inl rfl)
 exact a.trans z
def pointers (g : Stem) (s : MachineState):=b8116.res.toState (labels s g.dep g.seqn)
def fetched (g : Stem) (s : MachineState):=b8172.res.toState (pointers g s)
theorem locate_rows (reg : Begin g b n s) (tip : TipPosition g.dep g.seqn) :
  (pointers g s).getReg .x5=rowPointer (word (firstRow g.dep g.seqn)) ∧
  (pointers g s).getReg .x12=rowPointer (word (firstRow g.dep g.seqn+1)):=by
 rw [←word_succ,← tip.index]
 unfold rowPointer
 rw [←reg.rows0,←reg.stride]
 exact ⟨rfl,rfl⟩
structure Pair (g : Stem) (b n : Nat) (s : MachineState) (x y : Node) : Prop extends Stage g b n s where
 pc : s.pc=word 8196
 level : s.getReg .x10=word (8-g.dep)
 index : s.getReg .x11=word g.seqn
 lo1 : s.getReg .x8=(splitNode x).x
 mi1 : s.getReg .x18=(splitNode x).y
 hi1 : s.getReg .x5=(splitNode x).z
 lo2 : s.getReg .x20=(splitNode y).x
 mi2 : s.getReg .x12=(splitNode y).y
 hi2 : s.getReg .x19=(splitNode y).z
theorem read_rows (reg : Begin g b n s) (hdr : Head g s n)
   (tip : TipPosition g.dep g.seqn) (rs : ResultRows .key s 0 412 rows) :
   let pair:=(context rows).lv (9-g.dep) g.seqn
   Steps keygenImage s 22 28 (fetched g s)∧(fetched g s).mem=s.mem ∧
   Pair g b n (fetched g s) pair.1 pair.2:=by
 have a:=block (s:=labels s g.dep g.seqn) (by unfold placed;decide) b8116 rfl (by trivial)
 let t:=pointers g s
 have bound:=tip.bound
 have first:=rowInputs (s:=t) (i:=firstRow g.dep g.seqn) rs (by omega)
 have second:=rowInputs (s:=t) (i:=firstRow g.dep g.seqn+1) rs bound
 rw [← (locate_rows reg tip).1] at first
 rw [← (locate_rows reg tip).2] at second
 have last := block (s:=t) (by unfold placed;decide) b8172 rfl
   ⟨second.1.2.1,second.1.2.2,second.1.1,first.1⟩
 rw [tip.lv]
 exact ⟨((reads reg hdr).trans a).trans last,rfl,⟨⟨⟨reg.sp,reg.slot,reg.addr,reg.seen,reg.cap,reg.seq,reg.base,reg.stride,reg.rows0,reg.tag,reg.magicEq,reg.bank,reg.modu,reg.neg⟩,reg.nonce⟩,rfl,rfl,rfl,
   congrArg Triple.x first.2,congrArg Triple.y first.2,congrArg Triple.z first.2,
   congrArg Triple.x second.2,congrArg Triple.y second.2,congrArg Triple.z second.2⟩⟩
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
shrincs_block b8196:=run 8196 15
shrincs_block b8256:=run 8256 12
def fused (s : MachineState):=b8196.res.toState s
def pushed (s : MachineState):=b8256.res.toState s
def regWord : Nat→ E
 | 0 => .reg .x10
 | 2 => .reg .x8
 | 3 => .reg .x18
 | 4 => .reg .x20
 | 5 => .reg .x12
 | _ => .c 0
def input (k : Nat) : Addr:=⟨some (.reg .x2),word (88+8*k)⟩
def Contents (s : MachineState) (i j n : Nat) (x y : Node) :=
 ∀ k<8,(regWord k).eval s=(Chain.words 3 i j n [x,y]).getD k 0
theorem contents (r : Pair g b n s x y) (ix : g.seqn<412) (short : n<15) :
   Contents (fused s) g.seqn (8-g.dep) n x y:=by
 have hd : (fused s).getReg .x10=word (frame 3 g.seqn (8-g.dep) n [x,y]):=by
   rw [←tip_header x y ix (by omega : 8-g.dep<22) (by omega : n<42),
     ←r.hi1,←r.hi2,←r.index,←r.level,←r.nonce,tipHeader,show (13056:Word)=13056#64 by rfl,←r.tag]
   rfl
 intro k h
 interval_cases k
 · exact hd
 · rfl
 · exact r.lo1
 · exact r.mi1
 · exact r.lo2
 · exact r.mi2
 · rfl
 · rfl
theorem stack_pos (sp : s.getReg .x2=word b) (i : Nat) :
  s.getReg .x2+word (40+i)=pos (b+40) i:=by
 rw [sp,pos]
 unfold word
 rw [BitVec.ofNat_add,BitVec.ofNat_add,BitVec.add_assoc]
theorem input_addr (sp : s.getReg .x2=word b) (k : Nat) :
  (input k).eval s=pos (b+40) (48+8*k):=by
 rw [←stack_pos sp]
 change s.getReg .x2+word (88+8*k)=_
 rw [← Nat.add_assoc]
theorem input_value (hk : k<8) :
  readMem {} (input k) b8256.res.st.mem=some (regWord k,[]):=by
 interval_cases k <;> rfl
theorem push_frame (room : Child.Space (b+40)) (sp : s.getReg .x2=word b) :
  Private (b+40) s (pushed s):=by
 have slots : b8256.res.st.mem.map Prod.fst=(List.range 8).reverse.map input:=rfl
 intro v clear
 apply Result.toState_getMem_frame
 intro kv mem
 have m:=List.mem_map_of_mem (f:=Prod.fst) mem
 rw [slots] at m
 obtain ⟨j,hj,e⟩:=List.mem_map.mp m
 rw [List.mem_reverse,List.mem_range] at hj
 rw [←e,input_addr sp]
 intro eq
 subst v
 rw [posAddr room (by omega)] at clear
 omega
theorem push_data (sp : s.getReg .x2=word b) (w : Contents s i j n x y) :
  Sent (pushed s) (b+40) i j n x y:=by
 refine ⟨stack_pos sp 48,rfl,stack_pos sp 16,rfl,?_⟩
 intro k hk
 rw [←input_addr sp]
 exact (b8256.res.toState_getMem_of_read s (input_value hk) (by trivial)).trans (w k hk)
theorem push_path (pc : s.pc=word 8256) (sp : s.getReg .x2=word b) (f : Frame g b) :
   Steps keygenImage s 12 12 (pushed s):=by
 have ok (j : Nat) (lt : j<208) (al : j%8=0) :
     accessValid (s.getReg .x2+word (40+j)) 8=true:=by
   rw [stack_pos sp];exact posSafe (inner_room f) lt al
 exact block (by unfold placed;decide) b8256 pc
   ⟨ok 104 (by decide) (by decide),
    ok 96 (by decide) (by decide),
    ok 88 (by decide) (by decide),
    ok 80 (by decide) (by decide),
    ok 72 (by decide) (by decide),
    ok 64 (by decide) (by decide),
    ok 56 (by decide) (by decide),
    ok 48 (by decide) (by decide)⟩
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
def query (g : Stem) (rows : List Node) (n : Nat) :=
 let p:=(context rows).lv (9-g.dep) g.seqn
 Chain.request 3 g.seqn (9-g.dep-1) n [p.1,p.2]
theorem hit_eq (h : Hash) (g : Stem) (rows : List Node) (n : Nat) :
  hitTip h (context rows) (9-g.dep) g.seqn n =
   ([(query g rows n,h (query g rows n))],project 120 (h (query g rows n))):=rfl
theorem fetch_hash (pc : s.pc=word 8304) :
  fetch keygenImage s=some (.base .ECALL) :=
 (show CodeAt keygenImage (word 8304) (0x73#32 :: (Complete.cut 8304).tail)
  from (show placed 8304 by unfold placed;decide).atPC).fetch s pc
theorem one_query (h : Hash) (reg : Pair g b n s x y) (key : HasReciprocal s) (f : Frame g b)
  (ix : g.seqn<412) (short : n<15) :
  let w:=Chain.request 3 g.seqn (8-g.dep) n [x,y]
  ∃ t,Walk keygenImage h s t [(w,h w)] 28 157 1∧t.pc=word 8308 ∧
   Stage g b n t∧Private (b+40) s t∧AnswerAt t (b+40) (h w):=by
 have room:=inner_room f
 let w:=Chain.request 3 g.seqn (8-g.dep) n [x,y]
 have first:=block (by unfold placed;decide) b8196 reg.pc (by trivial)
 have sp : (fused s).getReg .x2=word b:=reg.sp
 have second:=push_path rfl sp f
 have known:=push_data sp (contents reg ix short)
 have answer : Walk keygenImage h (pushed (fused s)) (writeHash (pushed (fused s)) (h w))
   [(w,h w)] 1 130 1 :=
  Walk.hash (fetch_hash rfl) known.call (known.valid room) (known.input room)
 have priv : Private (b+40) s (pushed (fused s)):=push_frame room sp
 exact ⟨_,(Walk.ordinary (first.trans second)).trans answer,rfl,
  ⟨⟨reg.sp,reg.slot,reg.addr,reg.seen,reg.cap,reg.seq,reg.base,reg.stride,reg.rows0,reg.tag,reg.magicEq,reg.bank,reg.modu,reg.neg⟩,reg.nonce⟩,
  priv.trans (sent_private known.dst room),returned known.dst room (priv.key room key)⟩
theorem read_query (h : Hash) (reg : Begin g b n s) (hdr : Head g s n)
  (leaf : g.terminal=true) (f : Frame g b) (key : HasReciprocal s)
  (tab : ResultRows .key s 0 412 rows) (short : n<15) :
  let w:=query g rows n
  ∃ t,Walk keygenImage h s t [(w,h w)] 50 185 1∧t.pc=word 8308 ∧
   Stage g b n t∧Private (b+40) s t∧AnswerAt t (b+40) (h w):=by
 have ix:=hdr.fits.valid.bound.2
 obtain ⟨load,mem,pair⟩:=read_rows reg hdr (hdr.fits.terminal_ok leaf) tab
 obtain ⟨t,walk,pc,r,private_,ans⟩ :=
  one_query h pair ((congrFun mem _).trans key) f (by omega) short
 unfold query
 rw [show 9-g.dep-1=8-g.dep by omega]
 exact ⟨_,(Walk.ordinary load).trans walk,pc,r,fun v clear=>(private_ v clear).trans (congrFun mem v),ans⟩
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
variable {rd rs : Reg} {δ : Word} {x32 : U32}
theorem storeB (p : placed k) (code : Complete.raw k=some (.store .w rs rd δ,1))
   (pc : s.pc=word k) (loc : s.getReg rs + δ=v) (ok : accessValid v 4=true)
   (val : (s.getReg rd).truncate 32=x32) : Steps keygenImage s 1 1 (put32 s v x32 k):=by
 apply instruction p code pc
 rw [Micro.exec,loc,show StoreKind.w.width=4 by rfl,ok,if_pos rfl,
   StoreKind.write,val,pc,show word k + 4=word (k+4) by unfold word;rw [BitVec.ofNat_add];rfl]
 rfl
theorem fieldB (p : placed m) (code : Complete.raw m=some (.load .w rd rs 0#64,1))
  (pc : s.pc=word m) (address : s.getReg rs=cellAt .key k j) (hk : k<512) (hj : j<11)
  (value : cursorField s k j=small n) (small_ : n<2^31) :
  Steps keygenImage s 1 1 (Fill.see s m rd n) :=
 loadB p code pc (by rw [BitVec.add_zero,address]) (Child.access32 hk hj) value small_ (.inl rfl)
structure Incremented (g : Stem) (b n : Nat) (s : MachineState) : Prop extends Stage g b n s where
 pc : s.pc=word 8324
 count : s.getReg .x11=word n
 next : s.getReg .x10=word (n+1)
 index : s.getReg .x5=word g.base
shrincs_block b8316:=run 8316 1
def firstLoad (s : MachineState) (g : Stem) (n : Nat) :=
 Fill.see (Fill.see s 8308 .x11 n) 8312 .x5 g.base
def increment (s : MachineState) (g : Stem) (n : Nat):=b8316.res.toState (firstLoad s g n)
theorem bump (reg : Stage g b n s) (pc : s.pc=word 8308) (hdr : Head g s n) (lt : n<15) :
   ∃ t,Steps keygenImage s 4 4 t∧Incremented g b n t∧Bump s t g.code n:=by
 have ok:=hdr.fits
 have room:=g.begin_le.trans ok.entries
 have a := fieldB (m:=8308) (rd:=.x11) (by unfold placed;decide) rfl pc reg.seen ok.lt
   (by decide) hdr.seen (by omega)
 have b' := fieldB (m:=8312) (s:=Fill.see s 8308 .x11 n) (rd:=.x5)
   (by unfold placed;decide) rfl rfl reg.base ok.lt (by decide) hdr.base (by omega)
 have c:=block (s:=firstLoad s g n) (by unfold placed;decide) b8316 rfl (by trivial)
 have d : (increment s g n).getReg .x10=word (n+1):=Child.add32 (by omega)
 have st:=storeB (k:=8320) (x32:=small (n+1)) (s:=increment s g n) (rd:=.x10) (rs:=.x13) (δ:=0#64)
   (by unfold placed;decide) rfl rfl (by rw [BitVec.add_zero];exact reg.seen)
   (Child.access32 ok.lt (show 7<11 by decide)) (by rw [d];exact Nodes.truncate _)
 exact ⟨_,((a.trans b').trans c).trans st,⟨⟨⟨reg.sp,reg.slot,reg.addr,reg.seen,reg.cap,reg.seq,reg.base,reg.stride,reg.rows0,reg.tag,reg.magicEq,reg.bank,reg.modu,reg.neg⟩,reg.nonce⟩,
   rfl,rfl,d,rfl⟩,effect ok.lt rfl⟩
end A156.KG.BTip
end
