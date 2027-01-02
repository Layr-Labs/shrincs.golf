-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Keygen.FillChild
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 520000
set_option maxRecDepth 10000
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
def subPlan (b d i l r bits : Nat) : Fill.Plan :=
 ⟨heap d i,word (b+12),word (b+8),l,r,bits⟩
structure Linked (p : Fill.Plan) (b d i : Nat) : Prop where
 id : p.id=heap d i
 x : p.xout=word (b+12)
 y : p.yout=word (b+8)
theorem sub_link (b d i l r bits : Nat) : Linked (subPlan b d i l r bits) b d i :=
 ⟨rfl,rfl,rfl⟩
theorem lower (r : Space b) (st : 15704888+112 ≤ b) :
  Room .key (b-112):=by
 have:=r.above.high
 have:=r.above.align
 exact ⟨by omega,by omega,by omega⟩
theorem Linked.legal (c : Linked p b d i) (r : Space b)
   (id : 1 ≤ heap d i∧heap d i < 256) (bits : p.bits ≤ 19) : Fill.Legal p:=by
 have:=r.above.top
 have:=r.above.align
 have:=r.low
 have e8 : (word (b+8)).toNat=b+8:=by rw [word,BitVec.toNat_ofNat];omega
 have e12 : (word (b+12)).toNat=b+12:=by rw [word,BitVec.toNat_ofNat];omega
 refine ⟨by rw [c.id];exact id,bits,?_,?_,?_,?_,?_⟩
 · simp only [c.x,accessValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq,e12]
   change b+12+4 ≤ 16777216∧_
   omega
 · simp only [c.y,accessValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq,e8]
   change b+8+4 ≤ 16777216∧_
   omega
 · unfold Fill.Outside;rw [c.x,e12];omega
 · unfold Fill.Outside;rw [c.y,e8];omega
 · intro eq
   have same:=congrArg BitVec.toNat eq
   rw [c.x,c.y,e8,e12] at same;omega
theorem Linked.ready (c : Linked p b d i) (r : Space b) :
  Fill.Ready p (b-112):=by
 have:=r.above.top
 have:=r.low
 simp only [Fill.Ready,Fill.Clear,c.x,c.y,word,BitVec.toNat_ofNat]
 omega
theorem Linked.protect (c : Linked p b d i) (r : Space b)
   (legal : Fill.Legal p) (s : MachineState) :
   Fill.Protected p (b-112) (Fill.StackSafe b s):=by
 constructor
 · intro a t old fw x hi
   apply Eq.trans _ (old x hi)
   apply fw.rest
   intro j ch eq
   have e:=congrArg BitVec.toNat eq
   have:=r.above.top
   have:=r.low
   have:=legal.id
   rw [alignToDword_toNat] at e
   rcases ch with rfl | rfl | rfl <;>
     simp only [Fill.Plan.loc,Fill.selfPtr,c.x,c.y,word,← BitVec.ofNat_add,BitVec.toNat_ofNat] at e <;>
     rw [Nat.mod_eq_of_lt (show _ < 2^64 by omega)] at e <;> omega
 · intro a t old safe x hi
   exact (safe x (by omega)).trans (old x hi)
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
variable {m f : Nat} {p : Fill.Plan}
shrincs_block callFill:=run 10660 4
shrincs_block wasHit:=run 10676 1
def jump (s : MachineState):=callFill.res.toState s
def resume (s : MachineState):=wasHit.res.toState s
theorem launch (c : Linked p b d i) (r : Space b) (q : Picked a b d i n 0 s) :
   Steps keygenImage s 4 4 (jump s)∧Fill.Args p (jump s) (b-112) ∧
     (jump s).mem=s.mem:=by
 have pc:=q.pc
 rw [if_pos rfl] at pc
 have:=r.low
 have bx : (jump s).getReg .x11=s.getReg .x2 + word 12:=rfl
 have byId : (jump s).getReg .x12=s.getReg .x2 + word 8:=rfl
 refine ⟨block (by unfold placed;decide) callFill pc (by trivial),⟨?_,rfl,?_,?_,?_⟩,rfl⟩
 · rw [Nat.sub_add_cancel (by omega : 112≤b)]
   exact q.sp
 · rw [c.id];exact q.x10
 · rw [bx,q.sp,c.x,word,word,word,BitVec.ofNat_add]
 · rw [byId,q.sp,c.y,word,word,word,BitVec.ofNat_add]
theorem back (q : Picked a b d i n 0 s) (r : Space b) (ret : Return (jump s) t)
   (safe : Fill.StackSafe b s t) :
   Saved b a t∧Mark d i t∧t.pc=word 10676:=by
 refine ⟨⟨ret.stack.trans q.sp,?_,?_⟩,
   ⟨(ret.saved 11 (by decide) (by decide)).trans q.x9,
    (ret.saved 12 (by decide) (by decide)).trans q.x8,
    (ret.saved 10 (by decide) (by decide)).trans q.x18⟩,by rw [ret.pc,show (jump s).getReg .x1=word 10676 by rfl];rfl⟩
 · intro j lo hi
   exact (safe _ (by rw [r.above.addr hi];omega)).trans (q.bank j lo hi)
 · intro j lo hi
   have f : (jump s).getReg (frameReg j)=s.getReg (frameReg j):=by interval_cases j <;> rfl
   exact (ret.saved j lo (by omega)).trans (f.trans (q.pass j lo hi))
theorem branch (pc : s.pc=word 10676) (r : Saved b a s) (m : Mark d i s) :
   Steps keygenImage s 1 1 (resume s)∧Saved b a (resume s) ∧
   Mark d i (resume s)∧(resume s).mem=s.mem ∧
   (resume s).pc=(if s.getReg .x10=0 then word 11108 else word 10680) ∧
   (resume s).getReg .x10=s.getReg .x10:=by
 have j : (resume s).pc=(if s.getReg .x10 == 0 then word 11108 else word 10680):=rfl
 simp only [beq_iff_eq] at j
 refine ⟨block (by unfold placed;decide) wasHit pc (by trivial),
   ⟨r.sp,r.bank,?_⟩,⟨m.x9,m.x8,m.x18⟩,rfl,j,rfl⟩
 intro j lo hi
 have eq : (resume s).getReg (frameReg j)=s.getReg (frameReg j):=by
   interval_cases j <;> rfl
 exact eq.trans (r.pass j lo hi)
theorem descend_guard (q : Picked a b d i n 0 s) (c : Linked p b d i)
  (v : Space b) (lo : 15704888+112 ≤ b) :
  Fill.StackSafe b s (Fill.save96 (jump s)):=by
 obtain ⟨_,args,mem⟩:=launch c v q
 intro x hi
 rw [Fill.spill_away (lower v lo) args.sp x (by right;omega)]
 exact rfl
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
variable {m f : Nat} {p : Fill.Plan}
variable {h : Hash} {c : Ctx} {l r : Tr} {state : St} {e : Half}
variable {I : Fill.Store p} {out : Fill.Status} {fuel fee : Nat}
attribute [local irreducible] Fill.go Fill.demand watch play nextM fillM Fill.save96
def Truth (out : Fill.Status) : Prop:=out.2.1 = !out.2.2.q.isEmpty
theorem tells_truth (lane : Fill.Lane b e j) (time : Fill.enough l r e fuel) :
  Truth (Fill.go h c b l r k i fuel e):=by
 induction fuel using Nat.strong_induction_on generalizing e j with
 | h fuel ih =>
  cases q : e.q with
  | cons z tail =>
   rw [Fill.hit q]
   simp [Truth,q]
  | nil =>
   generalize offer : Fill.demand h c l r k i e=v
   obtain ⟨calls,answer,st⟩:=v
   cases answer with
   | none =>
    rw [Fill.stop_go time q offer]
    simp [Truth,Fill.stop_empty q]
   | some x =>
    rw [Fill.run_go time q offer]
    obtain ⟨lt,remaining,cur⟩:=Fill.progress time lane offer
    exact ih _ lt cur remaining
theorem exhausted_model {tr : Tr} (q : Start b d i n n a)
    (cap : tr.cap=n) (used : Fill.seen state=n) (pos : 0 < k)
    (h : Hash) (c : Ctx) :
    let v:=watch h (nextM c tr k i state)
    let t:=reject (gate a n n)
    Walk keygenImage h a t v.1 23 26 0∧Return a t ∧
      t.getReg .x10=0∧v.2=(none,state)∧Fill.nextCost k 26 v ∧
      ∀ x : Word,x.toNat<b+176∨b+208 ≤ x.toNat→ t.getMem x=a.getMem x:=by
  have empty : Fill.room tr state=0:=by rw [Fill.room,cap,used,Nat.sub_self]
  rw [Fill.silent empty,watch_pure]
  obtain ⟨p,r,z,h⟩:=exhausted q
  exact ⟨Walk.ordinary p,r,z,rfl,show 26 ≤ 500000*0+145000*k by omega,h⟩
theorem failed_price (pos : 0<k) (paid : fee ≤ Fill.budget k out)
  (stop : out.2.1=false) :
  28+(4+fee)+(1+6) ≤ 500000*out.1.length + 145000*k:=by
 rw [Fill.budget,if_neg (by rw [stop];decide)] at paid
 omega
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
variable {m f : Nat} {p : Fill.Plan}
variable {h : Hash} {c : Ctx} {l r : Tr} {state : St} {e : Half}
variable {I : Fill.Store p} {out : Fill.Status} {fuel fee : Nat}
variable {u₀ v₀ : Node} {vs : List Node}
theorem words3 (x y : Node) :
   x=y ↔ (splitNode x).x=(splitNode y).x∧(splitNode x).y=(splitNode y).y ∧
     (splitNode x).z=(splitNode y).z:=by
 constructor
 · rintro rfl
   exact ⟨rfl,rfl,rfl⟩
 · rintro ⟨lo,hi,top⟩
   have total (v : Node) : num (splitNode v)=v.toNat:=by
     have:=v.isLt
     simp only [num,value,splitNode,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
     omega
   apply BitVec.eq_of_toNat_eq
   rw [← total,← total y,num,num,lo,hi,top]
def stores (s : MachineState) (k : Nat) (xs : List Node) :=
 ∀ j x,xs[j]? = some x→ Rec s (word (k+j)) x
theorem stores.head (r : stores s k (v₀::vs)) : Rec s (word k) v₀ := r 0 _ rfl
theorem stores.tail (r : stores s k (v₀::vs)) : stores s (k+1) vs:=by
 intro j x get
 rw [show k+1+j=k+(j+1) by omega]
 exact r (j+1) x (by simpa only [List.getElem?_cons_succ] using get)
theorem stores.same (r : stores s k vs) (m : t.mem=s.mem) : stores t k vs:=by
 intro j x get
 exact recSame (r j x get) m
theorem stores.bank (q : Fill.Bank k s X) : stores s k (X.map VT.val):=by
 intro j a get
 rw [List.getElem?_map,Option.map_eq_some_iff] at get
 obtain ⟨x,g,rfl⟩:=get
 exact q.items _ _ g
theorem no_twin {x : Node} {xs : List Node} (y : Node) :
    (if (x::xs).contains y then (0:Word) else 1) =
      if x=y then (0:Word) else if xs.contains y then (0:Word) else 1:=by
  simp only [List.contains_iff_mem,List.mem_cons,eq_comm (a:=y) (b:=x),ite_or]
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
variable {m f : Nat} {p : Fill.Plan}
variable {h : Hash} {c : Ctx} {l r : Tr} {state : St} {e : Half}
variable {I : Fill.Store p} {out : Fill.Status} {fuel fee : Nat}
variable {u₀ v₀ : Node} {vs : List Node}
variable {tip : Bool} {idx : Nat}
def atPC (tip : Bool) (pc : Nat):=if tip then word pc else word (pc+448)
def boundReg (tip : Bool) : Reg:=if tip then .x13 else .x14
def ptrReg (tip : Bool) : Reg:=if tip then .x16 else .x13
def hiReg (tip : Bool) : Reg:=if tip then .x14 else .x16
structure Quiet (s t : MachineState) (n : Nat) : Prop where
 path : Steps keygenImage s n n t
 mem : t.mem=s.mem
 sp : t.getReg .x2=s.getReg .x2
 saved : ∀ j,0<j→ j<10→ t.getReg (frameReg j)=s.getReg (frameReg j)
structure Peek (s t : MachineState) (n : Nat) : Prop extends Quiet s t n where
 retain : ∀ r,r≠.x6→ t.getReg r=s.getReg r
theorem Quiet.move (r : Quiet s t n) (q : Saved b a s) : Saved b a t:=by
 refine ⟨r.sp.trans q.sp,?_,fun j l h=>(r.saved j l h).trans (q.pass j l h)⟩
 intro j lo hi
 rw [MachineState.getMem,r.mem]
 exact q.bank j lo hi
theorem Quiet.trans (r : Quiet s t n) (q : Quiet t u m) : Quiet s u (n+m) :=
 ⟨r.path.trans q.path,q.mem.trans r.mem,q.sp.trans r.sp,fun j l h =>
  (q.saved j l h).trans (r.saved j l h)⟩
theorem Peek.trans (r : Peek s t n) (q : Peek t u m) : Peek s u (n+m) :=
 ⟨r.toQuiet.trans q.toQuiet,fun j e=>(q.retain j e).trans (r.retain j e)⟩
theorem peep {res : Result} (a : placed k) (code : run k n=some res) (pc : s.pc=word k)
    (ok : res.obligs s) (len : res.steps=n) (cost : res.cycles=n)
    (reg : regFilePreserved [.x6] res.st.regs=true) (mem : res.st.mem=[]) :
    Peek s (res.toState s) n:=by
  have keep : ∀ r,r≠.x6→ (res.toState s).getReg r=s.getReg r :=
    fun r neq=>SymState.regsPreserved reg s _ r (by simp [neq])
  refine ⟨⟨(block a code pc ok).of_eq len cost,?_,keep _ (by decide),?_⟩,keep⟩
  · funext j
    change (res.toState s).getMem j=s.getMem j
    rw [Result.toState_getMem,mem];rfl
  · intro j lo hi
    exact keep _ (by interval_cases j <;> decide)
structure Line (tip : Bool) (s : MachineState) (idx n : Nat) (v : Node) : Prop where
 fits : idx+n < 150810
 eq0 : s.getReg .x10=0
 todo : s.getReg .x11=word (n+1)
 limit : s.getReg (boundReg tip)=word (idx+n+1)
 loc : s.getReg (ptrReg tip)=Finish.field (word idx) 2107064
 ix : s.getReg .x15=word (idx+1)
 lo : s.getReg .x12=(splitNode v).x
 hi : s.getReg (hiReg tip)=(splitNode v).y
 neg : s.getReg .x17=0#64-word (idx+n)
 one : s.getReg .x5=1
 top : (splitNode v).z=0
theorem Line.move (r : Line tip s idx n v₀) (p : Peek s t m) : Line tip t idx n v₀ :=
 ⟨r.fits,(p.retain _ (by decide)).trans r.eq0,(p.retain _ (by decide)).trans r.todo,
   (p.retain _ (by cases tip <;> decide)).trans r.limit,
   (p.retain _ (by cases tip <;> decide)).trans r.loc,
   (p.retain _ (by decide)).trans r.ix,(p.retain _ (by decide)).trans r.lo,
   (p.retain _ (by cases tip <;> decide)).trans r.hi,
   (p.retain _ (by decide)).trans r.neg,(p.retain _ (by decide)).trans r.one,r.top⟩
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
variable {m f : Nat} {p : Fill.Plan}
variable {h : Hash} {c : Ctx} {l r : Tr} {state : St} {e : Half}
variable {I : Fill.Store p} {out : Fill.Status} {fuel fee : Nat}
variable {u₀ v₀ : Node} {vs : List Node}
variable {tip : Bool} {idx : Nat}
theorem is_self (fits : idx+n < 150810) :
   (0#64-word (idx+n))+word (idx+1)=1#64 ↔ n=0:=by
 rw [← word_succ,← BitVec.add_assoc]
 have e : ((0#64-word (idx+n))+word idx)+1#64=1#64 ↔
     ((0#64-word (idx+n))+word idx)=0#64:=by
   rw [← BitVec.eq_sub_iff_add_eq,BitVec.sub_self]
 rw [e,← BitVec.eq_sub_iff_add_eq]
 constructor
 · intro h
   have q:=congrArg BitVec.toNat h
   simp only [BitVec.toNat_sub,word,BitVec.toNat_ofNat,show (0#64).toNat=0 by rfl] at q
   omega
 · intro e
   rw [e,Nat.add_zero]
shrincs_block skipT:=run 10624 2
shrincs_block skipJ:=run 11072 2
def skip (tip : Bool) (s : MachineState) :=
 if tip then skipT.res.toState s else skipJ.res.toState s
theorem bypass (r : Line tip s idx n v₀) (pc : s.pc=atPC tip 10624) :
   Peek s (skip tip s) 2∧(skip tip s).pc =
     (if n=0 then atPC tip 10600 else atPC tip 10632):=by
 have atNext : (skip tip s).pc =
     (if s.getReg .x17+s.getReg .x15 == s.getReg .x5 then atPC tip 10600 else atPC tip 10632):=by
   cases tip <;> rfl
 constructor
 · cases tip
   · exact peep (by unfold placed;decide) skipJ pc (by trivial) rfl rfl rfl rfl
   · exact peep (by unfold placed;decide) skipT pc (by trivial) rfl rfl rfl rfl
 · rw [atNext,r.neg,r.ix,r.one]; simp only [beq_iff_eq,show (1:Word)=1#64 by rfl,is_self r.fits]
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
variable {m f : Nat} {p : Fill.Plan}
variable {h : Hash} {c : Ctx} {l r : Tr} {state : St} {e : Half}
variable {I : Fill.Store p} {out : Fill.Status} {fuel fee : Nat}
variable {u₀ v₀ : Node} {vs : List Node}
variable {tip : Bool} {idx : Nat}
shrincs_block t10632:=run 10632 2
shrincs_block j10632:=run 11080 2
def get10632 (tip : Bool) (s : MachineState) :=
 if tip then t10632.res.toState s else j10632.res.toState s
theorem checkX (r : Line tip s idx n v₀) (pc : s.pc=atPC tip 10632)
   (read : Rec s (word idx) u₀) :
   Peek s (get10632 tip s) 2∧(get10632 tip s).pc =
     (if (splitNode u₀).x=(splitNode v₀).x then atPC tip 10640 else atPC tip 10600):=by
 have q : s.getReg (ptrReg tip) + 0xfffffffffffffff0#64=Finish.field (word idx) 2107048:=by
   rw [r.loc,Finish.field,BitVec.add_assoc];rfl
 have ok : accessValid (s.getReg (ptrReg tip) + 0xfffffffffffffff0#64) 8=true:=by
   rw [q];exact (Finish.entry_field read.valid (by decide) (by decide)).ok
 have atNext : (get10632 tip s).pc =
     (if s.getMem (s.getReg (ptrReg tip)+0xfffffffffffffff0#64) != s.getReg .x12 then atPC tip 10600
      else atPC tip 10640):=by cases tip <;> rfl
 have value : s.getMem (Finish.field (word idx) 2107048)=(splitNode u₀).x :=
   congrArg Triple.x ((Finish.stored_eq s (word idx)).trans read.read)
 constructor
 · cases tip
   · exact peep (by unfold placed;decide) j10632 pc ok rfl rfl rfl rfl
   · exact peep (by unfold placed;decide) t10632 pc ok rfl rfl rfl rfl
 · rw [atNext,q,value,r.lo]
   simp only [bne_iff_ne,ite_not]
shrincs_block t10640:=run 10640 2
shrincs_block j10640:=run 11088 2
def get10640 (tip : Bool) (s : MachineState) :=
 if tip then t10640.res.toState s else j10640.res.toState s
theorem checkY (r : Line tip s idx n v₀) (pc : s.pc=atPC tip 10640)
   (read : Rec s (word idx) u₀) :
   Peek s (get10640 tip s) 2∧(get10640 tip s).pc =
     (if (splitNode u₀).y=(splitNode v₀).y then atPC tip 10648 else atPC tip 10600):=by
 have q : s.getReg (ptrReg tip) + 0xfffffffffffffff8#64=Finish.field (word idx) 2107056:=by
   rw [r.loc,Finish.field,BitVec.add_assoc];rfl
 have ok : accessValid (s.getReg (ptrReg tip) + 0xfffffffffffffff8#64) 8=true:=by
   rw [q];exact (Finish.entry_field read.valid (by decide) (by decide)).ok
 have atNext : (get10640 tip s).pc =
     (if s.getMem (s.getReg (ptrReg tip)+0xfffffffffffffff8#64) != s.getReg (hiReg tip) then atPC tip 10600
      else atPC tip 10648):=by cases tip <;> rfl
 have value : s.getMem (Finish.field (word idx) 2107056)=(splitNode u₀).y :=
   congrArg Triple.y ((Finish.stored_eq s (word idx)).trans read.read)
 constructor
 · cases tip
   · exact peep (by unfold placed;decide) j10640 pc ok rfl rfl rfl rfl
   · exact peep (by unfold placed;decide) t10640 pc ok rfl rfl rfl rfl
 · rw [atNext,q,value,r.hi]
   simp only [bne_iff_ne,ite_not]
shrincs_block t10648:=run 10648 2
shrincs_block j10648:=run 11096 2
def get10648 (tip : Bool) (s : MachineState) :=
 if tip then t10648.res.toState s else j10648.res.toState s
theorem checkZ (r : Line tip s idx n v₀) (pc : s.pc=atPC tip 10648)
   (read : Rec s (word idx) u₀) :
   Peek s (get10648 tip s) 2∧(get10648 tip s).pc =
     (if (splitNode u₀).z=(splitNode v₀).z then atPC tip 10656 else atPC tip 10600):=by
 have q : s.getReg (ptrReg tip) + 0#64=Finish.field (word idx) 2107064:=by
   rw [r.loc,Finish.field,BitVec.add_assoc];rfl
 have ok : accessValid (s.getReg (ptrReg tip) + 0#64) 8=true:=by
   rw [q];exact (Finish.entry_field read.valid (by decide) (by decide)).ok
 have atNext : (get10648 tip s).pc =
     (if s.getMem (s.getReg (ptrReg tip)+0#64) != 0#64 then atPC tip 10600
      else atPC tip 10656):=by rw [BitVec.add_zero]; cases tip <;> rfl
 have value : s.getMem (Finish.field (word idx) 2107064)=(splitNode u₀).z :=
   congrArg Triple.z ((Finish.stored_eq s (word idx)).trans read.read)
 constructor
 · cases tip
   · exact peep (by unfold placed;decide) j10648 pc ok rfl rfl rfl rfl
   · exact peep (by unfold placed;decide) t10648 pc ok rfl rfl rfl rfl
 · rw [atNext,q,value,← show (splitNode v₀).z=0#64 from r.top]
   simp only [bne_iff_ne,ite_not]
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
variable {m f : Nat} {p : Fill.Plan}
variable {h : Hash} {c : Ctx} {l r : Tr} {state : St} {e : Half}
variable {I : Fill.Store p} {out : Fill.Status} {fuel fee : Nat}
variable {u₀ v₀ : Node} {vs : List Node}
variable {tip : Bool} {idx : Nat}
theorem compare (r : Line tip s idx n v₀) (pc : s.pc=atPC tip 10632)
   (read : Rec s (word idx) u₀) :
   ∃ t k,Peek s t k∧k≤6∧t.pc=(if u₀=v₀ then atPC tip 10656 else atPC tip 10600):=by
 simp only [words3]
 obtain ⟨u1,pc1⟩:=checkX r pc read
 by_cases ex : (splitNode u₀).x=(splitNode v₀).x
 · rw [if_pos ex] at pc1
   obtain ⟨u2,pc2⟩:=checkY (r.move u1) pc1 (recSame read u1.mem)
   by_cases ey : (splitNode u₀).y=(splitNode v₀).y
   · rw [if_pos ey] at pc2
     obtain ⟨u3,pc3⟩:=checkZ (r.move (u1.trans u2)) pc2 (recSame read (u1.trans u2).mem)
     exact ⟨_,_,(u1.trans u2).trans u3,by decide,by simpa only [ex,ey,true_and] using pc3⟩
   · rw [if_neg ey] at pc2
     exact ⟨_,_,u1.trans u2,by decide,by rw [if_neg (fun h=>ey h.2.1)]; exact pc2⟩
 · rw [if_neg ex] at pc1
   exact ⟨_,_,u1,by decide,by rw [if_neg (fun h=>ex h.1)];exact pc1⟩
shrincs_block atTwin:=run 10656 1
shrincs_block finishFlag:=run 11104 1
theorem on_twin (pc : s.pc=atPC tip 10656) :
   ∃ t n,Peek s t n∧n≤1∧t.pc=word 11104:=by
 cases tip
 · exact ⟨s,0,⟨⟨Steps.refl _,rfl,rfl,fun _ _ _=>rfl⟩,fun _ _=>rfl⟩,by decide,pc⟩
 · exact ⟨_,1,peep (by unfold placed;decide) atTwin pc (by trivial) rfl rfl rfl rfl,by decide,rfl⟩
theorem finish_flag (pc : s.pc=word 11104) (key : s.getReg .x10=0∨s.getReg .x10=1) :
   ∃ t,Quiet s t 1∧t.pc=word 11108∧t.getReg .x10=s.getReg .x10:=by
 let u:=finishFlag.res.toState s
 have body:=block (by unfold placed;decide) finishFlag pc (by trivial)
 have read : u.getReg .x10=s.getReg .x10 &&& 1#64:=rfl
 refine ⟨u,⟨body,rfl,rfl,?_⟩,rfl,?_⟩
 · intro j lo hi
   interval_cases j <;> rfl
 · rcases key with eq | eq <;> rw [read,eq] <;> rfl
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
variable {m f : Nat} {p : Fill.Plan}
variable {h : Hash} {c : Ctx} {l r : Tr} {state : St} {e : Half}
variable {I : Fill.Store p} {out : Fill.Status} {fuel fee : Nat}
variable {u₀ v₀ : Node} {vs : List Node}
variable {tip : Bool} {idx : Nat}
theorem word_add32 (x y : Word) : (BinOp.w .add).eval x y =
  ((x+y).setWidth 32).signExtend 64:=by
 rw [BitVec.setWidth_add _ _ (by decide)]
 rfl
theorem word_small (h : n<2^31) : ((word n).setWidth 32).signExtend 64=word n:=by
 change ((word n).truncate 32).signExtend 64=_
 rw [Nodes.truncate,(smallWord n h).1]
theorem dec32 (h : n < 150810) :
  (BinOp.w .add).eval (word (n+1)) 0xffffffffffffffff#64=word n:=by
 rw [word_add32,word_pred,word_small (by omega)]
theorem field_advance (fit : idx < 150810) :
  Finish.field (word idx) 2107064 + 32#64=Finish.field (word (idx+1)) 2107064:=by
 have scaled (j : Nat) (h : j≤150810) :
   Finish.field (word j) 2107064=word (j*32+2107064):=by
  apply BitVec.eq_of_toNat_eq
  rw [Finish.field,word,word,BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
   BitVec.toNat_ofNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
   Nat.mod_eq_of_lt (by omega : j<2^64),Nat.mod_eq_of_lt (by omega : j*2^5<2^64)]
  rfl
 rw [scaled _ fit.le,scaled _ (by omega)]
 change word (idx*32+2107064)+word 32=_
 rw [word,word,word,← BitVec.ofNat_add]
 congr 1
 omega
theorem flag_next (fit : idx+n < 150810) :
   (BinOp.sltu.eval (word (idx+1)) (word (idx+n+1)) ^^^ 1#64) =
     if n=0 then 1#64 else 0#64:=by
 rw [BinOp.eval,BitVec.ult_eq_decide,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
   Nat.mod_eq_of_lt (by omega : idx+1 < 2^64),Nat.mod_eq_of_lt (by omega : idx+n+1 < 2^64)]
 by_cases e : n=0
 · rw [if_pos e,decide_eq_false (by omega : ¬idx+1 < idx+n+1)];rfl
 · rw [if_neg e,decide_eq_true (by omega : idx+1 < idx+n+1)];rfl
theorem small_zero (h : n < 150810) : word n=0#64 ↔ n=0:=by
 rw [BitVec.toNat_eq,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
 rfl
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
variable {m f : Nat} {p : Fill.Plan}
variable {h : Hash} {c : Ctx} {l r : Tr} {state : St} {e : Half}
variable {I : Fill.Store p} {out : Fill.Status} {fuel fee : Nat}
variable {u₀ v₀ : Node} {vs : List Node}
variable {tip : Bool} {idx : Nat}
shrincs_block advanceT:=run 10600 6
shrincs_block advanceJ:=run 11048 6
def stepOn (tip : Bool) (s : MachineState) :=
 if tip then advanceT.res.toState s else advanceJ.res.toState s
theorem shift (r : Line tip s idx n v₀) (pc : s.pc=atPC tip 10600) :
   Quiet s (stepOn tip s) 6 ∧
   (stepOn tip s).getReg .x11=word n ∧
   (stepOn tip s).getReg .x10=(if n=0 then 1#64 else 0#64) ∧
   (stepOn tip s).pc=(if n=0 then word 11104 else atPC tip 10624):=by
 have co:=r.fits
 have cnt : (stepOn tip s).getReg .x11 =
     (BinOp.w .add).eval (s.getReg .x11) 0xffffffffffffffff#64:=by cases tip <;> rfl
 rw [r.todo,dec32 (by omega)] at cnt
 have flag : (stepOn tip s).getReg .x10 =
     (BinOp.sltu.eval (s.getReg .x15) (s.getReg (boundReg tip)) ^^^ 1#64):=by
   cases tip <;> rfl
 rw [r.ix,r.limit,flag_next co] at flag
 have test : (stepOn tip s).pc =
     if (stepOn tip s).getReg .x11 == 0#64 then word 11104 else atPC tip 10624:=by
   cases tip <;> rfl
 refine ⟨⟨?_,by cases tip <;> rfl,by cases tip <;> rfl,?_⟩,cnt,flag,?_⟩
 · cases tip
   · exact block (by unfold placed;decide) advanceJ pc (by trivial)
   · exact block (by unfold placed;decide) advanceT pc (by trivial)
 · intro j lo hi
   cases tip <;> interval_cases j <;> rfl
 · rw [test,cnt]
   simp only [beq_iff_eq,small_zero (show n<150810 by omega)]
theorem forward (r : Line tip s idx (n+1) v₀) (pc : s.pc=atPC tip 10600) :
   Quiet s (stepOn tip s) 6∧(stepOn tip s).pc=atPC tip 10624 ∧
     Line tip (stepOn tip s) (idx+1) n v₀ := by
 obtain ⟨move,cnt,flag,test⟩:=shift r pc
 have h:=r.fits
 have bound : (stepOn tip s).getReg (boundReg tip)=s.getReg (boundReg tip):=by cases tip <;> rfl
 have ptr : (stepOn tip s).getReg (ptrReg tip)=s.getReg (ptrReg tip) + 32#64:=by cases tip <;> rfl
 have num : (stepOn tip s).getReg .x15=s.getReg .x15 + 1#64:=by cases tip <;> rfl
 have sign : (stepOn tip s).getReg .x17=s.getReg .x17:=by cases tip <;> rfl
 have same : idx+1+n=idx+(n+1):=by omega
 refine ⟨move,test,⟨by omega,flag,cnt,?_,?_,?_,?_,?_,?_,?_,r.top⟩⟩
 · rw [bound,r.limit,same]
 · rw [ptr,r.loc,field_advance (by omega)]
 · rw [num,r.ix,word_succ]
 · cases tip <;> exact r.lo
 · cases tip <;> exact r.hi
 · rw [sign,r.neg,same]
 · cases tip <;> exact r.one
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
variable {m f : Nat} {p : Fill.Plan}
variable {h : Hash} {c : Ctx} {l r : Tr} {state : St} {e : Half}
variable {I : Fill.Store p} {out : Fill.Status} {fuel fee : Nat}
variable {u₀ v₀ : Node} {vs : List Node}
variable {tip : Bool} {idx : Nat}
theorem final_item (r : Line tip s idx 0 v₀) (pc : s.pc=atPC tip 10624) :
  ∃ t,Quiet s t 9∧t.pc=word 11108∧t.getReg .x10=1:=by
 obtain ⟨a,pc1⟩:=bypass r pc
 rw [if_pos rfl] at pc1
 obtain ⟨b,_,flag,pc2⟩:=shift (r.move a) pc1
 rw [if_pos rfl] at pc2 flag
 obtain ⟨_,q,end_,ok⟩:=finish_flag pc2 (.inr flag)
 exact ⟨_,(a.toQuiet.trans b).trans q,end_,ok.trans flag⟩
theorem older (r : Line tip s idx (n+1) v₀) (pc : s.pc=atPC tip 10624)
  (read : Rec s (word idx) u₀) :
  ∃ t k,Peek s t k∧k≤8∧t.pc=(if u₀=v₀ then atPC tip 10656 else atPC tip 10600):=by
 obtain ⟨a,pc1⟩:=bypass r pc
 rw [if_neg (Nat.succ_ne_zero _)] at pc1
 obtain ⟨_,_,b,price,at_⟩:=compare (r.move a) pc1 (recSame read a.mem)
 exact ⟨_,_,a.trans b,by omega,at_⟩
theorem twins (r : Line tip s idx vs.length v₀) (pc : s.pc=atPC tip 10624)
   (data : stores s idx vs) :
   ∃ t k,Quiet s t k∧k≤14*vs.length+9∧t.pc=word 11108 ∧
     t.getReg .x10=(if vs.contains v₀ then 0 else 1):=by
 induction vs generalizing s idx with
 | nil =>
   obtain ⟨_,q,loc,ok⟩:=final_item r pc
   exact ⟨_,_,q,by decide,loc,ok⟩
 | cons x xs ih =>
   have start : Line tip s idx (xs.length+1) v₀ := r
   obtain ⟨u,fee,q,lim,test⟩:=older start pc data.head
   rw [List.length_cons,no_twin]
   by_cases eq : x=v₀
   · rw [if_pos eq] at test ⊢
     obtain ⟨t,_,end_,cost,last⟩:=on_twin test
     have zero:=((start.move q).move end_).eq0
     obtain ⟨_,done,at_,val⟩:=finish_flag last (.inl zero)
     exact ⟨_,_,(q.toQuiet.trans end_.toQuiet).trans done,by omega,at_,val.trans zero⟩
   · rw [if_neg eq] at test ⊢
     obtain ⟨w,pc',next⟩:=forward (start.move q) test
     obtain ⟨_,_,walk,cost,loc,res⟩ := ih next pc' (data.tail.same (w.mem.trans q.mem))
     exact ⟨_,_,(q.toQuiet.trans w).trans walk,by omega,loc,res⟩
theorem exit_twins (r : Line tip s idx vs.length v₀) (pc : s.pc=atPC tip 10624)
  (data : stores s idx vs) (ok : Saved b a s) (sp : a.getReg .x2=word (b+208))
  (space : Space b) :
  ∃ t k,Steps keygenImage s k k t∧k≤14*vs.length+15∧Return a t∧t.mem=s.mem ∧
   t.getReg .x10=(if vs.contains v₀ then 0 else 1):=by
 obtain ⟨_,_,q,cost,at_,res⟩:=twins r pc data
 obtain ⟨path,ret,value,mem⟩:=exit space sp (q.move ok) at_
 exact ⟨_,_,q.path.trans path,by omega,ret,mem.trans q.mem,value.trans res⟩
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
variable {m f : Nat} {p : Fill.Plan}
variable {h : Hash} {c : Ctx} {l r : Tr} {state : St} {e : Half}
variable {I : Fill.Store p} {out : Fill.Status} {fuel fee : Nat}
variable {u₀ v₀ : Node} {vs : List Node}
variable {tip : Bool} {idx : Nat}
shrincs_block guardT:=run 10536 3
shrincs_block guardJ:=run 10984 3
def guard (tip : Bool) (s : MachineState) :=
 if tip then guardT.res.toState s else guardJ.res.toState s
def baseReg (tip : Bool) : Reg:=if tip then .x15 else .x17
def bankReg (tip : Bool) : Reg:=if tip then .x17 else .x13
def tagReg (tip : Bool) : Reg:=if tip then .x16 else .x5
structure StartScan (tip : Bool) (s : MachineState) (idx n : Nat) (v : Node) : Prop where
 fits : idx+n < 150810
 count : s.getReg .x11=word (n+1)
 base : s.getReg (baseReg tip)=word idx
 raw : s.getReg (tagReg tip)=word (idx+n) <<< (32:Nat)
 store : s.getReg (bankReg tip)=2107048#64
 lo : s.getReg .x12=(splitNode v).x
 hi : s.getReg (hiReg tip)=(splitNode v).y
 top : (splitNode v).z=0
theorem add32 (ok : n+m < 2^31) :
  (BinOp.w .add).eval (word n) (word m)=word (n+m):=by
 rw [word_add32,show word n+word m=word (n+m) by unfold word;rw [BitVec.ofNat_add],word_small ok]
theorem guard_entry (r : StartScan tip s idx n v₀) (pc : s.pc=atPC tip 10536) :
   Quiet s (guard tip s) 3∧(guard tip s).pc=atPC tip 10548 ∧
     StartScan tip (guard tip s) idx n v₀ ∧ (guard tip s).getReg (boundReg tip)=word (idx+n+1):=by
 have lim:=r.fits
 have u : (guard tip s).getReg (boundReg tip) =
     (BinOp.w .add).eval (s.getReg .x11) (s.getReg (baseReg tip)):=by cases tip <;> rfl
 rw [r.count,r.base,add32 (by omega),show n+1+idx=idx+n+1 by omega] at u
 have test : (guard tip s).pc=if !BitVec.ult (s.getReg (baseReg tip))
     ((guard tip s).getReg (boundReg tip)) then word 11108 else atPC tip 10548:=by
   cases tip <;> rfl
 rw [r.base,u,BitVec.ult_eq_decide,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
   Nat.mod_eq_of_lt (by omega : idx<2^64),Nat.mod_eq_of_lt (by omega : idx+n+1<2^64),
   decide_eq_true (by omega : idx < idx+n+1)] at test
 refine ⟨⟨?_,by cases tip <;> rfl,by cases tip <;> rfl,?_⟩,test,
   ⟨lim,?_,?_,?_,?_,?_,?_,r.top⟩,u⟩
 · cases tip
   · exact block (by unfold placed;decide) guardJ pc (by trivial)
   · exact block (by unfold placed;decide) guardT pc (by trivial)
 · intro j lo hi
   cases tip <;> interval_cases j <;> rfl
 · cases tip <;> exact r.count
 · cases tip <;> exact r.base
 · cases tip <;> exact r.raw
 · cases tip <;> exact r.store
 · cases tip <;> exact r.lo
 · cases tip <;> exact r.hi
def zext (v : Word):=(v <<< (32:Nat)) >>> (32:Nat)
theorem zext_word (lim : n≤150810) : zext (word n)=word n:=by
 apply BitVec.eq_of_toNat_eq
 rw [zext,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
 simp only [word,BitVec.toNat_ofNat]
 omega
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
variable {m f : Nat} {p : Fill.Plan}
variable {h : Hash} {c : Ctx} {l r : Tr} {state : St} {e : Half}
variable {I : Fill.Store p} {out : Fill.Status} {fuel fee : Nat}
variable {u₀ v₀ : Node} {vs : List Node}
variable {tip : Bool} {idx : Nat}
shrincs_block argsT:=run 10548 13
shrincs_block argsJ:=run 10996 13
def prepare (tip : Bool) (s : MachineState) :=
 if tip then argsT.res.toState s else argsJ.res.toState s
theorem prepare_line (r : StartScan tip s idx n v₀) (pc : s.pc=atPC tip 10548)
   (bound : s.getReg (boundReg tip)=word (idx+n+1)) :
   Quiet s (prepare tip s) 13∧(prepare tip s).pc=atPC tip 10624 ∧
     Line tip (prepare tip s) idx n v₀ := by
 have lim:=r.fits
 have ix : (prepare tip s).getReg .x15=zext (s.getReg (baseReg tip)) + 1#64:=by
   cases tip <;> rfl
 have ptr : (prepare tip s).getReg (ptrReg tip) =
     ((zext (s.getReg (baseReg tip))) <<< (5:Nat)) + s.getReg (bankReg tip) + 16#64:=by
   cases tip <;> rfl
 have neg : (prepare tip s).getReg .x17=0#64 - (s.getReg (tagReg tip) >>> (32:Nat)):=by
   cases tip <;> rfl
 have edge : (prepare tip s).getReg (boundReg tip)=zext (s.getReg (boundReg tip)):=by
   cases tip <;> rfl
 rw [r.base,zext_word (by omega),word_succ] at ix
 rw [r.base,zext_word (by omega),r.store,BitVec.add_assoc] at ptr
 rw [r.raw] at neg
 rw [bound,zext_word (by omega)] at edge
 refine ⟨⟨?_,by cases tip <;> rfl,by cases tip <;> rfl,?_⟩,by cases tip <;> rfl,
   ⟨lim,by cases tip <;> rfl,?_,edge,ptr,ix,?_,?_,?_,by cases tip <;> rfl,r.top⟩⟩
 · cases tip
   · exact block (by unfold placed;decide) argsJ pc (by trivial)
   · exact block (by unfold placed;decide) argsT pc (by trivial)
 · intro j lo hi
   cases tip <;> interval_cases j <;> rfl
 · cases tip <;> exact r.count
 · cases tip <;> exact r.lo
 · cases tip <;> exact r.hi
 · rw [neg]
   exact congrArg (fun x=>0#64-x) (zext_word lim.le)
theorem unique_return (r : StartScan tip s idx vs.length v₀) (pc : s.pc=atPC tip 10536)
  (data : stores s idx vs) (ok : Saved b a s) (sp : a.getReg .x2=word (b+208))
  (space : Space b) :
  ∃ t k,Steps keygenImage s k k t∧k≤14*vs.length+31∧Return a t∧t.mem=s.mem ∧
   t.getReg .x10=(if vs.contains v₀ then 0 else 1):=by
 obtain ⟨g,loc,r',edge⟩:=guard_entry r pc
 obtain ⟨prep,start,line⟩ := prepare_line r' loc edge
 have q:=g.trans prep
 obtain ⟨_,_,path,cost,ret,mem,res⟩:=exit_twins line start (data.same q.mem) (q.move ok) sp space
 exact ⟨_,_,q.path.trans path,by omega,ret,mem.trans q.mem,res⟩
end A156.KG.Child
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
attribute [local irreducible] topRows afterFiveRows play picked Fill.go front chart
variable {xs : List Node} {h : Hash} {sk : SecretKey}
def HasReciprocal (s : MachineState):=s.getMem 16777136#64=magic
theorem from_rows (r : BeforeMatch h sk a xs) (call : Installed .key (invoke .key a) t xs)
  (e : Entry (fillArg t)) : HasReciprocal (Fill.newRoot t):=by
 have init : a.getMem 16777136#64=magic :=
  (r.image (by decide)).trans (Group.loaded_magic sk)
 have begin_:=(called r.toCurrent).2.2.1 16777136#64 (by decide) (by decide)
 have mid:=call.mem 16777136#64 (by unfold Stable OutsideTree;decide) (by decide)
 have end_:=Fill.spill_away (Room.root .key) (Fill.top_args e).sp 16777136#64 (by decide)
 exact end_.trans (mid.trans (begin_.trans init))
def WithLiteral : Prop :=
 ∀ (h : Hash) (xs : List Node) (s t : MachineState),
  KeyPrepared s xs→ Installed .key s t xs→ Root.Entry (fillArg t)→
  HasReciprocal (Fill.newRoot t)→
  ∃ T : Fill.Store Fill.topPlan,T.live Fill.topState (Fill.newRoot t) ∧
   Fill.Next T h (context xs) (side 0) (side 1) 9 0 (rootSP .key) ∧
   Fill.Batches T h xs
theorem actual (work : WithLiteral) : Finish.Search:=by
 intro h sk a rows start
 obtain ⟨call,prep⟩:=begin_key start
 obtain ⟨t,_,_,step,cap,node⟩:=installed (Nodes.single .key) prep.toPrepared
 obtain ⟨enter,entry,_⟩:=launchFill node.pc node.sp (node.mem.saved prep.saved)
 obtain ⟨T,init,children,batch⟩:=work h rows _ t prep node entry (from_rows start node entry)
 have next:=Fill.root_calls (Fill.run_root prep node entry init children) batch
 obtain ⟨_,_,_,_,w,ret,fee⟩:=realize h rows enter next
 have path:=(Walk.ordinary (call.trans step)).trans w
 unfold allowed at fee
 refine ⟨_,_,_,_,path,ret,?_⟩
 rw [Nat.add_assoc]
 omega
theorem certified (work : WithLiteral) :
  Assembly.GenSimulation ∧ ∀ sk,Fast keygenImage (.keygen sk) :=
 Finish.certified (actual work)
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
def pos (b j : Nat):=word b + word j
theorem posAddr (r : Child.Space b) (h : j < 208) : (pos b j).toNat=b+j:=by
 have:=r.above.top
 rw [pos,word,word,← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
theorem posSafe (r : Child.Space b) (h : j < 208) (a : j%8=0) :
  accessValid (pos b j) 8=true:=by
 have:=r.above.top
 have:=r.above.align
 simp only [accessValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq,posAddr r h]
 change b+j+8 ≤ 16777216∧_
 omega
theorem posReg (r : Child.Space b) (h : j < 208) (a : j%8=0) (sp : s.getReg .x2=word b) :
  accessValid (s.getReg .x2+word j) 8=true:=by
 rw [sp];exact posSafe r h a
theorem cursor_bounds (h : k < 512) (g : j < 11) :
  8424808 ≤ (alignToDword (cellAt .key k j)).toNat ∧
  (alignToDword (cellAt .key k j)).toNat < 8447336:=by
 rw [alignToDword_toNat,cell_pos .key h g,show (cursorBase .key).toNat=8424808 by rfl]
 omega
theorem cursorAligned (h : k < 512) (g : j < 11) :
  (cellAt .key k j).toNat % 4=0:=by
 rw [cell_pos .key h g,show (cursorBase .key).toNat=8424808 by rfl]
 omega
theorem cursor_apart {j' k' : Nat} (h : k<512) (g : j<11) (h' : k'<512)
    (g' : j'<11) (ne : k≠k' ∨ j≠j') : cellAt .key k j ≠ cellAt .key k' j' := by
  intro e
  have t:=congrArg BitVec.toNat e
  rw [cell_pos .key h g,cell_pos .key h' g'] at t
  omega
def put32 (s : MachineState) (v : Word) (x : U32) (k : Nat) :=
 (s.setWord32 v x).setPC (word (k+4))
variable {rd rs : Reg} {δ : Word} {x32 : U32}
theorem sw (p : Child.placed k) (code : Child.raw k=some (.store .w rs rd δ,1))
   (pc : s.pc=word k) (loc : s.getReg rs + δ=v) (ok : accessValid v 4=true)
   (val : (s.getReg rd).truncate 32=x32) : Steps keygenImage s 1 1 (put32 s v x32 k):=by
 apply Child.instruction p code pc
 rw [Micro.exec,loc,show StoreKind.w.width=4 by rfl,ok,if_pos rfl,
   StoreKind.write,val,pc,show word k + 4=word (k+4) by unfold word;rw [BitVec.ofNat_add];rfl]
 rfl
theorem away32 (ne : w≠alignToDword v) : (put32 s v x32 k).getMem w=s.getMem w:=by
 rw [put32,MachineState.getMem_setPC,MachineState.setWord32,MachineState.getMem_setMem_ne ne]
theorem read32 (al : v.toNat%4=0) (al' : w.toNat%4=0) :
  (put32 s v x32 k).getWord32 w=(if w=v then x32 else s.getWord32 w) :=
 Nodes.read_after_write _ _ al al' _ _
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
def addrReg (tip : Bool) : Reg:=if tip then .x14 else .x6
def lhs (tip : Bool) : Reg:=if tip then .x13 else .x14
def rhs (tip : Bool) : Reg:=if tip then .x13 else .x15
def dstReg (tip : Bool) : Reg:=if tip then .x10 else .x6
def after (tip : Bool) (pc : Nat):=if tip then word pc else word (pc+460)
structure Edges (tip : Bool) (s : MachineState) (L R : U32) : Prop where
 left : (s.getReg (lhs tip)).truncate 32=L
 right : (if tip then 4294967295#32 else (s.getReg (rhs tip)).truncate 32)=R
structure AnswerAt (s : MachineState) (b : Nat) (a : Answer) : Prop where
 x : s.getMem (pos b 16)=a.extractLsb' 0 64
 y : s.getMem (pos b 24)=a.extractLsb' 64 64
 z : s.getMem (pos b 32)=a.extractLsb' 128 64
 key : HasReciprocal s
structure Readout (tip : Bool) (s : MachineState) (idx n : Nat) (L R : U32)
  : Prop where
 count : s.getReg .x10=word n
 next : s.getReg .x11=word (n+1)
 base : s.getReg (baseReg tip)=word idx
 bank : tip=false→ s.getReg .x13=2107048#64
 edges : Edges tip s L R
structure Before (tip : Bool) (s : MachineState) (k idx n : Nat) (L R : U32) : Prop where
 pc : s.pc=after tip 10412
 id : k < 512
 fits : idx+n < 150810
 seen : cursorField s k 7=small n
 base : cursorField s k 5=small idx
 ptrSeen : s.getReg .x8=cellAt .key k 7
 ptrData : s.getReg (addrReg tip)=Child.ptr k
 bank : tip=false→ s.getReg .x13=2107048#64
 edges : Edges tip s L R
structure Bump (s t : MachineState) (k n : Nat) : Prop where
 count : cursorField t k 7=small (n+1)
 same : ∀ i j,i<512→ j<11→ i≠k∨j≠7→ cursorField t i j=cursorField s i j
 far : ∀ x,x ≠ alignToDword (cellAt .key k 7)→ t.getMem x=s.getMem x
theorem effect (hk : k < 512)
   (e : t.mem=(s.setWord32 (cellAt .key k 7) (small (n+1))).mem) :
   Bump s t k n:=by
 have value : ∀ x,t.getWord32 x=(s.setWord32 (cellAt .key k 7) (small (n+1))).getWord32 x:=by
   intro x
   simp only [MachineState.getWord32,MachineState.getMem,e]
 have al:=cursorAligned hk (show 7<11 by decide)
 refine ⟨?_,?_,?_⟩
 · rw [cursorField,value,Nodes.read_after_write _ _ al al,if_pos rfl]
 · intro i j hi hj ne
   rw [cursorField,value,Nodes.read_after_write _ _ al (cursorAligned hi hj),
     if_neg (cursor_apart hi hj hk (by decide) ne)]
   rfl
 · intro x ne
   rw [MachineState.getMem,e]
   exact away32 (k:=0) ne
theorem Bump.safe (d : Bump s t k n) (hk : k<512) (hi : 8447336 ≤ v.toNat) :
  t.getMem v=s.getMem v:=by
 apply d.far
 intro eq
 rw [eq] at hi
 have:=cursor_bounds hk (show 7 < 11 by decide)
 omega
theorem Bump.reply (d : Bump s t k n) (hk : k<512) (v : Child.Space b)
  (a : AnswerAt s b ans) : AnswerAt t b ans:=by
 have:=v.low
 refine ⟨(d.safe hk ?_).trans a.x,(d.safe hk ?_).trans a.y,(d.safe hk ?_).trans a.z,
  (d.safe hk (v:=16777136#64) (by decide)).trans a.key⟩
 all_goals rw [posAddr v (by decide)];omega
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
def atN (tip : Bool) (q : Nat):=if tip then q else q+460
theorem plus_one (flag : Child.placed j)
  (op : Child.raw j=some (.alu .x11 .add (.reg .x10) (.imm 1),1))
  (pc : s.pc=word j) (count : s.getReg .x10=word n) :
  Steps keygenImage s 1 1 (Fill.see s j .x11 (n+1)):=by
 apply Child.instruction flag op pc
 change some ((s.setReg .x11 (s.getReg .x10 + 1#64)).setPC (s.pc+4))=_
 rw [pc,show word j+4=word (j+4) by unfold word;rw [BitVec.ofNat_add];rfl,count,word_succ]
 rfl
def getCount (tip : Bool) (s : MachineState) (n : Nat):=Fill.see s (atN tip 10412) .x10 n
def getBase (tip : Bool) (s : MachineState) (idx n : Nat) :=
 Fill.see (getCount tip s n) (atN tip 10416) (baseReg tip) idx
def inc (tip : Bool) (s : MachineState) (idx n : Nat) :=
 Fill.see (getBase tip s idx n) (atN tip 10420) .x11 (n+1)
def increased (tip : Bool) (s : MachineState) (k idx n : Nat) :=
 put32 (inc tip s idx n) (cellAt .key k 7) (small (n+1)) (atN tip 10424)
theorem count_walk (r : Before tip s k idx n L R) :
  Steps keygenImage s 4 4 (increased tip s k idx n):=by
 have h:=r.fits
 have first:=Child.load (m:=atN tip 10412) (rs:=.x8) (rd:=.x10) (δ:=0#64) (l:=.w)
  (s:=s) (n:=n) (by cases tip <;> unfold Child.placed <;> decide) (by cases tip <;> rfl)
  (by cases tip <;> exact r.pc) (by rw [r.ptrSeen,BitVec.add_zero])
  (Child.access32 r.id (show 7<11 by decide)) r.seen (by omega) (.inl rfl)
 have second:=Child.branch_read (s:=getCount tip s n)
  (m:=atN tip 10416) (rs:=addrReg tip) (rd:=baseReg tip) (j:=5) (k:=k) (n:=idx)
  (by cases tip <;> unfold Child.placed <;> decide) (by cases tip <;> rfl)
  (by cases tip <;> rfl) (by cases tip <;> exact r.ptrData) r.id (by decide) r.base (by omega)
 have third:=plus_one (s:=getBase tip s idx n) (n:=n) (j:=atN tip 10420)
  (by cases tip <;> unfold Child.placed <;> decide) (by cases tip <;> rfl)
  (by cases tip <;> rfl) (by cases tip <;> rfl)
 have last:=sw (s:=inc tip s idx n) (rs:=.x8) (rd:=.x11) (δ:=0#64)
  (k:=atN tip 10424) (x32:=small (n+1)) (by cases tip <;> unfold Child.placed <;> decide)
  (by cases tip <;> rfl) (by cases tip <;> rfl)
  (by rw [BitVec.add_zero];cases tip <;> exact r.ptrSeen)
  (Child.access32 r.id (show 7<11 by decide)) (Nodes.truncate _)
 exact ((first.trans second).trans third).trans last
theorem count (r : Before tip s k idx n L R) (hk : Child.Saved b a s) (sp : Child.Space b) :
   ∃ t,Steps keygenImage s 4 4 t∧Child.Saved b a t∧Readout tip t idx n L R ∧
     t.pc=after tip 10428∧Bump s t k n:=by
 let u:=increased tip s k idx n
 have moves : Bump s u k n:=effect r.id (by cases tip <;> rfl)
 have same (j : Nat) (lo : 0<j) (hi : j<10) :
     u.getReg (frameReg j)=s.getReg (frameReg j):=by
   cases tip <;> interval_cases j <;> rfl
 refine ⟨u,count_walk r,⟨by cases tip <;> exact hk.sp,?_,
   fun j lo hi=>(same j lo hi).trans (hk.pass j lo hi)⟩,
   ⟨by cases tip <;> rfl,by cases tip <;> rfl,by cases tip <;> rfl,?_,?_⟩,
   by cases tip <;> rfl,moves⟩
 · intro j lo hi
   have:=sp.low
   exact (moves.safe r.id (by rw [sp.above.addr hi];omega)).trans (hk.bank j lo hi)
 · rintro rfl
   exact r.bank rfl
 · exact ⟨by cases tip <;> exact r.edges.left,by cases tip <;> exact r.edges.right⟩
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
shrincs_block calcT:=run 10428 21
shrincs_block calcJ:=run 10888 19
def compute (tip : Bool) (s : MachineState) :=
 if tip then calcT.res.toState s else calcJ.res.toState s
def calcN (tip : Bool):=if tip then 21 else 19
def emitPC (tip : Bool):=if tip then word 10512 else word 10964
theorem priced (pc : s.pc=after tip 10428)
   (r : Child.Space b) (save : Child.Saved b a s) :
   Steps keygenImage s (calcN tip) (calcN tip+6) (compute tip s) ∧
     Child.Saved b a (compute tip s)∧(compute tip s).pc=emitPC tip ∧
     (compute tip s).mem=s.mem:=by
 have q j:=posReg (s:=s) (j:=j) r
 refine ⟨?_,⟨by cases tip <;> exact save.sp,by cases tip <;> exact save.bank,?_⟩,
   by cases tip <;> rfl,by cases tip <;> rfl⟩
 · cases tip
   · exact Child.block (by unfold Child.placed;decide) calcJ pc
       ⟨q 16 (by decide) (by decide) save.sp,q 24 (by decide) (by decide) save.sp,
         q 32 (by decide) (by decide) save.sp⟩
   · exact Child.block (by unfold Child.placed;decide) calcT pc
       ⟨q 16 (by decide) (by decide) save.sp,q 24 (by decide) (by decide) save.sp,
         q 32 (by decide) (by decide) save.sp⟩
 · intro j lo hi
   have eq : (compute tip s).getReg (frameReg j)=s.getReg (frameReg j):=by
     cases tip <;> interval_cases j <;> rfl
   exact eq.trans (save.pass j lo hi)
theorem offset (lim : k<150810) :
  (word k <<< (32:Nat)) >>> (27:Nat)=word k <<< (5:Nat):=by
 apply BitVec.eq_of_toNat_eq
 rw [BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,BitVec.toNat_shiftLeft,
  Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.shiftLeft_eq,
  word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : k<2^64),
  Nat.mod_eq_of_lt (by omega : k*2^32<2^64),Nat.mod_eq_of_lt (by omega : k*2^5<2^64)]
 omega
theorem computed (a : Readout tip s idx n L R) (lim : idx+n < 150810) :
   (compute tip s).getReg (dstReg tip)=Finish.entry (word (idx+n)) ∧
   (compute tip s).getReg (tagReg tip)=word (idx+n) <<< (32:Nat) ∧
   (compute tip s).getReg (bankReg tip)=2107048#64:=by
 have total : s.getReg .x10 + s.getReg (baseReg tip)=word (idx+n):=by
   rw [a.count,a.base,BitVec.add_comm,word,word,word,BitVec.ofNat_add]
 have v : (compute tip s).getReg (tagReg tip)=
     (s.getReg .x10 + s.getReg (baseReg tip)) <<< (32:Nat):=by cases tip <;> rfl
 rw [total] at v
 have bank : (compute tip s).getReg (bankReg tip)=2107048#64:=by
   cases tip
   · exact a.bank rfl
   · rfl
 have sum : (compute tip s).getReg (dstReg tip) =
     ((compute tip s).getReg (tagReg tip) >>> (27:Nat)) + (compute tip s).getReg (bankReg tip):=by
   cases tip
   · rw [BitVec.add_comm];rfl
   · rfl
 rw [v,bank,offset lim] at sum
 exact ⟨sum,v,bank⟩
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
structure Insertion (tip : Bool) (s : MachineState) (idx n : Nat) (x : Node)
  (L R : U32) : Prop extends StartScan tip s idx n x where
 dest : s.getReg (dstReg tip)=Finish.entry (word (idx+n))
 edges : Edges tip s L R
theorem values (reply : AnswerAt s b ans) (sp : s.getReg .x2=word b) :
  (compute tip s).getReg .x12=(splitNode (project 120 ans)).x ∧
  (compute tip s).getReg (hiReg tip)=(splitNode (project 120 ans)).y:=by
 have low : (compute tip s).getReg .x12=s.getMem (s.getReg .x2+word 16):=by cases tip <;> rfl
 have high : (compute tip s).getReg (hiReg tip) =
   Leaf.upper (s.getMem (s.getReg .x2+word 24)) (s.getMem (s.getReg .x2+word 32))
    (s.getMem 16777136#64) 170:=by cases tip <;> rfl
 have magic_ok:=reply.key
 unfold HasReciprocal at magic_ok
 rw [sp] at low high
 rw [low,high,← pos,← pos,← pos,magic_ok,reply.x,reply.y,reply.z]
 exact ⟨(Chain.project120 ans).1,(Chain.project120 ans).2.1⟩
theorem projected (r : Readout tip s idx n L R) (cap : idx+n < 150810)
   (reply : AnswerAt s b ans) (sp : s.getReg .x2=word b) :
   Insertion tip (compute tip s) idx n (project 120 ans) L R:=by
 obtain ⟨ptr,tag,store⟩:=computed r cap
 obtain ⟨lo,hi⟩:=values (tip:=tip) reply sp
 refine ⟨⟨cap,?_,?_,tag,store,lo,hi,(Chain.project120 ans).2.2.symm⟩,ptr,?_,?_⟩
 · cases tip <;> exact r.next
 · cases tip <;> exact r.base
 · cases tip <;> exact r.edges.left
 · cases tip <;> exact r.edges.right
theorem ready_to_write (r : Before tip s k idx n L R) (hk : Child.Saved b a s)
  (room : Child.Space b) (reply : AnswerAt s b ans) :
  ∃ t,Steps keygenImage s (4+calcN tip) (4+(calcN tip+6)) t ∧
   Child.Saved b a t∧Insertion tip t idx n (project 120 ans) L R ∧
   t.pc=emitPC tip∧Bump s t k n:=by
 obtain ⟨u,p,saved,row,pc,e⟩:=count r hk room
 obtain ⟨q,bank,here,same⟩:=priced pc room saved
 refine ⟨_,p.trans q,bank,projected row r.fits (e.reply r.id room reply) saved.sp,here,?_⟩
 have fw (i j : Nat) : cursorField (compute tip u) i j=cursorField u i j:=by
  simp only [cursorField,MachineState.getWord32,MachineState.getMem,same]
 refine ⟨(fw _ _).trans e.count,fun i j hi hj ne=>(fw i j).trans (e.same _ _ hi hj ne),?_⟩
 intro x ne
 exact (congrFun same x).trans (e.far _ ne)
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
def atRec (k j : Nat):=Finish.entry (word k) + word j
theorem rec_addr (h : k<150810) (hj : j<32) :
  (atRec k j).toNat=2107048+32*k+j:=by
 rw [atRec,Finish.entry,Finish.field,word,word,BitVec.toNat_add,BitVec.toNat_add,
  BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
  BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show k<2^64 by omega),
  Nat.mod_eq_of_lt (show k*2^5<2^64 by omega)]
 omega
theorem rec_bound (h : k<150810) (hj : j<32) :
  2107048 ≤ (atRec k j).toNat∧(atRec k j).toNat < 8424808:=by
 rw [rec_addr h hj];omega
theorem rec_align32 (h : k<150810) (hj : j<32) (a : j%4=0) :
  (atRec k j).toNat%4=0:=by rw [rec_addr h hj];omega
theorem rec_safe32 (h : k<150810) (hj : j<32) (a : j%4=0) :
  accessValid (atRec k j) 4=true:=by
 simp only [accessValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq,rec_addr h hj]
 change 2107048+32*k+j+4 ≤ 16777216∧_
 omega
theorem rec_safe64 (h : k<150810) (hj : j<32) (a : j%8=0) :
  accessValid (atRec k j) 8=true:=by
 simp only [accessValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq,rec_addr h hj]
 change 2107048+32*k+j+8 ≤ 16777216∧_
 omega
theorem rec_link (h : k<150810) (hl : j=24∨j=28) :
  alignToDword (atRec k j)=atRec k 24:=by
 apply BitVec.eq_of_toNat_eq
 rw [alignToDword_toNat,rec_addr h (by omega),rec_addr h (by decide)]
 omega
theorem rec_zero (k : Nat) : atRec k 0=Finish.entry (word k):=BitVec.add_zero _
theorem rec_ok (h : k<150810) : Readable (Finish.entry (word k)) :=
 ⟨rec_safe64 h (show 16<32 by decide) (by decide),
  rec_safe64 h (show 8<32 by decide) (by decide),
  rec_safe64 h (show 0<32 by decide) (by decide)⟩
theorem rec_identity (h : k<150810) (u : i<150810) (hj : j<32) (hm : m<32)
  (e : atRec i m=atRec k j) : i=k∧m=j:=by
 have q:=congrArg BitVec.toNat e
 rw [rec_addr h hj,rec_addr u hm] at q
 omega
theorem frame_safe (sp : Child.Space b) (lo : 10≤j) (hi : j<14) :
  15704888 ≤ (frameAt (b+96) j).toNat:=by
 have:=sp.low
 rw [sp.above.addr hi];omega
theorem outside_record (h : k<150810) (x : Word) (safe : x.toNat<2107048∨8424808≤x.toNat)
  (j : Nat) (hj : j<32) : x≠atRec k j:=by
 intro e
 rw [e] at safe
 have:=rec_bound h hj
 omega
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
shrincs_block tripleT:=run 10512 3
shrincs_block tripleJ:=run 10964 3
def deposit (tip : Bool) (s : MachineState) :=
 if tip then tripleT.res.toState s else tripleJ.res.toState s
def linksPC (tip : Bool):=if tip then word 10524 else word 10976
theorem record_value (r : Insertion tip s idx n x L R) :
  Leaf.Put (Finish.entry (word (idx+n))) (splitNode x) s (deposit tip s):=by
 intro v
 have row : (deposit tip s).getMem v =
   if v=s.getReg (dstReg tip)+16#64 then 0#64
   else if v=s.getReg (dstReg tip)+8#64 then s.getReg (hiReg tip)
   else if v=s.getReg (dstReg tip)+0#64 then s.getReg .x12
   else s.getMem v:=by cases tip <;> rfl
 rw [row,r.dest,r.hi,r.lo,BitVec.add_zero,r.top]
 rfl
theorem bank_saved (r : Insertion tip s idx n x L R) (h : Child.Saved b a s)
   (room : Child.Space b) : Child.Saved b a (deposit tip s):=by
 refine ⟨by cases tip <;> exact h.sp,?_,?_⟩
 · intro j lo hi
   have old:=outside_record r.fits (frameAt (b+96) j)
     (Or.inr (by have:=frame_safe room lo hi;omega))
   have ne:=old 0 (by decide)
   rw [rec_zero] at ne
   exact ((record_value r).outside ne (old 8 (by decide)) (old 16 (by decide))).trans (h.bank j lo hi)
 · intro j lo hi
   have eq : (deposit tip s).getReg (frameReg j)=s.getReg (frameReg j):=by
     cases tip <;> interval_cases j <;> rfl
   exact eq.trans (h.pass j lo hi)
theorem deposit_keep (r : Insertion tip s idx n x L R) :
   Insertion tip (deposit tip s) idx n x L R:=by
 refine ⟨⟨r.fits,?_,?_,?_,?_,?_,?_,r.top⟩,?_,?_,?_⟩
 · cases tip <;> exact r.count
 · cases tip <;> exact r.base
 · cases tip <;> exact r.raw
 · cases tip <;> exact r.store
 · cases tip <;> exact r.lo
 · cases tip <;> exact r.hi
 · cases tip <;> exact r.dest
 · cases tip <;> exact r.edges.left
 · cases tip <;> exact r.edges.right
theorem deposit_path (r : Insertion tip s idx n x L R) (pc : s.pc=emitPC tip) :
   Steps keygenImage s 3 3 (deposit tip s)∧(deposit tip s).pc=linksPC tip:=by
 have ok : Readable (s.getReg (dstReg tip)):=by rw [r.dest];exact rec_ok r.fits
 refine ⟨?_,by cases tip <;> rfl⟩
 cases tip
 · exact Child.block (by unfold Child.placed;decide) tripleJ pc ok
 · exact Child.block (by unfold Child.placed;decide) tripleT pc ok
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
def lowPC (tip : Bool):=if tip then 10524 else 10976
def highPC (tip : Bool):=if tip then 10532 else 10980
def overhead (tip : Bool):=if tip then 3 else 2
def first (tip : Bool) (s : MachineState) (k : Nat) (l : U32) :=
 put32 s (atRec k 24) l (lowPC tip)
shrincs_block negOne:=run 10528 1
def both (tip : Bool) (s : MachineState) (k : Nat) (l : U32) :=
 if tip then negOne.res.toState (first tip s k l) else first tip s k l
def linked (tip : Bool) (s : MachineState) (k : Nat) (l r : U32) :=
 put32 (both tip s k l) (atRec k 28) r (highPC tip)
theorem before_hi (r : Insertion tip s idx n x L R) (pc : s.pc=linksPC tip) :
   Steps keygenImage s (overhead tip-1) (overhead tip-1) (both tip s (idx+n) L):=by
 have first_step:=sw (k:=lowPC tip) (s:=s) (rs:=dstReg tip) (rd:=lhs tip)
   (δ:=24#64) (by cases tip <;> unfold Child.placed <;> decide) (by cases tip <;> rfl)
   (by cases tip <;> exact pc) (by rw [r.dest]; rfl)
   (rec_safe32 r.fits (show 24<32 by decide) (by decide)) r.edges.left
 cases tip
 · exact first_step
 · have mid:=Child.block (s:=first true s (idx+n) L)
     (by unfold Child.placed;decide) negOne rfl (by trivial)
   exact first_step.trans mid
theorem link_walk (r : Insertion tip s idx n x L R) (pc : s.pc=linksPC tip) :
   Steps keygenImage s (overhead tip) (overhead tip) (linked tip s (idx+n) L R) ∧
   (linked tip s (idx+n) L R).pc=atPC tip 10536:=by
 let mid:=both tip s (idx+n) L
 have right : (mid.getReg (rhs tip)).truncate 32=R:=by
   rw [← r.edges.right]
   cases tip
   · rfl
   · have v : mid.getReg (rhs true)=0xffffffffffffffff#64:=rfl
     rw [v,if_pos rfl];decide
 have ptr : mid.getReg (dstReg tip)=Finish.entry (word (idx+n)):=by
   cases tip <;> exact r.dest
 have pass:=sw (k:=highPC tip) (s:=mid) (rs:=dstReg tip) (rd:=rhs tip)
   (δ:=28#64) (by cases tip <;> unfold Child.placed <;> decide) (by cases tip <;> rfl)
   (by cases tip <;> rfl) (by rw [ptr];rfl)
   (rec_safe32 r.fits (show 28<32 by decide) (by decide)) right
 have path:=(before_hi r pc).trans pass
 exact ⟨path.of_eq (by cases tip <;> rfl) (by cases tip <;> rfl),by cases tip <;> rfl⟩
theorem link_regs (r : Insertion tip s idx n x L R) :
   StartScan tip (linked tip s (idx+n) L R) idx n x:=by
 refine ⟨r.fits,?_,?_,?_,?_,?_,?_,r.top⟩
 · cases tip <;> exact r.count
 · cases tip <;> exact r.base
 · cases tip <;> exact r.raw
 · cases tip <;> exact r.store
 · cases tip <;> exact r.lo
 · cases tip <;> exact r.hi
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
structure PairAt (s : MachineState) (k : Nat) (L R : U32) : Prop where
 left : s.getWord32 (atRec k 24)=L
 right : s.getWord32 (atRec k 28)=R
structure Typed (s : MachineState) (k : Nat) (x : Node) (L R : U32) : Prop where
 valid : k<150810
 record : Rec s (word k) x
 pair : PairAt s k L R
theorem adjacent (u v : Word) (l : u.toNat%4=0) (r : v.toNat%4=0) (ne : u≠v)
  (q : t.mem=(put32 s u L i).mem) :
  (put32 t v R j).getWord32 u=L∧(put32 t v R j).getWord32 v=R:=by
 have same : t.getWord32 u=(put32 s u L i).getWord32 u:=by
  simp only [MachineState.getWord32,MachineState.getMem,q]
 exact ⟨(read32 r l).trans ((if_neg ne).trans (same.trans
  ((read32 l l).trans (if_pos rfl)))),(read32 r r).trans (if_pos rfl)⟩
theorem pair_frame (u v : Word) (q : t.mem=(put32 s u L i).mem)
   (m : alignToDword u=u) (g : alignToDword v=u) (x : Word) (ne : x≠u) :
   (put32 t v R j).getMem x=s.getMem x :=
 (away32 (show x≠alignToDword v by rw [g];exact ne)).trans
   ((congrFun q x).trans (away32 (s:=s) (x32:=L) (k:=i) (by rw [m];exact ne)))
theorem write_plain (h : k<150810) (q : t.mem=(put32 s (atRec k 24) L i).mem) :
  PairAt (put32 t (atRec k 28) R j) k L R ∧
  ∀ x,x≠atRec k 24→ (put32 t (atRec k 28) R j).getMem x=s.getMem x:=by
 have p:=rec_align32 h (show 24 < 32 by decide) (by decide)
 have w:=rec_align32 h (show 28 < 32 by decide) (by decide)
 have ne : atRec k 24≠atRec k 28:=fun e =>
  (by decide : 24≠(28:Nat)) (rec_identity (j:=28) (m:=24) h h (by decide) (by decide) e).2
 have ok:=adjacent (R:=R) (j:=j) _ _ p w ne q
 exact ⟨⟨ok.1,ok.2⟩,pair_frame _ _ q (rec_link h (by decide)) (rec_link h (by decide))⟩
theorem write_links (h : k<150810) :
  PairAt (linked tip s k L R) k L R ∧
  ∀ x,x≠atRec k 24→ (linked tip s k L R).getMem x=s.getMem x:=by
 have q : (both tip s k L).mem=(first tip s k L).mem:=by cases tip <;> rfl
 exact write_plain (i:=lowPC tip) (j:=highPC tip) (R:=R) (L:=L) (s:=s) (t:=both tip s k L) h q
theorem link_saves (h : k<150810) (room : Child.Space b) (sv : Child.Saved b a s) :
   Child.Saved b a (linked tip s k L R):=by
 refine ⟨by cases tip <;> exact sv.sp,?_,?_⟩
 · intro j lo hi
   have sep:=outside_record h (frameAt (b+96) j)
     (Or.inr (by have:=frame_safe room lo hi;omega))
   exact ((write_links (tip:=tip) (s:=s) (L:=L) (R:=R) h).2 _ (sep 24 (by decide))).trans
     (sv.bank j lo hi)
 · intro j lo hi
   have eq : (linked tip s k L R).getReg (frameReg j)=s.getReg (frameReg j):=by
     cases tip <;> interval_cases j <;> rfl
   exact eq.trans (sv.pass j lo hi)
theorem immutable_value (_h : k<150810) (stored : Rec s (word k) x)
  (protect : ∀ j,j≤16→ t.getMem (atRec k j)=s.getMem (atRec k j)) :
  Rec t (word k) x:=by
 have low:=protect 0 (by decide)
 rw [rec_zero] at low
 refine ⟨stored.valid,?_⟩
 rw [← stored.read,loadAt,loadAt,low]
 exact congrArg₂ (fun y z=>Triple.mk _ y z) (protect 8 (by decide)) (protect 16 (by decide))
theorem save_result (r : Insertion tip s idx n x L R) :
  Typed (linked tip (deposit tip s) (idx+n) L R) (idx+n) x L R:=by
 have cap : (word (idx+n)).toNat<150810:=by
  have:=r.fits
  rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  exact r.fits
 obtain ⟨pair,stay⟩:=write_links (tip:=tip) (s:=deposit tip s) (L:=L) (R:=R) r.fits
 refine ⟨r.fits,immutable_value r.fits (s:=deposit tip s) ⟨cap,(record_value r).read⟩ ?_,pair⟩
 intro j hj
 apply stay
 intro e
 have:=(rec_identity (m:=j) (j:=24) r.fits r.fits (by decide) (by omega) e).2
 omega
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
def Clear (k : Nat) (v : Word) := ∀ j,j<32→ v≠atRec k j
structure Inserted (s t : MachineState) (k idx n : Nat) (x : Node) (L R : U32) : Prop where
 valid : k<512
 new : Typed t (idx+n) x L R
 count : cursorField t k 7=small (n+1)
 same : ∀ i j,i<512→ j<11→ i≠k∨j≠7→ cursorField t i j=cursorField s i j
 other : ∀ v,v≠alignToDword (cellAt .key k 7)→ Clear (idx+n) v→ t.getMem v=s.getMem v
theorem rest (r : Insertion tip s idx n x L R) (natural : Clear (idx+n) v) :
   (linked tip (deposit tip s) (idx+n) L R).getMem v=s.getMem v:=by
 have low:=natural 0 (by decide)
 rw [rec_zero] at low
 have hi:=(write_links (s:=deposit tip s) (tip:=tip) (L:=L) (R:=R) r.fits).2
 exact (hi v (natural 24 (by decide))).trans
   ((record_value r).outside low (natural 8 (by decide)) (natural 16 (by decide)))
theorem write_effect (h : k<512) (bump : Bump a s k n) (r : Insertion tip s idx n x L R) :
   Inserted a (linked tip (deposit tip s) (idx+n) L R) k idx n x L R:=by
 have intact (i j : Nat) (hi : i<512) (hj : j<11) :
     cursorField (linked tip (deposit tip s) (idx+n) L R) i j=cursorField s i j:=by
   have different:=outside_record r.fits _ (Or.inr (cursor_bounds hi hj).1)
   unfold cursorField MachineState.getWord32
   rw [rest r different]
 exact ⟨h,save_result r,(intact _ _ h (by decide)).trans bump.count,
   fun i j hi hj ne=>(intact i j hi hj).trans (bump.same i j hi hj ne),
   fun v ne ok=>(rest r ok).trans (bump.far v ne)⟩
theorem Inserted.keep (r : Inserted s t k idx n x L R) (h : i<150810)
   (ne : i≠idx+n) (hj : j<32) : t.getMem (atRec i j)=s.getMem (atRec i j):=by
 apply r.other
 · intro e
   have c:=(rec_bound h hj).2
   rw [e] at c
   have:=(cursor_bounds r.valid (show 7 < 11 by decide)).1
   omega
 · intro m hm eq
   exact ne (rec_identity (k:=idx+n) (j:=m) (m:=j) r.new.valid h hm hj eq).1
theorem Inserted.original (r : Inserted s t k idx n x L R) (h : i<150810)
  (ne : i≠idx+n) (old : Rec s (word i) y) : Rec t (word i) y :=
 immutable_value h old (fun _ hj=>r.keep h ne (by omega))
theorem Inserted.typed {L' R' : U32} (r : Inserted s t k idx n x L R)
    (ne : i≠idx+n) (old : Typed s i y L' R') : Typed t i y L' R' := by
  have atLink (j : Nat) (h : j=24∨j=28) : t.getWord32 (atRec i j)=s.getWord32 (atRec i j):=by
    unfold MachineState.getWord32
    rw [rec_link old.valid h,r.keep old.valid ne (show 24<32 by decide)]
  exact ⟨old.valid,r.original old.valid ne old.record,
    (atLink 24 (by decide)).trans old.pair.left,(atLink 28 (by decide)).trans old.pair.right⟩
theorem Inserted.away (r : Inserted s t k idx n x L R)
   (safe : v.toNat<2107048∨8447336≤v.toNat) : t.getMem v=s.getMem v:=by
 apply r.other
 · intro e
   have:=cursor_bounds r.valid (show 7<11 by decide)
   rw [e] at safe
   omega
 · exact outside_record r.new.valid _ (by omega)
theorem Inserted.older {vs : List Node} (r : Inserted s t k idx vs.length x L R)
    (prev : Child.stores s idx vs) : Child.stores t idx vs:=by
  intro j y atJ
  have len:=(List.getElem?_eq_some_iff.mp atJ).1
  have:=r.new.valid
  exact r.original (by omega) (by omega) (prev _ _ atJ)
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
theorem transport {L' R' : U32} (e : t.mem=s.mem) (r : Typed s i x L' R') :
    Typed t i x L' R' := by
  have eq (v) : t.getWord32 v=s.getWord32 v:=by
    simp only [MachineState.getWord32,MachineState.getMem,e]
  exact ⟨r.valid,recSame r.record e,(eq _).trans r.pair.left,(eq _).trans r.pair.right⟩
theorem Inserted.move (r : Inserted s t k idx n x L R) (e : u.mem=t.mem) :
  Inserted s u k idx n x L R:=by
 have eq (i j) : cursorField u i j=cursorField t i j:=by
  simp only [cursorField,MachineState.getWord32,MachineState.getMem,e]
 exact ⟨r.valid,transport e r.new,(eq _ _).trans r.count,
  fun i j h g ne=>(eq _ _).trans (r.same i j h g ne),
  fun v ne ok=>(congrFun e v).trans (r.other v ne ok)⟩
def prepareN (tip : Bool):=if tip then 31 else 28
theorem install (r : Before tip s k idx n L R) (hk : Child.Saved b a s)
   (room : Child.Space b) (reply : AnswerAt s b ans) :
   ∃ t,Steps keygenImage s (prepareN tip) (prepareN tip+6) t ∧
     Child.Saved b a t∧StartScan tip t idx n (project 120 ans) ∧
     t.pc=atPC tip 10536∧Inserted s t k idx n (project 120 ans) L R:=by
 obtain ⟨u,p,saved,row,pc,e⟩:=ready_to_write r hk room reply
 obtain ⟨q,go⟩:=deposit_path row pc
 have new:=deposit_keep row
 obtain ⟨w,at_⟩:=link_walk new go
 have path:=(p.trans q).trans w
 exact ⟨_,path.of_eq (by cases tip <;> rfl) (by cases tip <;> rfl),
   link_saves row.fits room (bank_saved row saved room),link_regs new,at_,write_effect r.id e row⟩
theorem answer {vs : List Node} (r : Before tip s k idx vs.length L R) (hk : Child.Saved b a s)
    (room : Child.Space b) (reply : AnswerAt s b ans) (sp : a.getReg .x2=word (b+208))
    (prev : Child.stores s idx vs) :
    ∃ t n,Steps keygenImage s n (n+6) t∧n+6 ≤ 14*vs.length+68 ∧
      Return a t∧Inserted s t k idx vs.length (project 120 ans) L R ∧
      t.getReg .x10=(if vs.contains (project 120 ans) then 0 else 1):=by
  obtain ⟨u,write,saved,start,here,e⟩:=install r hk room reply
  obtain ⟨_,_,q,fee,ret,mem,ok⟩:=unique_return start here (e.older prev) saved sp room
  have bound : prepareN tip≤31:=by cases tip <;> decide
  exact ⟨_,_,(write.trans q).of_eq rfl (by omega),by omega,ret,e.move mem,ok⟩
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
structure Sent (s : MachineState) (b i j n : Nat) (x y : Node) : Prop where
 src : s.getReg .x10=pos b 48
 len : s.getReg .x11=64
 dst : s.getReg .x12=pos b 16
 call : s.getReg .x5=0
 slot : ∀ u < 8,s.getMem (pos b (48+8*u))=(Chain.words 3 i j n [x,y]).getD u 0
theorem plus (b i j : Nat) : pos b i + word j=pos b (i+j):=by
 unfold pos word
 rw [BitVec.add_assoc,BitVec.ofNat_add]
theorem Sent.input (z : Sent s b i j n x y) (r : Child.Space b) :
   hashInput s=request 3 i j n [x,y]:=by
 have bound : (Chain.words 3 i j n [x,y]).length ≤ 8:=by rw [Chain.words,packet_length];change 2*2+2 ≤ 8;decide
 have d:=blend_packet _ [x,y] (frame_lt 3 i j n [x,y])
 have e : request 3 i j n [x,y]=Flow.one (blend (Chain.words 3 i j n [x,y])):=by
   rw [Chain.words,d,Chain.request,circuit,if_neg (by decide),Nat.zero_mod,Nat.zero_mul,Nat.add_zero]
   rfl
 rw [e,hashInput,z.src,z.len]
 refine Sigma.ext rfl (heq_of_eq ?_)
 have:=r.above.align
 have:=r.above.top
 refine KeyPrefix.aligned_read s (pos b 48) 8 _ ?_ ?_ ?_
 · rw [posAddr r (by decide)];omega
 · rw [posAddr r (by decide)];omega
 · intro u hu
   rw [show pos b 48 + BitVec.ofNat 64 (8*u)=pos b (48+8*u) from plus b 48 (8*u)]
   exact (z.slot u hu).trans (blend_extract _ 8 u bound).symm
theorem Sent.valid (z : Sent s b i j n x y) (r : Child.Space b) :
  hashArgumentsValid s=true:=by
 have:=r.above.top
 have:=r.above.align
 simp only [hashArgumentsValid,z.src,z.dst,z.len,rangeValid,
  Bool.and_eq_true,decide_eq_true_eq,posAddr r (show 48<208 by decide),
  posAddr r (show 16<208 by decide)]
 change ((((_∧(0 < 64∧64%64=0))∧b+48+64≤16777216)∧_)∧b+16+32≤16777216)
 omega
theorem ecall (pc : s.pc=after tip 10408) :
   fetch keygenImage s=some (.base .ECALL):=by
 cases tip
 · exact (show CodeAt keygenImage (word 10868) (0x73#32 :: (Child.cut 10868).tail)
     from (show Child.placed 10868 by unfold Child.placed;decide).atPC).fetch s pc
 · exact (show CodeAt keygenImage (word 10408) (0x73#32 :: (Child.cut 10408).tail)
     from (show Child.placed 10408 by unfold Child.placed;decide).atPC).fetch s pc
theorem Sent.path (z : Sent s b i j n x y) (r : Child.Space b) (pc : s.pc=after tip 10408)
  (h : Hash) : let q:=request 3 i j n [x,y]
  Walk keygenImage h s (writeHash s (h q)) [(q,h q)] 1 130 1 :=
 Walk.hash (ecall pc) z.call (z.valid r) (z.input r)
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
def Private (b : Nat) (s t : MachineState) := ∀ v : Word,
  v.toNat < b+16∨b+112 ≤ v.toNat→ t.getMem v=s.getMem v
theorem Private.trans (p : Private b s t) (q : Private b t u) : Private b s u :=
 fun v h=>(q v h).trans (p v h)
theorem Private.cursors (p : Private b s t) (r : Child.Space b) (hk : k<512) (hj : j<11) :
  cursorField t k j=cursorField s k j:=by
 have:=(cursor_bounds hk hj).2
 have:=r.low
 unfold cursorField MachineState.getWord32
 rw [p _ (by left;omega)]
theorem Private.old {vs : List Node} (p : Private b s t) (r : Child.Space b)
    (fits : idx + vs.length ≤ 150810) (prev : Child.stores s idx vs) :
    Child.stores t idx vs:=by
  intro j y get
  have:=(List.getElem?_eq_some_iff.mp get).1
  have fit : idx+j < 150810:=by omega
  apply immutable_value fit (prev _ _ get)
  intro k hk
  have:=(rec_bound fit (show k<32 by omega)).2
  have:=r.low
  exact p _ (by left;omega)
theorem Private.key (p : Private b s t) (r : Child.Space b)
  (m : HasReciprocal s) : HasReciprocal t:=by
 have:=r.above.top
 exact (p 16777136#64 (by right;change _ ≤ 16777136;omega)).trans m
theorem Private.stack (p : Private b s t) (r : Child.Space b)
  (save : Child.Saved b a s) (sp : t.getReg .x2=s.getReg .x2)
  (reg : ∀ j,0<j→ j<10→ t.getReg (frameReg j)=s.getReg (frameReg j)) :
  Child.Saved b a t:=by
 refine ⟨sp.trans save.sp,?_,fun j lo hi=>(reg j lo hi).trans (save.pass j lo hi)⟩
 intro j lo hi
 exact (p _ (by right;rw [r.above.addr hi];omega)).trans (save.bank j lo hi)
theorem sent_private (dst : s.getReg .x12=pos b 16) (r : Child.Space b) :
   Private b s (writeHash s ans):=by
 intro v h
 apply KeyPrefix.writeHash_getMem_ne
 all_goals
   rw [dst]
   intro eq
   subst v
 · rw [posAddr r (by decide)] at h; omega
 · rw [show pos b 16 + 8#64=pos b 24 from plus b 16 8,posAddr r (by decide)] at h;omega
 · rw [show pos b 16 + 16#64=pos b 32 from plus b 16 16,posAddr r (by decide)] at h;omega
 · rw [show pos b 16 + 24#64=pos b 40 from plus b 16 24,posAddr r (by decide)] at h;omega
theorem returned (dst : s.getReg .x12=pos b 16) (r : Child.Space b) (m : HasReciprocal s) :
  AnswerAt (writeHash s ans) b ans:=by
 have h:=writeHash_getMem_words s ans
 rw [dst,show pos b 16 + 8#64=pos b 24 from plus b 16 8,
  show pos b 16 + 16#64=pos b 32 from plus b 16 16] at h
 exact ⟨h.1,h.2.1,h.2.2.1,(sent_private dst r).key r m⟩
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
def bits2 (x y : Word):=(((y <<< (1:Nat)) &&& 2) ||| (x &&& 1)) <<< (40:Nat)
def shiftI (x : Word):=(x <<< (52:Nat)) >>> (36:Nat)
def shiftJ (x : Word):=(x <<< (59:Nat)) >>> (31:Nat)
def shiftN (x : Word):=(x <<< (57:Nat)) >>> (24:Nat)
def tipHeader (x y i j n : Word) :=
 bits2 x y ||| (((shiftJ j ||| shiftN n) ||| shiftI i) ||| 13056)
def pairHeader (x y i j : Word) :=
 ((shiftI i ||| shiftJ j) ||| 13056) ||| bits2 x y
theorem indexShift (h : i<412) : shiftI (word i)=fld i 16:=by
 apply BitVec.eq_of_toNat_eq
 rw [shiftI,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftRight_eq_div_pow,
  Nat.shiftLeft_eq,word,fld,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
 omega
theorem levelShift (h : j<22) : shiftJ (word j)=fld j 28:=by
 apply BitVec.eq_of_toNat_eq
 rw [shiftJ,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftRight_eq_div_pow,
  Nat.shiftLeft_eq,word,fld,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
 omega
theorem counterShift (h : n<42) : shiftN (word n)=fld n 33:=by
 apply BitVec.eq_of_toNat_eq
 rw [shiftN,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftRight_eq_div_pow,
  Nat.shiftLeft_eq,word,fld,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
 omega
theorem hi2 (x y : Node) :
  bits2 (splitNode x).z (splitNode y).z=fld (hi [x,y]) 40:=by
 have h (a : Node) : (splitNode a).z=BitVec.ofNat 64 (a.toNat / 2^128):=by
  apply BitVec.eq_of_toNat_eq
  simp only [splitNode,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat]
 rw [h,h,hi,hi,hi]
 rcases last_cases x with ex|ex <;> rcases last_cases y with ey|ey <;>
  rw [ex,ey] <;> decide +kernel
theorem tip_header (x y : Node) (ix : i<412) (level : j<22) (nonce : n<42) :
   tipHeader (splitNode x).z (splitNode y).z (word i) (word j) (word n)=
     word (frame 3 i j n [x,y]):=by
 have hh : hi [x,y] < 2^24:=by
   simp only [hi]
   rcases last_cases x with e|e <;> rcases last_cases y with f|f <;> rw [e,f] <;> decide
 have e : fld j 28 ||| fld n 33=fld j 28 + fld n 33:=by
   rw [BitVec.or_comm,show fld j 28=BitVec.ofNat 64 (j*2^28) by rfl,
     join_at _ _ _ (by omega),fld,← BitVec.ofNat_add,Nat.add_comm]
 rw [tipHeader,hi2,indexShift ix,levelShift level,counterShift nonce,e,
   Chain.addr_eq _ _ _ ix,← BitVec.or_assoc,stitch_header _ _ _ _ ix level (by omega),
   show (13056:Word)=BitVec.ofNat 64 13056 by rfl,join_at _ _ _ (by decide),word]
 apply congrArg (BitVec.ofNat 64)
 unfold frame hdr lowAddr
 rw [Nat.mod_eq_of_lt hh]
 omega
theorem pair_header (x y : Node) (ix : i<412) (level : j<22) :
   pairHeader (splitNode x).z (splitNode y).z (word i) (word j)=
     word (frame 3 i j 0 [x,y]):=by
 rw [← tip_header x y ix level (show 0<42 by decide),tipHeader,pairHeader,
   show shiftN (word 0)=0#64 by rfl,BitVec.or_zero,BitVec.or_comm (shiftI _),
   BitVec.or_comm (bits2 _ _)]
end A156.KG.Request
end
