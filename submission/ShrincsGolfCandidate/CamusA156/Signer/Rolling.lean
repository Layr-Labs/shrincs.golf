-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Signer.Threaded

/-! The lazy tree walk uses the parent link in each header, as does the
complete batch traversal. The first fill is special because returning to
the root ends this pass before consumption. A successful or failed step
prepays seven extra cycles for the root test, even on the loop-back path. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option exponentiation.threshold 2048

namespace A156.Sign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Pack A156.Flow A156.Trace A156.Frozen A156.Paid
open Heap (Block Channel Fork Before)
open Dir (Entries)
open Record (outputs)
open Compress (Port atPort)
open Advance (Live Quiet CacheAt Waiting closed Reply Rise Display Lists lhs rhs Counters Returned ticket)
open A156.Sign.Offer (add_left add_right Edit)
open A156.P2.Hard (prior)
open Fill (Pool Account weight rate used credit failure Called Home enter_left enter_right restore
  back enter finish done charge Took miss_run found_run attempt result found next_eq total Exit
  saturated extra inspect inspect_run)
open Lazy (visit consume openNode open_run after_fill hit no_record)
open Threaded (gate gate_yes gate_no mark inside)
namespace Rolling

def go (a b : Nat) := debit 3 ++ [jump ((b:Int)-(a+5))]

def code : Code :=
  inspect.reserve 4 ++
  (gate Fill.absent 7 1796 ++
  (enter ++
  (Batch.test.reserve 3 ++
  (gate Batch.isLeaf 47 1749 ++
  (Advance.oneLeaf ++
  (back.reserve 5 ++
  (Fill.finish ++
  (gate done 931 14 ++
  (mark.reserve 3 ++
  (gate inside 944 1796 ++
  (consume ++
  (go 1743 821 ++
  (openNode.reserve 4 ++
  (gate Tip.atEnd 1756 1776 ++
  (Advance.fail.reserve 4 ++
  (go 1770 821 ++
  (inspect.reserve 4 ++
  (gate Fill.absent 1783 951 ++
  (go 1790 14)))))))))))))))))))

theorem code_len : code.length=1796:=by
  simp only [code,List.length_append,Fill.fixed.2.2.2, Fill.fixed.1, Lazy.fixed.2.2.2.2, Lazy.fixed.1, Fill.fixed.2.1, Fill.fixed.2.2.1, Lazy.fixed.2.1, Lazy.fixed.2.2.1, Lazy.fixed.2.2.2.1]
  decide +kernel

theorem valid : Emit.valid code=true:=by
  simp only [code,Emit.valid_append,Fill.encodes.1,Fill.encodes.2.1,Fill.encodes.2.2.1,
    Fill.encodes.2.2.2,Advance.leaf_valid,Lazy.fixed_ok.1,Lazy.fixed_ok.2]
  decide +kernel

structure Region (im : Image) (i : Nat) : Prop where

  outerAt : Located im (i+0) (inspect.reserve 4)
  checkAt : Located im (i+7) (gate Fill.absent 7 1796)
  enterChildAt : Located im (i+14) (enter)
  testChildAt : Located im (i+41) (Batch.test.reserve 3)
  kindAt : Located im (i+47) (gate Batch.isLeaf 47 1749)
  tipAt : Located im (i+54) (Advance.oneLeaf)
  returnChildAt : Located im (i+821) (back.reserve 5)
  submitAt : Located im (i+829) (Fill.finish)
  againAt : Located im (i+931) (gate done 931 14)
  rootAt : Located im (i+938) (mark.reserve 3)
  endTestAt : Located im (i+944) (gate inside 944 1796)
  consumeAt : Located im (i+951) (consume)
  popAt : Located im (i+1743) (go 1743 821)
  nodeAt : Located im (i+1749) (openNode.reserve 4)
  quotaAt : Located im (i+1756) (gate Tip.atEnd 1756 1776)
  exhaustedAt : Located im (i+1763) (Advance.fail.reserve 4)
  skipAt : Located im (i+1770) (go 1770 821)
  innerAt : Located im (i+1776) (inspect.reserve 4)
  checkInnerAt : Located im (i+1783) (gate Fill.absent 1783 951)
  diveAt : Located im (i+1790) (go 1790 14)

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code} {lg lg' : Log}

theorem region (z : Located im i code) : Region im i:=by
  simp only [code,Located.append,Fill.fixed.2.2.2, Fill.fixed.1, Lazy.fixed.2.2.2.2, Lazy.fixed.1, Fill.fixed.2.1, Fill.fixed.2.2.1, Lazy.fixed.2.1, Lazy.fixed.2.2.1, Lazy.fixed.2.2.2.1] at z
  rcases z with ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17,f18,f19⟩
  exact ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17,f18,f19⟩

theorem jump_leg (z : Located im (i+a) (go a b)) (ha : a≤1796) (hb : b≤1796) :
    Leg im h (i+a) (i+b) s s 0 0 3 0 0:=by
  obtain ⟨x,y⟩:=Located.append.mp z
  have pay : Leg im h (i+a) (i+a+5) s s 0 1 3 0 0:=
    run_debit (by decide) (by decide) x
  have atJump : Here im (i+a+5) (jump (((i+b:Nat):Int)-↑(i+a+5))) := by
    rw [show (((i+b:Nat):Int)-↑(i+a+5))=(b:Int)-(a+5) by omega]
    exact y.head
  exact pay.seq (jump_ok atJump (by omega) (by decide))

def Via (h : Hash) (a b : Nat) (s t : MachineState) (c : Nat) (lg : Log) : Prop :=
  ∀ ⦃im i⦄, Region im i → Leg im h (i+a) (i+b) s t 0 0 (c+260*blocks lg) (blocks lg) lg.length

theorem Via.seq (z : Via h a b s t c lg) (w : Via h b d t u n lg') :
    Via h a d s u (c+n) (lg++lg') := by
  intro im i loc
  have eq : blocks (lg++lg')=blocks lg+blocks lg':=by
    rw [blocks,List.map_append,List.sum_append];rfl
  exact ((z loc).seq (w loc)).eq rfl (by omega) eq.symm List.length_append.symm

theorem Via.post (z : Via h a b s t c lg) (w : Via h b d t u n []) :
    Via h a d s u (c+n) lg :=by simpa only [List.append_nil] using z.seq w

theorem Via.pre (z : Via h a b s t c []) (w : Via h b d t u n lg) :
    Via h a d s u (c+n) lg :=by simpa only [List.nil_append] using z.seq w

theorem Via.relax (z : Via h a b s t c lg) (e : c≤n) : Via h a b s t n lg :=
  fun ⦃_ _⦄ f => (z f).weaken le_rfl le_rfl (by omega)

theorem part (z : Covers h l s t c lg)
    (whereAt : ∀ {im i}, Region im i → Located im (i+a) l)
    (len : l.length=b) : Via h a (a+b) s t c lg := by
  intro im i loc
  exact (z.exec (whereAt loc)).eq (by omega) rfl rfl rfl

theorem full (z : Via h 0 1796 s t c lg) : Covers h code s t c lg :=by
  intro im i loc
  exact (z (region loc)).eq (by rw [code_len]) rfl rfl rfl

theorem outer_end : Via h 938 944 s (mark.next s) 3 []:=by
  have a : Exec h (mark.reserve 3) s (mark.next s) 3 0 0:=Pack.exec h trivial (by decide) (by decide)
  exact part (a:=938) (b:=6) (Covers.nop a) @Region.rootAt rfl

theorem pop_return : Via h 1743 821 s s 3 []:=
  fun ⦃_ _⦄ g=>jump_leg g.popAt (by decide) (by decide)
theorem skip_return : Via h 1770 821 s s 3 []:=
  fun ⦃_ _⦄ g=>jump_leg g.skipAt (by decide) (by decide)
theorem start_inner : Via h 1790 14 s s 3 []:=
  fun ⦃_ _⦄ g=>jump_leg g.diveAt (by decide) (by decide)
theorem finished_step (e : done.read t=true) (x : Via h 14 931 s t c lg) :
    Via h 14 938 s t (4+c) lg:=by
  have j : Via h 931 938 t t 4 []:=fun ⦃_ _⦄ f=>gate_yes f.againAt e
  exact (x.post j).relax (by omega)
theorem continue_step (e : done.read t=false) (x : Via h 14 931 s t c lg) :
    Via h 14 14 s t (4+c) lg:=by
  have j : Via h 931 14 t t 4 []:=fun ⦃_ _⦄ f=>gate_no f.againAt e (by decide) (by decide)
  exact (x.post j).relax (by omega)

variable {z left right child : Block} {layout : Fork z left right b}
  {ctx : Ctx} {tl tr : Tr} {st st' : St} {stop base tree : Nat} {hist : Entries} {e h₀ : Half}
  {ok : Bool} {x₀ : VT} {pick : Option VT}

def Next (h : Hash) (ctx : Ctx) (tr : Tr) (k i depth : Nat) :=
  ∀ ⦃z stop st s⦄, Live ctx s z stop tr k i st → st.clean=true → s.getReg .x1=w z.base →
    Heap.start < z.base →
    let o := play h (nextM ctx tr k i st).run
    ∃ t c, Via h 41 821 s t c o.1 ∧ Account depth (c+7) st o.2.2 o.2.1 ∧ Returned z s t stop ∧
      Rise st o.2.2 o.2.1 ∧ Reply t (ticket (prior o.2.2).length o.2.1) o.2.2.clean ∧
      Live ctx t z stop tr k i o.2.2

theorem call_left (run : Next h ctx tl (k-1) (2*i) n)
    (a : Pool layout ctx s stop tl tr k i e p)
    (fr : s.getReg .x1=w z.base) (cl : closed e=true) (eq : e.xs.length=e.ys.length) :
    let o := play h (nextM ctx tl (k-1) (2*i) e.l).run
    ∃ t c, Via h 14 829 s t (16+c) o.1 ∧
      Called layout s t stop e p left n (c+7) e.l o.2.2 o.2.1 ∧
      Live ctx t left right.base tl (k-1) (2*i) o.2.2 ∧
      Live ctx t right stop tr (k-1) (2*i+1) e.r := by
  obtain ⟨u,go,ar⟩ := enter_left h fr a eq
  have a₀ := a.copy ar.mem
  have w₀ := a₀.waiting
  obtain ⟨v,c,x,pay,y,g,reply,out⟩ := run a₀.leftTree (Bool.and_eq_true_iff.mp cl).1 ar.frame
    (by have := z.begin;have := z.sorted;have := layout.left.before;have := layout.right.before;omega)
  have := a.limits;have := z.sorted;have := left.sorted;have := right.sorted
  have := layout.left.before;have := layout.right.before
  have same : Layout.Preserves u v z := fun _ hl => y.edit.before (by omega) (by omega)
  have w₁ := w₀.copy same y.parent (y.edit.after (by omega) (by omega)) (.left_call layout y)
  obtain ⟨r,reg,home⟩ := restore h fr ar y.regs w₁.toL w₁.header.lhs
  have ed := Edit.later layout.left y (stop:=stop) (by omega)
  have mem : Edit z s (back.next v) stop := by
    refine ⟨?_,?_⟩
    · intro j f o u m;exact (ed.range _ f o u m).trans (Batch.same ar.mem _)
    · intro j f o;exact (ed.keep _ f o).trans (Batch.same ar.mem _)
  have alt : Quiet right u v stop := by
    constructor
    · intro _ l;have := left.begin
      exact y.edit.before (by omega) (by omega)
    · intro _ l r _;exact y.edit.after (by omega) (by omega)
  refine ⟨_,c,(((part (a:=14) (b:=27) (Covers.nop go) @Region.enterChildAt Fill.fixed.1).seq x).post
    (part (a:=821) (b:=8) (Covers.nop r) @Region.returnChildAt Fill.fixed.2.1)).relax (by omega),
    ⟨reg,mem,home,w₁.quiet (Batch.quiet rfl) a.limits.2.1,pay,g,⟨reply.id,reply.flag⟩⟩,?_,?_⟩
  · exact out.copy (Batch.quiet rfl)
  · exact (a₀.rightTree.copy alt).copy (Batch.quiet rfl)


theorem call_right (run : Next h ctx tr (k-1) (2*i+1) n)
    (a : Pool layout ctx s stop tl tr k i e p)
    (fr : s.getReg .x1=w z.base) (cl : closed e=true) (eq : e.xs.length≠e.ys.length) :
    let o := play h (nextM ctx tr (k-1) (2*i+1) e.r).run
    ∃ t c, Via h 14 829 s t (16+c) o.1 ∧
      Called layout s t stop e p right n (c+7) e.r o.2.2 o.2.1 ∧
      Live ctx t left right.base tl (k-1) (2*i) e.l ∧
      Live ctx t right stop tr (k-1) (2*i+1) o.2.2 := by
  obtain ⟨u,go,ar⟩ := enter_right h fr a eq
  have a₀ := a.copy ar.mem
  have w₀ := a₀.waiting
  obtain ⟨v,c,x,pay,y,g,reply,out⟩ := run a₀.rightTree (Bool.and_eq_true_iff.mp cl).2 ar.frame
    (by have := z.begin;have := z.sorted;have := layout.left.before;have := layout.right.before;omega)
  have := a.limits;have := z.sorted;have := left.sorted;have := right.sorted
  have := layout.left.before;have := layout.right.before
  have same : Layout.Preserves u v z := fun _ hl => y.edit.before (by omega) (by omega)
  have w₁ := w₀.copy same (y.edit.before (by omega) (by omega)) y.parent (.right_call layout y)
  obtain ⟨r,reg,home⟩ := restore h fr ar y.regs w₁.toR w₁.header.lhs
  have ed := Edit.later layout.right y (stop:=stop) (by omega)
  have mem : Edit z s (back.next v) stop := by
    refine ⟨?_,?_⟩
    · intro j f o u m;exact (ed.range _ f o u m).trans (Batch.same ar.mem _)
    · intro j f o;exact (ed.keep _ f o).trans (Batch.same ar.mem _)
  have alt : Quiet left u v right.base := by
    constructor
    · intro _ l;have := right.begin
      exact y.edit.before (by omega) (by omega)
    · intro _ l r _;exact y.edit.before (by omega) (by omega)
  refine ⟨_,c,(((part (a:=14) (b:=27) (Covers.nop go) @Region.enterChildAt Fill.fixed.1).seq x).post
    (part (a:=821) (b:=8) (Covers.nop r) @Region.returnChildAt Fill.fixed.2.1)).relax (by omega),
    ⟨reg,mem,home,w₁.quiet (Batch.quiet rfl) a.limits.2.1,pay,g,⟨reply.id,reply.flag⟩⟩,?_,?_⟩
  · exact (a₀.leftTree.copy alt).copy (Batch.quiet rfl)
  · exact out.copy (Batch.quiet rfl)

theorem submit (a : Via h 14 829 s t c lg) (x : Exec h Fill.finish t u d 0 0) :
    Via h 14 931 s u (c+d) lg :=
  a.post (part (a:=829) (b:=102) (Covers.nop x) @Region.submitAt Fill.fixed.2.2.1)

theorem miss_left {lg : Log} (cl : closed e=true) (nil : e.q=[])
    (run : Via h 14 829 s t (16+c) lg)
    (a : Called layout s t stop e 0 left n (c+7) e.l st none)
    (dl : Live ctx t left right.base tl (k-1) (2*i) st)
    (dr : Live ctx t right stop tr (k-1) (2*i+1) e.r) :
    ∃ u d j, Via h 14 931 s u d lg ∧
      Took layout ctx s u stop tl tr k i n (d+7) e false {e with l:=st} j := by
  obtain ⟨lc,rc⟩ := Bool.and_eq_true_iff.mp cl
  have r := a.waiting
  have display := r.viewL.miss lc a.growth
  have pool : Pool layout ctx t stop tl tr k i {e with l:=st} 0 :=
    ⟨⟨r.header,r.toL,r.toR,⟨r.count.xs,r.count.ys,r.count.point⟩,r.lists,
      display,r.viewR⟩,dl,dr⟩
  obtain ⟨out,reg,f,rep⟩ := miss_run h a.reply
  refine ⟨Fill.halted.next t,16+c+7,0,submit run out,a.regs.trans reg,
    ⟨fun p l o u v => a.edit.range _ l o u v,fun p l o => a.edit.keep _ l o⟩,
    pool.copy rfl,⟨List.prefix_refl _,List.prefix_refl _,
      a.growth.part,List.prefix_refl _⟩,?_,?_,f,rfl,by simp,fun _ => nil⟩
  · simp only [closed,lc,rc,Bool.true_and,Bool.and_true];exact rep
  · have pay := a.bill
    simp only [Account,Option.isSome_none,Bool.false_eq_true,if_false,charge,weight,Fill.rate] at pay ⊢
    omega


theorem miss_right {lg : Log} (cl : closed e=true) (nil : e.q=[])
    (run : Via h 14 829 s t (16+c) lg)
    (a : Called layout s t stop e 0 right n (c+7) e.r st none)
    (dl : Live ctx t left right.base tl (k-1) (2*i) e.l)
    (dr : Live ctx t right stop tr (k-1) (2*i+1) st) :
    ∃ u d j, Via h 14 931 s u d lg ∧
      Took layout ctx s u stop tl tr k i n (d+7) e false {e with r:=st} j := by
  obtain ⟨lc,rc⟩ := Bool.and_eq_true_iff.mp cl
  have r := a.waiting
  have display := r.viewR.miss rc a.growth
  have pool : Pool layout ctx t stop tl tr k i {e with r:=st} 0 :=
    ⟨⟨r.header,r.toL,r.toR,⟨r.count.xs,r.count.ys,r.count.point⟩,r.lists,
      r.viewL,display⟩,dl,dr⟩
  obtain ⟨out,reg,f,rep⟩ := miss_run h a.reply
  refine ⟨Fill.halted.next t,16+c+7,0,submit run out,a.regs.trans reg,
    ⟨fun p l o u v => a.edit.range _ l o u v,fun p l o => a.edit.keep _ l o⟩,
    pool.copy rfl,⟨List.prefix_refl _,List.prefix_refl _,
      List.prefix_refl _,a.growth.part⟩,?_,?_,f,rfl,by simp,fun _ => nil⟩
  · simp only [closed,lc,rc,Bool.true_and,Bool.and_true];exact rep
  · have pay := a.bill
    simp only [Account,Option.isSome_none,Bool.false_eq_true,if_false,charge,weight,Fill.rate] at pay ⊢
    omega

theorem hit_left {lg : Log} (cl : closed e=true) (eq : e.xs.length=e.ys.length)
    (run : Via h 14 829 s t (16+c) lg)
    (a : Called layout s t stop e 0 left n (c+7) e.l st (some x₀))
    (dl : Live ctx t left right.base tl (k-1) (2*i) st)
    (dr : Live ctx t right stop tr (k-1) (2*i+1) e.r) :
    ∃ u d j, Via h 14 931 s u d lg ∧
      Took layout ctx s u stop tl tr k i n (d+7) e true (add_left b e st x₀) j := by
  obtain ⟨lc,rc⟩ := Bool.and_eq_true_iff.mp cl
  have clean : st.clean=true := a.growth.change.1
  have r := a.waiting
  have display := r.viewL.hit lc a.growth
  have size := display.exact_size clean
  rw [List.length_append,List.length_singleton] at size
  have id : t.getReg .x10=w (e.xs.length+1) := by rw [size];exact a.reply.id
  have pos := dl.at clean display (Advance.snoc_pos _ _)
  rw [List.length_append,List.length_singleton] at pos
  have got : Offer.Key t z left left (e.xs.length+1) x₀.val :=
    ⟨a.home.frame,a.home.owner,a.home.first,id,r.header.toHeader,pos.header.cell,pos.item.val⟩
  have room : e.xs.length < left.cap := by have := dl.limits.2.2.2.1;omega
  obtain ⟨u,j,sub,reg,ch,ls,rep,x⟩ := Offer.insert_left (e:=e) h r.lists eq room got st
  have f := found_run id (by have := left.lim;have := left.enough;omega) sub
  have := layout.left.before;have := layout.right.before;have := z.sorted;have := z.native_end
  have := left.sorted;have := right.sorted;have := dl.limits.1;have := dr.limits.1
  have l : Quiet left t u right.base :=
    ch.sub (.inl rfl) layout.left (by omega)
  have v : Quiet right t u stop :=
    ch.sibling (.inl rfl) layout.left layout.right (Or.inr dl.limits.1) dr.limits.2.1
  have wait : Waiting layout u (add_left b e st x₀) j := by
    refine ⟨ch.protected (.inl rfl) layout.left r.header,
      (Offer.safe_back l dl.limits.1).trans r.toL,(Offer.safe_back v dr.limits.1).trans r.toR,
      ⟨?_,?_,ch.point⟩,ls,display,r.viewR⟩
    · simp only [add_left,List.length_append,List.length_singleton];exact ch.len
    · exact (ch.same _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans r.count.ys
  have good : closed (add_left b e st x₀) = true := by simp [closed,add_left,clean,rc]
  refine ⟨u,16+c+52,j,submit run f,a.regs.trans reg,
    a.edit.trans (ch.edit (.inl rfl) layout.left (by omega)),
    ⟨wait,dl.copy l,dr.copy v⟩,
    ⟨List.prefix_append _ _,List.prefix_refl _,a.growth.part,List.prefix_refl _⟩,
    by rw [good];exact rep,?_,Fill.finished x ls,?_,fun _ => good,by simp⟩
  · have pay := a.bill
    simp only [Account,Option.isSome_some,if_true,charge,weight,add_left,credit,Fill.rate] at pay ⊢
    omega
  · simp only [total,add_left,List.length_append,List.length_singleton,Bool.toNat_true];omega


theorem hit_right {lg : Log} (cl : closed e=true) (eq : e.xs.length=e.ys.length+1)
    (run : Via h 14 829 s t (16+c) lg)
    (a : Called layout s t stop e 0 right n (c+7) e.r st (some x₀))
    (dl : Live ctx t left right.base tl (k-1) (2*i) e.l)
    (dr : Live ctx t right stop tr (k-1) (2*i+1) st) :
    ∃ u d j, Via h 14 931 s u d lg ∧
      Took layout ctx s u stop tl tr k i n (d+7) e true (add_right b e st x₀) j := by
  obtain ⟨lc,rc⟩ := Bool.and_eq_true_iff.mp cl
  have clean : st.clean=true := a.growth.change.1
  have r := a.waiting
  have display := r.viewR.hit rc a.growth
  have size := display.exact_size clean
  rw [List.length_append,List.length_singleton] at size
  have id : t.getReg .x10=w (e.ys.length+1) := by rw [size];exact a.reply.id
  have pos := dr.at clean display (Advance.snoc_pos _ _)
  rw [List.length_append,List.length_singleton] at pos
  have got : Offer.Key t z left right (e.ys.length+1) x₀.val :=
    ⟨a.home.frame,a.home.owner,a.home.first,id,r.header.toHeader,pos.header.cell,pos.item.val⟩
  have room : e.ys.length < right.cap := by have := dr.limits.2.2.2.1;omega
  obtain ⟨u,j,sub,reg,ch,ls,rep,x⟩ := Offer.insert_right (e:=e) h r.lists eq room got st
  have f := found_run id (by have := right.lim;have := right.enough;omega) sub
  have := layout.left.before;have := layout.right.before;have := z.sorted;have := z.native_end
  have := left.sorted;have := right.sorted;have := dl.limits.1;have := dr.limits.1
  have l : Quiet left t u right.base :=
    ch.sibling (.inr rfl) layout.right layout.left (Or.inl (le_refl _)) (by omega)
  have v : Quiet right t u stop :=
    ch.sub (.inr rfl) layout.right dr.limits.2.1
  have wait : Waiting layout u (add_right b e st x₀) j := by
    refine ⟨ch.protected (.inr rfl) layout.right r.header,
      (Offer.safe_back l dl.limits.1).trans r.toL,(Offer.safe_back v dr.limits.1).trans r.toR,
      ⟨?_,?_,ch.point⟩,ls,r.viewL,display⟩
    · exact (ch.same _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans r.count.xs
    · simp only [add_right,List.length_append,List.length_singleton];exact ch.len
  have good : closed (add_right b e st x₀) = true := by simp [closed,add_right,clean,lc]
  refine ⟨u,16+c+52,j,submit run f,a.regs.trans reg,
    a.edit.trans (ch.edit (.inr rfl) layout.right (by omega)),
    ⟨wait,dl.copy l,dr.copy v⟩,
    ⟨List.prefix_refl _,List.prefix_append _ _,List.prefix_refl _,a.growth.part⟩,
    by rw [good];exact rep,?_,Fill.finished x ls,?_,fun _ => good,by simp⟩
  · have pay := a.bill
    simp only [Account,Option.isSome_some,if_true,charge,weight,add_right,credit,Fill.rate] at pay ⊢
    omega
  · simp only [total,add_right,List.length_append,List.length_singleton,Bool.toNat_true];omega

theorem step_run (a : Pool layout ctx s stop tl tr k i e 0) (fr : s.getReg .x1=w z.base)
    (cl : closed e=true) (nil : e.q=[])
    (xl : Next h ctx tl (k-1) (2*i) n) (xr : Next h ctx tr (k-1) (2*i+1) n) :
    let o := attempt h ctx b tl tr k i e
    ∃ t c j, Via h 14 931 s t c o.1 ∧
      Took layout ctx s t stop tl tr k i n (c+7) e o.2.1 o.2.2 j := by
  rw [Fill.attempt]
  split
  next eq =>
    obtain ⟨t,c,r,y,u,v⟩ := call_left xl a fr cl eq
    generalize play h _ = o at r y u v ⊢
    rcases o with ⟨lg,(_|x),st⟩
    · exact miss_left cl nil r y u v
    · exact hit_left cl eq r y u v
  next ne =>
    obtain ⟨t,c,r,y,u,v⟩ := call_right xr a fr cl ne
    generalize play h _ = o at r y u v ⊢
    rcases o with ⟨lg,(_|x),st⟩
    · exact miss_right cl nil r y u v
    · exact hit_right cl (a.waiting.lists.eq.resolve_left ne) r y u v

def Looped (layout : Fork z left right b) (ctx : Ctx) (h : Hash) (s : MachineState)
    (stop : Nat) (tl tr : Tr) (k i n : Nat) (e : Half) (o : Log × Bool × Half) :=
  ∃ t c j, Via h 14 938 s t c o.1 ∧ Fill.Exit layout ctx s t stop tl tr k i n (c+7) e o.2.1 o.2.2 j

theorem stop_now {lg : Log} (x : Via h 14 931 s t c lg)
    (r : Took layout ctx s t stop tl tr k i n (c+7) e ok h₀ p)
    (last : ok= !h₀.q.isEmpty) :
    Looped layout ctx h s stop tl tr k i n e (lg,ok,h₀) := by
  have close : done.read t = true := by rw [r.exit,← last];cases ok <;> rfl
  refine ⟨t,4+c,p,finished_step close x,r.regs,r.edit,r.ready,r.extends',r.reply,?_,last,r.passed⟩
  change 4+c+7+Fill.rate*weight e ≤ Fill.rate*weight h₀+extra n ok
  rw [show 4+c+7=c+7+4 by omega]
  exact r.bill

theorem go_on {lg : Log} {more : Log × Bool × Half} (x : Via h 14 931 s t c lg)
    (r : Took layout ctx s t stop tl tr k i n (c+7) e true h₀ p) (nil : h₀.q=[])
    (tail : Looped layout ctx h t stop tl tr k i n h₀ more) :
    Looped layout ctx h s stop tl tr k i n e (lg++more.1,more.2) := by
  obtain ⟨u,d,j,cov,out⟩ := tail
  have cont : done.read t = false := by rw [r.exit,nil];rfl
  refine ⟨_,_,_,(continue_step cont x).seq cov,r.regs.trans out.regs,r.edit.trans out.edit,
    out.ready,r.extends'.trans out.grows,out.reply,?_,out.found,out.clean⟩
  have k := r.bill;have q := out.bill
  simp only [charge,if_true] at k
  change 4+c+d+7+Fill.rate*weight e ≤ Fill.rate*weight more.2.2+extra n more.2.1
  omega

theorem loop_run (a : Pool layout ctx s stop tl tr k i e 0) (fr : s.getReg .x1=w z.base)
    (cl : closed e=true) (nil : e.q=[])
    (xl : Next h ctx tl (k-1) (2*i) n) (xr : Next h ctx tr (k-1) (2*i+1) n)
    (enough : tl.cap+tr.cap ≤ m+total e) :
    Looped layout ctx h s stop tl tr k i n e (result h ctx b tl tr k i m e) := by
  induction m generalizing s e with
  | zero =>
    obtain ⟨t,c,j,x,r⟩ := step_run a fr cl nil xl xr
    rw [Nat.zero_add] at enough
    rw [saturated h a enough] at x r
    rw [result,fillM,Record.play_pure,nil]
    exact stop_now x r (by rw [nil])
  | succ m ih =>
    obtain ⟨t,c,j,x,r⟩ := step_run a fr cl nil xl xr
    rw [next_eq h ctx b tl tr k i m nil]
    generalize Fill.attempt h ctx b tl tr k i e = act at x r ⊢
    rcases act with ⟨lg,h₁,f⟩
    change Via h 14 931 s t c lg at x
    change Took layout ctx s t stop tl tr k i n (c+7) e h₁ f j at r
    cases h₁
    · exact stop_now x r (by rw [r.miss rfl];rfl)
    · by_cases hit : f.q=[]
      · have zero := r.ready.waiting.lists.zero.mpr hit
        subst j
        have count := r.count
        simp only [Bool.toNat_true] at count
        have tail := ih r.ready ((r.regs _ (by decide)).trans fr)
          (r.passed rfl) hit (by omega)
        exact go_on x r hit tail
      · simp only [if_true,found h ctx b tl tr k i m hit,List.append_nil]
        exact stop_now x r (by cases eq : f.q with
          | nil => contradiction
          | cons => rfl)

def startPC (z : Block) := if z.base=Heap.start then 0 else 1776
def endPC (z : Block) := if z.base=Heap.start then 1796 else 951
def cost (z : Block) := if z.base=Heap.start then 8 else 11

theorem inspect_nil (fr : s.getReg .x1=w z.base)
    (x : Exec h (inspect.reserve 4) s t 4 0 0)
    (q : Fill.absent.read t=true) :
    Via h (startPC z) 14 s t (cost z) []:=by
  unfold startPC cost
  split
  · have a:=part (a:=0) (b:=7) (Covers.nop x) @Region.outerAt Fill.fixed.2.2.2
    have g : Via h 7 14 t t 4 []:=fun ⦃_ _⦄ r=>gate_yes r.checkAt q
    exact a.post g
  · have a:=part (a:=1776) (b:=7) (Covers.nop x) @Region.innerAt Fill.fixed.2.2.2
    have g : Via h 1783 1790 t t 4 []:=fun ⦃_ _⦄ r=>gate_yes r.checkInnerAt q
    exact (a.post g).post start_inner

theorem inspect_full (fr : s.getReg .x1=w z.base)
    (x : Exec h (inspect.reserve 4) s t 4 0 0)
    (q : Fill.absent.read t=false) :
    Via h (startPC z) (endPC z) s t (cost z+0) []:=by
  unfold startPC endPC cost
  split
  · have a:=part (a:=0) (b:=7) (Covers.nop x) @Region.outerAt Fill.fixed.2.2.2
    have g : Via h 7 1796 t t 4 []:=fun ⦃_ _⦄ r=>gate_no r.checkAt q (by decide) (by decide)
    exact a.post g
  · have a:=part (a:=1776) (b:=7) (Covers.nop x) @Region.innerAt Fill.fixed.2.2.2
    have g : Via h 1783 951 t t 4 []:=fun ⦃_ _⦄ r=>gate_no r.checkInnerAt q (by decide) (by decide)
    exact (a.post g).relax (by decide)

theorem test_root (h : Hash) (fr : s.getReg .x1=w z.base) :
    Via h 938 (endPC z) s (mark.next s) 7 [] ∧ Clobber s (mark.next s) 3 30:=by
  have eq : inside.read (mark.next s)=true ↔ z.base≠Heap.start:=by
    have := z.sorted;have : Heap.values < 2^64 := by decide
    change (s.getReg .x1 != w Heap.start)=true ↔ _
    rw [fr,bne_iff_ne,ne_eq,w_eq (by omega) (by decide)]
  constructor
  · have gate : Via h 944 (endPC z) (mark.next s) (mark.next s) 4 []:=by
      unfold endPC
      split
      next e =>
        exact fun ⦃_ _⦄ g=>gate_no g.endTestAt (Bool.eq_false_iff.mpr (mt eq.mp (not_not.mpr e))) (by decide) (by decide)
      next e => exact fun ⦃_ _⦄ g=>gate_yes g.endTestAt (eq.mpr e)
    exact outer_end.post gate
  · intro r e;cases r <;> first | exact absurd e (by decide) | rfl

theorem run (a : Pool layout ctx s stop tl tr k i e p) (fr : s.getReg .x1=w z.base)
    (cl : closed e=true) (xl : Next h ctx tl (k-1) (2*i) n)
    (xr : Next h ctx tr (k-1) (2*i+1) n) :
    let o := result h ctx b tl tr k i (tl.cap+tr.cap) e
    ∃ t c j, Via h (startPC z) (endPC z) s t (cost z+c) o.1 ∧
      Fill.Exit layout ctx s t stop tl tr k i n c e o.2.1 o.2.2 j := by
  obtain ⟨x,r,q,test⟩ := inspect_run h fr a.waiting
  have u : Pool layout ctx (inspect.next s) stop tl tr k i e p := a.copy rfl
  by_cases nil : e.q=[]
  · have zv := a.waiting.lists.zero.mpr nil
    subst p
    obtain ⟨t,c,j,g,y⟩ := loop_run u fr cl nil xl xr (m:=tl.cap+tr.cap) (by omega)
    obtain ⟨leg,regs⟩:=test_root h ((y.regs .x1 (by decide)).trans fr)
    refine ⟨mark.next t,c+7,j,((inspect_nil fr x (test.mpr nil)).seq g).post leg |>.relax (by omega),
      (r.trans y.regs).trans regs,
      ⟨fun _ h i f m => y.edit.range _ h i f m,fun _ l e => y.edit.keep _ l e⟩,
      y.ready.copy rfl,y.grows,⟨y.reply.id,y.reply.flag⟩,y.bill,y.found,y.clean⟩
  · rw [found h ctx b tl tr k i _ nil]
    have ok := Bool.eq_false_iff.mpr (mt test.mp nil)
    refine ⟨_,0,p,inspect_full fr x ok,r,⟨fun _ _ _ _ _ => rfl,fun _ _ _ => rfl⟩,
      u,.refl,by rw [cl]; exact q,?_,?_,fun _ => cl⟩
    · simp [extra]
    · cases eq : e.q with
      | nil => contradiction
      | cons => rfl

theorem unused (a : Via h 1776 951 s t c lg) (rep : Reply t 0 ok) :
    Via h 1776 821 s t (c+4+3) lg := by
  have eq : Fill.absent.read t = true := by
    change (t.getReg .x10 == w 0)=true;rw [rep.id];exact beq_self_eq_true _
  have e : Exec h consume t t 4 0 0:=Exec.yes eq (by decide +kernel) Exec.nil
  exact (a.post (part (a:=951) (b:=792) (Covers.nop e) @Region.consumeAt Lazy.fixed.2.1)).post pop_return

theorem charge_miss (a : c+Fill.rate*weight e ≤ Fill.rate*weight h₀+Fill.extra n false)
    (hist : Entries) :
    Account (n+1) (15+(11+c+4+3)+7) (Advance.joined hist e) (Advance.joined hist h₀) none := by
  simp only [Account,Option.isSome_none,Bool.false_eq_true,if_false,Advance.joined,used,
    weight,Fill.rate,Fill.extra,Fill.failure] at a ⊢
  omega

theorem charge_hit (a : c+Fill.rate*weight e ≤ Fill.rate*weight h₀+Fill.extra n true)
    (hist : Entries) (pk : Pick) (v : Node) (ps : List Pick) (ret : Option VT) :
    Account (n+1) (15+(11+c+(4+544)+3)+7) (Advance.joined hist e)
      (Advance.joined (Pull.nextHist hist pk v) {h₀ with q:=ps}) ret := by
  simp only [Account,Advance.joined,used,Pull.nextHist,List.length_append,List.length_singleton,
    weight,Fill.rate,Fill.extra,Fill.failure,credit,if_true] at a ⊢
  split <;> omega

theorem visit_run (a : Pool layout ctx s stop tl tr k i e p)
    (port : Port ctx k i base tree false) (d : CacheAt z s base tree hist e)
    (width : z.length=3*z.cap) (sl : left.length<8192) (sr : right.length<8192)
    (fr : s.getReg .x1=w z.base) (cl : closed e=true) (un : (outputs hist).Nodup)
    (lt : hist.length<z.cap) (xl : Next h ctx tl (k-1) (2*i) n)
    (xr : Next h ctx tr (k-1) (2*i+1) n) (hroot : Heap.start < z.base) :
    let tr₀ := Tr.join b z.cap tl tr
    let st₀ := Advance.joined hist e
    let o := play h (nextM ctx tr₀ k i st₀).run
    ∃ t c, Via h 1776 821 s t c o.1 ∧ Account (n+1) (15+c+7) st₀ o.2.2 o.2.1 ∧
      Returned z s t stop ∧ Rise st₀ o.2.2 o.2.1 ∧
      Reply t (ticket (prior o.2.2).length o.2.1) o.2.2.clean ∧ Live ctx t z stop tr₀ k i o.2.2 := by
  obtain ⟨u,c,j,r,y⟩ := run a fr cl xl xr
  simp only [startPC,endPC,cost,if_neg (Ne.symm hroot.ne)] at r
  have f := (y.regs _ (by decide)).trans fr
  have ed := y.edit.returned y.regs
  have cache := after_fill y sl sr d
  dsimp only
  rw [Advance.joined,nextM,if_pos lt,Record.bind_plays]
  unfold Fill.result at r y ed cache
  generalize play h (fillM _ _ _ _ _).run = act at r y cache ⊢
  rcases act with ⟨lg,flag,kf⟩
  change Via h 1776 951 s u (11+c) lg at r
  change Fill.Exit layout ctx s u stop tl tr k i n c e flag kf j at y
  have ok := y.found
  cases lst : kf.q with
  | nil =>
    rw [lst] at ok
    have flagEq : flag=false := ok
    clear ok;subst flag
    have atZero := y.ready.waiting.lists.zero.mpr lst
    subst j
    simp only [lst,Record.play_pure,List.append_nil]
    rw [← lst]
    have rep : Reply u 0 (Advance.joined hist kf).clean := by
      rw [Pull.joined_clean un];exact y.reply
    refine ⟨_,_,unused r y.reply,charge_miss y.bill hist,ed,no_record y.grows hist,rep,?_⟩
    exact .join width sl sr port y.ready.waiting cache y.ready.leftTree y.ready.rightTree
  | cons pk qs =>
    rw [lst] at ok
    have flagEq : flag=true := ok
    clear ok;subst flag
    have pos : j ≠ 0 := fun m => by have := y.ready.waiting.lists.zero.mp m;rw [lst] at this;cases this
    obtain ⟨v,id,x,w,g,rep,out,nxt⟩ :=
      Pull.one_run h port y.ready cache lt un (y.clean rfl) lst f y.reply.id y.grows
    have part := (r.seq (part (a:=951) (b:=792) (hit x y.reply pos y.ready.waiting.lists.lt) @Region.consumeAt Lazy.fixed.2.1)).post pop_return
    have ret : Returned z s v stop :=
      ⟨ed.regs.trans w.regs,ed.edit.trans w.edit,w.parent.trans ed.parent,
        fun p l h => (w.lanes _ l h).trans (ed.lanes _ l h)⟩
    simp only [lst,Record.bind_plays,Record.play_pure,List.append_nil]
    refine ⟨v,_,part,?_,ret,g,rep,?_⟩
    · exact charge_hit y.bill hist pk (play h (atPort ctx k i 0 pk.1.val pk.2.val)).2 qs _
    · exact .join width sl sr port nxt.waiting out nxt.leftTree nxt.rightTree

theorem join_step (a : Pool layout ctx s stop tl tr k i e p)
    (port : Port ctx k i base tree false) (d : CacheAt z s base tree hist e)
    (width : z.length=3*z.cap) (sl : left.length<8192) (sr : right.length<8192)
    (fr : s.getReg .x1=w z.base) (cl : (Advance.joined hist e).clean=true)
    (xl : Next h ctx tl (k-1) (2*i) n)
    (xr : Next h ctx tr (k-1) (2*i+1) n) (hroot : Heap.start < z.base) :
    let tr₀ := Tr.join b z.cap tl tr
    let st₀ := Advance.joined hist e
    let o := play h (nextM ctx tr₀ k i st₀).run
    ∃ t c, Via h 41 821 s t c o.1 ∧ Account (n+1) (c+7) st₀ o.2.2 o.2.1 ∧
      Returned z s t stop ∧ Rise st₀ o.2.2 o.2.1 ∧
      Reply t (ticket (prior o.2.2).length o.2.1) o.2.2.clean ∧ Live ctx t z stop tr₀ k i o.2.2 := by
  have hdr := a.waiting.header.toHeader
  have slots : z.slots≠0 := by rw [layout.buckets];positivity
  let u := openNode.next (Batch.test.next s)
  have next : Pool layout ctx u stop tl tr k i e p := a.copy rfl
  have d₀ : CacheAt z (Batch.test.next s) base tree hist e :=
    d.copy (fun _ _ => rfl) (fun _ _ _ => rfl)
  have d₁ : CacheAt z u base tree hist e := d.copy (fun _ _ => rfl) (fun _ _ _ => rfl)
  obtain ⟨testRun,r₁,kind⟩ := Batch.test_run h hdr fr
  obtain ⟨o,r₂,test⟩ := open_run h (s:=Batch.test.next s) fr (a.copy (t:=Batch.test.next s)
    rfl).waiting.header.toHeader d₀
  have keep : Clobber s u 3 30 := r₁.trans r₂
  have g1 : Via h 41 47 s (Batch.test.next s) 3 []:=
    part (a:=41) (b:=6) (Covers.nop testRun) @Region.testChildAt Lazy.fixed.2.2.2.2
  have g2 : Via h 47 1749 (Batch.test.next s) (Batch.test.next s) 4 []:=
    fun ⦃_ _⦄ v=>gate_no v.kindAt (Bool.eq_false_iff.mpr (mt kind.mp slots)) (by decide) (by decide)
  have g3 : Via h 1749 1756 (Batch.test.next s) u 4 []:=
    part (a:=1749) (b:=7) (Covers.nop o) @Region.nodeAt Lazy.fixed.2.2.1
  have g0:=(g1.post g2).post g3
  by_cases lt : hist.length<z.cap
  · obtain ⟨un,clean⟩ := Advance.clean_join.mp cl
    obtain ⟨t,c,g,bill,y,res,reply,live⟩ := visit_run next port d₁ width sl sr fr clean un lt
      xl xr hroot
    have check := Bool.eq_false_iff.mpr (mt test.mp lt.ne)
    have j : Via h 1756 1776 u u 4 []:=fun ⦃_ _⦄ v=>gate_no v.quotaAt check (by decide) (by decide)
    have run := (g0.post j).pre g
    exact ⟨t,15+c,run.relax (by omega),bill,⟨keep.trans y.regs,
      fun _ l r p q => y.edit _ l r p q,y.parent,fun _ l r => y.lanes _ l r⟩,res,reply,live⟩
  · have check := test.mpr (by have := d.bound;omega)
    obtain ⟨run,r,reply⟩ := Advance.fail_run h u
    have j : Via h 1756 1763 u u 4 []:=fun ⦃_ _⦄ v=>gate_yes v.quotaAt check
    have cov:=((g0.post j).post
      (part (a:=1763) (b:=7) (Covers.nop run) @Region.exhaustedAt Lazy.fixed.2.2.2.1)).post skip_return
    dsimp only
    rw [Advance.joined,nextM,if_neg lt,Record.play_pure]
    have live : Live ctx (Advance.fail.next u) z stop (.join b z.cap tl tr) k i
        (Advance.joined hist e) := by
      have w : Live ctx u z stop (.join b z.cap tl tr) k i (Advance.joined hist e) :=
        .join width sl sr port next.waiting d₁ next.leftTree next.rightTree
      exact w.copy (Batch.quiet rfl)
    refine ⟨Advance.fail.next u,22,cov.relax (by decide),?_,⟨keep.trans (r.wider (by decide) (by decide)),
      fun _ _ _ _ _ => rfl,rfl,fun _ _ _ => rfl⟩,.same _,?_,live⟩
    · simp only [Account,Option.isSome_none,Bool.false_eq_true,if_false,Fill.failure];omega
    · change Reply _ 0 (Advance.joined hist e).clean
      rw [cl];exact reply

theorem leaf_charge (a : Account 0 532 st st' pick) :
    Account n (539+7) st st' pick:=by
  unfold Account at a ⊢
  cases e : pick.isSome <;>
    simp only [e,Bool.false_eq_true,if_false,if_true,Fill.rate,Fill.failure,credit] at a ⊢ <;> omega

theorem leaf_step (h : Hash) (ctx : Ctx) (m k i n : Nat) :
    Next h ctx (.tip m) k i n := by
  intro z stop st s a cl fr inner
  have hdr := a.limits.2.2.2.2
  have slots : z.slots=0 := by cases a with | tip _ _ _ d => exact d.header.low
  obtain ⟨go,reg,kind⟩ := Batch.test_run h hdr fr
  obtain ⟨t,r,b,j,g,x,v⟩ := Fill.leaf (m:=0) h (Batch.test.next s)
    (a.copy (Batch.quiet rfl)) cl fr
  have g1 : Via h 41 47 s (Batch.test.next s) 3 []:=
    part (a:=41) (b:=6) (Covers.nop go) @Region.testChildAt Lazy.fixed.2.2.2.2
  have g2 : Via h 47 54 (Batch.test.next s) (Batch.test.next s) 4 []:=
    fun ⦃_ _⦄ v=>gate_yes v.kindAt (kind.mpr slots)
  have path:=(g1.post g2).pre (part (a:=54) (b:=767) r @Region.tipAt Lazy.fixed.1)
  exact ⟨t,539,path,leaf_charge b,
    ⟨reg.trans j.regs,fun _ l h q y => j.edit _ l h q y,j.parent,
      fun _ l h => j.lanes _ l h⟩,g,x,v⟩

theorem next (h : Hash) (depth : (plan tr).height ≤ n) (bound : n≤8) :
    Next h ctx tr k i n := by
  induction n generalizing tr k i with
  | zero =>
    cases tr with
    | tip => exact leaf_step _ _ _ _ _ _
    | join => simp only [plan] at depth;omega
  | succ n ih =>
    cases tr with
    | tip => exact leaf_step _ _ _ _ _ _
    | join b m tl tr =>
      simp only [plan] at depth
      intro z stop st s a cl fr inner
      cases a with
      | join width sl sr port wait cache dl dr =>
        exact join_step ⟨wait,dl,dr⟩ port cache width sl sr fr cl
          (ih (by omega) (by omega)) (ih (by omega) (by omega)) inner

theorem root_fill (h : Hash) (a : Pool layout ctx s stop tl tr k 0 e p)
    (cl : closed e=true) (fr : s.getReg .x1=w z.base)
    (dl : (plan tl).height≤8) (dr : (plan tr).height≤8) (atRoot : z.base=Heap.start) :
    let o := Fill.result h ctx b tl tr k 0 (tl.cap+tr.cap) e
    ∃ t c j, Covers h code s t (8+c) o.1 ∧
      Fill.Exit layout ctx s t stop tl tr k 0 8 c e o.2.1 o.2.2 j :=by
  obtain ⟨t,c,j,w,y⟩:=run a fr cl (next h dl (le_refl _)) (next h dr (le_refl _))
  simp only [startPC,endPC,cost,if_pos atRoot] at w
  exact ⟨t,c,j,full w,y⟩

end Rolling
end A156.Sign
