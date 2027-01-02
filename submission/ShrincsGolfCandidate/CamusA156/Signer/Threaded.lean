-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Signer.PublishPrepare

/-! Postorder traversal for the complete batch. Each child has a parent
link at offset 88. Use that link and the parent's right-child pointer
to route after a subtree finishes. On returning to the root the caller
publishes the child lists directly. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048

namespace A156.Sign.Threaded
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Pack A156.Flow A156.Trace A156.Frozen A156.Paid
open Batch (move descend test done isLeaf)

def mark := li .x3 Heap.start
def inside : Cond := ⟨.ne,.x1,.x3,by decide,by decide⟩
def gate (f : Cond) (a b : Nat) := debit 4 ++ [f.code,jump ((b:Int)-(a+6))]
def back := debit 3 ++ [jump (1504-5149)]

/-- The offsets here count instructions. Every gate falls through on true. -/
def code : Code :=
  (descend.reserve 3) ++ ((test.reserve 3) ++ (gate isLeaf 12 0 ++
    (Tip.complete ++ (move ++ (gate done 1533 6 ++ (mark.reserve 3 ++
    (gate inside 1546 5150 ++ (Finish.complete ++ back))))))))

theorem tip_len : Tip.complete.length=1485:=by decide +kernel
theorem finish_len : Finish.complete.length=3591:=by decide +kernel
theorem code_len : code.length=5150:=by
  simp only [code,List.length_append,tip_len,finish_len,Batch.move_valid.2]
  decide +kernel

theorem valid : Emit.valid code=true:=by
  simp only [code,Emit.valid_append,Tip.complete_valid,Finish.valid,Batch.move_valid.1]
  decide +kernel

structure Region (im : Image) (i : Nat) : Prop where
  down : Located im (i+0) (descend.reserve 3)
  testNode : Located im (i+6) (test.reserve 3)
  kind : Located im (i+12) (gate isLeaf 12 0)
  leaf : Located im (i+19) Tip.complete
  route : Located im (i+1504) move
  side : Located im (i+1533) (gate done 1533 6)
  root : Located im (i+1540) (mark.reserve 3)
  endTest : Located im (i+1546) (gate inside 1546 5150)
  joinNode : Located im (i+1553) Finish.complete
  again : Located im (i+5144) back

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code} {lg lg' : Log}

theorem region (z : Located im i code) : Region im i:=by
  simp only [code,Located.append,tip_len,finish_len,Batch.move_valid.2] at z
  exact ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1,z.2.2.2.2.2.1,
    z.2.2.2.2.2.2.1,z.2.2.2.2.2.2.2.1,z.2.2.2.2.2.2.2.2.1,z.2.2.2.2.2.2.2.2.2⟩

theorem gate_yes {f : Cond} (z : Located im (i+a) (gate f a b)) (e : f.read s=true) :
    Leg im h (i+a) (i+(a+7)) s s 0 0 4 0 0:=by
  obtain ⟨x,y⟩:=Located.append.mp z
  have pay : Leg im h (i+a) (i+a+5) s s 0 2 4 0 0:=
    run_debit (by decide) (by decide) x
  exact (pay.seq (step_yes y.head e (by decide : 0+1≤2))).eq (by omega) rfl rfl rfl

theorem gate_no {f : Cond} (z : Located im (i+a) (gate f a b)) (e : f.read s=false)
    (ha : a≤5150) (hb : b≤5150) :
    Leg im h (i+a) (i+b) s s 0 0 4 0 0:=by
  obtain ⟨x,y⟩:=Located.append.mp z
  have pay : Leg im h (i+a) (i+a+5) s s 0 2 4 0 0:=
    run_debit (by decide) (by decide) x
  have jumpAt : Here im (i+a+5+1) (jump (((i+b:Nat):Int)-↑(i+a+5+1))) := by
    rw [show (((i+b:Nat):Int)-↑(i+a+5+1))=(b:Int)-(a+6) by omega]
    exact y.tail.head
  exact (pay.seq (step_no y.head e (by decide : 1+1≤2))).seq
    (jump_ok jumpAt (by omega) (by decide))

theorem repeat_leg (z : Located im (i+5144) back) :
    Leg im h (i+5144) (i+1504) s s 0 0 3 0 0:=by
  obtain ⟨x,y⟩:=Located.append.mp z
  have pay : Leg im h (i+5144) (i+5144+5) s s 0 1 3 0 0:=
    run_debit (by decide) (by decide) x
  have atJump : Here im (i+5144+5) (jump (((i+1504:Nat):Int)-↑(i+5144+5))) := by
    rw [show (((i+1504:Nat):Int)-↑(i+5144+5))=(1504:Int)-5149 by omega]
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

theorem Via.relax (z : Via h a b s t c lg) (e : c≤n) : Via h a b s t n lg :=
  fun ⦃_ _⦄ f => (z f).weaken le_rfl le_rfl (by omega)

theorem part (z : Covers h l s t c lg)
    (whereAt : ∀ {im i}, Region im i → Located im (i+a) l)
    (len : l.length=b) : Via h a (a+b) s t c lg := by
  intro im i loc
  exact (z.exec (whereAt loc)).eq (by omega) rfl rfl rfl

theorem full (z : Via h 0 5150 s t c lg) : Covers h code s t c lg :=by
  intro im i loc
  exact (z (region loc)).eq (by rw [code_len]) rfl rfl rfl


theorem enter_leaf (z : Exec h (test.reserve 3) s t 3 0 0)
    (e : isLeaf.read t=true) : Via h 6 19 s t 7 []:=by
  have x : Via h 6 12 s t 3 []:=part (a:=6) (b:=6) (Covers.nop z) @Region.testNode rfl
  have y : Via h 12 19 t t 4 []:=fun ⦃_ _⦄ f=>gate_yes f.kind e
  exact x.post y

theorem enter_node (z : Exec h (test.reserve 3) s t 3 0 0)
    (e : isLeaf.read t=false) : Via h 6 0 s t 7 []:=by
  have x : Via h 6 12 s t 3 []:=part (a:=6) (b:=6) (Covers.nop z) @Region.testNode rfl
  have y : Via h 12 0 t t 4 []:=fun ⦃_ _⦄ f=>gate_no f.kind e (by decide) (by decide)
  exact x.post y

theorem move_left (z : Exec h move s t 12 0 0)
    (e : done.read t=false) : Via h 1504 6 s t 16 []:=by
  have x : Via h 1504 1533 s t 12 []:=part (a:=1504) (b:=29) (Covers.nop z) @Region.route Batch.move_valid.2
  have y : Via h 1533 6 t t 4 []:=fun ⦃_ _⦄ f=>gate_no f.side e (by decide) (by decide)
  exact x.post y

def dest (a : Nat) := if a=Heap.start then 5150 else 1553

theorem move_right (z : Exec h move s t 12 0 0)
    (e : done.read t=true) (f : t.getReg .x1=w a) (k : a<2^64) :
    Via h 1504 (dest a) s (mark.next t) 23 []:=by
  have v : Via h 1504 1533 s t 12 []:=part (a:=1504) (b:=29) (Covers.nop z) @Region.route Batch.move_valid.2
  have y : Via h 1533 1540 t t 4 []:=fun ⦃_ _⦄ g=>gate_yes g.side e
  have m : Exec h (mark.reserve 3) t (mark.next t) 3 0 0:=Pack.exec h trivial (by decide) (by decide)
  have r : Via h 1540 1546 t (mark.next t) 3 []:=part (a:=1540) (b:=6) (Covers.nop m) @Region.root rfl
  have q : Via h 1546 (dest a) (mark.next t) (mark.next t) 4 []:=by
    have eq : inside.read (mark.next t)=true ↔ a≠Heap.start:=by
      change (t.getReg .x1 != w Heap.start)=true ↔ _
      rw [f,bne_iff_ne,ne_eq,w_eq k (by decide)]
    unfold dest
    split
    next h =>
      exact fun ⦃_ _⦄ g=>gate_no g.endTest (Bool.eq_false_iff.mpr (mt eq.mp (not_not.mpr h))) (by decide) (by decide)
    next h => exact fun ⦃_ _⦄ g=>gate_yes g.endTest (eq.mpr h)
  exact ((v.post y).post r).post q

theorem finish (z : Covers h Finish.complete s t c lg) :
    Via h 1553 1504 s t (c+3) lg:=by
  have x : Via h 1553 5144 s t c lg:=part (a:=1553) (b:=3591) z @Region.joinNode finish_len
  exact x.post (fun ⦃_ _⦄ g=>repeat_leg g.again)


open Heap (Block Fork)
open Advance (Live Waiting CacheAt)
open Compress (Port)
open Dir (Entries)
open Record (outputs)
open Batch (Frame Completed Published outcome quiet leaf_run descend_run after_left after_right
  right_clean same)

variable {z left right : Block} {layout : Fork z left right b}
  {ctx : Ctx} {tl tr : Tr} {st : St} {stop base tree : Nat} {hist : Entries} {e : Half}

def tariff : Tr → Nat
  | .tip n => 63+607*n
  | .join b n l r => 209+18*2^b+145*(l.cap+r.cap)+2224*n+tariff l+tariff r

def Executes (h : Hash) (ctx : Ctx) (z : Block) (stop : Nat)
    (tr : Tr) (k i : Nat) (st : St) :=
  ∀ s, Live ctx s z stop tr k i st → s.getReg .x1=w z.base →
    let o := outcome h ctx tr k i st
    ∃ t, Via h 6 1504 s t (tariff tr) o.1 ∧ Frame z s t stop ∧
      ∃ ns, Completed z t stop st ns o.2

theorem leaf (h : Hash) : Executes h ctx z stop (.tip m) k i st := by
  intro s d fr
  have cap : z.cap=m := d.limits.2.2.1
  have eq : tariff (.tip m) = 7+Tip.price z := by unfold tariff Tip.price;omega
  obtain ⟨t,c,f,r⟩ := leaf_run h (s:=test.next s) (d.copy (quiet rfl)) fr
  have slots : z.slots=0 := by cases d with | tip _ _ _ v => exact v.header.low
  obtain ⟨run,_,y⟩:=Batch.test_run h d.limits.2.2.2.2 fr
  have w:= (enter_leaf run (y.mpr slots)).seq (part (a:=19) c @Region.leaf tip_len)
  exact ⟨_,w.relax eq.ge,⟨f.frame,f.keep,fun p l u a b => f.edit p l u a b⟩,r⟩


theorem children (h : Hash) (a : Waiting layout s e p)
    (dl : Live ctx s left right.base tl (k-1) (2*i) e.l)
    (dr : Live ctx s right stop tr (k-1) (2*i+1) e.r)
    (fr : s.getReg .x1=w z.base)
    (xl : Executes h ctx left right.base tl (k-1) (2*i) e.l)
    (xr : Executes h ctx right stop tr (k-1) (2*i+1) e.r)
    :
    let x := outcome h ctx tl (k-1) (2*i) e.l
    let y := outcome h ctx tr (k-1) (2*i+1) e.r
    ∃ t, Via h 0 (dest z.base) s t (42+tariff tl+tariff tr) (x.1++y.1) ∧
      ∃ ns ms, Published z left right s t stop e ns ms x.2 y.2 := by
  obtain ⟨openL,kL,fL⟩ := descend_run h fr a.header
  obtain ⟨v,x,m,ns,outL⟩ := xl (descend.next s) (dl.copy (quiet rfl)) fL
  have L := dl.limits.1;have R := dr.limits.1;have low := dr.limits.2.1
  have := layout.left.before;have := left.sorted;have := right.sorted;have := z.sorted
  have bl : rd v (left.base+88) = w z.base :=
    (m.edit.before (by omega) (by omega)).trans a.toL
  have path : rd v (z.base+16) = w right.base :=
    (m.edit.before (by omega) (by omega)).trans a.header.rhs
  obtain ⟨w₁,go,r₁⟩ := after_left h layout m.frame bl path
  have k₁ := right_clean (right:=right) m low
  have dr' : Live ctx w₁ right stop tr (k-1) (2*i+1) e.r :=
    ((dr.copy (quiet (t:=descend.next s) rfl)).copy k₁).copy (quiet r₁.mem)
  obtain ⟨u,y,n,ms,outR⟩ := xr _ dr' r₁.frame
  have br : rd u (right.base+88) = w z.base :=
    (n.edit.before (by omega) (by omega)).trans ((same r₁.mem _).trans
      ((m.edit.after (by omega) (by omega)).trans a.toR))
  have path' : rd u (z.base+16) = w right.base :=
    (n.edit.before (by omega) (by omega)).trans ((same r₁.mem _).trans path)
  obtain ⟨t,go',r₂⟩ := after_right h n.frame br path'
  have desc : Via h 0 6 s (descend.next s) 3 []:=part (a:=0) (b:=6) (Covers.nop openL) @Region.down rfl
  have lim : Heap.values < 2^64 := by decide
  have r := (((desc.seq x).post (move_left go r₁.more)).seq y).post
    (move_right go' r₂.more r₂.frame (by omega))
  refine ⟨mark.next t,r.relax (by omega),ns,ms,r₂.frame,?_,?_,?_,outR.copy R (fun _ _ _ => same r₂.mem _)⟩
  · change t.getReg .x2=_
    rw [r₂.keep,n.keep,r₁.keep,m.keep,kL]
  · intro j hi o c h
    change rd t j=_
    rw [same r₂.mem,n.edit _ hi (by omega) c h,same r₁.mem,m.edit _ hi (by omega) c h];rfl
  · apply outL.copy L
    intro j _ jh
    change rd t j=_
    rw [same r₂.mem,n.edit.before (by omega) (by omega),same r₁.mem]

theorem parent (h : Hash) (a : Waiting layout s e p) (d : CacheAt z s base tree hist e)
    (width : z.length=3*z.cap) (sl : left.length < 8192) (sr : right.length < 8192)
    (port : Port ctx k i base tree false)
    (dl : Live ctx s left right.base tl (k-1) (2*i) e.l)
    (dr : Live ctx s right stop tr (k-1) (2*i+1) e.r)
    (fr : s.getReg .x1=w z.base)
    (xl : Executes h ctx left right.base tl (k-1) (2*i) e.l)
    (xr : Executes h ctx right stop tr (k-1) (2*i+1) e.r)
    (inner : Heap.start < z.base) :
    let o := outcome h ctx (.join b z.cap tl tr) k i (Advance.joined hist e)
    ∃ t, Via h 0 1504 s t (42+tariff tl+tariff tr+(Finish.tariff z left right+3)) o.1 ∧
      Frame z s t stop ∧ ∃ ns, Completed z t stop (Advance.joined hist e) ns o.2 := by
  obtain ⟨u,c,ns,ms,m⟩ := children h a dl dr fr xl xr
  rw [dest,if_neg (Ne.symm inner.ne)] at c
  have a₀ := m.combine a d width sl sr dr.limits.1 dr.limits.2.1
  obtain ⟨t,x,cl,mem,res,part⟩ := Finish.full h port a₀
  have := layout.left.before;have := z.sorted
  have f : Frame z s t stop :=
    ⟨(cl _ (by decide)).trans m.frame,(cl _ (by decide)).trans m.keep,
      (m.edit.widen (by omega) (le_refl _)).trans mem⟩
  unfold Batch.outcome Advance.joined
  rw [batchM,Record.bind_plays]
  simp only [Record.bind_plays,Record.play_pure,List.append_nil,← List.append_assoc]
  refine ⟨t,c.seq (finish x),f,_,?_,res⟩
  exact List.IsPrefix.map Prod.snd part


theorem executes (h : Hash) (inner : Heap.start < z.base) :
    Executes h ctx z stop tr k i st := by
  induction tr generalizing z stop k i st with
  | tip => exact leaf h
  | join b m tl tr il ir =>
    intro s live fr
    have header := live.limits.2.2.2.2
    have d := live.copy (quiet (t:=test.next s) rfl)
    clear live
    cases d with
    | @join _ left right _ _ _ base tree _ p _ _ hist e layout width sl sr port wait cache dl dr =>
      have := z.sorted;have := layout.left.before;have := layout.children.before;have := left.sorted
      obtain ⟨t,c,f,r⟩ := parent h wait cache width sl sr port dl dr fr
        (il (by omega)) (ir (by omega)) inner
      have slots : z.slots ≠ 0 := by rw [layout.buckets];positivity
      obtain ⟨run,_,y⟩:=Batch.test_run h header fr
      have covers := (enter_node run (Bool.eq_false_iff.mpr (mt y.mp slots))).seq c
      refine ⟨t,covers.relax ?_,⟨f.frame,f.keep,fun p l u a b => f.edit p l u a b⟩,r⟩
      unfold Finish.tariff
      rw [tariff,layout.buckets,dl.limits.2.2.1,dr.limits.2.2.1]
      omega

theorem root (h : Hash) (a : Waiting layout s e p)
    (dl : Live ctx s left right.base tl (k-1) (2*i) e.l)
    (dr : Live ctx s right stop tr (k-1) (2*i+1) e.r)
    (fr : s.getReg .x1=w z.base) (atRoot : z.base=Heap.start) :
    let x := outcome h ctx tl (k-1) (2*i) e.l
    let y := outcome h ctx tr (k-1) (2*i+1) e.r
    ∃ t, Covers h code s t (42+tariff tl+tariff tr) (x.1++y.1) ∧
      ∃ ns ms, Published z left right s t stop e ns ms x.2 y.2 := by
  have := z.sorted;have := layout.left.before;have := layout.children.before;have := left.sorted
  obtain ⟨t,c,r⟩:=children h a dl dr fr (executes h (by omega)) (executes h (by omega))
  rw [dest,if_pos atRoot] at c
  exact ⟨t,full c,r⟩

end A156.Sign.Threaded
