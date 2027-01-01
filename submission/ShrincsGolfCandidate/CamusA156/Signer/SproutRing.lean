-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Signer.SproutOpen
import ShrincsGolfCandidate.CamusText.MathBlocks

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048

namespace A156.Sign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv (execute_ordinary execute_hash)
open A156.Yukon (log log_map log_query log_pure log_bind)
open Pack A156.Flow A156.Frozen A156.Trace A156.Paid
open A156.Sampling (Position Answer)
open Gather (mv)
open Layout (fetch headerOK as_rd)
open Compress (fromHash toHash lifted firstWord secondWord)
open A156.Sign.Field (pool bank Loaded)
open Compress (Parts)
open A156.VerifyWalk.Terminal (cells)
open Setup (Cell)
open Route (Tape)
open Join (Effect)
open Ladder (ordinaryAt foldAt scratch address Sides)
open Generate (ForEach Seed)
open Canopy (Data Histories Patch edge)
open Setup (slot rowBase)
open Record (bind_plays play_pure)
open Ladder (baseTag Room Recorded)
open Compress (Packet)
open Bough (Point Valid Fixed Answered Component)
open Writer (pad span beginAt loc Zone Touch Produced Operation)
open Bough (Plan)
open A156.Sampling (Draw leaf bit owners arity)
open Grove (capture Traced Paired histories pairs Links)
open Bough (Trace)
open ForestLayer (ringBase subBase pathBase pathAt pathEnd metaBase metaAt metaEnd heightOf desired index direction ring root plan mix Meta inputCount outCount baseAt afterAt enabled)
open A156.Sampling (guard)
open Cascade (params paramsEnd Board literal)
open A156.Frozen (Terminal)
open Writer (Space)
namespace Sprout

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind level : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

variable {term : Terminal} {ts : List Terminal}

open Cascade (Source Finished RecordedAt)

theorem source (a : Board s draw) (p : Planted s t draw ts) : Source t draw true 0 := by
  have g : paramsEnd≤ scratch ∧ scratch≤ shelter ∧ scratch≤Heap.values:=by decide
  have e : ∀ j, j<paramsEnd → rd t j=rd s j:=fun j b=>p.mem.low (by omega) (by omega) (by omega)
  exact ⟨a.copy (fun i _ b=>e _ (by unfold paramsEnd;omega)) (fun i _ b _=>e i b),
    fun b=>absurd b (by decide),fun b=>absurd b (by decide)⟩

def circle (key : Key) (draw : Draw) : CoreJob (List Terminal × Levels) := do
  let ts ← harvest key draw
  let rs ← collect (ringLevel (positionWord draw.pos)) 38 (ts.map Terminal.node)
  pure (ts,rs)

/-- Plant leaves x30 at path slot 44. The 38 iterations take one
512-byte step apiece, ending at slot 6. Each pair pass retains x30. -/
def ringSetup := many [
  immediate .ADDI .x30 .x30 (-512),shr .x7 .x30 9,immediate .ADDI .x7 .x7 (-1350),
  shl .x7 .x7 40,li .x4 params,fetch .x25 .x4 0,binary .ADD .x25 .x25 .x7,
  li .x24 8,li .x26 0,li .x27 2053,li .x28 1536,
  li .x3 245760,shr .x4 .x30 3,binary .ADD .x3 .x3 .x4,fetch .x29 .x3 0]

def ringLimit := li .x3 (pathAt 6)
def ringDone : Cond := ⟨.eq,.x30,.x3,by decide,by decide⟩
def ringBody := (ringSetup.reserve 18 ++ ForestLayer.code true 0) ++ ringLimit.reserve 4
def ringLoop := cycle ringDone ringBody

/-- The header, path buffer and metadata address for each legal level. -/
theorem geometry : ∀ k : Fin 38,
    let p:=w (pathAt (index true (k.val+1))) + signExtend12 (-512)
    p=w (pathAt (index true k.val)) ∧
    (p >>> (9:Nat)) + signExtend12 (-1350)=w k.val ∧
    (w 245760 + (p >>> (3:Nat))) + w 0=w (metaAt (index true k.val)) ∧
    accessValid (w (metaAt (index true k.val))) 8=true ∧
    (p == w (pathAt 6))=decide (k.val=0) := by decide +kernel

theorem ring_point (h : Hash) (a : Source s draw true 0)
    (x : s.getReg .x1=w ringBase) (b : i<38)
    (ptr : s.getReg .x30=w (pathAt (index true (i+1)))) :
    let t:=ringSetup.next s
    Exec h (ringSetup.reserve 18) s t 18 0 0 ∧
      Point t (ForestLayer.plan draw true 0 i) 0 ∧ Clobber s t 3 30 ∧
      (∀ j,rd t j=rd s j) := by
  have geom:=geometry ⟨i,b⟩
  have step : s.getReg .x30 + signExtend12 (-512)=w (pathAt (index true i)) :=
    by rw [ptr] <;> exact geom.1
  have digitEq : ((s.getReg .x30 + signExtend12 (-512)) >>> (9:Nat)) +
      signExtend12 (-1350)=w i := by rw [ptr] <;> exact geom.2.1
  have addrEq : (w 245760 + ((s.getReg .x30 + signExtend12 (-512)) >>> (3:Nat))) + w 0 =
      w (metaAt (index true i)) := by rw [ptr] <;> exact geom.2.2.1
  have ok : ringSetup.ok s := by
    change True ∧ True ∧ True ∧ True ∧ True ∧ accessValid (w params + w 0) 8=true ∧
      True ∧ True ∧ True ∧ (True ∧ True) ∧ True ∧ True ∧ True ∧ True ∧
      accessValid ((w 245760 + ((s.getReg .x30 + signExtend12 (-512)) >>> (3:Nat))) + w 0) 8=true ∧ True
    rw [addrEq]
    simp only [true_and,and_true]
    exact ⟨by decide,geom.2.2.2.1⟩
  have pos : (ringSetup.next s).getReg .x25=w (bg (positionWord draw.pos) i 0) := by
    change s.getMem (w params + w 0) +
      ((((s.getReg .x30 + signExtend12 (-512)) >>> (9:Nat)) + signExtend12 (-1350)) <<< (40:Nat))=_
    rw [digitEq,w_add params,Nat.add_zero,as_rd,a.pos,w_shl,w_add]
    exact congrArg w (Cascade.ring_arg _ _ (A156.Fts.positionWord_lt_40 draw.pos) (by omega))
  have choice : (ringSetup.next s).getReg .x29=w (desired draw true i) := by
    change s.getMem ((w 245760 + ((s.getReg .x30 + signExtend12 (-512)) >>> (3:Nat))) + w 0)=_
    rw [addrEq,as_rd]
    exact (a.metaRows true i b).choice
  have limit : (ringSetup.next s).getReg .x27=w 2053 := by
    change ((BitVec.ofNat 20 ((2053+2048)/4096) ++ (0#12)).signExtend 64) +
      signExtend12 (BitVec.ofNat 12 2053)=w 2053
    decide +kernel
  have header : (ringSetup.next s).getReg .x28=w (baseTag 6 0 0 0) := by
    change (0#64 : Word) + signExtend12 (BitVec.ofNat 12 1536)=w (baseTag 6 0 0 0)
    decide +kernel
  refine ⟨Pack.exec h ok (by decide) (by decide),⟨⟨x,rfl,pos,limit,header,choice,step⟩,rfl⟩,
    ?_,fun _=>rfl⟩
  intro r z
  cases r <;> first | exact absurd z (by decide) | rfl

theorem ring_size : Emit.valid ringLoop=true ∧ ringLoop.length=299 ∧
    ringBody.length+6≤2^18 := by decide +kernel

/-- The loop bound is loaded without changing memory or the path cursor. -/
theorem ring_limit (h : Hash) (u : MachineState) :
    ∃ t, Exec h (ringLimit.reserve 4) u t 4 0 0 ∧ Clobber u t 3 30 ∧
      (∀ j,rd t j=rd u j) ∧ t.getReg .x30=u.getReg .x30 ∧
      t.getReg .x3=w (pathAt 6) := by
  refine ⟨ringLimit.next u,Pack.exec h ⟨trivial,trivial⟩ (by decide) (by decide),?_,
    fun _=>rfl,rfl,?_⟩
  · intro r z
    cases r <;> first | exact absurd z (by decide) | rfl
  · change ((BitVec.ofNat 20 ((691200+2048)/4096) ++ (0#12)).signExtend 64) +
      signExtend12 (BitVec.ofNat 12 691200)=w (pathAt 6)
    decide +kernel

theorem ring_level (h : Hash) (a : Source s draw true 0)
    (x : s.getReg .x1=w ringBase) (b : i<38)
    (ptr : s.getReg .x30=w (pathAt (index true (i+1))))
    (len : xs.length=2053) (d : Tape s ringBase xs) :
    Realizes h ringBody s 164273
      (play h (ringLevel (positionWord draw.pos) i xs).run)
      (fun t v=>ForestLayer.Complete s t draw true 0 i v ∧
        ringDone.read t=decide (i=0)) := by
  obtain ⟨setup,p,r,g⟩:=ring_point h a x b ptr
  have early : ForestLayer.Frame s (ringSetup.next s) draw true 0 i (i+1):=
    ⟨r,fun j _ _ _ _ _=>g j,fun j _ _=>g j,fun _ j _ _ _ _=>g j⟩
  have rowFact := (a.metaRows true i b).copy b (t:=ringSetup.next s) (fun j _ _=>g j)
  obtain ⟨u,f,y⟩:=ForestLayer.run (xs:=xs) h p rowFact b len (d.copy (fun j _ _=>g j))
  obtain ⟨t,close,regs,mem,cursor,bound⟩:=ring_limit h u
  have late : ForestLayer.Frame u t draw true 0 i (i+1) :=
    ⟨regs,fun j _ _ _ _ _=>mem j,fun j _ _=>mem j,fun _ j _ _ _ _=>mem j⟩
  have test : ringDone.read t=decide (i=0) := by
    change (t.getReg .x30 == t.getReg .x3)=_
    rw [cursor,bound]
    have geom:=geometry ⟨i,b⟩
    have link : w (pathAt (index true (i+1))) + signExtend12 (-512) =
        w (pathAt (index true i)) := geom.1
    rw [y.cursor rfl,← link] <;> exact geom.2.2.2.2
  rw [show ringLevel (positionWord draw.pos) i xs=
    ForestLayer.layer (ForestLayer.plan draw true 0 i) true i xs from Cascade.step_eq draw true 0 i xs]
  have same : ForestLayer.code true 0=ForestLayer.code true i := by
    simp [ForestLayer.code,ForestLayer.mergeCode]
  rw [ringBody,same]
  have fee : 18+ForestLayer.price true i+4 ≤ 164273 := by
    have e : ForestLayer.price true i=42*2053+(11+38*2053) := rfl
    omega
  have path := ((Covers.pre setup f).post close).relax fee
  refine ⟨t,path,
    ⟨(early.trans y.frame).trans late,y.len,y.data.copy (fun j _ _=>mem j),
      (fun z=>(y.saved z).held b (fun j _ _=>mem j)),(fun z=>cursor.trans (y.cursor z))⟩,test⟩

/-- One level closes a generic collection. Keeping the level function abstract
prevents the checker from unfolding the concrete ring computation. -/
theorem collect_one {F : Nat → Nodes → CoreJob (Nodes × Hist)} {code : Code} {fee : Nat}
    {Q : MachineState → Levels → Prop}
    (e : Covers h code s t fee (play h (F 0 xs).run).1)
    (q : Q t ⟨(play h (F 0 xs).run).2.1,[(play h (F 0 xs).run).2.2]⟩) :
    Realizes h code s fee (play h (collect F (0+1) xs).run) Q := by
  simp only [collect,bind_plays,play_pure,List.append_nil,List.nil_append,Realizes]
  exact ⟨t,e,q⟩

theorem collect_more {F : Nat → Nodes → CoreJob (Nodes × Hist)} {code : Code} {fee : Nat}
    {Q : MachineState → Levels → Prop}
    (e : Covers h code s u fee ((play h (F i xs).run).1 ++
      (play h (collect F i (play h (F i xs).run).2.1).run).1))
    (q : Q u ⟨(play h (collect F i (play h (F i xs).run).2.1).run).2.ends,
      (play h (collect F i (play h (F i xs).run).2.1).run).2.steps ++
        [(play h (F i xs).run).2.2]⟩) :
    Realizes h code s fee (play h (collect F (i+1) xs).run) Q := by
  rw [collect]
  simp only [bind_plays,play_pure,List.append_nil,Realizes]
  exact ⟨u,e,q⟩

section
attribute [local irreducible] A156.Frozen.ringLevel A156.Trace.play A156.Frozen.collect
theorem ring_run (h : Hash) (a : Source s draw true 0)
    (x : s.getReg .x1=w ringBase) (b : i<38)
    (ptr : s.getReg .x30=w (pathAt (index true (i+1))))
    (len : xs.length=2053) (d : Tape s ringBase xs) :
    Realizes h ringLoop s ((i+1)*166000)
      (play h (collect (ringLevel (positionWord draw.pos)) (i+1) xs).run)
      (Finished s · draw true 0 (i+1) ·) := by
  induction i generalizing s xs with
  | zero =>
    obtain ⟨t,e,f,test⟩:=ring_level h a x b ptr len d
    exact collect_one (F:=ringLevel (positionWord draw.pos))
      ((e.last (f:=ringDone) (by simp [test])).relax (by decide)) (Cascade.initial_result f)
  | succ i ih =>
    obtain ⟨t,e,f,test⟩:=ring_level h a x b ptr len d
    have aa:=a.copy (t:=t) (fun _ _ p=>f.frame.before (p.trans_le Cascade.spaces.2.2.1))
    have xx:=(f.frame.reg .x1 (by decide)).trans x
    obtain ⟨u,g,c⟩:=ih aa xx (by omega) (f.cursor rfl) f.len f.data
    have next : ringDone.read t=false := by simp [test]
    have fee : 4+164273+(i+1)*166000 ≤ (i+1+1)*166000 := by omega
    have path := (Covers.again (f:=ringDone) (l:=ringBody) ring_size.2.2 e next g).relax fee
    exact collect_more (F:=ringLevel (positionWord draw.pos)) path (Cascade.more f c b)

end

def total := plant ++ ringLoop
def charge := 23+85*2053+38*166000

structure Complete (s t : MachineState) (d : Draw) (o : List Terminal × Levels) : Prop where
  table : t.getReg .x2=s.getReg .x2
  mem : Patch s t scratch subBase (pathAt 6) pathEnd
  len : o.2.ends.length=2053
  data : Tape t ringBase o.2.ends
  terminal : Both t (o.1.getD (site d 38) default)
  saved : RecordedAt t d true 38 o.2

theorem complete {v : Levels} (a : Planted s t draw ts) (e : Finished t u draw true 0 38 v) :
    Complete s u draw (ts,v) := by
  have g : pathAt 6≤ shelter ∧ shelter+512=pathEnd:=by decide
  refine ⟨(e.frame.reg _ (by decide)).trans a.table,(a.mem.widen le_rfl le_rfl g.1 le_rfl).trans
    (e.frame.mem.widen le_rfl le_rfl le_rfl (show shelter≤pathEnd by omega)),e.len,e.data,?_,
    e.saved (.inl rfl)⟩
  exact a.chosen.copy (fun i l b=>e.frame.side ((by decide : pathBase≤ shelter).trans l)
    (by omega) (.inr l))

theorem traversal (h : Hash) (a : Board s draw) (p : Planted s t draw ts) :
    Realizes h (ringLoop) t (38*166000)
      (play h (collect (ringLevel (positionWord draw.pos)) 38 (ts.map Terminal.node)).run)
      (Finished t · draw true 0 38 ·) := by
  have l : (ts.map Terminal.node).length=inputCount true 37 := by
    rw [List.length_map,p.len];rfl
  exact ring_run h (source a p) p.base (i:=37) (by decide) p.cursor l p.data

theorem join_result {α β γ : Type} {left right : Code}
    {f : CoreJob α} {g : α→ CoreJob β} {v : α→β→γ}
    {P : MachineState→α→Prop} {Q : MachineState→MachineState→α→β→Prop}
    {R : MachineState→γ→Prop}
    (x : Realizes h left s a (play h f.run) P)
    (y : ∀ t z, P t z → Realizes h right t b (play h (g z).run) (Q t · z ·))
    (z : ∀ t u x y, P t x → Q t u x y → R u (v x y)) :
    Realizes h (left++right) s (a+b)
      (play h (f >>= fun j=>g j >>= fun k=>pure (v j k)).run) R := by
  obtain ⟨t,r,p⟩:=x
  obtain ⟨u,e,q⟩:=y t _ p
  simp only [bind_plays,play_pure,List.append_nil,Realizes]
  exact ⟨u,r.seq e,z t u _ _ p q⟩

theorem total_run (h : Hash) (a : Board s draw) (k : Seed s key) :
    Realizes h total s charge (play h (circle key draw).run) (Complete s · draw ·) := by
  exact join_result (left:=plant) (right:=ringLoop) (a:=23+85*2053) (b:=38*166000)
    (R:=(Complete s · draw ·)) (P:=(Planted s · draw ·)) (f:=harvest key draw)
    (g:=fun ts=>collect (ringLevel (positionWord draw.pos)) 38 (ts.map Terminal.node))
    (v:=Prod.mk) (Q:=fun t u _ v=>Finished t u draw true 0 38 v)
    (plant_run h a k) (fun _ _ p=>traversal h a p) (fun _ _ _ _ p q=>complete p q)

theorem total_ok : Emit.valid total=true ∧ total.length≤23400 := by
  have a : Emit.valid plant=true ∧ plant.length≤1100:=by decide +kernel
  have b:=ring_size
  unfold total
  rw [Emit.valid_append,List.length_append,a.1,b.1,b.2.1]
  exact ⟨rfl,by omega⟩

end Sprout

end A156.Sign

