-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Signer.RingLoop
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

def total := plant ++ Cascade.Rolled.all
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
    Realizes h (Cascade.Rolled.all) t (38*166000)
      (play h (collect (ringLevel (positionWord draw.pos)) 38 (ts.map Terminal.node)).run)
      (Finished t · draw true 0 38 ·) := by
  have l : (ts.map Terminal.node).length=inputCount true 37 := by
    rw [List.length_map,p.len];rfl
  exact Cascade.Rolled.run h (source a p) p.base l p.data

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
  exact join_result (left:=plant) (right:=Cascade.Rolled.all) (a:=23+85*2053) (b:=38*166000)
    (R:=(Complete s · draw ·)) (P:=(Planted s · draw ·)) (f:=harvest key draw)
    (g:=fun ts=>collect (ringLevel (positionWord draw.pos)) 38 (ts.map Terminal.node))
    (v:=Prod.mk) (Q:=fun t u _ v=>Finished t u draw true 0 38 v)
    (plant_run h a k) (fun _ _ p=>traversal h a p) (fun _ _ _ _ p q=>complete p q)

theorem total_ok : Emit.valid total=true ∧ total.length≤23400 := by
  have a : Emit.valid plant=true ∧ plant.length≤1100:=by decide +kernel
  have b:=Cascade.Rolled.valid
  unfold total
  rw [Emit.valid_append,List.length_append,a.1,b.1]
  exact ⟨rfl,by omega⟩

end Sprout

end A156.Sign
