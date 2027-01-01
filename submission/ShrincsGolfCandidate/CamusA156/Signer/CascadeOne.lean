-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Signer.CascadeBoard
import ShrincsGolfCandidate.CamusText.MathBlocks

-- ShrincsGolfCandidate.SignerCascadeArgs
section
-- SPDX-License-Identifier: Apache-2.0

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
namespace Cascade

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind level : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

def form (r : Bool) (i : Nat) := many [
  literal .x1 (baseAt r),literal .x24 (depth r i),literal .x27 (inputCount r i),
  literal .x28 (baseHeader r i),literal .x30 (pathAt (index r i)),literal .x3 (metaAt (index r i)),
  literal .x7 i,li .x4 params,li .x26 0,fetch .x5 .x4 8,fetch .x6 .x4 16,
  fetch .x25 .x4 0,fetch .x29 .x3 0]

theorem form_ok (s : MachineState) (b : i<heightOf isRing) :
    (form isRing i).ok s := by
  change True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧
    accessValid (w params + w 8) 8=true ∧ accessValid (w params+w 16) 8=true ∧
    accessValid (w params + w 0) 8=true ∧
    accessValid (w (metaAt (index isRing i)%2^22)+w 0) 8=true ∧ True
  have y := (ranges b).2.2.2.2.2.1
  have z := ForestLayer.meta_lim (Nat.lt_succ_of_lt (ForestLayer.inside b))
  have m : metaEnd ≤ 2^24 := by decide
  simp only [true_and,and_true,w_add,Nat.add_zero,Nat.mod_eq_of_lt y]
  exact ⟨by decide,by decide,by decide,access (by omega) z.2.2⟩

theorem form_run (h : Hash) (s : MachineState) (b : i<heightOf isRing) :
    Exec h ((form isRing i).reserve 29) s ((form isRing i).next s) 29 0 0 :=
  Pack.exec h (form_ok s b) (by decide) (show 27+2 ≤ 29 by decide)

structure Initial (s : MachineState) (d : Draw) (r : Bool) (o i : Nat) : Prop where
  x1 : s.getReg .x1=w (baseAt r)
  x5 : r=false → s.getReg .x5=w o
  x6 : s.getReg .x6=w d.owner.val
  x7 : s.getReg .x7=w i
  x24 : s.getReg .x24=w (depth r i)
  x25 : s.getReg .x25=w (positionWord d.pos)
  x26 : s.getReg .x26=w 0
  x27 : s.getReg .x27=w (inputCount r i)
  x28 : s.getReg .x28=w (baseHeader r i)
  x29 : s.getReg .x29=w (desired d r i)
  x30 : s.getReg .x30=w (pathAt (index r i))

theorem formed (a : Source s draw isRing o) (b : i<heightOf isRing) :
    Initial ((form isRing i).next s) draw isRing o i := by
  obtain ⟨x,y,z,g,r,v,m⟩:=ranges b
  have k : ((form isRing i).next s).getReg .x29=rd s (metaAt (index isRing i)) := by
    change s.getMem (w (metaAt (index isRing i)%2^22)+w 0)=_
    rw [Nat.mod_eq_of_lt v,w_add,Nat.add_zero];rfl
  refine ⟨?_,fun p=>a.next p,a.owner,?_,?_,a.pos,rfl,?_,?_,k.trans (a.metaRows _ _ b).choice,?_⟩
  · exact congrArg w (Nat.mod_eq_of_lt x)
  · exact congrArg w (Nat.mod_eq_of_lt m)
  · exact congrArg w (Nat.mod_eq_of_lt y)
  · exact congrArg w (Nat.mod_eq_of_lt z)
  · exact congrArg w (Nat.mod_eq_of_lt g)
  · exact congrArg w (Nat.mod_eq_of_lt r)

end Cascade

end A156.Sign

end

-- ShrincsGolfCandidate.SignerCascadeStart
section
-- SPDX-License-Identifier: Apache-2.0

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
namespace Cascade

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind level : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

def shift (r : Bool) := many [
  (if r then shl .x7 .x7 40 else shl .x7 .x5 48),binary .ADD .x25 .x25 .x7]
def keep : Cond := ⟨.eq,.x5,.x6,by decide,by decide⟩
def mask := (literal .x29 2048).reserve 5
def choose (r : Bool) := if r then [] else fork keep [] mask
def prepare (r : Bool) := (shift r).reserve 4 ++ choose r
def start (r : Bool) (i : Nat) := (form r i).reserve 29 ++ prepare r

theorem shift_run (h : Hash) (s : MachineState) (r : Bool) :
    Exec h ((shift r).reserve 4) s ((shift r).next s) 4 0 0 := by
  cases r <;> exact Pack.exec h ⟨trivial,trivial,trivial⟩ (by decide) (by decide)

theorem ring_arg (p i : Nat) (hp : p<2^40) (hi : i<256) :
    p+i*2^40=bg p i 0 := by
  unfold bg
  omega

theorem root_arg (p o : Nat) (hp : p<2^40) (ho : o<64) :
    p+o*2^48=bg p 0 o := by
  unfold bg
  omega

theorem tree_ring (a : Initial s draw true o i) (b : i<heightOf true) :
    ((shift true).next s).getReg .x25=w (bg (positionWord draw.pos) i 0) := by
  have e : ((shift true).next s).getReg .x25 = s.getReg .x25 + (s.getReg .x7 <<< (40:Nat)):=rfl
  have k : i<256:=b.trans (by decide)
  simp only [a.x25,a.x7,w_shl,w_add] at e
  exact e.trans (congrArg w (ring_arg _ _ (A156.Fts.positionWord_lt_40 draw.pos) k))

theorem tree_root (a : Initial s draw false o i) (b : o<64) :
    ((shift false).next s).getReg .x25=w (bg (positionWord draw.pos) 0 o) := by
  have e : ((shift false).next s).getReg .x25 = s.getReg .x25 + (s.getReg .x5 <<< (48:Nat)):=rfl
  simp only [a.x25,a.x5 rfl,w_shl,w_add] at e
  exact e.trans (congrArg w (root_arg _ _ (A156.Fts.positionWord_lt_40 draw.pos) b))

theorem keep_iff (a : Initial s draw false o i) (b : o<64) :
    keep.read ((shift false).next s)=true ↔ o=draw.owner.val := by
  have k := draw.owner.isLt.trans_le (ForestLayer.owners_bound draw.pos).2
  change (s.getReg .x5 == s.getReg .x6)=true ↔ _
  rw [a.x5 rfl,a.x6,beq_iff_eq,w_eq (by omega) (by omega)]

theorem prepare_run (h : Hash) (a : Initial s draw isRing o i)
    (b : i<heightOf isRing) (c : isRing=false → o<64) :
    ∃ t, Exec h (prepare isRing) s t 13 0 0 ∧ Point t (ForestLayer.plan draw isRing o i) 0 ∧
      Clobber s t 3 30 ∧ (∀ j, rd t j=rd s j) := by
  have e:=shift_run h s isRing
  cases isRing
  · have f:=tree_root a (c rfl)
    have k:=keep_iff a (c rfl)
    by_cases m : o=draw.owner.val
    · have g : Exec h (choose false) ((shift false).next s) ((shift false).next s) (4+0) 0 0 :=
        Exec.yes (f:=keep) (l':=mask) (k.mpr m) (by decide) Exec.nil
      refine ⟨_,(e.pre g).relax (by decide),⟨⟨a.x1,a.x24,f,a.x27,a.x28,?_,a.x30⟩,a.x26⟩,?_,fun _=>rfl⟩
      · change s.getReg .x29=w (if o=draw.owner.val then rootSibling draw i else 2048)
        rw [if_pos m];exact a.x29
      · intro r z;cases r <;> first | exact absurd z (by decide) | rfl
    · have g : Exec h (choose false) ((shift false).next s)
          ((literal .x29 2048).next ((shift false).next s)) (4+5) 0 0 :=
        Exec.no (f:=keep) (l:=[]) (Bool.eq_false_iff.mpr (mt k.mp m)) (by decide)
          (Pack.exec (v:=literal .x29 2048) h trivial (by decide) (by decide))
      refine ⟨_,(e.pre g).relax (by decide),⟨⟨a.x1,a.x24,f,a.x27,a.x28,?_,a.x30⟩,a.x26⟩,?_,fun _=>rfl⟩
      · change w 2048=w (if o=draw.owner.val then rootSibling draw i else 2048)
        rw [if_neg m]
      · intro r z;cases r <;> first | exact absurd z (by decide) | rfl
  · have g : Exec h (choose true) ((shift true).next s) ((shift true).next s) 0 0 0:=Exec.nil
    refine ⟨_,(e.pre g).relax (by decide),⟨⟨a.x1,a.x24,tree_ring a b,a.x27,a.x28,a.x29,a.x30⟩,
      a.x26⟩,?_,fun _=>rfl⟩
    intro r z;cases r <;> first | exact absurd z (by decide) | rfl

end Cascade

end A156.Sign

end

-- ShrincsGolfCandidate.SignerCascadeOne
section
-- SPDX-License-Identifier: Apache-2.0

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
namespace Cascade

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind level : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

open ForestLayer (Frame Complete)
def single (r : Bool) (i : Nat) := start r i ++ ForestLayer.code r i
def feeLevel (r : Bool) := if r then 166000 else 5300

def stepFor (draw : Draw) (r : Bool) (o : Nat) :=
  if r then ringLevel (positionWord draw.pos) else subLevel (positionWord draw.pos) o

theorem step_eq (draw : Draw) (r : Bool) (o i : Nat) (xs : Nodes) :
    stepFor draw r o i xs=ForestLayer.layer (ForestLayer.plan draw r o i) r i xs := by
  cases r
  · exact ForestLayer.sub_match draw o i xs
  · exact ForestLayer.ring_match draw o i xs

theorem allowance (b : i<heightOf isRing) : 42+ForestLayer.price isRing i ≤ feeLevel isRing := by
  cases isRing
  · have k := (ForestLayer.root_limits b).2
    have g : 2^i≤64:=(Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (Nat.le_succ i)).trans k
    simp only [ForestLayer.price,inputCount,outCount,feeLevel,Bool.false_eq_true,if_false]
    split <;> omega
  · change 42+(42*2053+(11+38*2053))≤166000;decide

theorem original (a : Source s draw isRing o) (b : i<heightOf isRing)
    (x : s.getReg .x1=w (baseAt isRing)) : Clobber s ((form isRing i).next s) 3 30 := by
  intro r q
  cases r <;> first | exact absurd q (by decide) | rfl | exact (formed a b).x1.trans x.symm

theorem single_run (h : Hash) (a : Source s draw isRing o)
    (x : s.getReg .x1=w (baseAt isRing)) (b : i<heightOf isRing)
    (len : xs.length=inputCount isRing i) (d : Tape s (baseAt isRing) xs) :
    Realizes h (single isRing i) s (feeLevel isRing)
      (play h (stepFor draw isRing o i xs).run)
      (Complete s · draw isRing o i ·) := by
  obtain ⟨t,e,p,r,g⟩:=prepare_run h (formed a b) b a.bound
  have z : ∀ j, rd t j=rd s j:=g
  have w : Frame s t draw isRing o i (i+1):=⟨(original a b x).trans r,
    fun i _ _ _ _ _=>z i,fun i _ _=>z i,fun _ i _ _ _ _=>z i⟩
  have k := (a.metaRows isRing i b).copy b (t:=t) (fun i _ _=>z i)
  obtain ⟨u,f,y⟩:=ForestLayer.run h p k b len (d.copy (fun i _ _=>z i))
  rw [step_eq]
  exact ⟨u,(Covers.pre ((form_run h s b).pre e) f).relax (allowance b),
    w.trans y.frame,y.len,y.data,y.saved,y.cursor⟩

end Cascade

end A156.Sign

end

