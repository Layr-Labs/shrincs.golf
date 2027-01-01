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

open A156.Frozen (Terminal)
open Writer (Space)
namespace Cascade.Rolled

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind level : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

open ForestLayer (Frame Complete)

-- x30 records the previous path. Each iteration visits the preceding 512-byte slot.
def point (i : Nat) := pathAt (6+i)

theorem back (a : s.getReg .x30=w (point (i+1))) :
    s.getReg .x30 - w 512=w (point i) := by
  rw [a,show point (i+1)=point i+512 by unfold point pathAt;omega,← w_add]
  exact add_sub_cancel_right ..

theorem level_index (b : i<38) :
    (w (point i) >>> (9:Nat)) - w 1350=w i := by
  have v : point i<2^64:=by unfold point pathAt pathBase;omega
  have e : w (point i) >>> (9:Nat) = w (i+1350) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,w_nat v,w_nat (by omega)]
    unfold point pathAt pathBase;omega
  rw [e,← w_add]
  exact add_sub_cancel_right ..

def load := many [
  li .x3 512, binary .SUB .x30 .x30 .x3, li .x3 245760,
  shr .x4 .x30 3,binary .ADD .x3 .x3 .x4,
  shr .x7 .x30 9, li .x4 1350,binary .SUB .x7 .x7 .x4,
  li .x24 8,literal .x27 2053,literal .x28 (baseHeader true 0),
  li .x4 params,li .x26 0,fetch .x6 .x4 16,fetch .x25 .x4 0,fetch .x29 .x3 0]

theorem load_ok (a : s.getReg .x30=w (point (i+1))) (b : i<38) : load.ok s := by
  change True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧
    True ∧ True ∧ True ∧ True ∧ True ∧
    accessValid (w params+w 16) 8=true ∧ accessValid (w params + w 0) 8=true ∧
    accessValid ((w 245760 + ((s.getReg .x30-w 512) >>> (3:Nat))) + w 0) 8=true ∧ True
  have k : 6+i<45:=by omega
  have z := ForestLayer.meta_lim k
  have m : metaEnd ≤ 2^24 := by decide
  simp only [true_and,and_true,back a,point,ForestLayer.meta_addr k,w_add,Nat.add_zero]
  exact ⟨by decide,by decide,access (by omega) z.2.2⟩

theorem loaded (a : Source s draw true o) (x : s.getReg .x1=w (baseAt true))
    (u : s.getReg .x30=w (point (i+1))) (b : i<38) : Initial (load.next s) draw true o i := by
  have k : (load.next s).getReg .x29=rd s (metaAt (6+i)) := by
    change s.getMem ((w 245760 + ((s.getReg .x30-w 512) >>> (3:Nat))) + w 0)=_
    rw [back u,point,ForestLayer.meta_addr (by omega),w_add,Nat.add_zero];rfl
  refine ⟨x,fun p=>absurd p (by decide),a.owner,?_,rfl,a.pos,rfl,rfl,rfl,
    k.trans (a.metaRows true i b).choice,back u⟩
  change ((s.getReg .x30-w 512) >>> (9:Nat)) - w 1350=w i
  rw [back u,level_index b]

def beforeStep := load.reserve 40 ++ prepare true
def finish := literal .x3 (point 0)
def body := (beforeStep ++ ForestLayer.code true 0) ++ finish.reserve 5
def stop : Cond := ⟨.eq,.x30,.x3,by decide,by decide⟩
def beginLoop := literal .x30 (point 38)
def all := beginLoop.reserve 5 ++ cycle stop body

theorem check (x : s.getReg .x30=w (point i)) (b : i<38) :
    stop.read (finish.next s)=true ↔ i=0 := by
  change (s.getReg .x30 == w (point 0))=true ↔ _
  have v : point i<2^64:=by unfold point pathAt pathBase;omega
  rw [x,beq_iff_eq,w_eq v (by decide)]
  unfold point pathAt;omega

theorem step (h : Hash) (a : Source s draw true o) (x : s.getReg .x1=w (baseAt true))
    (u : s.getReg .x30=w (point (i+1))) (b : i<38)
    (len : xs.length=inputCount true i) (d : Tape s (baseAt true) xs) :
    Realizes h body s 165980 (play h (stepFor draw true o i xs).run)
      (fun t y=>Complete s t draw true o i y ∧ (stop.read t=true ↔ i=0)) := by
  have r₀ : Clobber s (load.next s) 3 30:=by
    intro z l;cases z <;> first | exact absurd l (by decide) | rfl
  have e₀:=Pack.exec h (load_ok u b) (show 40≤2048 by decide) (by decide)
  obtain ⟨t,e,p,r,g⟩:=prepare_run h (loaded a x u b) b a.bound
  have z : ∀ j, rd t j=rd s j:=g
  have w : Frame s t draw true o i (i+1):=⟨r₀.trans r,
    fun i _ _ _ _ _=>z i,fun i _ _=>z i,fun _ i _ _ _ _=>z i⟩
  have k := (a.metaRows true i b).copy (isRing:=true) b (t:=t) (fun i _ _=>z i)
  obtain ⟨v,f,y⟩:=ForestLayer.run h p k b len (d.copy (fun i _ _=>z i))
  have c : Clobber v (finish.next v) 3 30 := by
    intro j l;cases j <;> first | exact absurd l (by decide) | rfl
  have w' : Frame v (finish.next v) draw true o i (i+1):=⟨c,fun _ _ _ _ _ _=>rfl,
    fun _ _ _=>rfl,fun _ _ _ _ _ _=>rfl⟩
  have e' := Pack.exec (v:=finish) (s:=v) h trivial (show 5≤2048 by decide) (by decide)
  have q := (Covers.pre (e₀.pre e) f).post e'
  have cost : 40+13+ForestLayer.price true i+5≤165980 := by
    simp only [ForestLayer.price,inputCount,outCount,if_true]
    decide
  rw [step_eq]
  exact ⟨_,q.relax cost,⟨(w.trans y.frame).trans w',y.len,y.data.copy (fun _ _ _=>rfl),
    (fun j=>(y.saved j).copy (fun _ _ _=>rfl)),y.dest⟩,check (y.dest rfl) b⟩

theorem small : body.length+6≤2^18:=by decide +kernel

theorem loop (h : Hash) (job : Nat→ Nodes→ CoreJob (Nodes × Hist))
    (single : ∀ {t : MachineState} {n : Nat} {ys : List Node},
      Source t draw true o → t.getReg .x1=w (baseAt true) → t.getReg .x30=w (point (n+1)) →
      n<38 → ys.length=inputCount true n → Tape t (baseAt true) ys →
      Realizes h body t 165980 (play h (job n ys).run)
        (fun v y=>Complete t v draw true o n y ∧ (stop.read v=true ↔ n=0))) (a : Source s draw true o) (x : s.getReg .x1=w (baseAt true))
    (u : s.getReg .x30=w (point (i+1))) (b : i<38)
    (len : xs.length=inputCount true i) (d : Tape s (baseAt true) xs) :
    Realizes h (cycle stop body) s ((i+1)*165984)
      (play h (collect job (i+1) xs).run)
      (Finished s · draw true o (i+1) ·) := by
  induction i generalizing s xs with
  | zero =>
    obtain ⟨t,e,f,z⟩:=single a x u b len d
    simp only [collect,bind_plays,play_pure,List.append_nil,List.nil_append,Realizes,zero_add,one_mul]
    exact ⟨t,e.last (f:=stop) (z.mpr rfl),initial_result f⟩
  | succ i ih =>
    obtain ⟨t,e,f,v⟩:=single a x u b len d
    have z:=f.len
    have y:=f.data
    rw [show outCount true (i+1)=inputCount true i from rfl] at z
    rw [show afterAt true (i+1)=baseAt true from rfl] at y
    have aa:=a.copy (t:=t) (fun _ _ p=>f.frame.before (p.trans_le spaces.2.2.1))
    have xx:=(f.frame.reg .x1 (by decide)).trans x
    obtain ⟨r,g,c⟩:=ih aa xx (f.dest rfl) (by omega) z y
    have test := Bool.eq_false_iff.mpr (mt v.mp (Nat.succ_ne_zero i))
    rw [collect]
    simp only [bind_plays,play_pure,List.append_nil,Realizes]
    have cost (n : Nat) : 4+165980+(n+1)*165984 ≤ (n+1+1)*165984:=by omega
    have h₁ := (Covers.again (f:=stop) small e test g).relax (cost i)
    have h₂ := more f c (show i+1<heightOf true from b)
    exact ⟨r,h₁,h₂⟩

theorem run (h : Hash) (a : Source s draw true o) (x : s.getReg .x1=w (baseAt true))
    (len : xs.length=inputCount true 37) (d : Tape s (baseAt true) xs) :
    Realizes h all s (38*166000)
      (play h (collect (stepFor draw true o) 38 xs).run)
      (Finished s · draw true o 38 ·) := by
  have v:=Pack.exec (v:=beginLoop) (s:=s) h trivial (show 5≤2048 by decide) (by decide)
  have aa:=a.copy (t:=beginLoop.next s) (fun _ _ _=>rfl)
  obtain ⟨t,e,f⟩:=loop h (stepFor draw true o) (fun x u v=>step h x u v) aa x (i:=37) rfl (by decide) len (d.copy (fun _ _ _=>rfl))
  have r : Clobber s (beginLoop.next s) 3 30:=by
    intro j l;cases j <;> first | exact absurd l (by decide) | rfl
  have k : Frame s (beginLoop.next s) draw true o 0 38:=
    ⟨r,fun _ _ _ _ _ _=>rfl,fun _ _ _=>rfl,fun _ _ _ _ _ _=>rfl⟩
  exact ⟨t,(Covers.pre v e).relax (by decide),k.trans f.frame,f.len,f.data,f.depth,f.saved⟩

theorem valid : Emit.valid all=true ∧ all.length≤800:=by decide +kernel


end Cascade.Rolled
end A156.Sign
