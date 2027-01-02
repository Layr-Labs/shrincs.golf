-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Signer.SliceAll
import ShrincsGolfCandidate.CamusA156.Signer.Install
import ShrincsGolfCandidate.CamusText.MathBlocks

-- ShrincsGolfCandidate.SignerCloseTask
section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048

namespace A156.Sign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv (execute_ordinary execute_hash)
open A156.Yukon (log log_map log_query log_pure log_bind)

open A156.Images A156.Assembly A156.Early.CoinsLift A156.Bounded
open A156.Frozen (signFull)
open A156.Trace (play)
open A156.OracleCost (signBlocks)

attribute [local irreducible] play A156.Frozen.Wire.pack signFull Riscv.execute evalWithAnswerFn
  log A156.Paid.blocks
theorem machine {im : Image} {body : Code}
    (sz : im.byteSize < MAX_PROGRAM_BYTES) (code : Located im 0 (program body))
    (sim : Implements im body) : A156.Bounded.Machine im := by
  have facts (sk : SecretKey) (m : Message) (h : Hash) :
      let r := evalWithAnswerFn h ((candidate im).run .sign (sk,m))
      r.cycles < CYCLE_LIMIT ∧ r.compressions ≤ signBlocks sk m h ∧
      (signBlocks sk m h < blockLimit →
        r.output = (play h (signFull A156.Frozen.Wire.pack sk m)).2 ∧
        (play h (signFull A156.Frozen.Wire.pack sk m)).1.length ≤
          calls h (machinePrograms (candidate im) .sign (sk,m))) := by
    obtain ⟨t,c,run,price,output⟩ := sim sk m h
    obtain ⟨time,blocks,ok⟩ := metered code (first_pc im sk m) run
    obtain ⟨tc,bc,oc,nc⟩ := observed im sk m h
    refine ⟨tc.trans_lt time,bc.trans_le blocks,?_⟩
    intro low
    have fit : c ≤ allowance := price.trans ((Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.le_of_lt low)) _).trans (by decide +kernel))
    obtain ⟨ex,mem,cn,_⟩ := ok fit
    refine ⟨oc.trans ?_,(nc.trans cn).symm.le⟩
    unfold Actual
    rw [ex,read_eq mem]
    exact output
  exact ⟨sz,fun sk m h => (facts sk m h).1,
    fun h sk m => (facts sk m h).2.1,
    fun h sk m low => ((facts sk m h).2.2 low).1,
    fun h sk m low => ((facts sk m h).2.2 low).2⟩

end A156.Sign
end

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
open A156.Flow A156.Frozen A156.Sampling A156.Digest A156.Trace A156.Paid A156.Window
open A156.ScanRefine
open Pack
namespace Scan

open A156.Codec (CodecValue)
variable {s t u : MachineState} {z : Answer} {d : Dead} {tar : Target}
  {r : Salt} {n i : Nat} {m : A156.Paid.Message} {h : Hash}
variable {j : Nat} {p : Position} {l : Nat}

variable {P : MachineState → Prop} {task : Code} {attempt : Attempt CodecValue}
  {fee : Nat} {y : A156.Paid.Log} {out : Nat ⊕ CodecValue}

variable {sk : Secret} {im : Image} {firstCode : Code} {cost : Nat}

theorem Implementation.machine (ok : Implementation im firstCode task cost fee)
    (sz : im.byteSize < MAX_PROGRAM_BYTES)
    (code : Located im 0 (program (whole firstCode task))) : A156.Bounded.Machine im :=
  A156.Sign.machine sz code ok.implements

end Scan
end A156.Sign
end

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
open A156.Clock.Local.Data (word_read below above raw raw_eq length_bytes)
open A156.Assembly (candidate)
open Compress (toHash)
open Orchard (Static)
namespace Boot

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}


variable {sk : SecretKey} {msg : ShrincsGolf.Message} {book rest : List Nat}
    {buf : List Byte} {v : BitVec 256} {addr : Nat}

open Orchard (header headPrice)
variable {task : Code} {fee : Nat}

theorem machine (a : book.length ≤ 22998)
    (b : 4*(64000+task.length)+8*(822+book.length) ≤ 2^20)
    (valid : Emit.valid task=true) (checks : gates task.length=true)
    (cost : fee ≤ 1040000000) (run : Attempts (baseOf book.length) book task fee) :
    A156.Bounded.Machine (image task book) := by
  obtain ⟨lo,fit,short,n,sz⟩:=sizes a b
  rw [← addr_of book task] at run
  have sim:=implementation (im:=image task book) rfl lo fit short run cost
  exact sim.machine sz (Emit.faithful (all_valid valid checks) n)

end Boot
end A156.Sign
end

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
open Cascade (params paramsEnd Board literal)
open A156.Frozen (Terminal)
open Writer (Space)
open A156.Sampling (readDraw fields v1 v3 pick ownerIdx sh who position slot_bounds)
open A156.Digest (B₁ B₂ B₃)
open A156.ScanRefine (ansW0 ansW1 ansW2 ansW3 rvY rvLeaf)
open A156.VerifyWalk.Paths (pos0_ok pos2_ok low_owner route_ok)
open Scan (DigestWords)
open Unpack (LoadedAt divN remN)
open A156.VerifyWalk.Ranks (foldDigits fold_spec fold_lt root_len last_len triple_len Short)
open Setup (Table twin twin_low twin_high)
open Alphabet (output)
open Archive (Same)
open Passage (Stable completeBook goalAt)
open Canopy (depth)
open Orchard (cache nodeAt Cache)
open Passage (library)
open HT (basisFor saved preRow atRow tableTop accepted)
open Corridor (firstPtr limitPtr nonceAt openAt)
open Reveal (beginAtLayer endAtLayer)
open Turn (Checked Env Need Pending Outcome Win Built Inputs Prepared)
open Route (Mates)
open Dispatch (Bundle Stamp)
open Turn (pieces chainStart chainStop Untouched)
open A156.Codec (CodecValue)
open A156.ScanRefine (saltLo saltHi)
open Dispatch (Interim rounds Complete)
open Scan (Report)
namespace Close

section
variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

variable {z : Answer} {a₀ a₁ a₂ a₃ owner raw : Nat}


variable {fr : Forest} {side tab ix entryPtr val width : Nat} {values : List Nat}


variable {nodes : List Node} {pk : Pick} {book rest : List Nat} {level : Layer}
  {sk : SecretKey} {msg : A156.Paid.Message} {tar : A156.Sampling.Target} {dead : A156.Flow.Dead}
  {salt : Salt} {mat : Material} {bs : Basis} {pre : Pre} {rs : List Row} {row : Row}

variable {witness pick₀ pick₁ pick₂ pick₃ : Pick} {θ : Layer} {value oldRank : Nat}
  {next : Material → Job (Nat ⊕ A156.Codec.CodecValue)}
  {α β : Type} {o : Log × α} {src₀ dst₀ : Nat}

variable {P : MachineState → Prop} {r₀ : Interim} {w₀ w₁ w₂ w₃ : Pick}
attribute [local irreducible] play eval upper HT.bank HT.atRow HT.record HT.outgoing
  HT.tableTop Frozen.signer Wire.value Frozen.finish Slice.program Crown.code Dispatch.rounds

abbrev Safe (s t : MachineState) := Same s t 4096 124672

theorem safe (x : Stable s t) : Safe s t :=x.low.sub (by decide) (by decide)
theorem safe_output (x : Mill.Frame s t) : Safe s t :=
  fun i l b=>x i (by omega) (by omega)

theorem saved_by (x : Safe s t) (a : Scan.Saved s tar dead msg n salt j p₀) :
    Scan.Saved t tar dead msg n salt j p₀:=
  ⟨a.toContext.copy x,a.toPointers.copy (x.sub (by decide) (by decide))⟩

structure HasSalt (s : MachineState) (r : Salt) : Prop where
  lo : rd s 4104=saltLo r
  hi : rd s 4112=saltHi r

theorem HasSalt.copy (a : HasSalt s salt) (e : Safe s t) : HasSalt t salt:=
  ⟨(e _ (by decide) (by decide)).trans a.lo,(e _ (by decide) (by decide)).trans a.hi⟩

def finish := Crown.code ++ Slice.program
def finalFee := Crown.payment + 5051661

theorem finish_ok : Checked finish 47535:=Crown.checked.append Slice.program_ok

theorem produced (env : Env h key draw witness addr s) (r : HasSalt s salt)
    (a : Bundle h key draw pick₀ pick₁ pick₂ pick₃ s) (v : HT.topGood h key witness) :
    ∃ t, Covers h finish s t finalFee (play h (upper key draw.pos.f3.val).run).1 ∧
      Safe s t ∧ t.getReg .x10=0 ∧ readBuffer t 80 2736=
        A156.Codec.encode (Wire.value salt draw (HT.outgoing h key draw witness pick₀ pick₁ pick₂ pick₃)):=by
  obtain ⟨u,m,e,b⟩:=Crown.run env a v
  have q:=r.copy (safe e)
  obtain ⟨t,d,j,k,y⟩:=Slice.run (salt:=salt) h ⟨b,q.lo,q.hi⟩
  exact ⟨t,m.post d,(safe e).trans (safe_output j),k,y⟩

theorem match_finish (h : Hash) (key : Key) (draw : Draw) (w a b c e : Pick)
    (salt : Salt) (x : Material) (eq : x.saved=HT.record h key draw a b c e) :
    play h (Dispatch.finish (renderWith Wire.pack w) key (tableTop h key w) salt draw (.inr x))=
    ((play h (upper key draw.pos.f3.val).run).1,
      .inr (Wire.value salt draw (HT.outgoing h key draw w a b c e))) :=by
  simp only [Dispatch.finish,Frozen.finish,play_link,bind_plays,play_pure,Orchard.witness_run,
    List.append_nil,eq,renderWith,Wire.pack]
  rw [HT.outgoing,eval]

def win : Cond:=⟨.eq,.x10,.x0,by decide,by decide⟩
def resolve := fork win finish []
theorem yes (a : s.getReg .x10=0) : win.read s=true:=by
  change (s.getReg .x10 == (0:Word))=true
  rw [a];rfl

theorem no (a : s.getReg .x10=w (min i 4+1)) : win.read s=false:=by
  change (s.getReg .x10 == w 0)=false
  rw [a]
  exact Bool.eq_false_iff.mpr (mt beq_iff_eq.mp (mt (w_eq (by omega) (by decide)).mp (by omega)))
end

section
variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

variable {z : Answer} {a₀ a₁ a₂ a₃ owner raw : Nat}


variable {fr : Forest} {side tab ix entryPtr val width : Nat} {values : List Nat}


variable {nodes : List Node} {pk : Pick} {book rest : List Nat} {level : Layer}
  {sk : SecretKey} {msg : A156.Paid.Message} {tar : A156.Sampling.Target} {dead : A156.Flow.Dead}
  {salt : Salt} {mat : Material} {bs : Basis} {pre : Pre} {rs : List Row} {row : Row}

variable {witness pick₀ pick₁ pick₂ pick₃ : Pick} {θ : Layer} {value oldRank : Nat}
  {next : Material → Job (Nat ⊕ A156.Codec.CodecValue)}
  {α β : Type} {o : Log × α} {src₀ dst₀ : Nat}

variable {P : MachineState → Prop} {r₀ : Interim} {w₀ w₁ w₂ w₃ : Pick}
attribute [local irreducible] play eval upper HT.bank HT.atRow HT.record HT.outgoing
  HT.tableTop Frozen.signer Wire.value Frozen.finish Slice.program Crown.code Dispatch.rounds

abbrev Policy (addr : Nat) (h : Hash) (key : Key) (pk : Pick):=
  Boot.Frame addr library key (eval h (canon key 3 0)) pk

def Result (addr : Nat) (h : Hash) (k : Key) (w : Pick) (s t : MachineState)
    (out : Nat ⊕ CodecValue) :=
  Safe s t ∧ Report (Policy addr h k w) t out

theorem resolve_run (key : Key) (p : Policy addr h key witness s) (r : HasSalt s salt)
    (ok : HT.topGood h key witness) (c : Complete h key draw witness addr s t r₀) :
    Realizes h resolve t (4+finalFee) (play h (Dispatch.finish (renderWith Wire.pack witness)
      key (tableTop h key witness) salt draw r₀)) (Result addr h key witness s) :=by
  obtain ⟨e,b⟩:=c
  cases r₀ with
  | inl i =>
    have f : Exec h [] t t finalFee 0 0 :=Exec.nil.relax (Nat.zero_le _)
    have y:=finish_ok.2
    rw [Dispatch.finish,Orchard.witness_run]
    exact ⟨t,(Covers.nop f).no (no b) (by omega),safe e,b,e.frame p⟩
  | inr x =>
    obtain ⟨j,a,w₀,w₁,w₂,w₃,y,q⟩:=b
    obtain ⟨u,k,i,z,v⟩:=produced a (r.copy (safe e)) q ok
    rw [match_finish _ _ _ _ _ _ _ _ _ _ y]
    exact ⟨u,k.yes (yes j) (by decide),(safe e).trans i,z,v⟩

def attemptCode:=rounds ++ resolve
def attemptFee:=1033125916+(4+finalFee)

theorem attempt_run (a : Env h key draw witness addr s) (b : s.getReg .x11=w 0)
    (r : HasSalt s salt) (ok : HT.topGood h key witness) :
    Realizes h attemptCode s attemptFee
      (play h (Flow.attempt (signer (renderWith Wire.pack witness)) key (eval h (canon key 3 0))
        (tableTop h key witness) salt draw)) (Result addr h key witness s):=by
  have k:=a.top
  rw [HT.bank] at k
  rw [Dispatch.reference]
  exact (Dispatch.run a b).bind (fun t v f=>resolve_run key k r ok f)
end

section
variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

variable {z : Answer} {a₀ a₁ a₂ a₃ owner raw : Nat}


variable {fr : Forest} {side tab ix entryPtr val width : Nat} {values : List Nat}


variable {nodes : List Node} {pk : Pick} {book rest : List Nat} {level : Layer}
  {sk : SecretKey} {msg : A156.Paid.Message} {tar : A156.Sampling.Target} {dead : A156.Flow.Dead}
  {salt : Salt} {mat : Material} {bs : Basis} {pre : Pre} {rs : List Row} {row : Row}

variable {witness pick₀ pick₁ pick₂ pick₃ : Pick} {θ : Layer} {value oldRank : Nat}
  {next : Material → Job (Nat ⊕ A156.Codec.CodecValue)}
  {α β : Type} {o : Log × α} {src₀ dst₀ : Nat}

variable {P : MachineState → Prop} {r₀ : Interim} {w₀ w₁ w₂ w₃ : Pick}
attribute [local irreducible] play eval upper HT.bank HT.atRow HT.record HT.outgoing
  HT.tableTop Frozen.signer Wire.value Frozen.finish Slice.program Crown.code Dispatch.rounds

private theorem takeBits_safe (s : MachineState) : Unpack.takeBits.ok s := (by repeat' first | apply And.intro | trivial)
private theorem flags_safe (s : MachineState) : Unpack.flags.ok s := ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
private theorem setPos_safe (s : MachineState) : Unpack.setPos.ok s := (by repeat' first | apply And.intro | trivial)
private theorem joinPos_safe (s : MachineState) : Unpack.joinPos.ok s := ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
private theorem limbs_safe (s : MachineState) : Unpack.limbs.ok s := ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
private theorem sections_safe (s : MachineState) : Unpack.sections.ok s := (by repeat' first | apply And.intro | trivial)

def prefixPack := Pack.seq (Pack.seq (Pack.seq Unpack.takeBits Unpack.flags)
  (Pack.seq Unpack.setPos Unpack.joinPos)) (Pack.seq Unpack.limbs Unpack.sections)
def initPack := Pack.seq prefixPack (Pack.seq Unpack.publish (li .x11 0))
def initializeCode := initPack.reserve 239

private theorem prefix_safe (s : MachineState) : prefixPack.ok s :=
  And.intro (And.intro (And.intro (takeBits_safe s) (flags_safe _))
    (And.intro (setPos_safe _) (joinPos_safe _))) (And.intro (limbs_safe _) (sections_safe _))

private theorem prefix_state (s : MachineState) : prefixPack.next s = Unpack.state s := rfl

private theorem launch_init (h : Hash) (s : MachineState)
    (ok : (Pack.seq Unpack.publish (li .x11 0)).ok (Unpack.state s)) :
    Exec h initializeCode s ((li .x11 0).next (Unpack.publish.next (Unpack.state s)))
      (Unpack.charge+3) 0 0 := by
  rw [← prefix_state] at ok ⊢
  have valid : initPack.ok s := And.intro (prefix_safe s) ok
  exact Pack.exec h valid (by decide) (by decide +kernel)

def task := initializeCode ++ attemptCode
def cost := Unpack.charge+3+attemptFee

/-- One reservation covers parsing, publishing and the initial layer index. -/
theorem initialize_run (h : Hash) (a : Unpack.Begin s z) :
    ∃ u, Exec h initializeCode s ((li .x11 0).next u) (Unpack.charge+3) 0 0 ∧
      Unpack.LoadedAt u (readDraw z) ∧ u.getReg .x2=s.getReg .x2 ∧
      Local s u params paramsEnd:=by
  obtain ⟨r,x,k,q⟩:=Unpack.parse_run h a
  have ok : Unpack.publish.ok (Unpack.state s):=by
    change True ∧
      accessValid (w params + w 0) 8=true ∧
      accessValid (w params + w 16) 8=true ∧
      accessValid (w params + w 24) 8=true ∧
      accessValid (w params + w 40) 8=true ∧
      accessValid (w params + w 48) 8=true ∧
      accessValid (w params + w 56) 8=true ∧
      accessValid (w params + w 64) 8=true ∧
      accessValid (w params + w 72) 8=true ∧
      accessValid (w params + w 80) 8=true ∧
      accessValid (w params + w 88) 8=true ∧
      accessValid (w params + w 96) 8=true ∧
      accessValid (w params + w 104) 8=true ∧
      accessValid (w params + w 112) 8=true ∧ True
    decide +kernel
  have both : (Pack.seq Unpack.publish (li .x11 0)).ok (Unpack.state s):=And.intro ok trivial
  have e := launch_init h s both
  refine ⟨Unpack.publish.next (Unpack.state s),e,Unpack.pub_loaded x,
    (Unpack.pub_reg (Unpack.state s)).trans k,?_⟩
  exact fun j l g=>((Unpack.pub_frame (Unpack.state s)) j l g).trans (q j)

theorem setup (p : Policy addr h key witness s) (a : Scan.Ready s tar dead msg n salt j z) :
    ∃ t, Exec h initializeCode s t (Unpack.charge+3) 0 0 ∧ Stable s t ∧
      Env h key (readDraw z) witness addr t ∧ t.getReg .x11=w 0 ∧ HasSalt t salt:=by
  obtain ⟨u,r,b,e,m⟩:=initialize_run h ⟨a.toDigestWords,a.yy,a.idx⟩
  have f:=Stable.write e m (by decide) (by decide)
  let t:=(li .x11 0).next u
  have k : Stable s t:=f.trans (.of_mem rfl (fun _=>rfl))
  have q : HasSalt s salt:=⟨a.salt₀,a.salt₁⟩
  refine ⟨t,r,k,⟨?_,b.copy (fun _ _ _ _ _=>rfl)⟩,rfl,q.copy (safe k)⟩
  rw [HT.bank]
  exact k.frame p

theorem task_run (p : Policy addr h (seedOf sk) witness s)
    (a : Scan.Ready s tar dead msg n salt j z) (ok : HT.topGood h (seedOf sk) witness) :
    Realizes h task s cost
      (play h (Scan.tries sk (eval h (canon (seedOf sk) 3 0)) witness salt (readDraw z)))
      (fun t v=>Scan.Saved t tar dead msg n (salt+1#97) j (readDraw z).pos ∧
        Report (Policy addr h (seedOf sk) witness) t v):=by
  obtain ⟨u,r,f,e,b,y⟩:=setup p a
  have run:=attempt_run e b y ok
  rw [HT.tableTop] at run
  rw [Scan.tries,Scan.pickSigner,withTop]
  obtain ⟨t,k,q,v⟩:=run
  exact ⟨t,Covers.pre r k,saved_by q (f.scan a.toSaved),v⟩

theorem price : cost ≤ 1040000000:=by
  have g (x : Nat) (b : x ≤ 350) : x+3+1038429227≤1040000000:=by omega
  exact g _ Unpack.decode.2.2
end

end Close

end A156.Sign

end

-- ShrincsGolfCandidate.SignerCloseLengths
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
open Cascade (params paramsEnd Board literal)
open A156.Frozen (Terminal)
open Writer (Space)
open A156.Sampling (readDraw fields v1 v3 pick ownerIdx sh who position slot_bounds)
open A156.Digest (B₁ B₂ B₃)
open A156.ScanRefine (ansW0 ansW1 ansW2 ansW3 rvY rvLeaf)
open A156.VerifyWalk.Paths (pos0_ok pos2_ok low_owner route_ok)
open Scan (DigestWords)
open Unpack (LoadedAt divN remN)
open A156.VerifyWalk.Ranks (foldDigits fold_spec fold_lt root_len last_len triple_len Short)
open Setup (Table twin twin_low twin_high)
open Alphabet (output)
open Archive (Same)
open Passage (Stable completeBook goalAt)
open Canopy (depth)
open Orchard (cache nodeAt Cache)
open Passage (library)
open HT (basisFor saved preRow atRow tableTop accepted)
open Corridor (firstPtr limitPtr nonceAt openAt)
open Reveal (beginAtLayer endAtLayer)
open Turn (Checked Env Need Pending Outcome Win Built Inputs Prepared)
open Route (Mates)
open Dispatch (Bundle Stamp)
open Turn (pieces chainStart chainStop Untouched)
open A156.Codec (CodecValue)
open A156.ScanRefine (saltLo saltHi)
open Dispatch (Interim rounds Complete)
open Scan (Report)
namespace Close

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

variable {z : Answer} {a₀ a₁ a₂ a₃ owner raw : Nat}


variable {fr : Forest} {side tab ix entryPtr val width : Nat} {values : List Nat}


variable {nodes : List Node} {pk : Pick} {book rest : List Nat} {level : Layer}
  {sk : SecretKey} {msg : A156.Paid.Message} {tar : A156.Sampling.Target} {dead : A156.Flow.Dead}
  {salt : Salt} {mat : Material} {bs : Basis} {pre : Pre} {rs : List Row} {row : Row}

variable {witness pick₀ pick₁ pick₂ pick₃ : Pick} {θ : Layer} {value oldRank : Nat}
  {next : Material → Job (Nat ⊕ A156.Codec.CodecValue)}
  {α β : Type} {o : Log × α} {src₀ dst₀ : Nat}

variable {P : MachineState → Prop} {r₀ : Interim} {w₀ w₁ w₂ w₃ : Pick}
attribute [local irreducible] play eval upper HT.bank HT.atRow HT.record HT.outgoing
  HT.tableTop Frozen.signer Wire.value Frozen.finish Slice.program Crown.code Dispatch.rounds

theorem descend_length {f : Nat → Code} (e : ∀ i : Fin n, (f i.val).length=k) :
    (Feed.descend f n).length=k*n:=by
  induction n with
  | zero=>simp [Feed.descend]
  | succ n ih=>
    rw [Feed.descend,List.length_append,ih (fun i=>e i.castSucc),Nat.mul_succ,Nat.add_comm (k*n)]
    exact congrArg (fun a=>a+k*n) (e ⟨n,by omega⟩)

theorem lengths :
    Feed.chains.length=58 ∧ Feed.tops.length=35 ∧ Feed.matchesCode.length=35 ∧
    Spool.stream.length=161:=by decide +kernel

theorem encoder_length : Slice.program.length=1436:=by
  have e : Slice.lowParts.length=653 ∧ Slice.highParts.length=314 ∧ Slice.nonces.length=110 ∧
      Feed.saltCode.length=49 ∧ Mill.zero.length=18 ∧ Mill.stop.length=3:=by decide +kernel
  obtain ⟨x,y,z,w⟩:=lengths
  obtain ⟨l,h,k,j,u,t⟩:=e
  simp only [Slice.program,Mill.compute,Slice.allFields,List.length_append,l,h,k,j,u,t,x,y,z,w]

theorem finish_length : finish.length=2225:=by
  have q : Crown.code.length=789:=by decide +kernel
  rw [finish,List.length_append,q,encoder_length]

theorem resolve_ok : Checked resolve 47543:=by
  have n : Checked [] 0:=⟨rfl,le_rfl⟩
  exact finish_ok.split n (by rw [finish_length];decide +kernel)

theorem task_length : task.length=10905:=by
  have k : initializeCode.length=120:=by decide +kernel
  simp only [task,attemptCode,List.length_append,k,resolve,Batch.split_length,
    finish_length,Dispatch.rounds,Batch.repeat_length,Dispatch.length,List.length_nil]

theorem task_ok : Emit.valid task=true:=by
  have i : Checked initializeCode 182:=by unfold Checked;decide +kernel
  exact (i.append (Dispatch.rounds_ok.append resolve_ok)).1

theorem gates : Boot.gates task.length=true:=by rw [task_length];decide +kernel

end Close

end A156.Sign

end

-- ShrincsGolfCandidate.SignerCloseAll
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
open Cascade (params paramsEnd Board literal)
open A156.Frozen (Terminal)
open Writer (Space)
open A156.Sampling (readDraw fields v1 v3 pick ownerIdx sh who position slot_bounds)
open A156.Digest (B₁ B₂ B₃)
open A156.ScanRefine (ansW0 ansW1 ansW2 ansW3 rvY rvLeaf)
open A156.VerifyWalk.Paths (pos0_ok pos2_ok low_owner route_ok)
open Scan (DigestWords)
open Unpack (LoadedAt divN remN)
open A156.VerifyWalk.Ranks (foldDigits fold_spec fold_lt root_len last_len triple_len Short)
open Setup (Table twin twin_low twin_high)
open Alphabet (output)
open Archive (Same)
open Passage (Stable completeBook goalAt)
open Canopy (depth)
open Orchard (cache nodeAt Cache)
open Passage (library)
open HT (basisFor saved preRow atRow tableTop accepted)
open Corridor (firstPtr limitPtr nonceAt openAt)
open Reveal (beginAtLayer endAtLayer)
open Turn (Checked Env Need Pending Outcome Win Built Inputs Prepared)
open Route (Mates)
open Dispatch (Bundle Stamp)
open Turn (pieces chainStart chainStop Untouched)
open A156.Codec (CodecValue)
open A156.ScanRefine (saltLo saltHi)
open Dispatch (Interim rounds Complete)
open Scan (Report)
namespace Close

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

variable {z : Answer} {a₀ a₁ a₂ a₃ owner raw : Nat}


variable {fr : Forest} {side tab ix entryPtr val width : Nat} {values : List Nat}


variable {nodes : List Node} {pk : Pick} {book rest : List Nat} {level : Layer}
  {sk : SecretKey} {msg : A156.Paid.Message} {tar : A156.Sampling.Target} {dead : A156.Flow.Dead}
  {salt : Salt} {mat : Material} {bs : Basis} {pre : Pre} {rs : List Row} {row : Row}

variable {witness pick₀ pick₁ pick₂ pick₃ : Pick} {θ : Layer} {value oldRank : Nat}
  {next : Material → Job (Nat ⊕ A156.Codec.CodecValue)}
  {α β : Type} {o : Log × α} {src₀ dst₀ : Nat}

variable {P : MachineState → Prop} {r₀ : Interim} {w₀ w₁ w₂ w₃ : Pick}
attribute [local irreducible] play eval upper HT.bank HT.atRow HT.record HT.outgoing
  HT.tableTop Frozen.signer Wire.value Frozen.finish Slice.program Crown.code Dispatch.rounds

theorem attempts (addr : Nat) : Boot.Attempts addr library task cost:=by
  intro h sk m rows pk got
  obtain ⟨eq,ok⟩:=HT.retained_witness got
  subst rows
  refine ⟨Boot.stable,by rw [task_length];decide,?_⟩
  intro s d n r j z p a _ _ _
  exact task_run p a ok

def image := Boot.image task library

theorem data_length : image.data.length=50024:=by
  rw [image,Boot.size,Passage.total]

theorem machine : A156.Bounded.Machine image:=by
  refine Boot.machine (book:=library) (task:=task) ?_ ?_ task_ok gates price (attempts _)
  · rw [Passage.total];decide
  · rw [task_length,Passage.total];decide

end Close

end A156.Sign

end

-- ShrincsGolfCandidate.SignerCloseSize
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
open Cascade (params paramsEnd Board literal)
open A156.Frozen (Terminal)
open Writer (Space)
open A156.Sampling (readDraw fields v1 v3 pick ownerIdx sh who position slot_bounds)
open A156.Digest (B₁ B₂ B₃)
open A156.ScanRefine (ansW0 ansW1 ansW2 ansW3 rvY rvLeaf)
open A156.VerifyWalk.Paths (pos0_ok pos2_ok low_owner route_ok)
open Scan (DigestWords)
open Unpack (LoadedAt divN remN)
open A156.VerifyWalk.Ranks (foldDigits fold_spec fold_lt root_len last_len triple_len Short)
open Setup (Table twin twin_low twin_high)
open Alphabet (output)
open Archive (Same)
open Passage (Stable completeBook goalAt)
open Canopy (depth)
open Orchard (cache nodeAt Cache)
open Passage (library)
open HT (basisFor saved preRow atRow tableTop accepted)
open Corridor (firstPtr limitPtr nonceAt openAt)
open Reveal (beginAtLayer endAtLayer)
open Turn (Checked Env Need Pending Outcome Win Built Inputs Prepared)
open Route (Mates)
open Dispatch (Bundle Stamp)
open Turn (pieces chainStart chainStop Untouched)
open A156.Codec (CodecValue)
open A156.ScanRefine (saltLo saltHi)
open Dispatch (Interim rounds Complete)
open Scan (Report)
namespace Close

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

variable {z : Answer} {a₀ a₁ a₂ a₃ owner raw : Nat}


variable {fr : Forest} {side tab ix entryPtr val width : Nat} {values : List Nat}


variable {nodes : List Node} {pk : Pick} {book rest : List Nat} {level : Layer}
  {sk : SecretKey} {msg : A156.Paid.Message} {tar : A156.Sampling.Target} {dead : A156.Flow.Dead}
  {salt : Salt} {mat : Material} {bs : Basis} {pre : Pre} {rs : List Row} {row : Row}

variable {witness pick₀ pick₁ pick₂ pick₃ : Pick} {θ : Layer} {value oldRank : Nat}
  {next : Material → Job (Nat ⊕ A156.Codec.CodecValue)}
  {α β : Type} {o : Log × α} {src₀ dst₀ : Nat}

variable {P : MachineState → Prop} {r₀ : Interim} {w₀ w₁ w₂ w₃ : Pick}
attribute [local irreducible] play eval upper HT.bank HT.atRow HT.record HT.outgoing
  HT.tableTop Frozen.signer Wire.value Frozen.finish Slice.program Crown.code Dispatch.rounds

theorem search_length : Root.searchCode.length=1989:=by
  simp only [Root.searchCode,Root.start,Root.handle,List.length_append,Batch.split_length,
    Root.fallback_length,Pull.valid.2,Root.lengths.1]
  decide +kernel

theorem header_length : Orchard.header.length=3019:=by
  simp only [Orchard.header,Orchard.makeTop,Upper.prepare,Setup.firstSearch,List.length_append,
    search_length]
  decide +kernel

theorem code_length (w₀ : Code) : (Boot.allCode w₀).length=3270+w₀.length:=by
  have u : enter.length=2 ∧ leave.length=2 ∧ Scan.kickoff.length=34 ∧
      (Scan.iteration []).length=204:=by decide +kernel
  rw [Boot.allCode,program,Scan.whole,List.length_append,List.length_append,List.length_append,
    Scan.finish,Batch.split_length,Boot.begin_len,List.length_nil,Boot.startLen,Boot.iterationLen,
    header_length,u.1,u.2.1,u.2.2.1,u.2.2.2]
  omega

theorem program_length : (Boot.allCode task).length=14175:=
  (code_length task).trans (congrArg (3270+·) task_length)

theorem signer_bytes : image.byteSize=106724:=by
  have e : image.code.length=(Boot.allCode task).length := List.length_map Emit.instruction
  rw [Image.byteSize,e,program_length,data_length]

theorem budget : cost=1038429466:=by decide +kernel

end Close

end A156.Sign

end

