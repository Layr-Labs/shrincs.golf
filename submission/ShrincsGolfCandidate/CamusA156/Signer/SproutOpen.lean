-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Signer.CascadeOne
import ShrincsGolfCandidate.CamusA156.Signer.CascadeList
import ShrincsGolfCandidate.CamusText.MathBlocks

-- ShrincsGolfCandidate.SignerCascadeAll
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

def code (r : Bool) : Nat → Code
  | 0=>[]
  | i+1=>single r i ++ code r i

theorem run (h : Hash) (a : Source s draw isRing o)
    (x : s.getReg .x1=w (baseAt isRing)) (b : i<heightOf isRing)
    (len : xs.length=inputCount isRing i) (d : Tape s (baseAt isRing) xs) :
    Realizes h (code isRing (i+1)) s ((i+1)*feeLevel isRing)
      (play h (collect (stepFor draw isRing o) (i+1) xs).run)
      (Finished s · draw isRing o (i+1) ·) := by
  induction i generalizing s xs with
  | zero =>
    obtain ⟨t,e,f⟩:=single_run h a x b len d
    simp only [code,collect,bind_plays,play_pure,List.append_nil,List.nil_append,
      Realizes,zero_add,one_mul]
    exact ⟨t,e,initial_result f⟩
  | succ i ih =>
    obtain ⟨t,e,f⟩:=single_run h a x b len d
    have z:=f.len
    have y:=f.data
    rw [show outCount isRing (i+1)=inputCount isRing i by cases isRing <;> rfl] at z
    rw [show afterAt isRing (i+1)=baseAt isRing by cases isRing <;> rfl] at y
    have aa:=a.copy (t:=t) (fun _ _ p=>f.frame.before (p.trans_le spaces.2.2.1))
    have xx:=(f.frame.reg .x1 (by decide)).trans x
    obtain ⟨u,g,c⟩:=ih aa xx (by omega) z y
    rw [code,collect]
    simp only [bind_plays,play_pure,List.append_nil,Realizes]
    exact ⟨u,(e.seq g).relax (by rw [Nat.succ_mul (i+1)];omega),more f c b⟩

theorem start_decode : ∀ r, ∀ i : Fin (heightOf r),
    Emit.valid (start r i.val)=true ∧ (start r i.val).length≤64 := by decide +kernel

theorem decode (b : i≤heightOf isRing) :
    Emit.valid (code isRing i)=true ∧ (code isRing i).length ≤ 584*i := by
  induction i with
  | zero => exact ⟨rfl,le_rfl⟩
  | succ i ih =>
    have e:=ih (by omega)
    have k:=start_decode isRing ⟨i,b⟩
    have lim : heightOf isRing ≤ 38:=by cases isRing <;> decide
    have f:=ForestLayer.decode isRing ⟨i,by omega⟩
    simp only [code,single,Emit.valid_append,List.length_append,e.1,k.1,f.1,Bool.and_true,true_and]
    have x : (start isRing i).length≤64:=k.2
    have y : (ForestLayer.code isRing i).length<520:=f.2
    omega

end Cascade

end A156.Sign

end

-- ShrincsGolfCandidate.SignerSproutAsk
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
namespace Sprout

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind level : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

variable {term : Terminal} {ts : List Terminal}

def shelter := pathAt 44
def scheme (d : Draw) : Plan :=
  ⟨8,0,bg (positionWord d.pos) 0 0,5,2053,ringBase,site d 38,shelter⟩

theorem site_small (d : Draw) (i : Nat) : site d i<2053 := by
  cases i
  · rw [site,A156.Frozen.entry];exact Nat.mod_lt _ (by decide)
  · rw [site,child];exact Nat.mod_lt _ (by decide)

theorem space (d : Draw) : Writer.Space (scheme d) := by
  have q : (scheme d).target <4096 := (site_small d 38).trans (by decide)
  refine ⟨⟨?_,?_,?_,?_,?_,q,?_,?_,?_⟩,?_,?_,?_⟩ <;> simp only [scheme] <;> decide

theorem usable (d : Draw) (c : Component) : Bough.Fits (scheme d) c := by
  change Bough.displacement c+32*(5+1)≤512
  unfold Bough.displacement;split <;> decide

def request (c : Component) := many [
  shl .x13 .x26 16,immediate .ADDI .x13 .x13 257,literal .x5 c.val,
  shl .x5 .x5 28,binary .ADD .x13 .x13 .x5,mv .x14 .x25,
  fetch .x15 .x0 16,fetch .x16 .x0 24,li .x17 0,li .x18 0]

theorem ok (s : MachineState) (c : Component) : (request c).ok s := by
  change True ∧ True ∧ True ∧ True ∧ True ∧ True ∧
    accessValid (s.getReg .x0 + w 16) 8=true ∧ accessValid (s.getReg .x0+w 24) 8=true ∧
    True ∧ True ∧ True
  rw [get_zero];decide +kernel

theorem header (b : i<2053) (c : Component) :
    i*2^16+257+c.val*2^28=hdr 1 1 0 i c.val 0 0 := by
  have := c.isLt
  unfold hdr;omega

theorem regs (s : MachineState) (c : Component) : ((request c).next s).getReg .x13 =
      ((s.getReg .x26 <<< (16:Nat)) + w 257) + (w (c.val%2^22) <<< (28:Nat)) ∧
    ((request c).next s).getReg .x14 = s.getReg .x25 + w 0 ∧
    ((request c).next s).getReg .x15 = s.getMem (s.getReg .x0+w 16) ∧
    ((request c).next s).getReg .x16 = s.getMem (s.getReg .x0+w 24) ∧
    ((request c).next s).getReg .x17 = w 0 ∧
    ((request c).next s).getReg .x18 = w 0 := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem composed (r z : Word) (i : Nat) (b : i<2053) (c : Component)
    (e : z = ((r <<< (16:Nat)) + w 257) + (w (c.val%2^22) <<< (28:Nat)))
    (m : r=w i) : z=w (hdr 1 1 0 i c.val 0 0) := by
  have k : c.val < 2^22:=c.isLt.trans (by decide)
  subst r
  have u : w (c.val%2^22) = w c.val := congrArg w (Nat.mod_eq_of_lt k)
  have f := congrArg (fun j : Word=>(w i <<< (16:Nat))+w 257+(j <<< (28:Nat))) u
  exact (e.trans f).trans (((congrArg₂ (·+·)
    ((congrArg (·+w 257) (w_shl i 16)).trans (w_add _ _)) (w_shl c.val 28)).trans
    (w_add _ _)).trans (congrArg w (header b c)))

theorem assembly (s t : MachineState) (c : Component) (i pos : Nat)
    (hz : s.getReg .x25=w (bg pos 0 0)) (a : Seed s key)
    (tag : t.getReg .x13=w (hdr 1 1 0 i c.val 0 0))
    (e : t.getReg .x14 = s.getReg .x25 + w 0 ∧
      t.getReg .x15 = s.getMem (s.getReg .x0+w 16) ∧
      t.getReg .x16 = s.getMem (s.getReg .x0+w 24) ∧
      t.getReg .x17 = w 0 ∧ t.getReg .x18 = w 0) :
    Compress.Encodes t (terminalPRF key pos i c.val) := by
  obtain ⟨z,u,v,x,y⟩:=e
  simp only [show s.getReg .x0=w 0 from rfl,w_add,as_rd,Nat.zero_add,a.1,a.2] at u v
  have z' : t.getReg .x14=w (bg pos 0 0) :=
    z.trans ((congrArg (·+w 0) hz).trans ((w_add _ 0).trans (congrArg w (Nat.add_zero _))))
  exact Packet.terminal ⟨tag,z',u,v,x,y⟩

theorem packet (p : Point s (scheme draw) i) (a : Seed s key) (b : i<2053) (c : Component) :
    Compress.Encodes ((request c).next s) (terminalPRF key (positionWord draw.pos) i c.val) :=
  assembly s _ c i (positionWord draw.pos) p.tree a
    (composed _ _ i b c (regs s c).1 p.idx) (regs s c).2

def ask (c : Component) := (request c).reserve 14 ++ Compress.node false

theorem ask_run (h : Hash) (p : Point s (scheme draw) i) (a : Seed s key)
    (b : i<2053) (c : Component) :
    let q:=terminalPRF key (positionWord draw.pos) i c.val
    ∃ t,Covers h (ask c) s t 0 [(q,h q)] ∧ Ladder.Returned s t (project 121 (h q)) := by
  have r:=Pack.exec h (ok s c) (show 14≤2048 by decide) (show 12+2≤14 by decide)
  refine Bough.invoke h r (by decide) ?_ (fun _=>rfl) (packet p a b c)
  intro x z;cases x <;> first | exact absurd z (by decide) | rfl

end Sprout

end A156.Sign

end

-- ShrincsGolfCandidate.SignerSproutHalf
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
namespace Sprout

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind level : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

variable {term : Terminal} {ts : List Terminal}

def atEnd (c : Component) := scratch+480+32*c.val
def atPath (c : Component) := shelter+Bough.displacement c
def park (c : Component) := (literal .x23 (atEnd c)).reserve 5 ++ Ladder.save.reserve 5

theorem positions (c : Component) :
    scratch+480≤atEnd c ∧ atEnd c+24≤pad ∧ atEnd c%8=0 ∧
    shelter≤atPath c ∧ atPath c+192≤ shelter+512 := by
  have :=c.isLt
  unfold atEnd atPath Bough.displacement
  have k : scratch%8=0 ∧ scratch+4096=pad:=by decide
  split <;> omega

theorem park_run (h : Hash) (v : Parts s nd) (c : Component) :
    ∃ t, Exec h (park c) s t 10 0 0 ∧ Clobber s t 3 23 ∧
      Local s t (atEnd c) (atEnd c+24) ∧ Cell t (atEnd c) nd := by
  let p := literal .x23 (atEnd c)
  let t := p.next s
  have e:=positions c
  have a : pad≤Heap.start ∧ pad<2^22:=by decide
  have k : t.getReg .x23=w (atEnd c) := congrArg w (Nat.mod_eq_of_lt (by omega))
  have x : Parts t nd:=⟨v.lo,v.mid,v.hi⟩
  have z:=Pack.exec (v:=p) (s:=s) h trivial (show 5≤2048 by decide) (show 3+2≤5 by decide)
  obtain ⟨r,g,m,d⟩:=Ladder.save_run h k x (by omega) e.2.2.1
  refine ⟨_,z.post r,?_,m,d⟩
  intro i b;rw [g];cases i <;> first | exact absurd b (by decide) | rfl

structure Done (s t : MachineState) (draw : Draw) (i : Nat) (c : Component) (v : History) : Prop where
  reg : Clobber s t 3 23
  touch : Touch s t (scheme draw) i
  finish : Cell t (atEnd c) v.finish
  kept : i=site draw 38 → Bough.Trace t (atPath c) 5 v
  other : ∀ j, scratch+192≤j → j<atEnd c → rd t j=rd s j
  before : ∀ j, shelter≤j → j<atPath c → rd t j=rd s j

theorem quiet (a : Answered s t (scheme draw) i part hist)
    (m : scratch+192≤j) (b : j<atPath part) : rd t j=rd s j := by
  have e:=positions part
  have g : shelter+512≤Heap.values ∧ Heap.values<fromHash ∧ fromHash<2^64:=by decide
  apply a.mem _ (by omega) _ (by omega) (by omega)
  change j<(if i=site draw 38 then atPath part else scratch) ∨
    (if i=site draw 38 then atPath part else scratch)+192≤j
  split <;> omega

theorem record {v : MachineState}
    (q : Ladder.Returned s t nd) (a : Answered t u (scheme draw) i part hist)
    (r : Clobber u v 3 23) (m : Local u v (atEnd part) (atEnd part+24))
    (d : Cell v (atEnd part) hist.finish) :
    Done s v draw i part hist := by
  have e:=positions part
  have g : pad≤ shelter ∧ shelter+512<fromHash ∧ fromHash<2^64 := by decide
  refine ⟨((q.reg.wider le_rfl (by decide)).trans a.reg).trans r,
    ((Touch.hash q.mem).trans (Touch.chain a (usable draw part))).trans
      (Touch.localMem (m.widen (by omega) (by omega))),d,?_,?_,?_⟩
  · intro k
    have v:=a.data
    rw [show (scheme draw).ptr i part=atPath part by
      unfold Bough.Plan.ptr;rw [if_pos (show i=(scheme draw).target from k)];rfl] at v
    refine v.copy ?_
    intro j l b;change j < atPath part+192 at b;exact m _ (by omega) (by omega)
  · intro j l b
    exact (m _ (by omega) (.inl b)).trans ((quiet a l (by omega)).trans (q.mem _ (by omega) (by omega)))
  · intro j l b
    exact (m _ (by omega) (by omega)).trans ((quiet a (by omega) b).trans (q.mem _ (by omega) (by omega)))

def half (c : Component) := (ask c ++ Bough.program c) ++ park c

theorem split_play (h : Hash) (draw : Draw) (key : Key) (i : Nat) (c : Component) :
    let q:=terminalPRF key (positionWord draw.pos) i c.val
    let f:=(walk (Bough.step (scheme draw) i c) (scheme draw).cap 0 (project 121 (h q))).run
    play h (privateChain key (positionWord draw.pos) i c.val).run =
      (([(q,h q)] : Log) ++ (play h f).1,(play h f).2) := by
  have e : privateChain key (positionWord draw.pos) i c.val =
      (call (terminalPRF key (positionWord draw.pos) i c.val) (terminal_core ..) >>= fun z =>
      walk (Bough.step (scheme draw) i c) (scheme draw).cap 0 (project 121 z)) := rfl
  rw [e,bind_plays]
  rfl

theorem finish_half (h : Hash) (c : Component) (reply : Answer)
    (r : Covers h (ask c) s t 0 lg)
    (q : Ladder.Returned s t (project 121 reply))
    {y : Log × History}
    (e : Realizes h (Bough.program c) t 17 y
      (fun u v=>Answered t u (scheme draw) i c v)) :
    Realizes h (half c) s 27 (lg++y.1,y.2) (fun v z=>Done s v draw i c z) := by
  obtain ⟨u,g,v⟩:=e
  obtain ⟨w,b,z,m,d⟩:=park_run h v.last c
  exact ⟨w,(r.seq g).post b,record q v z m d⟩

theorem half_run (h : Hash) (p : Point s (scheme draw) i) (a : Seed s key)
    (b : i<2053) (c : Component) :
    Realizes h (half c) s 27 (play h (privateChain key (positionWord draw.pos) i c.val).run)
      (fun t v => Done s t draw i c v) := by
  obtain ⟨t,r,q⟩:=ask_run h p a b c
  have w:=p.copy (q.reg.wider le_rfl (by decide))
  rw [split_play h draw key i c]
  exact finish_half h c _ r q (Bough.run h (space draw).toValid w b (usable draw c) q.answer)

end Sprout

end A156.Sign

end

-- ShrincsGolfCandidate.SignerSproutPair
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
namespace Sprout

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind level : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

variable {term : Terminal} {ts : List Terminal}

variable {v y : History}

def gather := many [literal .x19 (atEnd 1),literal .x20 (atEnd 2),literal .x21 (11*2^8),
  shl .x3 .x26 16,binary .ADD .x21 .x21 .x3]

theorem gather_run (h : Hash) (s : MachineState) :
    Exec h (gather.reserve 13) s (gather.next s) 13 0 0 :=
  Pack.exec h ⟨trivial,trivial,trivial,trivial,trivial,trivial⟩ (by decide) (by decide)

theorem gather_keep (s : MachineState) : Clobber s (gather.next s) 3 23 := by
  intro r z;cases r <;> first | exact absurd z (by decide) | rfl

theorem gather_args (p : Point s (scheme draw) i) (b : i<2053)
    (a : Cell s (atEnd 1) nl) (c : Cell s (atEnd 2) nr) :
    Bough.Operands (gather.next s) 11 0 (bg (positionWord draw.pos) 0 0) i nl nr := by
  have z : (gather.next s).getReg .x21=w (11*2^8)+(s.getReg .x26 <<< (16:Nat)):=rfl
  simp only [p.idx,w_shl,w_add] at z
  have q : 11*2^8+i*2^16=baseTag 11 0 i 0:=by unfold baseTag;omega
  exact ⟨p.tree,z.trans (congrArg w q),⟨atEnd 1,rfl,Ladder.cell_keep a (fun _ _ _=>rfl)⟩,
    ⟨atEnd 2,rfl,Ladder.cell_keep c (fun _ _ _=>rfl)⟩,by decide,by decide,by decide,by omega⟩

structure Both (s : MachineState) (z : Terminal) : Prop where
  left : Bough.Trace s (atPath 1) 5 z.one
  right : Bough.Trace s (atPath 2) 5 z.two

theorem Both.copy (q : Both s term) (m : Archive.Same s t shelter (shelter+512)) :
    Both t term := by
  have a:=positions 1
  have b:=positions 2
  exact ⟨q.left.copy (fun _ l u=>m _ (by omega) (by omega)),
    q.right.copy (fun _ l u=>m _ (by omega) (by omega))⟩

theorem earlier (e : Done s t draw i 1 v) (f : Done t u draw i 2 y) :
    Cell u (atEnd 1) v.finish := by
  have b : scratch+192≤atEnd 1 ∧ atEnd 1+24≤atEnd 2:=by decide
  exact Ladder.cell_keep e.finish (fun _ l h=>f.other _ (by omega) (by omega))

theorem both (e : Done s t draw i 1 v) (f : Done t u draw i 2 y)
    (l : i=site draw 38) (nd : Node) : Both u ⟨nd,v,y⟩ := by
  have b : shelter≤atPath 1 ∧ atPath 1+192≤atPath 2 := by decide
  exact ⟨(e.kept l).copy (fun _ j k=>f.before _ (by omega) (by omega)),f.kept l⟩

end Sprout

end A156.Sign

end

-- ShrincsGolfCandidate.SignerSproutBottom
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
namespace Sprout

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind level : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

variable {term : Terminal} {ts : List Terminal}

def piece := ((half 1 ++ half 2) ++ gather.reserve 13) ++ Bough.combine

theorem result {l r : History} {z : MachineState} (e : Done s t draw i 1 l)
    (f : Done t u draw i 2 r) (v : Ladder.Returned (gather.next u) z nd) :
    Produced s z (scheme draw) i Terminal.node Both ⟨nd,l,r⟩ := by
  have m : Local u z fromHash (toHash+64) := v.mem
  have b : shelter+512≤fromHash ∧ fromHash≤2^64:=by decide
  refine ⟨((e.reg.trans f.reg).trans (gather_keep u)).trans (v.reg.wider le_rfl (by decide)),
    (e.touch.trans f.touch).trans (Touch.hash m),v.answer,?_⟩
  intro k
  exact (both e f k nd).copy (fun i _ hi=>m i (by omega) (.inl (by omega)))

theorem merge_halves (h : Hash) (a : Seed s key) (p : Point s (scheme draw) i)
    (b : i<2053) {x y : Log × History}
    (l : Realizes h (half 1) s 27 x (Done s · draw i 1 ·))
    (r : ∀ t, Point t (scheme draw) i → Seed t key →
      Realizes h (half 2) t 27 y (Done t · draw i 2 ·)) :
    let w:=play h (A156.Frozen.hash 121 11 0 (bg (positionWord draw.pos) 0 0) i 0 0
      [x.2.finish,y.2.finish]).run
    Realizes h piece s 67 (x.1++(y.1++w.1),Terminal.mk w.2 x.2 y.2)
      (Produced s · (scheme draw) i Terminal.node Both ·) := by
  obtain ⟨t,e,u⟩:=l
  have q:=a.copy (t:=t) (fun _ k=>u.touch.below (space draw).toValid (k.trans (by decide)))
  obtain ⟨v,f,d⟩:=r t (p.copy u.reg) q
  have g:=gather_args ((p.copy u.reg).copy d.reg) b (earlier u d) d.finish
  obtain ⟨z,run,w⟩:=Bough.combine_run h g
  have c := ((e.seq f).post (gather_run h v)).seq run
  rw [List.append_assoc x.1] at c
  exact ⟨z,c,result u d w⟩

theorem piece_run (h : Hash) (a : Seed s key) (p : Point s (scheme draw) i)
    (b : i<2053) : Realizes h piece s 67
      (play h (bottom key (positionWord draw.pos) i).run)
      (Produced s · (scheme draw) i Terminal.node Both ·) := by
  simp only [bottom,bind_plays,play_pure,List.append_nil]
  exact merge_halves h a p b (half_run h p a b 1) (fun _ q v=>half_run h q v b 2)

end Sprout

end A156.Sign

end

-- ShrincsGolfCandidate.SignerSproutAll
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
namespace Sprout

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind level : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

variable {term : Terminal} {ts : List Terminal}

def code := Writer.code false piece

theorem decode : Emit.valid code=true ∧ code.length≤1024 ∧
    (Writer.item false piece).length+6 ≤ 2^18 := by decide +kernel

theorem op (h : Hash) (key : Key) (d : Draw) :
    Operation h (scheme d) false piece 67 (fun i=>(bottom key (positionWord d.pos) i).run)
      Terminal.node (fun s=>Seed s key) Both := by
  refine ⟨space d,decode.2.2,?_,?_,?_⟩
  · intro s t i a _ v
    exact a.copy (fun _ b=>v.early (space d) (b.trans (by decide)))
  · intro s t z a m
    exact a.copy m
  · intro s i a p b
    exact piece_run h a p b

structure Ready (s t : MachineState) (d : Draw) (ts : List Terminal) : Prop where
  reg : Clobber s t 3 26
  mem : Patch s t scratch (ringBase+2*span) shelter (shelter+512)
  len : ts.length=2053
  data : Tape t ringBase (ts.map Terminal.node)
  chosen : Both t (ts.getD (site d 38) default)

theorem ready (a : Writer.State s t (scheme draw) false Terminal.node Both ts)
    (b : ts.length=2053) : Ready s t draw ts := by
  have e : site draw 38<ts.length:=by rw [b];exact site_small draw 38
  refine ⟨a.reg,a.mem.shrink (space draw) b.le,b,a.data,?_⟩
  simpa only [List.getD,List.getElem?_eq_getElem e,Option.getD_some] using a.saved _ e rfl

def harvest (key : Key) (d : Draw) := A156.Frozen.many (bottom key (positionWord d.pos)) 2053 0
theorem run (h : Hash) (a : Seed s key) (p : Point s (scheme draw) 0) :
    Realizes h code s (85*2053) (play h (harvest key draw).run) (Ready s · draw ·) := by
  obtain ⟨t,r,g⟩:=Writer.run (op h key draw) a p
  exact ⟨t,r,ready g (Generate.series_length ..)⟩

end Sprout

end A156.Sign

end

-- ShrincsGolfCandidate.SignerSproutOpen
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
namespace Sprout

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind level : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

variable {term : Terminal} {ts : List Terminal}

def init := many [literal .x1 ringBase,literal .x24 5,literal .x26 0,literal .x27 2053,
  literal .x28 (baseTag 8 0 0 0),literal .x30 shelter,li .x3 params,
  fetch .x25 .x3 0,fetch .x29 .x3 32]

theorem inputs (h : Hash) (a : Board s draw) :
    let t:=init.next s
    Exec h (init.reserve 23) s t 23 0 0 ∧ t.getReg .x2=s.getReg .x2 ∧
      (∀ i, rd t i=rd s i) ∧ Point t (scheme draw) 0 := by
  have b : init.ok s := by
    change True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧
      accessValid (w params+w 0) 8=true ∧ accessValid (w params+w 32) 8=true ∧ True
    decide +kernel
  have g : positionWord draw.pos=bg (positionWord draw.pos) 0 0 := by
    have p:=A156.Fts.positionWord_lt_40 draw.pos
    unfold bg;omega
  have hdr : baseTag 8 0 0 0%2^22=baseTag 8 0 0 0:=by decide +kernel
  refine ⟨Pack.exec h b (by decide) (by decide),rfl,fun _=>rfl,
    ⟨rfl,rfl,a.pos.trans (congrArg w g),rfl,?_,a.site,rfl⟩,rfl⟩
  exact congrArg w hdr

def plant := init.reserve 23 ++ code

structure Planted (s t : MachineState) (d : Draw) (ts : List Terminal) : Prop where
  base : t.getReg .x1=w ringBase
  cursor : t.getReg .x30=w shelter
  table : t.getReg .x2=s.getReg .x2
  mem : Patch s t scratch subBase shelter pathEnd
  len : ts.length=2053
  data : Tape t ringBase (ts.map Terminal.node)
  chosen : Both t (ts.getD (site d 38) default)

theorem plant_run (h : Hash) (a : Board s draw) (k : Seed s key) :
    Realizes h plant s (23+85*2053) (play h (harvest key draw).run) (Planted s · draw ·) := by
  obtain ⟨e,v,g,p⟩:=inputs h a
  obtain ⟨u,r,z⟩:=run h (k.copy (fun i _=>g i)) p
  have m : Patch s (init.next s) scratch subBase shelter pathEnd:=fun i _ _ _ _ _=>g i
  exact ⟨u,Covers.pre e r,(z.reg _ (by decide)).trans p.base,
    (z.reg _ (by decide)).trans p.dest,(z.reg _ (by decide)).trans v,
    m.trans z.mem,z.len,z.data,z.chosen⟩

end Sprout

end A156.Sign

end

