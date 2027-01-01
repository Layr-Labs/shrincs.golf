-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Signer.GroveWalk
import ShrincsGolfCandidate.CamusText.MathBlocks

-- ShrincsGolfCandidate.SignerGroveIndex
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
namespace Grove

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind level : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}

variable {ring : Bool}

def lhs (ring : Bool) (i : Nat) := if ring then i else 2*i
def rhs (ring : Bool) (delta i : Nat) := if ring then (i+delta)%2053 else 2*i+1

def wrap := many [mv .x19 .x26,li .x4 1024,immediate .ADDI .x4 .x4 1029,
  binary .ADD .x20 .x26 .x29,binary .REMU .x20 .x20 .x4]

theorem wrap_run (h : Hash) (s : MachineState) :
    Exec h (wrap.reserve 10) s (wrap.next s) 10 0 0 :=
  Pack.exec h ⟨trivial,trivial,trivial,trivial,trivial,trivial⟩ (by decide) (by decide)

theorem wrap_clobber (s : MachineState) : Clobber s (wrap.next s) 3 23 := by
  intro r e;cases r <;> first | exact absurd e (by decide) | rfl

def adjacent := many [shl .x19 .x26 1,immediate .ADDI .x20 .x19 1]

theorem adjacent_run (h : Hash) (s : MachineState) :
    Exec h (adjacent.reserve 4) s (adjacent.next s) 4 0 0 :=
  Pack.exec h ⟨trivial,trivial,trivial⟩ (by decide) (by decide)

theorem adjacent_clobber (s : MachineState) : Clobber s (adjacent.next s) 3 23 := by
  intro r e;cases r <;> first | exact absurd e (by decide) | rfl


def index (ring : Bool) := if ring then wrap else adjacent

theorem index_run (h : Hash) (s : MachineState) (ring : Bool) :
    Exec h ((index ring).reserve 10) s ((index ring).next s) 10 0 0 := by
  cases ring
  · exact Pack.exec h ⟨trivial,trivial,trivial⟩ (by decide) (show 2+2≤10 by decide)
  · exact wrap_run h s

theorem index_keep (s : MachineState) (ring : Bool) : Clobber s ((index ring).next s) 3 23 := by
  cases ring
  · exact adjacent_clobber s
  · exact wrap_clobber s

theorem index_regs (a : Writer.Space cfg) (p : Point s cfg i) (b : i<cfg.count) (ring : Bool) :
    let t:=(index ring).next s
    t.getReg .x19=w (lhs ring i) ∧ t.getReg .x20=w (rhs ring cfg.target i) := by
  have d:=a.size
  have y:=a.target
  cases ring
  · have e : (adjacent.next s).getReg .x19 = s.getReg .x26 <<< (1:Nat) ∧
       (adjacent.next s).getReg .x20 = (s.getReg .x26 <<< (1:Nat))+w 1:=⟨rfl,rfl⟩
    rw [p.idx,w_shl,w_add,show i*2^1=2*i by omega] at e
    exact e
  · have e : (wrap.next s).getReg .x19=s.getReg .x26+w 0 ∧
       (wrap.next s).getReg .x20=rv64_remu (s.getReg .x26+s.getReg .x29) (w 2053):=⟨rfl,rfl⟩
    rw [p.idx,p.target,w_add,w_add,Nat.add_zero,Upper.rem_word _ (by decide) (by decide),
      w_nat (by omega)] at e
    exact e

end Grove

end A156.Sign

end

-- ShrincsGolfCandidate.SignerGrovePair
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
namespace Grove

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind level : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}

variable {ring : Bool}

def resolve := many [li .x4 69632,binary .ADD .x4 .x1 .x4,shl .x19 .x19 5,
  binary .ADD .x19 .x4 .x19,shl .x20 .x20 5,binary .ADD .x20 .x4 .x20,
  shl .x21 .x26 16,binary .ADD .x21 .x28 .x21]

theorem resolve_run (h : Hash) (s : MachineState) :
    Exec h (resolve.reserve 10) s (resolve.next s) 10 0 0 :=
  Pack.exec h ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩ (by decide) (by decide)

theorem resolve_clobber (s : MachineState) : Clobber s (resolve.next s) 3 23 := by
  intro r e;cases r <;> first | exact absurd e (by decide) | rfl


theorem hd (cfg : Plan) (i : Nat) : cfg.hd+i*2^16 = baseTag cfg.kind cfg.layer i 0 := by
  simp only [Bough.Plan.hd,baseTag,Nat.zero_mul,Nat.add_zero]

theorem pair_pointers (a : Writer.Space cfg) (p : Point s cfg i) (b : i<cfg.count)
    (x : s.getReg .x19=w j) (y : s.getReg .x20=w k)
    (l : Cell s (address (cfg.base+span) j) nl)
    (r : Cell s (address (cfg.base+span) k) nr) :
    Bough.Operands (resolve.next s) cfg.kind cfg.layer cfg.tree i nl nr := by
  have lim:=a.size
  have e : (resolve.next s).getReg .x4 = (s.getReg .x1 + w 69632) ∧
    (resolve.next s).getReg .x19 = ((s.getReg .x1 + w 69632) + (s.getReg .x19 <<< (5:Nat))) ∧
    (resolve.next s).getReg .x20 = ((s.getReg .x1 + w 69632) + (s.getReg .x20 <<< (5:Nat))) ∧
    (resolve.next s).getReg .x21 = (s.getReg .x28 + (s.getReg .x26 <<< (16:Nat))) :=
    ⟨rfl,rfl,rfl,rfl⟩
  simp only [p.base,p.header,p.idx,x,y,w_shl,w_add,hd] at e
  obtain ⟨r4,r19,r20,r21⟩ := e

  rw [show cfg.base+69632+j*2^5=address (cfg.base+span) j by unfold address span;omega] at r19
  rw [show cfg.base+69632+k*2^5=address (cfg.base+span) k by unfold address span;omega] at r20
  exact ⟨p.tree,r21,⟨_,r19,Ladder.cell_keep l (fun _ _ _=>rfl)⟩,
    ⟨_,r20,Ladder.cell_keep r (fun _ _ _=>rfl)⟩,a.kind,a.plain,a.layer,by omega⟩

def pairOp (cfg : Plan) (ring : Bool) (xs : List Node) (i : Nat) :=
  A156.Frozen.hash 121 cfg.kind cfg.layer cfg.tree i 0 0
    [xs.getD (lhs ring i) 0,xs.getD (rhs ring cfg.target i) 0]

def combine (ring : Bool) := (index ring).reserve 10 ++ resolve.reserve 10 ++ Bough.combine

def Links (cfg : Plan) (ring : Bool) (xs : List Node) :=
  xs.length≤2053 ∧ ∀ i, i<cfg.count →
    lhs ring i < xs.length ∧ rhs ring cfg.target i < xs.length

def skip (_ : MachineState) (_ : Node) := True

theorem pair_run (h : Hash) (a : Writer.Space cfg) (p : Point s cfg i)
    (b : i<cfg.count) (d : Tape s (cfg.base+span) xs) (size : Links cfg ring xs) :
    Realizes h (combine ring) s 20 (play h (pairOp cfg ring xs i).run)
      (Produced s · cfg i id skip ·) := by
  obtain ⟨x,y⟩:=index_regs a p b ring
  obtain ⟨m,n⟩:=size.2 i b
  have eq : ∀ j,rd ((index ring).next s) j=rd s j:=by intro j;cases ring <;> rfl
  have f:=index_keep s ring
  have r:=pair_pointers a (p.copy f) b x y
    (Ladder.cell_keep (d _ m) (fun _ _ _=>eq _)) (Ladder.cell_keep (d _ n) (fun _ _ _=>eq _))
  obtain ⟨t,k,z⟩:=Bough.combine_run h r
  have g:=f.trans (resolve_clobber _)
  have c:=(index_run h s ring).post (resolve_run h _)
  exact ⟨t,Covers.pre c k,g.trans (z.reg.wider le_rfl (by decide)),Touch.hash
    (fun j l u=>(z.mem j l u).trans (eq j)),z.answer,fun _=>trivial⟩

end Grove

end A156.Sign

end

-- ShrincsGolfCandidate.SignerGrovePairs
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
namespace Grove

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind level : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}

variable {ring : Bool}

def assemble (ring : Bool) := Writer.code false (combine ring)
def pairs (cfg : Plan) (ring : Bool) (xs : List Node) :=
  many (pairOp cfg ring xs) cfg.count 0

theorem combine_ok : ∀ ring, Emit.valid (assemble ring)=true ∧ (assemble ring).length<192 ∧
    (Writer.item false (combine ring)).length+6≤2^18 := by decide +kernel

theorem combine_op (h : Hash) (a : Writer.Space cfg) (size : Links cfg ring xs) :
    Operation h cfg false (combine ring) 20 (fun i=>(pairOp cfg ring xs i).run)
      id (fun s=>Tape s (cfg.base+span) xs) skip := by
  have w:=a.size
  refine ⟨a,(combine_ok ring).2.2,?_,fun _ _ _ _ _=>trivial,?_⟩
  · intro s t n d e m
    apply d.copy
    intro i l b
    have f:=m.other a (e.trans w.2)
    change Archive.Same s t (cfg.base+span) (cfg.base+span+span) at f
    have r:=size.1
    exact f i l (by unfold span at b ⊢;omega)
  · intro s i d p b
    exact pair_run h a p b d size

structure Paired (s t : MachineState) (cfg : Plan) (ys : List Node) : Prop where
  reg : Clobber s t 3 26
  mem : Zone s t cfg false 0 cfg.count
  point : Point t cfg cfg.count
  len : ys.length=cfg.count
  data : Tape t cfg.base ys

theorem paired (a : Writer.State s t cfg false id skip ys)
    (len : ys.length=cfg.count) : Paired s t cfg ys := by
  refine ⟨a.reg,by rw [← len];exact a.mem,by rw [← len];exact a.point,len,?_⟩
  simpa only [List.map_id,beginAt,Bool.false_eq_true,if_false] using a.data

theorem pairs_run (h : Hash) (a : Writer.Space cfg) (p : Point s cfg 0)
    (d : Tape s (cfg.base+span) xs) (size : Links cfg ring xs) :
    Realizes h (assemble ring) s (38*cfg.count)
      (play h (pairs cfg ring xs).run) (Paired s · cfg ·) := by
  obtain ⟨t,r,g⟩:=Writer.run (combine_op h a size) d p
  exact ⟨t,r,paired g (Generate.series_length ..)⟩

end Grove

end A156.Sign

end

-- ShrincsGolfCandidate.SignerForestLayerData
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
namespace ForestLayer

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind level : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

def ringBase := 393216
def subBase := 532480
def pathBase := 688128
def pathAt (i : Nat) := pathBase+512*i
def pathEnd := pathAt 45
def metaBase := 331776
def metaAt (i : Nat) := metaBase+64*i
def metaEnd := metaAt 45
def delta (i : Nat) := 1027^i % 2053

def index (isRing : Bool) (i : Nat) := if isRing then 6+i else i
def heightOf (isRing : Bool) := if isRing then 38 else 6
def direction (isRing : Bool) (i : Nat) := if isRing then 2053+delta i else 2053
def desired (d : Draw) (isRing : Bool) (i : Nat) :=
  if isRing then ringSibling d i else rootSibling d i

def ring (d : Draw) (i : Nat) : Plan :=
  ⟨6,0,bg (positionWord d.pos) i 0,8,2053,ringBase,ringSibling d i,pathAt (6+i)⟩

def root (d : Draw) (o i : Nat) : Plan :=
  ⟨4,i,bg (positionWord d.pos) 0 o,A156.Fts.ownerDepth i,2^(i+1),subBase,
    if o=d.owner.val then rootSibling d i else 2048,pathAt i⟩

def plan (d : Draw) (isRing : Bool) (o i : Nat) := if isRing then ring d i else root d o i

def mix (cfg : Plan) (isRing : Bool) (i : Nat) : Plan :=
  {cfg with kind:=cfg.kind+1,count:=if isRing then cfg.count else cfg.count/2, target:=direction isRing i}

def enabled (isRing : Bool) (d : Draw) (o : Nat) := isRing=true ∨ o=d.owner.val

theorem sizes : ringBase+2*span ≤ subBase ∧ subBase+2*span ≤ pathBase ∧
    pathEnd ≤ 851968 ∧ metaEnd ≤ scratch ∧ metaEnd ≤ pool := by decide

theorem owners_bound (p : Position) : 0<owners p ∧ owners p≤64 := by
  unfold owners arity
  split_ifs <;> decide

theorem jumps : ∀ i : Fin 38, delta i < 2043 := by decide +kernel

theorem jump (isRing : Bool) (b : i<heightOf isRing) :
    2053 ≤ direction isRing i ∧ direction isRing i < 4096 := by
  cases isRing
  · exact ⟨le_rfl,by change 2053<4096;decide⟩
  · have e : delta i <2043:=jumps ⟨i,b⟩
    change 2053 ≤ 2053+delta i ∧ 2053+delta i<4096;omega

theorem path_bounds (p : i<45) :
    subBase+2*span ≤ pathAt i ∧ pathAt i+512 ≤ pathEnd ∧ pathAt i%8=0 := by
  have b:=sizes.2.1
  unfold pathEnd pathAt
  have e : pathBase%8=0:=by decide
  omega

theorem desired_ring (d : Draw) (i : Nat) : ringSibling d i<2053 := Nat.mod_lt _ (by decide)

theorem desired_root (d : Draw) (i : Nat) : rootSibling d i < 2^(i+1) := by
  rw [← A156.Fts.subSib_eq_frozen]
  exact A156.Fts.subSib_lt _ _

theorem root_limits (b : i<6) : 0 < 2^i ∧ 2^(i+1) ≤ 64 := by
  exact ⟨by positivity,Nat.pow_le_pow_right (by decide : 0<(2:Nat)) b⟩

theorem ring_space (d : Draw) (b : i<38) : Writer.Space (ring d i) := by
  obtain ⟨l,u,v⟩:=path_bounds (i:=6+i) (by omega)
  have x : scratch+512 ≤ subBase+2*span ∧ pathEnd≤Heap.start ∧ ringBase ≤ subBase:=by decide
  have e : ringSibling d i<4096:=lt_trans (desired_ring d i) (by decide)
  unfold ring;constructor
  · constructor <;> dsimp only <;> first | decide | omega
  · exact (by decide : pad≤ringBase)
  · dsimp only;omega
  · exact (by decide : ringBase%8=0)

theorem root_space (d : Draw) (o : Nat) (b : i<6) : Writer.Space (root d o i) := by
  obtain ⟨l,u,v⟩:=path_bounds (i:=i) (by omega)
  have x : scratch+512 ≤ subBase+2*span ∧ pathEnd≤Heap.start:=by decide
  have lim:=root_limits b
  have q:=desired_root d i
  have h : 0<2^(i+1) ∧ 2^(i+1)≤2053:=by omega
  have y : (if o=d.owner.val then rootSibling d i else 2048)<4096:=by split <;> omega
  -- the root plan's cap is the owner depth now, which decide cannot evaluate
  have hd:=A156.Fts.ownerDepth_bounds i
  unfold root;constructor
  · constructor <;> dsimp only <;> first | decide | omega
  · exact (by decide : pad ≤ subBase)
  · exact l
  · exact (by decide : subBase%8=0)

theorem valid (d : Draw) (o : Nat) (b : i<heightOf isRing) : Writer.Space (plan d isRing o i) := by
  cases isRing
  · exact root_space d o b
  · exact ring_space d b

end ForestLayer

end A156.Sign

end

-- ShrincsGolfCandidate.SignerForestLayerSpace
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
namespace ForestLayer

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind level : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

theorem base (d : Draw) (isRing : Bool) (o i : Nat) :
    (plan d isRing o i).base=(if isRing then ringBase else subBase) ∧
    (plan d isRing o i).dest=pathAt (index isRing i) := by cases isRing <;> exact ⟨rfl,rfl⟩

theorem inside (b : i<heightOf isRing) : index isRing i<44 := by
  unfold heightOf at b
  unfold index;split_ifs at * <;> omega

theorem active (d : Draw) (o : Nat) (b : i<heightOf isRing) :
    let cfg:=plan d isRing o i
    (enabled isRing d o → cfg.target=desired d isRing i ∧ cfg.target<cfg.count) ∧
    (¬enabled isRing d o → cfg.count≤cfg.target) := by
  cases isRing
  · have h:=root_limits b
    simp only [enabled,Bool.false_eq_true,false_or,plan,if_false,root,desired]
    split
    · exact ⟨fun _=>⟨rfl,desired_root _ _⟩,by tauto⟩
    · exact ⟨by tauto,fun _=>by omega⟩
  · exact ⟨fun _=>⟨rfl,desired_ring _ _⟩,fun ne=>False.elim (ne (.inl rfl))⟩

theorem mixed (d : Draw) (o : Nat) (b : i<heightOf isRing) :
    Writer.Space (mix (plan d isRing o i) isRing i) := by
  have a:=valid d o b
  have y:=jump isRing b
  refine ⟨⟨?_,?_,a.layer,a.depth,?_,y.2,a.low,a.high,a.aligned⟩,a.front,a.apart,a.base⟩
  · cases isRing <;> first | exact (by decide : 5<16) | exact (by decide : 7<16)
  · cases isRing <;> first | exact (by decide : 5≠2) | exact (by decide : 7≠2)
  · cases isRing
    · change 0<2^(i+1)/2 ∧ 2^(i+1)/2≤2053
      have p:=root_limits b
      rw [pow_succ] at p ⊢
      omega
    · exact (show 0<2053 ∧ 2053≤2053 by decide)

theorem links (d : Draw) (o : Nat) (b : i<heightOf isRing)
    (l : xs.length=(plan d isRing o i).count) :
    Links (mix (plan d isRing o i) isRing i) isRing xs := by
  refine ⟨l.trans_le (valid d o b).size.2,?_⟩
  intro j h
  cases isRing
  · change j<2^(i+1)/2 at h
    change xs.length=2^(i+1) at l
    change 2*j<xs.length ∧ 2*j+1<xs.length
    omega
  · change j<2053 at h
    change xs.length=2053 at l
    rw [l]
    exact ⟨h,Nat.mod_lt _ (by decide)⟩

theorem next_count (d : Draw) (o i : Nat) (r : Bool) :
    (mix (plan d r o (i+1)) r (i+1)).count=(plan d r o i).count := by
  cases r
  · change 2^(i+1+1)/2=2^(i+1);rw [pow_succ _ (i+1)];omega
  · rfl

theorem offset (i j : Nat) (b : j < 2053) :
    Grove.lhs true j=child i j 0 ∧ Grove.rhs true (direction true i) j=child i j 1 := by
  simp only [Grove.lhs,Grove.rhs,child,direction,if_true,Nat.zero_mul,Nat.one_mul,
    Nat.add_zero,Nat.mod_eq_of_lt b,delta,true_and]
  omega

end ForestLayer

end A156.Sign

end

-- ShrincsGolfCandidate.SignerForestLayerReference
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
namespace ForestLayer

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind level : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

theorem series_equal {α : Type} (f g : Nat → Job α) (n i : Nat)
    (e : ∀ j, j < i+n → f j=g j) : series f n i=series g n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [series,series,e i (by omega),ih (i+1) (fun j b=>e _ (by omega))]

theorem many_equal {α : Type} (f g : Nat → CoreJob α) (n i : Nat)
    (e : ∀ j, j < i+n → f j=g j) : many f n i=many g n i := by
  have q:=series_equal (fun j=>(f j).run) (fun j=>(g j).run) n i
    (fun j b=>congrArg CoreJob.run (e j b))
  unfold A156.Frozen.many
  congr

def merge (cfg : Plan) (isRing : Bool) (i : Nat) (xs : List Node) :=
  if isRing=false ∧ i=0 then (pure xs : CoreJob (List Node)) else pairs (mix cfg isRing i) isRing xs

def layer (cfg : Plan) (isRing : Bool) (i : Nat) (xs : List Node) : CoreJob (Nodes × Hist) := do
  let paths ← histories cfg xs
  let ys ← merge cfg isRing i (paths.map History.finish)
  pure (ys,paths)

attribute [local irreducible] A156.Frozen.many walk A156.Frozen.hash

theorem ring_merge (d : Draw) (i : Nat) (ys : List Node) :
    merge (ring d i) true i ys=
      many (fun j=>A156.Frozen.hash 121 7 0 (bg (positionWord d.pos) i 0) j 0 0
        [ys.getD (child i j 0) 0,ys.getD (child i j 1) 0]) 2053 0 := by
  rw [merge,if_neg (by simp),Grove.pairs]
  refine many_equal _ _ 2053 0 ?_
  intro j hj
  have q:=offset i j hj
  simp only [Grove.pairOp,mix,ring,q.1,q.2]

theorem sub_merge (d : Draw) (o i : Nat) (ys : List Node) :
    merge (root d o i) false i ys =
      (if i=0 then (pure ys : CoreJob Nodes) else many (fun j =>
        A156.Frozen.hash 121 5 i (bg (positionWord d.pos) 0 o) j 0 0
          [ys.getD (2*j) 0,ys.getD (2*j+1) 0]) (2^i) 0) := by
  simp only [merge,true_and,Grove.pairs,mix,root,Bool.false_eq_true,if_false]
  rw [show 2^(i+1)/2=2^i by rw [pow_succ];omega]
  rfl

theorem ring_match (d : Draw) (o i : Nat) (xs : List Node) :
    ringLevel (positionWord d.pos) i xs=layer (plan d true o i) true i xs := by
  simp only [ringLevel,layer,plan,if_true,ring_merge];rfl

theorem sub_match (d : Draw) (o i : Nat) (xs : List Node) :
    subLevel (positionWord d.pos) o i xs=layer (plan d false o i) false i xs := by
  simp only [subLevel,layer,plan,Bool.false_eq_true,if_false,sub_merge];rfl

end ForestLayer

end A156.Sign

end

-- ShrincsGolfCandidate.SignerForestLayerSwitch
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
namespace ForestLayer

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind level : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

structure Meta (s : MachineState) (d : Draw) (isRing : Bool) (i : Nat) : Prop where
  choice : rd s (metaAt (index isRing i))=w (desired d isRing i)
  shift : rd s (metaAt (index isRing i)+8)=w (direction isRing i)

theorem meta_lim (b : i<45) :
    metaBase ≤ metaAt i ∧ metaAt i+16 ≤ metaEnd ∧ metaAt i%8=0 := by
  unfold metaEnd metaAt metaBase;omega

theorem Meta.copy (a : Meta s draw isRing i) (b : i<heightOf isRing)
    (m : Archive.Same s t metaBase metaEnd) : Meta t draw isRing i := by
  have g:=meta_lim (Nat.lt_succ_of_lt (inside b))
  exact ⟨(m _ (by omega) (by omega)).trans a.choice,(m _ (by omega) (by omega)).trans a.shift⟩

theorem meta_addr (b : i<45) :
    w 245760+(w (pathAt i) >>> (3:Nat))=w (metaAt i) := by
  have v : pathAt i < 2^64:=by unfold pathAt pathBase;omega
  have r : w (pathAt i) >>> (3:Nat) = w (pathAt i/8):=by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,w_nat v,w_nat (by omega)]
  rw [r,w_add];congr 1;unfold metaAt metaBase pathAt pathBase;omega

def switchToPair := many [li .x3 245760,shr .x4 .x30 3,binary .ADD .x3 .x3 .x4,
  fetch .x29 .x3 8,li .x26 0,immediate .ADDI .x28 .x28 256]

theorem switch_ok (p : s.getReg .x30=w (pathAt idx)) (b : idx<45) : switchToPair.ok s := by
  change True ∧ True ∧ True ∧ 
    accessValid ((w 245760 + (s.getReg .x30 >>> (3:Nat))) + w 8) 8 = true ∧ True ∧ True ∧ True
  simp only [p,meta_addr b,w_add,true_and,and_true]
  have z:=meta_lim b
  have e : metaEnd ≤ 2^24:=by decide
  exact access (by omega) (by omega)

theorem switch_keep (s : MachineState) : Clobber s (switchToPair.next s) 3 29 := by
  intro r e;cases r <;> first | exact absurd e (by decide) | rfl

def trim (isRing : Bool) := shr .x27 .x27 (if isRing then 0 else 1)
def switchCode (isRing : Bool) := switchToPair.reserve 8 ++ (trim isRing).reserve 3

theorem trim_count (p : s.getReg .x27=w cfg.count) (a : Valid cfg) (r : Bool) :
    ((trim r).next s).getReg .x27=w (if r then cfg.count else cfg.count/2) := by
  cases r
  · have b:=a.size
    change s.getReg .x27 >>> (1:Nat)=w (cfg.count/2)
    rw [p,Upper.half_nat (by omega)]
  · change s.getReg .x27 >>> (0:Nat)=w cfg.count
    rw [p];simp

theorem switch_point (p : Fixed s cfg) (a : Valid cfg)
    (d : cfg.dest=pathAt (index isRing i)) (q : Meta s draw isRing i) (b : i<heightOf isRing) :
    Point ((trim isRing).next (switchToPair.next s)) (mix cfg isRing i) 0 := by
  have f:=p.dest.trans (congrArg w d)
  have g:=Nat.lt_succ_of_lt (inside b)
  have j : cfg.hd+256=(mix cfg isRing i).hd:=by
    simp only [mix,Bough.Plan.hd,baseTag];omega
  have r : (switchToPair.next s).getReg .x29=
      s.getMem ((w 245760+(s.getReg .x30 >>> (3:Nat)))+w 8):=rfl
  have h : (switchToPair.next s).getReg .x28=s.getReg .x28+w 256:=rfl
  rw [f,meta_addr g,w_add,as_rd,q.shift] at r
  rw [p.header,w_add,j] at h
  exact ⟨⟨p.base,p.cap,p.tree,trim_count (s:=switchToPair.next s) p.limit a isRing,
    h,r,p.dest⟩,rfl⟩

end ForestLayer

end A156.Sign

end

-- ShrincsGolfCandidate.SignerForestLayerFrame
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
namespace ForestLayer

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind level : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

def baseAt (isRing : Bool) := if isRing then ringBase else subBase
def afterAt (isRing : Bool) (i : Nat) :=
  if isRing=false ∧ i=0 then baseAt isRing+span else baseAt isRing

def inputCount (isRing : Bool) (i : Nat) := if isRing then 2053 else 2^(i+1)
def outCount (isRing : Bool) (i : Nat) :=
  if isRing then 2053 else if i=0 then 2 else 2^i

theorem count_in (d : Draw) (isRing : Bool) (o i : Nat) :
    (plan d isRing o i).count=inputCount isRing i:=by cases isRing <;> rfl

theorem bound_count (b : i<heightOf isRing) : inputCount isRing i ≤ 2053 := by
  cases isRing
  · exact (root_limits b).2.trans (by decide)
  · exact le_rfl

theorem count_out (d : Draw) (o : Nat) (b : ¬(isRing=false ∧ i=0)) :
    (mix (plan d isRing o i) isRing i).count=outCount isRing i:=by
  cases isRing
  · change 2^(i+1)/2=(if i=0 then 2 else 2^i)
    rw [if_neg (fun e=>b ⟨rfl,e⟩),pow_succ];omega
  · rfl

structure Frame (s t : MachineState) (d : Draw) (r : Bool) (o a b : Nat) : Prop where
  reg : Clobber s t 3 30
  mem : Patch s t scratch (baseAt r+2*span) (pathAt (index r a)) (pathAt (index r b))
  gap : Archive.Same s t pad (baseAt r)
  miss : ¬enabled r d o → Effect s t scratch (baseAt r+2*span)

theorem Frame.refl : Frame s s draw isRing o a b :=
  ⟨.refl,.refl,fun _ _ _=>rfl,fun _=>Effect.refl⟩

theorem Frame.trans (e : Frame s t draw isRing o a b) (f : Frame t u draw isRing o a b) :
    Frame s u draw isRing o a b :=
  ⟨e.reg.trans f.reg,e.mem.trans f.mem,fun i l k=>(f.gap i l k).trans (e.gap i l k),
    fun h=>(e.miss h).trans (f.miss h)⟩

theorem Frame.before (e : Frame s t draw isRing o a b) (p : j < scratch) :
    rd t j=rd s j := by
  have m : scratch ≤ pathBase:=by decide
  exact e.mem.low (p.trans (by decide)) (.inl p) (.inl (by unfold pathAt;omega))

theorem Frame.side (e : Frame s t draw isRing o a b)
    (p : pathBase ≤ j) (lim : j<pathEnd)
    (outside : j<pathAt (index isRing a) ∨ pathAt (index isRing b) ≤ j) :
    rd t j=rd s j := by
  have m : baseAt isRing+2*span ≤ pathBase:=by cases isRing <;> decide
  exact e.mem.low (lim.trans (by decide)) (.inr (m.trans p)) outside

theorem gap_closed (i : Nat) (r : Bool) : pathAt (index r i)+512=pathAt (index r (i+1)) := by
  unfold index pathAt;split <;> omega

theorem Frame.traced (e : Traced s t (plan draw isRing o i) hs) (b : i<heightOf isRing) :
    Frame s t draw isRing o i (i+1) := by
  have g:=valid draw o b
  have w:=g.size.2
  have z:=e.mem.shrink g w
  have u:=e.mem.gap g
  have h := (base draw isRing o i).1
  change _ = baseAt isRing at h
  rw [h,(base draw isRing o i).2,gap_closed] at z
  rw [h] at u
  refine ⟨e.reg.wider le_rfl (by decide),z,u,fun ne=>?_⟩
  have m:=e.mem.miss g w ((active draw o b).2 ne)
  rwa [h] at m

theorem Frame.paired (e : Paired s t (mix (plan draw isRing o i) isRing i) xs)
    (b : i<heightOf isRing) : Frame s t draw isRing o i (i+1) ∧
      Archive.Same s t pathBase pathEnd := by
  have g:=mixed draw o b
  have w:=g.size.2
  have u:=e.mem.gap g
  have z:=e.mem.miss g w (w.trans (jump isRing b).1)
  have h : (mix (plan draw isRing o i) isRing i).base=baseAt isRing:=
    (base draw isRing o i).1
  rw [h] at u z
  refine ⟨⟨e.reg.wider le_rfl (by decide),Patch.left z,u,fun _=>z⟩,?_⟩
  intro j p k
  have m : baseAt isRing+2*span ≤ pathBase:=by cases isRing <;> decide
  exact z.after (m.trans p) (k.trans (by decide))

end ForestLayer

end A156.Sign

end

-- ShrincsGolfCandidate.SignerForestLayerMerge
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
namespace ForestLayer

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind level : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

def turn (isRing : Bool) (s : MachineState) := (trim isRing).next (switchToPair.next s)

theorem turn_run (h : Hash) (p : Fixed s (plan draw isRing o i))
    (q : Meta s draw isRing i) (b : i<heightOf isRing) :
    let t:=turn isRing s
    Exec h (switchCode isRing) s t 11 0 0 ∧
      Point t (mix (plan draw isRing o i) isRing i) 0 ∧ Frame s t draw isRing o i (i+1) ∧
      (∀ j,rd t j=rd s j) := by
  have eq:=(base draw isRing o i).2
  have u:=switch_ok (p.dest.trans (congrArg w eq)) (Nat.lt_succ_of_lt (inside b))
  have z:=switch_point p (valid draw o b).toValid eq q b
  have a : Exec h ((trim isRing).reserve 3) (switchToPair.next s) (turn isRing s) 3 0 0:=
    Pack.exec h trivial (by decide) (show 1+2≤3 by decide)
  have r:=(Pack.exec h u (show 8≤2048 by decide) (by decide)).post a
  refine ⟨r,z,⟨?_,fun _ _ _ _ _ _=>rfl,fun _ _ _=>rfl,fun _ _ _ _ _ _=>rfl⟩,fun _=>rfl⟩
  apply (switch_keep s).wider le_rfl (by decide : 29 ≤ 30) |>.trans
  intro v f;cases v <;> first | exact absurd f (by decide) | rfl

def mergeCode (isRing : Bool) (i : Nat) :=
  if isRing=false ∧ i=0 then [] else switchCode isRing ++ Grove.assemble isRing

structure Ends (s t : MachineState) (d : Draw) (r : Bool) (o i : Nat) (xs : List Node) : Prop where
  frame : Frame s t d r o i (i+1)
  saved : Archive.Same s t pathBase pathEnd
  len : xs.length=outCount r i
  data : Tape t (afterAt r i) xs
  cursor : r=true → t.getReg .x30=w (pathAt (index r i))

theorem no_pair (d : Draw) (o : Nat)
    (len : xs.length=(plan d false o 0).count)
    (data : Tape s ((plan d false o 0).base+span) xs) :
    Ends s s d false o 0 xs :=
  ⟨Frame.refl,fun _ _ _=>rfl,len,data,fun bad=>absurd bad (by decide)⟩

theorem merge_run (h : Hash) (p : Fixed s (plan draw isRing o i)) (q : Meta s draw isRing i)
    (b : i<heightOf isRing) (len : xs.length=(plan draw isRing o i).count)
    (data : Tape s ((plan draw isRing o i).base+span) xs) :
    Realizes h (mergeCode isRing i) s (11+38*outCount isRing i)
      (play h (merge (plan draw isRing o i) isRing i xs).run) (Ends s · draw isRing o i ·) := by
  by_cases e : isRing=false ∧ i=0
  · obtain ⟨rfl,rfl⟩:=e
    simp only [mergeCode,merge,true_and,if_true,play_pure]
    exact ⟨s,Covers.nop (Exec.nil.relax (Nat.zero_le _)),no_pair draw o len data⟩
  rw [merge,if_neg e,mergeCode,if_neg e]
  obtain ⟨r,g,f,eq⟩:=turn_run h p q b
  have v := data.copy (t:=turn isRing s) (fun _ _ _=>eq _)
  obtain ⟨u,k,z⟩:=Grove.pairs_run h (mixed draw o b) g v (links draw o b len)
  obtain ⟨w,x⟩:=Frame.paired z b
  have y : (mix (plan draw isRing o i) isRing i).base=baseAt isRing:=(base draw isRing o i).1
  have c:=z.data
  rw [y] at c
  have t:=Covers.pre r k
  rw [count_out draw o e] at t
  refine ⟨u,t,f.trans w,fun j l u=>(x _ l u).trans (eq _),z.len.trans (count_out draw o e),?_,
    fun _=>z.point.dest.trans (congrArg A156.Sign.w (base draw isRing o i).2)⟩
  rwa [afterAt,if_neg e]

end ForestLayer

end A156.Sign

end

-- ShrincsGolfCandidate.SignerForestLayerAll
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
namespace ForestLayer

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind level : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

def logAt (d : Draw) (r : Bool) (i : Nat) (xs : Hist) (s : MachineState) :=
  Bough.Trace s (pathAt (index r i)) (if r then 8 else A156.Fts.ownerDepth i)
    (xs.getD (desired d r i) default)

theorem logAt.copy (p : logAt draw isRing i hs s)
    (m : Archive.Same s t (pathAt (index isRing i)) (pathAt (index isRing (i+1)))) :
    logAt draw isRing i hs t := by
  apply Bough.Trace.copy p
  intro x l u
  rw [← gap_closed] at m
  have hd:=A156.Fts.ownerDepth_bounds i
  exact m _ l (by split at u <;> omega)

theorem logAt.held (p : logAt draw isRing i hs s) (b : i<heightOf isRing)
    (m : Archive.Same s t pathBase pathEnd) : logAt draw isRing i hs t := by
  apply p.copy
  intro x l u
  have e:=(path_bounds (Nat.lt_succ_of_lt (inside b))).2.1
  rw [← gap_closed] at u
  exact m _ (by unfold pathAt at l;omega) (u.trans_le e)

theorem recorded (a : Traced s t (plan draw isRing o i) hs) (b : i<heightOf isRing)
    (z : enabled isRing draw o) : logAt draw isRing i hs t := by
  have e:=(active draw o b).1 z
  have f:=a.selected e.2
  have v : (plan draw isRing o i).cap=(if isRing then 8 else A156.Fts.ownerDepth i) := by
    cases isRing <;> rfl
  unfold capture at f
  rw [(base draw isRing o i).2,v,e.1] at f
  exact f

structure Complete (s t : MachineState) (d : Draw) (r : Bool) (o i : Nat)
    (xs : Nodes × Hist) : Prop where
  frame : Frame s t d r o i (i+1)
  len : xs.1.length=outCount r i
  data : Tape t (afterAt r i) xs.1
  saved : enabled r d o → logAt d r i xs.2 t
  cursor : r=true → t.getReg .x30=w (pathAt (index r i))

def code (isRing : Bool) (i : Nat) := Grove.walks ++ mergeCode isRing i
def price (isRing : Bool) (i : Nat) := 42*inputCount isRing i+(11+38*outCount isRing i)

theorem run (h : Hash) (p : Point s (plan draw isRing o i) 0) (q : Meta s draw isRing i)
    (b : i<heightOf isRing) (len : xs.length=inputCount isRing i)
    (d : Tape s (baseAt isRing) xs) :
    Realizes h (code isRing i) s (price isRing i)
      (play h (layer (plan draw isRing o i) isRing i xs).run)
      (Complete s · draw isRing o i ·) := by
  have a:=valid draw o b
  have e : (plan draw isRing o i).base=baseAt isRing:=(base draw isRing o i).1
  rw [← e] at d
  rw [← count_in draw isRing o i] at len
  obtain ⟨t,r,f⟩:=Grove.walks_run h a p d len
  have u:=Frame.traced f b
  have m:=q.copy b (t:=t) (fun _ _ v=>u.before (v.trans_le sizes.2.2.2.1))
  obtain ⟨y,g,c⟩:=merge_run h f.point.toFixed m b (by rw [List.length_map,f.len]) f.ends
  have x:=r.seq g
  rw [count_in] at x
  simp only [code,price,layer,bind_plays,play_pure,List.append_nil,Realizes]
  exact ⟨y,x,u.trans c.frame,c.len,c.data,(fun z=>(recorded f b z).held b c.saved),c.cursor⟩

theorem decode : ∀ r, ∀ i : Fin 38, Emit.valid (code r i.val)=true ∧
    (code r i.val).length<520 := by
  intro r i
  have a:=Grove.visit_ok
  have b:=Grove.combine_ok r
  have f : ∀ r, Emit.valid (switchCode r)=true ∧ (switchCode r).length<24:=by decide +kernel
  unfold code mergeCode
  split <;> simp only [List.append_nil,Emit.valid_append,List.length_append,a.1,b.1,
    (f r).1,Bool.and_true,true_and] <;> have :=(f r).2 <;> omega

end ForestLayer

end A156.Sign

end

-- ShrincsGolfCandidate.SignerCascadeBoard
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

def params := 335872
def paramsEnd := params+128

structure Board (s : MachineState) (d : Draw) : Prop where
  pos : rd s params=w (positionWord d.pos)
  owner : rd s (params+16)=w d.owner.val
  count : rd s (params+24)=w (owners d.pos)
  site : rd s (params+32)=w (A156.Frozen.site d 38)
  metaRows : ∀ r i, i < heightOf r → Meta s d r i

structure Source (s : MachineState) (d : Draw) (r : Bool) (o : Nat) : Prop extends Board s d where
  next : r=false → rd s (params+8)=w o
  bound : r=false → o<64

theorem spaces : metaEnd ≤ params ∧ paramsEnd≤pool ∧ paramsEnd ≤ scratch ∧
    paramsEnd≤2^24 ∧ params%8=0 := by decide

theorem Board.copy (a : Board s draw) (q : Archive.Same s t metaBase params)
    (e : ∀ j, params ≤ j → j<paramsEnd → j≠params+8 → rd t j=rd s j) : Board t draw := by
  have k : params+128=paramsEnd:=rfl
  have lim:=spaces.1
  exact ⟨(e _ le_rfl (by omega) (by omega)).trans a.pos,
    (e _ (by omega) (by omega) (by omega)).trans a.owner,
    (e _ (by omega) (by omega) (by omega)).trans a.count,
    (e _ (by omega) (by omega) (by omega)).trans a.site,
    fun r i b=>(a.metaRows r i b).copy b (fun _ l u=>q _ l (u.trans_le lim))⟩

theorem Source.copy (a : Source s draw isRing o) (e : Archive.Same s t metaBase paramsEnd) :
    Source t draw isRing o := by
  have k : params+128=paramsEnd:=rfl
  have b : metaBase ≤ params:=by decide
  exact ⟨a.toBoard.copy (fun _ l u=>e _ l (by omega)) (fun _ l u _=>e _ (by omega) u),
    fun p=>(e _ (by omega) (by omega)).trans (a.next p),a.bound⟩

def literal (dst : Reg) (n : Nat) (hd : dst ≠ .x31 := by decide)
    (hn : dst ≠ .x0 := by decide) : Pack where
  code := (chunks dst hd 1 (n%2^22)).code
  cost := 3
  ok := fun _=>True
  next := fun s=>s.setReg dst (w (n%2^22))
  run := by
    intro h s _ q
    have a := (chunks dst hd 1 (n%2^22)).run h s (chunks_ok dst hd s 1 _) q
    rw [chunks_cost,chunks_next dst hd hn s 1 (n%2^22) (Nat.mod_lt n (by decide : 0<2^22))] at a
    exact a

/-- The owner walk is one step shorter at every level but the last: the FTS
owner depth is ten for `i = 0..4` and eleven at `i = 5`, where the signer
previously used a flat eleven. -/
def depth (r : Bool) (i : Nat) := if r then 8 else A156.Fts.ownerDepth i
def baseHeader (r : Bool) (i : Nat) := if r then baseTag 6 0 0 0 else baseTag 4 i 0 0

theorem ranges (b : i<heightOf isRing) :
    baseAt isRing < 2^22 ∧ depth isRing i < 2^22 ∧ inputCount isRing i < 2^22 ∧
    baseHeader isRing i < 2^22 ∧ pathAt (index isRing i) < 2^22 ∧
    metaAt (index isRing i) < 2^22 ∧ i<2^22 := by
  have j:=ForestLayer.inside b
  have e:=ForestLayer.bound_count b
  -- `depth` is no longer a literal off the ring, so the bound comes from the
  -- owner depth's upper bound rather than from `decide`.
  have k : baseAt isRing<2^22 ∧ depth isRing i<2^22 := by
    refine ⟨by cases isRing <;> decide,?_⟩
    have hd:=(A156.Fts.ownerDepth_bounds i).2
    unfold depth; cases isRing <;> simp_all <;> omega
  have x : pathAt (index isRing i)<2^22 := by unfold pathAt pathBase;omega
  have y : metaAt (index isRing i)<2^22 := by unfold metaAt metaBase;omega
  have z : i<38 := b.trans_le (by cases isRing <;> decide)
  refine ⟨k.1,k.2,by omega,?_,x,y,by omega⟩
  unfold baseHeader baseTag;split <;> omega

end Cascade

end A156.Sign

end

