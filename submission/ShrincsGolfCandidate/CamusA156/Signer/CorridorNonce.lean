-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Signer.PassageCoordinates
import ShrincsGolfCandidate.CamusText.MathBlocks

-- ShrincsGolfCandidate.SignerPassageRange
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
open Alphabet (place output)
open Archive (Same)
namespace Passage

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

variable {z : Answer} {a₀ a₁ a₂ a₃ route owner raw : Nat}


variable {fr : Forest} {side tab ix entryPtr val width : Nat} {values : List Nat}


variable {nodes : List Node} {pk : Pick} {book rest : List Nat} {level : Layer}
  {sk : SecretKey} {msg : A156.Paid.Message} {tar : A156.Sampling.Target} {dead : A156.Flow.Dead}
  {salt : Salt} {mat : Material} {bs : Basis} {pre : Pre} {rs : List Row} {row : Row}

/-- Each successive owner tree occupies 24 times (twice the number of owners minus one) bytes. -/
def headWord (v : Word) := w 12064+v*w 48-((v >>> (5:Nat))*w 24)
def endWordOf (v : Word) := headWord v+v*w 48-w 24

theorem owner_offsets (p : Position) :
    headWord (w (owners p))=w (startAt (Entry.variant p 0)) ∧
    endWordOf (w (owners p))=w (endAt (Entry.variant p 0)) := by
  rcases Entry.allowed p with e|e|e <;>
    simp only [← ownerCount,e,Entry.variant,if_true] <;> decide +kernel

def ranges := many [li .x3 48,li .x4 24,literal .x5 12064,
  binary .MUL .x6 .x8 .x3,shr .x7 .x8 5,binary .MUL .x9 .x7 .x4,
  binary .ADD .x10 .x5 .x6,binary .SUB .x11 .x10 .x9,binary .ADD .x12 .x11 .x6,
  binary .SUB .x13 .x12 .x4,binary .ADD .x27 .x2 .x11,binary .ADD .x29 .x2 .x13]

def staticVariant (l : Layer) : Variant :=
  if l=1 then .layer0 else if l=2 then .layer1 else .layer2

def fixedRange (v : Variant) := many [literal .x3 (startAt v),literal .x4 (endAt v),
  binary .ADD .x27 .x2 .x3,binary .ADD .x29 .x2 .x4]

def choose (l : Layer) := if l=0 then ranges else fixedRange (staticVariant l)

theorem range_run (h : Hash) (s : MachineState) (l : Layer) :
    Exec h ((choose l).reserve 22) s ((choose l).next s) 22 0 0 := by
  unfold choose;split
  · exact Pack.exec h ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,
      trivial,trivial,trivial,trivial⟩ (by decide) (by decide)
  · exact Pack.exec h ⟨trivial,trivial,trivial,trivial,trivial⟩ (by decide) (show 10≤22 by decide)

theorem offsets (p : Profile s p₀ level) (a : s.getReg .x2=w addr) :
    let t:=(choose level).next s
    t.getReg .x27=w (addr+startAt (Entry.variant p₀ level)) ∧
    t.getReg .x29=w (addr+endAt (Entry.variant p₀ level)) := by
  dsimp only
  by_cases k : level=0
  · subst level
    have e : (ranges.next s).getReg .x27=s.getReg .x2+headWord (s.getReg .x8) ∧
        (ranges.next s).getReg .x29=s.getReg .x2+endWordOf (s.getReg .x8):=⟨rfl,rfl⟩
    rw [a,p.count,(owner_offsets p₀).1,(owner_offsets p₀).2,w_add,w_add] at e
    exact e
  · have e : ((fixedRange (staticVariant level)).next s).getReg .x27 =
        s.getReg .x2+w (startAt (staticVariant level)%2^22) := rfl
    have f : ((fixedRange (staticVariant level)).next s).getReg .x29=
        s.getReg .x2+w (endAt (staticVariant level)%2^22) := rfl
    have v : Entry.variant p₀ level=staticVariant level:=by rw [Entry.variant,if_neg k];rfl
    have y:=limits (staticVariant level) level
    rw [choose,if_neg k,v,e,f,Nat.mod_eq_of_lt y.1,Nat.mod_eq_of_lt y.2.1,a,w_add,w_add]
    exact ⟨rfl,rfl⟩

theorem range_keep (p : Profile s p₀ level) :
    let t:=(choose level).next s
    Profile t p₀ level ∧ t.getReg .x2=s.getReg .x2 ∧ ∀ i, rd t i=rd s i:=by
  unfold choose;split <;> exact ⟨⟨p.leaf,p.tree,p.id,p.bias,p.count⟩,rfl,fun _=>rfl⟩

end Passage

end A156.Sign

end

-- ShrincsGolfCandidate.SignerPassageAim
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
open Alphabet (place output)
open Archive (Same)
namespace Passage

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

variable {z : Answer} {a₀ a₁ a₂ a₃ route owner raw : Nat}


variable {fr : Forest} {side tab ix entryPtr val width : Nat} {values : List Nat}


variable {nodes : List Node} {pk : Pick} {book rest : List Nat} {level : Layer}
  {sk : SecretKey} {msg : A156.Paid.Message} {tar : A156.Sampling.Target} {dead : A156.Flow.Dead}
  {salt : Salt} {mat : Material} {bs : Basis} {pre : Pre} {rs : List Row} {row : Row}

def goalAt (p : Position) (l : Layer) :=
  if l=3 then slot 3 (p.f3.val^^^1) else Orchard.nodeAt l

theorem top_goal (a : Setup.Leaves 3 s nodes) (p : Position) (pk : Pick) :
    Cell s (goalAt p 3) ((projectTop nodes pk).first p.f3) := by
  change Cell s (goalAt p 3) (neighbor 3 (leafAt p 3) nodes)
  have z : atLeaf 3 (shorten 3 (leafAt p 3)) (leafIndex 3 (leafAt p 3) ^^^ 1) =
      (leafAt p 3 ^^^ 1):=HT.neighbor_index p 3
  rw [neighbor,z]
  exact a _ (HT.xor_lt 3 _ (HT.lf_lt p 3))

theorem node_range (l : Layer) :
    327680≤Orchard.cache l ∧ Orchard.nodeAt l+24 ≤ metaBase ∧ Orchard.nodeAt l<2^22 := by
  revert l;decide +kernel

def locateTop := many [li .x3 851968,immediate .XORI .x4 .x17 1,shl .x5 .x4 5,
  binary .ADD .x24 .x3 .x5]

def targetReg (l : Layer) :=
  if l=3 then locateTop else literal .x24 (Orchard.nodeAt l)

def pointAt (l : Layer) :=
  many [targetReg l,literal .x3 (constantsAt l),binary .ADD .x25 .x2 .x3,li .x1 983040]

theorem point_run (h : Hash) (s : MachineState) (l : Layer) :
    Exec h ((pointAt l).reserve 11) s ((pointAt l).next s) 11 0 0 := by
  have e : (pointAt l).ok s:=by
    unfold pointAt targetReg;split
    · exact ⟨⟨trivial,trivial,trivial,trivial,trivial⟩,trivial,trivial,trivial,trivial⟩
    · exact ⟨trivial,trivial,trivial,trivial,trivial⟩
  apply Pack.exec h e (by decide)
  unfold pointAt targetReg;split
  · exact (show 11≤11 by decide)
  · exact (show 10≤11 by decide)

theorem target_reg (a : Profile s p₀ level) :
    ((pointAt level).next s).getReg .x24=w (goalAt p₀ level) := by
  by_cases k : level=3
  · subst level
    change w (rowBase 3)+((s.getReg .x17 ^^^ w 1) <<< (5:Nat))=w (slot 3 (p₀.f3.val^^^1))
    rw [a.leaf,Orchard.xor_word,w_shl,w_add,Nat.mul_comm _ (2^5)];rfl
  · simp only [pointAt,targetReg,goalAt,if_neg k]
    change w (Orchard.nodeAt level%2^22)=_
    rw [Nat.mod_eq_of_lt (node_range _).2.2]

theorem point_regs (p : Profile s p₀ level) (a : s.getReg .x2=w addr) :
    let t:=(pointAt level).next s
    t.getReg .x1=w Heap.start ∧ t.getReg .x25=w (addr+constantsAt level) ∧ Profile t p₀ level ∧
      t.getReg .x27=s.getReg .x27 ∧ t.getReg .x29=s.getReg .x29 ∧
      t.getReg .x2=s.getReg .x2 ∧ ∀ i, rd t i=rd s i := by
  have e : s.getReg .x2+w (constantsAt level%2^22)=w (addr+constantsAt level):=by
    rw [a,Nat.mod_eq_of_lt (limits .top level).2.2,w_add]
  unfold pointAt targetReg;split <;>
    exact ⟨rfl,e,⟨p.leaf,p.tree,p.id,p.bias,p.count⟩,rfl,rfl,rfl,fun _=>rfl⟩

end Passage

end A156.Sign

end

-- ShrincsGolfCandidate.SignerPassageArgs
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
open Alphabet (place output)
open Archive (Same)
namespace Passage

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

variable {z : Answer} {a₀ a₁ a₂ a₃ route owner raw : Nat}


variable {fr : Forest} {side tab ix entryPtr val width : Nat} {values : List Nat}


variable {nodes : List Node} {pk : Pick} {book rest : List Nat} {level : Layer}
  {sk : SecretKey} {msg : A156.Paid.Message} {tar : A156.Sampling.Target} {dead : A156.Flow.Dead}
  {salt : Salt} {mat : Material} {bs : Basis} {pre : Pre} {rs : List Row} {row : Row}

def arguments (l : Layer) :=
  (coords l ++ (choose l).reserve 22) ++ (pointAt l).reserve 11

def argState (s : MachineState) (l : Layer) :=
  (pointAt l).next ((choose l).next (setup s l))

structure Arguments (s t : MachineState) (p : Position) (l : Layer) (addr : Nat) (nd : Node) : Prop where
  keep : t.getReg .x2=s.getReg .x2
  mem : ∀ i, rd t i=rd s i
  input : Entry.Input t p l nd (addr+constantsAt l) (goalAt p l)
  layout : Setup.Input (Entry.variant p l) t (addr+startAt (Entry.variant p l)) (Entry.bias p l)

theorem args_run (h : Hash) (a : LoadedAt s draw) (b : Orchard.Static s addr completeBook)
    (d : Cell s (goalAt draw.pos level) nd) :
    let t:=argState s level
    Exec h (arguments level) s t 60 0 0 ∧ Arguments s t draw.pos level addr nd := by
  obtain ⟨r,p,e,mem,_⟩:=coords_run h a level
  obtain ⟨y,z⟩:=offsets p (e.trans b.base)
  obtain ⟨q,f,mem'⟩:=range_keep p
  obtain ⟨x,v,p',m,n,g,mem''⟩:=point_regs q (f.trans (e.trans b.base))
  have same : ∀ i, rd (argState s level) i=rd s i:=
    fun i=>(mem'' i).trans ((mem' i).trans (mem i))
  have tables:=library_tables b
  have w₀:=tables.constants level
  have w₁:=tables.layouts (Entry.variant draw.pos level)
  rw [endAt,← Nat.add_assoc] at z
  exact ⟨(r.pre (range_run h _ _)).pre (point_run h _ _),g.trans (f.trans e),same,
    ⟨p'.leaf,p'.tree,p'.id,target_reg q,v,w₀.copy (fun i _ _=>same i),
      Ladder.cell_keep d (fun i _ _=>same i)⟩,
    ⟨x,w₁.copy (fun i _ _=>same i),m.trans y,p'.bias,n.trans z⟩⟩

theorem Arguments.extend (a : Arguments s t p₀ level addr nd) (b : Entry.Frame t u) :
    Entry.Frame s u :=
  ⟨b.frame,b.keep.trans a.keep,fun i hi k l=>(b.mem i hi k l).trans (a.mem i)⟩

def maximum (l : Layer) := if l=0 then Variant.owner6 else staticVariant l
def searchFee (l : Layer) := 60+((maximum l).book.allocation-999927)

theorem costs (p : Position) (l : Layer) :
    60+((Entry.variant p l).book.allocation-999927) ≤ searchFee l := by
  by_cases e : l=0
  · subst l
    have k:=(Entry.owner_shape p).2.2.2.2
    exact Nat.add_le_add_left (Nat.sub_le_sub_right k _) _
  · unfold searchFee maximum;rw [Entry.variant,if_neg e,if_neg e];exact le_rfl

theorem search_run (h : Hash) (a : LoadedAt s draw) (b : Orchard.Static s addr completeBook)
    (d : Cell s (goalAt draw.pos level) nd) (v : Entry.Leaves s draw.pos level bs) (x : Material) :
    Realizes h (arguments level ++ Entry.program) s (searchFee level)
      (Entry.searchRun h draw.pos level nd x bs) (Entry.Result h draw.pos level nd x bs s) := by
  obtain ⟨r,e⟩:=args_run h a b d
  obtain ⟨u,q,f,g⟩:=Entry.complete h e.input e.layout (v.copy (fun i _ _=>e.mem i)) x
  exact ⟨u,(Covers.pre r q).relax (costs _ _),e.extend f,g⟩

theorem decoded : ∀ l : Layer, Emit.valid (arguments l)=true ∧ (arguments l).length≤80:=by
  decide +kernel

end Passage

end A156.Sign

end

-- ShrincsGolfCandidate.SignerRevealDigits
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
open Alphabet (place output)
open Archive (Same)
open Passage (Stable completeBook goalAt)
open Canopy (depth)
namespace Reveal

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

variable {z : Answer} {a₀ a₁ a₂ a₃ route owner raw : Nat}


variable {fr : Forest} {side tab ix entryPtr val width : Nat} {values : List Nat}


variable {nodes : List Node} {pk : Pick} {book rest : List Nat} {level : Layer}
  {sk : SecretKey} {msg : A156.Paid.Message} {tar : A156.Sampling.Target} {dead : A156.Flow.Dead}
  {salt : Salt} {mat : Material} {bs : Basis} {pre : Pre} {rs : List Row} {row : Row}

variable {rankNo delta pos₁ offset₁ count : Nat} {co : Canopy.Data}

def buffer := 323584
def limitAt := buffer+176

structure Saved (s : MachineState) (l : Layer) (r : Nat) : Prop where
  bound : r < nRanks l
  data : ∀ i, i < lengthAt l → rd s (buffer+8*i)=w ((unrank l r).getD i 0)

theorem lengths (l : Layer) :
    0<lengthAt l ∧ lengthAt l≤22 ∧ 46≤HT.base l ∧ HT.base l+lengthAt l≤132:=
  by revert l;decide +kernel

theorem Saved.ok (a : Saved s level rankNo) :
    A156.Poly.OK (alphabet level) (lengthAt level) (sumAt level) (unrank level rankNo) :=
  A156.Poly.unrank_ok _ _ a.bound

theorem Saved.digit (a : Saved s level rankNo) (b : i < lengthAt level) :
    (unrank level rankNo).getD i 0 ≤ depth level := by
  have e : i < (unrank level rankNo).length:=by rw [a.ok.length];exact b
  rw [List.getD,List.getElem?_eq_getElem e,Option.getD_some]
  have f:=a.ok.bound _ (List.getElem_mem e)
  unfold depth;omega

theorem Saved.copy (a : Saved s level rankNo) (e : Same s t buffer limitAt) :
    Saved t level rankNo := by
  have k:=(lengths level).2.1
  exact ⟨a.bound,fun i h=>(e _ (by omega) (by unfold limitAt;omega)).trans (a.data i h)⟩

def pointRanks := many [li .x22 16544256,li .x23 323584,li .x24 22]

def saveDigits := pointRanks.reserve 6 ++ Shuttle.code

theorem save_run (h : Hash) (a : Walk.Stored s 0 (unrank level rankNo))
    (b : rankNo < nRanks level) :
    ∃ t, Exec h saveDigits s t 248 0 0 ∧ t.getReg .x2=s.getReg .x2 ∧
      Local s t buffer limitAt ∧ Saved t level rankNo := by
  have k : Exec h (pointRanks.reserve 6) s (pointRanks.next s) 6 0 0 :=
    Pack.exec h (by repeat' constructor) (by decide) (by decide)
  have y : Shuttle.Input (pointRanks.next s) (Walk.slot 0) buffer 22 :=
    ⟨rfl,rfl,rfl,by decide,by decide,by decide,by decide,by decide⟩
  obtain ⟨t,r,z⟩:=Shuttle.run h y (by decide)
  refine ⟨t,k.pre r,z.reg _ (by decide) (by decide),z.mem,b,?_⟩
  intro i hi
  have m:=hi.trans_le (lengths level).2.1
  have f:=a i (by rw [(A156.Poly.unrank_ok _ _ b).length];exact hi)
  rw [Nat.zero_add] at f
  rw [z.data i m]
  exact f

theorem rank_bound (l : Layer) (z : Answer) : Flow.rank l z < nRanks l :=
  Nat.mod_lt _ (wots_limits l).1

theorem save_ok : Emit.valid saveDigits=true ∧ saveDigits.length≤40:=by decide +kernel

end Reveal

end A156.Sign

end

-- ShrincsGolfCandidate.SignerRevealHistory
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
open Alphabet (place output)
open Archive (Same)
open Passage (Stable completeBook goalAt)
open Canopy (depth)
namespace Reveal

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

variable {z : Answer} {a₀ a₁ a₂ a₃ route owner raw : Nat}


variable {fr : Forest} {side tab ix entryPtr val width : Nat} {values : List Nat}


variable {nodes : List Node} {pk : Pick} {book rest : List Nat} {level : Layer}
  {sk : SecretKey} {msg : A156.Paid.Message} {tar : A156.Sampling.Target} {dead : A156.Flow.Dead}
  {salt : Salt} {mat : Material} {bs : Basis} {pre : Pre} {rs : List Row} {row : Row}

variable {rankNo delta pos₁ offset₁ count : Nat} {co : Canopy.Data}

def beginAtLayer (l : Layer) := Alphabet.place (HT.base l)
def dest (l : Layer) (i : Nat) := beginAtLayer l+32*i
def endAtLayer (l : Layer) := dest l (lengthAt l)

def sourcePtr (l : Layer) (r i : Nat) :=
  address (edge Orchard.keep i) (depth l-(unrank l r).getD i 0)

structure RowData (s : MachineState) (l : Layer) (row : Row) : Prop where
  size : row.chains.length=lengthAt l
  history : Histories s (⟨l,0,0,0,0,Orchard.keep⟩:Canopy.Data) 0 row.chains

theorem RowData.of_rows (a : Twin.Result s t level lf pre rs) :
    RowData t level (rs.getD lf default) := ⟨a.chosen.1,a.chosen.2⟩

theorem RowData.of_upper (a : Twin.Stored s t level tree lf v row) :
    RowData t level row := by
  refine ⟨a.len,?_⟩
  intro j hj
  exact ⟨(a.chains _ hj).size,(a.chains _ hj).tape⟩

theorem RowData.copy (a : RowData s level row) (m : Same s t Orchard.keep Orchard.stop) :
    RowData t level row:=by
  have b:=a.size
  have e:=(lengths level).2.1
  refine ⟨b,a.history.copy ?_⟩
  intro i l k
  change edge Orchard.keep 0 ≤ i at l
  change i < edge Orchard.keep (0+row.chains.length) at k
  apply m _ l
  unfold Orchard.stop edge at *
  omega

theorem len (l : Layer) (r : Nat) (row : Row) : (wotsChains l r row).length=lengthAt l:=by
  rw [wotsChains,List.length_map,List.length_range]

theorem RowData.get (a : RowData s level row) (r : Nat) (b : i < lengthAt level) :
    Cell s (sourcePtr level r i) ((wotsChains level r row).getD i 0) := by
  have e:=a.history i (by rw [a.size];exact b)
  rw [Nat.zero_add] at e
  rw [wotsChains,List.getD,List.getElem?_eq_getElem (by rw [List.length_map,List.length_range];exact b),Option.getD_some,
    List.getElem_map,List.getElem_range]
  exact e.opened _

theorem shape (l : Layer) (b : i < lengthAt l) :
    buffer+8*i < 2^22 ∧ (buffer+8*i)%8=0 ∧
    depth l<2^22 ∧ edge Orchard.keep i<2^22 ∧ dest l i<2^22 := by
  have x:=lengths l
  have z:=(Canopy.shape l true).2.2.2.1
  have k : Orchard.keep=405504:=rfl
  unfold edge dest beginAtLayer Alphabet.place output buffer;omega

theorem room (l : Layer) (r : Nat) (b : i < lengthAt l) :
    sourcePtr l r i+24≤2^24 ∧ sourcePtr l r i%8=0 ∧ dest l i+24 ≤ sourcePtr l r i ∧
    dest l i+24≤Heap.start ∧ dest l i%8=0 := by
  have x:=lengths l
  have z:=(Canopy.shape l true).2.2.2.1
  have k : Orchard.keep=405504:=rfl
  unfold sourcePtr address edge dest beginAtLayer Alphabet.place output Heap.start
  omega

theorem range (l : Layer) :
    Alphabet.place 46 ≤ beginAtLayer l ∧ endAtLayer l ≤ Alphabet.place 132 ∧
      beginAtLayer l < endAtLayer l:=by
  have x:=lengths l
  unfold endAtLayer dest beginAtLayer Alphabet.place;omega

end Reveal

end A156.Sign

end

-- ShrincsGolfCandidate.SignerRevealItem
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
open Alphabet (place output)
open Archive (Same)
open Passage (Stable completeBook goalAt)
open Canopy (depth)
namespace Reveal

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

variable {z : Answer} {a₀ a₁ a₂ a₃ route owner raw : Nat}


variable {fr : Forest} {side tab ix entryPtr val width : Nat} {values : List Nat}


variable {nodes : List Node} {pk : Pick} {book rest : List Nat} {level : Layer}
  {sk : SecretKey} {msg : A156.Paid.Message} {tar : A156.Sampling.Target} {dead : A156.Flow.Dead}
  {salt : Salt} {mat : Material} {bs : Basis} {pre : Pre} {rs : List Row} {row : Row}

variable {rankNo delta pos₁ offset₁ count : Nat} {co : Canopy.Data}

def pick (l : Layer) (i : Nat) := many [
  literal .x3 (buffer+8*i),fetch .x4 .x3 0,literal .x5 (depth l),
  binary .SUB .x6 .x5 .x4,shl .x7 .x6 5,literal .x8 (edge Orchard.keep i),
  binary .ADD .x22 .x8 .x7,literal .x23 (dest l i),li .x24 3]

theorem pick_run (h : Hash) (a : Saved s level rankNo) (b : i < lengthAt level) :
    let t:=(pick level i).next s
    Exec h ((pick level i).reserve 19) s t 19 0 0 ∧
      Shuttle.Input t (sourcePtr level rankNo i) (dest level i) 3 ∧
      t.getReg .x2=s.getReg .x2 ∧ ∀ j, rd t j=rd s j := by
  obtain ⟨p,q,r,k,u⟩:=shape level b
  obtain ⟨d,e,f,g,y⟩:=room level rankNo b
  have lim : Heap.start≤2^24:=by decide
  have ok : (pick level i).ok s:=by
    change True ∧ accessValid (w ((buffer+8*i)%2^22)+w 0) 8=true ∧
      True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True
    simp only [Nat.mod_eq_of_lt p,w_add,Nat.add_zero,and_true,true_and]
    exact access (by omega) q
  refine ⟨Pack.exec h ok (by decide) (show 19≤19 by decide),
    ⟨?_,?_,rfl,d,by omega,e,y,.inr f⟩,rfl,fun _=>rfl⟩
  · change w (edge Orchard.keep i%2^22)+((w (depth level%2^22)-
      s.getMem (w ((buffer+8*i)%2^22)+w 0)) <<< (5:Nat))=_
    rw [Nat.mod_eq_of_lt p,Nat.mod_eq_of_lt r,Nat.mod_eq_of_lt k,w_add,Nat.add_zero,as_rd,
      a.data i b,Ranker.low_sub (a.digit b),w_shl,Nat.mul_comm,w_add]
    rfl
  · change w (dest level i%2^22)=_
    rw [Nat.mod_eq_of_lt u]

def item (l : Layer) (i : Nat) := (pick l i).reserve 19 ++ Shuttle.code

theorem item_run (h : Hash) (a : Saved s level rankNo) (p : RowData s level row)
    (b : i < lengthAt level) :
    ∃ t, Exec h (item level i) s t 52 0 0 ∧ t.getReg .x2=s.getReg .x2 ∧
      Local s t (dest level i) (dest level (i+1)) ∧
      Cell t (dest level i) ((wotsChains level rankNo row).getD i 0) := by
  obtain ⟨q,w₁,e,m⟩:=pick_run h a b
  obtain ⟨v,l,y⟩:=Shuttle.run h w₁ (by decide)
  obtain ⟨_,_,_,g,o⟩:=room level rankNo b
  have z : Cell ((pick level i).next s) (sourcePtr level rankNo i)
      ((wotsChains level rankNo row).getD i 0) := Ladder.cell_keep (p.get rankNo b) (fun j _ _=>m j)
  have cell:=Under.transfer_cell (i:=0) y z (by decide) o g
  refine ⟨v,q.pre l,(y.reg .x2 (by decide) (by decide)).trans e,?_,cell⟩
  intro j d f
  exact (y.mem _ d (by unfold dest at *;omega)).trans (m j)

end Reveal

end A156.Sign

end

-- ShrincsGolfCandidate.SignerRevealAll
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
open Alphabet (place output)
open Archive (Same)
open Passage (Stable completeBook goalAt)
open Canopy (depth)
namespace Reveal

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

variable {z : Answer} {a₀ a₁ a₂ a₃ route owner raw : Nat}


variable {fr : Forest} {side tab ix entryPtr val width : Nat} {values : List Nat}


variable {nodes : List Node} {pk : Pick} {book rest : List Nat} {level : Layer}
  {sk : SecretKey} {msg : A156.Paid.Message} {tar : A156.Sampling.Target} {dead : A156.Flow.Dead}
  {salt : Salt} {mat : Material} {bs : Basis} {pre : Pre} {rs : List Row} {row : Row}

variable {rankNo delta pos₁ offset₁ count : Nat} {co : Canopy.Data}

def code (l : Layer) : Nat → Code
  | 0=>[]
  | i+1=>code l i ++ item l i

def First (s : MachineState) (l : Layer) (xs : List Node) (n : Nat) :=
  ∀ i, i < n → Cell s (dest l i) (xs.getD i 0)

theorem more (p : First s level xs i) (m : Local s t (dest level i) (dest level (i+1)))
    (x : Cell t (dest level i) (xs.getD i 0)) :
    First t level xs (i+1) := by
  intro j g
  by_cases e : j=i
  · subst j;exact x
  have a:=p j (by omega)
  have h:=a.before
  have u : Heap.start≤2^64:=by decide
  apply Ladder.cell_keep a
  intro r _ l
  exact m _ (by omega) (.inl (by unfold dest at *;omega))

theorem run (h : Hash) (a : Saved s level rankNo) (p : RowData s level row) (b : i ≤ lengthAt level) :
    ∃ t, Exec h (code level i) s t (52*i) 0 0 ∧ t.getReg .x2=s.getReg .x2 ∧
      Local s t (beginAtLayer level) (dest level i) ∧
      First t level (wotsChains level rankNo row) i := by
  induction i with
  | zero => exact ⟨s,Exec.nil,rfl,.refl,fun _ z=>False.elim (Nat.not_lt_zero _ z)⟩
  | succ i ih =>
    obtain ⟨t,r,e,m,v⟩:=ih (by omega)
    have lim : dest level i≤Alphabet.place 132 := by
      have y:=(range level).2.1
      unfold endAtLayer dest at *;omega
    have f : Same s t (Alphabet.place 132) (2^24):=fun j lo hi=>m _ (by omega) (.inr (by omega))
    have g:=a.copy (f.sub (by decide) (by decide))
    have d:=p.copy (f.sub (by decide) (by decide))
    obtain ⟨u,q,w,y,z⟩:=item_run h g d b
    rw [code,Nat.mul_succ]
    exact ⟨u,r.pre q,w.trans e,(m.widen le_rfl (by unfold dest;omega)).trans
      (y.widen (by unfold dest;omega) le_rfl),more v y z⟩

/-- Carry the digit, history, and output pointers across the three-word
transfer. All four layers use the same constant-size loop. -/
structure Cursor (s : MachineState) (l : Layer) (i : Nat) : Prop where
  digit : s.getReg .x11=w (buffer+8*i)
  limit : s.getReg .x10=w (endAtLayer l)
  target : s.getReg .x9=w (dest l i)
  history : s.getReg .x8=w (edge Orchard.keep i)
  height : s.getReg .x5=w (depth l)

def prepare (l : Layer) := many [literal .x11 buffer,literal .x10 (endAtLayer l),
  literal .x9 (beginAtLayer l),literal .x8 Orchard.keep,literal .x5 (depth l)]

def advance := many [fetch .x4 .x11 0,binary .SUB .x6 .x5 .x4,shl .x7 .x6 5,
  binary .ADD .x22 .x8 .x7,mv .x23 .x9,li .x24 3,
  immediate .ADDI .x11 .x11 8,immediate .ADDI .x9 .x9 32,
  immediate .ADDI .x8 .x8 1024,immediate .ADDI .x8 .x8 1024]
def done : Cond := ⟨.eq,.x9,.x10,by decide,by decide⟩
def body := advance.reserve 12 ++ Shuttle.code
def walk := cycle done body
def program (l : Layer) := (prepare l).reserve 17 ++ walk

theorem prepare_run (h : Hash) (s : MachineState) (l : Layer) :
    let t:=(prepare l).next s
    Exec h ((prepare l).reserve 17) s t 17 0 0 ∧
      Cursor t l 0 ∧ t.getReg .x2=s.getReg .x2 ∧ ∀ j,rd t j=rd s j :=by
  have u : ∀ a : Layer, endAtLayer a<2^22 ∧ beginAtLayer a<2^22 ∧ depth a<2^22:=by
    decide +kernel
  obtain ⟨m,n,p⟩:=u l
  refine ⟨Pack.exec h ⟨trivial,trivial,trivial,trivial,trivial,trivial⟩ (by decide) (show 17≤17 by decide),
    ⟨rfl,?_,?_,rfl,?_⟩,rfl,fun _=>rfl⟩
  · change w (endAtLayer l%2^22)=_
    rw [Nat.mod_eq_of_lt m]
  · change w (beginAtLayer l%2^22)=_
    rw [Nat.mod_eq_of_lt n];rfl
  · change w (depth l%2^22)=_
    rw [Nat.mod_eq_of_lt p]

theorem advance_run (h : Hash) (a : Saved s level rankNo) (b : i < lengthAt level)
    (f : Cursor s level i) :
    let t:=advance.next s
    Exec h (advance.reserve 12) s t 12 0 0 ∧
      Shuttle.Input t (sourcePtr level rankNo i) (dest level i) 3 ∧
      Cursor t level (i+1) ∧ t.getReg .x2=s.getReg .x2 ∧ ∀ j,rd t j=rd s j := by
  obtain ⟨p,q,_⟩:=shape level b
  obtain ⟨d,e,o,g,y⟩:=room level rankNo b
  have lim : Heap.start≤2^24:=by decide
  have ok : advance.ok s:=by
    change accessValid (s.getReg .x11+w 0) 8=true ∧ True ∧ True ∧ True ∧ True ∧
      True ∧ True ∧ True ∧ True ∧ True ∧ True
    simp only [f.digit,w_add,Nat.add_zero,and_true]
    exact access (by omega) q
  refine ⟨Pack.exec h ok (by decide) (by decide),⟨?_,?_,rfl,d,by omega,e,y,.inr o⟩,
    ⟨?_,f.limit,?_,?_,f.height⟩,rfl,fun _=>rfl⟩
  · change s.getReg .x8 + ((s.getReg .x5 - s.getMem (s.getReg .x11 + w 0)) <<< (5:Nat))=_
    rw [f.history,f.height,f.digit,w_add,Nat.add_zero,as_rd,a.data i b,
      Ranker.low_sub (a.digit b),w_shl,Nat.mul_comm,w_add]
    rfl
  · change s.getReg .x9 + 0#64=_
    rw [f.target,BitVec.add_zero]
  · change s.getReg .x11 + w 8=_
    rw [f.digit,w_add];congr 1
  · change s.getReg .x9 + w 32=_
    rw [f.target,w_add];congr 1
  · change s.getReg .x8 + w 1024 + w 1024=_
    rw [f.history,w_add,w_add];congr 1

theorem body_run (h : Hash) (a : Saved s level rankNo) (p : RowData s level row)
    (b : i < lengthAt level) (f : Cursor s level i) :
    ∃ t, Exec h body s t 45 0 0 ∧ t.getReg .x2=s.getReg .x2 ∧ Cursor t level (i+1) ∧
      Local s t (dest level i) (dest level (i+1)) ∧
      Cell t (dest level i) ((wotsChains level rankNo row).getD i 0) := by
  obtain ⟨q,w₁,c,e,m⟩:=advance_run h a b f
  obtain ⟨v,r,y⟩:=Shuttle.run h w₁ (by decide)
  obtain ⟨_,_,_,g,o⟩:=room level rankNo b
  have z : Cell (advance.next s) (sourcePtr level rankNo i)
      ((wotsChains level rankNo row).getD i 0) := Ladder.cell_keep (p.get rankNo b) (fun j _ _=>m j)
  have cell:=Under.transfer_cell (i:=0) y z (by decide) o g
  refine ⟨v,q.pre r,(y.reg .x2 (by decide) (by decide)).trans e,
    ⟨(y.reg _ (by decide) (by decide)).trans c.digit,
     (y.reg _ (by decide) (by decide)).trans c.limit,
     (y.reg _ (by decide) (by decide)).trans c.target,
     (y.reg _ (by decide) (by decide)).trans c.history,
     (y.reg _ (by decide) (by decide)).trans c.height⟩,?_,cell⟩
  intro j d u
  exact (y.mem _ d (by unfold dest at *;omega)).trans (m j)

theorem done_iff (f : Cursor s level i) (b : i≤lengthAt level) :
    done.read s=true ↔ i=lengthAt level:=by
  have lim := (range level).2.1
  have k : Alphabet.place 132 < 2^64:=by decide
  unfold endAtLayer dest at *
  change (s.getReg .x9 == s.getReg .x10)=true ↔ _
  rw [f.target,f.limit,beq_iff_eq,w_eq (by unfold dest;omega) (by unfold endAtLayer dest;omega)]
  unfold endAtLayer dest;omega

theorem walk_run (h : Hash) (a : Saved s level rankNo) (p : RowData s level row)
    (f : Cursor s level i) (v : First s level (wotsChains level rankNo row) i)
    (e : i+(n+1)=lengthAt level) :
    ∃ t, Exec h walk s t (49*(n+1)) 0 0 ∧ t.getReg .x2=s.getReg .x2 ∧
      Local s t (beginAtLayer level) (endAtLayer level) ∧
      First t level (wotsChains level rankNo row) (lengthAt level) := by
  induction n generalizing i s with
  | zero =>
    obtain ⟨t,r,k,c,m,z⟩:=body_run h a p (by omega) f
    have last := more v m z
    have ok := (done_iff c (by omega)).mpr e
    rw [e] at last
    exact ⟨t,r.last ok,k,m.widen (by unfold dest;omega) (by unfold endAtLayer dest;omega),last⟩
  | succ n ih =>
    obtain ⟨t,r,k,c,m,z⟩:=body_run h a p (by omega) f
    have no:=Bool.eq_false_iff.mpr (mt (done_iff c (by omega)).mp (by omega))
    have u : Local s t (beginAtLayer level) (endAtLayer level):=
      m.widen (by unfold dest;omega) (by unfold endAtLayer dest;omega)
    have lim:=(range level).2.1
    have high : Same s t (Alphabet.place 132) (2^24):=
      fun j lo hi=>u _ (by omega) (.inr (by omega))
    obtain ⟨w,j,o,b,x⟩:=ih (a.copy (high.sub (by decide) (by decide)))
      (p.copy (high.sub (by decide) (by decide))) c (more v m z) (by omega)
    exact ⟨w,(r.again (by decide +kernel) no j).relax (by omega),o.trans k,u.trans b,x⟩

theorem all (h : Hash) (a : Saved s level rankNo) (p : RowData s level row) :
    ∃ t, Exec h (program level) s t 1144 0 0 ∧ t.getReg .x2=s.getReg .x2 ∧
      Local s t (beginAtLayer level) (endAtLayer level) ∧
      Tape t (beginAtLayer level) (wotsChains level rankNo row) := by
  obtain ⟨r,c,k,m⟩:=prepare_run h s level
  have lim:=lengths level
  have mem : Same s ((prepare level).next s) 0 (2^24):=fun j _ _=>m j
  obtain ⟨t,x,b,y,z⟩:=walk_run (n:=lengthAt level-1) h
    (a.copy (mem.sub (by decide) (by decide))) (p.copy (mem.sub (by decide) (by decide)))
    c (fun _ g=>False.elim (Nat.not_lt_zero _ g)) (by omega)
  refine ⟨t,(r.pre x).relax (by omega),b.trans k,?_,fun i hi=>z i (by rw [len] at hi;exact hi)⟩
  exact fun j lo hi=>(y j lo hi).trans (m j)

theorem decode_program (l : Layer) :
    Emit.valid (program l)=true ∧ (program l).length≤1100:=by revert l;decide +kernel

theorem fixed_size : ∀ l : Layer, (program l).length=59:=by decide +kernel

end Reveal

end A156.Sign

end

-- ShrincsGolfCandidate.SignerCorridorShape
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
open Alphabet (place output)
open Archive (Same)
open Passage (Stable completeBook goalAt)
open Canopy (depth)
open Route (Reserve Mates Back)
open Alphabet (output)
namespace Corridor

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

variable {z : Answer} {a₀ a₁ a₂ a₃ route owner raw : Nat}


variable {fr : Forest} {side tab ix entryPtr val width : Nat} {values : List Nat}


variable {nodes : List Node} {pk : Pick} {book rest : List Nat} {level : Layer}
  {sk : SecretKey} {msg : A156.Paid.Message} {tar : A156.Sampling.Target} {dead : A156.Flow.Dead}
  {salt : Salt} {mat : Material} {bs : Basis} {pre : Pre} {rs : List Row} {row : Row}

variable {rankNo delta pos₁ offset₁ count : Nat} {co : Canopy.Data}

variable {sideKey : Pick} {tree₀ : Tr} {ctx : Ctx} {slotNo endPtr lastPtr : Nat}
variable {op : List Node × Nat} {w₀ : Word}

def base := Alphabet.place 132
def after := base+32*37
def nonceAt (i : Nat) := 321536+8*i
def nonceEnd := nonceAt 5

def short (p : Position) := p.f1.val/960
def topShort (p : Position) := p.f3.val/312
def start (p : Position) : Layer → Nat
  | 0=>0 | 1=>ownerLog p | 2=>ownerLog p+8 | _=>ownerLog p+8+(9-short p)
def size (p : Position) (l : Layer) :=
  if l=0 then ownerLog p else HT.pathLen p (Frozen.lower l)-1
def directionAt (d : Draw) (l : Layer) :=
  if l=0 then d.owner.val else HT.index d.pos (Frozen.lower l)/2
def right (p : Position) (l : Layer) := start p l+size p l
def firstPtr (p : Position) (l : Layer) := base+32*start p l
def limitPtr (p : Position) (l : Layer) := base+32*right p l

def openAt (d : Draw) (l : Layer) (pk : Pick) :=
  openPair pk (Frozen.route (size d.pos l) (directionAt d l))

theorem short_eq (p : Position) :
    short p=(if 960≤p.f1.val then 1 else 0) ∧
    topShort p=(if 312≤p.f3.val then 1 else 0) := by
  have a:=p.f1.isLt
  have b:=p.f3.isLt
  unfold short topShort;split_ifs <;> omega

theorem owner_eq (p : Position) :
    ownerLog p=4+short p+topShort p ∧ 4+owners p/32=ownerLog p:=by
  have e : ownerLog p=4+short p+topShort p:=by
    rw [(short_eq p).1,(short_eq p).2];rfl
  refine ⟨e,?_⟩
  rw [← ownerCount]
  rcases Entry.allowed p with x|x|x <;> rw [x] <;> decide

theorem count_eq (p : Position) :
    size p 0=ownerLog p ∧ size p 1=8 ∧ size p 2=9-short p ∧
      size p 3=8 ∧ HT.pathLen p 3-1=8-topShort p:=by
  have a:=p.f0.isLt
  have b:=p.f2.isLt
  rw [(short_eq p).1,(short_eq p).2]
  refine ⟨rfl,?_,?_,?_,?_⟩
  · change 9-(if 512≤p.f0.val then 1 else 0)-1=8
    split <;> omega
  · change 10-(if 960≤p.f1.val then 1 else 0)-1=_
    split <;> omega
  · change 9-(if 512≤p.f2.val then 1 else 0)-1=8
    split <;> omega
  · change 9-(if 312≤p.f3.val then 1 else 0)-1=_
    split <;> omega

theorem directions (d : Draw) :
    directionAt d 0=d.owner.val ∧ directionAt d 1=d.pos.f0.val/2 ∧
    directionAt d 2=(d.pos.f1.val-short d.pos*480)/2 ∧ directionAt d 3=d.pos.f2.val/2 := by
  have a:=d.pos.f0.isLt
  have b:=d.pos.f2.isLt
  rw [(short_eq d.pos).1]
  refine ⟨rfl,?_,?_,?_⟩
  · change (if 512≤d.pos.f0.val then 512/2+(d.pos.f0.val-512) else d.pos.f0.val)/2=_
    split <;> omega
  · change (if 960≤d.pos.f1.val then 960/2+(d.pos.f1.val-960) else d.pos.f1.val)/2=_
    split <;> omega
  · change (if 512≤d.pos.f2.val then 512/2+(d.pos.f2.val-512) else d.pos.f2.val)/2=_
    split <;> omega

theorem contiguous (p : Position) :
    start p 0=0 ∧ right p 0=start p 1 ∧ right p 1=start p 2 ∧ right p 2=start p 3 ∧
    right p 3+(HT.pathLen p 3-1)=37:=by
  obtain ⟨x,y,z,k,v⟩:=count_eq p
  have r:=short_eq p
  have l:=(owner_eq p).1
  simp only [right,start,x,y,z,k,v,Nat.zero_add,true_and]
  rw [r.1,r.2] at l ⊢
  split_ifs at * <;> omega

end Corridor

end A156.Sign

end

-- ShrincsGolfCandidate.SignerCorridorBounds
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
open Alphabet (place output)
open Archive (Same)
open Passage (Stable completeBook goalAt)
open Canopy (depth)
open Route (Reserve Mates Back)
open Alphabet (output)
namespace Corridor

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

variable {z : Answer} {a₀ a₁ a₂ a₃ route owner raw : Nat}


variable {fr : Forest} {side tab ix entryPtr val width : Nat} {values : List Nat}


variable {nodes : List Node} {pk : Pick} {book rest : List Nat} {level : Layer}
  {sk : SecretKey} {msg : A156.Paid.Message} {tar : A156.Sampling.Target} {dead : A156.Flow.Dead}
  {salt : Salt} {mat : Material} {bs : Basis} {pre : Pre} {rs : List Row} {row : Row}

variable {rankNo delta pos₁ offset₁ count : Nat} {co : Canopy.Data}

variable {sideKey : Pick} {tree₀ : Tr} {ctx : Ctx} {slotNo endPtr lastPtr : Nat}
variable {op : List Node × Nat} {w₀ : Word}

theorem bounds (p : Position) (l : Layer) :
    size p l≤9 ∧ right p l≤37 ∧ base ≤ firstPtr p l ∧ firstPtr p l ≤ limitPtr p l ∧
    limitPtr p l ≤ after ∧ limitPtr p l%8=0:=by
  have k : size p l≤9:=by
    unfold size;split
    · have :=Entry.allowed p;unfold Setup.Allowed at *;omega
    · have :=HT.path_bounds p (Frozen.lower l);omega
  have e : right p l≤37:=by
    obtain ⟨a,b,c,d,f⟩:=contiguous p
    unfold right at *
    rcases (Ranker.params l).2.2.2.2.2 with rfl|rfl|rfl|rfl <;> omega
  refine ⟨k,e,?_⟩
  unfold firstPtr limitPtr after right base Alphabet.place output at *;omega

theorem reserve (p : Position) (l : Layer) : Reserve (limitPtr p l) (size p l) := by
  obtain ⟨_,_,_,_,a,b⟩:=bounds p l
  refine ⟨?_,a.trans (by decide),b⟩
  unfold limitPtr right;omega

theorem direction_small (d : Draw) (l : Layer) : directionAt d l<2^64:=by
  have a:=d.pos.f0.isLt
  have b:=d.pos.f1.isLt
  have c:=d.pos.f2.isLt
  have e : d.owner.val < 2^(ownerLog d.pos):=by rw [ownerCount];exact d.owner.isLt
  have f : d.owner.val<64:=by rcases Entry.allowed d.pos with k|k|k <;> rw [k] at e <;> omega
  obtain ⟨x,y,z,t⟩:=directions d
  rcases (Ranker.params l).2.2.2.2.2 with rfl|rfl|rfl|rfl <;> omega

theorem lower_path (d : Draw) (l : Layer) (pk : Pick) (b : l≠0) :
    openAt d l pk=HT.opening d.pos (Frozen.lower l) pk:=by
  rw [openAt,directionAt,size,if_neg b,if_neg b];rfl

theorem length_of (a : HT.accepted h key draw.pos level pk) :
    (openAt draw level pk).1.length=size draw.pos level := by
  by_cases e : level=0
  · subst level
    have k:=(A156.Fts.validPick_openPair_bounds a.owner draw.owner.val).1
    rw [A156.Fts.uLog_eq_frozen_ownerLog] at k
    exact k
  · have f:=a.1
    simp only [HT.contextFor,HT.shapeFor,HT.heightFor,if_neg e] at f
    rw [lower_path _ _ _ e,size,if_neg e]
    exact (HT.valid_path (p:=draw.pos) (l:=Frozen.lower level) f).bounds.1

theorem top_length (a : HT.topGood h key pk) (p : Position) :
    (Upper.opening pk p.f3.val).1.length=HT.pathLen p 3-1 :=
  (HT.valid_path (p:=p) (l:=3) (rs:=HT.bank h key p 3) a).bounds.1

theorem connected (p : Position) (l : Layer) : limitPtr p l=firstPtr p l+32*size p l := by
  unfold firstPtr limitPtr right;omega

theorem nonce_lim (l : Layer) :
    after ≤ nonceAt l.val ∧ nonceAt l.val+8 ≤ nonceEnd ∧
    nonceAt l.val%8=0 ∧ nonceAt l.val<2^22:=by
  revert l;decide +kernel

end Corridor

end A156.Sign

end

-- ShrincsGolfCandidate.SignerCorridorExtract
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
open Alphabet (place output)
open Archive (Same)
open Passage (Stable completeBook goalAt)
open Canopy (depth)
open Route (Reserve Mates Back)
open Alphabet (output)
namespace Corridor

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

variable {z : Answer} {a₀ a₁ a₂ a₃ route owner raw : Nat}


variable {fr : Forest} {side tab ix entryPtr val width : Nat} {values : List Nat}


variable {nodes : List Node} {pk : Pick} {book rest : List Nat} {level : Layer}
  {sk : SecretKey} {msg : A156.Paid.Message} {tar : A156.Sampling.Target} {dead : A156.Flow.Dead}
  {salt : Salt} {mat : Material} {bs : Basis} {pre : Pre} {rs : List Row} {row : Row}

variable {rankNo delta pos₁ offset₁ count : Nat} {co : Canopy.Data}

variable {sideKey : Pick} {tree₀ : Tr} {ctx : Ctx} {slotNo endPtr lastPtr : Nat}
variable {op : List Node × Nat} {w₀ : Word}

def extract := many [li .x5 335872,fetch .x6 .x5 24,fetch .x7 .x5 16,
  fetch .x8 .x5 88,fetch .x9 .x5 96,fetch .x10 .x5 104,
  shr .x6 .x6 5,immediate .ADDI .x6 .x6 4,li .x11 960,
  binary .DIVU .x11 .x9 .x11,li .x12 480,binary .MUL .x12 .x11 .x12,
  binary .SUB .x12 .x9 .x12,li .x13 9,binary .SUB .x13 .x13 .x11,
  immediate .ADDI .x14 .x6 8,binary .ADD .x15 .x14 .x13,immediate .ADDI .x16 .x15 8,
  li .x17 8,shr .x8 .x8 1,shr .x10 .x10 1,
  shr .x12 .x12 1]

def indexReg : Layer → Reg | 0=>.x7 | 1=>.x8 | 2=>.x12 | _=>.x10
def sizeReg : Layer → Reg | 0=>.x6 | 1=>.x17 | 2=>.x13 | _=>.x17
def stopReg : Layer → Reg | 0=>.x6 | 1=>.x14 | 2=>.x15 | _=>.x16

structure Profile (s : MachineState) (d : Draw) : Prop where
  indices : ∀ l, s.getReg (indexReg l)=w (directionAt d l)
  lengths : ∀ l, s.getReg (sizeReg l)=w (size d.pos l)
  stops : ∀ l, s.getReg (stopReg l)=w (right d.pos l)

theorem owner_reg (p : Position) : (w (owners p) >>> (5:Nat))+w 4=w (ownerLog p) := by
  have k : owners p<2^64:=by
    rw [← ownerCount];rcases Entry.allowed p with f|f|f <;> rw [f] <;> decide
  rw [Unpack.shr_word,w_nat k,w_add,Nat.add_comm,show (2:Nat)^5=32 from rfl,(owner_eq p).2]

theorem halves (b : x<2^64) : w x >>> (1:Nat)=w (x/2):=by
  rw [Unpack.shr_word,w_nat b];rfl

theorem adjust (p : Position) :
    (w p.f1.val-rv64_divu (w p.f1.val) (w 960)*w 480) >>> (1:Nat)=w ((p.f1.val-short p*480)/2) ∧
    w 9-rv64_divu (w p.f1.val) (w 960)=w (9-short p):=by
  have a:=p.f1.isLt
  unfold short
  rw [divN (by omega) (by decide) (by decide),w_mul,Ranker.low_sub (by omega),
    Ranker.low_sub (by omega),halves (by omega)]
  exact ⟨rfl,rfl⟩

theorem extract_run (h : Hash) (s : MachineState) :
    Exec h (extract.reserve 30) s (extract.next s) 30 0 0 := by
  have x : extract.ok s:=by
    change True ∧
      accessValid (w 335872 + w 24) 8 = true ∧
      accessValid (w 335872 + w 16) 8 = true ∧
      accessValid (w 335872 + w 88) 8 = true ∧
      accessValid (w 335872 + w 96) 8 = true ∧
      accessValid (w 335872 + w 104) 8 = true ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True
    decide
  exact Pack.exec h x (by decide) (by decide)

theorem extracted (a : LoadedAt s draw) : Profile (extract.next s) draw := by
  have l:=draw.pos.f0.isLt
  have u:=draw.pos.f2.isLt
  have e : (extract.next s).getReg .x6 = ((s.getMem (w 335872 + w 24) >>> (5:Nat)) + w 4) ∧
    (extract.next s).getReg .x7 = s.getMem (w 335872 + w 16) ∧
    (extract.next s).getReg .x8 = (s.getMem (w 335872 + w 88) >>> (1:Nat)) ∧
    (extract.next s).getReg .x10 = (s.getMem (w 335872 + w 104) >>> (1:Nat)) ∧
    (extract.next s).getReg .x12 = ((s.getMem (w 335872 + w 96) - ((rv64_divu (s.getMem (w 335872 + w 96)) (w 960)) * w 480)) >>> (1:Nat)) ∧
    (extract.next s).getReg .x13 = (w 9 - (rv64_divu (s.getMem (w 335872 + w 96)) (w 960))) ∧
    (extract.next s).getReg .x14 = (((s.getMem (w 335872 + w 24) >>> (5:Nat)) + w 4) + w 8) ∧
    (extract.next s).getReg .x15 = ((((s.getMem (w 335872 + w 24) >>> (5:Nat)) + w 4) + w 8) + (w 9 - (rv64_divu (s.getMem (w 335872 + w 96)) (w 960)))) ∧
    (extract.next s).getReg .x16 = (((((s.getMem (w 335872 + w 24) >>> (5:Nat)) + w 4) + w 8) + (w 9 - (rv64_divu (s.getMem (w 335872 + w 96)) (w 960)))) + w 8) ∧
    (extract.next s).getReg .x17 = w 8 :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  simp only [show 335872=params from rfl,w_add,as_rd,a.count,a.owner,a.f0,a.f1,a.f2,owner_reg,(adjust draw.pos).1,(adjust draw.pos).2,halves (by omega : draw.pos.f0.val<2^64),halves (by omega : draw.pos.f2.val<2^64)] at e
  obtain ⟨r6,r7,r8,r10,r12,r13,r14,r15,r16,r17⟩ := e

  obtain ⟨i,j,k,v⟩:=directions draw
  obtain ⟨c,d,f,g,_⟩:=count_eq draw.pos
  constructor
  · intro l
    rcases (Ranker.params l).2.2.2.2.2 with rfl|rfl|rfl|rfl
    · exact r7
    · rw [j];exact r8
    · rw [k];exact r12
    · rw [v];exact r10
  · intro l
    rcases (Ranker.params l).2.2.2.2.2 with rfl|rfl|rfl|rfl
    · exact r6
    · rw [d];exact r17
    · rw [f];exact r13
    · rw [g];exact r17
  · intro l
    rcases (Ranker.params l).2.2.2.2.2 with rfl|rfl|rfl|rfl
    · rw [right,start,c,Nat.zero_add];exact r6
    · rw [right,d];exact r14
    · rw [right,f];exact r15
    · rw [right,g];exact r16

end Corridor

end A156.Sign

end

-- ShrincsGolfCandidate.SignerCorridorArgs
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
open Alphabet (place output)
open Archive (Same)
open Passage (Stable completeBook goalAt)
open Canopy (depth)
open Route (Reserve Mates Back)
open Alphabet (output)
namespace Corridor

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

variable {z : Answer} {a₀ a₁ a₂ a₃ route owner raw : Nat}


variable {fr : Forest} {side tab ix entryPtr val width : Nat} {values : List Nat}


variable {nodes : List Node} {pk : Pick} {book rest : List Nat} {level : Layer}
  {sk : SecretKey} {msg : A156.Paid.Message} {tar : A156.Sampling.Target} {dead : A156.Flow.Dead}
  {salt : Salt} {mat : Material} {bs : Basis} {pre : Pre} {rs : List Row} {row : Row}

variable {rankNo delta pos₁ offset₁ count : Nat} {co : Canopy.Data}

variable {sideKey : Pick} {tree₀ : Tr} {ctx : Ctx} {slotNo endPtr lastPtr : Nat}
variable {op : List Node × Nat} {w₀ : Word}

theorem regs (l : Layer) : indexReg l ≠ .x31 ∧ sizeReg l ≠ .x31 ∧ stopReg l ≠ .x31:=by
  revert l;decide +kernel

def assign (l : Layer) := many [
  mv .x19 (indexReg l) (hy:=(regs l).1),mv .x20 (sizeReg l) (hy:=(regs l).2.1),
  shl .x21 (stopReg l) 5 (hx:=(regs l).2.2),literal .x22 base,binary .ADD .x21 .x22 .x21]

theorem assign_run (h : Hash) (s : MachineState) (l : Layer) :
    Exec h ((assign l).reserve 9) s ((assign l).next s) 9 0 0 :=
  Pack.exec h ⟨trivial,trivial,trivial,trivial,trivial,trivial⟩ (by decide) (show 9≤9 by decide)

theorem assigned (p : Profile s draw) (l : Layer) :
    Route.Args ((assign l).next s) (directionAt draw l) (size draw.pos l) (limitPtr draw.pos l) := by
  have e : ((assign l).next s).getReg .x19=s.getReg (indexReg l)+w 0 ∧
      ((assign l).next s).getReg .x20=s.getReg (sizeReg l)+w 0 ∧
      ((assign l).next s).getReg .x21=w base+(s.getReg (stopReg l) <<< (5:Nat)):=by
    rcases (Ranker.params l).2.2.2.2.2 with rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl,rfl⟩
  simp only [p.indices,p.lengths,p.stops,w_add,Nat.add_zero,w_shl] at e
  obtain ⟨i,j,x⟩:=e
  rw [Nat.mul_comm _ (2^5)] at x
  exact ⟨i,j,x,direction_small _ _,(bounds _ _).1.trans_lt (by decide)⟩

def prepare (l : Layer) := extract.reserve 30 ++ (assign l).reserve 9
def initial (s : MachineState) (l : Layer) := (assign l).next (extract.next s)
def traverse (l : Layer) := prepare l ++ Route.code

theorem mates_start (a : Mates s pk.1 pk.2) (l : Layer) :
    Mates (initial s l) pk.1 pk.2 := by
  exact ⟨a.l.copy (fun _ _ _=>rfl),a.r.copy (fun _ _ _=>rfl)⟩

theorem traverse_run (h : Hash) (p : LoadedAt s draw) (a : Mates s pk.1 pk.2)
    (l : Layer) (b : (openAt draw l pk).1.length=size draw.pos l) :
    ∃ t, Exec h (traverse l) s t 533 0 0 ∧ t.getReg .x2=s.getReg .x2 ∧
      Local s t (firstPtr draw.pos l) (limitPtr draw.pos l) ∧
      t.getReg .x23=w (openAt draw l pk).2 ∧ Tape t (firstPtr draw.pos l) (openAt draw l pk).1:=by
  obtain ⟨t,r,x⟩:=Route.path_run h (assigned (extracted p) l) (mates_start a l) (reserve _ _)
  have e : Exec h (prepare l) s (initial s l) 39 0 0:=(extract_run h s).pre (assign_run h _ l)
  have m:=x.edit
  rw [connected,Nat.add_sub_cancel] at m
  have y : Back t (limitPtr draw.pos l) (openAt draw l pk).1:=x.siblings
  rw [connected] at y
  exact ⟨t,(e.pre r).relax (by have := (bounds draw.pos l).1;omega),x.regs _ (by decide),
    fun i hi g=>m i hi (by rwa [← connected]),x.nonce,y.asTape b⟩

end Corridor

end A156.Sign

end

-- ShrincsGolfCandidate.SignerCorridorNonce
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
open Alphabet (place output)
open Archive (Same)
open Passage (Stable completeBook goalAt)
open Canopy (depth)
open Route (Reserve Mates Back)
open Alphabet (output)
namespace Corridor

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

variable {z : Answer} {a₀ a₁ a₂ a₃ route owner raw : Nat}


variable {fr : Forest} {side tab ix entryPtr val width : Nat} {values : List Nat}


variable {nodes : List Node} {pk : Pick} {book rest : List Nat} {level : Layer}
  {sk : SecretKey} {msg : A156.Paid.Message} {tar : A156.Sampling.Target} {dead : A156.Flow.Dead}
  {salt : Salt} {mat : Material} {bs : Basis} {pre : Pre} {rs : List Row} {row : Row}

variable {rankNo delta pos₁ offset₁ count : Nat} {co : Canopy.Data}

variable {sideKey : Pick} {tree₀ : Tr} {ctx : Ctx} {slotNo endPtr lastPtr : Nat}
variable {op : List Node × Nat} {w₀ : Word}

def putNonce (i : Nat) := many [literal .x22 (nonceAt i),store .eight .x22 .x23 0]

theorem nonce_room (b : i<5) :
    after ≤ nonceAt i ∧ nonceAt i+8 ≤ nonceEnd ∧ nonceAt i%8=0 ∧ nonceAt i<2^22:=by
  unfold after base Alphabet.place output nonceEnd nonceAt;omega

theorem put_run (h : Hash) (a : s.getReg .x23=w n) (b : i<5) :
    let t:=(putNonce i).next s
    Exec h ((putNonce i).reserve 6) s t 6 0 0 ∧ t.getReg .x2=s.getReg .x2 ∧
      Local s t (nonceAt i) (nonceAt (i+1)) ∧ rd t (nonceAt i)=w n := by
  obtain ⟨_,_,al,l⟩:=nonce_room b
  have k : (putNonce i).ok s:=by
    change True ∧ accessValid (w (nonceAt i%2^22)+w 0) 8=true ∧ True
    rw [Nat.mod_eq_of_lt l,w_add,Nat.add_zero]
    exact ⟨trivial,access (by omega) al,trivial⟩
  have e : ∀ j, rd ((putNonce i).next s) j=rd (wr s (nonceAt i) (w n)) j:=by
    intro j
    change ((s.setMem (w (nonceAt i%2^22)+w 0) (s.getReg .x23)).getMem (w j))=_
    rw [a,Nat.mod_eq_of_lt l,w_add,Nat.add_zero];rfl
  refine ⟨Pack.exec h k (by decide) (show 6≤6 by decide),rfl,?_,(e _).trans rd_here⟩
  intro j hj other
  rw [e,rd_wr (by omega) hj,if_neg (by unfold nonceAt at *;omega)]

structure Stored (s : MachineState) (ptr i : Nat) (v : List Node × Nat) : Prop where
  words : Tape s ptr v.1
  nonce : rd s (nonceAt i)=w v.2

theorem Stored.copy (a : Stored s pt i op) (e : Same s t pt (pt+32*op.1.length))
    (f : rd t (nonceAt i)=rd s (nonceAt i)) :
    Stored t pt i op:=⟨a.words.copy e,f.trans a.nonce⟩

structure Change (s t : MachineState) (ptr i : Nat) : Prop where
  baseReg : t.getReg .x2=s.getReg .x2
  mem : Local s t base nonceEnd
  paths : Same s t base ptr
  nonces : Same s t (nonceAt 0) (nonceAt i)

theorem merge (a : t.getReg .x2=s.getReg .x2) (m : Local s t pt endPtr)
    (p : Tape t pt op.1) (k : u.getReg .x2=t.getReg .x2)
    (y : Local t u (nonceAt i) (nonceAt (i+1))) (v : rd u (nonceAt i)=w op.2)
    (l : base≤pt) (r : endPtr ≤ after) (e : pt+32*op.1.length=endPtr) (b : i<5) :
    Change s u pt i ∧ Stored u pt i op:=by
  have f : after ≤ nonceAt 0 ∧ nonceEnd≤2^64:=by decide
  have q : nonceAt 0 ≤ nonceAt i ∧ nonceAt (i+1) ≤ nonceEnd:=by unfold nonceEnd nonceAt;omega
  have hh : nonceAt i ≤ nonceAt (i+1):=by unfold nonceAt;omega
  have he : pt ≤ endPtr:=by omega
  refine ⟨⟨k.trans a,(m.widen l (by omega)).trans (y.widen (by omega) (by omega)),?_,?_⟩,p.copy ?_,v⟩
  · intro j _ d
    exact (y _ (by omega) (by omega)).trans (m _ (by omega) (.inl d))
  · intro j g d
    exact (y _ (by omega) (.inl d)).trans (m _ (by omega) (by omega))
  · intro j _ d
    exact y _ (by omega) (by omega)

def savePath (l : Layer) := traverse l ++ (putNonce l.val).reserve 6

theorem save_path (h : Hash) (p : LoadedAt s draw) (a : Mates s pk.1 pk.2)
    (ok : HT.accepted h key draw.pos level pk) :
    ∃ t, Exec h (savePath level) s t 539 0 0 ∧ Change s t (firstPtr draw.pos level) level.val ∧
      Stored t (firstPtr draw.pos level) level.val (openAt draw level pk):=by
  have b:=length_of ok
  obtain ⟨u,r,x,m,q,w⟩:=traverse_run h p a level b
  have z:=level.isLt
  obtain ⟨l,y,n,d⟩:=put_run (i:=level.val) h q (by omega)
  obtain ⟨_,_,f,_,k,_⟩:=bounds draw.pos level
  exact ⟨_,r.pre l,merge (op:=openAt draw level pk) x m w y n d f k
    (by rw [b,connected]) (by omega)⟩

end Corridor

end A156.Sign

end

