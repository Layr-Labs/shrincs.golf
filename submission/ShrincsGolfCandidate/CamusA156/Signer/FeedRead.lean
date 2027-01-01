-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Signer.DispatchAll
import ShrincsGolfCandidate.CamusText.MathBlocks

-- ShrincsGolfCandidate.SignerCrownFrame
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
namespace Crown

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


variable {result : Openings} {w₀ w₁ w₂ w₃ : Pick}

attribute [local irreducible] play eval upper HT.bank HT.preRow HT.side HT.atRow HT.number
  HT.saved HT.record HT.outgoing HT.tableTop Turn.pieces wotsChains ownerOpening Wire.value

structure Kept (s t : MachineState) (p : Position) : Prop where
  stable : Stable s t
  params : Same s t Cascade.params paramsEnd
  rows : Same s t output (beginAtLayer 3)
  paths : Same s t Corridor.base (limitPtr p 3)
  nonces : Same s t (nonceAt 0) (nonceAt 4)
  side : Same s t 327680 metaBase

theorem Kept.trans (e : Kept s t p₀) (f : Kept t u p₀) : Kept s u p₀:=
  ⟨e.stable.trans f.stable,e.params.trans f.params,e.rows.trans f.rows,
   e.paths.trans f.paths,e.nonces.trans f.nonces,e.side.trans f.side⟩

theorem kept_upper (e : Untouched s t) (p : Position) : Kept s t p := by
  have f:=Corridor.bounds p 3
  refine ⟨e.stable,e.middle.sub (by decide) (by decide),e.middle.sub le_rfl (by decide),
    e.middle.sub (by decide) (f.2.2.2.2.1.trans (by decide)),
    e.middle.sub (by decide) (by decide),e.middle.sub (by decide) (by decide)⟩

theorem kept_row (e : t.getReg .x2=s.getReg .x2)
    (m : Local s t (beginAtLayer 3) (endAtLayer 3)) (p : Position) : Kept s t p := by
  have f:=Corridor.bounds p 3
  have g : endAtLayer 3=Corridor.base ∧ Corridor.base≤nonceAt 0 ∧
      Corridor.base≤327680 ∧ Corridor.base≤params ∧ Corridor.after<2^64 ∧
      paramsEnd<2^64 ∧ metaBase<2^64 ∧ nonceAt 4<2^64 ∧ beginAtLayer 3<2^64:=by decide
  refine ⟨.write e m (by decide) (by decide),?_,?_,?_,?_,?_⟩ <;>
    intro i l k <;> exact m i (by omega) (by omega)

theorem kept_path (z : Corridor.Change s t (limitPtr p₀ 3) 4) : Kept s t p₀:=by
  have g : beginAtLayer 3≤Corridor.base ∧ Corridor.base<2^64 ∧
      Corridor.nonceEnd≤327680 ∧ Corridor.nonceEnd≤params ∧
      paramsEnd<2^64 ∧ metaBase<2^64:=by decide
  refine ⟨.write z.baseReg z.mem (by decide) (by decide),?_,?_,z.paths,z.nonces,?_⟩ <;>
    intro i l k <;> exact z.mem i (by omega) (by omega)

theorem Kept.stamp (e : Kept s t draw.pos) (v : Stamp h key draw level oldRank pk s) :
    Stamp h key draw level oldRank pk t:=by
  have x:=Turn.chain_space level
  have f:=Corridor.bounds draw.pos level
  have g:=Turn.cache_bounds level
  have j : chainStop level ≤ beginAtLayer 3 ∧ limitPtr draw.pos level ≤ limitPtr draw.pos 3:=by
    by_cases b : level=3
    · subst level;exact ⟨le_rfl,le_rfl⟩
    have hb : level.val < (3:Layer).val:=by
      have : level.val≠3:=fun eq=>b (Fin.ext eq)
      change level.val < 3;omega
    obtain ⟨l,r,_⟩:=Dispatch.earlier draw.pos hb
    exact ⟨l.trans (by decide),r.trans (Corridor.bounds draw.pos 3).2.2.2.1⟩
  refine ⟨v.legal,v.cells.copy (e.rows.sub x.1 ?_),v.path.copy (e.paths.sub f.2.2.1 ?_)
    (e.nonces _ ?_ ?_),fun b=>Ladder.cell_keep (v.side b) (e.side.sub (by omega) g.2.2.1)⟩
  · rw [Turn.continuity];exact j.1
  · rw [Corridor.length_of v.legal,← Corridor.connected];exact j.2
  · unfold nonceAt;omega
  · unfold nonceAt;omega

end Crown

end A156.Sign

end

-- ShrincsGolfCandidate.SignerCrownProduce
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
namespace Crown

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


variable {result : Openings} {w₀ w₁ w₂ w₃ : Pick}

attribute [local irreducible] play eval upper HT.bank HT.preRow HT.side HT.atRow HT.number
  HT.saved HT.record HT.outgoing HT.tableTop Turn.pieces wotsChains ownerOpening Wire.value

def code := ((Passage.coords 3 ++ Twin.one) ++ Reveal.program 3) ++ Corridor.storeTop
def payment := 27+250087+1144+388

structure Closed (h : Hash) (k : Key) (d : Draw) (w a b c e : Pick)
    (s : MachineState) : Prop where
  legal : HT.Legal h k d w a b c e
  fields : LoadedAt s d
  zero : Stamp h k d 0 0 a s
  one : Stamp h k d 1 (HT.number h d.pos 0 a) b s
  two : Stamp h k d 2 (HT.number h d.pos 1 b) c s
  three : Stamp h k d 3 (HT.number h d.pos 2 c) e s
  upper : Tape s (beginAtLayer 3) (wotsChains 3 (HT.number h d.pos 3 e) (atRow h k d.pos 3))
  last : Corridor.Stored s (limitPtr d.pos 3) 4 (Upper.opening w d.pos.f3.val)
  goal : Cell s (goalAt d.pos 3) (HT.side h k d.pos 3)

theorem produce (a : Env h key draw witness addr s)
    (b : Bundle h key draw pick₀ pick₁ pick₂ pick₃ s) (ok : HT.topGood h key witness) :
    ∃ t, Covers h code s t payment (play h (upper key draw.pos.f3.val).run).1 ∧
      Stable s t ∧ Closed h key draw witness pick₀ pick₁ pick₂ pick₃ t := by
  obtain ⟨r,_,e,m,f⟩:=Passage.coords_run h a.fields 3
  have point : Twin.Point (Passage.setup s 3) key 3 0 draw.pos.f3.val:=f a.top.seed
  obtain ⟨u,v,i,j⟩:=Twin.upper_run h point
  have untouched:=(Untouched.mem e m).trans (Untouched.upper j)
  have data : Reveal.RowData u 3 (atRow h key draw.pos 3) := by
    have d:=Reveal.RowData.of_upper j
    have g : (play h (upper key draw.pos.f3.val).run).2=atRow h key draw.pos 3:=by
      rw [← eval,HT.top_upper,HT.atRow]; rfl
    rw [g] at d;exact d
  obtain ⟨z,q,k,y,x⟩:=Reveal.all h (b.digits.copy (untouched.middle.sub (by decide) (by decide))) data
  have pre:=(kept_upper untouched draw.pos).trans (kept_row k y draw.pos)
  have a':=a.copy pre.stable pre.params
  obtain ⟨t,l,upd,last⟩:=Corridor.store_top h a'.fields a'.top.paths ok
  have keep:=pre.trans (kept_path upd)
  have endEnv:=a.copy keep.stable keep.params
  refine ⟨t,((Covers.pre r v).post q).post l,keep.stable,⟨ok,b.zero.legal,b.one.legal,b.two.legal,b.three.legal⟩,
    endEnv.fields,keep.stamp b.zero,keep.stamp b.one,keep.stamp b.two,keep.stamp b.three,
    x.copy ?_,last,Turn.Pending.goal (fun nz=>absurd rfl nz) endEnv⟩
  rw [Reveal.len]
  have l₁ : beginAtLayer 3+32*lengthAt 3≤Corridor.base ∧ Corridor.base<2^64:=by decide
  exact fun i _ j=>upd.mem i (by omega) (.inl (by omega))

theorem checked : Checked code 3600:=by
  have c : Checked Twin.one 2200:=by unfold Checked; decide +kernel
  exact ((((Turn.coords_ok 3).append c).append (show Checked (Reveal.program 3) 1100 from
    Reveal.decode_program 3)).append (show Checked Corridor.storeTop 100 from
    ⟨Corridor.decode.1,Corridor.decode.2.1⟩)).relax (by decide)

end Crown

end A156.Sign

end

-- ShrincsGolfCandidate.SignerCrownRow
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
namespace Crown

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


variable {result : Openings} {w₀ w₁ w₂ w₃ : Pick}

attribute [local irreducible] play eval upper HT.bank HT.preRow HT.side HT.atRow HT.number
  HT.saved HT.record HT.outgoing HT.tableTop Turn.pieces wotsChains ownerOpening Wire.value

theorem extend {xs ys : List Node} (x : Tape s a xs) (y : Tape s b ys)
    (r : a+32*xs.length=b) (l : b+32*ys.length=c) :
    Tape s a (xs++ys) ∧ a+32*(xs++ys).length=c:=by
  refine ⟨x.append (r.symm ▸ y),?_⟩
  rw [List.length_append];omega

theorem step (x : Stamp h key draw level oldRank pk s) :
    Tape s (chainStart level) (pieces h key draw level oldRank) ∧
    chainStart level+32*(pieces h key draw level oldRank).length=chainStop level:=
  ⟨x.cells,Turn.continuity ..⟩

theorem head (h : Hash) (k : Key) (d : Draw) (w a b c e : Pick) :
    (HT.outgoing h k d w a b c e).fts =
      ⟨pieces h k d 0 0,(openAt d 0 a).1,(openAt d 0 a).2⟩ := by
  rw [HT.outgoing,complete,body,HT.record,ownerOpening,pieces]
  simp only [List.getD_cons_zero,HT.saved,HT.basisFor,if_true]
  rfl

theorem chain_len (a : Wire.ChainShape result) : (joinedChains result).length=132:=by
  rw [Wire.joined a,Wire.sequence]
  simp only [List.length_append,a.header,a.layers]
  rfl

theorem row_tape (p : Closed h key draw witness pick₀ pick₁ pick₂ pick₃ s) :
    Tape s output (joinedChains (HT.outgoing h key draw witness pick₀ pick₁ pick₂ pick₃)):=by
  obtain ⟨a,b,c,e⟩:=p.legal.certs
  obtain ⟨u,l⟩:=extend p.zero.cells p.one.cells (Turn.continuity ..) (Turn.continuity ..)
  obtain ⟨v,k⟩:=extend u p.two.cells l (Turn.continuity ..)
  obtain ⟨x,j⟩:=extend v p.three.cells k (Turn.continuity ..)
  have z:=x.append (show Tape s _ (wotsChains 3 (HT.number h draw.pos 3 pick₃)
    (atRow h key draw.pos 3)) by rw [j];exact p.upper)
  rw [Wire.joined p.legal.chains,Wire.sequence,head]
  simp only [Wire.chains,a.field,b.field,c.field,e.field,HT.fullOpen]
  simp only [pieces,show (1:Layer) ≠ 0 by decide,show (2:Layer) ≠ 0 by decide,
    show (3:Layer) ≠ 0 by decide,↓reduceIte] at z ⊢
  exact z

theorem goal (p : Closed h key draw witness pick₀ pick₁ pick₂ pick₃ s) (l : Layer) :
    Cell s (goalAt draw.pos l)
      (Wire.first (HT.outgoing h key draw witness pick₀ pick₁ pick₂ pick₃) l) := by
  obtain ⟨a,b,c,e⟩:=p.legal.certs
  rw [Wire.first]
  rcases HT.four_layers l with rfl|rfl|rfl|rfl
  · rw [a.field,HT.fullOpen,List.getD_cons_zero];exact p.zero.side (by decide)
  · rw [b.field,HT.fullOpen,List.getD_cons_zero];exact p.one.side (by decide)
  · rw [c.field,HT.fullOpen,List.getD_cons_zero];exact p.two.side (by decide)
  · rw [e.field,HT.fullOpen,List.getD_cons_zero];exact p.goal

end Crown

end A156.Sign

end

-- ShrincsGolfCandidate.SignerCrownCollect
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
namespace Crown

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


variable {result : Openings} {w₀ w₁ w₂ w₃ : Pick}

attribute [local irreducible] play eval upper HT.bank HT.preRow HT.side HT.atRow HT.number
  HT.saved HT.record HT.outgoing HT.tableTop Turn.pieces wotsChains ownerOpening Wire.value

def tails (o : Openings) := Wire.sentNodes o ++ [Wire.last o]

theorem join_last {xs : List Node} (ne : xs ≠ []) : xs.dropLast ++ [xs.getLastD 0]=xs:=by
  induction xs using List.reverseRecOn with
  | nil => contradiction
  | append_singleton ys y _ => simp [List.getLastD_eq_getLast?]

theorem tails_eq (p : HT.Legal h key draw witness pick₀ pick₁ pick₂ pick₃) :
    tails (HT.outgoing h key draw witness pick₀ pick₁ pick₂ pick₃)=
      (openAt draw 0 pick₀).1 ++ (openAt draw 1 pick₁).1 ++
      (openAt draw 2 pick₂).1 ++ (openAt draw 3 pick₃).1 ++
      (Upper.opening witness draw.pos.f3.val).1:=by
  obtain ⟨a,b,c,e⟩:=p.certs
  have ne : (HT.opening draw.pos 3 witness).1≠[]:=by
    intro y
    have k:=e.right.bounds.1
    have f:=HT.path_bounds draw.pos 3
    rw [y,List.length_nil] at k
    omega
  rw [tails,Wire.sentNodes,e.last.1,head]
  simp only [Wire.tail,a.field,b.field,c.field,e.field,HT.fullOpen,
    show (0:Layer) ≠ 3 by decide,show (1:Layer) ≠ 3 by decide,
    show (2:Layer) ≠ 3 by decide,↓reduceIte,List.drop_succ_cons,List.drop_zero]
  rw [List.append_assoc _ _ [_],join_last ne]
  rfl

theorem edge_of (x : Stamp h key draw level oldRank pk s) :
    firstPtr draw.pos level+32*(openAt draw level pk).1.length=limitPtr draw.pos level:=by
  rw [Corridor.length_of x.legal,Corridor.connected]

theorem joined_ptrs (p : Position) :
    limitPtr p 0=firstPtr p 1 ∧ limitPtr p 1=firstPtr p 2 ∧ limitPtr p 2=firstPtr p 3:=by
  obtain ⟨_,a,b,c,_⟩:=Corridor.contiguous p
  simp only [limitPtr,firstPtr,a,b,c,true_and]

theorem paths (p : Closed h key draw witness pick₀ pick₁ pick₂ pick₃ s) :
    Tape s Corridor.base (tails (HT.outgoing h key draw witness pick₀ pick₁ pick₂ pick₃)):=by
  rw [tails_eq p.legal]
  obtain ⟨a,b,c⟩:=joined_ptrs draw.pos
  obtain ⟨u,l⟩:=extend p.zero.path.words p.one.path.words ((edge_of p.zero).trans a) (edge_of p.one)
  obtain ⟨v,k⟩:=extend u p.two.path.words (l.trans b) (edge_of p.two)
  obtain ⟨x,j⟩:=extend v p.three.path.words (k.trans c) (edge_of p.three)
  have z:=x.append (show Tape s _ (Upper.opening witness draw.pos.f3.val).1 by
    rw [j];exact p.last.words)
  simpa only [firstPtr,Corridor.start,Nat.mul_zero,Nat.add_zero] using z

theorem split_last (a : Wire.PathShape p₀ result) (b : Tape s Corridor.base (tails result)) :
    Tape s Corridor.base (Wire.sentNodes result) ∧
    Cell s (Corridor.base+32*36) (Wire.last result):=by
  have k:=Wire.slots a
  refine ⟨?_,?_⟩
  · intro i hi
    have x:=b i (by rw [tails,List.length_append];omega)
    rw [tails,List.getD_eq_getElem?_getD,List.getElem?_append_left hi,
      ← List.getD_eq_getElem?_getD] at x
    exact x
  · have x:=b 36 (by rw [tails,List.length_append,k,List.length_singleton];decide)
    rw [tails,List.getD_eq_getElem?_getD,List.getElem?_append_right k.le,k] at x
    exact x

end Crown

end A156.Sign

end

-- ShrincsGolfCandidate.SignerCrownFields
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
namespace Crown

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


variable {result : Openings} {w₀ w₁ w₂ w₃ : Pick}

attribute [local irreducible] play eval upper HT.bank HT.preRow HT.side HT.atRow HT.number
  HT.saved HT.record HT.outgoing HT.tableTop Turn.pieces wotsChains ownerOpening Wire.value

def lastAt := Corridor.base+32*36

structure Ready (s : MachineState) (d : Draw) (o : Openings) : Prop where
  fields : LoadedAt s d
  chains : Tape s output (joinedChains o)
  count : (joinedChains o).length=132
  siblings : Tape s Corridor.base (Wire.sentNodes o)
  size : (Wire.sentNodes o).length=36
  first : ∀ l, Cell s (goalAt d.pos l) (Wire.first o l)
  small : ∀ l, (Wire.first o l).toNat < 156*2^120
  last : Cell s lastAt (Wire.last o)
  short : (Wire.last o).toNat < 156*2^120
  head : rd s (nonceAt 0)=w o.fts.nonce
  limit : o.fts.nonce < R 4
  nonce : ∀ l, rd s (nonceAt (l.val+1))=w (Wire.rowAt o l).nonce
  max : ∀ l, (Wire.rowAt o l).nonce < R l.val

theorem small (p : HT.Legal h key draw witness pick₀ pick₁ pick₂ pick₃) (l : Layer) :
    (Wire.first (HT.outgoing h key draw witness pick₀ pick₁ pick₂ pick₃) l).toNat < 156*2^120:=by
  obtain ⟨a,b,c,e⟩:=p.certs
  have ok:=HT.first_small h key draw.pos l
  rcases HT.four_layers l with rfl|rfl|rfl|rfl
  · rw [a.side,HT.side,HT.bank];exact ok
  · rw [b.side,HT.side,HT.bank];exact ok
  · rw [c.side,HT.side,HT.bank];exact ok
  · rw [e.side,HT.side,HT.bank];exact ok

theorem ready (p : Closed h key draw witness pick₀ pick₁ pick₂ pick₃ s) :
    Ready s draw (HT.outgoing h key draw witness pick₀ pick₁ pick₂ pick₃):=by
  obtain ⟨a,b,c,e⟩:=p.legal.certs
  obtain ⟨u,v⟩:=split_last p.legal.paths (paths p)
  refine ⟨p.fields,row_tape p,chain_len p.legal.chains,u,Wire.slots p.legal.paths,goal p,
    small p.legal,v,p.legal.last.2,?_,?_,?_,?_⟩
  · rw [head];exact p.zero.path.nonce
  · rw [head]
    exact (A156.Fts.validPick_openPair_bounds p.zero.legal.owner draw.owner.val).2.1
  · intro l
    rcases HT.four_layers l with rfl|rfl|rfl|rfl
    · rw [a.field];exact p.one.path.nonce
    · rw [b.field];exact p.two.path.nonce
    · rw [c.field];exact p.three.path.nonce
    · rw [e.field];exact p.last.nonce
  · intro l
    rcases HT.four_layers l with rfl|rfl|rfl|rfl
    · rw [a.field];exact a.right.bounds.2.1
    · rw [b.field];exact b.right.bounds.2.1
    · rw [c.field];exact c.right.bounds.2.1
    · rw [e.field];exact e.right.bounds.2.1

theorem run (a : Env h key draw witness addr s)
    (b : Bundle h key draw pick₀ pick₁ pick₂ pick₃ s) (ok : HT.topGood h key witness) :
    ∃ t, Covers h code s t payment (play h (upper key draw.pos.f3.val).run).1 ∧
      Stable s t ∧ Ready t draw (HT.outgoing h key draw witness pick₀ pick₁ pick₂ pick₃):=by
  obtain ⟨t,v,e,r⟩:=produce a b ok
  exact ⟨t,v,e,ready r⟩

end Crown

end A156.Sign

end

-- ShrincsGolfCandidate.SignerMillMath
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
open A156.Codec (CodecValue Slot)
open A156.CodecMachine (expectedRank radixFold trailerFold)
namespace Mill

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {nd : Node} {p₀ : Position} {value : CodecValue} {result : Openings}
    {draw : Draw} {salt : Salt} {level : Layer} {part : Slot} {mult cin cout : Nat}
    {s₀ s₁ : MachineState} {src dst hi lo : Nat}


def words (s : MachineState) (a : Nat) : Nat → Nat
  | 0=>0
  | n+1=>(rd s a).toNat+2^64*words s (a+8) n

theorem words_copy (e : Same s t a (a+8*n)) : words t a n=words s a n:=by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [words,words,e a le_rfl (by omega),ih (e.sub (by omega) (by omega))]

theorem cleared (e : ∀ j, j<n → rd s (p+8*j)=0) :
    words s p n=0:=by
  induction n generalizing p with
  | zero=>rfl
  | succ n ih=>
    have eq : rd s p=0:=e 0 (by omega)
    rw [words,eq,ih (p:=p+8),Nat.mul_zero,Nat.add_zero]
    · rfl
    · intro j hj
      rw [show p+8+8*j=p+8*(j+1) by omega,e (j+1) (by omega)]

def flag (x y : Word) : Word := if BitVec.ult x y then 1 else 0

theorem carry (h : y<2^64) :
    w (x/2^64)+flag (w (x+y)) (w x) = w ((x+y)/2^64):=by
  have h₀ : (0:Word)=w 0:=rfl
  have h₁ : (1:Word)=w 1:=rfl
  unfold flag
  simp only [BitVec.ult_eq_decide,decide_eq_true_eq,
    show ∀ k, (w k).toNat=k%2^64 from fun _=>rfl]
  split
  · rw [h₁,w_add];exact congrArg w (by omega)
  · rw [h₀,w_add];exact congrArg w (by omega)

theorem product (a : Word) (g : mult < 2^64) (f : cin < mult) :
    a*w mult+w cin=w (a.toNat*mult+cin) ∧
    rv64_mulhu a (w mult)+flag (a*w mult+w cin) (a*w mult)=w ((a.toNat*mult+cin)/2^64) ∧
    (a.toNat*mult+cin)/2^64 < mult:=by
  have e : a=w a.toNat:=Unpack.nat_word rfl
  have q : a.toNat < 2^64:=a.isLt
  have k : a*w mult=w (a.toNat*mult):=by rw [← w_mul,← e]
  have t : rv64_mulhu a (w mult)=w (a.toNat*mult/2^64):=by
    rw [← Ranker.mul_upper q g,← e]
  rw [k,t,w_add]
  refine ⟨rfl,carry (by omega),Nat.div_lt_of_lt_mul ?_⟩
  have l:=Nat.mul_le_mul_right mult q
  rw [Nat.succ_mul] at l
  omega

theorem combined (a b mult cin rest dest cout k : Nat)
    (cell : b=(a*mult+cin)%2^64)
    (tail : dest + 2^(64*k)*cout=rest*mult+(a*mult+cin)/2^64) :
    b+2^64*dest+2^(64*(k+1))*cout=(a+2^64*rest)*mult+cin:=by
  rw [cell,Nat.mul_succ,Nat.add_comm (64*k),Nat.pow_add,Nat.mul_assoc _ _ cout,
    Nat.add_assoc,← Nat.mul_add,tail,Nat.add_mul,Nat.mul_assoc]
  generalize a*mult=z
  rw [Nat.mul_add]
  omega

end Mill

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
namespace ShortDebit

/-- Local three-word balance check for the serializer. The failure instruction
is decoded and charged, and has no memory or oracle effect. -/
def debit (n : Nat) : Code :=
  [.ADDI .x31 .x31 (BitVec.ofInt 12 (-↑n)), .BGE .x31 .x0 8, .EBREAK]

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

private theorem move (code : Located im i (debit n)) (hn : n ≤ 2048) (g : Nat) (z : Hash) :
    Path im z (place s i g) (charged s i g n) 1 0 0 := by
  have f := code.head (place s i g) rfl
  apply ordinary (h:=z) f
  change some (((place s i g).setReg .x31
    ((place s i g).getReg .x31 + signExtend12 (BitVec.ofInt 12 (-↑n)))).setPC
      ((place s i g).pc + 4)) = _
  rw [cash_place,rest_eq g n hn,pc_place,← addr_succ]
  unfold place charged
  simp only [MachineState.setReg,MachineState.setPC]
  congr 2
  funext reg
  split <;> simp_all

private theorem granted (code : Located im i (debit n)) (hn : n ≤ 2048)
    {g : Nat} (hg : g < 2^36) (enough : n ≤ g) (z : Hash) :
    Path im z (charged s i g n) (place s (i+3) (g-n)) 1 0 0 := by
  have f := code.tail.head (charged s i g n) rfl
  apply ordinary (h:=z) f
  have cmp : (rest g n).slt 0 = false := by rw [rest_sign g n hg hn, decide_eq_false (by omega)]
  change some (if ¬ (rest g n).slt 0 = true then
    (charged s i g n).setPC (addr (i+1) + signExtend13 8)
    else (charged s i g n).setPC (addr (i+1)+4)) = _
  rw [if_pos (by simp only [cmp, Bool.false_eq_true, not_false_eq_true])]
  have jump : addr (i+1) + signExtend13 8 = addr (i+3) := (addr_skip (i+1) 2).symm
  rw [jump,charged,rest_nonneg g n enough]
  rfl

private theorem fail_step (f : fetch im s = some (.base .EBREAK)) :
    Halt im h s .failure s 1 0 0 := by
  intro fuel hle
  cases fuel with
  | zero => omega
  | succ l =>
    refine ⟨1,Nat.le_refl _,?_⟩
    simp [view,execute,f,ordinaryStep,log_pure,evalWithAnswerFn_pure]

private theorem denied (code : Located im i (debit n)) (hn : n ≤ 2048)
    {g : Nat} (hg : g < 2^36) (low : g < n) (z : Hash) (s : MachineState) :
    ∃ t, Halt im z (place s i g) .failure t 3 0 0 := by
  let f := (charged s i g n).setPC (addr (i+2))
  have q : Path im z (charged s i g n) f 1 0 0 := by
    apply ordinary (code.tail.head (charged s i g n) rfl)
    have cmp : (rest g n).slt 0 = true := by rw [rest_sign g n hg hn, decide_eq_true low]
    change some (if ¬ (rest g n).slt 0 = true then
      (charged s i g n).setPC (addr (i+1)+signExtend13 8)
      else (charged s i g n).setPC (addr (i+1)+4)) = _
    rw [if_neg (not_not.mpr cmp), ← addr_succ]
  have stop : Halt im z f .failure f 1 0 0 :=
    fail_step (code.tail.tail.head f rfl)
  exact ⟨_, ((move code hn g z).join q).close stop⟩

theorem run_debit (hn : n ≤ 2048) (price : q+2 ≤ p+n) :
    Runs h (debit n) s s p q n 0 0 := by
  intro im i code g hg
  by_cases hng : n ≤ g
  · exact .inl ⟨g-n,2,by omega,by omega,by omega,
      (move code hn g h).join (granted code hn hg hng h)⟩
  · have low : g < n := by omega
    obtain ⟨t,stop⟩ := denied code hn hg low h s
    exact .inr ⟨low,t,0,0,Nat.le_refl _,Nat.le_refl _,stop.relax (by omega)⟩

def reserve (a : Pack) (n : Nat) : Code := debit n ++ a.code

theorem run_reserve {s : MachineState} {a : Pack} {n p q : Nat} (h : Hash)
    (ok : a.ok s) (small : n ≤ 2048) (fits : a.cost + q + 2 ≤ p + n) :
    Runs h (reserve a n) s (a.next s) p q n 0 0 :=
  Runs.seq (run_debit small fits) (a.run h s ok _)

end ShortDebit

end A156.Sign
end

-- ShrincsGolfCandidate.SignerMillAdvance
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
open A156.Codec (CodecValue Slot)
open A156.CodecMachine (expectedRank radixFold trailerFold)
namespace Mill

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {nd : Node} {p₀ : Position} {value : CodecValue} {result : Openings}
    {draw : Draw} {salt : Salt} {level : Layer} {part : Slot} {mult cin cout : Nat}
    {s₀ s₁ : MachineState} {src dst hi lo : Nat}


def bump := many [fetch .x14 .x10 0,binary .MUL .x15 .x14 .x12,binary .MULHU .x16 .x14 .x12,
  binary .ADD .x17 .x15 .x13,binary .SLTU .x18 .x17 .x15,binary .ADD .x13 .x16 .x18,
  store .eight .x10 .x17 0,immediate .ADDI .x10 .x10 8,immediate .ADDI .x11 .x11 (-1)]

/-- The body pays for its own test and back edge. -/
def sweep := untilTrue Clear.done (ShortDebit.reserve bump 19)
def spill (a m c : Nat) := (a*m+c)/2^64

structure Input (s : MachineState) (p n m c : Nat) : Prop extends Clear.Input s p n where
  fac : s.getReg .x12 = w m
  digit : s.getReg .x13 = w c
  fit : m < 2^64
  bound : c < m

theorem advance (h : Hash) (a : Input s p (n+1) mult cin) :
    let t:=bump.next s
    Runs h (ShortDebit.reserve bump 19) s t 0 2 19 0 0 ∧ Local s t p (p+8) ∧
    (rd t p).toNat=((rd s p).toNat*mult+cin)%2^64 ∧
    Input t (p+8) n mult (spill (rd s p).toNat mult cin) := by
  have l:=a.full;have k:=a.aligned
  have valid:=access (show p+8 ≤ 2^24 by omega) k
  have ok : bump.ok s:=by
    change 
      accessValid (s.getReg .x10 + w 0) 8 = true ∧ True ∧ True ∧ True ∧ True ∧ True ∧ 
      accessValid (s.getReg .x10 + w 0) 8 = true ∧ True ∧ True ∧ True
    simp only [a.addr,w_add,Nat.add_zero,valid,true_and]
  have e : (bump.next s).getReg .x10 = (s.getReg .x10 + w 8) ∧
    (bump.next s).getReg .x11 = (s.getReg .x11 + signExtend12 (-1)) ∧
    (bump.next s).getReg .x12 = s.getReg .x12 ∧
    (bump.next s).getReg .x13 = ((rv64_mulhu (s.getMem (s.getReg .x10 + w 0)) (s.getReg .x12)) + (if BitVec.ult (((s.getMem (s.getReg .x10 + w 0) * s.getReg .x12) + s.getReg .x13)) ((s.getMem (s.getReg .x10 + w 0) * s.getReg .x12)) then (1:Word) else 0)) :=
    ⟨rfl,rfl,rfl,rfl⟩
  simp only [a.addr,a.left,a.fac,a.digit,w_add,Nat.add_zero,as_rd] at e
  obtain ⟨r10,r11,r12,r13⟩ := e

  obtain ⟨low,high,b⟩:=product (rd s p) a.fit a.bound
  have eq (i : Nat) : rd (bump.next s) i=rd (wr s p (w ((rd s p).toNat*mult+cin))) i:=by
    change rd (s.setMem (s.getReg .x10 + w 0) (((s.getMem (s.getReg .x10 + w 0) * s.getReg .x12) + s.getReg .x13))) i=_
    simp only [a.addr,a.fac,a.digit,w_add,Nat.add_zero,as_rd,low]
    rfl
  refine ⟨ShortDebit.run_reserve (a:=bump) (p:=0) (q:=2) (n:=19) h ok (by decide) (by decide),?_,?_,⟨r10,?_,by omega,by omega⟩,
    r12,r13.trans high,a.fit,b⟩
  · intro i hi h
    rw [eq];exact Local.write (by omega) le_rfl (by omega) _ hi h
  · rw [eq,rd_here];rfl
  · rw [r11,Layout.dec_one _ (by omega),Nat.add_sub_cancel]

end Mill

end A156.Sign

end

-- ShrincsGolfCandidate.SignerMillSweep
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
open A156.Codec (CodecValue Slot)
open A156.CodecMachine (expectedRank radixFold trailerFold)
namespace Mill

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {nd : Node} {p₀ : Position} {value : CodecValue} {result : Openings}
    {draw : Draw} {salt : Salt} {level : Layer} {part : Slot} {mult cin cout : Nat}
    {s₀ s₁ : MachineState} {src dst hi lo : Nat}


def Output (s t : MachineState) (p n m c : Nat) :=
  Local s t p (p+8*n) ∧ ∃ z,words t p n+2^(64*n)*z=words s p n*m+c

theorem prepend (lim : p+8*(n+1) ≤ 2^24) (x : Local s t p (p+8))
    (w : (rd t p).toNat=((rd s p).toNat*mult+cin)%2^64)
    (a : Output t u (p+8) n mult (spill (rd s p).toNat mult cin)) :
    Output s u p (n+1) mult cin:=by
  obtain ⟨m,z,k⟩:=a
  have j : words t (p+8) n=words s (p+8) n:=
    words_copy (fun i l b=>x _ (by omega) (.inr l))
  rw [j] at k
  refine ⟨(x.widen le_rfl (by omega)).trans (m.widen (by omega) (by omega)),z,?_⟩
  rw [words,words,m _ (by omega) (.inl (by omega))]
  exact combined _ _ _ _ _ _ _ _ w k

theorem sweep_run (h : Hash) (a : Input s p (n+1) mult cin) :
    ∃ t, Exec h sweep s t (19*(n+1)) 0 0 ∧ Output s t p (n+1) mult cin:=by
  induction n generalizing s p cin with
  | zero =>
    obtain ⟨r,m,y,e⟩:=advance h a
    have last : Runs h (ShortDebit.reserve bump 19) s (bump.next s) 0 1 19 0 0 :=
      r.weaken le_rfl (by decide) le_rfl
    refine ⟨_,until_done (q:=0) last ((Clear.done_iff e.toInput).mpr rfl),prepend a.full m y ?_⟩
    exact ⟨.refl,spill (rd s p).toNat mult cin,by simp only [words,Nat.zero_mul,
      Nat.mul_zero,pow_zero,Nat.one_mul]⟩
  | succ k ih =>
    obtain ⟨r,m,y,e⟩:=advance h a
    obtain ⟨t,u,f⟩:=ih e
    have no:=Bool.eq_false_iff.mpr (mt (Clear.done_iff e.toInput).mp (by omega))
    have again : Exec h sweep s t (19+19*(k+1)) 0 0 :=
      until_more (q:=0) (l:=ShortDebit.reserve bump 19) (by decide) r no u
    exact ⟨_,again.relax (by omega),prepend a.full m y f⟩

def setPtr:=many [li .x10 80,li .x11 344]
def start:=setPtr.reserve 4
def digit:=start ++ sweep
def zero:=start ++ Clear.clear
def stop:=(li .x10 0).reserve 3

theorem set_ptr (h : Hash) (s : MachineState) :
    let t:=setPtr.next s
    Exec h start s t 4 0 0 ∧ Clear.Input t 80 344 ∧
      t.getReg .x12=s.getReg .x12 ∧ t.getReg .x13=s.getReg .x13 ∧
      (∀ i,rd t i=rd s i) := by
  exact ⟨Pack.exec (v:=setPtr) h (by exact ⟨trivial,trivial,trivial⟩) (by decide) (by decide),
    ⟨rfl,rfl,by decide,by decide⟩,rfl,rfl,fun _=>rfl⟩

end Mill

end A156.Sign

end

-- ShrincsGolfCandidate.SignerMillBytes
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
open A156.Codec (CodecValue Slot)
open A156.CodecMachine (expectedRank radixFold trailerFold)
namespace Mill

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {nd : Node} {p₀ : Position} {value : CodecValue} {result : Openings}
    {draw : Draw} {salt : Salt} {level : Layer} {part : Slot} {mult cin cout : Nat}
    {s₀ s₁ : MachineState} {src dst hi lo : Nat}


def Holds (s : MachineState) (x : Nat) := ∃ z, words s 80 344+2^(64*344)*z=x

theorem same_bit (x y j i : Nat) (b : i<j) :
    (x+2^j*y).testBit i=x.testBit i:=by
  have e : (x+2^j*y)%2^j=x%2^j:=Nat.add_mul_mod_self_left .. 
  have g:=congrArg (fun a : Nat=>a.testBit i) e
  simpa only [Nat.testBit_mod_two_pow,b,decide_true,Bool.true_and] using g

theorem limb (s : MachineState) (a n i : Nat) (g : i < 64*n) :
    (words s a n).testBit i=(rd s (a+8*(i/64))).getLsbD (i%64):=by
  induction n generalizing a i with
  | zero=>omega
  | succ n ih =>
    rw [words]
    by_cases b : i < 64
    · rw [same_bit _ _ _ _ b,Nat.div_eq_of_lt b,Nat.mod_eq_of_lt b,Nat.mul_zero,Nat.add_zero]
      rfl
    · have e : 8*(i/64)=8+8*((i-64)/64):=by omega
      have d : i%64=(i-64)%64:=by omega
      have rem : (rd s a).toNat < 2^64:=(rd s a).isLt
      conv => lhs;arg 2;rw [← Nat.sub_add_cancel (show 64 ≤ i by omega)]
      rw [Nat.testBit_add,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt rem,
        Nat.zero_add,ih _ _ (by omega),e,d,Nat.add_assoc]

theorem buffer (s : MachineState) (i : Nat) (e : i < 8*2747) :
    (readBuffer s 80 2747).getLsbD i=(words s 80 344).testBit i:=by
  have eq:=A156.KeyBytes.getByte_aligned_eq s (w 80) (by decide) (i/64) ((i/8)%8)
    (by omega) (by rw [w_nat (by decide)];omega)
  rw [w_nat (by decide),show 8*(i/64)+i/8%8=i/8 by omega] at eq
  rw [A156.KeyBytes.readBuffer_getLsbD _ _ _ _ e,eq,A156.KeyBytes.extractByte_getLsbD,
    limb s _ _ _ (by omega),show i/8%8*8+i%8=i%64 by omega,decide_eq_true (by omega),
    Bool.true_and]
  change (s.getMem (w 80+w (8*(i/64)))).getLsbD _=_
  rw [w_add];rfl

theorem out (a : Holds s x) : readBuffer s 80 2747=BitVec.ofNat (8*2747) x:=by
  obtain ⟨z,rfl⟩:=a
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i e
  rw [buffer s i e,BitVec.getLsbD_ofNat,decide_eq_true e,Bool.true_and,
    same_bit _ _ _ _ (by omega)]

theorem exact_bytes (v : CodecValue) (a : Holds s (expectedRank v)) :
    readBuffer s 80 2747=A156.Codec.encode v:=by
  rw [out a,← A156.CodecMachine.rank_wireView_put]
  rfl

end Mill

end A156.Sign

end

-- ShrincsGolfCandidate.SignerMillAction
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
open A156.Codec (CodecValue Slot)
open A156.CodecMachine (expectedRank radixFold trailerFold)
namespace Mill

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {nd : Node} {p₀ : Position} {value : CodecValue} {result : Openings}
    {draw : Draw} {salt : Salt} {level : Layer} {part : Slot} {mult cin cout : Nat}
    {s₀ s₁ : MachineState} {src dst hi lo : Nat}


abbrev Frame (s t : MachineState) := Local s t 80 2832

def scale (d m : Nat) (x : Nat):=d+m*x

def Action (src : MachineState) (l : Code) (c : Nat) (f : Nat→Nat) :=
  ∀ (h : Hash) {s : MachineState} {v : Nat}, Frame src s → Holds s v →
    ∃ t, Exec h l s t c 0 0 ∧ Frame src t ∧ Holds t (f v)

variable {f g : Nat→Nat}
theorem Action.idle : Action s [] 0 id:=fun _ _ _ e a=>⟨_,.nil,e,a⟩

theorem Action.seq (a : Action s l c f) (b : Action s l' d g) :
    Action s (l++l') (c+d) (g ∘ f):=by
  intro h t x e y
  obtain ⟨u,r,i,k⟩:=a h e y
  obtain ⟨v,p,j,w⟩:=b h i k
  exact ⟨v,r.pre p,j,w⟩

theorem Action.adjust (a : Action s l c f) (b : c ≤ d) (k : ∀ x, f x=g x) :
    Action s l d g:=by
  intro h t x e y
  obtain ⟨u,r,i,q⟩:=a h e y
  rw [← k]
  exact ⟨u,r.relax b,i,q⟩

theorem Action.relax (a : Action s l c f) (b : c ≤ d) :
    Action s l d f:=a.adjust b (fun _=>rfl)

theorem zero_run (h : Hash) (s : MachineState) :
    ∃ t, Exec h zero s t 3104 0 0 ∧ Frame s t ∧ Holds t 0:=by
  obtain ⟨r,e,_,_,m⟩:=set_ptr h s
  obtain ⟨t,x,y⟩:=Clear.run h e
  have k : Frame s (setPtr.next s):=fun i _ _=>m i
  refine ⟨t,r.pre x,k.trans y.loc,0,?_⟩
  rw [cleared y.clear,Nat.mul_zero,Nat.add_zero]

theorem save (f : Holds s x) (b : Output s t 80 344 mult cin) :
    Holds t (scale cin mult x):=by
  obtain ⟨z,rfl⟩:=f
  obtain ⟨k,y⟩:=b.2
  refine ⟨k+z*mult,?_⟩
  rw [Nat.mul_add,← Nat.add_assoc,y,scale,Nat.mul_comm mult _,Nat.add_mul,
    Nat.mul_assoc _ z mult, Nat.add_comm _ cin,Nat.add_assoc]

theorem digit_run (h : Hash) (r : s.getReg .x12=w mult) (d : s.getReg .x13=w cin)
    (g : mult < 2^64) (k : cin < mult) (b : Holds s x) :
    ∃ t, Exec h digit s t 7228 0 0 ∧ Frame s t ∧ Holds t (scale cin mult x):=by
  obtain ⟨q,e,f,y,m⟩:=set_ptr h s
  obtain ⟨t,j,z⟩:=sweep_run (n:=343) h ⟨e,f.trans r,y.trans d,g,k⟩
  have eq : words (setPtr.next s) 80 344=words s 80 344:=words_copy (fun i _ _=>m i)
  have k : Frame s (setPtr.next s):=fun i _ _=>m i
  exact ⟨t,(q.pre j).relax (by decide),k.trans z.1,save (by unfold Holds;rw [eq];exact b) z⟩

/-- Two cycles for the pointer pair are already available at entry. -/
def prepaidDigit := setPtr.code ++ sweep

theorem prepaid_run (h : Hash) (r : s.getReg .x12=w mult) (d : s.getReg .x13=w cin)
    (g : mult < 2^64) (k : cin < mult) (b : Holds s x) :
    ∃ t, Runs h prepaidDigit s t 2 0 6536 0 0 ∧ Frame s t ∧ Holds t (scale cin mult x):=by
  obtain ⟨_,e,f,y,m⟩:=set_ptr h s
  have q : Runs h setPtr.code s (setPtr.next s) 2 0 0 0 0 :=
    setPtr.run h s ⟨trivial,trivial,trivial⟩ 0
  obtain ⟨t,j,z⟩:=sweep_run (n:=343) h ⟨e,f.trans r,y.trans d,g,k⟩
  have eq : words (setPtr.next s) 80 344=words s 80 344:=words_copy (fun i _ _=>m i)
  have loc : Frame s (setPtr.next s):=fun i _ _=>m i
  exact ⟨t,q.pre j,loc.trans z.1,save (by unfold Holds;rw [eq];exact b) z⟩

theorem prepaid_checked : Checked prepaidDigit 34:=by
  unfold Checked;decide +kernel

def Prepare (src : MachineState) (l : Code) (c mult cin : Nat) :=
  ∀ (h : Hash) {s : MachineState}, Frame src s →
    ∃ t, Exec h l s t c 0 0 ∧ (∀ i,rd t i=rd s i) ∧
      t.getReg .x12=w mult ∧ t.getReg .x13=w cin

theorem Prepare.action (a : Prepare s l c mult cin) (g : mult < 2^64) (k : cin < mult) :
    Action s (l++digit) (c+7228) (scale cin mult):=by
  intro h t x f b
  obtain ⟨u,r,e,m,d⟩:=a h f
  have eq : words u 80 344=words t 80 344:=words_copy (fun i _ _=>e i)
  have q : Frame t u:=fun i _ _=>e i
  obtain ⟨v,p,i,z⟩:=digit_run (x:=x) h m d g k (by unfold Holds;rw [eq];exact b)
  exact ⟨v,r.pre p,(f.trans q).trans i,z⟩

theorem checked : Checked zero 45 ∧ Checked digit 34 ∧ Checked stop 6:=by
  unfold Checked;decide +kernel

end Mill

end A156.Sign

end

-- ShrincsGolfCandidate.SignerMillAll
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
open A156.Codec (CodecValue Slot)
open A156.CodecMachine (expectedRank radixFold trailerFold)
namespace Mill

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {nd : Node} {p₀ : Position} {value : CodecValue} {result : Openings}
    {draw : Draw} {salt : Salt} {level : Layer} {part : Slot} {mult cin cout : Nat}
    {s₀ s₁ : MachineState} {src dst hi lo : Nat}


def compute (l : Code) := zero ++ l ++ stop

theorem stop_run (h : Hash) (s : MachineState) :
    ∃ t, Exec h stop s t 3 0 0 ∧ t.getReg .x10=0 ∧ ∀ i, rd t i=rd s i:=
  ⟨_,Pack.exec (v:=li .x10 0) h trivial (by decide) (by decide),rfl,fun _=>rfl⟩

theorem run {f : Nat→Nat} (h : Hash) (a : Action s l c f)
    (e : f 0=expectedRank value) :
    ∃ t, Exec h (compute l) s t (3104+c+3) 0 0 ∧ t.getReg .x10=0 ∧
      readBuffer t 80 2747=A156.Codec.encode value := by
  obtain ⟨u,r,m,y⟩:=zero_run h s
  obtain ⟨v,p,_,q⟩:=a h m y
  obtain ⟨t,z,k,b⟩:=stop_run h v
  have eq : words t 80 344=words v 80 344:=words_copy (fun i _ _=>b i)
  rw [e] at q
  refine ⟨t,(r.pre p).pre z,k,exact_bytes _ ?_⟩
  unfold Holds;rw [eq];exact q

theorem compute_ok (a : Checked l n) : Checked (compute l) (45+n+6):=
  (checked.1.append a).append checked.2.2

theorem pair (a : Action s l c (scale x m)) (b : Action s l' d (scale y n)) :
    Action s (l++l') (c+d) (scale (y+n*x) (n*m)):=by
  refine (a.seq b).adjust le_rfl ?_
  intro v
  simp only [Function.comp_apply,scale,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

theorem cut (a : Action s l c (scale (x/2^i) (2^j)))
    (b : Action s l' d (scale (x%2^i) (2^i))) :
    Action s (l++l') (c+d) (scale x (2^(i+j))):=by
  have k:=pair a b
  rw [Nat.mod_add_div,← Nat.pow_add] at k
  exact k

theorem triple (a : Action s l c (scale (x/2^i/2^j) (2^k)))
    (b : Action s l' d (scale (x/2^i%2^j) (2^j)))
    {l'' : Code} (q : Action s l'' r (scale (x%2^i) (2^i))) :
    Action s (l++l'++l'') (c+d+r) (scale x (2^(i+(j+k)))):=cut (cut a b) q

end Mill

end A156.Sign

end

-- ShrincsGolfCandidate.SignerFeedRead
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
open A156.Codec (CodecValue Slot)
open A156.CodecMachine (expectedRank radixFold trailerFold)
open Mill (Frame Action scale Prepare)
open A156.ScanRefine (saltLo saltHi)
open Compress (low highPart)
namespace Feed

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {nd : Node} {p₀ : Position} {value : CodecValue} {result : Openings}
    {draw : Draw} {salt : Salt} {level : Layer} {part : Slot} {mult cin cout : Nat}
    {s₀ s₁ : MachineState} {src dst hi lo : Nat}


variable {z₀ z₁ z₂ : Word} {α : Type} {bits offset : Nat} {pack : Pack}

def Read (src : MachineState) (l : Code) (c : Nat) (x y z : Word) :=
  ∀ (h : Hash) {s : MachineState}, Frame src s →
    ∃ t, Runs h l s t 0 10 (c+10) 0 0 ∧ (∀ i,rd t i=rd s i) ∧
      t.getReg .x5=x ∧ t.getReg .x6=y ∧ t.getReg .x7=z

def NodeAt (s : MachineState) (l : Code) (c x : Nat):=
  Read s l c (w x) (w (x/2^64)) (w (x/2^128))

def Pointed (src : MachineState) (l : Code) (c p : Nat) :=
  ∀ (h : Hash) {s : MachineState}, Frame src s →
    ∃ t, Runs h l s t 0 13 (c+15) 0 0 ∧ (∀ i,rd t i=rd s i) ∧ t.getReg .x24=w p

def Room (p : Nat):=2832≤p ∧ p+24≤2^24 ∧ p%8=0

def loadThree := many [fetch .x5 .x24 0,fetch .x6 .x24 8,fetch .x7 .x24 16]

/-- Round the high part up when the signed ADDI operand is negative. -/
def pair24 (p : Nat) : Pack :=
  (Pack.high .x24 (BitVec.ofNat 20 ((p+2048)/4096))).seq
    (immediate .ADDI .x24 .x24 (BitVec.ofNat 12 p))

def point (p : Nat):=ShortDebit.reserve (pair24 p) 20
def direct (p : Nat):=point p ++ loadThree.code

def value24 (p : Nat) : Word := ((pair24 p).next initialMachine).getReg .x24

theorem literal_point (e : value24 p=w p) : Pointed s (point p) 5 p:=by
  intro h t _
  exact ⟨_,ShortDebit.run_reserve (a:=pair24 p) (p:=0) (q:=13) (n:=20) h
    ⟨trivial,trivial⟩ (by decide) (show 17≤20 by decide),fun _=>rfl,e⟩

theorem load_run (h : Hash) (a : s.getReg .x24=w p) (k : Room p) :
    let t:=loadThree.next s
    Runs h loadThree.code s t 13 10 0 0 0 ∧ (∀ i,rd t i=rd s i) ∧
      t.getReg .x5=rd s p ∧ t.getReg .x6=rd s (p+8) ∧ t.getReg .x7=rd s (p+16):=by
  unfold Room at k
  have ok : loadThree.ok s:=by
    change 
      accessValid (s.getReg .x24 + w 0) 8 = true ∧ 
      accessValid (s.getReg .x24 + w 8) 8 = true ∧ 
      accessValid (s.getReg .x24 + w 16) 8 = true ∧ True
    simp only [a,w_add,and_true]
    exact ⟨access (by omega) (by omega),access (by omega) (by omega),access (by omega) (by omega)⟩
  have e : (loadThree.next s).getReg .x5 = s.getMem (s.getReg .x24 + w 0) ∧
    (loadThree.next s).getReg .x6 = s.getMem (s.getReg .x24 + w 8) ∧
    (loadThree.next s).getReg .x7 = s.getMem (s.getReg .x24 + w 16) :=
    ⟨rfl,rfl,rfl⟩
  simp only [a,w_add,Nat.add_zero,as_rd] at e
  obtain ⟨r5,r6,r7⟩ := e

  exact ⟨loadThree.run h s ok 10,fun _=>rfl,r5,r6,r7⟩

theorem Pointed.read (a : Pointed s l c p) (k : Room p) :
    Read s (l++loadThree.code) (c+5) (rd s p) (rd s (p+8)) (rd s (p+16)):=by
  intro h t e
  obtain ⟨u,r,m,z⟩:=a h e
  obtain ⟨j,f,x,y,b⟩:=load_run h z k
  have eq (i : Nat) (left : p ≤ i) (right : i≤p+16) : rd u i=rd s i:=by
    unfold Room at k
    exact (m i).trans (e i (by omega) (by omega))
  exact ⟨_,r.post j,fun i=>(f i).trans (m i),x.trans (eq _ le_rfl (by omega)),
    y.trans (eq _ (by omega) (by omega)),b.trans (eq _ (by omega) le_rfl)⟩

theorem w_mod (x : Nat) : w (x%2^64)=w x:=by
  apply BitVec.eq_of_toNat_eq
  rw [w,w,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_mod]

theorem Pointed.cell (a : Pointed s l c p) (k : 2832≤p) (v : Cell s p nd) :
    NodeAt s (l++loadThree.code) (c+5) nd.toNat:=by
  have lim:=v.before
  have e : Heap.start≤2^24:=by decide
  have b:=a.read ⟨k,by omega,v.words.aligned⟩
  rw [v.words.lo,v.words.hi,v.top,low,highPart,Dir.low,Dir.high,w_mod] at b
  exact b

end Feed

end A156.Sign

end

