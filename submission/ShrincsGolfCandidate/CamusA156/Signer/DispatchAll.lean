-- SPDX-License-Identifier: Apache-2.0
-- Modified by zachfeemster-create from Layr-Labs/shrincs.golf c4f673a5.
-- Counted prefix and ring metadata passes, with adjusted program size proofs.
import ShrincsGolfCandidate.CamusA156.Signer.DispatchMux
-- ShrincsGolfCandidate.SignerDispatchMarker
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
namespace Dispatch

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

variable {cs : Layer → Code} {widths : Layer → Nat} {x₀ x₁ x₂ x₃ : Code} {mx skipAt : Nat}

def marker := 324608
def markEnd := marker+8
def save := many [li .x12 1,li .x13 2,literal .x14 marker,store .eight .x14 .x11 0]
def loadIndex := many [li .x12 1,li .x13 2,literal .x14 marker,fetch .x11 .x14 0]

theorem marker_bounds : Corridor.base ≤ Corridor.after ∧ Corridor.after ≤ Corridor.nonceEnd ∧
    Corridor.nonceEnd ≤ Reveal.buffer ∧ Reveal.buffer ≤ Reveal.limitAt ∧ Reveal.limitAt ≤ marker ∧
    marker < markEnd ∧ markEnd≤327680 ∧ 327680 ≤ metaBase ∧ metaBase ≤ params ∧ params ≤ paramsEnd ∧ paramsEnd ≤ pool ∧
    pool ≤ 851968 ∧ 851968<2^64:=by decide

theorem save_run (h : Hash) (a : s.getReg .x11=w level.val) :
    let t:=save.next s
    Exec h (save.reserve 8) s t 8 0 0 ∧ Index t level ∧ t.getReg .x2=s.getReg .x2 ∧
      Local s t marker markEnd ∧ rd t marker=w level.val := by
  have ok : save.ok s:=by
    change True ∧ True ∧ True ∧ accessValid (w marker+w 0) 8=true ∧ True
    decide
  have m : ∀ i, rd (save.next s) i=rd (wr s marker (w level.val)) i:=by
    intro i
    change (s.setMem (w marker+w 0) (s.getReg .x11)).getMem (w i)=_
    rw [a,w_add,Nat.add_zero];rfl
  refine ⟨Pack.exec h ok (by decide) (by decide),⟨a,rfl,rfl⟩,rfl,?_,(m _).trans rd_here⟩
  intro i l k
  rw [m,rd_wr (by decide) l,if_neg]
  rintro rfl;exact absurd k (by decide)

theorem save_inputs (a : Env h key draw witness addr s) (b : Need h key draw.pos level value s)
    (x : t.getReg .x2=s.getReg .x2) (m : Local s t marker markEnd) :
    Env h key draw witness addr t ∧ Need h key draw.pos level value t := by
  have k:=marker_bounds
  have r:=Turn.cache_bounds (Frozen.lower level)
  have v:=Stable.write x m (by decide) (by decide)
  refine ⟨a.copy v (fun i l u=>m _ (by omega) (by omega)),?_⟩
  intro g
  exact ⟨(b g).1.copy (fun i l u=>m _ (by omega) (by omega)),
    (b g).2.copy (fun i l u=>m _ (by omega) (by omega))⟩

theorem read_run (h : Hash) (x : rd s marker=w level.val) :
    Exec h (loadIndex.reserve 8) s (loadIndex.next s) 8 0 0 ∧ Index (loadIndex.next s) level:=by
  have ok : loadIndex.ok s:=by
    change True ∧ True ∧ True ∧ accessValid (w marker+w 0) 8=true ∧ True
    decide
  exact ⟨Pack.exec h ok (by decide) (by decide),x,rfl,rfl⟩

theorem read_keep (s : MachineState) : Hunt.Keep s (loadIndex.next s):=by
  apply Hunt.Keep.of_local (s:=s) (t:=loadIndex.next s) _ (fun _ _ _=>rfl)
  intro r e;cases r <;> first | exact absurd e (by decide) | rfl

theorem read_outcome {x : Option Material} (p : Outcome h key p₀ level mat s x) :
    Outcome h key p₀ level mat (loadIndex.next s) x := by
  cases x with
  | none =>exact ⟨p.1,p.2⟩
  | some y =>
    obtain ⟨a,r,w,k⟩:=p
    have e:=read_keep s
    exact ⟨a,r,⟨⟨w.won.1,w.won.2.1,w.won.2.2.copy (fun _ _ _=>rfl)⟩,
      e.data w.data,e.mates w.mates,w.good,w.short,w.chosen⟩,k⟩

end Dispatch

end A156.Sign

end

-- ShrincsGolfCandidate.SignerDispatchFront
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
namespace Dispatch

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

variable {cs : Layer → Code} {widths : Layer → Nat} {x₀ x₁ x₂ x₃ : Code} {mx skipAt : Nat}

open Turn (build buildCost searchCost buildLog active found)

/-! Route only coordinates and arguments through the layer switches.
The sibling and row producers do identical work given those coordinates.
Reload the layer from the existing marker at each subsequent switch. -/
open Turn (Untouched Launched launchCode launchCost launchLog prefixLog)

def atThree : Cond := ⟨.ult,.x13,.x11,by decide,by decide⟩
def previous (l : Layer) := Passage.coords (Frozen.lower l)
def takeRow (l : Layer) := Reveal.program (Frozen.lower l)
def siblingCode := fork atThree [] (mux Passage.coords ++ Twin.pair)
def rowsCode := mux previous ++ Twin.produce
def fineCode := (rowsCode ++ loadIndex.reserve 8) ++ mux takeRow
def startCode := fork atZero (launchCode 0) fineCode
def shared := ((siblingCode ++ loadIndex.reserve 8) ++ startCode) ++
  (loadIndex.reserve 8 ++ mux Passage.arguments)
def front := ((save.reserve 8 ++ shared) ++ Entry.program) ++ loadIndex.reserve 8
def price (l : Layer) := 8+(80+buildCost l)+Turn.searchCost l+8

theorem little :
    Checked (mux Passage.coords) 204 ∧ Checked (mux previous) 204 ∧
    Checked (mux takeRow) 4424 ∧ Checked (mux Passage.arguments) 344 ∧
    Checked (loadIndex.reserve 8) 13 := by
  unfold Checked;decide +kernel

theorem sizes :
    Checked siblingCode 1800 ∧ Checked fineCode 6600 ∧ Checked startCode 41600 := by
  obtain ⟨a,b,c,_,f⟩:=little
  have g : Checked Twin.pair 1500:=by unfold Checked;decide +kernel
  have u : Checked [] 0:=⟨rfl,le_rfl⟩
  have v : Checked fineCode 6600:=(((b.append Turn.produce_ok).append f).append c).relax (by decide)
  exact ⟨(u.split (f:=atThree) (a.append g) (by decide +kernel)).relax (by decide),
    v,((Turn.launch_ok 0).split (f:=atZero) v (by decide +kernel)).relax (by decide)⟩

theorem frontSize : Checked shared 50324 := by
  obtain ⟨_,_,_,e,f⟩:=little
  exact (((sizes.1.append f).append sizes.2.2).append (f.append e)).relax (by decide)

theorem mux_ordinary (a : Index s level) (b : Checked (mux cs) mx) (k : mx ≤ 200000)
    (r : Exec h (cs level) s t n 0 0) : Exec h (mux cs) s t (12+n) 0 0:=
  (mux_run (cs:=cs) a (b.2.trans k) (Covers.nop r)).exec

attribute [local irreducible] play eval sibling rows HT.preRow HT.cached

theorem paired (p : Env h key draw witness addr s) (a : Index s level) :
    ∃ t, Covers h siblingCode s t (16+250426) (prefixLog h key draw.pos level) ∧
      Prepared h key draw witness addr level s t := by
  have y : atThree.read s=true ↔ level=3 := by
    change BitVec.ult (s.getReg .x13) (s.getReg .x11)=true ↔ _
    rw [a.layer,a.two]
    have : ∀ l : Layer, BitVec.ult (w 2) (w l.val)=true ↔ l=3:=by decide +kernel
    exact this _
  by_cases b : level=3
  · rw [prefixLog,if_pos b]
    have z : Covers h [] s s 0 [] := Covers.nop Exec.nil
    exact ⟨s,(Covers.yes (l':=mux Passage.coords ++ Twin.pair) (y.mpr b)
      (by decide +kernel) z).relax (by decide),.refl,p,.refl,fun k=>absurd b k⟩
  rw [prefixLog,if_neg b]
  obtain ⟨r,_,f,m,o⟩:=Passage.coords_run h p.fields level
  have r' := mux_ordinary a little.1 (by decide) r
  obtain ⟨t,q,x⟩:=Twin.pair_run h (o p.top.seed)
  have u:=Untouched.mem f m
  have v : Twin.Prior (Passage.setup s level) t level (leafAt draw.pos level)
      (preRow h key draw.pos level):=by rw [HT.preRow,eval];exact x
  obtain ⟨d,e,z⟩:=Turn.stable_side v
  exact ⟨t,Covers.no (l:=[]) (Bool.eq_false_iff.mpr (mt y.mp b)) (by decide) (Covers.pre r' q),
    u.stable.trans d,(u.env p).copy d z,
    (u.middle.sub le_rfl (by have :=Turn.cache_bounds level;have k : metaBase≤pool:=(by decide);omega)).trans e,
    fun _=>v.data⟩

theorem produce (a : Env h key draw witness addr s) (g : Index s level)
    (c : Cache s (Frozen.lower level) (preRow h key draw.pos (Frozen.lower level))) :
    let l:=Frozen.lower level
    ∃ t, Covers h rowsCode s t (39+(4+475711*(N l.val/4)))
      (play h (rows key l (treeAt draw.pos l) (preRow h key draw.pos l)).run).1 ∧
      Untouched s t ∧ Setup.Leaves l.val t ((HT.cached h key draw.pos l).map Row.node) ∧
      Reveal.RowData t l (atRow h key draw.pos l):=by
  let l:=Frozen.lower level
  have nz : l≠3:=(show ∀ i, Frozen.lower i≠3 by decide +kernel) level
  obtain ⟨r,_,e,m,f⟩:=Passage.coords_run h a.fields l
  have rp := mux_ordinary g little.2.1 (by decide) r
  have k : (preRow h key draw.pos l).lf=leafAt draw.pos l^^^1:=by
    rw [HT.preRow];exact Twin.sibling_index ..
  obtain ⟨t,q,w⟩:=Twin.produce_run h (f a.top.seed) (c.copy (fun i _ _=>m i)) k
  have y : Twin.Result (Passage.setup s l) t l (leafAt draw.pos l)
      (preRow h key draw.pos l) (HT.cached h key draw.pos l):=by
    rw [HT.cached,eval];exact w
  refine ⟨t,Covers.pre rp q,(Untouched.mem e m).trans (.rows y nz),y.leaf,?_⟩
  rw [← HT.cached_at]
  exact Reveal.RowData.of_rows y

theorem launched (a : Env h key draw witness addr s) (g : Index s level)
    (keep : rd s marker=w level.val) (k : Need h key draw.pos level value s) :
    ∃ t, Covers h startCode s t (36+launchCost level) (launchLog h key draw.pos level) ∧
      Launched h key draw witness addr level value s t:=by
  have test : atZero.read s=true ↔ level=0:=by
    change (s.getReg .x11==0)=true ↔ _
    rw [g.layer]
    have : ∀ l : Layer, (w l.val==0)=true ↔ l=0:=by decide +kernel
    exact this _
  by_cases b : level=0
  · subst level
    obtain ⟨t,r,z⟩:=Turn.launch_zero a value
    exact ⟨t,(Covers.yes (l':=fineCode) (test.mpr rfl)
      (by have :=sizes.2.1.2;omega) r).relax (by omega),z⟩
  obtain ⟨c,d⟩:=k b
  obtain ⟨u,r,e,x,z⟩:=produce a g c
  have mark : rd u marker=w level.val:=(e.middle _ (by decide) (by decide)).trans keep
  obtain ⟨read,idx⟩:=read_run h mark
  have gap : Untouched u (loadIndex.next u):=.mem rfl (fun _=>rfl)
  have w:=e.trans gap
  obtain ⟨t,q,f,m,y⟩:=Reveal.all h (d.copy (w.middle.sub (by decide) (by decide)))
    (z.copy (fun _ _ _=>rfl) (t:=loadIndex.next u))
  have copy := mux_ordinary idx little.2.2.1 (by decide) q
  have rows := ((r.post read).post copy)
  have no:=Bool.eq_false_iff.mpr (mt test.mp b)
  have path:=Covers.no (l:=launchCode 0) no
    (by have z : Checked (launchCode 0) 34900:=Turn.launch_ok 0;have := z.2;omega) rows
  simp only [launchCost,launchLog,if_neg b]
  exact ⟨t,path.relax (by omega),Turn.launched_rows a b w (fun j hj=>Ladder.cell_keep (x j hj) (fun _ _ _=>rfl)) f m y⟩

theorem front_ok : Checked front 113050:=by
  have a : Checked (save.reserve 8) 13:=by unfold Checked;decide +kernel
  have b : Checked (loadIndex.reserve 8) 13:=by unfold Checked;decide +kernel
  exact ((a.append frontSize).append Turn.matcher_ok).append b

attribute [local irreducible] HT.bank HT.side active Entry.program build
  Turn.pieces HT.storage Turn.launchLog Turn.prefixLog

structure Front (h : Hash) (k : Key) (d : Draw) (w : Pick) (addr : Nat)
    (l : Layer) (r : Nat) (s t : MachineState) : Prop where
  effect : Local s (save.next s) marker markEnd
  index : Index t l
  built : Built h k d w addr l r (save.next s) t

theorem indexed (x : rd s marker=w level.val) (p : Built h key draw witness addr level value s t) :
    rd t marker=w level.val:=by
  have k:=marker_bounds
  have b:=Turn.area level
  exact (p.middle _ (by omega) (by omega)).trans x

theorem shared_run (a : Env h key draw witness addr s) (b : Need h key draw.pos level value s)
    (g : Index s level) (mark : rd s marker=w level.val) :
    ∃ t, Covers h shared s t (80+buildCost level) (buildLog h key draw.pos level) ∧
      Built h key draw witness addr level value s t ∧ Inputs h key draw level addr t:=by
  obtain ⟨u,r,x⟩:=paired a g
  have low : marker<cache level:=by have :=(Turn.cache_bounds level).1;unfold marker;omega
  obtain ⟨read,idx⟩:=read_run h ((x.saved marker (by decide) low).trans mark)
  have gap : Untouched u (loadIndex.next u):=.mem rfl (fun _=>rfl)
  have v : Prepared h key draw witness addr level s (loadIndex.next u):=
    ⟨x.stable.trans gap.stable,gap.env x.env,fun j e f=>x.saved j e f,
      x.fresh.copy (fun _ _ _=>rfl)⟩
  obtain ⟨w,q,y⟩:=launched v.env idx ((v.saved marker (by decide) low).trans mark) (b.copy v.saved)
  have z:=Built.make v y
  obtain ⟨read',idx'⟩:=read_run h (indexed mark z)
  have gap' : Untouched w (loadIndex.next w):=.mem rfl (fun _=>rfl)
  have z':=z.extend gap'
  obtain ⟨e,k⟩:=Passage.args_run h z'.env.fields z'.env.top.static (z'.fresh.goal z'.env)
  have code:=mux_ordinary idx' little.2.2.2.1 (by decide) e
  have run:=((r.post read).seq q).post (read'.pre code)
  refine ⟨_,run.relax ?_,z'.extend (.mem k.keep k.mem),k.input,k.layout,?_⟩
  · unfold buildCost;omega
  · exact y.leaf.copy (fun i _ _=>k.mem i)

theorem run_front (a : Env h key draw witness addr s) (b : Need h key draw.pos level value s)
    (c : s.getReg .x11=w level.val) (x : Material) :
    ∃ t, Covers h front s t (price level) (found h key draw.pos level x).1 ∧
      Front h key draw witness addr level value s t ∧
      Outcome h key draw.pos level x t (found h key draw.pos level x).2:=by
  obtain ⟨r,g,u,m,z⟩:=save_run h c
  obtain ⟨v₀,k⟩:=save_inputs a b u m
  obtain ⟨v,l,e,j⟩:=shared_run v₀ k g z
  obtain ⟨q,f,w,o⟩:=Turn.search j x
  have p:=e.extend w
  obtain ⟨run,post⟩:=read_run h (indexed z p)
  have last : Turn.Untouched q (loadIndex.next q) := .mem rfl (fun _=>rfl)
  simp only [Turn.found,Entry.prefixLog,front,price]
  exact ⟨_,((Covers.pre r l).seq f).post run,⟨m,post,p.extend last⟩,read_outcome o⟩

end Dispatch

end A156.Sign

end

-- ShrincsGolfCandidate.SignerDispatchWrite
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
namespace Dispatch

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

variable {cs : Layer → Code} {widths : Layer → Nat} {x₀ x₁ x₂ x₃ : Code} {mx skipAt : Nat}

def stop : Cond := atZero
def failed : Cond := ⟨.eq,.x10,.x0,by decide,by decide⟩
def reject := many [immediate .ADDI .x10 .x11 1,li .x11 0]
def following (l : Layer) := (l.val+1)%4
def update (l : Layer) := many [li .x10 0,literal .x11 (following l)]
def write (l : Layer) := Corridor.publish l ++ (update l).reserve 6
def back := fork failed (reject.reserve 4) (mux write)

theorem reject_run (h : Hash) (a : Index s level) :
    let t:=reject.next s
    Exec h (reject.reserve 4) s t 4 0 0 ∧ stop.read t=true ∧
      t.getReg .x10=w (min level.val 4+1) := by
  have k:=level.isLt
  refine ⟨Pack.exec h ⟨trivial,trivial,trivial⟩ (by decide) (by decide),rfl,?_⟩
  change s.getReg .x11+w 1=_
  rw [a.layer,w_add,min_eq_left (by omega)]

theorem update_run (h : Hash) (s : MachineState) (l : Layer) :
    let t:=(update l).next s
    Exec h ((update l).reserve 6) s t 6 0 0 ∧ t.getReg .x11=w (following l) ∧ t.getReg .x10=0 := by
  refine ⟨Pack.exec h ⟨trivial,trivial,trivial⟩ (by decide) (show 6≤6 by decide),?_,rfl⟩
  change w (following l%2^22)=_
  rw [Nat.mod_eq_of_lt (by unfold following;omega)]

theorem write_ok (l : Layer) : Checked (write l) 275:=by
  have a : Checked (Corridor.publish l) 260:=Corridor.decode.2.2 l
  have b : ∀ k : Layer, Emit.valid ((update k).reserve 6)=true ∧ ((update k).reserve 6).length≤15:=by
    decide +kernel
  exact a.append (b l)

theorem backMux : Checked (mux write) 1124 :=
  mux_ok (widths:=fun _=>275) write_ok (by decide +kernel)

theorem back_ok : Checked back 1150:=by
  have k : Checked (reject.reserve 4) 18:=by unfold Checked;decide +kernel
  exact k.split (f:=failed) backMux (by decide +kernel)

end Dispatch

end A156.Sign

end

-- ShrincsGolfCandidate.SignerDispatchLength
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
namespace Dispatch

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

variable {cs : Layer → Code} {widths : Layer → Nat} {x₀ x₁ x₂ x₃ : Code} {mx skipAt : Nat}

def step := front ++ back
def rounds := cycle stop step

theorem matcher_length : Entry.program.length=8239:=by
  simp only [Entry.program,Hunt.body,Hunt.loop,Batch.repeat_length,Hunt.step,Root.advanceCode,
    Root.start,Root.handle,Root.resume,List.length_append,Batch.split_length,
    Root.fallback_length,Pull.valid.2,Root.lengths.1,Root.lengths.2]
  decide +kernel

theorem launch_zero_length : (Turn.launchCode 0).length=7014:=by
  simp only [Turn.launchCode,if_true,Passage.harvest,Under.forestCode,Sprout.total,List.length_append]
  decide +kernel

theorem front_length : front.length=18034:=by
  simp only [front,shared,siblingCode,startCode,fineCode,rowsCode,mux,tail1,tail2,List.length_append,
    Batch.split_length,matcher_length,launch_zero_length]
  decide +kernel

theorem back_length : back.length=795:=by decide +kernel
theorem length : step.length=18829:=by rw [step,List.length_append,front_length,back_length]

theorem rounds_ok : Checked rounds 20672:=by
  have bound : Checked step 18829:=⟨(front_ok.append back_ok).1,length.le⟩
  exact (bound.loop (f:=stop) (by rw [length];decide +kernel)).relax (by decide)

theorem short : step.length+6≤2^18:=by rw [length];decide

end Dispatch

end A156.Sign

end

-- ShrincsGolfCandidate.SignerDispatchBack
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
namespace Dispatch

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

variable {cs : Layer → Code} {widths : Layer → Nat} {x₀ x₁ x₂ x₃ : Code} {mx skipAt : Nat}

theorem reject_step (h : Hash) (a : Index s level) (x : Hunt.Failed s) :
    let t:=reject.next s
    Exec h back s t 809 0 0 ∧ stop.read t=true ∧
    t.getReg .x10=w (min level.val 4+1) := by
  have k : failed.read s=true:=by
    change (s.getReg .x10==0)=true;rw [x.2];rfl
  obtain ⟨r,e,y⟩:=reject_run h a
  exact ⟨(Exec.yes (l':=mux write) k (by have b:=backMux.2;omega) r).relax (by decide),e,y⟩

theorem pass_step (p : LoadedAt s draw) (a : Index s level)
    (x : Win h key draw.pos level s pk) (k : accepted h key draw.pos level pk) :
    ∃ t, Exec h back s t 809 0 0 ∧
      Corridor.Published s t draw level pk (HT.number h draw.pos level pk) ∧
      t.getReg .x11=w (following level) ∧ t.getReg .x10=0:=by
  have keyTest : failed.read s=false:=by
    change (s.getReg .x10==0)=false;rw [x.won.2.1];rfl
  obtain ⟨u,r,d⟩:=Corridor.publish_run h p x k
  obtain ⟨q,f,c⟩:=update_run h u level
  have g : Covers h (write level) s ((update level).next u) 793 []:=Covers.nop (r.pre q)
  have z:=mux_run (cs:=write) a (backMux.2.trans (by decide)) g
  have v := Covers.no (l:=reject.reserve 4) keyTest (by decide) z
  refine ⟨_,v.exec,?_,f,c⟩
  exact ⟨d.reg,fun i l m=>d.mem i l m,fun i l m=>d.paths i l m,fun i l m=>d.nonces i l m,
    d.path.copy (fun _ _ _=>rfl) rfl,d.digits.copy (fun _ _ _=>rfl)⟩

end Dispatch

end A156.Sign

end

-- ShrincsGolfCandidate.SignerDispatchMemory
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
namespace Dispatch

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

variable {cs : Layer → Code} {widths : Layer → Nat} {x₀ x₁ x₂ x₃ : Code} {mx skipAt : Nat}

open Turn (pieces chainStart chainStop area)

structure Memory (s t : MachineState) (p : Position) (l : Layer) : Prop where
  cells : Same s t output (chainStart l)
  paths : Same s t Corridor.base (firstPtr p l)
  nonces : Same s t (nonceAt 0) (nonceAt l.val)
  side : Same s t 327680 (cache l)

structure Stamp (h : Hash) (k : Key) (d : Draw) (l : Layer) (r : Nat) (pk : Pick)
    (t : MachineState) : Prop where
  legal : accepted h k d.pos l pk
  cells : Tape t (chainStart l) (pieces h k d l r)
  path : Corridor.Stored t (firstPtr d.pos l) l.val (openAt d l pk)
  side : l ≠ 3 → Cell t (nodeAt l) (HT.side h k d.pos l)

theorem earlier (p : Position) (b : θ.val < level.val) :
    chainStop θ ≤ chainStart level ∧ limitPtr p θ ≤ firstPtr p level ∧
    nonceAt (θ.val+1) ≤ nonceAt level.val ∧ nodeAt θ+24 ≤ cache level := by
  have c : ∀ i j : Layer, i.val < j.val → chainStop i ≤ chainStart j:=by decide +kernel
  refine ⟨c _ _ b,?_,by unfold nonceAt;omega,by unfold nodeAt cache;omega⟩
  obtain ⟨_,f,g,x,_⟩:=Corridor.contiguous p
  unfold limitPtr firstPtr Corridor.right at *
  rcases (Ranker.params θ).2.2.2.2.2 with rfl|rfl|rfl|rfl <;>
    rcases (Ranker.params level).2.2.2.2.2 with rfl|rfl|rfl|rfl <;>
      norm_num at b <;> omega

theorem Stamp.copy (x : Stamp h key draw θ value pk s) (m : Memory s t draw.pos level)
    (b : θ.val < level.val) :
    Stamp h key draw θ value pk t:=by
  obtain ⟨l,k,j,u⟩:=earlier draw.pos b
  have r:=area θ
  have p:=Corridor.bounds draw.pos θ
  refine ⟨x.legal,x.cells.copy (m.cells.sub r.1 ?_),x.path.copy
    (m.paths.sub p.2.2.1 ?_) (m.nonces _ ?_ ?_),?_⟩
  · rw [Turn.continuity];exact l
  · rw [Corridor.length_of x.legal,← Corridor.connected];exact k
  · unfold nonceAt;omega
  · unfold nonceAt;omega
  · intro a
    have q:=Turn.cache_bounds θ
    exact Ladder.cell_keep (x.side a) (m.side.sub (by omega) u)

structure Advanced (h : Hash) (k : Key) (d : Draw) (w : Pick) (addr : Nat) (l : Layer)
    (r : Nat) (pk : Pick) (s t : MachineState) : Prop where
  stable : Stable s t
  env : Env h k d w addr t
  memory : Memory s t d.pos l
  stamp : Stamp h k d l r pk t
  pending : Pending h k d.pos l t
  digits : Reveal.Saved t l (HT.number h d.pos l pk)
  next : t.getReg .x11=A156.Sign.w (following l)
  status : t.getReg .x10=0

theorem Advanced.need (a : Advanced h key draw witness addr level value pk s t)
    (l : level≠3) (q : Frozen.lower θ=level) :
    Need h key draw.pos θ (HT.number h draw.pos level pk) t:=by
  intro _
  rw [q]
  exact ⟨a.pending l,a.digits⟩

end Dispatch

end A156.Sign

end

-- ShrincsGolfCandidate.SignerDispatchAdvance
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
namespace Dispatch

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

variable {cs : Layer → Code} {widths : Layer → Nat} {x₀ x₁ x₂ x₃ : Code} {mx skipAt : Nat}

open Turn (pieces chainStart chainStop area)

theorem Front.stable (x : Front h key draw witness addr level value s t) : Stable s t :=
  (Stable.write (s:=s) (t:=save.next s) rfl x.effect (by decide) (by decide)).trans x.built.stable

theorem memory (x : Front h key draw witness addr level value s t)
    (p : Corridor.Published t u draw level pk (HT.number h draw.pos level pk)) :
    Memory s u draw.pos level := by
  have e:=area level
  have q:=marker_bounds
  have z:=Corridor.bounds draw.pos level
  have k:=Corridor.nonce_lim level
  have r : Same s (save.next s) output marker:=fun i l b=>x.effect i (by omega) (.inl b)
  have y : Same s (save.next s) 327680 (cache level):=fun i l b=>x.effect i (by omega) (.inr (by omega))
  have v : Same s t (chainStop level) marker:=
    (r.sub (by omega) le_rfl).trans (x.built.middle.sub le_rfl (by omega))
  have n : Corridor.base ≤ nonceAt 0:=by decide
  exact ⟨((r.sub le_rfl (by omega)).trans x.built.before).trans
      (fun i _ b=>p.mem i (by omega) (.inl (by omega))),
    (v.sub (by omega) (by omega)).trans p.paths,
    (v.sub (by omega) (by omega)).trans p.nonces,
    (y.trans (x.built.middle.sub (by omega) le_rfl)).trans
      (fun i l b=>p.mem i (by omega) (.inr (by omega)))⟩

theorem advanced (x : Front h key draw witness addr level value s t)
    (ok : accepted h key draw.pos level pk)
    (p : Corridor.Published t u draw level pk (HT.number h draw.pos level pk))
    (v : u.getReg .x11=w (following level)) (r : u.getReg .x10=0) :
    Advanced h key draw witness addr level value pk s u := by
  have e:=area level
  have q:=marker_bounds
  have f:=Stable.write p.reg p.mem (by decide) (by decide)
  have a : Same t u 327680 pool:=fun i l b=>p.mem i (by omega) (.inr (by omega))
  have g:=x.built.env.copy f (a.sub (by decide) (by decide))
  have d:=x.built.fresh.copy (a.sub le_rfl (by decide))
  refine ⟨x.stable.trans f,g,memory x p,⟨ok,x.built.cells.copy ?_,p.path,?_⟩,d,p.digits,v,r⟩
  · rw [Turn.continuity]
    exact fun i _ b=>p.mem i (by omega) (.inl (by omega))
  · intro l
    have j:=d.goal g
    rw [goalAt,if_neg l] at j
    exact j

end Dispatch

end A156.Sign

end

-- ShrincsGolfCandidate.SignerDispatchStep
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
namespace Dispatch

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

variable {cs : Layer → Code} {widths : Layer → Nat} {x₀ x₁ x₂ x₃ : Code} {mx skipAt : Nat}

open Turn (found active)
attribute [local irreducible] play eval HT.bank HT.preRow HT.side active Entry.program Turn.build
  Turn.pieces HT.storage Turn.launchLog Turn.prefixLog

def cost (l : Layer) := price l+809
def Result (h : Hash) (k : Key) (d : Draw) (w : Pick) (addr : Nat) (l : Layer) (r : Nat)
    (x : Material) (s t : MachineState) : Option Material → Prop
  | none=>Stable s t ∧ stop.read t=true ∧ t.getReg .x10=A156.Sign.w (min l.val 4+1)
  | some y=>∃ pk, y=HT.storage h k d.pos l x pk ∧ Advanced h k d w addr l r pk s t

theorem run_step (a : Env h key draw witness addr s) (b : Need h key draw.pos level value s)
    (c : s.getReg .x11=w level.val) (x : Material) :
    Realizes h step s (cost level) (found h key draw.pos level x)
      (Result h key draw witness addr level value x s) := by
  obtain ⟨t,r,d,g⟩:=run_front a b c x
  have finish (o : Option Material) (p : Outcome h key draw.pos level x t o) :
      ∃ u, Exec h back t u 809 0 0 ∧ Result h key draw witness addr level value x s u o:=by
    cases o with
    | none=>
      obtain ⟨q,k,y⟩:=reject_step h d.index p
      have f : Stable t (reject.next t):=Stable.of_mem rfl (fun _=>rfl)
      exact ⟨_,q,d.stable.trans f,k,y⟩
    | some y=>
      obtain ⟨pk,l,v,f⟩:=p
      obtain ⟨u,q,x',j,o⟩:=pass_step d.built.env.fields d.index v f
      exact ⟨u,q,pk,l,advanced d f x' j o⟩
  obtain ⟨u,q,o⟩:=finish _ g
  exact ⟨u,r.post q,o⟩

theorem first_three (a : Advanced h key draw witness addr level value pk s t)
    (c : level.val+1=θ.val) : t.getReg .x11=w θ.val ∧ stop.read t=false:=by
  have b:=θ.isLt
  have e : following level=θ.val:=by unfold following;rw [c,Nat.mod_eq_of_lt b]
  have l:=a.next.trans (congrArg w e)
  refine ⟨l,?_⟩
  change (t.getReg .x11==0)=false
  rw [l,beq_eq_false_iff_ne]
  intro x
  have p:=congrArg BitVec.toNat x
  rw [w_nat (by omega)] at p
  change θ.val=0 at p
  omega

theorem last_stage (a : Advanced h key draw witness addr 3 value pk s t) : stop.read t=true:=by
  change (t.getReg .x11==0)=true
  rw [a.next];rfl

theorem tally : 4+cost 0+(4+cost 1+(4+cost 2+(4+cost 3)))=1278422832:=by decide +kernel

end Dispatch

end A156.Sign

end

-- ShrincsGolfCandidate.SignerDispatchTrials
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
namespace Dispatch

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

variable {cs : Layer → Code} {widths : Layer → Nat} {x₀ x₁ x₂ x₃ : Code} {mx skipAt : Nat}

abbrev Interim := Nat ⊕ Material
abbrev Finish := Interim → Job Turn.Output

def chooseNext (l : Layer) (f : Material → Job Interim) : Option Material → Job Interim
  | none=>.done (.inl l.val)
  | some x=>f x

def visit (k : Key) (p : Position) (t : Top) (l : Layer) (x : Material)
    (next : Material → Job Interim) :=
  link (Turn.probe k p l t x) (chooseNext l next)

def done (x : Material) : Job Interim:=.done (.inr x)

def trials (k : Key) (p : Position) (t : Top) : Job Interim :=
  visit k p t 0 blank fun a=>
  visit k p t 1 a fun b=>
  visit k p t 2 b fun c=>
  visit k p t 3 c done

def finish (render : Renderer) (key : Key) (top : Top) (r : Salt) (d : Draw) : Finish
  | .inl i=>.done (.inl i)
  | .inr x=>link (Frozen.finish render key top r d x).run fun v=>.done (.inr v.val)

theorem reassociate (render : Renderer) (k : Key) (top : Top) (r : Salt) (d : Draw)
    (l : Layer) (x : Material) (g : Material → Job Interim) :
    link (visit k d.pos top l x g) (finish render k top r d) =
      stage (signer render) k top d l x (fun u=>link (g u) (finish render k top r d)):=by
  rw [Turn.stage_eq,visit,A156.P2.link_assoc]
  apply congrArg (link (Turn.probe k d.pos l top x))
  funext y;cases y <;> rfl

theorem reference (render : Renderer) (k : Key) (nodes : List Node) (top : Top) (r : Salt) (d : Draw) :
    Flow.attempt (signer render) k nodes top r d =
      link (trials k d.pos top) (finish render k top r d):=by
  rw [Flow.attempt,trials,reassociate]
  apply congrArg (stage (signer render) k top d 0 blank)
  funext x
  rw [reassociate]
  apply congrArg (stage (signer render) k top d 1 x)
  funext y
  rw [reassociate]
  apply congrArg (stage (signer render) k top d 2 y)
  funext z
  rw [reassociate]
  rfl

theorem visit_play (a : HT.posed h key p₀ level mat) (w : Pick) (g : Material → Job Interim) :
    play h (visit key p₀ (tableTop h key w) level mat g) =
      let q:=Turn.found h key p₀ level mat
      let z:=play h (chooseNext level g q.2)
      (q.1++z.1,z.2):=by
  rw [visit,play_link,Turn.exact_play a]

end Dispatch

end A156.Sign

end

-- ShrincsGolfCandidate.SignerDispatchMore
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
namespace Dispatch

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

variable {cs : Layer → Code} {widths : Layer → Nat} {x₀ x₁ x₂ x₃ : Code} {mx skipAt : Nat}

attribute [local irreducible] play eval HT.bank HT.preRow HT.side Turn.active Entry.program
  Turn.build Turn.pieces HT.storage Turn.launchLog Turn.prefixLog HT.saved HT.record
  Turn.found HT.number HT.tableTop

structure Bundle (h : Hash) (k : Key) (d : Draw) (a b c e : Pick) (s : MachineState) : Prop where
  zero : Stamp h k d 0 0 a s
  one : Stamp h k d 1 (HT.number h d.pos 0 a) b s
  two : Stamp h k d 2 (HT.number h d.pos 1 b) c s
  three : Stamp h k d 3 (HT.number h d.pos 2 c) e s
  digits : Reveal.Saved s 3 (HT.number h d.pos 3 e)

def Complete (h : Hash) (k : Key) (d : Draw) (w : Pick) (addr : Nat)
    (s t : MachineState) (r : Interim) :=
  Stable s t ∧ match r with
    | .inl i=>t.getReg .x10=A156.Sign.w (min i 4+1)
    | .inr x=>t.getReg .x10=0 ∧ Env h k d w addr t ∧
        ∃ a b c e, x.saved=HT.record h k d a b c e ∧ Bundle h k d a b c e t

theorem Complete.earlier_state {r : Interim} (a : Stable s t)
    (q : Complete h key draw witness addr t u r) : Complete h key draw witness addr s u r :=
  ⟨a.trans q.1,q.2⟩

theorem more_aux {o : Log × Option Material} {f : Material → Job Interim}
    (a : Realizes h step s (cost level) o (Result h key draw witness addr level value mat s))
    (b : level.val+1=θ.val)
    (k : ∀ t pk, Advanced h key draw witness addr level value pk s t →
      Realizes h rounds t fee (play h (f (HT.storage h key draw.pos level mat pk)))
        (Complete h key draw witness addr t)) :
    Realizes h rounds s (4+cost level+fee)
      (o.1++(play h (chooseNext level f o.2)).1,(play h (chooseNext level f o.2)).2)
      (Complete h key draw witness addr s):=by
  rcases o with ⟨lg,_|x⟩
  · obtain ⟨t,r,v,e,m⟩:=a
    simp only [chooseNext,play,List.append_nil]
    exact ⟨t,(r.last e).relax (by omega),v,m⟩
  · obtain ⟨t,r,pk,e,g⟩:=a
    change x=_ at e
    subst x
    obtain ⟨u,q,p⟩:=k t pk g
    exact ⟨u,Covers.again short r (first_three g b).2 q,p.earlier_state g.stable⟩

theorem more {f : Material → Job Interim}
    (a : Env h key draw witness addr s) (k : Need h key draw.pos level value s)
    (x : s.getReg .x11=w level.val) (p : HT.posed h key draw.pos level mat)
    (b : level.val+1=θ.val)
    (next : ∀ t pk, Advanced h key draw witness addr level value pk s t →
      Realizes h rounds t fee (play h (f (HT.storage h key draw.pos level mat pk)))
        (Complete h key draw witness addr t)) :
    Realizes h rounds s (4+cost level+fee)
      (play h (visit key draw.pos (tableTop h key witness) level mat f))
      (Complete h key draw witness addr s):=by
  rw [visit_play p]
  exact more_aux (run_step a k x mat) b next

end Dispatch

end A156.Sign

end

-- ShrincsGolfCandidate.SignerDispatchFinal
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
namespace Dispatch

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

variable {cs : Layer → Code} {widths : Layer → Nat} {x₀ x₁ x₂ x₃ : Code} {mx skipAt : Nat}

attribute [local irreducible] play eval HT.bank HT.preRow HT.side Turn.active Entry.program
  Turn.build Turn.pieces HT.storage Turn.launchLog Turn.prefixLog HT.saved HT.record
  Turn.found HT.number HT.tableTop

def history1 (h : Hash) (k : Key) (d : Draw) (a : Pick) :=
  HT.storage h k d.pos 0 blank a
def history2 (h : Hash) (k : Key) (d : Draw) (a b : Pick) :=
  HT.storage h k d.pos 1 (history1 h k d a) b
def history3 (h : Hash) (k : Key) (d : Draw) (a b c : Pick) :=
  HT.storage h k d.pos 2 (history2 h k d a b) c

theorem history_eq (h : Hash) (k : Key) (d : Draw) (a b c e : Pick) :
    (HT.storage h k d.pos 3 (history3 h k d a b c) e).saved=HT.record h k d a b c e:=by
  simp only [history3,history2,history1,HT.storage,HT.record,blank,List.nil_append,List.cons_append]

structure Three (h : Hash) (k : Key) (d : Draw) (a b c : Pick) (s : MachineState) : Prop where
  zero : Stamp h k d 0 0 a s
  one : Stamp h k d 1 (HT.number h d.pos 0 a) b s
  two : Stamp h k d 2 (HT.number h d.pos 1 b) c s

theorem final_aux {o : Log × Option Material}
    (p : Three h key draw pick₀ pick₁ pick₂ s)
    (a : Realizes h step s (cost 3) o (Result h key draw witness addr 3
      (HT.number h draw.pos 2 pick₂) (history3 h key draw pick₀ pick₁ pick₂) s)) :
    Realizes h rounds s (4+cost 3)
      (o.1++(play h (chooseNext 3 done o.2)).1,(play h (chooseNext 3 done o.2)).2)
      (Complete h key draw witness addr s):=by
  rcases o with ⟨lg,_|x⟩
  · obtain ⟨t,r,v,e,m⟩:=a
    simp only [chooseNext,play,List.append_nil]
    exact ⟨t,r.last e,v,m⟩
  · obtain ⟨t,r,pk,e,g⟩:=a
    change x=_ at e
    subst x
    simp only [chooseNext,done,play,List.append_nil]
    have y : Bundle h key draw pick₀ pick₁ pick₂ pk t:=
      ⟨p.zero.copy g.memory (by decide),p.one.copy g.memory (by decide),p.two.copy g.memory (by decide),
        g.stamp,g.digits⟩
    exact ⟨t,r.last (last_stage g),g.stable,g.status,g.env,pick₀,pick₁,pick₂,pk,history_eq ..,y⟩

theorem final_stage (p : Three h key draw pick₀ pick₁ pick₂ s)
    (a : Env h key draw witness addr s) (k : Need h key draw.pos 3 (HT.number h draw.pos 2 pick₂) s)
    (c : s.getReg .x11=w 3) :
    Realizes h rounds s (4+cost 3)
      (play h (visit key draw.pos (tableTop h key witness) 3 (history3 h key draw pick₀ pick₁ pick₂) done))
      (Complete h key draw witness addr s):=by
  have f : HT.posed h key draw.pos 3 (history3 h key draw pick₀ pick₁ pick₂):=
    Turn.next_pose h key draw.pos _ _ (by decide : (2:Layer)≠3) rfl
  rw [visit_play f]
  exact final_aux p (run_step a k c _)

end Dispatch

end A156.Sign

end

-- ShrincsGolfCandidate.SignerDispatchAll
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
namespace Dispatch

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

variable {cs : Layer → Code} {widths : Layer → Nat} {x₀ x₁ x₂ x₃ : Code} {mx skipAt : Nat}

attribute [local irreducible] play eval HT.bank HT.preRow HT.side Turn.active Entry.program
  Turn.build Turn.pieces HT.storage Turn.launchLog Turn.prefixLog HT.saved HT.record
  Turn.found HT.number HT.tableTop HT.posed

theorem run (a : Env h key draw witness addr s) (c : s.getReg .x11=w 0) :
    Realizes h rounds s 1278422832 (play h (trials key draw.pos (tableTop h key witness)))
      (Complete h key draw witness addr s):=by
  rw [← tally,trials]
  have p₀ : HT.posed h key draw.pos 0 blank:=by
    rw [HT.posed];exact ⟨rfl,fun e=>absurd rfl e⟩
  apply more (θ:=1) a (value:=0) (fun e=>absurd rfl e) c p₀ rfl
  intro t a₀ y₀
  have p₁ : HT.posed h key draw.pos 1 (history1 h key draw a₀):=
    Turn.next_pose h key draw.pos blank a₀ (by decide : (0:Layer)≠3) rfl
  apply more (θ:=2) y₀.env (y₀.need (θ:=1) (by decide) rfl)
    (first_three (θ:=1) y₀ rfl).1 p₁ rfl
  intro u a₁ y₁
  have p₂ : HT.posed h key draw.pos 2 (history2 h key draw a₀ a₁):=
    Turn.next_pose h key draw.pos (history1 h key draw a₀) a₁ (by decide : (1:Layer)≠3) rfl
  apply more (θ:=3) y₁.env (y₁.need (θ:=2) (by decide) rfl)
    (first_three (θ:=2) y₁ rfl).1 p₂ rfl
  intro v a₂ y₂
  have z : Three h key draw a₀ a₁ a₂ v:=
    ⟨(y₀.stamp.copy y₁.memory (by decide)).copy y₂.memory (by decide),
      y₁.stamp.copy y₂.memory (by decide),y₂.stamp⟩
  exact final_stage z y₂.env (y₂.need (θ:=3) (by decide) rfl) (first_three (θ:=3) y₂ rfl).1

end Dispatch

end A156.Sign

end

