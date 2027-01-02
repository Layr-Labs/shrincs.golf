-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Signer.Rolling
-- ShrincsGolfCandidate.SignerPublishRun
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
open Pack A156.Flow A156.Trace A156.Frozen A156.Paid
open Queue (atPos Deck Track Loaded Touched bins tagOf which Pass every)
open Heap (Block Channel Fork Before)
open Dir (code pairID)
open Strip (Packed Fits)
open A156.Sign.Compact (Column)
open Record (Data get_index ptr)
open Gather (Page Change Pivot Target Produced Valid pivot mv slice)
open Discover (Piece Out)
open Clear (Heads)
open Layout (fetch fetch_ok fetch_next headerOK as_rd)
open Dir (Arena Covered Entries keys PairsFit)
open Record (Cache outputs)
open Merge (fList cList)
open Witness (Supports Rep)
open Join (Effect Stage)
open Compress (fromHash toHash Port Inputs Words stamp atPort)
open Record (Destination Extended Catalog Preserved)
open Advance (Live Quiet CacheAt Waiting closed Reply Rise Display Lists lhs rhs Counters Returned ticket)
open Offer (add_left add_right Edit)
open Advance (frontL frontR rest)
open Fill (Pool)
open Enroll (active hits offered series)
open Pull (Chosen)
open Archive (Saved Present Value)
namespace Publish

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {g : Deck} {col bias shift : Nat} {z : Block}
  {α : Type} {zs ys : List α} {v : α} {f : α → Nat} {xs ns ms : List Node}
variable {left right child : Block} {ch : Channel} {o : Bool} {lo hi lo' hi' : Nat}
    {cs : Nat → List Nat} {gs : Deck} {val : α → Node} {ds : List Nat} {key : Node}
    {ls rs : List Node} {ls' rs' : List VT} {ps : List Pair}
variable {rev : Bool} {h₀ : Half} {gL gR : Deck} {child' : Block}
variable {layout : Fork z left right b} {other : Block} {nt it : Nat}
variable {vs xs' ys' pre tail : List VT} {x₀ y₀ : VT} {d : Before z right}
variable {e : Half}
variable {base tree : Nat} {v₀ : VT} {ts : List Pick}
variable {dst : Nat} {qs : List Pair}
variable {hist out : Entries} {pair : Pair} {pk : Pick} {stop : Nat}
  {ctx : Ctx} {tip : Bool}
variable {vs : List Node} {endAt : Nat}
variable {nl nr v : Node}  {mode : Bool} {xys : List Nat}
variable {more : List VT} {x₀ : VT} {p' q' : Nat}
open Witness (lows)

variable {ready dirty : Bool} {st st' : St} {tr tl tr' : Tr} {pick : Option VT}

open A156.P2.Hard (prior)

variable {p' q' : Nat} {hs : List Pick} {lSt rSt : St} {dl dr : Before z child}

variable {i' j' k' m' n' : Nat} {items more rows pivots : List Pick}
  {link addr col₀ : Nat} {hd : Pick}

theorem valid (filter : Bool) : Emit.valid (publish filter)=true := by
  simp only [publish,enroll,arrange,Emit.valid_append,Clear.valid,Enroll.valid,Archive.valid.1]
  cases filter <;> decide +kernel

theorem mode_run (h : Hash) (fr : s.getReg .x1=w z.base) :
    Exec h (modeBatch.reserve 6) s (modeBatch.next s) 6 0 0 ∧
    Clobber s (modeBatch.next s) 12 26 ∧ Local s (modeBatch.next s) (z.base+136) (z.base+152) ∧
    rd (modeBatch.next s) (z.base+136)=w 1 ∧ rd (modeBatch.next s) (z.base+144)=w Heap.values := by
  have := z.sorted;have := z.native_end
  have mem : (modeBatch.next s).mem =
      (wr (wr s (z.base+136) (w 1)) (z.base+144) (w Heap.values)).mem := by
    change ((s.setMem (s.getReg .x1+w 136) (w 1)).setMem
      (s.getReg .x1+w 144) (w Heap.values)).mem = _
    rw [fr,w_add,w_add];rfl
  refine ⟨Pack.exec h ?_ (by decide) (by decide),?_,?_,?_,?_⟩
  · change True ∧ True ∧ accessValid (s.getReg .x1+w 136) 8=true ∧
      accessValid (s.getReg .x1+w 144) 8=true ∧ True
    rw [fr,w_add,w_add]
    exact ⟨trivial,trivial,headerOK (by decide) (by decide),headerOK (by decide) (by decide),trivial⟩
  · intro r e;cases r <;> first | exact absurd e (by decide) | rfl
  · intro p hi a
    rw [Batch.same mem,rd_wr (by omega) hi,if_neg (by omega),rd_wr (by omega) hi,if_neg (by omega)]
  · rw [Batch.same mem,rd_wr (by omega) (by omega),if_neg (by omega),rd_here]
  · rw [Batch.same mem,rd_here]

def tariff (z left right : Block) := 48+9*z.slots+70*right.cap+42*left.cap

theorem run (h : Hash) (filter : Bool) (a : Initial layout s stop ns ms ls rs e xs' ys') :
    let items := series (seen filter e) b xs' ys'
    ∃ t, Exec h (publish filter) s t (tariff z left right) 0 0 ∧ Clobber s t 3 30 ∧
      Effect s t (z.base+136) stop ∧ rd t (z.base+136)=w 1 ∧
      Saved z left right t stop xs'.length items := by
  obtain ⟨u,x,r,m,d⟩ := enroll_run h filter a
  obtain ⟨v,y,g,n,tab⟩ := Archive.run h d
  have rg := r.trans (g.wider (by decide) (by decide))
  have fr := (rg _ (by decide)).trans a.arrays.frame
  obtain ⟨q,j,loc,md,pt⟩ := mode_run h fr
  have reg := rg.trans (j.wider (by decide) (by decide))
  have := layout.left.before;have := layout.right.before;have := z.sorted
  have := left.sorted;have := right.sorted;have := a.fin;have := a.high;have := z.native_end
  have : Heap.values ≤ Heap.pairs := by decide
  have : Heap.pairs ≤ Heap.stop := by decide
  have : Heap.stop < 2^64 := by decide
  have w₁ : Effect s u (z.base+136) stop := (Join.during (Layout.blank m) layout a.fin).widen
    (by omega) (le_refl _)
  have w₂ : Effect u v (z.base+136) stop := fun _ h _ r _ => n _ h (by omega)
  have w₃ : Effect v (modeBatch.next v) (z.base+136) stop := .localMem (loc.widen (le_refl _) (by omega))
  have mem := (w₁.trans w₂).trans w₃
  have same (i : Nat) (h : i<80) := mem.before (p:=z.base+i) (by omega) (by omega)
  have hd := a.arrays.hdr
  have valid : Layout.Both z left right (modeBatch.next v) :=
    ⟨⟨(same 0 (by decide)).trans hd.cell,(same _ (by decide)).trans hd.slots,
      (same _ (by decide)).trans hd.cap,(same _ (by decide)).trans hd.col,
      (same _ (by decide)).trans hd.links,(same _ (by decide)).trans hd.heads⟩,
      (same _ (by decide)).trans hd.lhs,(same _ (by decide)).trans hd.rhs⟩
  refine ⟨_,((x.seq y).seq q).relax ?_,reg,mem,md,valid,a.fin,a.high,Heap.values,pt,
    tab.copy layout.children a.fin (fun _ l r => loc _ (by omega) (by omega))
      (fun _ l r => loc _ (by omega) (by omega))⟩
  have := a.arrays.leftInfo.choice.count;have := a.arrays.rightInfo.choice.count
  unfold tariff;omega

end Publish

end A156.Sign

end

-- ShrincsGolfCandidate.SignerPublishFallback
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
open Pack A156.Flow A156.Trace A156.Frozen A156.Paid
open Queue (atPos Deck Track Loaded Touched bins tagOf which Pass every)
open Heap (Block Channel Fork Before)
open Dir (code pairID)
open Strip (Packed Fits)
open A156.Sign.Compact (Column)
open Record (Data get_index ptr)
open Gather (Page Change Pivot Target Produced Valid pivot mv slice)
open Discover (Piece Out)
open Clear (Heads)
open Layout (fetch fetch_ok fetch_next headerOK as_rd)
open Dir (Arena Covered Entries keys PairsFit)
open Record (Cache outputs)
open Merge (fList cList)
open Witness (Supports Rep)
open Join (Effect Stage)
open Compress (fromHash toHash Port Inputs Words stamp atPort)
open Record (Destination Extended Catalog Preserved)
open Advance (Live Quiet CacheAt Waiting closed Reply Rise Display Lists lhs rhs Counters Returned ticket)
open Offer (add_left add_right Edit)
open Advance (frontL frontR rest)
open Fill (Pool)
open Enroll (active hits offered series)
open Pull (Chosen)
open Archive (Saved Present Value)
namespace Publish

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {g : Deck} {col bias shift : Nat} {z : Block}
  {α : Type} {zs ys : List α} {v : α} {f : α → Nat} {xs ns ms : List Node}
variable {left right child : Block} {ch : Channel} {o : Bool} {lo hi lo' hi' : Nat}
    {cs : Nat → List Nat} {gs : Deck} {val : α → Node} {ds : List Nat} {key : Node}
    {ls rs : List Node} {ls' rs' : List VT} {ps : List Pair}
variable {rev : Bool} {h₀ : Half} {gL gR : Deck} {child' : Block}
variable {layout : Fork z left right b} {other : Block} {nt it : Nat}
variable {vs xs' ys' pre tail : List VT} {x₀ y₀ : VT} {d : Before z right}
variable {e : Half}
variable {base tree : Nat} {v₀ : VT} {ts : List Pick}
variable {dst : Nat} {qs : List Pair}
variable {hist out : Entries} {pair : Pair} {pk : Pick} {stop : Nat}
  {ctx : Ctx} {tip : Bool}
variable {vs : List Node} {endAt : Nat}
variable {nl nr v : Node}  {mode : Bool} {xys : List Nat}
variable {more : List VT} {x₀ : VT} {p' q' : Nat}
open Witness (lows)

variable {ready dirty : Bool} {st st' : St} {tr tl tr' : Tr} {pick : Option VT}

open A156.P2.Hard (prior)

variable {p' q' : Nat} {hs : List Pick} {lSt rSt : St} {dl dr : Before z child}

variable {i' j' k' m' n' : Nat} {items more rows pivots : List Pick}
  {link addr col₀ : Nat} {hd : Pick}

def fallback (filter : Bool) := Threaded.code ++ publish filter

def cost (z left right : Block) (tl tr : Tr) :=
  42+Threaded.tariff tl+Threaded.tariff tr+tariff z left right

theorem fallback_valid (filter : Bool) : Emit.valid (fallback filter)=true := by
  rw [fallback,Emit.valid_append,Threaded.valid,valid];rfl

theorem from_children {x y : Batch.Answer}
    (m : Batch.Published z left right s t stop e ns ms x y)
    (a : Waiting layout s e p) (r : right.endAt ≤ stop) (lim : stop ≤ Heap.values) :
    Initial layout t stop ns ms x.1 y.1 e x.2 y.2 := by
  have := z.sorted;have := left.sorted;have := layout.left.before
  have eq : Layout.Preserves s t z := fun _ h => m.edit.before (by omega) (by omega)
  exact ⟨⟨m.frame,a.header.copy eq,m.first.result.report,m.second.result.report⟩,
    (eq _ (by decide)).trans a.count.xs,(eq _ (by decide)).trans a.count.ys,
    a.viewL.part.trans m.first.part,a.viewR.part.trans m.second.part,
    m.first.result.supports,m.second.result.supports,r,lim⟩

structure Done (z left right : Block) (s t : MachineState) (stop : Nat) : Prop where
  frame : t.getReg .x1=w z.base
  keep : t.getReg .x2=s.getReg .x2
  edit : Effect s t (z.base+136) stop
  batch : rd t (z.base+136)=w 1

theorem fallback_run (h : Hash) (filter : Bool)
    (a : Pool layout ctx s stop tl tr k 0 e p) (fr : s.getReg .x1=w z.base)
    (dl : (plan tl).height ≤ 8) (dr : (plan tr).height ≤ 8) (atRoot : z.base=Heap.start) :
    let x := Batch.outcome h ctx tl (k-1) 0 e.l
    let y := Batch.outcome h ctx tr (k-1) 1 e.r
    ∃ t, Covers h (fallback filter) s t (cost z left right tl tr) (x.1++y.1) ∧
      Done z left right s t stop ∧
      Saved z left right t stop x.2.2.length (series (seen filter e) b x.2.2 y.2.2) ∧
      x.2.2.length ≤ left.cap := by
  obtain ⟨u,x,ns,ms,m⟩ := Threaded.root h a.waiting a.leftTree a.rightTree fr atRoot
  have initial := from_children m a.waiting a.rightTree.limits.1 a.rightTree.limits.2.1
  obtain ⟨t,r,g,n,c,f⟩ := run h filter initial
  have := layout.left.before;have := z.sorted
  exact ⟨_,x.post r,⟨(g _ (by decide)).trans m.frame,(g _ (by decide)).trans m.keep,
    (m.edit.widen (by omega) (le_refl _)).trans n,c⟩,f,initial.arrays.leftInfo.choice.count⟩

end Publish

end A156.Sign

end

-- ShrincsGolfCandidate.SignerRootTally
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
open Pack A156.Flow A156.Trace A156.Frozen A156.Paid
open Queue (atPos Deck Track Loaded Touched bins tagOf which Pass every)
open Heap (Block Channel Fork Before)
open Dir (code pairID)
open Strip (Packed Fits)
open A156.Sign.Compact (Column)
open Record (Data get_index ptr)
open Gather (Page Change Pivot Target Produced Valid pivot mv slice)
open Discover (Piece Out)
open Clear (Heads)
open Layout (fetch fetch_ok fetch_next headerOK as_rd)
open Dir (Arena Covered Entries keys PairsFit)
open Record (Cache outputs)
open Merge (fList cList)
open Witness (Supports Rep)
open Join (Effect Stage)
open Compress (fromHash toHash Port Inputs Words stamp atPort)
open Record (Destination Extended Catalog Preserved)
open Advance (Live Quiet CacheAt Waiting closed Reply Rise Display Lists lhs rhs Counters Returned ticket)
open Offer (add_left add_right Edit)
open Advance (frontL frontR rest)
open Fill (Pool)
open Enroll (active hits offered series)
open Pull (Chosen)
open Archive (Saved Present Value)
open Fill (Next weight)
open Advance (Appears)
namespace Root

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {g : Deck} {col bias shift : Nat} {z : Block}
  {α : Type} {zs ys : List α} {v : α} {f : α → Nat} {xs ns ms : List Node}
variable {left right child : Block} {ch : Channel} {o : Bool} {lo hi lo' hi' : Nat}
    {cs : Nat → List Nat} {gs : Deck} {val : α → Node} {ds : List Nat} {key : Node}
    {ls rs : List Node} {ls' rs' : List VT} {ps : List Pair}
variable {rev : Bool} {h₀ : Half} {gL gR : Deck} {child' : Block}
variable {layout : Fork z left right b} {other : Block} {nt it : Nat}
variable {vs xs' ys' pre tail : List VT} {x₀ y₀ : VT} {d : Before z right}
variable {e : Half}
variable {base tree : Nat} {v₀ : VT} {ts : List Pick}
variable {dst : Nat} {qs : List Pair}
variable {hist out : Entries} {pair : Pair} {pk : Pick} {stop : Nat}
  {ctx : Ctx} {tip : Bool}
variable {vs : List Node} {endAt : Nat}
variable {nl nr v : Node}  {mode : Bool} {xys : List Nat}
variable {more : List VT} {x₀ : VT} {p' q' : Nat}
open Witness (lows)

variable {ready dirty : Bool} {st st' : St} {tr tl tr' : Tr} {pick : Option VT}

open A156.P2.Hard (prior)

variable {p' q' : Nat} {hs : List Pick} {lSt rSt : St} {dl dr : Before z child}

variable {i' j' k' m' n' : Nat} {items more rows pivots : List Pick}
  {link addr col₀ : Nat} {hd : Pick}

/-- Count all lazy discoveries, including the queue suffix. -/
def Count (b j : Nat) (e : Half) :=
  (pairs b e.xs e.ys).length=j+e.q.length

theorem snoc_left (b : Nat) (xs ys : List VT) (x : VT) :
    (pairs b (xs++[x]) ys).length=(pairs b xs ys).length+
      (ys.filter fun y => agree b x.val y.val).length := by
  simp [pairs,List.flatMap_append]

theorem snoc_right (b : Nat) (xs ys : List VT) (y : VT) :
    (pairs b xs (ys++[y])).length=(pairs b xs ys).length+
      (xs.filter fun x => agree b x.val y.val).length := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    simp only [pairs,List.flatMap_cons,List.length_append,List.filter_append,List.length_map] at ih ⊢
    rw [ih]
    cases eq : agree b x.val y.val <;> simp [eq] <;> omega

theorem after_attempt (h : Hash) (ctx : Ctx) (tl tr : Tr) (k i : Nat)
    (cnt : Count b j e) (nil : e.q=[]) :
    Count b j (Fill.attempt h ctx b tl tr k i e).2.2 := by
  unfold Count at cnt;rw [nil,List.length_nil,Nat.add_zero] at cnt
  unfold Fill.attempt
  split <;> generalize play h _ = o <;> rcases o with ⟨lg,(_|x),st⟩ <;>
    simp only [Count,Offer.add_left,Offer.add_right,snoc_left,snoc_right,nil,cnt,
      List.length_nil,Nat.add_zero,List.length_map]

theorem after_fill (h : Hash) (ctx : Ctx) (tl tr : Tr) (k i m : Nat) (cnt : Count b j e) :
    Count b j (Fill.result h ctx b tl tr k i m e).2.2 := by
  induction m generalizing e with
  | zero => rw [Fill.result,fillM,Record.play_pure];exact cnt
  | succ m ih =>
    by_cases nil : e.q=[]
    · rw [Fill.next_eq _ _ _ _ _ _ _ _ nil]
      have r := after_attempt h ctx tl tr k i cnt nil
      dsimp only;split
      · exact ih r
      · exact r
    · rw [Fill.found _ _ _ _ _ _ _ _ nil];exact cnt

theorem Count.pop (a : Count b j e) (h : e.q=pk::ts) :
    Count b (j+1) {e with q:=ts} := by
  unfold Count at a;rw [h,List.length_cons] at a
  simp only [Count];omega

theorem Count.limit (a : Count b j e) (h : e.q=[]) (n : Nat) :
    n-(pairs b e.xs e.ys).length=n-j := by
  unfold Count at a;rw [h,List.length_nil,Nat.add_zero] at a;rw [a]

end Root

end A156.Sign

end

-- ShrincsGolfCandidate.SignerRootState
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
open Pack A156.Flow A156.Trace A156.Frozen A156.Paid
open Queue (atPos Deck Track Loaded Touched bins tagOf which Pass every)
open Heap (Block Channel Fork Before)
open Dir (code pairID)
open Strip (Packed Fits)
open A156.Sign.Compact (Column)
open Record (Data get_index ptr)
open Gather (Page Change Pivot Target Produced Valid pivot mv slice)
open Discover (Piece Out)
open Clear (Heads)
open Layout (fetch fetch_ok fetch_next headerOK as_rd)
open Dir (Arena Covered Entries keys PairsFit)
open Record (Cache outputs)
open Merge (fList cList)
open Witness (Supports Rep)
open Join (Effect Stage)
open Compress (fromHash toHash Port Inputs Words stamp atPort)
open Record (Destination Extended Catalog Preserved)
open Advance (Live Quiet CacheAt Waiting closed Reply Rise Display Lists lhs rhs Counters Returned ticket)
open Offer (add_left add_right Edit)
open Advance (frontL frontR rest)
open Fill (Pool)
open Enroll (active hits offered series)
open Pull (Chosen)
open Archive (Saved Present Value)
open Fill (Next weight)
open Advance (Appears)
namespace Root

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {g : Deck} {col bias shift : Nat} {z : Block}
  {α : Type} {zs ys : List α} {v : α} {f : α → Nat} {xs ns ms : List Node}
variable {left right child : Block} {ch : Channel} {o : Bool} {lo hi lo' hi' : Nat}
    {cs : Nat → List Nat} {gs : Deck} {val : α → Node} {ds : List Nat} {key : Node}
    {ls rs : List Node} {ls' rs' : List VT} {ps : List Pair}
variable {rev : Bool} {h₀ : Half} {gL gR : Deck} {child' : Block}
variable {layout : Fork z left right b} {other : Block} {nt it : Nat}
variable {vs xs' ys' pre tail : List VT} {x₀ y₀ : VT} {d : Before z right}
variable {e : Half}
variable {base tree : Nat} {v₀ : VT} {ts : List Pick}
variable {dst : Nat} {qs : List Pair}
variable {hist out : Entries} {pair : Pair} {pk : Pick} {stop : Nat}
  {ctx : Ctx} {tip : Bool}
variable {vs : List Node} {endAt : Nat}
variable {nl nr v : Node}  {mode : Bool} {xys : List Nat}
variable {more : List VT} {x₀ : VT} {p' q' : Nat}
open Witness (lows)

variable {ready dirty : Bool} {st st' : St} {tr tl tr' : Tr} {pick : Option VT}

open A156.P2.Hard (prior)

variable {p' q' : Nat} {hs : List Pick} {lSt rSt : St} {dl dr : Before z child}

variable {i' j' k' m' n' : Nat} {items more rows pivots : List Pick}
  {link addr col₀ : Nat} {hd : Pick}

variable {cur cur' : Cursor} {quota fuel gas cost extra : Nat}
  {choice : Option (Cursor × Pick)} {lg : Log}

def available (tl tr : Tr) := (plan tl).slots+(plan tr).slots
def fixed (z left right : Block) (tl tr : Tr) :=
  Publish.cost z left right tl tr + 10*left.cap + Fill.failure 8 + 64
def due (z left right : Block) (tl tr : Tr) (e : Half) :=
  Fill.rate*(available tl tr-weight e)+fixed z left right tl tr

theorem room (a : Pool layout ctx s stop tl tr k 0 e p) : weight e ≤ available tl tr :=
  Nat.add_le_add (Fill.advance_bound a.leftTree) (Fill.advance_bound a.rightTree)

/-- The remaining search bound follows the external stage counter. -/
inductive State (layout : Fork z left right b) (ctx : Ctx) (stop : Nat)
    (tl tr : Tr) (k quota : Nat) (s : MachineState) : Cursor → Nat → Nat → Prop
  | lazy {e : Half} {p j r : Nat}
      (pool : Pool layout ctx s stop tl tr k 0 e p) (cl : closed e=true)
      (mode : rd s (z.base+136)=0) (cnt : Count b j e) (remaining : j+r=quota) :
      State layout ctx stop tl tr k quota s (.lazy ctx b quota tl tr k e) r (due z left right tl tr e)
  | batch {items : List Pick} {n r : Nat}
      (saved : Saved z left right s stop n items) (mode : rd s (z.base+136)=w 1) :
      State layout ctx stop tl tr k quota s (.batch (items.take r)) r (10*n)

structure Frame (z : Block) (s t : MachineState) (stop : Nat) : Prop where
  frame : t.getReg .x1=w z.base
  keep : t.getReg .x2=s.getReg .x2
  mem : Effect s t (z.base+80) stop

def Outcome (layout : Fork z left right b) (ctx : Ctx) (stop : Nat)
    (tl tr : Tr) (k quota : Nat) (t : MachineState) (fuel gas : Nat) :
    Option (Cursor × Pick) → Prop
  | none => Archive.last.read t = true ∧ gas=0
  | some (cur,pk) => Present z left right t stop pk ∧ State layout ctx stop tl tr k quota t cur fuel gas

def Run (layout : Fork z left right b) (ctx : Ctx) (stop : Nat)
    (tl tr : Tr) (k quota fuel : Nat) (h : Hash) (l : Code) (s : MachineState)
    (gas : Nat) (o : Log × Option (Cursor × Pick)) :=
  ∃ t c g, Covers h l s t c o.1 ∧ Frame z s t stop ∧ c+g≤gas ∧
    Outcome layout ctx stop tl tr k quota t fuel g o.2

theorem pool_same (a : Pool layout ctx s stop tl tr k 0 e p) (m : Archive.Same s t 0 Heap.pairs) :
    Pool layout ctx t stop tl tr k 0 e p := by
  have := a.limits;have := right.sorted
  have : Heap.values ≤ Heap.pairs := by decide
  have : Heap.start ≤ Heap.values := by decide
  have q : Quiet z s t stop := ⟨fun _ l => m _ (Nat.zero_le _) (by omega),
    fun _ _ h _ => m _ (Nat.zero_le _) (by omega)⟩
  exact ⟨a.waiting.quiet q a.rightTree.limits.1,
    a.leftTree.copy (q.subtree layout.left (by omega)),
    a.rightTree.copy (q.subtree layout.right (le_refl _))⟩

theorem State.copy (a : State layout ctx stop tl tr k quota s cur fuel gas)
    (m : Archive.Same s t 0 Heap.pairs) : State layout ctx stop tl tr k quota t cur fuel gas := by
  have := z.sorted;have : Heap.values ≤ Heap.pairs := by decide
  cases a with
  | lazy u l f g h => exact .lazy (pool_same u m) l ((m _ (by omega) (by omega)).trans f) g h
  | batch d f =>
    have := d.lim
    obtain ⟨p,pt,x⟩ := d.ptr
    exact .batch ⟨d.hd.copy (fun _ h => m _ (by omega) (by omega)),d.fin,d.lim,
      p,(m _ (by omega) (by omega)).trans pt,x.copy layout.children d.fin
        (m.sub (Nat.zero_le _) (by omega)) (m.sub (Nat.zero_le _) (le_refl _))⟩
        ((m _ (by omega) (by omega)).trans f)

end Root

end A156.Sign

end

-- ShrincsGolfCandidate.SignerRootCode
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
open Pack A156.Flow A156.Trace A156.Frozen A156.Paid
open Queue (atPos Deck Track Loaded Touched bins tagOf which Pass every)
open Heap (Block Channel Fork Before)
open Dir (code pairID)
open Strip (Packed Fits)
open A156.Sign.Compact (Column)
open Record (Data get_index ptr)
open Gather (Page Change Pivot Target Produced Valid pivot mv slice)
open Discover (Piece Out)
open Clear (Heads)
open Layout (fetch fetch_ok fetch_next headerOK as_rd)
open Dir (Arena Covered Entries keys PairsFit)
open Record (Cache outputs)
open Merge (fList cList)
open Witness (Supports Rep)
open Join (Effect Stage)
open Compress (fromHash toHash Port Inputs Words stamp atPort)
open Record (Destination Extended Catalog Preserved)
open Advance (Live Quiet CacheAt Waiting closed Reply Rise Display Lists lhs rhs Counters Returned ticket)
open Offer (add_left add_right Edit)
open Advance (frontL frontR rest)
open Fill (Pool)
open Enroll (active hits offered series)
open Pull (Chosen)
open Archive (Saved Present Value)
open Fill (Next weight)
open Advance (Appears)
namespace Root

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {g : Deck} {col bias shift : Nat} {z : Block}
  {α : Type} {zs ys : List α} {v : α} {f : α → Nat} {xs ns ms : List Node}
variable {left right child : Block} {ch : Channel} {o : Bool} {lo hi lo' hi' : Nat}
    {cs : Nat → List Nat} {gs : Deck} {val : α → Node} {ds : List Nat} {key : Node}
    {ls rs : List Node} {ls' rs' : List VT} {ps : List Pair}
variable {rev : Bool} {h₀ : Half} {gL gR : Deck} {child' : Block}
variable {layout : Fork z left right b} {other : Block} {nt it : Nat}
variable {vs xs' ys' pre tail : List VT} {x₀ y₀ : VT} {d : Before z right}
variable {e : Half}
variable {base tree : Nat} {v₀ : VT} {ts : List Pick}
variable {dst : Nat} {qs : List Pair}
variable {hist out : Entries} {pair : Pair} {pk : Pick} {stop : Nat}
  {ctx : Ctx} {tip : Bool}
variable {vs : List Node} {endAt : Nat}
variable {nl nr v : Node}  {mode : Bool} {xys : List Nat}
variable {more : List VT} {x₀ : VT} {p' q' : Nat}
open Witness (lows)

variable {ready dirty : Bool} {st st' : St} {tr tl tr' : Tr} {pick : Option VT}

open A156.P2.Hard (prior)

variable {p' q' : Nat} {hs : List Pick} {lSt rSt : St} {dl dr : Before z child}

variable {i' j' k' m' n' : Nat} {items more rows pivots : List Pick}
  {link addr col₀ : Nat} {hd : Pick}

variable {cur cur' : Cursor} {quota fuel gas cost extra : Nat}
  {choice : Option (Cursor × Pick)} {lg : Log}

def modeRead := fetch .x12 .x1 136
def normal : Cond := ⟨.eq,.x12,.x0,by decide,by decide⟩
def clean : Cond := ⟨.eq,.x11,.x0,by decide,by decide⟩
def rejected := li .x26 0
def replace (filter : Bool) := Publish.fallback filter ++ Archive.nextPair
def resume := fork clean (replace true) (rejected.reserve 3)
def firstFill := Rolling.code
def handle (fallback : Code) := fork Fill.absent fallback Pull.pop
def start (fallback : Code) := firstFill ++ handle fallback
def advanceCode := modeRead.reserve 3 ++ fork normal (start resume) Archive.nextPair
def searchCode := start (replace false)

theorem lengths : firstFill.length=438 ∧ Archive.nextPair.length=33 := by
  constructor
  · exact Rolling.code_len
  · decide +kernel

theorem fallback_length (f : Bool) :
    (replace f).length = 1311+(Publish.publish f).length := by
  simp only [replace,Publish.fallback,List.length_append,Threaded.code_len,lengths.2]
  omega

theorem short :
    (replace true).length+1 < 2^18 ∧ (replace false).length+2 < 2^18 ∧
    resume.length+2 < 2^18 ∧ (start resume).length+2 < 2^18 ∧
    Archive.nextPair.length+1 < 2^18 ∧ Pull.pop.length+1 < 2^18 := by
  simp only [start,handle,resume,List.length_append,Batch.split_length,
    fallback_length,lengths.1,lengths.2,Pull.valid.2]
  decide +kernel

theorem valid_replace (filter : Bool) : Emit.valid (replace filter)=true := by
  rw [replace,Emit.valid_append,Publish.fallback_valid,Archive.next_valid];rfl

theorem mode_run (h : Hash) (f : s.getReg .x1=w z.base) (m : rd s (z.base+136)=w i) :
    Exec h (modeRead.reserve 3) s (modeRead.next s) 3 0 0 ∧
      Clobber s (modeRead.next s) 12 12 ∧ normal.read (modeRead.next s) = (w i==w 0) := by
  refine ⟨Pack.exec h ?_ (by decide) (by decide),?_,?_⟩
  · rw [modeRead,fetch_ok,f,w_add];exact headerOK (by decide) (by decide)
  · intro r e;cases r <;> first | exact absurd e (by decide) | rfl
  · change (s.getMem (s.getReg .x1+w 136) == w 0) = _
    rw [f,w_add,as_rd,m]

theorem read_archive (h : Hash) (a : Saved z left right s stop n items)
    (md : rd s (z.base+136)=w 1) (fr : s.getReg .x1=w z.base) (layout : Fork z left right b) :
    Run layout ctx stop tl tr k quota fuel h Archive.nextPair s (32+10*n)
      ([],fromList (items.take (fuel+1))) := by
  obtain ⟨t,c,j,x,r,m,out,le⟩ := Archive.next_run h layout a fr
  have := z.sorted;have := layout.right.before;have := right.sorted;have := a.fin
  have f : Frame z s t stop :=
    ⟨(r _ (by decide)).trans fr,r _ (by decide),m.widen (by omega) (by omega)⟩
  cases items with
  | nil => exact ⟨_,c,0,Covers.nop x,f,by omega,⟨out,rfl⟩⟩
  | cons pk rest =>
    have mode : rd t (z.base+136)=w 1 := (m.before (by omega) (by omega)).trans md
    exact ⟨_,c,10*j,Covers.nop x,f,le,⟨out.1,.batch out.2 mode⟩⟩

theorem resume_ok : Emit.valid resume=true := by
  apply Batch.split_ok (valid_replace true) (by decide +kernel)
  rw [fallback_length]
  decide +kernel

theorem valid_advance : Emit.valid advanceCode=true := by
  have inner : Emit.valid (handle resume)=true := by
    apply Batch.split_ok resume_ok Pull.valid.1
    simp only [resume,Batch.split_length,fallback_length,Pull.valid.2]
    decide +kernel
  have full : Emit.valid (start resume)=true := by
    rw [start,firstFill,Emit.valid_append,Rolling.valid,inner];rfl
  rw [advanceCode,Emit.valid_append,show Emit.valid (modeRead.reserve 3)=true by decide +kernel,
    Bool.true_and]
  apply Batch.split_ok full Archive.next_valid
  simp only [start,handle,resume,List.length_append,Batch.split_length,fallback_length,Pull.valid.2,
    lengths.1,lengths.2]
  decide +kernel

theorem valid_search : Emit.valid searchCode=true := by
  rw [searchCode,start,firstFill,Emit.valid_append,Rolling.valid,Bool.true_and]
  apply Batch.split_ok (valid_replace false) Pull.valid.1
  rw [fallback_length,Pull.valid.2]
  decide +kernel

theorem code_room : advanceCode.length < 61000 ∧ searchCode.length < 61000 := by
  simp only [advanceCode,searchCode,start,handle,resume,List.length_append,Batch.split_length,
    fallback_length,Pull.valid.2,lengths.1,lengths.2]
  decide +kernel

theorem reject_run (h : Hash) (a : Reply s 0 false) :
    Exec h (rejected.reserve 3) s (rejected.next s) 3 0 0 ∧
    Clobber s (rejected.next s) 26 26 ∧ Archive.last.read (rejected.next s)=true := by
  refine ⟨Pack.exec h (by trivial) (by decide) (by decide),?_,rfl⟩
  intro r e;cases r <;> first | exact absurd e (by decide) | rfl

end Root

end A156.Sign

end

-- ShrincsGolfCandidate.SignerRootRead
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
open Pack A156.Flow A156.Trace A156.Frozen A156.Paid
open Queue (atPos Deck Track Loaded Touched bins tagOf which Pass every)
open Heap (Block Channel Fork Before)
open Dir (code pairID)
open Strip (Packed Fits)
open A156.Sign.Compact (Column)
open Record (Data get_index ptr)
open Gather (Page Change Pivot Target Produced Valid pivot mv slice)
open Discover (Piece Out)
open Clear (Heads)
open Layout (fetch fetch_ok fetch_next headerOK as_rd)
open Dir (Arena Covered Entries keys PairsFit)
open Record (Cache outputs)
open Merge (fList cList)
open Witness (Supports Rep)
open Join (Effect Stage)
open Compress (fromHash toHash Port Inputs Words stamp atPort)
open Record (Destination Extended Catalog Preserved)
open Advance (Live Quiet CacheAt Waiting closed Reply Rise Display Lists lhs rhs Counters Returned ticket)
open Offer (add_left add_right Edit)
open Advance (frontL frontR rest)
open Fill (Pool)
open Enroll (active hits offered series)
open Pull (Chosen)
open Archive (Saved Present Value)
open Fill (Next weight)
open Advance (Appears)
namespace Root

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {g : Deck} {col bias shift : Nat} {z : Block}
  {α : Type} {zs ys : List α} {v : α} {f : α → Nat} {xs ns ms : List Node}
variable {left right child : Block} {ch : Channel} {o : Bool} {lo hi lo' hi' : Nat}
    {cs : Nat → List Nat} {gs : Deck} {val : α → Node} {ds : List Nat} {key : Node}
    {ls rs : List Node} {ls' rs' : List VT} {ps : List Pair}
variable {rev : Bool} {h₀ : Half} {gL gR : Deck} {child' : Block}
variable {layout : Fork z left right b} {other : Block} {nt it : Nat}
variable {vs xs' ys' pre tail : List VT} {x₀ y₀ : VT} {d : Before z right}
variable {e : Half}
variable {base tree : Nat} {v₀ : VT} {ts : List Pick}
variable {dst : Nat} {qs : List Pair}
variable {hist out : Entries} {pair : Pair} {pk : Pick} {stop : Nat}
  {ctx : Ctx} {tip : Bool}
variable {vs : List Node} {endAt : Nat}
variable {nl nr v : Node}  {mode : Bool} {xys : List Nat}
variable {more : List VT} {x₀ : VT} {p' q' : Nat}
open Witness (lows)

variable {ready dirty : Bool} {st st' : St} {tr tl tr' : Tr} {pick : Option VT}

open A156.P2.Hard (prior)

variable {p' q' : Nat} {hs : List Pick} {lSt rSt : St} {dl dr : Before z child}

variable {i' j' k' m' n' : Nat} {items more rows pivots : List Pick}
  {link addr col₀ : Nat} {hd : Pick}

variable {cur cur' : Cursor} {quota fuel gas cost extra : Nat}
  {choice : Option (Cursor × Pick)} {lg : Log}

theorem queue_read (h : Hash) (a : Pool layout ctx s stop tl tr k 0 e p)
    (q : e.q=pk::ts) (fr : s.getReg .x1=w z.base) (id : s.getReg .x10=w p)
    (cl : closed e=true) :
    ∃ t j, Exec h Pull.pop s t 20 0 0 ∧ Clobber s t 3 30 ∧ Edit z s t stop ∧
      Present z left right t stop pk ∧ Pool layout ctx t stop tl tr k 0 {e with q:=ts} j := by
  obtain ⟨t,j,c,reg,w,sel,r,l,y⟩ := Pull.pop_run h a q fr id
  have pair := Bool.and_eq_true_iff.mp cl
  exact ⟨_,j,c,reg,w,⟨_,_,sel,r.leftTree.at pair.1 r.waiting.viewL l,
    r.rightTree.at pair.2 r.waiting.viewR y⟩,r⟩

theorem no_head (a : Reply s p ready) (x : Lists layout s xs' ys' p ts) :
    Fill.absent.read s = true ↔ ts=[] := by
  have := x.lt
  change (s.getReg .x10 == w 0)=true ↔ _
  rw [a.id,beq_iff_eq,w_eq (by omega) (by decide),x.zero]

theorem flag (a : Reply s p ready) : clean.read s = ready := by
  change (s.getReg .x11 == 0)=_
  rw [a.flag];cases ready <;> rfl

def spareBatch (z left right : Block) (tl tr : Tr) :=
  Publish.cost z left right tl tr + 32 + 10*left.cap

def fallbackResult (h : Hash) (ctx : Ctx) (b : Nat) (tl tr : Tr) (k fuel : Nat) (e : Half) :=
  let x := Batch.outcome h ctx tl (k-1) 0 e.l
  let y := Batch.outcome h ctx tr (k-1) 1 e.r
  (x.1++y.1,fromList ((series e b x.2.2 y.2.2).take fuel))

theorem replace_run (h : Hash) (a : Pool layout ctx s stop tl tr k 0 e p)
    (fr : s.getReg .x1=w z.base) (dl : (plan tl).height≤8) (dr : (plan tr).height≤8) (atRoot : z.base=Heap.start) :
    Run layout ctx stop tl tr k quota fuel h (replace true) s (spareBatch z left right tl tr)
      (fallbackResult h ctx b tl tr k (fuel+1) e) := by
  obtain ⟨u,r,f,x,y⟩ := Publish.fallback_run h true a fr dl dr atRoot
  obtain ⟨t,c,g,cov,w,le,out⟩ := read_archive (ctx:=ctx) (tl:=tl) (tr:=tr) (k:=k)
    (quota:=quota) (fuel:=fuel) h x f.batch f.frame layout
  have mem := (f.edit.widen (show z.base+80 ≤ z.base+136 by omega) (le_refl _)).trans w.mem
  have ec : Exec h Archive.nextPair u t c 0 0 := by
    have ck := cov.exec
    simpa only [blocks,List.map_nil,List.sum_nil,List.length_nil,Nat.mul_zero,Nat.add_zero] using ck
  refine ⟨t,_,g,r.post ec,⟨w.frame,w.keep.trans f.keep,mem⟩,?_,out⟩
  unfold spareBatch;omega

def restResult (h : Hash) (ctx : Ctx) (b : Nat) (tl tr : Tr) (k n : Nat) (e : Half) :
    Log × Option (Cursor × Pick) :=
  if closed e then fallbackResult h ctx b tl tr k (n-(pairs b e.xs e.ys).length) e else ([],none)

def onFill (h : Hash) (ctx : Ctx) (b : Nat) (tl tr : Tr) (k n : Nat) (e : Half) :
    Log × Option (Cursor × Pick) :=
  match e.q with
  | [] => restResult h ctx b tl tr k n e
  | p::ps => ([],some (.lazy ctx b n tl tr k {e with q:=ps},p))

theorem reference (h : Hash) (ctx : Ctx) (b : Nat) (tl tr : Tr) (k n : Nat) (e : Half) :
    play h (advance (.lazy ctx b n tl tr k e)).run =
      let o := Fill.result h ctx b tl tr k 0 (tl.cap+tr.cap) e
      let x := onFill h ctx b tl tr k n o.2.2
      (o.1++x.1,x.2) := by
  rw [advance,Record.bind_plays]
  unfold Fill.result
  simp only [Nat.mul_zero,Nat.zero_add]
  generalize play h (fillM _ _ _ _ _).run = w
  rcases w with ⟨lg,flag,f⟩
  cases eq : f.q with
  | cons => simp only [onFill,eq,Record.play_pure]
  | nil =>
    simp only [onFill,eq,restResult,closed]
    by_cases hcl : (f.l.clean && f.r.clean)=true
    · simp only [if_pos hcl,Record.bind_plays,Record.play_pure,List.append_nil,fallbackResult,Batch.outcome,Enroll.series_eq]
    · simp only [Bool.eq_false_iff.mpr hcl,Bool.false_eq_true,if_false,Record.play_pure]

theorem resume_run (h : Hash) (a : Pool layout ctx s stop tl tr k 0 e p)
    (fr : s.getReg .x1=w z.base) (dl : (plan tl).height≤8) (dr : (plan tr).height≤8) (atRoot : z.base=Heap.start)
    (rep : Reply s p (closed e)) (q : e.q=[]) (cnt : Count b j e) (lim : j+(fuel+1)=quota) :
    Run layout ctx stop tl tr k quota fuel h resume s (4+spareBatch z left right tl tr)
      (restResult h ctx b tl tr k quota e) := by
  rw [restResult,cnt.limit q,show quota-j=fuel+1 by omega]
  have y := flag rep
  split
  next c =>
    obtain ⟨t,d,g,x,m,l,u⟩ := replace_run (quota:=quota) (fuel:=fuel) h a fr dl dr atRoot
    exact ⟨_,_,_,Covers.yes (y.trans c) (by decide) x,m,by omega,u⟩
  next c =>
    have f := Bool.eq_false_iff.mpr c
    rw [f] at rep y
    rw [a.waiting.lists.zero.mpr q] at rep
    obtain ⟨x,r,o⟩ := reject_run h rep
    exact ⟨_,_,0,Covers.nop (Exec.no (l:=replace true) y (by rw [fallback_length];decide +kernel) x),
      ⟨(r _ (by decide)).trans fr,r _ (by decide),fun _ _ _ _ _ => rfl⟩,by unfold spareBatch;omega,o,rfl⟩

end Root

end A156.Sign

end

-- ShrincsGolfCandidate.SignerRootStart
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
open Pack A156.Flow A156.Trace A156.Frozen A156.Paid
open Queue (atPos Deck Track Loaded Touched bins tagOf which Pass every)
open Heap (Block Channel Fork Before)
open Dir (code pairID)
open Strip (Packed Fits)
open A156.Sign.Compact (Column)
open Record (Data get_index ptr)
open Gather (Page Change Pivot Target Produced Valid pivot mv slice)
open Discover (Piece Out)
open Clear (Heads)
open Layout (fetch fetch_ok fetch_next headerOK as_rd)
open Dir (Arena Covered Entries keys PairsFit)
open Record (Cache outputs)
open Merge (fList cList)
open Witness (Supports Rep)
open Join (Effect Stage)
open Compress (fromHash toHash Port Inputs Words stamp atPort)
open Record (Destination Extended Catalog Preserved)
open Advance (Live Quiet CacheAt Waiting closed Reply Rise Display Lists lhs rhs Counters Returned ticket)
open Offer (add_left add_right Edit)
open Advance (frontL frontR rest)
open Fill (Pool)
open Enroll (active hits offered series)
open Pull (Chosen)
open Archive (Saved Present Value)
open Fill (Next weight)
open Advance (Appears)
namespace Root

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {g : Deck} {col bias shift : Nat} {z : Block}
  {α : Type} {zs ys : List α} {v : α} {f : α → Nat} {xs ns ms : List Node}
variable {left right child : Block} {ch : Channel} {o : Bool} {lo hi lo' hi' : Nat}
    {cs : Nat → List Nat} {gs : Deck} {val : α → Node} {ds : List Nat} {key : Node}
    {ls rs : List Node} {ls' rs' : List VT} {ps : List Pair}
variable {rev : Bool} {h₀ : Half} {gL gR : Deck} {child' : Block}
variable {layout : Fork z left right b} {other : Block} {nt it : Nat}
variable {vs xs' ys' pre tail : List VT} {x₀ y₀ : VT} {d : Before z right}
variable {e : Half}
variable {base tree : Nat} {v₀ : VT} {ts : List Pick}
variable {dst : Nat} {qs : List Pair}
variable {hist out : Entries} {pair : Pair} {pk : Pick} {stop : Nat}
  {ctx : Ctx} {tip : Bool}
variable {vs : List Node} {endAt : Nat}
variable {nl nr v : Node}  {mode : Bool} {xys : List Nat}
variable {more : List VT} {x₀ : VT} {p' q' : Nat}
open Witness (lows)

variable {ready dirty : Bool} {st st' : St} {tr tl tr' : Tr} {pick : Option VT}

open A156.P2.Hard (prior)

variable {p' q' : Nat} {hs : List Pick} {lSt rSt : St} {dl dr : Before z child}

variable {i' j' k' m' n' : Nat} {items more rows pivots : List Pick}
  {link addr col₀ : Nat} {hd : Pick}

variable {cur cur' : Cursor} {quota fuel gas cost extra : Nat}
  {choice : Option (Cursor × Pick)} {lg : Log}


theorem start_run (h : Hash) (a : Pool layout ctx s stop tl tr k 0 e p)
    (fr : s.getReg .x1=w z.base) (dl : (plan tl).height≤8) (dr : (plan tr).height≤8) (atRoot : z.base=Heap.start)
    (cl : closed e=true) (md : rd s (z.base+136)=0) (cnt : Count b j e) (lim : j+(fuel+1)=quota) :
    Run layout ctx stop tl tr k quota fuel h (start resume) s (32+due z left right tl tr e)
      (play h (advance (.lazy ctx b quota tl tr k e)).run) := by
  rw [reference]
  obtain ⟨u,c,id,r,y⟩ := Rolling.root_fill h a cl fr dl dr atRoot
  have count := after_fill h ctx tl tr k 0 (tl.cap+tr.cap) cnt
  generalize Fill.result h ctx b tl tr k 0 (tl.cap+tr.cap) e=act at r y count ⊢
  rcases act with ⟨lg,flag,f⟩
  change Fill.Exit layout ctx s u stop tl tr k 0 8 c e flag f id at y
  change Covers h firstFill s u (8+c) lg at r
  change Count b j f at count
  have no := no_head y.reply y.ready.waiting.lists
  have frame := (y.regs .x1 (by decide)).trans fr
  have hit := y.found
  have bill := y.bill
  have := room y.ready
  have := room a
  cases q : f.q with
  | nil =>
    rw [q] at hit
    have hf : flag=false := hit
    rw [hf] at bill
    simp only [onFill,q]
    obtain ⟨t,d,g,rr,mm,bb,out⟩ := resume_run h y.ready frame dl dr atRoot y.reply q count lim
    refine ⟨_,_,_,r.seq (Covers.yes (no.mpr q) short.2.2.2.2.2 rr),
      ⟨mm.frame,mm.keep.trans (y.regs _ (by decide)),(y.edit.returned y.regs).edit.trans mm.mem⟩,?_,out⟩
    simp only [Fill.extra,Bool.false_eq_true,if_false,Fill.rate] at bill
    unfold spareBatch at bb
    unfold due fixed Fill.rate;omega
  | cons pk ps =>
    rw [q] at hit
    have hf : flag=true := hit
    rw [hf] at bill
    have clean := y.clean hf
    obtain ⟨t,m,x,reg,mem,pk',pool⟩ := queue_read h y.ready q frame y.reply.id clean
    have w := y.edit.trans mem
    have bad := Bool.eq_false_iff.mpr (mt no.mp (by rw [q];simp))
    have md' := (w.keep _ (le_refl _) (by have := z.sorted;omega)).trans md
    simp only [onFill,q,List.append_nil]
    refine ⟨_,_,_,r.post (Exec.no bad short.2.2.1 x),
      ⟨(reg _ (by decide)).trans frame,(reg _ (by decide)).trans (y.regs _ (by decide)),
        w.range.widen (by omega) (le_refl _)⟩,?_,pk',.lazy pool clean md' (count.pop q) (by omega)⟩
    simp only [Fill.extra,if_true,Fill.rate] at bill
    simp only [due,Fill.rate,show weight {f with q:=ps}=weight f by rfl]
    omega

theorem advance_run (h : Hash) (a : State layout ctx stop tl tr k quota s cur (fuel+1) gas)
    (fr : s.getReg .x1=w z.base) (dl : (plan tl).height≤8) (dr : (plan tr).height≤8) (atRoot : z.base=Heap.start) :
    Run layout ctx stop tl tr k quota fuel h advanceCode s (39+gas) (play h (advance cur).run) := by
  have copy : Archive.Same s (modeRead.next s) 0 Heap.pairs := fun _ _ _ => rfl
  cases a with
  | @lazy e p j _ pool cl md cnt rem =>
    obtain ⟨x,r,mode⟩ := mode_run (i:=0) h fr md
    have f := (r .x1 (by decide)).trans fr
    obtain ⟨t,c,g,cov,w,le,out⟩ := start_run h (pool_same pool copy) f dl dr atRoot cl md cnt rem
    exact ⟨_,_,_,Covers.pre x (Covers.yes (mode.trans (by decide)) short.2.2.2.2.1 cov),
      ⟨w.frame,w.keep.trans (r _ (by decide)),w.mem⟩,by omega,out⟩
  | @batch items n _ sav md =>
    obtain ⟨x,r,mode⟩ := mode_run h fr md
    have f := (r .x1 (by decide)).trans fr
    have same : Saved z left right (modeRead.next s) stop n items := by
      have := sav.lim
      have : Heap.values ≤ Heap.pairs := by decide
      obtain ⟨p,pt,tab⟩ := sav.ptr
      exact ⟨sav.hd.copy (fun _ _ => rfl),sav.fin,sav.lim,p,pt,tab.copy layout.children sav.fin
        (copy.sub (Nat.zero_le _) (by omega)) (copy.sub (Nat.zero_le _) (le_refl _))⟩
    obtain ⟨t,c,g,cov,w,le,out⟩ := read_archive (ctx:=ctx) (tl:=tl) (tr:=tr) (k:=k)
      (quota:=quota) (fuel:=fuel) h same md f layout
    rw [advance,Record.play_pure]
    exact ⟨_,_,_,Covers.pre x (Covers.no (mode.trans (by decide)) short.2.2.2.1 cov),
      ⟨w.frame,w.keep.trans (r _ (by decide)),w.mem⟩,by omega,out⟩

end Root

end A156.Sign

end

-- ShrincsGolfCandidate.SignerRootAll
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
open Pack A156.Flow A156.Trace A156.Frozen A156.Paid
open Queue (atPos Deck Track Loaded Touched bins tagOf which Pass every)
open Heap (Block Channel Fork Before)
open Dir (code pairID)
open Strip (Packed Fits)
open A156.Sign.Compact (Column)
open Record (Data get_index ptr)
open Gather (Page Change Pivot Target Produced Valid pivot mv slice)
open Discover (Piece Out)
open Clear (Heads)
open Layout (fetch fetch_ok fetch_next headerOK as_rd)
open Dir (Arena Covered Entries keys PairsFit)
open Record (Cache outputs)
open Merge (fList cList)
open Witness (Supports Rep)
open Join (Effect Stage)
open Compress (fromHash toHash Port Inputs Words stamp atPort)
open Record (Destination Extended Catalog Preserved)
open Advance (Live Quiet CacheAt Waiting closed Reply Rise Display Lists lhs rhs Counters Returned ticket)
open Offer (add_left add_right Edit)
open Advance (frontL frontR rest)
open Fill (Pool)
open Enroll (active hits offered series)
open Pull (Chosen)
open Archive (Saved Present Value)
open Fill (Next weight)
open Advance (Appears)
namespace Root

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {g : Deck} {col bias shift : Nat} {z : Block}
  {α : Type} {zs ys : List α} {v : α} {f : α → Nat} {xs ns ms : List Node}
variable {left right child : Block} {ch : Channel} {o : Bool} {lo hi lo' hi' : Nat}
    {cs : Nat → List Nat} {gs : Deck} {val : α → Node} {ds : List Nat} {key : Node}
    {ls rs : List Node} {ls' rs' : List VT} {ps : List Pair}
variable {rev : Bool} {h₀ : Half} {gL gR : Deck} {child' : Block}
variable {layout : Fork z left right b} {other : Block} {nt it : Nat}
variable {vs xs' ys' pre tail : List VT} {x₀ y₀ : VT} {d : Before z right}
variable {e : Half}
variable {base tree : Nat} {v₀ : VT} {ts : List Pick}
variable {dst : Nat} {qs : List Pair}
variable {hist out : Entries} {pair : Pair} {pk : Pick} {stop : Nat}
  {ctx : Ctx} {tip : Bool}
variable {vs : List Node} {endAt : Nat}
variable {nl nr v : Node}  {mode : Bool} {xys : List Nat}
variable {more : List VT} {x₀ : VT} {p' q' : Nat}
open Witness (lows)

variable {ready dirty : Bool} {st st' : St} {tr tl tr' : Tr} {pick : Option VT}

open A156.P2.Hard (prior)

variable {p' q' : Nat} {hs : List Pick} {lSt rSt : St} {dl dr : Before z child}

variable {i' j' k' m' n' : Nat} {items more rows pivots : List Pick}
  {link addr col₀ : Nat} {hd : Pick}

variable {cur cur' : Cursor} {quota fuel gas cost extra : Nat}
  {choice : Option (Cursor × Pick)} {lg : Log}

def empty (tl tr : Tr) : Half := ⟨St.init tl,St.init tr,[],[],[]⟩

theorem init_clean (tr : Tr) : (St.init tr).clean=true := by
  induction tr <;> simp [St.init,St.clean, *]

theorem empty_closed (tl tr : Tr) : closed (empty tl tr)=true := by
  simp only [closed,empty,init_clean,Bool.and_self]

def dispatch (h : Hash) (ctx : Ctx) (b : Nat) (tl tr : Tr) (k : Nat) (e : Half) :
    Log × Option Pick :=
  match e.q with
  | [] =>
    let x := Batch.outcome h ctx tl (k-1) 0 e.l
    let y := Batch.outcome h ctx tr (k-1) 1 e.r
    (x.1++y.1,(pairs b x.2.2 y.2.2).head?)
  | p::_ => ([],some p)

theorem search_reference (h : Hash) (ctx : Ctx) (b : Nat) (tl tr : Tr) (k n : Nat) :
    play h (searchM ctx (.join b n tl tr) k).run =
      let o := Fill.result h ctx b tl tr k 0 (tl.cap+tr.cap) (empty tl tr)
      let x := dispatch h ctx b tl tr k o.2.2
      (o.1++x.1,x.2) := by
  rw [searchM,Record.bind_plays]
  unfold Fill.result empty
  simp only [Nat.mul_zero,Nat.zero_add]
  generalize play h (fillM _ _ _ _ _).run = w
  rcases w with ⟨lg,flag,f⟩
  cases eq : f.q <;> simp only [dispatch,eq,Record.bind_plays,Record.play_pure,List.append_nil,Batch.outcome]

def Picked (z left right : Block) (s : MachineState) (stop : Nat) : Option Pick → Prop
 | none => Archive.last.read s = true
 | some pk => Present z left right s stop pk

theorem pick_head (a : Archive.Result z left right s stop n items) :
    Picked z left right s stop items.head? := by
  cases items with
  | nil => exact a
  | cons => exact a.1

theorem dispatch_run (h : Hash) (a : Pool layout ctx s stop tl tr k 0 e p)
    (fr : s.getReg .x1=w z.base) (dl : (plan tl).height≤8) (dr : (plan tr).height≤8) (atRoot : z.base=Heap.start) (q : e.q=[]) :
    let o := dispatch h ctx b tl tr k e
    ∃ t c, Covers h (replace false) s t c o.1 ∧ Frame z s t stop ∧
      c ≤ spareBatch z left right tl tr ∧ Picked z left right t stop o.2 := by
  obtain ⟨u,r,f,x,y⟩ := Publish.fallback_run h false a fr dl dr atRoot
  simp only [Publish.seen,Bool.false_eq_true,if_false,Enroll.none_old Select.noneSeen rfl rfl] at x
  obtain ⟨t,c,n,w,g,m,out,le⟩ := Archive.next_run h layout x f.frame
  have mem := (f.edit.widen (show z.base+80 ≤ z.base+136 by omega) (le_refl _)).trans
    (m.widen (by omega) (by have := z.sorted;have := layout.right.before;have := right.sorted
                            have := x.fin;omega))
  simp only [dispatch,q]
  exact ⟨_,_,r.post w,⟨(g _ (by decide)).trans f.frame,(g _ (by decide)).trans f.keep,mem⟩,
    by unfold spareBatch;omega,pick_head out⟩

theorem search_run (h : Hash) (n : Nat) (a : Pool layout ctx s stop tl tr k 0 (empty tl tr) p)
    (fr : s.getReg .x1=w z.base) (dl : (plan tl).height≤8) (dr : (plan tr).height≤8) (atRoot : z.base=Heap.start) :
    let o := play h (searchM ctx (.join b n tl tr) k).run
    ∃ t c, Covers h searchCode s t c o.1 ∧ Frame z s t stop ∧
      c ≤ 32+due z left right tl tr (empty tl tr) ∧ Picked z left right t stop o.2 := by
  rw [search_reference]
  generalize eq : empty tl tr=e at a ⊢
  have cl := empty_closed tl tr
  rw [eq] at cl
  obtain ⟨u,c,id,r,y⟩ := Rolling.root_fill h a cl fr dl dr atRoot
  generalize Fill.result h ctx b tl tr k 0 (tl.cap+tr.cap) e=act at r y ⊢
  rcases act with ⟨lg,flag,f⟩
  change Fill.Exit layout ctx s u stop tl tr k 0 8 c e flag f id at y
  change Covers h firstFill s u (8+c) lg at r
  have no := no_head y.reply y.ready.waiting.lists
  have frame := (y.regs .x1 (by decide)).trans fr
  have hit := y.found
  have bill := y.bill
  have := room y.ready
  have := room a
  cases q : f.q with
  | nil =>
    rw [q] at hit
    have hf : flag=false := hit
    rw [hf] at bill
    simp only [dispatch,q]
    obtain ⟨t,d,rr,mm,bb,out⟩ := dispatch_run h y.ready frame dl dr atRoot q
    simp only [dispatch,q] at rr out
    refine ⟨_,_,r.seq (Covers.yes (no.mpr q) short.2.2.2.2.2 rr),
      ⟨mm.frame,mm.keep.trans (y.regs _ (by decide)),(y.edit.returned y.regs).edit.trans mm.mem⟩,?_,out⟩
    simp only [Fill.extra,Bool.false_eq_true,if_false,Fill.rate] at bill
    unfold spareBatch at bb
    unfold due fixed Fill.rate;omega
  | cons pk ps =>
    rw [q] at hit
    have hf : flag=true := hit
    rw [hf] at bill
    have clean := y.clean hf
    obtain ⟨t,m,x,reg,mem,pk',pool⟩ := queue_read h y.ready q frame y.reply.id clean
    have w := y.edit.trans mem
    have bad := Bool.eq_false_iff.mpr (mt no.mp (by rw [q];simp))
    simp only [dispatch,q,List.append_nil]
    refine ⟨_,_,r.post (Exec.no bad short.2.1 x),
      ⟨(reg _ (by decide)).trans frame,(reg _ (by decide)).trans (y.regs _ (by decide)),
        w.range.widen (by omega) (le_refl _)⟩,?_,pk'⟩
    simp only [Fill.extra,if_true,Fill.rate] at bill
    unfold due Fill.rate;omega

end Root

end A156.Sign

end

-- ShrincsGolfCandidate.SignerSetupTable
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
open Pack A156.Flow A156.Trace A156.Frozen A156.Paid
open Queue (atPos Deck Track Loaded Touched bins tagOf which Pass every)
open Heap (Block Channel Fork Before)
open Dir (code pairID)
open Strip (Packed Fits)
open A156.Sign.Compact (Column)
open Record (Data get_index ptr)
open Gather (Page Change Pivot Target Produced Valid pivot mv slice)
open Discover (Piece Out)
open Clear (Heads)
open Layout (fetch fetch_ok fetch_next headerOK as_rd)
open Dir (Arena Covered Entries keys PairsFit)
open Record (Cache outputs)
open Merge (fList cList)
open Witness (Supports Rep)
open Join (Effect Stage)
open Compress (fromHash toHash Port Inputs Words stamp atPort)
open Record (Destination Extended Catalog Preserved)
open Advance (Live Quiet CacheAt Waiting closed Reply Rise Display Lists lhs rhs Counters Returned ticket)
open _root_.A156.Sign.Offer (add_left add_right Edit)
open Advance (frontL frontR rest)
open Fill (Pool)
open Enroll (active hits offered series)
open Pull (Chosen)
open Archive (Saved Present Value)
open Fill (Next weight)
open Advance (Appears)
namespace Setup

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {z left right : Block} {tl tr : Tr} {nl nr : Node}
    {addr parent point firstA secondA base tree delta dst src stop : Nat}
    {ctx : Ctx} {tip : Bool} {layout : Fork z left right b}
    {ns ms xs ys : List Nat} {extra quota : Nat}

/-- A static image segment. Only the word contents, alignment and range are needed. -/
structure Table (s : MachineState) (addr : Nat) (ns : List Nat) : Prop where
  low : toHash+64 ≤ addr
  high : addr + 8*ns.length ≤ 2^24
  al : addr%8=0
  read : ∀ i, i < ns.length → rd s (addr+8*i)=w (ns.getD i 0)

theorem Table.copy (a : Table s addr ns)
    (e : ∀ p, toHash+64 ≤ p → p < 2^24 → rd t p=rd s p) : Table t addr ns :=
  ⟨a.low,a.high,a.al,fun i hi => (e _ (by have := a.low;omega)
    (by have := a.high;omega)).trans (a.read i hi)⟩

theorem Table.take (a : Table s addr (ns++ms)) : Table s addr ns := by
  have h := a.high
  rw [List.length_append] at h
  refine ⟨a.low,by omega,a.al,?_⟩
  intro i hi
  rw [a.read _ (by rw [List.length_append];omega)]
  simp [List.getD,List.getElem?_append_left hi]

theorem Table.skip (a : Table s addr (ns++ms)) : Table s (addr+8*ns.length) ms := by
  have h := a.high
  rw [List.length_append] at h
  refine ⟨by have := a.low;omega,by omega,by have := a.al;omega,?_⟩
  intro i hi
  rw [show addr+8*ns.length+8*i=addr+8*(ns.length+i) by omega,
    a.read _ (by rw [List.length_append];omega)]
  simp [List.getD,List.getElem?_append_right (Nat.le_add_right ns.length i)]

theorem Table.access (a : Table s addr ns) (lt : i+8 ≤ 8*ns.length) (al : i%8=0) :
    accessValid (w (addr+i)) 8=true :=
  A156.Sign.access (by have := a.high;omega) (by have := a.al;omega)

def twin (x y : Nat) := x+2^32*y

theorem low_mul {n : Nat} (h : 0 < n) (x y : Nat) (hx : x<n) :
    ((x+n*y)*n)%(n*n)/n = x := by
  rw [Nat.add_mul,Nat.mul_comm n y,Nat.mul_assoc,Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right hx h)]
  exact Nat.mul_div_cancel _ h

theorem twin_low (hx : x < 2^32) (_hy : y < 2^32) :
    (w (twin x y) <<< (32:Nat)) >>> (32:Nat) = w x := by
  apply BitVec.eq_of_toNat_eq
  have h : twin x y < 2^64 := by unfold twin;omega
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow,w_nat h,w_nat (by omega : x < 2^64),show (2:Nat)^64=2^32*2^32 by decide]
  exact low_mul (by decide) x y hx

theorem twin_high (hx : x < 2^32) (hy : y < 2^32) :
    w (twin x y) >>> (32:Nat) = w y := by
  apply BitVec.eq_of_toNat_eq
  have h : twin x y < 2^64 := by unfold twin;omega
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,w_nat h,w_nat (by omega)]
  unfold twin
  rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt hx,Nat.zero_add]

/-- Two doublewords per descriptor. Pointer fields count aligned words.
    The owner adjustment is either zero or one byte from the header. -/
def markDelta (d : Nat) := if d=0 then 0 else 1
def slotTag (n : Nat) := if n=0 then 0 else n.log2+1

def ptrs (z p a f : Nat) :=
  z/8 + 2^21*(p/8) + 2^42*(a/8) + 2^63*f

def detail (b cap hd tag : Nat) :=
  b/8 + 2^21*cap + 2^34*(hd/256) + 2^59*tag

def entry (z : Block) (parent a b base delta : Nat) :=
  [ptrs z.base parent a (markDelta delta),
   detail b z.cap base (slotTag z.slots)]

def HeaderBits (hd d : Nat) : Prop :=
  hd < 2^33 ∧ hd%256 = 0 ∧ (d=0 ∨ d=hd/2^16%256*2^48)

def CompactBlock (z : Block) : Prop :=
  z.cap < 8192 ∧ z.length = (if z.slots=0 then z.cap else 3*z.cap) ∧
  (z.slots=0 ∨ ∃ i : Fin 20, z.slots=2^i.val)

structure Row (s : MachineState) (z : Block) (addr parent a b base delta : Nat) : Prop where
  table : Table s addr (entry z parent a b base delta)
  fields : HeaderBits base delta
  prev : parent < 2^24 ∧ parent%8=0
  small : z.slots ≤ 2^19
  one : a%8=0 ∧ a+24 ≤ 2^24
  two : b%8=0 ∧ b+24 ≤ 2^24
  compact : CompactBlock z

structure CursorReg (s : MachineState) (addr tree stop : Nat) : Prop where
  source : s.getReg .x27=w addr
  bias : s.getReg .x28=w tree
  limit : s.getReg .x29=w stop

end Setup

end A156.Sign

end

-- ShrincsGolfCandidate.SignerSetupRead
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
open Pack A156.Flow A156.Trace A156.Frozen A156.Paid
open Queue (atPos Deck Track Loaded Touched bins tagOf which Pass every)
open Heap (Block Channel Fork Before)
open Dir (code pairID)
open Strip (Packed Fits)
open A156.Sign.Compact (Column)
open Record (Data get_index ptr)
open Gather (Page Change Pivot Target Produced Valid pivot mv slice)
open Discover (Piece Out)
open Clear (Heads)
open Layout (fetch fetch_ok fetch_next headerOK as_rd)
open Dir (Arena Covered Entries keys PairsFit)
open Record (Cache outputs)
open Merge (fList cList)
open Witness (Supports Rep)
open Join (Effect Stage)
open Compress (fromHash toHash Port Inputs Words stamp atPort)
open Record (Destination Extended Catalog Preserved)
open Advance (Live Quiet CacheAt Waiting closed Reply Rise Display Lists lhs rhs Counters Returned ticket)
open _root_.A156.Sign.Offer (add_left add_right Edit)
open Advance (frontL frontR rest)
open Fill (Pool)
open Enroll (active hits offered series)
open Pull (Chosen)
open Archive (Saved Present Value)
open Fill (Next weight)
open Advance (Appears)
namespace Setup

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {z left right : Block} {tl tr : Tr} {nl nr : Node}
    {addr parent point firstA secondA base tree delta dst src stop : Nat}
    {ctx : Ctx} {tip : Bool} {layout : Fork z left right b}
    {ns ms xs ys : List Nat} {extra quota : Nat}

structure LoadedRow (s : MachineState) (z : Block) (parent a b base tree : Nat) : Prop where
  frame : s.getReg .x3=w z.base
  prev : s.getReg .x4=w parent
  aReg : s.getReg .x5=w a
  bReg : s.getReg .x6=w b
  slots : s.getReg .x11=w z.slots
  cap : s.getReg .x7=w z.cap
  links : s.getReg .x8=w z.links
  heads : s.getReg .x10=w z.heads
  head : s.getReg .x12=w base
  treeReg : s.getReg .x13=w tree
  chosen : s.getReg .x15=w z.chosen
  cells : s.getReg .x16=w z.cells

def unpackRow := many [
  fetch .x17 .x27 0,fetch .x18 .x27 8,
  shr .x14 .x17 63,
  shl .x3 .x17 43,shr .x3 .x3 43,shl .x3 .x3 3,
  shl .x4 .x17 22,shr .x4 .x4 43,shl .x4 .x4 3,
  shl .x5 .x17 1,shr .x5 .x5 43,shl .x5 .x5 3,
  shl .x6 .x18 43,shr .x6 .x6 43,shl .x6 .x6 3,
  shl .x7 .x18 30,shr .x7 .x7 51,
  shl .x12 .x18 5,shr .x12 .x12 39,shl .x12 .x12 8,
  shr .x11 .x18 59,li .x13 1,binary .SLL .x11 .x13 .x11,shr .x11 .x11 1,
  shr .x13 .x12 16,shl .x13 .x13 56,shr .x13 .x13 8,
  binary .MUL .x13 .x13 .x14,binary .ADD .x13 .x13 .x28,
  binary .SLTU .x8 .x0 .x11,binary .MUL .x8 .x7 .x8,shl .x8 .x8 1,
  binary .ADD .x8 .x8 .x7,immediate .ADDI .x8 .x8 1,
  immediate .ADDI .x14 .x7 1,shl .x14 .x14 3,immediate .ADDI .x15 .x3 256,
  binary .ADD .x15 .x15 .x14,binary .ADD .x16 .x15 .x14,
  shl .x8 .x8 5,binary .ADD .x8 .x16 .x8,
  shl .x10 .x14 2,binary .ADD .x10 .x8 .x10]

theorem unpack_ok (r : Row s z addr parent a b base delta) (c : CursorReg s addr tree stop) :
    unpackRow.ok s := by
  change accessValid (s.getReg .x27 + w 0) 8 = true ∧
    accessValid (s.getReg .x27 + w 8) 8 = true ∧ _
  rw [c.source,w_add,w_add]
  refine ⟨r.table.access (by simp [entry]) (by decide),
    r.table.access (by simp [entry]) (by decide),?_⟩
  repeat' first | exact True.intro | apply And.intro

def Pieces (v : Word) (x y : Nat) :=
  (v <<< (32:Nat)) >>> (32:Nat) = w x ∧ v >>> (32:Nat) = w y

theorem splitWord {v : Word} (hx : x<2^32) (hy : y<2^32) (val : v=w (twin x y)) :
    Pieces v x y := by
  subst v
  exact ⟨twin_low hx hy,twin_high hx hy⟩

attribute [local irreducible] twin

private def addressPart (v : Word) (k : Nat) := ((v <<< k) >>> (43:Nat)) <<< (3:Nat)
private def capacityPart (v : Word) := (v <<< (30:Nat)) >>> (51:Nat)
private def headerPart (v : Word) := ((v <<< (5:Nat)) >>> (39:Nat)) <<< (8:Nat)
private def bucketPart (v : Word) := (w 1 <<< (v.toNat%64)) >>> (1:Nat)
private def deltaPart (v f : Word) := (((v >>> (16:Nat)) <<< (56:Nat)) >>> (8:Nat)) * f
private def countPart (cap slots : Word) :=
  ((cap * (if (w 0).ult slots then 1#64 else 0#64)) <<< (1:Nat)) + cap + w 1

set_option maxHeartbeats 3200000 in
private theorem ptrs_read (x y a f : Nat)
    (hx : x < 2^24 ∧ x%8=0) (hy : y < 2^24 ∧ y%8=0)
    (ha : a < 2^24 ∧ a%8=0) (hf : f<2) :
    let v := w (ptrs x y a f)
    addressPart v 43 = w x ∧ addressPart v 22 = w y ∧ addressPart v 1 = w a ∧
      v >>> (63:Nat) = w f := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [ptrs,addressPart,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,w,BitVec.toNat_ofNat,Nat.mod_mul_mod] <;> omega

set_option maxHeartbeats 3200000 in
private theorem detail_read (b cap hd tag : Nat)
    (hb : b < 2^24 ∧ b%8=0) (hc : cap<8192) (hh : hd < 2^33 ∧ hd%256=0)
    (ht : tag<32) :
    let v := w (detail b cap hd tag)
    addressPart v 43 = w b ∧ capacityPart v = w cap ∧ headerPart v = w hd ∧
      v >>> (59:Nat) = w tag := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [detail,addressPart,capacityPart,headerPart,BitVec.toNat_ushiftRight,
      BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,w,
      BitVec.toNat_ofNat,Nat.mod_mul_mod] <;> omega

private theorem delta_read (hd d : Nat) (h : HeaderBits hd d) :
    deltaPart (w hd) (w (markDelta d)) = w d := by
  unfold deltaPart markDelta
  by_cases ne : d=0
  · rw [if_pos ne,ne]
    exact BitVec.mul_zero
  · rw [if_neg ne,show w 1 = 1#64 by rfl,BitVec.mul_one]
    have eq := h.2.2.resolve_left ne
    have small := h.1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow,w,BitVec.toNat_ofNat,Nat.mod_mul_mod]
    omega

private theorem tag_read (h : CompactBlock z) :
    slotTag z.slots < 32 ∧ bucketPart (w (slotTag z.slots)) = w z.slots := by
  have all : ∀ i : Fin 20, slotTag (2^i.val) < 32 ∧
      bucketPart (w (slotTag (2^i.val))) = w (2^i.val) := by decide +kernel
  rcases h.2.2 with zero|⟨i,eq⟩
  · rw [zero];decide +kernel
  · rw [eq];exact all i

private theorem count_read (h : CompactBlock z) (sm : z.slots ≤ 2^19) :
    countPart (w z.cap) (w z.slots) = w (z.length+1) := by
  unfold countPart
  rw [w_ult (by decide) (by omega),h.2.1]
  by_cases e : z.slots=0
  · rw [if_neg (by simp [e] : ¬decide (0<z.slots) = true),if_pos e,BitVec.mul_zero]
    change w 0 + w z.cap + w 1 = _
    rw [w_add,w_add,Nat.zero_add]
  · rw [if_pos (decide_eq_true (by omega : 0<z.slots)),if_neg e,BitVec.mul_one,
      w_shl,w_add,w_add]
    exact congrArg w (by omega)

private theorem words (r : Table s addr [x,y]) :
    rd s addr=w x ∧ rd s (addr+8)=w y :=
  ⟨r.read 0 (by simp),r.read 1 (by simp)⟩

set_option maxHeartbeats 3200000 in
theorem unpacked (r : Row s z addr parent a b base delta) (c : CursorReg s addr tree stop) :
    LoadedRow (unpackRow.next s) z parent a b base (delta+tree) := by
  have := r.one
  have := r.two
  have := z.sorted
  have : Heap.values < 2^24 := by decide
  have flag : markDelta delta < 2 := by unfold markDelta;split <;> decide
  obtain ⟨za,pa,aa,fa⟩ := ptrs_read z.base parent a (markDelta delta)
    ⟨by omega,z.alignment⟩ r.prev ⟨by omega,r.one.1⟩ flag
  obtain ⟨bound,bs⟩ := tag_read r.compact
  obtain ⟨ba,cp,hd,tg⟩ := detail_read b z.cap base (slotTag z.slots)
    ⟨by omega,r.two.1⟩ r.compact.1 ⟨r.fields.1,r.fields.2.1⟩ bound
  have da := delta_read base delta r.fields
  have cn := count_read r.compact r.small
  have tab:=r.table
  unfold entry at tab
  obtain ⟨d0,d1⟩ := words tab
  let leftWord := s.getMem (s.getReg .x27 + w 0)
  let rightWord := s.getMem (s.getReg .x27 + w 8)
  let frameWord := addressPart leftWord 43
  let capWord := capacityPart rightWord
  let slotWord := bucketPart (rightWord >>> (59:Nat))
  let addend := (capWord + w 1) <<< (3:Nat)
  let chosenWord := (frameWord + w 256) + addend
  let cellsWord := chosenWord + addend
  let linksWord := cellsWord + (countPart capWord slotWord <<< (5:Nat))
  have e : (unpackRow.next s).getReg .x3 = frameWord ∧
      (unpackRow.next s).getReg .x4 = addressPart leftWord 22 ∧
      (unpackRow.next s).getReg .x5 = addressPart leftWord 1 ∧
      (unpackRow.next s).getReg .x6 = addressPart rightWord 43 ∧
      (unpackRow.next s).getReg .x11 = slotWord ∧
      (unpackRow.next s).getReg .x7 = capWord ∧
      (unpackRow.next s).getReg .x8 = linksWord ∧
      (unpackRow.next s).getReg .x10 = linksWord + (addend <<< (2:Nat)) ∧
      (unpackRow.next s).getReg .x12 = headerPart rightWord ∧
      (unpackRow.next s).getReg .x13 =
        deltaPart (headerPart rightWord) (leftWord >>> (63:Nat)) + s.getReg .x28 ∧
      (unpackRow.next s).getReg .x15 = chosenWord ∧
      (unpackRow.next s).getReg .x16 = cellsWord :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  simp only [linksWord,cellsWord,chosenWord,addend,capWord,frameWord,slotWord,
    leftWord,rightWord,c.source,c.bias,w_add,Nat.add_zero,as_rd] at e
  simp only [d0,d1,za,pa,aa,fa,ba,cp,hd,tg,bs,da,cn] at e
  have shift : 8*(z.cap+1)*2^2=32*(z.cap+1) := by omega
  simp only [w_add,w_shl,show 2^3=8 by rfl,Nat.mul_comm (z.cap+1) 8,show 2^5=32 by rfl,
    shift,Nat.mul_comm (z.length+1) 32] at e
  obtain ⟨u3,u4,u5,u6,u11,u7,u8,u10,u12,u13,u15,u16⟩ := e
  exact ⟨u3,u4,u5,u6,u11,u7,u8,u10,u12,u13,u15,u16⟩

end Setup

end A156.Sign

end

-- ShrincsGolfCandidate.SignerSetupMask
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
open Pack A156.Flow A156.Trace A156.Frozen A156.Paid
open Queue (atPos Deck Track Loaded Touched bins tagOf which Pass every)
open Heap (Block Channel Fork Before)
open Dir (code pairID)
open Strip (Packed Fits)
open A156.Sign.Compact (Column)
open Record (Data get_index ptr)
open Gather (Page Change Pivot Target Produced Valid pivot mv slice)
open Discover (Piece Out)
open Clear (Heads)
open Layout (fetch fetch_ok fetch_next headerOK as_rd)
open Dir (Arena Covered Entries keys PairsFit)
open Record (Cache outputs)
open Merge (fList cList)
open Witness (Supports Rep)
open Join (Effect Stage)
open Compress (fromHash toHash Port Inputs Words stamp atPort)
open Record (Destination Extended Catalog Preserved)
open Advance (Live Quiet CacheAt Waiting closed Reply Rise Display Lists lhs rhs Counters Returned ticket)
open _root_.A156.Sign.Offer (add_left add_right Edit)
open Advance (frontL frontR rest)
open Fill (Pool)
open Enroll (active hits offered series)
open Pull (Chosen)
open Archive (Saved Present Value)
open Fill (Next weight)
open Advance (Appears)
namespace Setup

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {z left right : Block} {tl tr : Tr} {nl nr : Node}
    {addr parent point firstA secondA base tree delta dst src stop : Nat}
    {ctx : Ctx} {tip : Bool} {layout : Fork z left right b}
    {ns ms xs ys : List Nat} {extra quota : Nat}

def maskHeader := many [fetch .x17 .x5 16,fetch .x18 .x6 16,shl .x18 .x18 1,
  binary .ADD .x17 .x17 .x18,shl .x17 .x17 40,immediate .SLTIU .x18 .x11 1,
  binary .MUL .x17 .x17 .x18,binary .ADD .x12 .x12 .x17,immediate .ADDI .x27 .x27 16]

def Kind (z : Block) (s : MachineState) (a b key hd : Nat) : Prop :=
  (z.slots ≠ 0 ∧ key=hd) ∨
  (z.slots = 0 ∧ ∃ x y : Node, rd s (a+16)=w (x.toNat/2^128) ∧
    rd s (b+16)=w (y.toNat/2^128) ∧ hd=stamp key x y)

theorem mask_correct (r : LoadedRow s z parent a b base tree) (kind : Kind z s a b base dst)
    (sm : z.slots ≤ 2^19) : (maskHeader.next s).getReg .x12 = w dst := by
  change s.getReg .x12 + (((s.getMem (s.getReg .x5+w 16) +
    (s.getMem (s.getReg .x6+w 16) <<< (1:Nat))) <<< (40:Nat)) *
    (if (s.getReg .x11).ult (w 1) then (1:Word) else 0)) = _
  rw [r.head,r.aReg,r.bReg,w_add,w_add,as_rd,as_rd,r.slots,
    w_ult (by omega) (by decide)]
  rcases kind with ⟨ne,rfl⟩|⟨zero,x,y,hx,hy,rfl⟩
  · simp only [decide_eq_false (by omega : ¬z.slots < 1),Bool.false_eq_true,if_false,
      show (0:Word)=0#64 from rfl,BitVec.mul_zero,BitVec.add_zero]
  · rw [zero,hx,hy]
    rw [if_pos (by decide),show (1:Word)=1#64 by rfl,BitVec.mul_one]
    simp only [w_shl,w_add,stamp,hi,Nat.mul_zero,Nat.add_zero,
      show 2^1=2 by rfl, Nat.mul_comm (y.toNat/2^128) 2]

theorem mask_run (h : Hash) (r : LoadedRow s z parent a b base tree) (kind : Kind z s a b base dst)
    (sm : z.slots ≤ 2^19) (al : a%8=0 ∧ a+24≤2^24) (bl : b%8=0 ∧ b+24≤2^24)
    (c : CursorReg s addr x stop) :
    Exec h (maskHeader.reserve 14) s (maskHeader.next s) 14 0 0 ∧
      LoadedRow (maskHeader.next s) z parent a b dst tree ∧
      CursorReg (maskHeader.next s) (addr+16) x stop ∧ Clobber s (maskHeader.next s) 3 27 := by
  have ok : maskHeader.ok s := by
    change accessValid (s.getReg .x5+w 16) 8=true ∧ accessValid (s.getReg .x6+w 16) 8=true ∧ _
    rw [r.aReg,r.bReg,w_add,w_add]
    exact ⟨access (by omega) (by omega), access (by omega) (by omega),by exact ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩⟩
  refine ⟨Pack.exec h ok (by decide) (by decide),
    ⟨r.frame,r.prev,r.aReg,r.bReg,r.slots,r.cap,r.links,r.heads,mask_correct r kind sm,
      r.treeReg,r.chosen,r.cells⟩,⟨?_,c.bias,c.limit⟩,?_⟩
  · change s.getReg .x27+w 16=_
    rw [c.source,w_add]
  · intro i e;cases i <;> first | exact absurd e (by decide) | rfl

end Setup

end A156.Sign

end

-- ShrincsGolfCandidate.SignerSetupWrite
section
-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 132000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048

namespace A156.Sign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv (execute_ordinary execute_hash)
open A156.Yukon (log log_map log_query log_pure log_bind)
open Pack A156.Flow A156.Trace A156.Frozen A156.Paid
open Queue (atPos Deck Track Loaded Touched bins tagOf which Pass every)
open Heap (Block Channel Fork Before)
open Dir (code pairID)
open Strip (Packed Fits)
open A156.Sign.Compact (Column)
open Record (Data get_index ptr)
open Gather (Page Change Pivot Target Produced Valid pivot mv slice)
open Discover (Piece Out)
open Clear (Heads)
open Layout (fetch fetch_ok fetch_next headerOK as_rd)
open Dir (Arena Covered Entries keys PairsFit)
open Record (Cache outputs)
open Merge (fList cList)
open Witness (Supports Rep)
open Join (Effect Stage)
open Compress (fromHash toHash Port Inputs Words stamp atPort)
open Record (Destination Extended Catalog Preserved)
open Advance (Live Quiet CacheAt Waiting closed Reply Rise Display Lists lhs rhs Counters Returned ticket)
open _root_.A156.Sign.Offer (add_left add_right Edit)
open Advance (frontL frontR rest)
open Fill (Pool)
open Enroll (active hits offered series)
open Pull (Chosen)
open Archive (Saved Present Value)
open Fill (Next weight)
open Advance (Appears)
namespace Setup

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {z left right : Block} {tl tr : Tr} {nl nr : Node}
    {addr parent point firstA secondA base tree delta dst src stop : Nat}
    {ctx : Ctx} {tip : Bool} {layout : Fork z left right b}
    {ns ms xs ys : List Nat} {extra quota : Nat}

def deposit (s : MachineState) (addr : Nat) : List Word → MachineState
  | [] => s
  | v::xs => deposit (wr s addr v) (addr+8) xs

structure Written (t : MachineState) (addr : Nat) (xs : List Word) : Prop where
  read : ∀ i, i < xs.length → rd t (addr+8*i)=xs.getD i 0

theorem deposit_ok {ws : List Word} (room : addr + 8*ws.length ≤ 2^64) (s : MachineState) :
    let t := deposit s addr ws
    Local s t addr (addr+8*ws.length) ∧ Written t addr ws := by
  induction ws generalizing addr s with
  | nil => exact ⟨.refl,⟨fun i lt => absurd lt (Nat.not_lt_zero _)⟩⟩
  | cons x xs ih =>
    rw [List.length_cons] at room
    obtain ⟨loc,ok⟩ := ih (addr:=addr+8) (by omega) (wr s addr x)
    simp only [deposit,List.length_cons]
    refine ⟨(Local.write (by omega) (by omega) (by omega)).trans
      (loc.widen (by omega) (by omega)),⟨?_⟩⟩
    intro i hi
    rw [List.length_cons] at hi
    cases i with
    | zero =>
      change rd _ addr = x
      rw [loc addr (by omega) (by omega),rd_here]
    | succ i =>
      rw [show addr+8*(i+1)=addr+8+8*i by omega,ok.read i (by omega)]
      rfl

theorem Written.copy {ws : List Word} (a : Written s addr ws)
    (h : ∀ p, addr ≤ p → p < addr+8*ws.length → rd t p=rd s p) : Written t addr ws :=
  ⟨fun i hi => (h _ (by omega) (by omega)).trans (a.read i hi)⟩

def contents (z : Block) (parent a b base tree : Nat) : List Word :=
  [w z.cells,w a,w b,w z.slots,w z.cap,w z.chosen,w z.links,w z.heads,w base,w tree,0,w parent,
    0,0,0,0,0,0]

def written (s : MachineState) (z : Block) (parent a b base tree : Nat) :=
  deposit (wr s z.links 0) z.base (contents z parent a b base tree)


abbrev SafeReg := {i : Reg // i ≠ .x31}

def outputRegs (s : MachineState) (regs : List SafeReg) := regs.map fun r => s.getReg r.val

def save (x : SafeReg) (off : Nat) : List SafeReg → Pack
  | [] => Pack.skip
  | i::rs => Pack.seq (store .eight x.val i.val (BitVec.ofNat 12 off) x.property i.property)
      (save x (off+8) rs)

theorem deposit_reg (s : MachineState) (addr : Nat) (vs : List Word) (i : Reg) :
    (deposit s addr vs).getReg i=s.getReg i := by
  induction vs generalizing s addr with
  | nil => rfl
  | cons _ _ ih => rw [deposit,ih];rfl

theorem save_run (regs : List SafeReg) (x : SafeReg) (off : Nat) (bound : off+8*regs.length≤2048)
    (frame : s.getReg x.val=w base) (al : (base+off)%8=0)
    (fit : base+off+8*regs.length ≤ 2^24) :
    (save x off regs).ok s ∧ (save x off regs).next s=deposit s (base+off) (outputRegs s regs) := by
  induction regs generalizing s off with
  | nil => exact ⟨trivial,rfl⟩
  | cons i rs ih =>
    rw [List.length_cons] at bound fit
    have aux := ih (s:=wr s (base+off) (s.getReg i.val)) (off+8) (by omega) frame (by omega) (by omega)
    have mv : outputRegs (wr s (base+off) (s.getReg i.val)) rs=outputRegs s rs := by
      simp only [outputRegs,wr,wo_store]
    rw [mv,← Nat.add_assoc] at aux
    rw [save]
    simp only [Pack.seq,store,Span.bytes,Span.write,Pack.digit (by omega : off < 2048),
      frame,w_add]
    exact ⟨⟨access (by omega) al,aux.1⟩,aux.2⟩

def regs : List SafeReg :=
 [⟨.x16,by decide⟩,⟨.x5,by decide⟩,⟨.x6,by decide⟩,⟨.x11,by decide⟩,⟨.x7,by decide⟩,⟨.x15,by decide⟩,⟨.x8,by decide⟩,⟨.x10,by decide⟩,⟨.x12,by decide⟩,⟨.x13,by decide⟩,⟨.x0,by decide⟩,⟨.x4,by decide⟩,⟨.x0,by decide⟩,⟨.x0,by decide⟩,⟨.x0,by decide⟩,⟨.x0,by decide⟩,⟨.x0,by decide⟩,⟨.x0,by decide⟩]

def writeRow := Pack.seq (store .eight .x8 .x0 0) (save ⟨.x3,by decide⟩ 0 regs)

theorem put_then (q : Pack) (x : s.getReg .x8=w addr)
    (ok : accessValid (w addr) 8=true)
    (y : q.ok (wr s addr 0) ∧ q.next (wr s addr 0)=t) :
    (Pack.seq (store .eight .x8 .x0 0) q).ok s ∧ (Pack.seq (store .eight .x8 .x0 0) q).next s=t := by
  simp only [Pack.seq,store,Span.bytes,Span.write,show signExtend12 0=w 0 from rfl,
    x,w_add,Nat.add_zero,get_zero]
  exact ⟨⟨ok,y.1⟩,y.2⟩

def Step (q : Pack) (s t : MachineState) := q.ok s ∧ q.next s=t

theorem write_aux (rs : List SafeReg) (r : LoadedRow s z parent a b base tree)
    (len : rs.length=18) (eq : outputRegs (wr s z.links 0) rs=contents z parent a b base tree) :
    Step (Pack.seq (store .eight .x8 .x0 0) (save ⟨.x3,by decide⟩ 0 rs))
      s (written s z parent a b base tree) := by
  have hl := z.sorted;have := z.aligned;have : Heap.values+8 ≤ 2^24 := by decide
  have f : (wr s z.links 0).getReg .x3=w z.base := r.frame
  have x := save_run (s:=wr s z.links 0) rs ⟨.x3,by decide⟩ 0 (by rw [len];decide) f
    z.alignment (by rw [len];omega)
  rw [eq] at x
  have ok : accessValid (w z.links) 8=true := access (by omega) (by omega)
  exact put_then _ r.links ok x

theorem write_step (r : LoadedRow s z parent a b base tree) :
    Step writeRow s (written s z parent a b base tree) := by
  have eq : outputRegs (wr s z.links 0) regs=contents z parent a b base tree := by
    simp only [regs,outputRegs,wr,List.map_cons,List.map_nil,wo_store,r.frame,r.prev,r.aReg,
      r.bReg,r.slots,r.cap,r.links,r.heads,r.head,r.treeReg,r.chosen,r.cells,get_zero,contents]
  exact write_aux regs r rfl eq

structure Installed (z : Block) (s : MachineState) (parent a b base tree : Nat) : Prop where
  hdr : Written s z.base (contents z parent a b base tree)
  idx : rd s z.links=0
  heads : Heads z s

theorem Installed.copy (r : Installed z s parent a b base tree)
    (m : Archive.Same s t z.base z.endAt) : Installed z t parent a b base tree := by
  have := z.sorted
  have h := r.hdr.copy (t:=t) (fun p l u => m _ l (by simp only [contents,List.length_cons,List.length_nil] at u;omega))
  exact ⟨h,(m _ (by omega) (by omega)).trans r.idx,fun i hi =>
    (m _ (by omega) (by unfold Block.endAt;omega)).trans (r.heads i hi)⟩

theorem write_effect (r : LoadedRow s z parent a b base tree) :
    let t := writeRow.next s
    Local s t z.base z.heads ∧ Written t z.base (contents z parent a b base tree) ∧
    rd t z.links=0 := by
  rw [(write_step r).2]
  have := z.sorted;have : Heap.values < 2^64 := by decide
  have size : (contents z parent a b base tree).length=18 := rfl
  obtain ⟨m,hd⟩ := deposit_ok (addr:=z.base) (ws:=contents z parent a b base tree)
    (by rw [size];omega) (wr s z.links 0)
  exact ⟨(Local.write (by omega) (by omega) (by omega)).trans (m.widen (le_refl _) (by omega)),
    hd,(m _ (by omega) (by omega)).trans rd_here⟩

end Setup

end A156.Sign

end

