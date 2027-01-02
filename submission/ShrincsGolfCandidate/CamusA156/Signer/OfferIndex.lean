-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Signer.AdvanceLeaf
import ShrincsGolfCandidate.CamusText.MathBlocks

-- ShrincsGolfCandidate.SignerAdvanceTip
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
namespace Advance

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {g : Deck} {col bias shift : Nat} {z : Block}
  {α : Type} {zs ys : List α} {v : α} {f : α → Nat} {xs ns ms : List Node}
variable {left right child : Block} {ch : Channel} {o : Bool} {lo hi lo' hi' : Nat}
    {cs : Nat → List Nat} {gs : Deck} {val : α → Node} {ds : List Nat} {key : Node}
    {ls rs : List Node} {ls' rs' : List VT} {ps : List Pair}
variable {rev : Bool} {h₀ : Half} {gL gR : Deck} {child' : Block}
variable {layout : Fork z left right b} {other : Block} {nt it : Nat}
variable {vs xs' ys' pre : List VT} {x₀ y₀ : VT} {d : Before z right}
variable {e : Half}
variable {base tree : Nat} {v₀ : VT} {ts : List Pick}
variable {dst : Nat} {qs : List Pair}
variable {hist out : Entries} {pair : Pair} {pk : Pick} {stop : Nat}
  {ctx : Ctx} {tip : Bool}
variable {vs : List Node} {endAt : Nat}
variable {nl nr v : Node} {g : Arena} {mode : Bool} {xys : List Nat}
variable {more : List VT} {x₀ : VT} {p' q' : Nat}
open Witness (lows)

variable {ready dirty ok : Bool} {st st' : St} {tr tl tr' : Tr} {pick : Option VT}

open A156.P2.Hard (prior)

def oneLeaf := Tip.enter false ++ fork Tip.atEnd (fail.reserve 4) (Tip.takeOne ++ issue)

theorem leaf_valid : Emit.valid oneLeaf = true := by decide +kernel

theorem ticket_ite (d : Bool) (x : VT) (n : Nat) :
    ticket n (if d then none else some x) = if d then 0 else n := by cases d <;> rfl

theorem run_tip (h : Hash) (port : Port ctx k i base tree true)
    (d : Leaf z s base tree a b (ctx.lv k i).1 (ctx.lv k i).2 vs)
    (fr : s.getReg .x1 = w z.base) (un : vs.Nodup) (fin : z.endAt ≤ stop) :
    let o := play h (nextM ctx (.tip z.cap) k i (.tip vs)).run
    ∃ t, Covers h oneLeaf s t 532 o.1 ∧ Returned z s t stop ∧
      Rise (.tip vs) o.2.2 o.2.1 ∧
      Reply t (ticket (prior o.2.2).length o.2.1) o.2.2.clean ∧
      ∃ ns, o.2.2 = .tip ns ∧ Leaf z t base tree a b (ctx.lv k i).1 (ctx.lv k i).2 ns := by
  obtain ⟨enter,ready⟩ := Tip.enter_run (mode:=false) (z:=z) (vs:=vs) h
    ⟨fr,d.header,d.count,d.catalog⟩
  have save := (Tip.entry_regs false s).wider (le_refl _) (show 27 ≤ 30 by decide)
  have me (p : Nat) : rd (Tip.entry false s) p = rd s p := by
    simp only [rd,MachineState.getMem,Tip.entry_mem]
  have := z.sorted;have := d.cap
  rw [nextM]
  split
  next lt =>
    have br := Bool.eq_false_iff.mpr (mt (Tip.atEnd_iff ready).mp lt.ne)
    obtain ⟨u,run,reg,m,r,ne⟩ := Tip.take_run h port ready lt
    obtain ⟨v,x,rg,y,c,o⟩ := issue_run h r.regs.frame r.regs.dest.arg ne
    have total := Covers.pre enter (Covers.no br (l:=(fail.reserve 4))
      (by decide) (run.post x))
    rw [Record.bind_plays]
    simp only [Record.play_pure,List.append_nil]
    refine ⟨v,total.relax (by decide),⟨(save.trans (reg.wider (by decide) (by decide))).trans
      (rg.wider (by decide) (by decide)),?_,?_,?_⟩,tip_rise un _,?_,_,rfl,saved_leaf r y c⟩
    · have f : Effect s (Tip.entry false s) (z.base+80) stop := fun _ _ _ _ _ => me _
      exact (f.trans (m.widen (by omega) fin)).trans (.localMem (y.widen (le_refl _) (by omega)))
    · have : Heap.values < 2^64 := by decide
      exact (y _ (by omega) (by omega)).trans ((m.before (by omega) (by omega)).trans (me _))
    · intro p lo hi;have : Heap.values < 2^64 := by decide
      exact (y _ (by omega) (by omega)).trans ((m.before hi (by omega)).trans (me _))
    · rw [ticket_ite,St.clean,clean_snoc un]
      exact o
  next ge =>
    have br := (Tip.atEnd_iff ready).mpr (by omega)
    obtain ⟨run,reg,out⟩ := fail_run h (Tip.entry false s)
    have total := enter.seq (Exec.yes br (l':=Tip.takeOne++issue) (by decide +kernel) run)
    rw [Record.play_pure]
    refine ⟨_,(Covers.nop total).relax (by decide),
      ⟨save.trans (reg.wider (by decide) (by decide)),fun _ _ _ _ _ => me _,me _,fun _ _ _ => me _⟩,
      Rise.same _,?_,_,rfl,d.copy ⟨fun _ _ => me _,fun _ _ _ _ => me _⟩ fin⟩
    rw [St.clean,decide_eq_true un]
    exact out

end Advance

end A156.Sign

end

-- ShrincsGolfCandidate.SignerAdvanceQueue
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
namespace Advance

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {g : Deck} {col bias shift : Nat} {z : Block}
  {α : Type} {zs ys : List α} {v : α} {f : α → Nat} {xs ns ms : List Node}
variable {left right child : Block} {ch : Channel} {o : Bool} {lo hi lo' hi' : Nat}
    {cs : Nat → List Nat} {gs : Deck} {val : α → Node} {ds : List Nat} {key : Node}
    {ls rs : List Node} {ls' rs' : List VT} {ps : List Pair}
variable {rev : Bool} {h₀ : Half} {gL gR : Deck} {child' : Block}
variable {layout : Fork z left right b} {other : Block} {nt it : Nat}
variable {vs xs' ys' pre : List VT} {x₀ y₀ : VT} {d : Before z right}
variable {e : Half}
variable {base tree : Nat} {v₀ : VT} {ts : List Pick}
variable {dst : Nat} {qs : List Pair}
variable {hist out : Entries} {pair : Pair} {pk : Pick} {stop : Nat}
  {ctx : Ctx} {tip : Bool}
variable {vs : List Node} {endAt : Nat}
variable {nl nr v : Node} {g : Arena} {mode : Bool} {xys : List Nat}
variable {more : List VT} {x₀ : VT} {p' q' : Nat}
open Witness (lows)

variable {ready dirty ok : Bool} {st st' : St} {tr tl tr' : Tr} {pick : Option VT}

open A156.P2.Hard (prior)

variable {p' q' : Nat} {hs : List Pick} {lSt rSt : St} {dl dr : Before z child}

abbrev lhs (layout : Fork z left right b) := layout.left.deck .discovery false
abbrev rhs (layout : Fork z left right b) := layout.right.deck .discovery true

def Front (layout : Fork z left right b) (s : MachineState) (xs ys : List VT) (p : Nat)
    (q : List Pick) :=
  if xs.length = ys.length then
    Track (lhs layout) s (fun j u => atPos xs j u.1 ∧ atPos ys ys.length u.2) p q
  else
    Track (rhs layout) s (fun j u => atPos xs xs.length u.1 ∧ atPos ys j u.2) p q

structure Lists (layout : Fork z left right b) (s : MachineState)
    (xs ys : List VT) (p : Nat) (q : List Pick) : Prop where
  eq : xs.length=ys.length ∨ xs.length=ys.length+1
  leftLine : Loaded (lhs layout) s (bins xs (which b) every)
  rightLine : Loaded (rhs layout) s (bins ys (which b) every)
  front : Front layout s xs ys p q

theorem Lists.zero (a : Lists layout s xs' ys' p ts) : p=0 ↔ ts=[] := by
  have u := a.front;unfold Front at u;split at u <;> exact u.zero

theorem Lists.lt (a : Lists layout s xs' ys' p ts) : p < 65536 := by
  cases ts with
  | nil => rw [a.zero.mpr rfl];decide
  | cons pk qs =>
    have u := a.front;unfold Front at u;split at u
    · exact u.head.2.1.trans_lt (lhs layout).short
    · exact u.head.2.1.trans_lt (rhs layout).short

theorem Lists.empty (a : Lists layout s xs' ys' p ts) (e : ts=[]) :
    Lists layout s xs' ys' 0 [] :=
  (a.zero.mpr e) ▸ e ▸ a

def frontL (xs ys : List VT) (p : Nat) := if xs.length = ys.length then p else xs.length
def frontR (xs ys : List VT) (p : Nat) := if xs.length = ys.length then ys.length else p
def rest (layout : Fork z left right b) (s : MachineState) (xs ys : List VT) (p : Nat) :=
  if xs.length = ys.length then (lhs layout).next s p else (rhs layout).next s p

theorem Lists.pop (a : Lists layout s xs' ys' p (pk::ts)) :
    atPos xs' (frontL xs' ys' p) pk.1 ∧ atPos ys' (frontR xs' ys' p) pk.2 ∧
    Lists layout s xs' ys' (rest layout s xs' ys' p) ts := by
  have v := a.front
  simp only [frontL,frontR,rest]
  unfold Front at v
  split <;> rename_i eq
  · rw [if_pos eq] at v
    exact ⟨v.head.2.2.1.1,v.head.2.2.1.2,a.eq,a.leftLine,a.rightLine,
      by rw [Front,if_pos eq];exact v.head.2.2.2⟩
  · rw [if_neg eq] at v
    exact ⟨v.head.2.2.1.1,v.head.2.2.1.2,a.eq,a.leftLine,a.rightLine,
      by rw [Front,if_neg eq];exact v.head.2.2.2⟩

theorem snoc_pos (xs : List α) (v : α) : atPos (xs++[v]) (xs++[v]).length v :=
  ⟨by simp,by simp⟩

theorem new_left (eq : xs'.length=ys'.length)
    (left' : Loaded (lhs layout) s (bins (xs'++[x₀]) (which b) every))
    (right' : Loaded (rhs layout) s (bins ys' (which b) every)) :
    Lists layout s (xs'++[x₀]) ys' ((rhs layout).start s (which b x₀))
      ((ys'.filter fun y => agree b x₀.val y.val).map fun y => (x₀,y)) := by
  refine ⟨Or.inr (by simp [eq]),left',right',?_⟩
  rw [Front,if_neg (by simp [eq])]
  exact (right'.right layout.buckets x₀).map fun _ _ e => ⟨snoc_pos _ _,e⟩

theorem new_right (eq : xs'.length=ys'.length+1)
    (left' : Loaded (lhs layout) s (bins xs' (which b) every))
    (right' : Loaded (rhs layout) s (bins (ys'++[y₀]) (which b) every)) :
    Lists layout s xs' (ys'++[y₀]) ((lhs layout).start s (which b y₀))
      ((xs'.filter fun x => agree b x.val y₀.val).map fun x => (x,y₀)) := by
  refine ⟨Or.inl (by simp [eq]),left',right',?_⟩
  rw [Front,if_pos (by simp [eq])]
  exact (left'.left layout.buckets y₀).map fun _ _ e => ⟨e,snoc_pos _ _⟩

end Advance

end A156.Sign

end

-- ShrincsGolfCandidate.SignerAdvanceKeep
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
namespace Advance

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {g : Deck} {col bias shift : Nat} {z : Block}
  {α : Type} {zs ys : List α} {v : α} {f : α → Nat} {xs ns ms : List Node}
variable {left right child : Block} {ch : Channel} {o : Bool} {lo hi lo' hi' : Nat}
    {cs : Nat → List Nat} {gs : Deck} {val : α → Node} {ds : List Nat} {key : Node}
    {ls rs : List Node} {ls' rs' : List VT} {ps : List Pair}
variable {rev : Bool} {h₀ : Half} {gL gR : Deck} {child' : Block}
variable {layout : Fork z left right b} {other : Block} {nt it : Nat}
variable {vs xs' ys' pre : List VT} {x₀ y₀ : VT} {d : Before z right}
variable {e : Half}
variable {base tree : Nat} {v₀ : VT} {ts : List Pick}
variable {dst : Nat} {qs : List Pair}
variable {hist out : Entries} {pair : Pair} {pk : Pick} {stop : Nat}
  {ctx : Ctx} {tip : Bool}
variable {vs : List Node} {endAt : Nat}
variable {nl nr v : Node}  {mode : Bool} {xys : List Nat}
variable {more : List VT} {x₀ : VT} {p' q' : Nat}
open Witness (lows)

variable {ready dirty ok : Bool} {st st' : St} {tr tl tr' : Tr} {pick : Option VT}

open A156.P2.Hard (prior)

variable {p' q' : Nat} {hs : List Pick} {lSt rSt : St} {dl dr : Before z child}

/-- Heads live in the parent, links in the unused output lanes of its children. -/
structure Still (z left right : Block) (s t : MachineState) : Prop where
  heads : ∀ p, z.heads ≤ p → p < z.endAt → rd t p = rd s p
  lhs : ∀ p, left.disc ≤ p → p < left.cells → rd t p = rd s p
  rhs : ∀ p, right.disc ≤ p → p < right.cells → rd t p = rd s p

def Retains (g : Deck) (s t : MachineState) :=
  ∀ k, Queue.Used g k → rh t k = rh s k

theorem retained (d : Before z child)
    (h : ∀ p, z.heads ≤ p → p < z.endAt → rd t p = rd s p)
    (x : ∀ p, child.disc ≤ p → p < child.cells → rd t p = rd s p) :
    Retains (d.deck .discovery o) s t := by
  intro p e
  apply rh_copy e.ok.lt
  have := z.aligned
  have := child.aligned
  rcases d.regions _ _ e with a|a
  · apply h <;> omega
  · change child.disc ≤ p ∧ _ at a
    apply x <;> omega

theorem Retains.line (m : Retains g s t) (a : Loaded g s cs) : Loaded g t cs :=
  a.copy (fun q e => m _ (.inl ⟨q,e,.inl rfl⟩)) (fun q e => m _ (.inl ⟨q,e,.inr rfl⟩))
    (fun j l h => m _ (.inr ⟨j,l,h,rfl⟩))

theorem Retains.read (m : Retains g s t) (l : 0 < i) (e : i ≤ g.cap) :
    g.next t i = g.next s i := m _ (.inr ⟨i,l,e,rfl⟩)

theorem Lists.keep (a : Lists layout s xs' ys' p ts) (m : Still z left right s t) :
    Lists layout t xs' ys' p ts := by
  have x : Retains (lhs layout) s t := retained layout.left m.heads m.lhs
  have y : Retains (rhs layout) s t := retained layout.right m.heads m.rhs
  refine ⟨a.eq,x.line a.leftLine,y.line a.rightLine,?_⟩
  have f := a.front
  unfold Front at f ⊢
  split <;> rename_i e
  · rw [if_pos e] at f
    exact f.copy (fun _ => x.read) (fun _ _ _ _ a => a)
  · rw [if_neg e] at f
    exact f.copy (fun _ => y.read) (fun _ _ _ _ a => a)

theorem Still.copy (a : Quiet z s t stop) (f : Fork z left right b) (l : right.endAt ≤ stop) :
    Still z left right s t := by
  have := z.sorted;have := left.sorted;have := right.sorted
  have := f.left.before;have := f.children.before
  constructor <;> intro p lo hi <;> apply a.fixed <;> omega

theorem Still.left_call (f : Fork z left right b) (m : Returned left s t right.base) :
    Still z left right s t := by
  have := f.left.before;have := z.sorted;have := left.sorted;have := right.sorted
  exact ⟨fun _ _ h => m.edit.before (by omega) (by omega),m.lanes,
    fun _ h l => m.edit.after (by omega) (by omega)⟩

theorem Still.right_call (f : Fork z left right b) (m : Returned right s t stop) :
    Still z left right s t := by
  have := f.right.before;have := f.children.before;have := z.sorted
  have := left.sorted;have := right.sorted
  exact ⟨fun _ _ h => m.edit.before (by omega) (by omega),
    fun _ _ l => m.edit.before (by omega) (by omega),m.lanes⟩

theorem Still.early (f : Fork z left right b) (m : Local s t lo z.heads) :
    Still z left right s t := by
  have := z.sorted;have := left.sorted;have := right.sorted
  have := f.left.before;have := f.right.before;have : Heap.values < 2^64 := by decide
  constructor <;> intro p l h <;> exact m _ (by omega) (by omega)

end Advance

end A156.Sign

end

-- ShrincsGolfCandidate.SignerAdvanceState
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
namespace Advance

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {g : Deck} {col bias shift : Nat} {z : Block}
  {α : Type} {zs ys : List α} {v : α} {f : α → Nat} {xs ns ms : List Node}
variable {left right child : Block} {ch : Channel} {o : Bool} {lo hi lo' hi' : Nat}
    {cs : Nat → List Nat} {gs : Deck} {val : α → Node} {ds : List Nat} {key : Node}
    {ls rs : List Node} {ls' rs' : List VT} {ps : List Pair}
variable {rev : Bool} {h₀ : Half} {gL gR : Deck} {child' : Block}
variable {layout : Fork z left right b} {other : Block} {nt it : Nat}
variable {vs xs' ys' pre : List VT} {x₀ y₀ : VT} {d : Before z right}
variable {e : Half}
variable {base tree : Nat} {v₀ : VT} {ts : List Pick}
variable {dst : Nat} {qs : List Pair}
variable {hist out : Entries} {pair : Pair} {pk : Pick} {stop : Nat}
  {ctx : Ctx} {tip : Bool}
variable {vs : List Node} {endAt : Nat}
variable {nl nr v : Node} {g : Arena} {mode : Bool} {xys : List Nat}
variable {more : List VT} {x₀ : VT} {p' q' : Nat}
open Witness (lows)

variable {ready dirty ok : Bool} {st st' : St} {tr tl tr' : Tr} {pick : Option VT}

open A156.P2.Hard (prior)

variable {p' q' : Nat} {hs : List Pick} {lSt rSt : St} {dl dr : Before z child}

def closed (e : Half) := e.l.clean && e.r.clean
def joined (hist : Entries) (e : Half) := St.join hist e.l e.r e.xs e.ys e.q

structure Counters (z : Block) (s : MachineState) (e : Half) (p : Nat) : Prop where
  xs : rd s (z.base+112) = w e.xs.length
  ys : rd s (z.base+120) = w e.ys.length
  point : rd s (z.base+128) = w p

structure Waiting (layout : Fork z left right b) (s : MachineState) (e : Half) (p : Nat) : Prop where
  header : Layout.Both z left right s
  toL : rd s (left.base+88) = w z.base
  toR : rd s (right.base+88) = w z.base
  count : Counters z s e p
  lists : Lists layout s e.xs e.ys p e.q
  viewL : Display e.l e.xs
  viewR : Display e.r e.ys

structure CacheAt (z : Block) (s : MachineState) (base tree : Nat)
    (hist : Entries) (e : Half) : Prop where
  stage : Stage z s base tree hist.length
  records : Catalog z.lazy s (outputs hist) (keys (prior e.l) (prior e.r) hist)
  pairs : PairsFit (prior e.l) (prior e.r) hist

theorem CacheAt.bound (a : CacheAt z s base tree hist e) : hist.length ≤ z.cap := by
  have c : (outputs hist).length ≤ z.cap := a.records.cap
  rwa [Record.outputs_len] at c

theorem CacheAt.copy (a : CacheAt z s base tree hist e)
    (h : ∀ p, p < 88 → rd t (z.base+p) = rd s (z.base+p))
    (m : ∀ p, z.cells ≤ p → p < z.heads → rd t p = rd s p) :
    CacheAt z t base tree hist e :=
  ⟨⟨(h _ (by decide)).trans a.stage.head,(h _ (by decide)).trans a.stage.index,
    (h _ (by decide)).trans a.stage.seen⟩,lazy_copy a.records m,a.pairs⟩

theorem CacheAt.extend (a : CacheAt z s base tree hist e)
    (l : prior e.l <+: prior h₀.l) (r : prior e.r <+: prior h₀.r)
    (sl : (prior h₀.l).length < 8192) (sr : (prior h₀.r).length < 8192) :
    CacheAt z s base tree hist h₀ :=
  ⟨a.stage,by rw [Dir.keys_stable a.pairs l r];exact a.records,
    ⟨sl,sr,fun _ m => (a.pairs.covers _ m).extend l r⟩⟩

theorem Waiting.copy (a : Waiting layout s e p)
    (f : Layout.Preserves s t z) (d : rd t (left.base+88)=rd s (left.base+88))
    (r : rd t (right.base+88)=rd s (right.base+88)) (m : Still z left right s t) :
    Waiting layout t e p :=
  ⟨a.header.copy f,d.trans a.toL,r.trans a.toR,
    ⟨(f _ (by decide)).trans a.count.xs,(f _ (by decide)).trans a.count.ys,
      (f _ (by decide)).trans a.count.point⟩,a.lists.keep m,a.viewL,a.viewR⟩

theorem Waiting.quiet (a : Waiting layout s e p) (u : Quiet z s t stop) (l : right.endAt ≤ stop) :
    Waiting layout t e p := by
  have := layout.left.before;have := layout.children.before;have := left.sorted
  have := right.sorted;have := z.sorted
  exact a.copy (u.weaken (by omega)) (u.fixed _ (by omega) (by omega) (by omega))
    (u.fixed _ (by omega) (by omega) (by omega)) (.copy u layout l)

/-- A subtree carries all pointers and port specifications needed by either pass. -/
inductive Live (ctx : Ctx) (s : MachineState) : Block → Nat → Tr → Nat → Nat → St → Prop
  | tip {z : Block} {stop k i base tree a b : Nat} {vs : List Node}
      (fin : z.endAt ≤ stop) (hi : stop ≤ Heap.values) (port : Port ctx k i base tree true)
      (leaf : Leaf z s base tree a b (ctx.lv k i).1 (ctx.lv k i).2 vs) :
      Live ctx s z stop (.tip z.cap) k i (.tip vs)
  | join {z left right : Block} {stop k i base tree b p : Nat} {tl tr : Tr}
      {hist : Entries} {e : Half} {layout : Fork z left right b}
      (width : z.length=3*z.cap) (smallL : left.length < 8192) (smallR : right.length < 8192)
      (port : Port ctx k i base tree false)
      (wait : Waiting layout s e p)
      (cache : CacheAt z s base tree hist e)
      (lc : Live ctx s left right.base tl (k-1) (2*i) e.l)
      (rc : Live ctx s right stop tr (k-1) (2*i+1) e.r) :
      Live ctx s z stop (.join b z.cap tl tr) k i (joined hist e)

theorem Live.limits (a : Live ctx s z stop tr k i st) :
    z.endAt ≤ stop ∧ stop ≤ Heap.values ∧ z.cap=tr.cap ∧
    (prior st).length ≤ z.cap ∧ Layout.Header z s := by
  induction a with
  | tip f l _ d => exact ⟨f,l,rfl,d.cap,d.header.header⟩
  | @join z left right stop k i base tree b p tl tr hist e layout _ _ _ _ w d l r ih ir =>
    have := layout.right.before;have := right.sorted
    exact ⟨by omega,ir.2.1,rfl,by change (outputs hist).length ≤ z.cap;rw [Record.outputs_len];exact d.bound,
      w.header.toHeader⟩

theorem Live.copy (a : Live ctx s z stop tr k i st) (u : Quiet z s t stop) :
    Live ctx t z stop tr k i st := by
  induction a with
  | tip f l p d => exact .tip f l p (d.copy u f)
  | @join z left right stop k i base tree b p tl tr hist e layout w y q port a d l r ih ir =>
    have f := r.limits.1;have := layout.right.before;have := right.sorted;have := z.sorted
    exact .join w y q port (a.quiet u f)
      (d.copy (fun _ h => u.weaken (by omega) _ (by omega))
        (fun _ m n => u.fixed _ (by omega) (by omega) (by omega)))
      (ih (u.subtree layout.left (by omega))) (ir (u.subtree layout.right (le_refl _)))

end Advance

end A156.Sign

end

-- ShrincsGolfCandidate.SignerAdvanceSupport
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
namespace Advance

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {g : Deck} {col bias shift : Nat} {z : Block}
  {α : Type} {zs ys : List α} {v : α} {f : α → Nat} {xs ns ms : List Node}
variable {left right child : Block} {ch : Channel} {o : Bool} {lo hi lo' hi' : Nat}
    {cs : Nat → List Nat} {gs : Deck} {val : α → Node} {ds : List Nat} {key : Node}
    {ls rs : List Node} {ls' rs' : List VT} {ps : List Pair}
variable {rev : Bool} {h₀ : Half} {gL gR : Deck} {child' : Block}
variable {layout : Fork z left right b} {other : Block} {nt it : Nat}
variable {vs xs' ys' pre : List VT} {x₀ y₀ : VT} {d : Before z right}
variable {e : Half}
variable {base tree : Nat} {v₀ : VT} {ts : List Pick}
variable {dst : Nat} {qs : List Pair}
variable {hist out : Entries} {pair : Pair} {pk : Pick} {stop : Nat}
  {ctx : Ctx} {tip : Bool}
variable {vs : List Node} {endAt : Nat}
variable {nl nr v : Node} {g : Arena} {mode : Bool} {xys : List Nat}
variable {more : List VT} {x₀ : VT} {p' q' : Nat}
open Witness (lows)

variable {ready dirty ok : Bool} {st st' : St} {tr tl tr' : Tr} {pick : Option VT}

open A156.P2.Hard (prior)

variable {p' q' : Nat} {hs : List Pick} {lSt rSt : St} {dl dr : Before z child}

theorem clean_join : (joined hist e).clean = true ↔ (outputs hist).Nodup ∧ closed e = true := by
  simp only [joined,St.clean,closed,Bool.and_eq_true,decide_eq_true_eq,outputs,and_assoc]

theorem Live.low (a : Live ctx s z stop tr k i st) : ∀ x ∈ prior st, x.toNat < 2^128 := by
  cases a with
  | tip _ _ _ d => exact d.catalog.data.small
  | join _ _ _ _ _ d => exact d.records.data.small

theorem at_entry (h : (pair,v) ∈ hist) :
    ∃ j, atPos hist j (pair,v) ∧ atPos (outputs hist) j v := by
  obtain ⟨j,e⟩ := List.mem_iff_getElem?.mp h
  exact ⟨j+1,⟨by omega,by simpa only [Nat.add_sub_cancel]⟩,by omega,
    by rw [outputs,Nat.add_sub_cancel,List.getElem?_map,e];rfl⟩

theorem Live.witness (a : Live ctx s z stop tr k i st) (c : st.clean = true)
    (x : VT) (m : Appears st x) : Rep s z stop (code (prior st) x.val) x := by
  induction a generalizing x with
  | tip f _ _ d => exact d.rep f (distinct c) m
  | @join z left right stop k i base tree b p tl tr hist e layout w y q port a d l r ih ir =>
    obtain ⟨un,cl⟩ := clean_join.mp c
    have clean := Bool.and_eq_true_iff.mp cl
    cases x with
    | low => cases m
    | up v x y =>
      obtain ⟨hit,mx,my⟩ : ((x.val,y.val),v) ∈ hist ∧ x ∈ e.xs ∧ y ∈ e.ys := m
      obtain ⟨j,row,pos⟩ := at_entry hit
      have lrep := ih clean.1 _ (a.viewL.appears _ mx)
      have rrep := ir clean.2 _ (a.viewR.appears _ my)
      have f := r.limits.1;have := right.sorted;have := layout.right.before
      change Rep _ _ _ (code (outputs hist) v) _
      rw [Dir.code_ordinal un pos]
      exact Witness.of_pair (pk:=(x,y)) (Join.branch a.header layout) (by omega)
        d.records.data (d.bound.trans z.enough) d.pairs row
        (lrep.copy (t:=s) (fun _ _ _ _ => rfl) (by omega)) rrep

theorem Live.showing (a : Live ctx s z stop tr k i st) (c : st.clean=true)
    (d : Display st xs') : Supports z s stop (prior st) xs' :=
  fun x m => a.witness c _ (d.appears _ m)

theorem Live.at (a : Live ctx s z stop tr k i st) (c : st.clean=true)
    (d : Display st xs') (q : atPos xs' j x₀) :
    Rep s z stop j x₀ := (a.showing c d).position d.distinct d.part q

theorem Display.id (a : Display st xs') (q : atPos xs' j x₀) :
    code (prior st) x₀.val = j := by
  have m : atPos (xs'.map VT.val) j x₀.val :=
    ⟨q.1,by rw [List.getElem?_map,q.2];rfl⟩
  rw [Dir.code_stable a.part (List.mem_of_getElem? m.2),Dir.code_ordinal a.distinct m]

theorem Display.len (a : Display st xs') : xs'.length ≤ (prior st).length := by
  simpa only [List.length_map] using a.part.length_le

theorem Display.exact_size (a : Display st xs') (h : st.clean=true) :
    xs'.length = (prior st).length := by rw [← a.all h,List.length_map]

end Advance

end A156.Sign

end

-- ShrincsGolfCandidate.SignerBatchCode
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
open Advance (Live Quiet CacheAt Waiting joined)
namespace Batch

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {g : Deck} {col bias shift : Nat} {z : Block}
  {α : Type} {zs ys : List α} {v : α} {f : α → Nat} {xs ns ms : List Node}
variable {left right child : Block} {ch : Channel} {o : Bool} {lo hi lo' hi' : Nat}
    {cs : Nat → List Nat} {gs : Deck} {val : α → Node} {ds : List Nat} {key : Node}
    {ls rs : List Node} {ls' rs' : List VT} {ps : List Pair}
variable {rev : Bool} {h₀ : Half} {gL gR : Deck} {child' : Block}
variable {layout : Fork z left right b} {other : Block} {nt it : Nat}
variable {vs xs' ys' pre : List VT} {x₀ y₀ : VT} {d : Before z right}
variable {e : Half}
variable {base tree : Nat} {v₀ : VT} {ts : List Pick}
variable {dst : Nat} {qs : List Pair}
variable {hist out : Entries} {pair : Pair} {pk : Pick} {stop : Nat}
  {ctx : Ctx} {tip : Bool}
variable {vs : List Node} {endAt : Nat}
variable {nl nr v : Node} {g : Arena} {mode : Bool} {xys : List Nat}
variable {more : List VT} {x₀ : VT} {p' q' : Nat}
open Witness (lows)

variable {ready dirty ok : Bool} {st st' : St} {tr tl tr' : Tr} {pick : Option VT}

open A156.P2.Hard (prior)

variable {p' q' : Nat} {hs : List Pick} {lSt rSt : St} {dl dr : Before z child}

def descend := fetch .x1 .x1 8
def locate := many [fetch .x3 .x1 88,fetch .x4 .x3 16]
def finish := many [mv .x1 .x3,li .x30 1]
def proceed := many [mv .x1 .x4,li .x30 0]
def onRight : Cond := ⟨.eq,.x1,.x4,by decide,by decide⟩
def done : Cond := ⟨.ne,.x30,.x0,by decide,by decide⟩
def move := locate.reserve 4 ++ fork onRight (finish.reserve 4) (proceed.reserve 4)
def branch (sub : Code) := descend.reserve 3 ++ cycle done (sub ++ move)
def both (sub : Code) := branch sub ++ Finish.complete
def test := fetch .x3 .x1 24
def isLeaf : Cond := ⟨.eq,.x3,.x0,by decide,by decide⟩
def choose (leaf join : Code) := test.reserve 3 ++ fork isLeaf leaf join

def all : Nat → Code
  | 0 => Tip.complete
  | d+1 => choose Tip.complete (both (all d))

def tariff : Tr → Nat
  | .tip n => 63+607*n
  | .join b n l r => 200+18*2^b+145*(l.cap+r.cap)+2224*n+tariff l+tariff r

theorem move_valid : Emit.valid move = true ∧ move.length=29 := by decide +kernel

theorem linear (l : Code) :
    (both l).length = 1402+move.length+l.length ∧
    (choose Tip.complete (both l)).length = 1725+move.length+l.length := by
  have finish : Finish.complete.length=1389 := by decide +kernel
  have leaf : Tip.complete.length=309 := by decide +kernel
  simp only [choose,both,branch,cycle,untilTrue,fork,select,List.length_append,List.length_cons,
    List.length_nil,leaf,finish]
  rw [show (test.reserve 3).length=6 by rfl,show (debit 4).length=5 by rfl,
    show (descend.reserve 3).length=6 by rfl]
  omega

theorem descend_run (h : Hash) (f : s.getReg .x1 = w z.base)
    (hdr : Layout.Both z left right s) :
    Exec h (descend.reserve 3) s (descend.next s) 3 0 0 ∧
    (descend.next s).getReg .x2 = s.getReg .x2 ∧
    (descend.next s).getReg .x1 = w left.base := by
  refine ⟨Pack.exec h ?_ (by decide) (by decide),rfl,?_⟩
  · rw [descend,fetch_ok,f,w_add];exact headerOK (by decide) (by decide)
  · change s.getMem (s.getReg .x1+w 8) = _
    rw [f,w_add,as_rd,hdr.lhs]

structure Routed (s t : MachineState) (a : Nat) (last : Bool) : Prop where
  mem : t.mem=s.mem
  keep : t.getReg .x2=s.getReg .x2
  frame : t.getReg .x1=w a
  more : done.read t = last

theorem locate_run (h : Hash) (f : s.getReg .x1 = w child.base)
    (back : rd s (child.base+88) = w z.base) (next : rd s (z.base+16) = w right.base) :
    Exec h (locate.reserve 4) s (locate.next s) 4 0 0 ∧
    (locate.next s).getReg .x3 = w z.base ∧
    (locate.next s).getReg .x4 = w right.base ∧
    (onRight.read (locate.next s) = true ↔ child.base=right.base) := by
  have step : s.getMem (s.getReg .x1+w 88) = w z.base := by rw [f,w_add,as_rd,back]
  have p : (locate.next s).getReg .x4 = w right.base := by
    change s.getMem (s.getMem (s.getReg .x1+w 88)+w 16) = _
    rw [step,w_add,as_rd,next]
  refine ⟨Pack.exec h ?_ (by decide) (by decide),step,p,?_⟩
  · change accessValid (s.getReg .x1+w 88) 8 = true ∧
      accessValid (s.getMem (s.getReg .x1+w 88)+w 16) 8 = true ∧ True
    rw [step,f,w_add,w_add]
    exact ⟨headerOK (by decide) (by decide),headerOK (by decide) (by decide),trivial⟩
  · have := child.sorted;have := right.sorted;have : Heap.values < 2^64 := by decide
    change (s.getReg .x1 == (locate.next s).getReg .x4) = true ↔ _
    rw [f,p,beq_iff_eq,w_eq (by omega) (by omega)]

theorem after_left (h : Hash) (layout : Fork z left right b)
    (f : s.getReg .x1 = w left.base)
    (back : rd s (left.base+88) = w z.base) (next : rd s (z.base+16) = w right.base) :
    ∃ t, Exec h move s t 12 0 0 ∧ Routed s t right.base false := by
  obtain ⟨x,a,r,eq⟩ := locate_run h f back next
  have := left.sorted;have := layout.children.before
  have bad := Bool.eq_false_iff.mpr (mt eq.mp (by omega))
  refine ⟨_,x.seq (Exec.no bad (by decide) (Pack.exec (v:=proceed) h
    ⟨trivial,trivial,trivial⟩ (by decide) (by decide))),rfl,rfl,?_,rfl⟩
  change (locate.next s).getReg .x4+0#64 = _
  rw [BitVec.add_zero,r]

theorem after_right (h : Hash) (f : s.getReg .x1 = w right.base)
    (back : rd s (right.base+88) = w z.base) (next : rd s (z.base+16) = w right.base) :
    ∃ t, Exec h move s t 12 0 0 ∧ Routed s t z.base true := by
  obtain ⟨x,a,r,eq⟩ := locate_run h f back next
  refine ⟨_,x.seq (Exec.yes (eq.mpr rfl) (by decide) (Pack.exec (v:=finish) h
    ⟨trivial,trivial,trivial⟩ (by decide) (by decide))),rfl,rfl,?_,rfl⟩
  change (locate.next s).getReg .x3+0#64 = _
  rw [BitVec.add_zero,a]

theorem length_all (n : Nat) : (all n).length = 309+1754*n := by
  induction n with
  | zero => decide +kernel
  | succ n ih => rw [all,(linear _).2,move_valid.2,ih];omega

end Batch

end A156.Sign

end

-- ShrincsGolfCandidate.SignerBatchInspect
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
open Advance (Live Quiet CacheAt Waiting joined)
namespace Batch

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {g : Deck} {col bias shift : Nat} {z : Block}
  {α : Type} {zs ys : List α} {v : α} {f : α → Nat} {xs ns ms : List Node}
variable {left right child : Block} {ch : Channel} {o : Bool} {lo hi lo' hi' : Nat}
    {cs : Nat → List Nat} {gs : Deck} {val : α → Node} {ds : List Nat} {key : Node}
    {ls rs : List Node} {ls' rs' : List VT} {ps : List Pair}
variable {rev : Bool} {h₀ : Half} {gL gR : Deck} {child' : Block}
variable {layout : Fork z left right b} {other : Block} {nt it : Nat}
variable {vs xs' ys' pre : List VT} {x₀ y₀ : VT} {d : Before z right}
variable {e : Half}
variable {base tree : Nat} {v₀ : VT} {ts : List Pick}
variable {dst : Nat} {qs : List Pair}
variable {hist out : Entries} {pair : Pair} {pk : Pick} {stop : Nat}
  {ctx : Ctx} {tip : Bool}
variable {vs : List Node} {endAt : Nat}
variable {nl nr v : Node} {g : Arena} {mode : Bool} {xys : List Nat}
variable {more : List VT} {x₀ : VT} {p' q' : Nat}
open Witness (lows)

variable {ready dirty ok : Bool} {st st' : St} {tr tl tr' : Tr} {pick : Option VT}

open A156.P2.Hard (prior)

variable {p' q' : Nat} {hs : List Pick} {lSt rSt : St} {dl dr : Before z child}

theorem small (hd : n ≤ 8) :
    (all n ++ move).length+6 ≤ 2^18 ∧ (both (all n)).length+1 < 2^18 := by
  rw [List.length_append,(linear _).1,length_all,move_valid.2]
  omega

theorem split_length (f : Cond) (x y : Code) :
    (fork f x y).length = 8+x.length+y.length := by
  simp only [fork,select,List.length_append,List.length_cons,show (debit 4).length=5 by rfl]
  omega

theorem repeat_length (f : Cond) (x : Code) : (cycle f x).length = 7+x.length := by
  simp only [cycle,untilTrue,List.length_append,List.length_cons,List.length_nil,
    show (debit 4).length=5 by rfl];omega

theorem split_ok {f : Cond} {x y : Code} (ax : Emit.valid x=true) (ay : Emit.valid y=true)
    (steps : Emit.valid [f.code,jump (↑x.length+2),jump (↑y.length+1)]=true) :
    Emit.valid (fork f x y)=true := by
  have pay : Emit.valid (debit 4)=true := by decide +kernel
  rw [fork,Emit.valid_append,pay,select]
  simp only [Emit.valid,List.all_cons,List.all_append,List.all_nil,Bool.and_true,Bool.true_and]
    at ax ay steps ⊢
  simp only [ax,ay,Bool.and_true,Bool.true_and];exact steps

theorem repeat_ok {f : Cond} {x : Code} (ax : Emit.valid x=true)
    (steps : Emit.valid [f.code,jump (-((↑(5:Nat):Int)+↑x.length+1))]=true) :
    Emit.valid (cycle f x)=true := by
  rw [cycle,untilTrue,Emit.valid_append,Emit.valid_append,List.length_append,
    show (debit 4).length=5 by rfl,Int.natCast_add,ax,steps]
  decide +kernel

theorem test_run (h : Hash) (hdr : Layout.Header z s) (fr : s.getReg .x1=w z.base) :
    Exec h (test.reserve 3) s (test.next s) 3 0 0 ∧ Clobber s (test.next s) 3 30 ∧
      (isLeaf.read (test.next s) = true ↔ z.slots=0) := by
  have bound : z.slots < 2^64 := by
    have := z.limit;unfold Block.endAt Heap.values at *;omega
  refine ⟨Pack.exec h ?_ (by decide) (by decide),?_,?_⟩
  · rw [test,fetch_ok,fr,w_add];exact headerOK (by decide) (by decide)
  · intro r e;cases r <;> first | exact absurd e (by decide) | rfl
  · change (s.getMem (s.getReg .x1+w 24) == w 0) = true ↔ _
    rw [fr,w_add,as_rd,hdr.slots,beq_iff_eq,w_eq bound (by decide)]

theorem guard_leaf {u₁ : Log} (h : Hash) (hdr : Layout.Header z s) (fr : s.getReg .x1=w z.base)
    (hz : z.slots=0) (short : l'.length+1 < 2^18) (r : Covers h l (test.next s) t c u₁) :
    Covers h (choose l l') s t (7+c) u₁ := by
  obtain ⟨run,_,f⟩ := test_run h hdr fr
  exact (Covers.pre run (Covers.yes (f.mpr hz) short r)).relax (by omega)

theorem choice_ok (a : Emit.valid l=true) (d : Emit.valid l'=true)
    (e : Emit.valid [isLeaf.code,jump (↑l.length+2),jump (↑l'.length+1)]=true) :
    Emit.valid (choose l l')=true := by
  rw [choose,Emit.valid_append,split_ok a d e]
  decide +kernel

theorem valid_at (n : Nat) (le : n ≤ 8) : Emit.valid (all n) = true := by
  induction n with
  | zero => exact Tip.complete_valid
  | succ n ih =>
    have lim : n ≤ 7 := by omega
    rw [all]
    apply choice_ok Tip.complete_valid
    · have a : Emit.valid (cycle done (all n ++ move)) = true := by
        apply repeat_ok (by rw [Emit.valid_append,ih (by omega),move_valid.1];rfl)
        rw [List.length_append,length_all,move_valid.2]
        interval_cases n <;> decide +kernel
      rw [both,branch,Emit.valid_append,Emit.valid_append,Finish.valid,a]
      decide +kernel
    · rw [(linear _).1,move_valid.2,length_all,show Tip.complete.length=309 by decide +kernel]
      interval_cases n <;> decide +kernel

theorem valid : Emit.valid (all 8) = true := valid_at 8 (by decide)

theorem guard_join {u₁ : Log} (h : Hash) (hdr : Layout.Header z s) (fr : s.getReg .x1=w z.base)
    (hz : z.slots≠0) (short : l.length+2 < 2^18) (r : Covers h l' (test.next s) t c u₁) :
    Covers h (choose l l') s t (7+c) u₁ := by
  obtain ⟨run,_,f⟩ := test_run h hdr fr
  exact (Covers.pre run (Covers.no (Bool.eq_false_iff.mpr (mt f.mp hz)) short r)).relax (by omega)

end Batch

end A156.Sign

end

-- ShrincsGolfCandidate.SignerBatchSpec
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
open Advance (Live Quiet CacheAt Waiting joined)
namespace Batch

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {g : Deck} {col bias shift : Nat} {z : Block}
  {α : Type} {zs ys : List α} {v : α} {f : α → Nat} {xs ns ms : List Node}
variable {left right child : Block} {ch : Channel} {o : Bool} {lo hi lo' hi' : Nat}
    {cs : Nat → List Nat} {gs : Deck} {val : α → Node} {ds : List Nat} {key : Node}
    {ls rs : List Node} {ls' rs' : List VT} {ps : List Pair}
variable {rev : Bool} {h₀ : Half} {gL gR : Deck} {child' : Block}
variable {layout : Fork z left right b} {other : Block} {nt it : Nat}
variable {vs xs' ys' pre : List VT} {x₀ y₀ : VT} {d : Before z right}
variable {e : Half}
variable {base tree : Nat} {v₀ : VT} {ts : List Pick}
variable {dst : Nat} {qs : List Pair}
variable {hist out : Entries} {pair : Pair} {pk : Pick} {stop : Nat}
  {ctx : Ctx} {tip : Bool}
variable {vs : List Node} {endAt : Nat}
variable {nl nr v : Node} {g : Arena} {mode : Bool} {xys : List Nat}
variable {more : List VT} {x₀ : VT} {p' q' : Nat}
open Witness (lows)

variable {ready dirty ok : Bool} {st st' : St} {tr tl tr' : Tr} {pick : Option VT}

open A156.P2.Hard (prior)

variable {p' q' : Nat} {hs : List Pick} {lSt rSt : St} {dl dr : Before z child}

abbrev Answer := List Node × List VT

def outcome (h : Hash) (ctx : Ctx) (tr : Tr) (k i : Nat) (st : St) :=
  play h (batchM ctx tr k i st).run

structure Completed (z : Block) (s : MachineState) (stop : Nat) (st : St)
    (ns : List Node) (out : Answer) : Prop where
  part : prior st <+: ns
  result : Finish.Result z s stop ns out.1 out.2

structure Frame (z : Block) (s t : MachineState) (stop : Nat) : Prop where
  frame : t.getReg .x1 = w z.base
  keep : t.getReg .x2 = s.getReg .x2
  edit : Effect s t (z.base+96) stop

def Executes (h : Hash) (l : Code) (ctx : Ctx) (z : Block) (stop : Nat)
    (tr : Tr) (k i : Nat) (st : St) :=
  ∀ s, Live ctx s z stop tr k i st → s.getReg .x1=w z.base →
    let o := outcome h ctx tr k i st
    ∃ t, Covers h l s t (tariff tr) o.1 ∧ Frame z s t stop ∧
      ∃ ns, Completed z t stop st ns o.2

theorem same (m : t.mem=s.mem) (p : Nat) : rd t p = rd s p := by
  simp only [rd,MachineState.getMem,m]

theorem quiet (m : t.mem=s.mem) : Quiet z s t stop :=
  ⟨fun _ _ => same m _,fun _ _ _ _ => same m _⟩

theorem Completed.copy {out : Answer} (r : Completed z s stop st ns out)
    (end₀ : z.endAt ≤ stop) (m : ∀ p, z.base ≤ p → p < stop → rd t p = rd s p) :
    Completed z t stop st ns out := by
  have := z.sorted
  have eq : Layout.Preserves s t z := fun _ h => m _ (by omega) (by omega)
  have chi (p : Nat) (l : z.disc ≤ p) (h : p < z.endAt) := m p (by omega) (by omega)
  have a := r.result.report
  exact ⟨r.part,⟨a.head.copy eq,(eq _ (by decide)).trans a.numF,
    (eq _ (by decide)).trans a.numC,a.first.kept chi,a.choice.kept chi⟩,r.result.low,
    r.result.supports.copy (fun p l h _ => m p l h) (le_refl _),r.result.alone⟩

theorem leaf_run (h : Hash) (d : Live ctx s z stop (.tip n) k i st)
    (fr : s.getReg .x1 = w z.base) :
    let o := outcome h ctx (.tip n) k i st
    ∃ t, Covers h Tip.complete s t (Tip.price z) o.1 ∧ Frame z s t stop ∧
      ∃ ns, Completed z t stop st ns o.2 := by
  cases d with
  | tip end₀ hi port d =>
    obtain ⟨t,c,r,e,p,u⟩ := Tip.batch h port (d.pending fr) end₀ hi
    exact ⟨_,c,⟨(r _ (by decide)).trans fr,r _ (by decide),e⟩,_,p,u⟩

theorem leaf_all (h : Hash) (hd : n ≤ 8) : Executes h (all n) ctx z stop (.tip m) k i st := by
  intro s d fr
  have cap : z.cap=m := d.limits.2.2.1
  have eq : tariff (.tip m) = 7+Tip.price z := by unfold tariff Tip.price;omega
  cases n with
  | zero =>
    obtain ⟨t,c,f,r⟩ := leaf_run h d fr
    exact ⟨_,c.relax (by omega),f,r⟩
  | succ n =>
    obtain ⟨t,c,f,r⟩ := leaf_run h (s:=test.next s) (d.copy (quiet rfl)) fr
    have slots : z.slots=0 := by cases d with | tip _ _ _ leaf => exact leaf.header.low
    rw [all]
    exact ⟨_,(guard_leaf h d.limits.2.2.2.2 fr slots (small (n:=n) (by omega)).2 c).relax eq.ge,
      ⟨f.frame,f.keep,fun p l u a b => f.edit p l u a b⟩,r⟩

end Batch

end A156.Sign

end

-- ShrincsGolfCandidate.SignerBatchChildren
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
open Advance (Live Quiet CacheAt Waiting joined)
namespace Batch

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {g : Deck} {col bias shift : Nat} {z : Block}
  {α : Type} {zs ys : List α} {v : α} {f : α → Nat} {xs ns ms : List Node}
variable {left right child : Block} {ch : Channel} {o : Bool} {lo hi lo' hi' : Nat}
    {cs : Nat → List Nat} {gs : Deck} {val : α → Node} {ds : List Nat} {key : Node}
    {ls rs : List Node} {ls' rs' : List VT} {ps : List Pair}
variable {rev : Bool} {h₀ : Half} {gL gR : Deck} {child' : Block}
variable {layout : Fork z left right b} {other : Block} {nt it : Nat}
variable {vs xs' ys' pre : List VT} {x₀ y₀ : VT} {d : Before z right}
variable {e : Half}
variable {base tree : Nat} {v₀ : VT} {ts : List Pick}
variable {dst : Nat} {qs : List Pair}
variable {hist out : Entries} {pair : Pair} {pk : Pick} {stop : Nat}
  {ctx : Ctx} {tip : Bool}
variable {vs : List Node} {endAt : Nat}
variable {nl nr v : Node} {g : Arena} {mode : Bool} {xys : List Nat}
variable {more : List VT} {x₀ : VT} {p' q' : Nat}
open Witness (lows)

variable {ready dirty ok : Bool} {st st' : St} {tr tl tr' : Tr} {pick : Option VT}

open A156.P2.Hard (prior)

variable {p' q' : Nat} {hs : List Pick} {lSt rSt : St} {dl dr : Before z child}

structure Published (z left right : Block) (s t : MachineState) (stop : Nat) (e : Half)
    (ns ms : List Node) (x y : Answer) : Prop where
  frame : t.getReg .x1 = w z.base
  keep : t.getReg .x2 = s.getReg .x2
  edit : Effect s t left.base stop
  first : Completed left t right.base e.l ns x
  second : Completed right t stop e.r ms y

theorem right_clean (m : Frame left s t right.base) (hs : stop ≤ Heap.values) :
    Quiet right s t stop := by
  have := left.begin;have := left.sorted
  exact ⟨fun _ l => m.edit.before (by omega) (by omega),
    fun _ l h _ => m.edit.after l (by omega)⟩

theorem children (h : Hash) (a : Waiting layout s e p)
    (dl : Live ctx s left right.base tl (k-1) (2*i) e.l)
    (dr : Live ctx s right stop tr (k-1) (2*i+1) e.r)
    (fr : s.getReg .x1=w z.base)
    (xl : Executes h l ctx left right.base tl (k-1) (2*i) e.l)
    (xr : Executes h l ctx right stop tr (k-1) (2*i+1) e.r)
    (short : (l++move).length+6 ≤ 2^18) :
    let x := outcome h ctx tl (k-1) (2*i) e.l
    let y := outcome h ctx tr (k-1) (2*i+1) e.r
    ∃ t, Covers h (branch l) s t (35+tariff tl+tariff tr) (x.1++y.1) ∧
      ∃ ns ms, Published z left right s t stop e ns ms x.2 y.2 := by
  obtain ⟨openL,kL,fL⟩ := descend_run h fr a.header
  obtain ⟨v,x,m,ns,outL⟩ := xl (descend.next s) (dl.copy (quiet rfl)) fL
  have L := dl.limits.1;have R := dr.limits.1;have low := dr.limits.2.1
  have := layout.left.before;have := left.sorted;have := right.sorted;have := z.sorted
  have bl : rd v (left.base+88) = w z.base :=
    (m.edit.before (by omega) (by omega)).trans a.toL
  have path : rd v (z.base+16) = w right.base :=
    (m.edit.before (by omega) (by omega)).trans a.header.rhs
  obtain ⟨w₁,go,r₁⟩ := after_left h layout m.frame bl path
  have k₁ := right_clean (right:=right) m low
  have dr' : Live ctx w₁ right stop tr (k-1) (2*i+1) e.r :=
    ((dr.copy (quiet (t:=descend.next s) rfl)).copy k₁).copy (quiet r₁.mem)
  obtain ⟨u,y,n,ms,outR⟩ := xr _ dr' r₁.frame
  have br : rd u (right.base+88) = w z.base :=
    (n.edit.before (by omega) (by omega)).trans ((same r₁.mem _).trans
      ((m.edit.after (by omega) (by omega)).trans a.toR))
  have path' : rd u (z.base+16) = w right.base :=
    (n.edit.before (by omega) (by omega)).trans ((same r₁.mem _).trans path)
  obtain ⟨t,go',r₂⟩ := after_right h n.frame br path'
  have r := Covers.pre openL (Covers.again short (x.post go) r₁.more
    ((y.post go').last r₂.more))
  refine ⟨t,r.relax (by omega),ns,ms,r₂.frame,?_,?_,?_,outR.copy R (fun _ _ _ => same r₂.mem _)⟩
  · rw [r₂.keep,n.keep,r₁.keep,m.keep,kL]
  · intro j hi o c h
    rw [same r₂.mem,n.edit _ hi (by omega) c h,same r₁.mem,m.edit _ hi (by omega) c h];rfl
  · apply outL.copy L
    intro j _ jh;rw [same r₂.mem,n.edit.before (by omega) (by omega),same r₁.mem]

end Batch

end A156.Sign

end

-- ShrincsGolfCandidate.SignerBatchParent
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
open Advance (Live Quiet CacheAt Waiting joined)
namespace Batch

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {g : Deck} {col bias shift : Nat} {z : Block}
  {α : Type} {zs ys : List α} {v : α} {f : α → Nat} {xs ns ms : List Node}
variable {left right child : Block} {ch : Channel} {o : Bool} {lo hi lo' hi' : Nat}
    {cs : Nat → List Nat} {gs : Deck} {val : α → Node} {ds : List Nat} {key : Node}
    {ls rs : List Node} {ls' rs' : List VT} {ps : List Pair}
variable {rev : Bool} {h₀ : Half} {gL gR : Deck} {child' : Block}
variable {layout : Fork z left right b} {other : Block} {nt it : Nat}
variable {vs xs' ys' pre : List VT} {x₀ y₀ : VT} {d : Before z right}
variable {e : Half}
variable {base tree : Nat} {v₀ : VT} {ts : List Pick}
variable {dst : Nat} {qs : List Pair}
variable {hist out : Entries} {pair : Pair} {pk : Pick} {stop : Nat}
  {ctx : Ctx} {tip : Bool}
variable {vs : List Node} {endAt : Nat}
variable {nl nr v : Node} {g : Arena} {mode : Bool} {xys : List Nat}
variable {more : List VT} {x₀ : VT} {p' q' : Nat}
open Witness (lows)

variable {ready dirty ok : Bool} {st st' : St} {tr tl tr' : Tr} {pick : Option VT}

open A156.P2.Hard (prior)

variable {p' q' : Nat} {hs : List Pick} {lSt rSt : St} {dl dr : Before z child}

theorem Published.combine {x y : Answer} (m : Published z left right s t stop e ns ms x y)
    (a : Waiting layout s e p) (d : CacheAt z s base tree hist e)
    (width : z.length=3*z.cap) (sl : left.length < 8192) (sr : right.length < 8192)
    (r : right.endAt ≤ stop) (l : stop ≤ Heap.values) :
    Finish.Prefix layout t base tree stop ns ms x.1 y.1 x.2 y.2 hist := by
  have := z.sorted;have := left.sorted;have := layout.left.before
  have eq : Layout.Preserves s t z := fun _ h => m.edit.before (by omega) (by omega)
  have u := m.first.result
  have v := m.second.result
  have fit : PairsFit ns ms hist :=
    ⟨u.report.first.bound.trans_lt sl,v.report.first.bound.trans_lt sr,
      fun _ h => (d.pairs.covers _ h).extend m.first.part m.second.part⟩
  have c := d.copy (t:=t) (fun _ h => eq _ (by omega)) (fun _ _ h =>
    m.edit.before (by omega) (by omega))
  exact ⟨⟨m.frame,a.header.copy eq,u.report,v.report⟩,c.stage,
    by rw [Dir.keys_stable d.pairs m.first.part m.second.part];exact c.records.data,
    fit,width,d.bound,u.low,v.low,r,l,u.supports,v.supports⟩

theorem parent (h : Hash) (a : Waiting layout s e p) (d : CacheAt z s base tree hist e)
    (width : z.length=3*z.cap) (sl : left.length < 8192) (sr : right.length < 8192)
    (port : Port ctx k i base tree false)
    (dl : Live ctx s left right.base tl (k-1) (2*i) e.l)
    (dr : Live ctx s right stop tr (k-1) (2*i+1) e.r)
    (fr : s.getReg .x1=w z.base)
    (xl : Executes h l ctx left right.base tl (k-1) (2*i) e.l)
    (xr : Executes h l ctx right stop tr (k-1) (2*i+1) e.r)
    (short : (l++move).length+6 ≤ 2^18) :
    let o := outcome h ctx (.join b z.cap tl tr) k i (Advance.joined hist e)
    ∃ t, Covers h (both l) s t (35+tariff tl+tariff tr+Finish.tariff z left right) o.1 ∧
      Frame z s t stop ∧ ∃ ns, Completed z t stop (Advance.joined hist e) ns o.2 := by
  obtain ⟨u,c,ns,ms,m⟩ := children h a dl dr fr xl xr short
  have a₀ := m.combine a d width sl sr dr.limits.1 dr.limits.2.1
  obtain ⟨t,x,cl,mem,res,part⟩ := Finish.full h port a₀
  have := layout.left.before;have := z.sorted
  have f : Frame z s t stop :=
    ⟨(cl _ (by decide)).trans m.frame,(cl _ (by decide)).trans m.keep,
      (m.edit.widen (by omega) (le_refl _)).trans mem⟩
  unfold outcome Advance.joined
  rw [batchM,Record.bind_plays]
  simp only [Record.bind_plays,Record.play_pure,List.append_nil,← List.append_assoc]
  refine ⟨t,c.seq x,f,_,?_,res⟩
  exact List.IsPrefix.map Prod.snd part

end Batch

end A156.Sign

end

-- ShrincsGolfCandidate.SignerBatchAll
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
open Advance (Live Quiet CacheAt Waiting joined)
namespace Batch

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {g : Deck} {col bias shift : Nat} {z : Block}
  {α : Type} {zs ys : List α} {v : α} {f : α → Nat} {xs ns ms : List Node}
variable {left right child : Block} {ch : Channel} {o : Bool} {lo hi lo' hi' : Nat}
    {cs : Nat → List Nat} {gs : Deck} {val : α → Node} {ds : List Nat} {key : Node}
    {ls rs : List Node} {ls' rs' : List VT} {ps : List Pair}
variable {rev : Bool} {h₀ : Half} {gL gR : Deck} {child' : Block}
variable {layout : Fork z left right b} {other : Block} {nt it : Nat}
variable {vs xs' ys' pre : List VT} {x₀ y₀ : VT} {d : Before z right}
variable {e : Half}
variable {base tree : Nat} {v₀ : VT} {ts : List Pick}
variable {dst : Nat} {qs : List Pair}
variable {hist out : Entries} {pair : Pair} {pk : Pick} {stop : Nat}
  {ctx : Ctx} {tip : Bool}
variable {vs : List Node} {endAt : Nat}
variable {nl nr v : Node} {g : Arena} {mode : Bool} {xys : List Nat}
variable {more : List VT} {x₀ : VT} {p' q' : Nat}
open Witness (lows)

variable {ready dirty ok : Bool} {st st' : St} {tr tl tr' : Tr} {pick : Option VT}

open A156.P2.Hard (prior)

variable {p' q' : Nat} {hs : List Pick} {lSt rSt : St} {dl dr : Before z child}

theorem executes (h : Hash) (depth : (plan tr).height ≤ n) (bound : n ≤ 8) :
    Executes h (all n) ctx z stop tr k i st := by
  induction n generalizing z stop tr k i st with
  | zero =>
    cases tr with
    | tip => exact leaf_all h bound
    | join => simp only [plan] at depth;omega
  | succ n ih =>
    cases tr with
    | tip => exact leaf_all h bound
    | join b m tl tr =>
      simp only [plan] at depth
      intro s live fr
      have header := live.limits.2.2.2.2
      have d := live.copy (quiet (t:=test.next s) rfl)
      clear live
      cases d with
      | @join _ left right _ _ _ base tree _ p _ _ hist e layout width sl sr port wait cache dl dr =>
        obtain ⟨t,c,f,r⟩ := parent h wait cache width sl sr port dl dr fr
          (ih (by omega) (by omega)) (ih (by omega) (by omega)) (small (n:=n) (by omega)).1
        have slots : z.slots ≠ 0 := by rw [layout.buckets];positivity
        rw [all]
        have covers := guard_join (l:=Tip.complete) h header fr slots (by decide +kernel) c
        refine ⟨t,covers.relax ?_,⟨f.frame,f.keep,fun p l u a b => f.edit p l u a b⟩,r⟩
        unfold Finish.tariff
        rw [tariff,layout.buckets,dl.limits.2.2.1,dr.limits.2.2.1]
        omega

def charge (p : Space) := 200*p.nodes+18*p.buckets+752*p.slots+1617*p.joins

theorem cost (tr : Tr) : tariff tr+145*tr.cap ≤ charge (plan tr) := by
  induction tr with
  | tip n => simp only [tariff,charge,plan,Tr.cap];omega
  | join b n l r il ir =>
    simp only [tariff,charge,plan,Tr.cap] at il ir ⊢
    omega

end Batch

end A156.Sign

end

-- ShrincsGolfCandidate.SignerOfferIndex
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
namespace Offer

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {g : Deck} {col bias shift : Nat} {z : Block}
  {α : Type} {zs ys : List α} {v : α} {f : α → Nat} {xs ns ms : List Node}
variable {left right child : Block} {ch : Channel} {o : Bool} {lo hi lo' hi' : Nat}
    {cs : Nat → List Nat} {gs : Deck} {val : α → Node} {ds : List Nat} {key : Node}
    {ls rs : List Node} {ls' rs' : List VT} {ps : List Pair}
variable {rev : Bool} {h₀ : Half} {gL gR : Deck} {child' : Block}
variable {layout : Fork z left right b} {other : Block} {nt it : Nat}
variable {vs xs' ys' pre : List VT} {x₀ y₀ : VT} {d : Before z right}
variable {e : Half}
variable {base tree : Nat} {v₀ : VT} {ts : List Pick}
variable {dst : Nat} {qs : List Pair}
variable {hist out : Entries} {pair : Pair} {pk : Pick} {stop : Nat}
  {ctx : Ctx} {tip : Bool}
variable {vs : List Node} {endAt : Nat}
variable {nl nr v : Node} {g : Arena} {mode : Bool} {xys : List Nat}
variable {more : List VT} {x₀ : VT} {p' q' : Nat}
open Witness (lows)

variable {ready dirty ok : Bool} {st st' : St} {tr tl tr' : Tr} {pick : Option VT}

open A156.P2.Hard (prior)

variable {p' q' : Nat} {hs : List Pick} {lSt rSt : St} {dl dr : Before z child}

def home (z : Block) (q : Nat) := z.heads+8*q

structure Key (s : MachineState) (z left child : Block) (n : Nat) (v : Node) : Prop where
  frame : s.getReg .x1=w z.base
  owner : s.getReg .x3=w child.base
  first : s.getReg .x4=w left.base
  index : s.getReg .x10=w n
  top : Layout.Header z s
  cell : rd s child.base=w child.cells
  words : Words s (ptr child.cells n) v

structure Indexed (s : MachineState) (z left child : Block) (n q : Nat) : Prop where
  frame : s.getReg .x1=w z.base
  owner : s.getReg .x3=w child.base
  first : s.getReg .x4=w left.base
  row : s.getReg .x8=w (home z q)
  links : s.getReg .x11=w (child.disc+2)
  index : s.getReg .x12=w n

def indexHead := many [mv .x12 .x10,immediate .ADDI .x11 .x3 258,fetch .x6 .x3 0,
  shl .x7 .x10 5,binary .ADD .x6 .x6 .x7,fetch .x8 .x6 0,
  fetch .x9 .x1 24,immediate .ADDI .x9 .x9 (-1),binary .AND .x8 .x8 .x9,
  shl .x8 .x8 3,fetch .x9 .x1 56,binary .ADD .x8 .x9 .x8]


theorem row_eq (base n : Nat) : base+n*2^5 = ptr base n := by unfold ptr;omega

theorem index_ok (a : Key s z left child n v) : indexHead.ok s := by
  change True ∧ True ∧ 
    accessValid (s.getReg .x3 + w 0) 8 = true ∧ True ∧ True ∧ 
    accessValid ((s.getMem (s.getReg .x3 + w 0) + (s.getReg .x10 <<< (5:Nat))) + w 0) 8 = true ∧ 
    accessValid (s.getReg .x1 + w 24) 8 = true ∧ True ∧ True ∧ True ∧ 
    accessValid (s.getReg .x1 + w 56) 8 = true ∧ True ∧ True
  simp only [a.frame,a.owner,a.index,w_add,w_shl,Nat.add_zero,as_rd,a.cell,
    row_eq,true_and,and_true]
  refine ⟨headerOK (k:=0) (by decide) (by decide),access (by have := a.words.fit;omega) a.words.aligned,
    headerOK (by decide) (by decide),headerOK (by decide) (by decide)⟩

theorem index_get (a : Key s z left child n v) (d : Fork z left right b) :
    Indexed (indexHead.next s) z left child n (tagOf b v) := by
  have e : (indexHead.next s).getReg .x12 = (s.getReg .x10 + w 0) ∧
    (indexHead.next s).getReg .x11 = (s.getReg .x3 + w 258) ∧
    (indexHead.next s).getReg .x6 = (s.getMem (s.getReg .x3 + w 0) + (s.getReg .x10 <<< (5:Nat))) ∧
    (indexHead.next s).getReg .x7 = (s.getReg .x10 <<< (5:Nat)) ∧
    (indexHead.next s).getReg .x8 = (s.getMem (s.getReg .x1 + w 56) + ((s.getMem ((s.getMem (s.getReg .x3 + w 0) + (s.getReg .x10 <<< (5:Nat))) + w 0) &&& (s.getMem (s.getReg .x1 + w 24) + signExtend12 (-1))) <<< (3:Nat))) ∧
    (indexHead.next s).getReg .x9 = s.getMem (s.getReg .x1 + w 56) :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  simp only [a.frame,a.owner,a.index,w_add,w_shl,Nat.add_zero,as_rd,a.cell,row_eq,
    a.top.slots,a.top.heads,a.words.lo,d.buckets,Layout.dec_one (2^b) (by positivity),Gather.tag_read v d.width] at e
  obtain ⟨r12,r11,r6,r7,r8,r9⟩ := e
  refine ⟨a.frame,a.owner,a.first,?_,?_,r12⟩
  · rw [r8];unfold home;rw [show 2^3=(8:Nat) by rfl,Nat.mul_comm (tagOf b v) 8]
  · rw [r11];rfl

theorem index_run (h : Hash) (a : Key s z left child n v) :
    Exec h (indexHead.reserve 14) s (indexHead.next s) 14 0 0 ∧ Clobber s (indexHead.next s) 6 12 := by
  refine ⟨Pack.exec h (index_ok a) (by decide) (by decide),?_⟩
  intro r e;cases r <;> first | exact absurd e (by decide) | rfl

end Offer

end A156.Sign

end

