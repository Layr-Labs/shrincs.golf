-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Signer.FillLimit
import ShrincsGolfCandidate.CamusText.MathBlocks

-- ShrincsGolfCandidate.SignerFillRun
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
namespace Fill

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

theorem lengths (l : Code) :
    (step l).length=137+l.length ∧ (loop l).length=144+l.length ∧ (fill l).length=159+l.length := by
  obtain ⟨a,b,c,d⟩ := fixed
  simp only [fill,step,loop,call,List.length_append,Batch.repeat_length,Batch.split_length,
    List.length_nil,a,b,c,d]
  constructor;omega
  constructor <;> omega

theorem fill_ok {l : Code} (valid : Emit.valid l=true)
    (a : Emit.valid [done.code,jump (-(↑(5:Nat)+↑(137+l.length)+1))]=true)
    (b : Emit.valid [absent.code,jump (↑(144+l.length)+2),jump 1]=true) :
    Emit.valid (fill l)=true := by
  obtain ⟨e,x,f,m⟩ := encodes
  have y : Emit.valid (step l)=true := by
    simp only [step,call,Emit.valid_append,e,x,f,valid,Bool.and_true]
  have z : Emit.valid (loop l)=true := by
    apply Batch.repeat_ok y;rw [(lengths l).1];exact a
  rw [fill,Emit.valid_append,m]
  apply Bool.and_eq_true_iff.mpr
  exact ⟨rfl,Batch.split_ok z rfl (by rw [(lengths l).2.1];exact b)⟩

theorem inspect_run (h : Hash) (fr : s.getReg .x1=w z.base) (a : Waiting layout s e p) :
    Exec h (inspect.reserve 4) s (inspect.next s) 4 0 0 ∧
    Clobber s (inspect.next s) 3 30 ∧ Reply (inspect.next s) p true ∧
    (absent.read (inspect.next s)=true ↔ e.q=[]) := by
  have r : (inspect.next s).getReg .x10=w p := by
    change s.getMem (s.getReg .x1+w 128) = _
    rw [fr,w_add,as_rd,a.count.point]
  refine ⟨Pack.exec h ?_ (by decide) (by decide),?_,⟨r,rfl⟩,?_⟩
  · change accessValid (s.getReg .x1+w 128) 8=true ∧ True ∧ True
    rw [fr,w_add]
    exact ⟨headerOK (by decide) (by decide),trivial,trivial⟩
  · intro r e;cases r <;> first | exact absurd e (by decide) | rfl
  · have := a.lists.lt
    change ((inspect.next s).getReg .x10 == w 0)=true ↔ _
    rw [r,beq_iff_eq,w_eq (by omega) (by decide),a.lists.zero]

theorem run (a : Pool layout ctx s stop tl tr k i e p) (fr : s.getReg .x1=w z.base)
    (cl : closed e=true) (xl : Next h ctx l tl (k-1) (2*i) n)
    (xr : Next h ctx l tr (k-1) (2*i+1) n) (short : l.length ≤ 261900) :
    let o := result h ctx b tl tr k i (tl.cap+tr.cap) e
    ∃ t c j, Covers h (fill l) s t (8+c) o.1 ∧
      Exit layout ctx s t stop tl tr k i n c e o.2.1 o.2.2 j := by
  obtain ⟨x,r,q,test⟩ := inspect_run h fr a.waiting
  have u : Pool layout ctx (inspect.next s) stop tl tr k i e p := a.copy rfl
  by_cases nil : e.q=[]
  · have z := a.waiting.lists.zero.mpr nil
    subst p
    obtain ⟨t,c,j,g,y⟩ := loop_run u fr cl nil xl xr
      (by rw [(lengths l).1];omega) (m:=tl.cap+tr.cap) (by omega)
    refine ⟨t,c,j,(Covers.pre x (Covers.yes (test.mpr nil) (by decide) g)).relax (by omega),
      r.trans y.regs,⟨fun _ h i f m => y.edit.range _ h i f m,fun _ l e => y.edit.keep _ l e⟩,
      y.ready,y.grows,y.reply,y.bill,y.found,y.clean⟩
  · rw [found h ctx b tl tr k i _ nil]
    have ok := Bool.eq_false_iff.mpr (mt test.mp nil)
    have gr := x.seq (Exec.no ok (l:=loop l) (by rw [(lengths l).2.1];omega) Exec.nil)
    refine ⟨_,0,p,Covers.nop gr,r,⟨fun _ _ _ _ _ => rfl,fun _ _ _ => rfl⟩,
      u,.refl,by rw [cl]; exact q,?_,?_,fun _ => cl⟩
    · simp [extra]
    · cases eq : e.q with
      | nil => contradiction
      | cons => rfl

end Fill

end A156.Sign

end

-- ShrincsGolfCandidate.SignerPullCode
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
namespace Pull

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

def read := many [fetch .x3 .x1 8,fetch .x4 .x1 16,fetch .x7 .x1 112,
  fetch .x8 .x1 120,shl .x9 .x10 3]


def fromL := many [mv .x26 .x10,mv .x27 .x8,binary .ADD .x17 .x3 .x9,
  load .two .x17 .x17 258]
def fromR := many [mv .x26 .x7,mv .x27 .x10,binary .ADD .x17 .x4 .x9,
  load .two .x17 .x17 258]
def even : Cond := ⟨.eq,.x7,.x8,by decide,by decide⟩
def route := fork even (fromL.reserve 6) (fromR.reserve 6)
def storeNext := store .eight .x1 .x17 128
def pop := read.reserve 7 ++ route ++ storeNext.reserve 3

theorem valid : Emit.valid pop = true ∧ pop.length=42 := by decide +kernel

structure Seen (z left right : Block) (s : MachineState) (xs ys : List VT) (p : Nat) : Prop where
  frame : s.getReg .x1=w z.base
  lhs : s.getReg .x3=w left.base
  rhs : s.getReg .x4=w right.base
  lenL : s.getReg .x7=w xs.length
  lenR : s.getReg .x8=w ys.length
  off : s.getReg .x9=w (p*8)
  head : s.getReg .x10=w p

theorem read_run (h : Hash) (a : Waiting layout s e p) (f : s.getReg .x1=w z.base)
    (head : s.getReg .x10=w p) :
    Exec h (read.reserve 7) s (read.next s) 7 0 0 ∧ Clobber s (read.next s) 3 9 ∧
      Seen z left right (read.next s) e.xs e.ys p := by
  have ok : read.ok s := by
    change 
      accessValid (s.getReg .x1 + w 8) 8 = true ∧ 
      accessValid (s.getReg .x1 + w 16) 8 = true ∧ 
      accessValid (s.getReg .x1 + w 112) 8 = true ∧ 
      accessValid (s.getReg .x1 + w 120) 8 = true ∧ True ∧ True
    simp only [f,w_add,and_true,true_and]
    repeat' first | apply And.intro | exact headerOK (by decide) (by decide)
  have e : (read.next s).getReg .x3 = s.getMem (s.getReg .x1 + w 8) ∧
    (read.next s).getReg .x4 = s.getMem (s.getReg .x1 + w 16) ∧
    (read.next s).getReg .x7 = s.getMem (s.getReg .x1 + w 112) ∧
    (read.next s).getReg .x8 = s.getMem (s.getReg .x1 + w 120) ∧
    (read.next s).getReg .x9 = (s.getReg .x10 <<< (3:Nat)) :=
    ⟨rfl,rfl,rfl,rfl,rfl⟩
  simp only [f,head,w_add,w_shl,as_rd,a.header.lhs,a.header.rhs,a.count.xs,a.count.ys] at e
  obtain ⟨r3,r4,r7,r8,r9⟩ := e
  refine ⟨Pack.exec h ok (by decide) (by decide),?_,f,r3,r4,r7,r8,r9,head⟩
  intro r e;cases r <;> first | exact absurd e (by decide) | rfl

structure Chosen (z left right : Block) (s : MachineState) (j k : Nat) : Prop where
  frame : s.getReg .x1=w z.base
  lhs : s.getReg .x3=w left.base
  rhs : s.getReg .x4=w right.base
  idL : s.getReg .x26=w j
  idR : s.getReg .x27=w k

theorem address (d : Before z child) (i : Nat) (o : Bool) :
    child.base+i*8+258=(d.deck .discovery o).link i := by
  change child.base+i*8+258 = child.base+256+2+8*i;omega

theorem side (a : Seen z left right s xs' ys' p) (l : xs'.length ≤ left.cap)
    (r : ys'.length ≤ right.cap) :
    even.read s = true ↔ xs'.length=ys'.length := by
  have := left.lim;have := left.enough;have := right.lim;have := right.enough
  change (s.getReg .x7 == s.getReg .x8)=true ↔ _
  rw [a.lenL,a.lenR,beq_iff_eq,w_eq (by omega) (by omega)]

theorem route_run (h : Hash) (a : Seen z left right s xs' ys' p)
    (l : xs'.length ≤ left.cap) (r : ys'.length ≤ right.cap)
    (u : Lists layout s xs' ys' p (pk::ts)) :
    ∃ t, Exec h route s t 10 0 0 ∧ Clobber s t 17 27 ∧ t.mem=s.mem ∧
      Chosen z left right t (frontL xs' ys' p) (frontR xs' ys' p) ∧
      t.getReg .x17=w (Advance.rest layout s xs' ys' p) := by
  by_cases eq : xs'.length=ys'.length
  · have br := (side a l r).mpr eq
    have track := u.front
    rw [Advance.Front,if_pos eq] at track
    have ok : fromL.ok s := by
      change True ∧ True ∧ True ∧ accessValid (s.getReg .x3+s.getReg .x9+w 258) 2=true ∧ True
      rw [a.lhs,a.off,w_add,w_add,address layout.left _ false]
      exact ⟨trivial,trivial,trivial,(Deck.link_ok track.head.2.1).valid,trivial⟩
    refine ⟨_,Exec.yes br (by decide) (Pack.exec h ok (by decide) (by decide)),?_,rfl,
      ⟨a.frame,a.lhs,a.rhs,?_,?_⟩,?_⟩
    · intro r e;cases r <;> first | exact absurd e (by decide) | rfl
    · rw [frontL,if_pos eq]
      change s.getReg .x10+0#64 = _
      rw [BitVec.add_zero,a.head]
    · rw [frontR,if_pos eq]
      change s.getReg .x8+0#64 = _
      rw [BitVec.add_zero,a.lenR]
    · change (s.getHalfword (s.getReg .x3+s.getReg .x9+w 258)).zeroExtend 64 = _
      rw [a.lhs,a.off,w_add,w_add,address layout.left _ false,read_half,Advance.rest,if_pos eq];rfl
  · have br := Bool.eq_false_iff.mpr (mt (side a l r).mp eq)
    have track := u.front
    rw [Advance.Front,if_neg eq] at track
    have ok : fromR.ok s := by
      change True ∧ True ∧ True ∧ accessValid (s.getReg .x4+s.getReg .x9+w 258) 2=true ∧ True
      rw [a.rhs,a.off,w_add,w_add,address layout.right _ true]
      exact ⟨trivial,trivial,trivial,(Deck.link_ok track.head.2.1).valid,trivial⟩
    refine ⟨_,Exec.no br (by decide) (Pack.exec h ok (by decide) (by decide)),?_,rfl,
      ⟨a.frame,a.lhs,a.rhs,?_,?_⟩,?_⟩
    · intro r e;cases r <;> first | exact absurd e (by decide) | rfl
    · rw [frontL,if_neg eq]
      change s.getReg .x7+0#64 = _
      rw [BitVec.add_zero,a.lenL]
    · rw [frontR,if_neg eq]
      change s.getReg .x10+0#64 = _
      rw [BitVec.add_zero,a.head]
    · change (s.getHalfword (s.getReg .x4+s.getReg .x9+w 258)).zeroExtend 64 = _
      rw [a.rhs,a.off,w_add,w_add,address layout.right _ true,read_half,Advance.rest,if_neg eq];rfl

end Pull

end A156.Sign

end

-- ShrincsGolfCandidate.SignerPullSave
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
namespace Pull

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

theorem store_run (h : Hash) (a : Chosen z left right s j k) (c : s.getReg .x17=w n) :
    Exec h (storeNext.reserve 3) s (storeNext.next s) 3 0 0 ∧
    Clobber s (storeNext.next s) 3 30 ∧ Local s (storeNext.next s) (z.base+128) (z.base+136) ∧
    rd (storeNext.next s) (z.base+128)=w n ∧ Chosen z left right (storeNext.next s) j k := by
  have eq : storeNext.next s = wr s (z.base+128) (w n) := by
    change s.setMem (s.getReg .x1+w 128) (s.getReg .x17) = _
    rw [a.frame,c,w_add];rfl
  have := z.sorted;have := z.native_end
  refine ⟨Pack.exec h ?_ (by decide) (by decide),fun _ _ => rfl,?_,?_,
    a.frame,a.lhs,a.rhs,a.idL,a.idR⟩
  · change accessValid (s.getReg .x1+w 128) 8=true
    rw [a.frame,w_add];exact headerOK (by decide) (by decide)
  · rw [eq];exact Local.write (by omega) (le_refl _) (by omega)
  · rw [eq,rd_here]

theorem write_pool (a : Pool layout ctx s stop tl tr k i e p)
    (f : Lists layout s e.xs e.ys j ts) (m : Local s t (z.base+128) (z.base+136))
    (u : rd t (z.base+128)=w j) :
    Pool layout ctx t stop tl tr k i {e with q:=ts} j := by
  have := layout.left.before;have := layout.right.before;have := z.sorted
  have := z.begin;have := left.sorted;have := right.sorted
  have := a.limits;have : Heap.values < 2^64 := by decide
  have e₀ : ∀ i, i < 128 → rd t (z.base+i)=rd s (z.base+i) :=
    fun _ h => m _ (by omega) (by omega)
  have d := a.waiting;have h := d.header
  have hdr : Layout.Both z left right t :=
    ⟨⟨(e₀ 0 (by decide)).trans h.cell,(e₀ _ (by decide)).trans h.slots,
      (e₀ _ (by decide)).trans h.cap,(e₀ _ (by decide)).trans h.col,
      (e₀ _ (by decide)).trans h.links,(e₀ _ (by decide)).trans h.heads⟩,
      (e₀ _ (by decide)).trans h.lhs,(e₀ _ (by decide)).trans h.rhs⟩
  refine ⟨⟨hdr,(m _ (by omega) (by omega)).trans d.toL,(m _ (by omega) (by omega)).trans d.toR,
    ⟨(e₀ _ (by decide)).trans d.count.xs,(e₀ _ (by decide)).trans d.count.ys,u⟩,
    f.keep (.early layout (m.widen (le_refl _) (by omega))),d.viewL,d.viewR⟩,
    a.leftTree.copy ?_,a.rightTree.copy ?_⟩
  all_goals
    exact ⟨fun _ h => m _ (by omega) (by omega),
      fun _ l r _ => m _ (by omega) (by omega)⟩

theorem pop_run (h : Hash) (a : Pool layout ctx s stop tl tr k i e p)
    (q : e.q=pk::ts) (fr : s.getReg .x1=w z.base) (id : s.getReg .x10=w p) :
    let j := frontL e.xs e.ys p
    let m := frontR e.xs e.ys p
    ∃ t j', Exec h pop s t 20 0 0 ∧ Clobber s t 3 30 ∧ Edit z s t stop ∧
      Chosen z left right t j m ∧ Pool layout ctx t stop tl tr k i {e with q:=ts} j' ∧
      atPos e.xs j pk.1 ∧ atPos e.ys m pk.2 := by
  obtain ⟨x,r,d⟩ := read_run h a.waiting fr id
  have f := a.waiting.lists
  rw [q] at f
  obtain ⟨l,v,y⟩ := f.pop
  have f' := f.keep (t:=read.next s) ⟨fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  obtain ⟨u,go,reg,mem,c,pt⟩ := route_run h d a.limits.2.2.2.2.2.1 a.limits.2.2.2.2.2.2 f'
  obtain ⟨store,rr,loc,val,ans⟩ := store_run h c pt
  have all : Local s (storeNext.next u) (z.base+128) (z.base+136) :=
    fun _ l r => (loc _ l r).trans (Batch.same mem _)
  have := z.sorted;have := layout.right.before;have := right.sorted;have := a.limits
  have := z.native_end
  exact ⟨_,_,(x.seq go).seq store,
    ((r.wider (by decide) (by decide)).trans (reg.wider (by decide) (by decide))).trans rr,
    ⟨.localMem (all.widen (by omega) (by omega)),fun _ l h => all _ (by omega) (by omega)⟩,
    ans,write_pool a y all val,l,v⟩

end Pull

end A156.Sign

end

-- ShrincsGolfCandidate.SignerPullArgs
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
namespace Pull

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

def loadPair := many [fetch .x10 .x3 0,fetch .x11 .x4 0,shl .x19 .x26 5,
  binary .ADD .x10 .x10 .x19,shl .x19 .x27 5,binary .ADD .x11 .x11 .x19,
  li .x12 0,fetch .x13 .x1 64,fetch .x14 .x1 72,
  fetch .x22 .x1 0,fetch .x23 .x1 48,fetch .x24 .x1 80,
  immediate .ADDI .x24 .x24 1,shl .x25 .x27 13,binary .ADD .x25 .x26 .x25]


def update := mv .x25 .x24
def compress := loadPair.reserve 17 ++ Record.generate ++ update.reserve 3
def record := compress ++ Advance.issue
def one := pop ++ record

theorem pair_ok (a : Chosen z left right s j m) : loadPair.ok s := by
  change 
    accessValid (s.getReg .x3 + w 0) 8 = true ∧ 
    accessValid (s.getReg .x4 + w 0) 8 = true ∧ True ∧ True ∧ True ∧ True ∧ True ∧ 
    accessValid (s.getReg .x1 + w 64) 8 = true ∧ 
    accessValid (s.getReg .x1 + w 72) 8 = true ∧ 
    accessValid (s.getReg .x1 + w 0) 8 = true ∧ 
    accessValid (s.getReg .x1 + w 48) 8 = true ∧ 
    accessValid (s.getReg .x1 + w 80) 8 = true ∧ True ∧ True ∧ True ∧ True
  simp only [a.frame,a.lhs,a.rhs,w_add,and_true,true_and]
  repeat' first | apply And.intro | exact headerOK (by decide) (by decide)

structure Source (layout : Fork z left right b) (ctx : Ctx) (s : MachineState)
    (stop : Nat) (tl tr : Tr) (k i : Nat) (e : Half) (p : Nat) (pk : Pick) (j m : Nat) : Prop where
  pool : Pool layout ctx s stop tl tr k i e p
  clean : closed e=true
  chosen : Chosen z left right s j m
  atL : atPos e.xs j pk.1
  atR : atPos e.ys m pk.2

theorem Source.covered (u : Source layout ctx s stop tl tr k i e p pk j m) :
    Covered (prior e.l) (prior e.r) (nodes pk) := by
  have a := u.pool.waiting
  exact ⟨Dir.code_mem.mp (by rw [nodes,a.viewL.id u.atL];exact u.atL.1),
    Dir.code_mem.mp (by rw [nodes,a.viewR.id u.atR];exact u.atR.1)⟩

theorem load_run (h : Hash) (a : Chosen z left right s j m) :
    Exec h (loadPair.reserve 17) s (loadPair.next s) 17 0 0 ∧ Clobber s (loadPair.next s) 10 25 := by
  refine ⟨Pack.exec h (pair_ok a) (by decide) (by decide),?_⟩
  intro r e;cases r <;> first | exact absurd e (by decide) | rfl

theorem pair_args (u : Source layout ctx s stop tl tr k i e p pk j m)
    (d : CacheAt z s base tree hist e) :
    Inputs (loadPair.next s) base tree 0 (ptr left.cells j) (ptr right.cells m) pk.1.val pk.2.val ∧
    Destination z.lazy (loadPair.next s) ((outputs hist).length+1)
      (pairID (prior e.l) (prior e.r) (nodes pk)) := by
  have a := u.chosen
  have wait := u.pool.waiting
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp u.clean
  have x := u.pool.leftTree.at l wait.viewL u.atL
  have y := u.pool.rightTree.at r wait.viewR u.atR
  have e : (loadPair.next s).getReg .x10 = (s.getMem (s.getReg .x3 + w 0) + (s.getReg .x26 <<< (5:Nat))) ∧
    (loadPair.next s).getReg .x11 = (s.getMem (s.getReg .x4 + w 0) + (s.getReg .x27 <<< (5:Nat))) ∧
    (loadPair.next s).getReg .x19 = (s.getReg .x27 <<< (5:Nat)) ∧
    (loadPair.next s).getReg .x12 = w 0 ∧
    (loadPair.next s).getReg .x13 = s.getMem (s.getReg .x1 + w 64) ∧
    (loadPair.next s).getReg .x14 = s.getMem (s.getReg .x1 + w 72) ∧
    (loadPair.next s).getReg .x22 = s.getMem (s.getReg .x1 + w 0) ∧
    (loadPair.next s).getReg .x23 = s.getMem (s.getReg .x1 + w 48) ∧
    (loadPair.next s).getReg .x24 = (s.getMem (s.getReg .x1 + w 80) + w 1) ∧
    (loadPair.next s).getReg .x25 = (s.getReg .x26 + (s.getReg .x27 <<< (13:Nat))) :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  simp only [a.frame,a.lhs,a.rhs,a.idL,a.idR,w_add,w_shl,Nat.add_zero,as_rd,
    x.header.cell,y.header.cell,Offer.row_eq,d.stage.head,d.stage.index,d.stage.seen,
    wait.header.cell,wait.header.links] at e
  obtain ⟨r10,r11,r19,r12,r13,r14,r22,r23,r24,r25⟩ := e
  refine ⟨⟨r10,r11,r12,?_,r14,x.item.val.copy (fun _ _ _ => rfl),
    y.item.val.copy (fun _ _ _ => rfl)⟩,r22,r23,?_,?_⟩
  · rw [stamp,Compress.hi_none (u.pool.leftTree.low pk.1.val u.covered.1)
      (u.pool.rightTree.low pk.2.val u.covered.2),Nat.zero_mul,Nat.add_zero];exact r13
  · rw [Record.outputs_len];exact r24
  · rw [pairID,nodes,wait.viewL.id u.atL,wait.viewR.id u.atR,r25]
    congr 1;omega

end Pull

end A156.Sign

end

-- ShrincsGolfCandidate.SignerPullEdit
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
namespace Pull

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

theorem effect (a : Extended z.lazy s t vs ds v n) : Effect s t z.cells z.heads := by
  have l : (vs++[v]).length ≤ z.cap := a.catalog.cap
  rw [List.length_append,List.length_singleton] at l
  intro j hi away scratch range
  rcases range with q|q
  · apply a.edit _ q
    have := z.enough
    simp only [Record.Outside,Block.lazy,Arena.row,Arena.line]
    unfold Block.heads Block.links at *;constructor <;> omega
  · apply a.over (Tip.under z false) _ _ hi q
    have : fromHash ≤ toHash := by decide
    omega

structure Altered (z : Block) (s t : MachineState) : Prop where
  stable : ∀ p, p < Heap.values → (p < z.cells ∨ z.heads ≤ p) → (p < z.base+80 ∨ z.base+88 ≤ p) → rd t p=rd s p
  effect : Effect s t (z.base+80) z.heads

theorem Altered.of_write (a : Effect s t z.cells z.heads)
    (b : Local t u (z.base+80) (z.base+88))
    : Altered z s u := by
  have := z.sorted
  refine ⟨?_,(a.widen (by omega) (le_refl _)).trans (.localMem (b.widen (le_refl _) (by omega)))⟩
  intro p hp either neq
  have : Heap.values < 2^64 := by decide
  rw [b _ (by omega) neq]
  rcases either with l|r
  · exact a.before l (by omega)
  · exact a.after r hp

theorem Altered.parent (x : Altered z s t) (fin : z.endAt ≤ stop)
    (reg : Clobber s t 3 30) : Returned z s t stop := by
  have := z.sorted
  exact ⟨reg,x.effect.widen (le_refl _) (by omega),x.stable _ (by omega) (by omega) (by omega),
    fun _ l h => x.stable _ (by omega) (by omega) (by omega)⟩

theorem Altered.follows (x : Altered z s t) (a : Before z child) (upper : stop ≤ Heap.values) :
    Quiet child s t stop := by
  have := a.before;have := z.sorted;have := z.begin
  exact ⟨fun _ l => x.stable _ (by omega) (by omega) (by omega),
    fun _ l h _ => x.stable _ (by omega) (by omega) (by omega)⟩

theorem Altered.pool (x : Altered z s t) (a : Pool layout ctx s stop tl tr k i e p) :
    Pool layout ctx t stop tl tr k i e p := by
  have := z.sorted;have := layout.left.before;have := left.sorted
  have := layout.right.before;have := right.sorted
  have hd (k : Nat) (l : k < 256) (ne : k < 80 ∨ 88 ≤ k) :=
    x.stable (z.base+k) (by omega) (by omega) (by omega)
  have u := a.waiting
  have h := u.header
  have hdr : Layout.Both z left right t :=
    ⟨⟨(hd 0 (by decide) (by decide)).trans h.cell,(hd _ (by decide) (by decide)).trans h.slots,
      (hd _ (by decide) (by decide)).trans h.cap,(hd _ (by decide) (by decide)).trans h.col,
      (hd _ (by decide) (by decide)).trans h.links,(hd _ (by decide) (by decide)).trans h.heads⟩,
      (hd _ (by decide) (by decide)).trans h.lhs,(hd _ (by decide) (by decide)).trans h.rhs⟩
  have keep : Advance.Still z left right s t := by
    constructor <;> intro p l h <;> exact x.stable _ (by omega) (by omega) (by omega)
  exact ⟨⟨hdr,(x.stable _ (by omega) (by omega) (by omega)).trans u.toL,
    (x.stable _ (by omega) (by omega) (by omega)).trans u.toR,
    ⟨(hd _ (by decide) (by decide)).trans u.count.xs,(hd _ (by decide) (by decide)).trans u.count.ys,
      (hd _ (by decide) (by decide)).trans u.count.point⟩,u.lists.keep keep,u.viewL,u.viewR⟩,
    a.leftTree.copy (x.follows layout.left (by omega)),a.rightTree.copy (x.follows layout.right
      a.rightTree.limits.2.1)⟩

end Pull

end A156.Sign

end

-- ShrincsGolfCandidate.SignerPullHash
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
namespace Pull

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

def nextHist (hist : Entries) (pk : Pick) (v : Node) := hist++[(nodes pk,v)]

theorem outputs_next : outputs (nextHist hist pk v)=outputs hist++[v] := by
  rw [nextHist,outputs,List.map_append];rfl

theorem keys_next : keys ns ms (nextHist hist pk v)=keys ns ms hist++[pairID ns ms (nodes pk)] := by
  rw [nextHist,keys,List.map_append];rfl

theorem term_valid : Emit.valid one=true := by
  rw [one,Emit.valid_append,valid.1,record,Emit.valid_append,Advance.valid.1,compress,
    Emit.valid_append,Emit.valid_append,Record.generate_valid]
  decide +kernel

theorem compress_run (h : Hash) (port : Port ctx k i base tree false)
    (u : Source layout ctx s stop tl tr k i e p pk j m)
    (d : CacheAt z s base tree hist e) (lt : hist.length < z.cap) :
    let o := play h (atPort ctx k i 0 pk.1.val pk.2.val)
    let more := nextHist hist pk o.2
    ∃ t, Covers h compress s t 513 o.1 ∧ Clobber s t 3 30 ∧ Effect s t z.cells z.heads ∧
      t.getReg .x25=w more.length ∧ (t.getReg .x16 != 0) = (outputs hist).contains o.2 ∧
      Catalog z.lazy t (outputs more) (keys (prior e.l) (prior e.r) more) := by
  obtain ⟨x,r⟩ := load_run h u.chosen
  obtain ⟨a,dest⟩ := pair_args u d
  have before : Catalog z.lazy (loadPair.next s) (outputs hist)
      (keys (prior e.l) (prior e.r) hist) := d.records.stable (fun _ _ _ => rfl)
  have size : (outputs hist).length+1 ≤ z.lazy.cap := by
    rw [Record.outputs_len];exact lt
  obtain ⟨v,c,y⟩ := Record.generate_run h port (by decide) (Or.inr rfl) a dest before size
    (Tip.under z false)
  have update_run := Pack.exec (v:=update) (s:=v) h (by trivial)
    (show 3 ≤ 2048 by decide) (by decide)
  have reg : Clobber (loadPair.next s) v 3 30 := by
    intro f he
    apply y.regs _ _ (by omega)
    rintro rfl
    change 5 < 3 ∨ 30 < 5 at he;omega
  have q : Clobber v (update.next v) 3 30 := by
    intro f he;cases f <;> first | exact absurd he (by decide) | rfl
  refine ⟨_,(Covers.pre x c).post update_run,((r.wider (by decide) (by decide)).trans reg).trans q,
    fun _ l r u v => effect y _ l r u v,?_,y.duplicate,?_⟩
  · change v.getReg .x24+0#64 = _
    rw [BitVec.add_zero,(y.regs _ (by decide) (by decide)).trans dest.id,
      Record.outputs_len,nextHist,List.length_append,List.length_singleton]
  · rw [outputs_next,keys_next]
    exact y.catalog.stable (fun _ _ _ => rfl)

theorem record_run (h : Hash) (port : Port ctx k i base tree false)
    (u : Source layout ctx s stop tl tr k i e p pk j m)
    (d : CacheAt z s base tree hist e) (lt : hist.length < z.cap) :
    let o := play h (atPort ctx k i 0 pk.1.val pk.2.val)
    let more := nextHist hist pk o.2
    let hit := (outputs hist).contains o.2
    ∃ t, Covers h record s t 524 o.1 ∧ Clobber s t 3 30 ∧ Altered z s t ∧
      Reply t (if hit then 0 else more.length) (!hit) ∧ CacheAt z t base tree more e := by
  obtain ⟨v,x,r,y,id,ne,c⟩ := compress_run h port u d lt
  obtain ⟨t,w,reg,f,k,rep⟩ := Advance.issue_run h ((r _ (by decide)).trans u.chosen.frame) id ne
  have a := Altered.of_write y f
  have := z.sorted;have := z.native_end
  exact ⟨_,x.post w,r.trans (reg.wider (by decide) (by decide)),a,rep,
    ⟨(a.stable _ (by omega) (by omega) (by omega)).trans d.stage.head,
      (a.stable _ (by omega) (by omega) (by omega)).trans d.stage.index,k⟩,
    Advance.lazy_copy c (fun _ l h => f _ (by omega) (by omega)),d.pairs.more u.covered _⟩

end Pull

end A156.Sign

end

-- ShrincsGolfCandidate.SignerPullOne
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
namespace Pull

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

open Advance (Appears)
def option (hist : Entries) (pk : Pick) (v : Node) : Option VT :=
  if (outputs hist).contains v then none else some (.up v pk.1 pk.2)

theorem joined_clean (h : (outputs hist).Nodup) :
    (Advance.joined hist e).clean=closed e := by
  simp only [Advance.joined,St.clean,closed,show (hist.map Prod.snd).Nodup from h,
    decide_true,Bool.true_and]

theorem snoc_clean (h : (outputs hist).Nodup) (c : closed e=true) :
    (Advance.joined (nextHist hist pk v) e).clean= !(outputs hist).contains v := by
  have eq := Bool.and_eq_true_iff.mp c
  change (decide (outputs (nextHist hist pk v)).Nodup && e.l.clean && e.r.clean) = _
  rw [outputs_next,Advance.clean_snoc h,eq.1,eq.2,Bool.and_true,Bool.and_true]

theorem grows {f : Half} {out : Entries} (a : Fill.Extends e f) (x : hist <+: out) :
    ∀ z, Appears (Advance.joined hist e) z → Appears (Advance.joined out f) z := by
  rintro (_|⟨v,l,r⟩) u
  · cases u
  · change ((l.val,r.val),v) ∈ hist ∧ l ∈ e.xs ∧ r ∈ e.ys at u
    exact ⟨x.subset u.1,a.left.subset u.2.1,a.right.subset u.2.2⟩

theorem progress (ex : Fill.Extends h₀ e) (h : (outputs hist).Nodup) (cl : closed e=true)
    (lx : pk.1 ∈ e.xs) (rx : pk.2 ∈ e.ys) (v : Node) (ts : List Pick) :
    Rise (Advance.joined hist h₀) (Advance.joined (nextHist hist pk v) {e with q:=ts})
      (option hist pk v) := by
  have p : Fill.Extends h₀ {e with q:=ts} := ⟨ex.left,ex.right,ex.pl,ex.pr⟩
  have h₁ : Appears (Advance.joined (nextHist hist pk v) {e with q:=ts}) (.up v pk.1 pk.2) :=
    ⟨List.mem_append_right _ List.mem_cons_self,lx,rx⟩
  exact Advance.clean_compare (st:=Advance.joined hist h₀)
    (snoc_clean (e:={e with q:=ts}) h cl) outputs_next
    (grows p (List.prefix_append _ _)) h₁ rfl

theorem one_run (h : Hash) (port : Port ctx k i base tree false)
    (a : Pool layout ctx s stop tl tr k i e p) (d : CacheAt z s base tree hist e)
    (lt : hist.length<z.cap) (un : (outputs hist).Nodup) (cl : closed e=true)
    (q : e.q=pk::ts) (fr : s.getReg .x1=w z.base) (id : s.getReg .x10=w p)
    (ex : Fill.Extends h₀ e) :
    let o := play h (atPort ctx k i 0 pk.1.val pk.2.val)
    let more := nextHist hist pk o.2
    let e' := {e with q:=ts}
    let st' := Advance.joined more e'
    let ret := option hist pk o.2
    ∃ t j, Covers h one s t 544 o.1 ∧ Returned z s t stop ∧
      Rise (Advance.joined hist h₀) st' ret ∧ Reply t (ticket (prior st').length ret) st'.clean ∧
      CacheAt z t base tree more e' ∧ Pool layout ctx t stop tl tr k i e' j := by
  obtain ⟨v,j,x,r,m,sel,pool,l,r'⟩ := pop_run h a q fr id
  have staged := m.cache d
  have c : CacheAt z v base tree hist {e with q:=ts} :=
    ⟨staged.stage,staged.records,staged.pairs⟩
  obtain ⟨t,g,regs,u,rep,out⟩ := record_run h port
    (pk:=pk) ⟨pool,cl,sel,l,r'⟩ c lt
  have := a.limits;have := layout.right.before;have := right.sorted
  have t₁ := m.returned r
  have t₂ := u.parent (stop:=stop) (by omega) regs
  refine ⟨_,j,Covers.pre x g,⟨r.trans regs,t₁.edit.trans t₂.edit,t₂.parent.trans t₁.parent,
    fun _ l h => (t₂.lanes _ l h).trans (t₁.lanes _ l h)⟩,
    progress ex un cl (List.mem_of_getElem? l.2) (List.mem_of_getElem? r'.2) _ _,?_,
    out,u.pool pool⟩
  rw [snoc_clean un (show closed {e with q:=ts}=true from cl),option,Advance.ticket_ite]
  simp only [Advance.joined,prior,List.length_map]
  exact rep

end Pull

end A156.Sign

end

-- ShrincsGolfCandidate.SignerLazyCode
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
open Fill (Pool Next Account weight rate used credit failure)
namespace Lazy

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

def openNode := many [fetch .x25 .x1 80,fetch .x27 .x1 32]
def consume := fork Fill.absent [] Pull.one
def visit (l : Code) := Fill.fill l ++ consume
def branch (l : Code) := openNode.reserve 4 ++ fork Tip.atEnd (Advance.fail.reserve 4) (visit l)

def program : Nat → Code
  | 0 => Advance.oneLeaf
  | d+1 => Batch.choose Advance.oneLeaf (branch (program d))

theorem fixed :
    Advance.oneLeaf.length=179 ∧ consume.length=204 ∧ (openNode.reserve 4).length=7 ∧
    (Advance.fail.reserve 4).length=7 ∧ (Batch.test.reserve 3).length=6 := by decide +kernel

theorem lengths (l : Code) :
    (visit l).length=363+l.length ∧ (branch l).length=385+l.length := by
  obtain ⟨a,b,c,d,e⟩ := fixed
  simp only [visit,branch,List.length_append,Batch.split_length,(Fill.lengths l).2.2,b,c,d]
  constructor <;> omega

theorem length (n : Nat) : (program n).length=179+578*n := by
  induction n with
  | zero => exact fixed.1
  | succ n ih =>
    rw [program,Batch.choose,List.length_append,Batch.split_length,
      fixed.1,fixed.2.2.2.2,(lengths _).2,ih]
    omega

theorem short (hn : n ≤ 8) :
    (program n).length ≤ 261900 ∧ (branch (program n)).length+1 < 2^18 ∧
    (visit (program n)).length+1 < 2^18 := by
  rw [(lengths _).1,(lengths _).2,length]
  omega

theorem fixed_ok : Emit.valid consume=true ∧ Emit.valid (openNode.reserve 4)=true := by
  refine ⟨Batch.split_ok rfl Pull.term_valid (by decide +kernel),by decide +kernel⟩

theorem valid_at (n : Nat) (lim : n ≤ 8) : Emit.valid (program n)=true := by
  induction n with
  | zero => exact Advance.leaf_valid
  | succ n ih =>
    have le : n ≤ 7 := by omega
    have fy : Emit.valid (Fill.fill (program n)) = true := by
      apply Fill.fill_ok (ih (by omega)) <;> rw [length] <;> interval_cases n <;> decide +kernel
    have vis : Emit.valid (visit (program n))=true := by
      rw [visit,Emit.valid_append,fy,fixed_ok.1];rfl
    have inner : Emit.valid (branch (program n))=true := by
      rw [branch,Emit.valid_append,fixed_ok.2,Bool.true_and]
      apply Batch.split_ok Advance.valid.2 vis
      rw [(lengths _).1,length,fixed.2.2.2.1]
      interval_cases n <;> decide +kernel
    rw [program]
    apply Batch.choice_ok Advance.leaf_valid inner
    rw [(lengths _).2,fixed.1,length]
    interval_cases n <;> decide +kernel

theorem valid : Emit.valid (program 8)=true := valid_at 8 (by decide)

end Lazy

end A156.Sign

end

-- ShrincsGolfCandidate.SignerLazyCharge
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
open Fill (Pool Next Account weight rate used credit failure)
namespace Lazy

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

theorem open_run (h : Hash) (fr : s.getReg .x1 = w z.base) (hdr : Layout.Header z s)
    (d : CacheAt z s base tree hist e) :
    Exec h (openNode.reserve 4) s (openNode.next s) 4 0 0 ∧
      Clobber s (openNode.next s) 3 30 ∧
      (Tip.atEnd.read (openNode.next s) = true ↔ hist.length=z.cap) := by
  refine ⟨Pack.exec h ?_ (by decide) (by decide),?_,?_⟩
  · change accessValid (s.getReg .x1+w 80) 8=true ∧ accessValid (s.getReg .x1+w 32) 8=true ∧ True
    rw [fr,w_add,w_add]
    exact ⟨headerOK (by decide) (by decide),headerOK (by decide) (by decide),trivial⟩
  · intro r e;cases r <;> first | exact absurd e (by decide) | rfl
  · change (s.getMem (s.getReg .x1+w 80) == s.getMem (s.getReg .x1+w 32))=true ↔ _
    have := d.bound;have := z.enough;have := z.lim
    rw [fr,w_add,w_add,as_rd,as_rd,d.stage.seen,hdr.cap,beq_iff_eq,w_eq (by omega) (by omega)]

theorem unused {lg : Log} (a : Covers h l s t c lg) (rep : Reply t 0 ok) :
    Covers h (l++consume) s t (c+4) lg := by
  have eq : Fill.absent.read t = true := by
    change (t.getReg .x10 == w 0)=true;rw [rep.id];exact beq_self_eq_true _
  exact a.post (Exec.yes eq (by decide +kernel) Exec.nil)

theorem hit {lg : Log} (a : Covers h Pull.one s t c lg) (rep : Reply s p ok)
    (pos : p ≠ 0) (len : p < 65536) : Covers h consume s t (4+c) lg := by
  have ne : Fill.absent.read s = false := by
    change (s.getReg .x10 == w 0)=false
    rw [rep.id,beq_eq_false_iff_ne];exact mt (w_eq (by omega) (by decide)).mp pos
  exact Covers.no ne (by decide) a

theorem charge_miss (a : c+Fill.rate*weight e ≤ Fill.rate*weight h₀+Fill.extra n false)
    (hist : Entries) :
    Account (n+1) (15+(8+c+4)) (Advance.joined hist e) (Advance.joined hist h₀) none := by
  simp only [Account,Option.isSome_none,Bool.false_eq_true,if_false,Advance.joined,used,
    weight,Fill.rate,Fill.extra,Fill.failure] at a ⊢
  omega

theorem charge_hit (a : c+Fill.rate*weight e ≤ Fill.rate*weight h₀+Fill.extra n true)
    (hist : Entries) (pk : Pick) (v : Node) (ps : List Pick) (ret : Option VT) :
    Account (n+1) (15+(8+c+(4+544))) (Advance.joined hist e)
      (Advance.joined (Pull.nextHist hist pk v) {h₀ with q:=ps}) ret := by
  simp only [Account,Advance.joined,used,Pull.nextHist,List.length_append,List.length_singleton,
    weight,Fill.rate,Fill.extra,Fill.failure,credit,if_true] at a ⊢
  split <;> omega

theorem no_record (ex : Fill.Extends e h₀) (hist : Entries) :
    Rise (Advance.joined hist e) (Advance.joined hist h₀) none :=
  ⟨⟨List.prefix_refl _,Pull.grows ex (List.prefix_refl _)⟩,fun _ => rfl⟩

theorem after_fill (r : Fill.Exit layout ctx s t stop tl tr k i n c e ok h₀ p)
    (smallL : left.length < 8192) (smallR : right.length < 8192)
    (d : CacheAt z s base tree hist e) : CacheAt z t base tree hist h₀ := by
  have := left.enough;have := right.enough
  have := r.ready.leftTree.limits.2.2.2.1;have := r.ready.rightTree.limits.2.2.2.1
  exact (r.edit.cache d).extend r.grows.pl r.grows.pr (by omega) (by omega)

end Lazy

end A156.Sign

end

-- ShrincsGolfCandidate.SignerLazyVisit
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
open Fill (Pool Next Account weight rate used credit failure)
namespace Lazy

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

theorem visit_run (a : Pool layout ctx s stop tl tr k i e p)
    (port : Port ctx k i base tree false) (d : CacheAt z s base tree hist e)
    (width : z.length=3*z.cap) (sl : left.length<8192) (sr : right.length<8192)
    (fr : s.getReg .x1=w z.base) (cl : closed e=true) (un : (outputs hist).Nodup)
    (lt : hist.length<z.cap) (xl : Next h ctx l tl (k-1) (2*i) n)
    (xr : Next h ctx l tr (k-1) (2*i+1) n) (short : l.length≤261900) :
    let tr₀ := Tr.join b z.cap tl tr
    let st₀ := Advance.joined hist e
    let o := play h (nextM ctx tr₀ k i st₀).run
    ∃ t c, Covers h (visit l) s t c o.1 ∧ Account (n+1) (15+c) st₀ o.2.2 o.2.1 ∧
      Returned z s t stop ∧ Rise st₀ o.2.2 o.2.1 ∧
      Reply t (ticket (prior o.2.2).length o.2.1) o.2.2.clean ∧ Live ctx t z stop tr₀ k i o.2.2 := by
  obtain ⟨u,c,j,r,y⟩ := Fill.run a fr cl xl xr short
  have f := (y.regs _ (by decide)).trans fr
  have ed := y.edit.returned y.regs
  have cache := after_fill y sl sr d
  dsimp only
  rw [Advance.joined,nextM,if_pos lt,Record.bind_plays]
  unfold Fill.result at r y ed cache
  generalize play h (fillM _ _ _ _ _).run = act at r y cache ⊢
  rcases act with ⟨lg,flag,kf⟩
  change Covers h (Fill.fill l) s u (8+c) lg at r
  change Fill.Exit layout ctx s u stop tl tr k i n c e flag kf j at y
  have ok := y.found
  cases lst : kf.q with
  | nil =>
    rw [lst] at ok
    have flagEq : flag=false := ok
    clear ok;subst flag
    have atZero := y.ready.waiting.lists.zero.mpr lst
    subst j
    simp only [lst,Record.play_pure,List.append_nil]
    rw [← lst]
    have rep : Reply u 0 (Advance.joined hist kf).clean := by
      rw [Pull.joined_clean un];exact y.reply
    refine ⟨_,_,unused r y.reply,charge_miss y.bill hist,ed,no_record y.grows hist,rep,?_⟩
    exact .join width sl sr port y.ready.waiting cache y.ready.leftTree y.ready.rightTree
  | cons pk qs =>
    rw [lst] at ok
    have flagEq : flag=true := ok
    clear ok;subst flag
    have pos : j ≠ 0 := fun m => by have := y.ready.waiting.lists.zero.mp m;rw [lst] at this;cases this
    obtain ⟨v,id,x,w,g,rep,out,nxt⟩ :=
      Pull.one_run h port y.ready cache lt un (y.clean rfl) lst f y.reply.id y.grows
    have part := r.seq (hit x y.reply pos y.ready.waiting.lists.lt)
    have ret : Returned z s v stop :=
      ⟨ed.regs.trans w.regs,ed.edit.trans w.edit,w.parent.trans ed.parent,
        fun p l h => (w.lanes _ l h).trans (ed.lanes _ l h)⟩
    simp only [lst,Record.bind_plays,Record.play_pure,List.append_nil]
    refine ⟨v,_,part,?_,ret,g,rep,?_⟩
    · exact charge_hit y.bill hist pk (play h (atPort ctx k i 0 pk.1.val pk.2.val)).2 qs _
    · exact .join width sl sr port nxt.waiting out nxt.leftTree nxt.rightTree

end Lazy

end A156.Sign

end

-- ShrincsGolfCandidate.SignerLazyJoin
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
open Fill (Pool Next Account weight rate used credit failure)
namespace Lazy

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

theorem join_step (a : Pool layout ctx s stop tl tr k i e p)
    (port : Port ctx k i base tree false) (d : CacheAt z s base tree hist e)
    (width : z.length=3*z.cap) (sl : left.length<8192) (sr : right.length<8192)
    (fr : s.getReg .x1=w z.base) (cl : (Advance.joined hist e).clean=true)
    (xl : Next h ctx (program n) tl (k-1) (2*i) n)
    (xr : Next h ctx (program n) tr (k-1) (2*i+1) n) (bound : n≤8) :
    let tr₀ := Tr.join b z.cap tl tr
    let st₀ := Advance.joined hist e
    let o := play h (nextM ctx tr₀ k i st₀).run
    ∃ t c, Covers h (program (n+1)) s t c o.1 ∧ Account (n+1) c st₀ o.2.2 o.2.1 ∧
      Returned z s t stop ∧ Rise st₀ o.2.2 o.2.1 ∧
      Reply t (ticket (prior o.2.2).length o.2.1) o.2.2.clean ∧ Live ctx t z stop tr₀ k i o.2.2 := by
  have hdr := a.waiting.header.toHeader
  have slots : z.slots≠0 := by rw [layout.buckets];positivity
  let u := openNode.next (Batch.test.next s)
  have next : Pool layout ctx u stop tl tr k i e p := a.copy rfl
  have d₀ : CacheAt z (Batch.test.next s) base tree hist e :=
    d.copy (fun _ _ => rfl) (fun _ _ _ => rfl)
  have d₁ : CacheAt z u base tree hist e := d.copy (fun _ _ => rfl) (fun _ _ _ => rfl)
  obtain ⟨_,r₁,_⟩ := Batch.test_run h hdr fr
  obtain ⟨o,r₂,test⟩ := open_run h (s:=Batch.test.next s) fr (a.copy (t:=Batch.test.next s)
    rfl).waiting.header.toHeader d₀
  have keep : Clobber s u 3 30 := r₁.trans r₂
  have size : Advance.oneLeaf.length+2 < 2^18 := by rw [fixed.1];decide
  have small : (Advance.fail.reserve 4).length+2 < 2^18 := by rw [fixed.2.2.2.1];decide
  rw [program]
  by_cases lt : hist.length<z.cap
  · obtain ⟨un,clean⟩ := Advance.clean_join.mp cl
    obtain ⟨t,c,g,bill,y,res,reply,live⟩ := visit_run next port d₁ width sl sr fr clean un lt
      xl xr (short bound).1
    have check := Bool.eq_false_iff.mpr (mt test.mp lt.ne)
    have run := Batch.guard_join h hdr fr slots size (Covers.pre o (Covers.no check small g))
    exact ⟨_,15+c,run.relax (by omega),bill,⟨keep.trans y.regs,
      fun _ l r p q => y.edit _ l r p q,y.parent,fun _ l r => y.lanes _ l r⟩,res,reply,live⟩
  · have check := test.mpr (by have := d.bound;omega)
    obtain ⟨run,r,reply⟩ := Advance.fail_run h u
    have cov := Batch.guard_join h hdr fr slots size (Covers.nop
      (o.seq (Exec.yes check (short bound).2.2 run)))
    dsimp only
    rw [Advance.joined,nextM,if_neg lt,Record.play_pure]
    have live : Live ctx (Advance.fail.next u) z stop (.join b z.cap tl tr) k i
        (Advance.joined hist e) := by
      have w : Live ctx u z stop (.join b z.cap tl tr) k i (Advance.joined hist e) :=
        .join width sl sr port next.waiting d₁ next.leftTree next.rightTree
      exact w.copy (Batch.quiet rfl)
    refine ⟨_,19,cov.relax (by decide),?_,⟨keep.trans (r.wider (by decide) (by decide)),
      fun _ _ _ _ _ => rfl,rfl,fun _ _ _ => rfl⟩,.same _,?_,live⟩
    · simp only [Account,Option.isSome_none,Bool.false_eq_true,if_false,Fill.failure];omega
    · change Reply _ 0 (Advance.joined hist e).clean
      rw [cl];exact reply

end Lazy

end A156.Sign

end

-- ShrincsGolfCandidate.SignerLazyAll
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
open Fill (Pool Next Account weight rate used credit failure)
namespace Lazy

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

theorem leaf_charge (a : Account n 532 st st' pick) : Account (n+1) 539 st st' pick := by
  unfold Account at a ⊢
  cases e : pick.isSome <;>
    simp only [e,Bool.false_eq_true,if_false,if_true,Fill.rate,Fill.failure,credit] at a ⊢ <;> omega

theorem leaf_step (h : Hash) (ctx : Ctx) (m k i n : Nat) (bound : n≤8) :
    Next h ctx (program n) (.tip m) k i n := by
  intro z stop st s a cl fr
  cases n with
  | zero =>
    obtain ⟨t,r,b,j,g,x,v⟩ := Fill.leaf (m:=0) h s a cl fr
    exact ⟨_,_,r,b,j,g,x,v⟩
  | succ n =>
    have hdr := a.limits.2.2.2.2
    have slots : z.slots=0 := by cases a with | tip _ _ _ d => exact d.header.low
    obtain ⟨_,reg,_⟩ := Batch.test_run h hdr fr
    obtain ⟨t,r,b,j,g,x,v⟩ := Fill.leaf (m:=n) h (Batch.test.next s)
      (a.copy (Batch.quiet rfl)) cl fr
    rw [program]
    exact ⟨_,539,Batch.guard_leaf h hdr fr slots (short (n:=n) (by omega)).2.1 r,leaf_charge b,
      ⟨reg.trans j.regs,fun _ l h q y => j.edit _ l h q y,j.parent,
        fun _ l h => j.lanes _ l h⟩,g,x,v⟩

theorem next (h : Hash) (depth : (plan tr).height ≤ n) (bound : n≤8) :
    Next h ctx (program n) tr k i n := by
  induction n generalizing tr k i with
  | zero =>
    cases tr with
    | tip => exact leaf_step _ _ _ _ _ _ bound
    | join => simp only [plan] at depth;omega
  | succ n ih =>
    cases tr with
    | tip => exact leaf_step _ _ _ _ _ _ bound
    | join b m tl tr =>
      simp only [plan] at depth
      intro z stop st s a cl fr
      cases a with
      | join width sl sr port wait cache dl dr =>
        exact join_step ⟨wait,dl,dr⟩ port cache width sl sr fr cl
          (ih (by omega) (by omega)) (ih (by omega) (by omega)) (by omega)

theorem root_fill (h : Hash) (a : Pool layout ctx s stop tl tr k 0 e p)
    (cl : closed e=true) (fr : s.getReg .x1=w z.base)
    (dl : (plan tl).height≤8) (dr : (plan tr).height≤8) :
    let o := Fill.result h ctx b tl tr k 0 (tl.cap+tr.cap) e
    ∃ t c j, Covers h (Fill.fill (program 8)) s t (8+c) o.1 ∧
      Fill.Exit layout ctx s t stop tl tr k 0 8 c e o.2.1 o.2.2 j :=
  Fill.run a fr cl (next h dl (le_refl _)) (next h dr (le_refl _)) (short (le_refl 8)).1

theorem root_valid : Emit.valid (Fill.fill (program 8))=true := by
  apply Fill.fill_ok valid <;> rw [length] <;> decide +kernel

theorem root_batch : Emit.valid (Batch.branch (Batch.all 8))=true := by
  have u : Emit.valid (cycle Batch.done (Batch.all 8++Batch.move))=true := by
    apply Batch.repeat_ok (by rw [Emit.valid_append,Batch.valid,Batch.move_valid.1];rfl)
    rw [List.length_append,Batch.length_all,Batch.move_valid.2]
    decide +kernel
  rw [Batch.branch,Emit.valid_append,u]
  decide +kernel

end Lazy

end A156.Sign

end

