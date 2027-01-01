-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Signer.SetupWrite
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option linter.all false

-- ShrincsGolfCandidate.SignerSetupSingle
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

def single := unpackRow.reserve 29 ++ maskHeader.reserve 14 ++ writeRow.reserve 21 ++ Clear.clear
def done : Cond := ⟨.eq,.x27,.x29,by decide,by decide⟩
def loop := cycle done single

theorem code_ok : Emit.valid loop=true ∧ loop.length≤128 ∧ single.length+6 ≤ 2^18 := by
  decide +kernel

theorem cursor_eq (a : CursorReg s addr tree stop) (ha : addr ≤ 2^24) (hb : stop ≤ 2^24) :
    done.read s=true ↔ addr=stop := by
  change (s.getReg .x27 == s.getReg .x29)=true ↔ _
  rw [a.source,a.limit,beq_iff_eq,w_eq (by omega) (by omega)]

theorem written_reg (r : LoadedRow s z parent a b base tree) (i : Reg) :
    (writeRow.next s).getReg i=s.getReg i := by
  rw [(write_step r).2,written,deposit_reg]
  rfl


theorem write_run (h : Hash) (r : LoadedRow s z parent a b base tree) :
    ∃ t, Exec h (writeRow.reserve 21) s t 21 0 0 ∧ (∀ i, t.getReg i=s.getReg i) ∧
      Local s t z.base z.heads ∧ Written t z.base (contents z parent a b base tree) ∧
      rd t z.links=0 :=
  ⟨_,Pack.exec h (write_step r).1 (by decide) (by decide),written_reg r,write_effect r⟩

theorem single_run (h : Hash) (r : Row s z addr parent a b base delta) (c : CursorReg s addr tree stop)
    (kind : Kind z s a b base dst) :
    ∃ t, Exec h single s t (68+9*z.slots) 0 0 ∧ Clobber s t 3 27 ∧ Local s t z.base z.endAt ∧
      CursorReg t (addr+24) tree stop ∧ Installed z t parent a b dst (delta+tree) := by
  have ex : Exec h (unpackRow.reserve 29) s (unpackRow.next s) 29 0 0 :=
    Pack.exec h (unpack_ok r c) (by decide) (by decide)
  have cl : Clobber s (unpackRow.next s) 3 27 := by
    intro i e;cases i <;> first | exact absurd e (by decide) | rfl

  have a₀ := unpacked r c
  have k₀ : Kind z (unpackRow.next s) a b base dst := by
    rcases kind with x|⟨f,nl,nr,l,h,y⟩
    · exact .inl x
    · exact .inr ⟨f,nl,nr,l,h,y⟩
  obtain ⟨msk,rd,cur,cl'⟩ := mask_run h a₀ k₀ r.small r.one r.two
    (show CursorReg (unpackRow.next s) addr tree stop from ⟨c.source,c.bias,c.limit⟩)
  obtain ⟨u,wr,g,w,hd,idx⟩ := write_run h rd
  obtain ⟨t,j,v,m,done⟩ := Clear.clear_heads (z:=z) h ((g _).trans rd.heads) ((g _).trans rd.slots)
  have hy := z.sorted;have : Heap.values < 2^64 := by decide
  have eq : ∀ p, z.base ≤ p → p < z.heads → A156.Sign.rd t p = A156.Sign.rd u p :=
    fun _ _ _ => m _ (by omega) (by omega)
  have ew : Local s u z.base z.heads := fun i lt bound => w i lt bound
  refine ⟨t,(((ex.pre msk).pre wr).pre j).relax (by omega),cl.trans (cl'.trans ?_),
    (ew.widen (le_refl _) (by omega)).trans (m.widen (by omega) (le_refl _)),
    ⟨(v _ (by decide)).trans ((g _).trans cur.source),
     (v _ (by decide)).trans ((g _).trans cur.bias),
     (v _ (by decide)).trans ((g _).trans cur.limit)⟩,
    ⟨hd.copy ?_,(eq _ (by omega) (by omega)).trans idx,done⟩⟩
  · exact (show Clobber _ u 3 27 from fun i _ => g i).trans (v.wider (by decide) (by decide))
  · intro i hi h₁
    simp only [contents,List.length_cons,List.length_nil] at h₁
    exact eq _ hi (by omega)

end Setup

end A156.Sign

end

-- ShrincsGolfCandidate.SignerSetupEmpty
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

structure Blank (z : Block) (s : MachineState) (parent a b base tree : Nat) : Prop where
  hdr : Layout.Header z s
  one : rd s (z.base+8)=w a
  two : rd s (z.base+16)=w b
  stage : Stage z s base tree 0
  prev : rd s (z.base+88)=w parent
  counts : ∀ l r, Counters z s (Root.empty l r) 0
  mode : rd s (z.base+136)=0
  cat : Catalog z.lazy s [] []
  heads : Heads z s

theorem Installed.blank (u : Installed z s parent a b base tree) :
    Blank z s parent a b base tree := by
  have hx : rh s z.lazy.links=0 := by
    have := z.aligned;have := z.sorted;have : Heap.values < 2^64 := by decide
    apply rh_zero (by change z.links < _;omega)
    change rd s (z.links-z.links%8)=0
    rw [z.aligned.2.2.2.1,Nat.sub_zero,u.idx]
  have sz : (contents z parent a b base tree).length = 18 := rfl
  have w0 := u.hdr.read 0 (by rw [sz];decide)
  have w1 := u.hdr.read 1 (by rw [sz];decide)
  have w2 := u.hdr.read 2 (by rw [sz];decide)
  have w3 := u.hdr.read 3 (by rw [sz];decide)
  have w4 := u.hdr.read 4 (by rw [sz];decide)
  have w5 := u.hdr.read 5 (by rw [sz];decide)
  have w6 := u.hdr.read 6 (by rw [sz];decide)
  have w7 := u.hdr.read 7 (by rw [sz];decide)
  have w8 := u.hdr.read 8 (by rw [sz];decide)
  have w9 := u.hdr.read 9 (by rw [sz];decide)
  have w10 := u.hdr.read 10 (by rw [sz];decide)
  have w11 := u.hdr.read 11 (by rw [sz];decide)
  have w14 := u.hdr.read 14 (by rw [sz];decide)
  have w15 := u.hdr.read 15 (by rw [sz];decide)
  have w16 := u.hdr.read 16 (by rw [sz];decide)
  have w17 := u.hdr.read 17 (by rw [sz];decide)
  simp [contents,List.getD] at w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w14 w15 w16 w17
  exact ⟨⟨w0,w3,w4,w5,w6,w7⟩,w1,w2,⟨w8,w9,w10⟩,w11,
    fun _ _ => ⟨w14,w15,w16⟩,w17,Catalog.start rfl z.lazy_fit hx,u.heads⟩

open A156.P2.Hard (prior)
theorem prior_init (tr : Tr) : prior (St.init tr)=[] := by cases tr <;> rfl

theorem display_init (tr : Tr) : Display (St.init tr) [] :=
  ⟨List.nil_prefix,List.nodup_nil,by simp,fun _ => (prior_init tr).symm⟩

theorem Blank.waiting (x : Blank z s parent left.base right.base base tree)
    (layout : Fork z left right b) (pl : rd s (left.base+88)=w z.base)
    (pr : rd s (right.base+88)=w z.base) (tl tr : Tr) :
    Waiting layout s (Root.empty tl tr) 0 :=
  ⟨⟨x.hdr,x.one,x.two⟩,pl,pr,x.counts tl tr,
    ⟨.inl rfl,x.heads.empty _ _ _,x.heads.empty _ _ _,by
      simp only [Advance.Front,Root.empty,if_true];exact Track.nil⟩,
    display_init tl,display_init tr⟩

theorem Blank.cache (x : Blank z s parent a b base tree) (tl tr : Tr) :
    CacheAt z s base tree [] (Root.empty tl tr) := by
  refine ⟨x.stage,x.cat,?_⟩
  simp only [Root.empty,prior_init]
  exact ⟨by decide,by decide,by simp⟩

end Setup

end A156.Sign

end

-- ShrincsGolfCandidate.SignerSetupChain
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

open A156.P2.Hard (prior)

variable {lo mid hi m' n' : Nat} {ws : List Nat}

/-- A nonempty portion of the descriptor loop, with a continuation if the
    enclosing traversal still has more nodes. -/
structure Chain (h : Hash) (s t : MachineState) (cost : Nat) : Prop where
  finalRun : done.read t=true → Exec h loop s t cost 0 0
  nextRun : ∀ ⦃v : MachineState⦄ ⦃n : Nat⦄, done.read t=false →
    Exec h loop t v n 0 0 → Exec h loop s v (cost+n) 0 0

theorem Chain.one (x : Exec h single s t (68+9*m) 0 0) : Chain h s t (72+9*m) := by
  refine ⟨fun yes => (Exec.last x yes).relax (by omega),?_⟩
  intro v n no rest
  exact (Exec.again code_ok.2.2 x no rest).relax (by omega)

theorem Chain.cat (x : Chain h s t m) (y : Chain h t u n) (more : done.read t=false) :
    Chain h s u (m+n) :=
  ⟨fun endFlag => x.nextRun more (y.finalRun endFlag),
    fun _ _ bad r => (x.nextRun more (y.nextRun bad r)).relax (by omega)⟩

structure Walk (h : Hash) (s t : MachineState) (addr tree stop lo hi cost : Nat) : Prop where
  chain : Chain h s t cost
  regs : Clobber s t 3 27
  edit : Local s t lo hi
  cursor : CursorReg t addr tree stop

theorem Walk.cat (x : Walk h s t addr tree stop lo mid m)
    (y : Walk h t u dst tree stop mid hi n)
    (more : addr < stop) (endPt : stop ≤ 2^24)
    (l : lo ≤ mid) (r : mid ≤ hi) : Walk h s u dst tree stop lo hi (m+n) :=
  ⟨x.chain.cat y.chain (Bool.eq_false_iff.mpr (mt (cursor_eq x.cursor (by omega) endPt).mp more.ne)),
    x.regs.trans y.regs,(x.edit.widen (le_refl _) r).trans (y.edit.widen l (le_refl _)),y.cursor⟩

theorem Walk.table (x : Walk h s t addr tree stop lo hi m) (lim : hi ≤ Heap.values)
    (a : Table s src ns) : Table t src ns := by
  have : Heap.values ≤ toHash+64 := by decide
  exact a.copy (fun i l u => x.edit _ (by omega) (by omega))

theorem Walk.before (x : Walk h s t addr tree stop lo hi m) (u : p ≤ lo)
    (bound : lo ≤ Heap.values) : Archive.Same s t q p := by
  have : Heap.values < 2^64 := by decide
  exact fun i _ l => x.edit _ (by omega) (by omega)

theorem Walk.quiet (x : Walk h s t addr tree stop lo hi m)
    (start : Heap.start ≤ lo) (lim : lo ≤ Heap.values) : Quiet z s t lo :=
  ⟨fun _ l => x.before start lim _ (Nat.zero_le _) l,fun _ l u _ => x.before (le_refl _) lim _ l u⟩

theorem Walk.change (x : Walk h s t addr tree stop lo hi m)
    (e : addr=dst) (f : hi=p) (g : m=n) : Walk h s t dst tree stop lo p n := by
  subst dst p n;exact x

theorem step_run (h : Hash) (r : Row s z addr parent a b base delta) (c : CursorReg s addr tree stop)
    (kind : Kind z s a b base dst) :
    ∃ t, Walk h s t (addr+24) tree stop z.base z.endAt (72+9*z.slots) ∧
      Installed z t parent a b dst (delta+tree) := by
  obtain ⟨t,ex,reg,mem,cur,installed⟩ := single_run h r c kind
  exact ⟨_,⟨Chain.one ex,reg,mem,cur⟩,installed⟩

end Setup

end A156.Sign

end

-- ShrincsGolfCandidate.SignerSetupGrid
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

open A156.P2.Hard (prior)

variable {lo mid hi m' n' : Nat} {ws : List Nat}

open Heap (Fit RootFit size rootSize span rootOwn)

/-- Fields that depend on the layer or the owner-tree height. -/
structure Format where
  header : Nat → Nat → Nat
  adjust : Nat → Nat → Nat
  fst : Nat → Nat → Nat
  snd : Nat → Nat → Nat
  fields : ∀ k i, header k i < 2^36 ∧ header k i % 256 = 0 ∧ adjust k i < 2^56 ∧ adjust k i % 2^48 = 0

structure Cell (s : MachineState) (a : Nat) (v : Node) : Prop where
  words : Words s a v
  top : rd s (a+16) = w (v.toNat/2^128)
  before : a+24 ≤ Heap.start

theorem Cell.copy (d : Cell s a nl) (eq : Archive.Same s t 0 Heap.start) : Cell t a nl :=
  ⟨d.words.copy (fun _ _ _ => eq _ (Nat.zero_le _) (by have := d.before;omega)),
    (eq _ (Nat.zero_le _) (by have := d.before;omega)).trans d.top,d.before⟩

inductive Ready (fmt : Format) (ctx : Ctx) (tree : Nat) (s : MachineState) : Tr → Nat → Nat → Prop
  | tip {k i n : Nat} (le : n≤128)
      (port : Port ctx k i (fmt.header k i) (fmt.adjust k i+tree) true)
      (l : Cell s (fmt.fst k i) (ctx.lv k i).1)
      (r : Cell s (fmt.snd k i) (ctx.lv k i).2) : Ready fmt ctx tree s (.tip n) k i
  | join {tl tr : Tr} {k i b n : Nat}
      (port : Port ctx k i (fmt.header k i) (fmt.adjust k i+tree) false)
      (l : Ready fmt ctx tree s tl (k-1) (2*i))
      (r : Ready fmt ctx tree s tr (k-1) (2*i+1)) : Ready fmt ctx tree s (.join b n tl tr) k i

variable {fmt : Format}

theorem Ready.copy (d : Ready fmt ctx tree s tr k i) (m : Archive.Same s t 0 Heap.start) :
    Ready fmt ctx tree t tr k i := by
  induction d with
  | tip a b l r => exact .tip a b (l.copy m) (r.copy m)
  | join p _ _ l r => exact .join p l r

def records (fmt : Format) : (tr : Tr) → {a : Nat} → Fit a tr → Nat → Nat → Nat → List Nat
  | .tip _,_,f,parent,k,i => entry f.node parent (fmt.fst k i) (fmt.snd k i)
      (fmt.header k i) (fmt.adjust k i)
  | .join _ _ tl tr,_,f,parent,k,i =>
    entry f.node parent f.children.1.node.base f.children.2.1.node.base (fmt.header k i)
      (fmt.adjust k i) ++
    (records fmt tl f.children.1 f.node.base (k-1) (2*i) ++
      records fmt tr f.children.2.1 f.node.base (k-1) (2*i+1))

def rootRecords (fmt : Format) : (tr : Tr) → RootFit tr → Nat → List Nat
  | .tip _,_,_ => []
  | .join _ _ tl tr,f,k =>
    entry f.node f.node.base f.children.1.node.base f.children.2.1.node.base (fmt.header k 0)
      (fmt.adjust k 0) ++
    (records fmt tl f.children.1 f.node.base (k-1) 0 ++
     records fmt tr f.children.2.1 f.node.base (k-1) 1)

theorem entry_size (z : Block) (parent a b base delta : Nat) :
    (entry z parent a b base delta).length=3 := rfl

theorem records_size (fmt : Format) (tr : Tr) (f : Fit a tr) (parent k i : Nat) :
    (records fmt tr f parent k i).length = 3*(plan tr).nodes := by
  induction tr generalizing a parent k i with
  | tip => rw [records,entry_size];rfl
  | join b n l r ih ir =>
    rw [records,List.length_append,List.length_append,entry_size,ih,ir]
    simp only [plan];omega

theorem records_pos (fmt : Format) (tr : Tr) (f : Fit a tr) (parent k i : Nat) :
    0 < (records fmt tr f parent k i).length := by
  rw [records_size];cases tr <;> simp only [plan] <;> omega

def price (p : Space) := 72*p.nodes+9*p.buckets

end Setup

end A156.Sign

end

-- ShrincsGolfCandidate.SignerSetupBuild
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

open A156.P2.Hard (prior)

variable {lo mid hi m' n' : Nat} {ws : List Nat}

open Heap (Fit RootFit size rootSize span rootOwn)

variable {fmt : Format} {pre out out' : MachineState → Prop} {s₀ : MachineState}

def Build (h : Hash) (tree : Nat) (s₀ : MachineState) (lo hi : Nat)
    (ns : List Nat) (cost : Nat) (out : MachineState → Prop) :=
  ∀ ⦃s addr stop⦄, Archive.Same s₀ s 0 Heap.start → CursorReg s addr tree stop →
    Table s addr ns → addr+8*ns.length ≤ stop → stop ≤ 2^24 →
    ∃ t, Walk h s t (addr+8*ns.length) tree stop lo hi cost ∧ out t

theorem Build.map (d : Build h tree s₀ lo hi ns m out)
    (f : ∀ t, out t → out' t) : Build h tree s₀ lo hi ns m out' := by
  intro s addr stop a c t l bound
  obtain ⟨u,w,v⟩ := d a c t l bound
  exact ⟨u,w,f u v⟩

theorem Build.weave (d : Build h tree s₀ lo mid ns m out)
    (e : Build h tree s₀ mid hi ms n out') (left : Heap.start ≤ lo) (i : lo ≤ mid)
    (j : mid ≤ hi) (lim : hi ≤ Heap.values) (pos : 0 < ms.length)
    (keep : ∀ ⦃s t⦄, out s → Archive.Same s t 0 mid → out t) :
    Build h tree s₀ lo hi (ns++ms) (m+n) (fun x => out x ∧ out' x) := by
  intro s addr stop a c t l bound
  rw [List.length_append] at l
  obtain ⟨u,w,v⟩ := d a c t.take (by omega) bound
  have ext : Archive.Same s₀ u 0 Heap.start := fun k lk hk =>
    (w.before left (by omega) k lk hk).trans (a k lk hk)
  obtain ⟨f,r,q⟩ := e ext w.cursor (w.table (by omega) t.skip) (by omega) bound
  have g := w.cat r (by omega) bound i j
  refine ⟨_,g.change ?_ rfl rfl,keep v (r.before (le_refl _) (by omega)),q⟩
  rw [List.length_append];omega

theorem Build.resize (d : Build h tree s₀ lo hi ns m out)
    (i : lo=x) (j : hi=y) (c : m=n) : Build h tree s₀ x y ns n out := by
  subst x y n;exact d

def Initial (ctx : Ctx) (z : Block) (hi : Nat) (tr : Tr) (parent k i : Nat)
    (s : MachineState) :=
  Live ctx s z hi tr k i (St.init tr) ∧ rd s (z.base+88)=w parent

theorem initial_keep (a : Initial ctx z hi tr parent k i s) (eq : Archive.Same s t 0 hi) :
    Initial ctx z hi tr parent k i t := by
  have := z.sorted;have := z.begin;have := a.1.limits.1
  exact ⟨a.1.copy ⟨fun p l => eq p (Nat.zero_le _) (by omega),
    fun p _ l _ => eq p (Nat.zero_le _) l⟩,(eq _ (Nat.zero_le _) (by omega)).trans a.2⟩

def Creates (h : Hash) (fmt : Format) (ctx : Ctx) (tree : Nat)
    (tr : Tr) (f : Fit a tr) :=
  ∀ ⦃k i parent s₀⦄, parent<2^24 → Ready fmt ctx tree s₀ tr k i →
    Build h tree s₀ a (a+size tr) (records fmt tr f parent k i) (price (plan tr))
      (Initial ctx f.node (a+size tr) tr parent k i)

end Setup

end A156.Sign

end

-- ShrincsGolfCandidate.SignerSetupLeaf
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

open A156.P2.Hard (prior)

variable {lo mid hi m' n' : Nat} {ws : List Nat}

open Heap (Fit RootFit size rootSize span rootOwn)

variable {fmt : Format} {pre out out' : MachineState → Prop} {s₀ : MachineState}

theorem leaf_build (h : Hash) (f : Fit a (.tip n)) :
    Creates h fmt ctx tree (.tip n) f := by
  intro k i parent s₀ par ready s addr stop eq c table lim endPt
  cases ready.copy eq with
  | tip small port l r =>
    have : Heap.start ≤ 2^24 := by decide
    rw [records] at table lim ⊢
    have row : Row s f.node addr parent (fmt.fst k i) (fmt.snd k i)
        (fmt.header k i) (fmt.adjust k i) :=
      ⟨table,fmt.fields k i,par,by change 0 ≤ _;omega,
        ⟨l.words.aligned,l.before.trans this⟩,r.words.aligned,r.before.trans this⟩
    obtain ⟨t,w,d⟩ := step_run h row c (.inr ⟨rfl,_,_,l.top,r.top,rfl⟩)
    have y := d.blank
    have same := w.before f.node.begin (show f.node.base ≤ Heap.values from
      le_trans (Nat.le_add_right a _) f.limit) (q:=0)
    have u := l.copy same
    have v := r.copy same
    have lamp : Tip.Leaf f.node t (fmt.header k i) (fmt.adjust k i+tree) (fmt.fst k i) (fmt.snd k i)
        (ctx.lv k i).1 (ctx.lv k i).2 :=
      ⟨y.hdr,y.one,y.two,y.stage.head,y.stage.index,⟨u.words,v.words,
        by have := u.before;omega,by have := v.before;omega⟩,rfl,rfl,small⟩
    have fin : f.node.endAt=a+size (.tip n) := by
      rw [f.node_end,Heap.size_tip];rfl
    exact ⟨_,w.change rfl fin rfl,.tip fin.le f.limit port ⟨lamp,y.stage.seen,y.cat⟩,y.prev⟩

theorem head_build (h : Hash) (s₀ : MachineState) (tree : Nat) (layout : Fork z left right b)
    (par : parent<2^24) (base delta : Nat)
    (ok : base < 2^36 ∧ base % 256 = 0 ∧ delta < 2^56 ∧ delta % 2^48 = 0) :
    Build h tree s₀ z.base z.endAt (entry z parent left.base right.base base delta)
      (72+9*z.slots) (fun t => Installed z t parent left.base right.base base (delta+tree)) := by
  intro s addr stop m c table lim endPt
  have one (x : Block) : x.base%8=0 ∧ x.base+24≤2^24 := by
    have := x.sorted;have := x.native_end
    exact ⟨x.alignment,by omega⟩
  have small : z.slots ≤ 2^19 := by
    rw [layout.buckets]
    exact Nat.pow_le_pow_right (by decide) layout.width
  have ne : z.slots ≠ 0 := by rw [layout.buckets];exact Nat.ne_of_gt (Nat.pow_pos (by decide))
  exact step_run h ⟨table,ok,par,small,one left,one right⟩ c (.inl ⟨ne,rfl⟩)

end Setup

end A156.Sign

end

-- ShrincsGolfCandidate.SignerSetupFork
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

open A156.P2.Hard (prior)

variable {lo mid hi m' n' : Nat} {ws : List Nat}

open Heap (Fit RootFit size rootSize span rootOwn)

variable {fmt : Format} {pre out out' : MachineState → Prop} {s₀ : MachineState}

def Prepared (z left right : Block) (layout : Fork z left right b) (ctx : Ctx)
    (hi parent k i base tree : Nat) (tl tr : Tr) (t : MachineState) :=
  Blank z t parent left.base right.base base tree ∧
  Pool layout ctx t hi tl tr k i (Root.empty tl tr) 0

theorem fork_build (h : Hash) (fl : Fit lo tl) (fr : Fit (lo+size tl) tr)
    (la : Fork z fl.node fr.node b) (init : z.endAt=lo)
    (il : Creates h fmt ctx tree tl fl) (ir : Creates h fmt ctx tree tr fr)
    (pr : parent < 2^24) (l : Ready fmt ctx tree s₀ tl (k-1) (2*i))
    (r : Ready fmt ctx tree s₀ tr (k-1) (2*i+1)) :
    Build h tree s₀ z.base (lo+size tl+size tr)
      (entry z parent fl.node.base fr.node.base (fmt.header k i) (fmt.adjust k i) ++
        (records fmt tl fl z.base (k-1) (2*i) ++
         records fmt tr fr z.base (k-1) (2*i+1)))
      (72+9*z.slots+(price (plan tl)+price (plan tr)))
      (Prepared z fl.node fr.node la ctx (lo+size tl+size tr) parent k i (fmt.header k i)
        (fmt.adjust k i+tree) tl tr) := by
  have z₁ := z.sorted;have z₂ := z.native_end
  have sz : z.base < 2^24 := by omega
  have a := il sz l
  have d := ir sz r
  have c := a.weave d fl.lower (by omega) (by omega) fr.limit (records_pos ..)
    (fun _ _ e m => initial_keep e m)
  have hd := (head_build h s₀ tree la pr (fmt.header k i) (fmt.adjust k i) (fmt.fields k i)).resize rfl init rfl
  have both := hd.weave c z.begin (by omega) (by omega) fr.limit
    (by rw [List.length_append];exact Nat.add_pos_left (records_pos ..) _)
    (fun _ _ x m => x.copy (fun j _ hi => m j (Nat.zero_le _) (by omega)))
  apply both.map
  rintro t ⟨head,⟨lc,lp⟩,rc,rp⟩
  exact ⟨head.blank,head.blank.waiting la lp rp tl tr,lc,rc⟩

theorem creates (h : Hash) (tr : Tr) (f : Fit a tr) : Creates h fmt ctx tree tr f := by
  induction tr generalizing a with
  | tip => exact leaf_build h f
  | join b n tl tr il ir =>
    intro k i parent s₀ pr inputs
    cases inputs with
    | join port l r =>
      have d := fork_build h f.children.1 f.children.2.1 f.fork f.node_end
        (il _) (ir _) pr l r (k:=k) (i:=i)
      have len : a+span n (3*n) (2^b)+size tl+size tr=a+size (.join b n tl tr) := by
        rw [Heap.size_join];omega
      have priceEq : 72+9*f.node.slots+(price (plan tl)+price (plan tr)) =
          price (plan (.join b n tl tr)) := by
        rw [f.fork.buckets];simp only [price,plan];omega
      rw [records]
      apply (d.resize rfl len priceEq).map
      rintro t ⟨blank,pool⟩
      rw [len] at pool
      exact ⟨.join rfl f.pair_limits.1 f.pair_limits.2 port pool.waiting
        (blank.cache tl tr) pool.leftTree pool.rightTree,blank.prev⟩

theorem root_build (h : Hash) (f : RootFit (.join b n tl tr))
    (ready : Ready fmt ctx tree s₀ (.join b n tl tr) k 0) :
    Build h tree s₀ Heap.start (Heap.start+rootSize (.join b n tl tr))
      (rootRecords fmt _ f k) (price (rootPlan (.join b n tl tr)))
      (Prepared f.node f.children.1.node f.children.2.1.node f.fork ctx
        (Heap.start+rootSize (.join b n tl tr)) f.node.base k 0 (fmt.header k 0)
        (fmt.adjust k 0+tree) tl tr) := by
  cases ready with
  | join port l r =>
    have d := fork_build h f.children.1 f.children.2.1 f.fork f.node_end
      (creates h _ _) (creates h _ _) (parent:=f.node.base) (by change Heap.start < _;decide)
      (k:=k) (i:=0) l r
    have len : Heap.start+rootOwn b+size tl+size tr=Heap.start+rootSize (.join b n tl tr) := by
      rw [Heap.size_root];omega
    have priceEq : 72+9*f.node.slots+(price (plan tl)+price (plan tr)) =
        price (rootPlan (.join b n tl tr)) := by
      rw [f.fork.buckets];simp only [price,rootPlan];omega
    rw [len,priceEq] at d
    rw [rootRecords]
    exact d

theorem root_run (h : Hash) (f : RootFit (.join b n tl tr))
    (ready : Ready fmt ctx tree s (.join b n tl tr) k 0)
    (tab : Table s addr (rootRecords fmt _ f k))
    (c : CursorReg s addr tree (addr+8*(rootRecords fmt _ f k).length)) :
    ∃ t, Exec h loop s t (price (rootPlan (.join b n tl tr))) 0 0 ∧ Clobber s t 3 27 ∧
      Local s t Heap.start Heap.values ∧
      Prepared f.node f.children.1.node f.children.2.1.node f.fork ctx
        (Heap.start+rootSize (.join b n tl tr)) f.node.base k 0 (fmt.header k 0)
        (fmt.adjust k 0+tree) tl tr t := by
  obtain ⟨t,w,ok⟩ := root_build h f ready (fun _ _ _ => rfl) c tab (le_refl _) tab.high
  exact ⟨_,w.chain.finalRun ((cursor_eq w.cursor tab.high tab.high).mpr rfl),w.regs,
    w.edit.widen (le_refl _) f.limit,ok⟩

end Setup

end A156.Sign

end

-- ShrincsGolfCandidate.SignerSetupLayer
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

open A156.P2.Hard (prior)

variable {lo mid hi m' n' : Nat} {ws : List Nat}

open Heap (Fit RootFit size rootSize span rootOwn)

variable {fmt : Format} {pre out out' : MachineState → Prop} {s₀ : MachineState}

open A156.Sampling
variable {level : Layer} {rows : List Node} {tops : List Pair} {pos height : Nat} {v : Variant}

/-- The top leaves survive across attempts. Later layers and the owner search
    reuse the second 32 KiB region. -/
def rowBase (l : Nat) := if l=3 then 208*4096 else 224*4096
def slot (l j : Nat) := rowBase l+32*j
def layer (l : Nat) : Format where
  header k i := hdr 0 3 l i (k-1) 0 0
  adjust _ _ := 0
  fst k i := slot l (atLeaf l (k-1) (2*i))
  snd k i := slot l (atLeaf l (k-1) (2*i+1))
  fields := by
    intro k i
    simp only [hdr]
    omega

def Leaves (l : Nat) (s : MachineState) (rows : List Node) :=
  ∀ j, j < N l → Cell s (slot l j) (rows.getD j 0)

def checked (l : Nat) : Tr → Nat → Nat → Bool
 | .tip n,k,i => decide (n≤128 ∧ atLeaf l (k-1) (2*i)<N l ∧ atLeaf l (k-1) (2*i+1)<N l)
 | .join _ _ tl tr,k,i => checked l tl (k-1) (2*i) && checked l tr (k-1) (2*i+1)

theorem layer_ok (l : Layer) : checked l.val (htShape l.val) (ht l.val) 0=true := by
  revert l;decide +kernel

theorem layer_ready (l tree : Nat) (leaf : Leaves l s rows) (ok : checked l tr k i=true) :
    Ready (layer l) (treeCtx l tree rows) tree s tr k i := by
  induction tr generalizing k i with
  | tip n =>
    simp only [checked,decide_eq_true_eq] at ok
    apply Ready.tip ok.1 _ (leaf _ ok.2.1) (leaf _ ok.2.2)
    simpa only [layer,Nat.zero_add] using Compress.layer_port l tree rows k i true
  | join b n tl tr il ir =>
    rw [checked,Bool.and_eq_true] at ok
    apply Ready.join _ (il ok.1) (ir ok.2)
    simpa only [layer,Nat.zero_add] using Compress.layer_port l tree rows k i false

def ownersFmt : Format where
  header k i := if k=0 then hdr 0 9 0 i 0 0 0 else hdr 0 10 (k-1) i 0 0 0
  adjust k i := if k=0 then i%2^8*2^48 else 0
  fst _ i := slot 4 (2*i)
  snd _ i := slot 4 (2*i+1)
  fields := by
    intro k i
    simp only [hdr]
    split_ifs <;> omega

def Ends (height : Nat) (s : MachineState) (tops : List Pair) :=
  ∀ j, j < 2^height → Cell s (slot 4 (2*j)) (tops.getD j (0,0)).1 ∧
    Cell s (slot 4 (2*j+1)) (tops.getD j (0,0)).2

def ownerCheck (height : Nat) : Tr → Nat → Nat → Bool
 | .tip n,k,i => decide (n≤128 ∧ k=0 ∧ i<2^height ∧ i<256)
 | .join _ _ tl tr,k,i => decide (k≠0) && ownerCheck height tl (k-1) (2*i) &&
      ownerCheck height tr (k-1) (2*i+1)

def Allowed (height : Nat) := height=4 ∨ height=5 ∨ height=6

theorem owner_ok (a : Allowed height) : ownerCheck height (ownerShape height) height 0=true := by
  rcases a with rfl|rfl|rfl <;> decide +kernel

theorem owner_ready (pos : Nat) (leaf : Ends height s tops) (ok : ownerCheck height tr k i=true) :
    Ready ownersFmt (ownerCtx pos tops) (bg pos 0 0) s tr k i := by
  induction tr generalizing k i with
  | tip n =>
    simp only [ownerCheck,decide_eq_true_eq] at ok
    rcases ok with ⟨small,rfl,lt,short⟩
    apply Ready.tip small _ (leaf i lt).1 (leaf i lt).2
    have e : ownersFmt.adjust 0 i + bg pos 0 0 = bg pos 0 i := by
      simp only [ownersFmt,if_true,bg];omega
    rw [e];exact Compress.owner_tip pos tops i
  | join b n tl tr il ir =>
    simp only [ownerCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
    apply Ready.join _ (il ok.1.2) (ir ok.2)
    simpa only [ownersFmt,if_neg ok.1.1,Nat.zero_add] using Compress.owner_join pos tops k i ok.1.1

end Setup

end A156.Sign

end

-- ShrincsGolfCandidate.SignerSetupPrice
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

open A156.P2.Hard (prior)

variable {lo mid hi m' n' : Nat} {ws : List Nat}

open Heap (Fit RootFit size rootSize span rootOwn)

variable {fmt : Format} {pre out out' : MachineState → Prop} {s₀ : MachineState}

open A156.Sampling
variable {level : Layer} {rows : List Node} {tops : List Pair} {pos height : Nat} {v : Variant}

def format : Variant → Format
  | .layer0 => layer 0 | .layer1 => layer 1 | .layer2 => layer 2 | .top => layer 3
  | _ => ownersFmt

def depth : Variant → Nat
  | .owner4 => 4 | .owner5 => 5 | .owner6 => 6
  | .layer0 => ht 0 | .layer1 => ht 1 | .layer2 => ht 2 | .top => ht 3

def quotaAt : Variant → Nat
  | .layer0 => limit 1 | .layer1 => limit 2 | .layer2 => limit 3 | .top => 1
  | _ => limit 0

theorem data_shape (v : Variant) :
    ∃ b tl tr, v.tree=.join b (quotaAt v) tl tr := by
  cases v <;> exact ⟨_,_,_,rfl⟩

def pages (v : Variant) := rootRecords (format v) _ (Heap.roots v) (depth v)

theorem size_of_record {tr tr' : Tr} (f : RootFit tr)
    (head : tr=.join b n tl tr') (fmt : Format) (k : Nat) :
    (rootRecords fmt tr f k).length=3*(rootPlan tr).nodes := by
  subst tr
  rw [rootRecords,List.length_append,List.length_append,entry_size,records_size,records_size]
  simp only [rootPlan];omega

theorem pages_len (v : Variant) : (pages v).length=3*v.book.nodes := by
  obtain ⟨b,tl,tr,eq⟩ := data_shape v
  rw [pages,size_of_record _ eq,(Variant.certified v).1]

def startup : Tr → Nat
 | .tip _ => 0
 | .join b _ tl tr => 840*Root.available tl tr +
    (42+Threaded.tariff tl+Threaded.tariff tr+(48+9*(2^b)+70*tr.cap+42*tl.cap)+
      10*tl.cap+Fill.failure 8+64)

theorem used_init (tr : Tr) : Fill.used (St.init tr)=0 := by
  induction tr <;> simp [Fill.used,St.init, *]

theorem start_eq (f : RootFit (.join b n tl tr)) :
    Root.due f.node f.children.1.node f.children.2.1.node tl tr (Root.empty tl tr)=
      startup (.join b n tl tr) := by
  simp only [Root.due,Fill.rate,Fill.weight,Root.empty,used_init,Nat.add_zero,Nat.sub_zero]
  rfl

theorem price_ok (v : Variant) :
    price v.book + startup v.tree + 20000000 ≤ v.book.allocation := by
  cases v <;> decide +kernel

end Setup

end A156.Sign

end

-- ShrincsGolfCandidate.SignerSetupRun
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

open A156.P2.Hard (prior)

variable {lo mid hi m' n' : Nat} {ws : List Nat}

open Heap (Fit RootFit size rootSize span rootOwn)

variable {fmt : Format} {pre out out' : MachineState → Prop} {s₀ : MachineState}

open A156.Sampling
variable {level : Layer} {rows : List Node} {tops : List Pair} {pos height : Nat} {v : Variant}

variable {cur : Cursor} {used fuel gas : Nat} {pk : Pick}

def Found (s : MachineState) (pk : Pick) :=
  ∃ z left right stop, stop≤Heap.values ∧ Present z left right s stop pk

theorem Found.yes (d : Found s pk) : Archive.last.read s=false := by
  obtain ⟨_,_,_,_,_,a⟩ := d
  exact a.yes

def Running (s : MachineState) (cur : Cursor) (fuel gas : Nat) :=
  ∃ (z left right : Block) (b : Nat) (layout : Fork z left right b) (ctx : Ctx)
    (stop : Nat) (tl tr : Tr) (k n : Nat),
    z.base=Heap.start ∧ stop≤Heap.values ∧ (plan tl).height≤8 ∧ (plan tr).height≤8 ∧
      Root.State layout ctx stop tl tr k n s cur fuel gas

theorem Running.copy (d : Running s cur fuel gas) (x : Archive.Same s t 0 Heap.pairs) :
    Running t cur fuel gas := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,f,l,dl,dr,y⟩ := d
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,f,l,dl,dr,y.copy x⟩

structure Kept (s t : MachineState) : Prop where
  frame : t.getReg .x1=w Heap.start
  keep : t.getReg .x2=s.getReg .x2
  edit : Effect s t Heap.start Heap.values

theorem kept (d : Root.Frame z s t stop) (eq : z.base=Heap.start) (lim : stop≤Heap.values) :
    Kept s t := ⟨by rw [d.frame,eq],d.keep,d.mem.widen (by omega) lim⟩

def Next (s : MachineState) (fuel gas : Nat) : Option (Cursor × Pick) → Prop
 | none => Archive.last.read s=true ∧ gas=0
 | some (cur,p) => Found s p ∧ Running s cur fuel gas

theorem next_run (h : Hash) (a : Running s cur (fuel+1) gas) (fr : s.getReg .x1=w Heap.start) :
    let o := play h (advance cur).run
    ∃ t c g, Covers h Root.advanceCode s t c o.1 ∧ Kept s t ∧
      c+g ≤ 39+gas ∧ Next t fuel g o.2 := by
  obtain ⟨z,left,right,b,layout,ctx,stop,tl,tr,k,n,f,l,dl,dr,y⟩ := a
  obtain ⟨t,c,g,ex,m,u,out⟩ := Root.advance_run h y (by rw [f];exact fr) dl dr f
  refine ⟨_,_,_,ex,kept m f l,u,?_⟩
  generalize (play h (advance cur).run).2=v at out ⊢
  rcases v with _|⟨c,p⟩
  · exact out
  · exact ⟨⟨_,_,_,_,l,out.1⟩,_,_,_,_,_,_,_,_,_,_,_,f,l,dl,dr,out.2⟩

theorem init_run (h : Hash) (f : RootFit (.join b n tl tr))
    (ready : Ready fmt ctx tree s (.join b n tl tr) k 0)
    (tab : Table s addr (rootRecords fmt _ f k))
    (c : CursorReg s addr tree (addr+8*(rootRecords fmt _ f k).length)) :
    ∃ t, Exec h loop s t (price (rootPlan (.join b n tl tr))) 0 0 ∧
      Clobber s t 3 27 ∧ Local s t Heap.start Heap.values ∧
      Running t (startCursor ctx k (.join b n tl tr)) n (startup (.join b n tl tr)) := by
  obtain ⟨t,e,u,m,d,p⟩ := root_run h f ready tab c
  rw [← start_eq f]
  exact ⟨_,e,u,m,_,_,_,_,f.fork,_,_,_,_,_,_,rfl,f.limit,f.children.1.height,
    f.children.2.1.height,Root.State.lazy (j:=0) p (Root.empty_closed tl tr)
    d.mode rfl (Nat.zero_add _)⟩

end Setup

end A156.Sign

end

-- ShrincsGolfCandidate.SignerSetupAll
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

open A156.P2.Hard (prior)

variable {lo mid hi m' n' : Nat} {ws : List Nat}

open Heap (Fit RootFit size rootSize span rootOwn)

variable {fmt : Format} {pre out out' : MachineState → Prop} {s₀ : MachineState}

open A156.Sampling
variable {level : Layer} {rows : List Node} {tops : List Pair} {pos height : Nat} {v : Variant}

variable {cur : Cursor} {used fuel gas : Nat} {pk : Pick}

structure Input (v : Variant) (s : MachineState) (addr tree : Nat) : Prop where
  frame : s.getReg .x1=w Heap.start
  table : Table s addr (pages v)
  cursor : CursorReg s addr tree (addr+24*v.book.nodes)

theorem start_run (h : Hash) (d : Input v s addr tree)
    (ready : Ready (format v) ctx tree s v.tree (depth v) 0) :
    let cur := startCursor ctx (depth v) v.tree
    ∃ t, Exec h loop s t (price v.book) 0 0 ∧ Kept s t ∧
      Running t cur (quotaAt v) (startup v.tree) := by
  have eq := v.certified
  obtain ⟨b,tl,tr,shape⟩ := data_shape v
  have pos := d.cursor
  rw [show 24*v.book.nodes=8*(pages v).length by rw [pages_len];omega] at pos
  have table := d.table
  unfold pages at table pos
  rw [← eq.1]
  generalize ht : v.tree=tr₀ at shape ready ⊢
  have hw : ∃ f : RootFit tr₀, Table s addr (rootRecords (format v) _ f (depth v)) ∧
      CursorReg s addr tree (addr+8*(rootRecords (format v) _ f (depth v)).length) := by
    subst tr₀;exact ⟨_,table,pos⟩
  cases shape
  obtain ⟨f,tab,reg⟩ := hw
  obtain ⟨t,ex,r,m,y⟩ := init_run h f ready tab reg
  exact ⟨_,ex,⟨(r _ (by decide)).trans d.frame,r _ (by decide),Effect.localMem m⟩,y⟩

def firstSearch := loop ++ Root.searchCode

def Selected (s : MachineState) : Option Pick → Prop
 | none => Archive.last.read s=true
 | some p => Found s p

theorem launch (h : Hash) (f : RootFit (.join b n tl tr))
    (ready : Ready fmt ctx tree s (.join b n tl tr) k 0)
    (tab : Table s addr (rootRecords fmt _ f k))
    (c : CursorReg s addr tree (addr+8*(rootRecords fmt _ f k).length))
    (frame : s.getReg .x1=w Heap.start) :
    let o := play h (searchM ctx (.join b n tl tr) k).run
    ∃ t c, Covers h firstSearch s t c o.1 ∧ Kept s t ∧
      c ≤ price (rootPlan (.join b n tl tr))+32+startup (.join b n tl tr) ∧ Selected t o.2 := by
  obtain ⟨u,e,r,m,d,p⟩ := root_run h f ready tab c
  obtain ⟨t,c,x,g,w,v⟩ := Root.search_run h n p ((r _ (by decide)).trans frame)
    f.children.1.height f.children.2.1.height rfl
  rw [start_eq f] at w
  have mem := kept g rfl f.limit
  refine ⟨_,_,Covers.pre e x,⟨mem.frame,mem.keep.trans (r _ (by decide)),
    (Effect.localMem m).trans mem.edit⟩,by omega,?_⟩
  generalize (play h (searchM ctx (.join b n tl tr) k).run).2=q at v ⊢
  cases q with
  | none => exact v
  | some pk => exact ⟨_,_,_,_,f.limit,v⟩

theorem search_run (h : Hash) (d : Input v s addr tree)
    (ready : Ready (format v) ctx tree s v.tree (depth v) 0) :
    let o := play h (searchM ctx v.tree (depth v)).run
    ∃ t c, Covers h firstSearch s t c o.1 ∧ Kept s t ∧
      c + 19999968 ≤ v.book.allocation ∧ Selected t o.2 := by
  obtain ⟨b,tl,tr,shape⟩ := data_shape v
  have bill : price (rootPlan v.tree) + startup v.tree + 20000000 ≤ v.book.allocation := by
    rw [(v.certified).1];exact price_ok v
  have pos := d.cursor
  rw [show 24*v.book.nodes=8*(pages v).length by rw [pages_len];omega] at pos
  have table := d.table
  unfold pages at table pos
  generalize ht : v.tree=tr₀ at bill shape ready ⊢
  have hw : ∃ f : RootFit tr₀, Table s addr (rootRecords (format v) _ f (depth v)) ∧
      CursorReg s addr tree (addr+8*(rootRecords (format v) _ f (depth v)).length) := by
    subst tr₀;exact ⟨_,table,pos⟩
  cases shape
  obtain ⟨f,tab,reg⟩ := hw
  obtain ⟨t,c,ex,r,m,y⟩ := launch h f ready tab reg d.frame
  exact ⟨_,_,ex,r,by omega,y⟩

set_option maxHeartbeats 130000 in
theorem top_run (h : Hash) (d : Input .top s addr 0) (leaf : Leaves 3 s rows) :
    let o := play h (topMatch rows).run
    ∃ t c, Covers h firstSearch s t c o.1 ∧ Kept s t ∧
      c + 19999968 ≤ Variant.top.book.allocation ∧ Selected t o.2 :=
  by
    rw [show topMatch rows = searchM (treeCtx 3 0 rows) Variant.top.tree (depth .top) from rfl]
    have a : Ready (format .top) (treeCtx 3 0 rows) 0 s Variant.top.tree (depth .top) 0 :=
      layer_ready 3 0 leaf (layer_ok 3)
    exact search_run h d a

theorem valid : Emit.valid firstSearch=true ∧ firstSearch.length<61200 := by
  have := code_ok.2.1;have := Root.code_room.2
  rw [firstSearch,Emit.valid_append,code_ok.1,Root.valid_search,List.length_append]
  exact ⟨rfl,by omega⟩

end Setup

end A156.Sign

end

